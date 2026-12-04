/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DegenerateMixing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Set.Card

/-!
# Centered and $p$-Centered Vertex Colorings on Simple Graphs

Foundational theory of centered colorings and $p$-centered (low-treedepth) vertex colorings on
canonical Mathlib `SimpleGraph` carriers under standard Lean axioms:

1. **$p$-centered colorings (`PaperLib.SimpleGraph.IsPCenteredColoring`)**: a map `φ : V → α` such
   that every connected subgraph `H : G.Subgraph` either contains a vertex with a unique color in
   `H.verts` or uses strictly more than `p` colors (`(p : ℕ∞) < (φ '' H.verts).encard`). Includes
   fiber-cardinality and violator (`PaperLib.SimpleGraph.IsPCenteredViolator`) characterizations,
   boundary evaluations (`p = 0`, `IsEmpty V`, `⊥`), monotonicity in `p` and under spanning
   subgraphs and injective homomorphisms, isomorphism invariance, exact equivalence with
   `SimpleGraph.IsProperColoring` at `p = 1`, and the small-color-union characterization via
   `PaperLib.SimpleGraph.IsCenteredColoring`.
2. **Full centered colorings (`PaperLib.SimpleGraph.IsCenteredColoring`,
   `PaperLib.SimpleGraph.IsCenteredColorable`, `PaperLib.SimpleGraph.centeredChromaticNumber`)**:
   the parameter-free treedepth coloring where every connected subgraph contains a uniquely colored
   vertex, injective witnesses, pullback and order API, finite graph bounds, and stabilization with
   `pCenteredChromaticNumber` when `Nat.card V ≤ p`.
3. **$p$-centered colorability and chromatic parameter (`PaperLib.SimpleGraph.IsPCenteredColorable`,
   `PaperLib.SimpleGraph.pCenteredChromaticNumber`)**: `Fin k`-colorability, monotonicity in `k` and
   `p`, antitonicity under embeddings and spanning subgraphs, exact `p = 1` equivalence with
   `SimpleGraph.Colorable` and `SimpleGraph.chromaticNumber`, boundary values (`p = 0`, `k = 0`,
   `⊥`, finite graphs, and `⊤ : SimpleGraph (Fin n)`), and guarded `.toNat` attainment.
4. **Concrete separation witnesses**: `cycleGraph 4` satisfies `pCenteredChromaticNumber = 2` at
   `p = 1` and `pCenteredChromaticNumber = centeredChromaticNumber = 3` for `p ≥ 2`.

## Main definitions

* `PaperLib.SimpleGraph.IsPCenteredColoring`: $p$-centered vertex coloring predicate.
* `PaperLib.SimpleGraph.IsPCenteredViolator`: connected subgraph violating $p$-centeredness.
* `PaperLib.SimpleGraph.IsCenteredColoring`: full centered vertex coloring predicate.
* `PaperLib.SimpleGraph.IsCenteredColorable`, `PaperLib.SimpleGraph.centeredChromaticNumber`:
  `Fin k`-centered colorability and $\mathbb{N}_\infty$-valued centered chromatic number.
* `PaperLib.SimpleGraph.IsPCenteredColorable`, `PaperLib.SimpleGraph.pCenteredChromaticNumber`:
  $(p, k)$-centered colorability and $\mathbb{N}_\infty$-valued $p$-centered chromatic number.

## Main results

* `PaperLib.SimpleGraph.isPCenteredColoring_iff_encard_fiber`,
  `PaperLib.SimpleGraph.not_isPCenteredColoring_iff_exists_isPCenteredViolator`: fiber and violator
  characterizations.
* `PaperLib.SimpleGraph.isPCenteredColoring_one_iff_isProperColoring`,
  `PaperLib.SimpleGraph.isPCenteredColorable_one_iff_colorable`,
  `PaperLib.SimpleGraph.pCenteredChromaticNumber_one_eq_chromaticNumber`: exact `p = 1` bridge to
  ordinary proper colorings and chromatic number.
* `PaperLib.SimpleGraph.isPCenteredColoring_iff_forall_finset_le_isCenteredColoring`: equivalence
  between $p$-centeredness and centeredness on all unions of at most `p` color classes.
* `PaperLib.SimpleGraph.pCenteredChromaticNumber_le_iff_isPCenteredColorable`,
  `PaperLib.SimpleGraph.pCenteredChromaticNumber_eq_iff`,
  `PaperLib.SimpleGraph.pCenteredChromaticNumber_eq_centeredChromaticNumber_of_le`,
  `PaperLib.SimpleGraph.pCenteredChromaticNumber_top_fin`: order characterizations, finite
  stabilization, and complete-graph evaluations.
* `PaperLib.SimpleGraph.pCenteredChromaticNumber_cycleGraph_four_one`,
  `PaperLib.SimpleGraph.pCenteredChromaticNumber_cycleGraph_four_two`,
  `PaperLib.SimpleGraph.centeredChromaticNumber_cycleGraph_four`,
  `PaperLib.SimpleGraph.exists_nontrivial_pCenteredChromaticNumber_ne`: separation witnesses on
  `cycleGraph 4`.

## References

* J. Nešetřil and P. Ossona de Mendez, *Tree-depth, subgraph coloring and homomorphism bounds*,
  European J. Combin. **27** (2006), no. 6, 1022–1041, `doi:10.1016/j.ejc.2005.01.010`.
* M. Dębski, P. Micek, F. Schröder, and S. Felsner, *Improved bounds for centered colorings*,
  Adv. Combin. (2021), Paper No. 8, `doi:10.19086/aic.27351`.
* G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman & Hall/CRC, 2008,
  `doi:10.1201/9780429438868`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

private lemma subgraph_connected_map_hom {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') {H : G.Subgraph} (hH : H.Connected) : (H.map f).Connected := by
  rw [Subgraph.connected_iff, Subgraph.preconnected_iff]
  refine ⟨fun ⟨u', u, hu, hfu⟩ ⟨v', v, hv, hfv⟩ ↦ ?_, by simp [hH.nonempty]⟩
  let g : H.coe →g (H.map f).coe :=
    { toFun := fun z ↦ ⟨f z.1, ⟨z.1, z.2, rfl⟩⟩
      map_rel' := fun hadj ↦ ⟨_, _, hadj, rfl, rfl⟩ }
  have h1 := (hH.preconnected.coe ⟨u, hu⟩ ⟨v, hv⟩).map g
  change (H.map f).coe.Reachable ⟨f u, ⟨u, hu, rfl⟩⟩ ⟨f v, ⟨v, hv, rfl⟩⟩ at h1
  simpa only [← hfu, ← hfv] using h1

private lemma subgraph_connected_comap_embedding {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ↪g G') {H : G'.Subgraph} (hH : H.Connected)
    (hsub : H.verts ⊆ Set.range e) : (H.comap e.toHom).Connected := by
  classical
  rw [Subgraph.connected_iff, Subgraph.preconnected_iff]
  obtain ⟨v', hv'⟩ := hH.nonempty
  obtain ⟨v₀, rfl⟩ := hsub hv'
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨v₀, hv'⟩⟩
  let invFun : H.verts → V := fun z ↦ Classical.choose (hsub z.2)
  have hinv_spec (z : H.verts) : e (invFun z) = z.1 := Classical.choose_spec (hsub z.2)
  let inv : H.verts → (H.comap e.toHom).verts := fun z ↦
    ⟨invFun z, by
      change e (invFun z) ∈ H.verts
      rw [hinv_spec z]
      exact z.2⟩
  let hom : H.coe →g (H.comap e.toHom).coe :=
    { toFun := inv
      map_rel' := fun {z₁ z₂} hadj ↦ by
        have hadj' : H.Adj (e (inv z₁).1) (e (inv z₂).1) := by
          change H.Adj z₁.1 z₂.1 at hadj
          simpa only [inv, hinv_spec z₁, hinv_spec z₂] using hadj
        change G.Adj (inv z₁).1 (inv z₂).1 ∧ H.Adj (e.toHom (inv z₁).1) (e.toHom (inv z₂).1)
        exact ⟨e.map_adj_iff.mp (H.adj_sub hadj'), hadj'⟩ }
  have hreach := (hH.preconnected.coe ⟨e u, hu⟩ ⟨e v, hv⟩).map hom
  have hu_eq : hom ⟨e u, hu⟩ = ⟨u, hu⟩ := Subtype.ext (e.injective (hinv_spec ⟨e u, hu⟩))
  have hv_eq : hom ⟨e v, hv⟩ = ⟨v, hv⟩ := Subtype.ext (e.injective (hinv_spec ⟨e v, hv⟩))
  simpa only [hu_eq, hv_eq] using hreach

private lemma iInf_nat_eq_natCast_sInf {P : ℕ → Prop} (hex : ∃ k : ℕ, P k) :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = ((sInf {k : ℕ | P k} : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · exact iInf₂_le (sInf {k : ℕ | P k}) (Nat.sInf_mem (s := {k : ℕ | P k}) hex)
  · simp only [le_iInf_iff, Nat.cast_le]
    exact fun k hk ↦ Nat.sInf_le hk

private lemma iInf_nat_le_iff {P : ℕ → Prop} (hmono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → P k₁ → P k₂)
    (k : ℕ) : (⨅ (m : ℕ) (_ : P m), (m : ℕ∞)) ≤ k ↔ P k := by
  refine ⟨fun hle ↦ ?_, fun hk ↦ iInf₂_le k hk⟩
  have hne : (⨅ (m : ℕ) (_ : P m), (m : ℕ∞)) ≠ ⊤ := (hle.trans_lt (ENat.natCast_lt_top k)).ne
  have hex : ∃ m : ℕ, P m := by simpa using hne
  rw [iInf_nat_eq_natCast_sInf hex, Nat.cast_le] at hle
  exact hmono hle (Nat.sInf_mem (s := {n : ℕ | P n}) hex)

private lemma iInf_nat_eq_iff {P : ℕ → Prop} (hmono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → P k₁ → P k₂)
    (k : ℕ) : (⨅ (m : ℕ) (_ : P m), (m : ℕ∞)) = k ↔ P k ∧ ∀ m < k, ¬ P m := by
  refine ⟨fun h ↦ ⟨(iInf_nat_le_iff hmono k).mp h.le, fun m hm hPm ↦ ?_⟩, fun ⟨hk, hmin⟩ ↦ ?_⟩
  · have hle : (k : ℕ∞) ≤ m := h ▸ iInf₂_le m hPm
    exact hm.not_ge (Nat.cast_le.mp hle)
  · refine le_antisymm (iInf₂_le k hk) ?_
    simp only [le_iInf_iff, Nat.cast_le]
    intro m hm
    by_contra hlt
    exact hmin m (Nat.lt_of_not_ge hlt) hm

/-! ### 1. $p$-Centered Colorings and Violators -/

section PCenteredColoring

variable {V W α β : Type*}

/-- A vertex coloring `φ : V → α` of a simple graph `G` is **$p$-centered** if every connected
subgraph `H : G.Subgraph` either contains a vertex whose color appears uniquely on `H.verts`, or
uses strictly more than `p` colors (`(p : ℕ∞) < (φ '' H.verts).encard`). -/
def IsPCenteredColoring (G : SimpleGraph V) (p : ℕ) (φ : V → α) : Prop :=
  ∀ H : G.Subgraph, H.Connected →
    (∃ v ∈ H.verts, ∀ w ∈ H.verts, φ w = φ v → w = v) ∨ (p : ℕ∞) < (φ '' H.verts).encard

private lemma exists_unique_color_iff_exists_encard_fiber_eq_one {V α : Type*} (S : Set V)
    (φ : V → α) :
    (∃ v ∈ S, ∀ w ∈ S, φ w = φ v → w = v) ↔ ∃ c : α, (φ ⁻¹' {c} ∩ S).encard = 1 := by
  constructor
  · rintro ⟨v, hv, huniq⟩
    refine ⟨φ v, Set.encard_eq_one.mpr ⟨v, Set.ext fun w ↦ ?_⟩⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨heq, hw⟩ ↦ huniq w hw heq, by rintro rfl; exact ⟨rfl, hv⟩⟩
  · rintro ⟨c, hcard⟩
    obtain ⟨v, hvset⟩ := Set.encard_eq_one.mp hcard
    have hmem : v ∈ φ ⁻¹' {c} ∩ S := hvset ▸ Set.mem_singleton v
    refine ⟨v, hmem.2, fun w hw heq ↦ ?_⟩
    have hwin : w ∈ φ ⁻¹' {c} ∩ S := ⟨heq.trans hmem.1, hw⟩
    rw [hvset] at hwin
    exact hwin

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPCenteredColoring`. -/
lemma isPCenteredColoring_def (G : SimpleGraph V) (p : ℕ) (φ : V → α) :
    IsPCenteredColoring G p φ =
      (∀ H : G.Subgraph, H.Connected →
        (∃ v ∈ H.verts, ∀ w ∈ H.verts, φ w = φ v → w = v) ∨ (p : ℕ∞) < (φ '' H.verts).encard) := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsPCenteredColoring`. -/
@[grind =]
lemma isPCenteredColoring_iff (G : SimpleGraph V) (p : ℕ) (φ : V → α) :
    IsPCenteredColoring G p φ ↔
      ∀ H : G.Subgraph, H.Connected →
        (∃ v ∈ H.verts, ∀ w ∈ H.verts, φ w = φ v → w = v) ∨ (p : ℕ∞) < (φ '' H.verts).encard :=
  Iff.rfl

/-- Fiber-cardinality formulation of `PaperLib.SimpleGraph.IsPCenteredColoring`: having a uniquely
colored vertex in `H.verts` is equivalent to some color fiber `φ ⁻¹' {c} ∩ H.verts` having
`encard = 1`. -/
theorem isPCenteredColoring_iff_encard_fiber (G : SimpleGraph V) (p : ℕ) (φ : V → α) :
    IsPCenteredColoring G p φ ↔
      ∀ H : G.Subgraph, H.Connected →
        (∃ c : α, (φ ⁻¹' {c} ∩ H.verts).encard = 1) ∨ (p : ℕ∞) < (φ '' H.verts).encard :=
  forall₂_congr fun H _ ↦
    or_congr_left (exists_unique_color_iff_exists_encard_fiber_eq_one H.verts φ)

/-- A connected subgraph `H : G.Subgraph` is a **$p$-centered violator** for `φ` if it uses at
most `p` colors (`(φ '' H.verts).encard ≤ p`) and contains no vertex with a unique color in
`H.verts`. -/
def IsPCenteredViolator (G : SimpleGraph V) (p : ℕ) (φ : V → α) (H : G.Subgraph) : Prop :=
  H.Connected ∧ (φ '' H.verts).encard ≤ p ∧
    ∀ v ∈ H.verts, ∃ w ∈ H.verts, w ≠ v ∧ φ w = φ v

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPCenteredViolator`. -/
lemma isPCenteredViolator_def (G : SimpleGraph V) (p : ℕ) (φ : V → α) (H : G.Subgraph) :
    IsPCenteredViolator G p φ H =
      (H.Connected ∧ (φ '' H.verts).encard ≤ p ∧
        ∀ v ∈ H.verts, ∃ w ∈ H.verts, w ≠ v ∧ φ w = φ v) := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsPCenteredViolator`. -/
@[grind =]
lemma isPCenteredViolator_iff (G : SimpleGraph V) (p : ℕ) (φ : V → α) (H : G.Subgraph) :
    IsPCenteredViolator G p φ H ↔
      H.Connected ∧ (φ '' H.verts).encard ≤ p ∧
        ∀ v ∈ H.verts, ∃ w ∈ H.verts, w ≠ v ∧ φ w = φ v :=
  Iff.rfl

/-- A coloring fails to be $p$-centered if and only if there exists a $p$-centered violator
subgraph. -/
theorem not_isPCenteredColoring_iff_exists_isPCenteredViolator (G : SimpleGraph V) (p : ℕ)
    (φ : V → α) :
    ¬ IsPCenteredColoring G p φ ↔ ∃ H : G.Subgraph, IsPCenteredViolator G p φ H := by
  simp only [isPCenteredColoring_iff, isPCenteredViolator_iff]
  push Not
  refine exists_congr fun H ↦ ⟨?_, ?_⟩
  · rintro ⟨hc, h1, h2⟩
    exact ⟨hc, h2, fun v hv ↦ let ⟨w, hw, he, hn⟩ := h1 v hv; ⟨w, hw, hn, he⟩⟩
  · rintro ⟨hc, h2, h1⟩
    exact ⟨hc, fun v hv ↦ let ⟨w, hw, hn, he⟩ := h1 v hv; ⟨w, hw, he, hn⟩, h2⟩

/-- Every vertex map is $0$-centered. -/
@[simp]
theorem isPCenteredColoring_zero (G : SimpleGraph V) (φ : V → α) :
    IsPCenteredColoring G 0 φ := by
  intro H hH
  right
  simpa using Set.encard_pos.mpr (hH.nonempty.image φ)

/-- Every vertex map on an empty vertex type is $p$-centered. -/
@[simp]
theorem isPCenteredColoring_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (p : ℕ) (φ : V → α) :
    IsPCenteredColoring G p φ := fun _ hH ↦
  let ⟨v, _⟩ := hH.nonempty
  isEmptyElim v

/-- Post-composing a $p$-centered coloring with an injective color map preserves
$p$-centeredness. -/
theorem IsPCenteredColoring.comp_of_injective {G : SimpleGraph V} {p : ℕ} {φ : V → α} {f : α → β}
    (hφ : IsPCenteredColoring G p φ) (hf : Function.Injective f) :
    IsPCenteredColoring G p (f ∘ φ) := by
  intro H hH
  rcases hφ H hH with ⟨v, hv, huniq⟩ | hcard
  · exact Or.inl ⟨v, hv, fun w hw heq ↦ huniq w hw (hf heq)⟩
  · right
    rwa [Set.image_comp, hf.encard_image]

/-- Decreasing the threshold `p` preserves $p$-centeredness: any $p_2$-centered coloring with
`p₁ ≤ p₂` is also $p_1$-centered. -/
theorem IsPCenteredColoring.of_le {G : SimpleGraph V} {p₁ p₂ : ℕ} {φ : V → α} (hle : p₁ ≤ p₂)
    (hφ : IsPCenteredColoring G p₂ φ) : IsPCenteredColoring G p₁ φ := by
  intro H hH
  rcases hφ H hH with huniq | hcard
  · exact Or.inl huniq
  · exact Or.inr ((Nat.cast_le.mpr hle).trans_lt hcard)

/-- Pulling back a $p$-centered coloring along an injective graph homomorphism yields a $p$-centered
coloring on the domain graph. -/
theorem IsPCenteredColoring.comap_hom_of_injective {G : SimpleGraph V} {G' : SimpleGraph W} {p : ℕ}
    {φ : W → α} (f : G →g G') (hf : Function.Injective f) (hφ : IsPCenteredColoring G' p φ) :
    IsPCenteredColoring G p (φ ∘ f) := by
  intro H hH
  rcases hφ (H.map f) (subgraph_connected_map_hom f hH) with ⟨v', hv', huniq⟩ | hcard
  · obtain ⟨v, hv, rfl⟩ := hv'
    refine Or.inl ⟨v, hv, fun w hw heq ↦ hf ?_⟩
    exact huniq (f w) ⟨w, hw, rfl⟩ heq
  · right
    rwa [Subgraph.map_verts, ← Set.image_comp] at hcard

/-- Pulling back a $p$-centered coloring along a graph embedding yields a $p$-centered coloring on
the embedded graph. -/
theorem IsPCenteredColoring.comap_embedding {G : SimpleGraph V} {G' : SimpleGraph W} {p : ℕ}
    {φ : W → α} (e : G ↪g G') (hφ : IsPCenteredColoring G' p φ) :
    IsPCenteredColoring G p (φ ∘ e) :=
  hφ.comap_hom_of_injective e.toHom e.injective

/-- Passing to a spanning subgraph (`G₁ ≤ G₂`) preserves $p$-centeredness. -/
theorem IsPCenteredColoring.mono_graph {G₁ G₂ : SimpleGraph V} {p : ℕ} {φ : V → α} (hle : G₁ ≤ G₂)
    (hφ : IsPCenteredColoring G₂ p φ) : IsPCenteredColoring G₁ p φ := by
  simpa using hφ.comap_hom_of_injective ⟨id, fun h ↦ hle h⟩ Function.injective_id

/-- Graph isomorphisms preserve and reflect $p$-centered colorings. -/
theorem Iso.isPCenteredColoring_comp_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (p : ℕ) (φ : W → α) : IsPCenteredColoring G p (φ ∘ e) ↔ IsPCenteredColoring G' p φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap_embedding e.toEmbedding⟩
  have h' := h.comap_embedding e.symm.toEmbedding
  simpa [Function.comp_assoc] using h'

/-- Any vertex coloring of the edgeless graph `⊥` is $p$-centered for every `p : ℕ`. -/
@[simp]
lemma isPCenteredColoring_bot (p : ℕ) (φ : V → α) :
    IsPCenteredColoring (⊥ : SimpleGraph V) p φ := by
  intro H hH
  obtain ⟨v, hv⟩ := hH.nonempty
  refine Or.inl ⟨v, hv, fun w hw _ ↦ ?_⟩
  have hreach := (hH ⟨v, hv⟩ ⟨w, hw⟩).map H.hom
  simp only [reachable_bot] at hreach
  exact hreach.symm

/-- For `1 ≤ p`, every $p$-centered coloring is a proper coloring. -/
theorem IsPCenteredColoring.isProperColoring {G : SimpleGraph V} {p : ℕ} {φ : V → α} (hp : 1 ≤ p)
    (hφ : IsPCenteredColoring G p φ) : G.IsProperColoring φ := by
  intro u v huv heq
  have hH : (G.subgraphOfAdj huv).Connected := Subgraph.subgraphOfAdj_connected huv
  rcases hφ (G.subgraphOfAdj huv) hH with ⟨x, hx, huniq⟩ | hcard
  · simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact huv.ne (huniq v (by simp) heq.symm).symm
    · exact huv.ne (huniq u (by simp) heq)
  · have himg : φ '' (G.subgraphOfAdj huv).verts = {φ u} := by
      ext c
      simp [subgraphOfAdj_verts, heq]
    rw [himg, Set.encard_singleton] at hcard
    have hlt : (1 : ℕ∞) < 1 := (Nat.cast_le.mpr hp).trans_lt hcard
    exact lt_irrefl 1 hlt

/-- Every proper vertex coloring is $1$-centered. -/
theorem IsProperColoring.isPCenteredColoring_one {G : SimpleGraph V} {φ : V → α}
    (hφ : G.IsProperColoring φ) : IsPCenteredColoring G 1 φ := by
  intro H hH
  by_cases hsub : H.verts.Subsingleton
  · obtain ⟨v, hv⟩ := hH.nonempty
    exact Or.inl ⟨v, hv, fun w hw _ ↦ hsub hw hv⟩
  · right
    rw [Set.not_subsingleton_iff] at hsub
    have : Nontrivial H.verts := hsub.coe_sort
    obtain ⟨v, hv⟩ := hH.nonempty
    obtain ⟨u, hadj⟩ := hH.preconnected.exists_adj_of_nontrivial ⟨v, hv⟩
    have hne : φ v ≠ φ u := hφ (H.adj_sub hadj)
    have hpair : {φ v, φ u} ⊆ φ '' H.verts := by
      intro c hc
      rcases hc with rfl | rfl
      · exact ⟨v, hv, rfl⟩
      · exact ⟨u, hadj.snd_mem, rfl⟩
    have h2 : (2 : ℕ∞) ≤ (φ '' H.verts).encard := by
      simpa [Set.encard_pair hne] using Set.encard_le_encard hpair
    exact lt_of_lt_of_le (Nat.cast_lt.mpr Nat.one_lt_two) h2

/-- A vertex coloring is $1$-centered if and only if it is proper. -/
theorem isPCenteredColoring_one_iff_isProperColoring (G : SimpleGraph V) (φ : V → α) :
    IsPCenteredColoring G 1 φ ↔ G.IsProperColoring φ :=
  ⟨fun h ↦ IsPCenteredColoring.isProperColoring le_rfl h,
    fun h ↦ IsProperColoring.isPCenteredColoring_one h⟩

end PCenteredColoring

/-! ### 2. Full Centered Colorings and Unions of Small Color Classes -/

section CenteredColoring

variable {V W α β : Type*}

/-- A vertex coloring `φ : V → α` of a simple graph `G` is a **centered coloring** if every
connected subgraph `H : G.Subgraph` contains a vertex whose color is unique in `H.verts`. -/
def IsCenteredColoring (G : SimpleGraph V) (φ : V → α) : Prop :=
  ∀ H : G.Subgraph, H.Connected → ∃ v ∈ H.verts, ∀ w ∈ H.verts, φ w = φ v → w = v

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCenteredColoring`. -/
lemma isCenteredColoring_def (G : SimpleGraph V) (φ : V → α) :
    IsCenteredColoring G φ =
      (∀ H : G.Subgraph, H.Connected → ∃ v ∈ H.verts, ∀ w ∈ H.verts, φ w = φ v → w = v) := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsCenteredColoring`. -/
@[grind =]
lemma isCenteredColoring_iff (G : SimpleGraph V) (φ : V → α) :
    IsCenteredColoring G φ ↔
      ∀ H : G.Subgraph, H.Connected → ∃ v ∈ H.verts, ∀ w ∈ H.verts, φ w = φ v → w = v :=
  Iff.rfl

/-- Fiber-cardinality formulation of `PaperLib.SimpleGraph.IsCenteredColoring`. -/
theorem isCenteredColoring_iff_encard_fiber (G : SimpleGraph V) (φ : V → α) :
    IsCenteredColoring G φ ↔
      ∀ H : G.Subgraph, H.Connected → ∃ c : α, (φ ⁻¹' {c} ∩ H.verts).encard = 1 :=
  forall₂_congr fun H _ ↦ exists_unique_color_iff_exists_encard_fiber_eq_one H.verts φ

/-- Every vertex map on an empty vertex type is a centered coloring. -/
@[simp]
theorem isCenteredColoring_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (φ : V → α) :
    IsCenteredColoring G φ := fun _ hH ↦
  let ⟨v, _⟩ := hH.nonempty
  isEmptyElim v

/-- Any vertex coloring of the edgeless graph `⊥` is a centered coloring. -/
@[simp]
theorem isCenteredColoring_bot (φ : V → α) : IsCenteredColoring (⊥ : SimpleGraph V) φ := by
  intro H hH
  obtain ⟨v, hv⟩ := hH.nonempty
  refine ⟨v, hv, fun w hw _ ↦ ?_⟩
  have hreach := (hH ⟨v, hv⟩ ⟨w, hw⟩).map H.hom
  simp only [reachable_bot] at hreach
  exact hreach.symm

/-- Every full centered coloring is $p$-centered for every `p : ℕ`. -/
theorem IsCenteredColoring.isPCenteredColoring {G : SimpleGraph V} {φ : V → α}
    (hφ : IsCenteredColoring G φ) (p : ℕ) : IsPCenteredColoring G p φ :=
  fun H hH ↦ Or.inl (hφ H hH)

/-- Every full centered coloring is a proper coloring. -/
theorem IsCenteredColoring.isProperColoring {G : SimpleGraph V} {φ : V → α}
    (hφ : IsCenteredColoring G φ) : G.IsProperColoring φ :=
  (hφ.isPCenteredColoring 1).isProperColoring le_rfl

/-- Any injective vertex coloring is a centered coloring (hence $p$-centered for all `p`). -/
theorem isCenteredColoring_of_injective (G : SimpleGraph V) {φ : V → α}
    (hφ : Function.Injective φ) : IsCenteredColoring G φ := by
  intro H hH
  obtain ⟨v, hv⟩ := hH.nonempty
  exact ⟨v, hv, fun w _ heq ↦ hφ heq⟩

/-- Post-composing a centered coloring with an injective color map preserves centeredness. -/
theorem IsCenteredColoring.comp_of_injective {G : SimpleGraph V} {φ : V → α} {f : α → β}
    (hφ : IsCenteredColoring G φ) (hf : Function.Injective f) :
    IsCenteredColoring G (f ∘ φ) := by
  intro H hH
  obtain ⟨v, hv, huniq⟩ := hφ H hH
  exact ⟨v, hv, fun w hw heq ↦ huniq w hw (hf heq)⟩

/-- Pulling back a centered coloring along an injective graph homomorphism yields a centered
coloring. -/
theorem IsCenteredColoring.comap_hom_of_injective {G : SimpleGraph V} {G' : SimpleGraph W}
    {φ : W → α} (f : G →g G') (hf : Function.Injective f) (hφ : IsCenteredColoring G' φ) :
    IsCenteredColoring G (φ ∘ f) := by
  intro H hH
  obtain ⟨v', hv', huniq⟩ := hφ (H.map f) (subgraph_connected_map_hom f hH)
  obtain ⟨v, hv, rfl⟩ := hv'
  exact ⟨v, hv, fun w hw heq ↦ hf (huniq (f w) ⟨w, hw, rfl⟩ heq)⟩

/-- Pulling back a centered coloring along a graph embedding yields a centered coloring. -/
theorem IsCenteredColoring.comap_embedding {G : SimpleGraph V} {G' : SimpleGraph W} {φ : W → α}
    (e : G ↪g G') (hφ : IsCenteredColoring G' φ) : IsCenteredColoring G (φ ∘ e) :=
  hφ.comap_hom_of_injective e.toHom e.injective

/-- Passing to a spanning subgraph (`G₁ ≤ G₂`) preserves centered colorings. -/
theorem IsCenteredColoring.mono_graph {G₁ G₂ : SimpleGraph V} {φ : V → α} (hle : G₁ ≤ G₂)
    (hφ : IsCenteredColoring G₂ φ) : IsCenteredColoring G₁ φ := by
  simpa using hφ.comap_hom_of_injective ⟨id, fun h ↦ hle h⟩ Function.injective_id

/-- Graph isomorphisms preserve and reflect centered colorings. -/
theorem Iso.isCenteredColoring_comp_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (φ : W → α) : IsCenteredColoring G (φ ∘ e) ↔ IsCenteredColoring G' φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap_embedding e.toEmbedding⟩
  have h' := h.comap_embedding e.symm.toEmbedding
  simpa [Function.comp_assoc] using h'

/-- Low-treedepth characterization of $p$-centered colorings: `φ` is $p$-centered on `G` if and
only if for every finite color subset `Q : Finset α` with `Q.card ≤ p`, the induced subgraph on
`φ ⁻¹' Q` is centered under `φ`. -/
theorem isPCenteredColoring_iff_forall_finset_le_isCenteredColoring (G : SimpleGraph V) (p : ℕ)
    (φ : V → α) :
    IsPCenteredColoring G p φ ↔
      ∀ Q : Finset α, Q.card ≤ p →
        IsCenteredColoring (G.induce (φ ⁻¹' (Q : Set α))) (fun v ↦ φ v.1) := by
  constructor
  · intro hφ Q hQ H hH
    let emb : G.induce (φ ⁻¹' (Q : Set α)) ↪g G := Embedding.induce _
    have hsub : φ '' (H.map emb.toHom).verts ⊆ (Q : Set α) := by
      rintro c ⟨_, ⟨v, _, rfl⟩, rfl⟩
      exact v.2
    have hcard : (φ '' (H.map emb.toHom).verts).encard ≤ p := by
      calc (φ '' (H.map emb.toHom).verts).encard
          ≤ (Q : Set α).encard := Set.encard_le_encard hsub
        _ = (Q.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard Q
        _ ≤ p := Nat.cast_le.mpr hQ
    rcases hφ (H.map emb.toHom) (subgraph_connected_map_hom emb.toHom hH) with
      ⟨v', hv', huniq⟩ | hgt
    · obtain ⟨v, hv, rfl⟩ := hv'
      refine ⟨v, hv, fun w hw heq ↦ Subtype.ext (huniq w.1 ⟨w, hw, rfl⟩ heq)⟩
    · exact False.elim (lt_irrefl _ (hgt.trans_le hcard))
  · intro hQ H hH
    by_cases hgt : (p : ℕ∞) < (φ '' H.verts).encard
    · exact Or.inr hgt
    · left
      have hle : (φ '' H.verts).encard ≤ p := not_lt.mp hgt
      have hfin : (φ '' H.verts).Finite := Set.finite_of_encard_le_coe hle
      let Q : Finset α := hfin.toFinset
      have hQcard : Q.card ≤ p := by
        rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard Q]
        simpa [Q, Set.Finite.coe_toFinset] using hle
      have hmem_Q : ∀ x ∈ H.verts, φ x ∈ (Q : Set α) := fun x hx ↦ by
        simpa [Q, Set.Finite.mem_toFinset] using Set.mem_image_of_mem φ hx
      let emb : G.induce (φ ⁻¹' (Q : Set α)) ↪g G := Embedding.induce _
      have hverts_sub : H.verts ⊆ Set.range emb := fun v hv ↦ ⟨⟨v, hmem_Q v hv⟩, rfl⟩
      have hcomap_conn : (H.comap emb.toHom).Connected :=
        subgraph_connected_comap_embedding emb hH hverts_sub
      obtain ⟨v, hv, huniq⟩ := hQ Q hQcard (H.comap emb.toHom) hcomap_conn
      refine ⟨v.1, hv, fun w hw heq ↦ ?_⟩
      exact congrArg Subtype.val (huniq ⟨w, hmem_Q w hw⟩ hw heq)

/-- A simple graph `G` is **$k$-centered colorable** if there exists a full centered coloring
`φ : V → Fin k`. -/
def IsCenteredColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ φ : V → Fin k, IsCenteredColoring G φ

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCenteredColorable`. -/
lemma isCenteredColorable_def (G : SimpleGraph V) (k : ℕ) :
    IsCenteredColorable G k = ∃ φ : V → Fin k, IsCenteredColoring G φ := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsCenteredColorable`. -/
@[grind =]
lemma isCenteredColorable_iff (G : SimpleGraph V) (k : ℕ) :
    IsCenteredColorable G k ↔ ∃ φ : V → Fin k, IsCenteredColoring G φ := Iff.rfl

/-- Enlarging the color palette preserves $k$-centered colorability. -/
theorem IsCenteredColorable.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : IsCenteredColorable G k₁) : IsCenteredColorable G k₂ :=
  let ⟨φ, hφ⟩ := h
  ⟨Fin.castLE hle ∘ φ, hφ.comp_of_injective (Fin.castLE_injective hle)⟩

/-- Graph embeddings pull back $k$-centered colorability. -/
theorem IsCenteredColorable.of_embedding {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ↪g G') {k : ℕ} (h : IsCenteredColorable G' k) : IsCenteredColorable G k :=
  let ⟨φ, hφ⟩ := h
  ⟨φ ∘ e, hφ.comap_embedding e⟩

/-- Passing to a spanning subgraph (`G₁ ≤ G₂`) preserves $k$-centered colorability. -/
theorem IsCenteredColorable.mono_graph {G₁ G₂ : SimpleGraph V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : IsCenteredColorable G₂ k) : IsCenteredColorable G₁ k :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, hφ.mono_graph hle⟩

/-- Graph isomorphisms preserve and reflect $k$-centered colorability. -/
theorem Iso.isCenteredColorable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (k : ℕ) : IsCenteredColorable G k ↔ IsCenteredColorable G' k :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- A graph admits a $0$-centered coloring if and only if its vertex type is empty. -/
@[simp]
theorem isCenteredColorable_zero_iff (G : SimpleGraph V) :
    IsCenteredColorable G 0 ↔ IsEmpty V :=
  ⟨fun ⟨φ, _⟩ ↦ ⟨fun v ↦ (φ v).elim0⟩, fun _ ↦ ⟨isEmptyElim, isCenteredColoring_of_isEmpty G _⟩⟩

/-- The edgeless graph `⊥` is $k$-centered colorable for every `1 ≤ k`. -/
theorem isCenteredColorable_bot {k : ℕ} (hk : 1 ≤ k) :
    IsCenteredColorable (⊥ : SimpleGraph V) k :=
  ⟨fun _ ↦ ⟨0, hk⟩, isCenteredColoring_bot _⟩

/-- Every finite graph `G` on `V` admits a full centered coloring using `Nat.card V` colors. -/
theorem isCenteredColorable_of_finite [Finite V] (G : SimpleGraph V) :
    IsCenteredColorable G (Nat.card V) :=
  let e := Finite.equivFin V
  ⟨e, isCenteredColoring_of_injective G e.injective⟩

/-- The **centered chromatic number** (treedepth) of `G`: the minimum `k : ℕ` for which `G` is
$k$-centered colorable, or `⊤` in `ℕ∞`. -/
noncomputable def centeredChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : IsCenteredColorable G k), (k : ℕ∞)

/-- Definitional expansion of `PaperLib.SimpleGraph.centeredChromaticNumber`. -/
lemma centeredChromaticNumber_def (G : SimpleGraph V) :
    centeredChromaticNumber G = ⨅ (k : ℕ) (_ : IsCenteredColorable G k), (k : ℕ∞) := by rfl

/-- If `G` is $k$-centered colorable, then `centeredChromaticNumber G ≤ k`. -/
theorem IsCenteredColorable.centeredChromaticNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : IsCenteredColorable G k) : centeredChromaticNumber G ≤ k :=
  iInf₂_le k h

/-- `centeredChromaticNumber G ≠ ⊤` if and only if `G` admits some finite centered coloring. -/
theorem centeredChromaticNumber_ne_top_iff_exists (G : SimpleGraph V) :
    centeredChromaticNumber G ≠ ⊤ ↔ ∃ k : ℕ, IsCenteredColorable G k := by
  rw [centeredChromaticNumber_def]
  simp

/-- Order characterization: `centeredChromaticNumber G ≤ k` if and only if `G` is
$k$-centered colorable. -/
theorem centeredChromaticNumber_le_iff_isCenteredColorable (G : SimpleGraph V) (k : ℕ) :
    centeredChromaticNumber G ≤ k ↔ IsCenteredColorable G k :=
  iInf_nat_le_iff (fun hle h ↦ h.mono hle) k

/-- Whenever `G` admits a finite centered coloring, `(centeredChromaticNumber G).toNat` is
attained. -/
theorem exists_isCenteredColorable_centeredChromaticNumber_toNat (G : SimpleGraph V)
    (hex : ∃ k : ℕ, IsCenteredColorable G k) :
    IsCenteredColorable G (centeredChromaticNumber G).toNat := by
  rw [centeredChromaticNumber_def, iInf_nat_eq_natCast_sInf hex, ENat.toNat_natCast]
  exact Nat.sInf_mem (s := {n : ℕ | IsCenteredColorable G n}) hex

/-- Monotonicity of `centeredChromaticNumber` under spanning subgraphs (`G₁ ≤ G₂`). -/
@[gcongr]
theorem centeredChromaticNumber_mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    centeredChromaticNumber G₁ ≤ centeredChromaticNumber G₂ := by
  simp only [centeredChromaticNumber_def, le_iInf_iff]
  exact fun k hk ↦ (hk.mono_graph hle).centeredChromaticNumber_le

/-- Embeddings cannot increase the centered chromatic number. -/
theorem centeredChromaticNumber_le_of_embedding {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ↪g G') : centeredChromaticNumber G ≤ centeredChromaticNumber G' := by
  simp only [centeredChromaticNumber_def, le_iInf_iff]
  exact fun k hk ↦ (hk.of_embedding e).centeredChromaticNumber_le

/-- Graph isomorphisms preserve `centeredChromaticNumber`. -/
theorem Iso.centeredChromaticNumber_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    centeredChromaticNumber G = centeredChromaticNumber G' :=
  le_antisymm (centeredChromaticNumber_le_of_embedding e.toEmbedding)
    (centeredChromaticNumber_le_of_embedding e.symm.toEmbedding)

/-- Exact value characterization of `centeredChromaticNumber G = k` in `ℕ∞`. -/
theorem centeredChromaticNumber_eq_iff (G : SimpleGraph V) (k : ℕ) :
    centeredChromaticNumber G = k ↔
      IsCenteredColorable G k ∧ ∀ m < k, ¬ IsCenteredColorable G m :=
  iInf_nat_eq_iff (fun hle h ↦ h.mono hle) k

/-- Successor criterion for `centeredChromaticNumber`: `centeredChromaticNumber G = k + 1` if and
only if `G` is `(k + 1)`-centered colorable and not `k`-centered colorable. -/
theorem centeredChromaticNumber_eq_succ_iff (G : SimpleGraph V) (k : ℕ) :
    centeredChromaticNumber G = (k + 1 : ℕ) ↔
      IsCenteredColorable G (k + 1) ∧ ¬ IsCenteredColorable G k := by
  rw [centeredChromaticNumber_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 k (Nat.lt_succ_self k)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm hcol ↦ h2 (hcol.mono (Nat.lt_succ_iff.mp hm))⟩⟩

/-- Every finite graph has centered chromatic number at most `Nat.card V`. -/
theorem centeredChromaticNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    centeredChromaticNumber G ≤ Nat.card V :=
  (isCenteredColorable_of_finite G).centeredChromaticNumber_le

/-- A graph has centered chromatic number `0` if and only if its vertex type is empty. -/
@[simp]
theorem centeredChromaticNumber_eq_zero_iff (G : SimpleGraph V) :
    centeredChromaticNumber G = 0 ↔ IsEmpty V := by
  rw [← le_zero_iff, ← Nat.cast_zero, centeredChromaticNumber_le_iff_isCenteredColorable,
    isCenteredColorable_zero_iff]

end CenteredColoring

/-! ### 3. $p$-Centered Colorability and Chromatic Number -/

section PCenteredChromatic

variable {V W : Type*}

/-- A simple graph `G` is **$(p, k)$-centered colorable** (`IsPCenteredColorable G p k`) if it
admits a $p$-centered coloring `φ : V → Fin k`. -/
def IsPCenteredColorable (G : SimpleGraph V) (p k : ℕ) : Prop :=
  ∃ φ : V → Fin k, IsPCenteredColoring G p φ

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPCenteredColorable`. -/
lemma isPCenteredColorable_def (G : SimpleGraph V) (p k : ℕ) :
    IsPCenteredColorable G p k = ∃ φ : V → Fin k, IsPCenteredColoring G p φ := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsPCenteredColorable`. -/
@[grind =]
lemma isPCenteredColorable_iff (G : SimpleGraph V) (p k : ℕ) :
    IsPCenteredColorable G p k ↔ ∃ φ : V → Fin k, IsPCenteredColoring G p φ := Iff.rfl

/-- Enlarging the color palette preserves $(p, k)$-centered colorability. -/
theorem IsPCenteredColorable.mono {G : SimpleGraph V} {p k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : IsPCenteredColorable G p k₁) : IsPCenteredColorable G p k₂ :=
  let ⟨φ, hφ⟩ := h
  ⟨Fin.castLE hle ∘ φ, hφ.comp_of_injective (Fin.castLE_injective hle)⟩

/-- Decreasing `p` preserves $(p, k)$-centered colorability. -/
theorem IsPCenteredColorable.of_le {G : SimpleGraph V} {p₁ p₂ k : ℕ} (hle : p₁ ≤ p₂)
    (h : IsPCenteredColorable G p₂ k) : IsPCenteredColorable G p₁ k :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, hφ.of_le hle⟩

/-- Graph embeddings pull back $(p, k)$-centered colorability. -/
theorem IsPCenteredColorable.of_embedding {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ↪g G') {p k : ℕ} (h : IsPCenteredColorable G' p k) : IsPCenteredColorable G p k :=
  let ⟨φ, hφ⟩ := h
  ⟨φ ∘ e, hφ.comap_embedding e⟩

/-- Passing to a spanning subgraph (`G₁ ≤ G₂`) preserves $(p, k)$-centered colorability. -/
theorem IsPCenteredColorable.mono_graph {G₁ G₂ : SimpleGraph V} {p k : ℕ} (hle : G₁ ≤ G₂)
    (h : IsPCenteredColorable G₂ p k) : IsPCenteredColorable G₁ p k :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, hφ.mono_graph hle⟩

/-- Graph isomorphisms preserve and reflect $(p, k)$-centered colorability. -/
theorem Iso.isPCenteredColorable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (p k : ℕ) : IsPCenteredColorable G p k ↔ IsPCenteredColorable G' p k :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- A graph admits a $(1, k)$-centered coloring if and only if it is properly `k`-colorable. -/
theorem isPCenteredColorable_one_iff_colorable (G : SimpleGraph V) (k : ℕ) :
    IsPCenteredColorable G 1 k ↔ G.Colorable k := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨C⟩ ↦ ?_⟩
  · exact ⟨((isPCenteredColoring_one_iff_isProperColoring G φ).mp hφ).toColoring⟩
  · exact ⟨C, (isPCenteredColoring_one_iff_isProperColoring G C).mpr C.isProperColoring⟩

/-- Every properly `k`-colorable graph is $(1, k)$-centered colorable. -/
theorem Colorable.isPCenteredColorable_one {G : SimpleGraph V} {k : ℕ} (h : G.Colorable k) :
    IsPCenteredColorable G 1 k :=
  (isPCenteredColorable_one_iff_colorable G k).mpr h

/-- A graph admits a $(p, 0)$-centered coloring if and only if its vertex type is empty. -/
@[simp]
theorem isPCenteredColorable_zero_iff (G : SimpleGraph V) (p : ℕ) :
    IsPCenteredColorable G p 0 ↔ IsEmpty V :=
  ⟨fun ⟨φ, _⟩ ↦ ⟨fun v ↦ (φ v).elim0⟩, fun _ ↦ ⟨isEmptyElim, isPCenteredColoring_of_isEmpty G p _⟩⟩

/-- A graph admits a $(0, k)$-centered coloring if and only if `V` is empty or `1 ≤ k`. -/
theorem isPCenteredColorable_zero_left_iff (G : SimpleGraph V) (k : ℕ) :
    IsPCenteredColorable G 0 k ↔ IsEmpty V ∨ 1 ≤ k := by
  constructor
  · rintro ⟨φ, _⟩
    cases k with
    | zero => exact Or.inl ⟨fun v ↦ (φ v).elim0⟩
    | succ m => exact Or.inr (Nat.succ_pos m)
  · rintro (h | hk)
    · exact ⟨isEmptyElim, isPCenteredColoring_zero G _⟩
    · exact ⟨fun _ ↦ ⟨0, hk⟩, isPCenteredColoring_zero G _⟩

/-- The edgeless graph `⊥` is $(p, k)$-centered colorable for every `p : ℕ` and `1 ≤ k`. -/
theorem isPCenteredColorable_bot (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsPCenteredColorable (⊥ : SimpleGraph V) p k :=
  ⟨fun _ ↦ ⟨0, hk⟩, isPCenteredColoring_bot p _⟩

/-- Any $k$-centered colorable graph is $(p, k)$-centered colorable for every `p : ℕ`. -/
theorem IsCenteredColorable.isPCenteredColorable {G : SimpleGraph V} {k : ℕ}
    (h : IsCenteredColorable G k) (p : ℕ) : IsPCenteredColorable G p k :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, hφ.isPCenteredColoring p⟩

/-- Every finite graph `G` on `V` is `(p, Nat.card V)`-centered colorable for every `p : ℕ`. -/
theorem isPCenteredColorable_of_finite [Finite V] (G : SimpleGraph V) (p : ℕ) :
    IsPCenteredColorable G p (Nat.card V) :=
  (isCenteredColorable_of_finite G).isPCenteredColorable p

/-- The **$p$-centered chromatic number** $\chi_p(G) \in \mathbb{N}_\infty$: the infimum of all
`k : ℕ` for which `G` admits a $p$-centered coloring with `Fin k`. -/
noncomputable def pCenteredChromaticNumber (G : SimpleGraph V) (p : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : IsPCenteredColorable G p k), (k : ℕ∞)

/-- Definitional expansion of `PaperLib.SimpleGraph.pCenteredChromaticNumber`. -/
lemma pCenteredChromaticNumber_def (G : SimpleGraph V) (p : ℕ) :
    pCenteredChromaticNumber G p = ⨅ (k : ℕ) (_ : IsPCenteredColorable G p k), (k : ℕ∞) := by rfl

/-- If `G` is $(p, k)$-centered colorable, then `pCenteredChromaticNumber G p ≤ k`. -/
theorem IsPCenteredColorable.pCenteredChromaticNumber_le {G : SimpleGraph V} {p k : ℕ}
    (h : IsPCenteredColorable G p k) : pCenteredChromaticNumber G p ≤ k :=
  iInf₂_le k h

/-- For every `p : ℕ`, the $p$-centered chromatic number is bounded above by the centered chromatic
number. -/
theorem pCenteredChromaticNumber_le_centeredChromaticNumber (G : SimpleGraph V) (p : ℕ) :
    pCenteredChromaticNumber G p ≤ centeredChromaticNumber G := by
  simp only [centeredChromaticNumber_def, le_iInf_iff]
  exact fun k hk ↦ (hk.isPCenteredColorable p).pCenteredChromaticNumber_le

/-- `pCenteredChromaticNumber G p ≠ ⊤` if and only if `G` admits some finite $p$-centered
coloring. -/
theorem pCenteredChromaticNumber_ne_top_iff_exists (G : SimpleGraph V) (p : ℕ) :
    pCenteredChromaticNumber G p ≠ ⊤ ↔ ∃ k : ℕ, IsPCenteredColorable G p k := by
  rw [pCenteredChromaticNumber_def]
  simp

/-- Order characterization: `pCenteredChromaticNumber G p ≤ k` if and only if `G` is
$(p, k)$-centered colorable. -/
theorem pCenteredChromaticNumber_le_iff_isPCenteredColorable (G : SimpleGraph V) (p k : ℕ) :
    pCenteredChromaticNumber G p ≤ k ↔ IsPCenteredColorable G p k :=
  iInf_nat_le_iff (fun hle h ↦ h.mono hle) k

/-- Whenever `G` admits a finite $p$-centered coloring, `(pCenteredChromaticNumber G p).toNat` is
attained. -/
theorem exists_isPCenteredColorable_pCenteredChromaticNumber_toNat {G : SimpleGraph V} {p : ℕ}
    (hex : ∃ k : ℕ, IsPCenteredColorable G p k) :
    IsPCenteredColorable G p (pCenteredChromaticNumber G p).toNat := by
  rw [pCenteredChromaticNumber_def, iInf_nat_eq_natCast_sInf hex, ENat.toNat_natCast]
  exact Nat.sInf_mem (s := {n : ℕ | IsPCenteredColorable G p n}) hex

/-- At `p = 1`, the $p$-centered chromatic number equals the ordinary chromatic number. -/
theorem pCenteredChromaticNumber_one_eq_chromaticNumber (G : SimpleGraph V) :
    pCenteredChromaticNumber G 1 = G.chromaticNumber := by
  simp only [pCenteredChromaticNumber_def, chromaticNumber_eq_biInf,
    isPCenteredColorable_one_iff_colorable, Set.mem_ofPred_eq]

/-- Monotonicity of `pCenteredChromaticNumber` in `p`: `p₁ ≤ p₂` implies
`pCenteredChromaticNumber G p₁ ≤ pCenteredChromaticNumber G p₂`. -/
@[gcongr]
theorem pCenteredChromaticNumber_mono (G : SimpleGraph V) {p₁ p₂ : ℕ} (hle : p₁ ≤ p₂) :
    pCenteredChromaticNumber G p₁ ≤ pCenteredChromaticNumber G p₂ := by
  simp only [pCenteredChromaticNumber_def, le_iInf_iff]
  exact fun k hk ↦ (hk.of_le hle).pCenteredChromaticNumber_le

/-- Monotonicity of `pCenteredChromaticNumber` under spanning subgraphs (`G₁ ≤ G₂`). -/
@[gcongr]
theorem pCenteredChromaticNumber_mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (p : ℕ) :
    pCenteredChromaticNumber G₁ p ≤ pCenteredChromaticNumber G₂ p := by
  simp only [pCenteredChromaticNumber_def, le_iInf_iff]
  exact fun k hk ↦ (hk.mono_graph hle).pCenteredChromaticNumber_le

/-- Embeddings cannot increase the $p$-centered chromatic number. -/
theorem pCenteredChromaticNumber_le_of_embedding {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ↪g G') (p : ℕ) :
    pCenteredChromaticNumber G p ≤ pCenteredChromaticNumber G' p := by
  simp only [pCenteredChromaticNumber_def, le_iInf_iff]
  exact fun k hk ↦ (hk.of_embedding e).pCenteredChromaticNumber_le

/-- Graph isomorphisms preserve `pCenteredChromaticNumber`. -/
theorem Iso.pCenteredChromaticNumber_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (p : ℕ) : pCenteredChromaticNumber G p = pCenteredChromaticNumber G' p :=
  le_antisymm (pCenteredChromaticNumber_le_of_embedding e.toEmbedding p)
    (pCenteredChromaticNumber_le_of_embedding e.symm.toEmbedding p)

/-- Exact value characterization of `pCenteredChromaticNumber G p = k` in `ℕ∞`. -/
theorem pCenteredChromaticNumber_eq_iff (G : SimpleGraph V) (p k : ℕ) :
    pCenteredChromaticNumber G p = k ↔
      IsPCenteredColorable G p k ∧ ∀ m < k, ¬ IsPCenteredColorable G p m :=
  iInf_nat_eq_iff (fun hle h ↦ h.mono hle) k

/-- Successor criterion: `pCenteredChromaticNumber G p = k + 1` if and only if `G` is
`(p, k + 1)`-centered colorable and not `(p, k)`-centered colorable. -/
theorem pCenteredChromaticNumber_eq_succ_iff (G : SimpleGraph V) (p k : ℕ) :
    pCenteredChromaticNumber G p = (k + 1 : ℕ) ↔
      IsPCenteredColorable G p (k + 1) ∧ ¬ IsPCenteredColorable G p k := by
  rw [pCenteredChromaticNumber_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 k (Nat.lt_succ_self k)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm hcol ↦ h2 (hcol.mono (Nat.lt_succ_iff.mp hm))⟩⟩

/-- Every finite graph has $p$-centered chromatic number at most `Nat.card V`. -/
theorem pCenteredChromaticNumber_le_natCard [Finite V] (G : SimpleGraph V) (p : ℕ) :
    pCenteredChromaticNumber G p ≤ Nat.card V :=
  (isPCenteredColorable_of_finite G p).pCenteredChromaticNumber_le

/-- A graph has $p$-centered chromatic number `0` if and only if its vertex type is empty. -/
@[simp]
theorem pCenteredChromaticNumber_eq_zero_iff (G : SimpleGraph V) (p : ℕ) :
    pCenteredChromaticNumber G p = 0 ↔ IsEmpty V := by
  rw [← le_zero_iff, ← Nat.cast_zero, pCenteredChromaticNumber_le_iff_isPCenteredColorable,
    isPCenteredColorable_zero_iff]

/-- On any nonempty vertex type, the $0$-centered chromatic number equals `1`. -/
@[simp]
theorem pCenteredChromaticNumber_zero_of_nonempty [Nonempty V] (G : SimpleGraph V) :
    pCenteredChromaticNumber G 0 = 1 := by
  rw [show (1 : ℕ∞) = ((0 + 1 : ℕ) : ℕ∞) by rfl, pCenteredChromaticNumber_eq_succ_iff,
    isPCenteredColorable_zero_iff, isPCenteredColorable_zero_left_iff]
  exact ⟨Or.inr le_rfl, not_isEmpty_iff.mpr inferInstance⟩

/-- On a finite graph, once `Nat.card V ≤ p`, every $p$-centered coloring is a full centered
coloring, so `pCenteredChromaticNumber G p = centeredChromaticNumber G`. -/
theorem pCenteredChromaticNumber_eq_centeredChromaticNumber_of_le [Finite V] (G : SimpleGraph V)
    {p : ℕ} (hp : Nat.card V ≤ p) :
    pCenteredChromaticNumber G p = centeredChromaticNumber G := by
  refine le_antisymm (pCenteredChromaticNumber_le_centeredChromaticNumber G p) ?_
  simp only [pCenteredChromaticNumber_def, le_iInf_iff]
  intro k ⟨φ, hφ⟩
  refine IsCenteredColorable.centeredChromaticNumber_le ⟨φ, fun H hH ↦ ?_⟩
  rcases hφ H hH with huniq | hcard
  · exact huniq
  · exfalso
    have hle : (φ '' H.verts).encard ≤ (Nat.card V : ℕ∞) := by
      calc (φ '' H.verts).encard
          ≤ H.verts.encard := Set.encard_image_le φ H.verts
        _ ≤ (Set.univ : Set V).encard := Set.encard_le_encard (Set.subset_univ _)
        _ = ENat.card V := Set.encard_univ V
        _ = Nat.card V := ENat.card_eq_coe_natCard V
    exact lt_irrefl _ (hcard.trans_le (hle.trans (Nat.cast_le.mpr hp)))

/-- For every `n : ℕ` and `1 ≤ p`, the complete graph `⊤ : SimpleGraph (Fin n)` has $p$-centered
chromatic number `n`. -/
theorem pCenteredChromaticNumber_top_fin (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    pCenteredChromaticNumber (⊤ : SimpleGraph (Fin n)) p = n := by
  refine le_antisymm ?_ ?_
  · exact (pCenteredChromaticNumber_le_iff_isPCenteredColorable _ p n).mpr
      (by simpa using isPCenteredColorable_of_finite (⊤ : SimpleGraph (Fin n)) p)
  · have h1 := pCenteredChromaticNumber_mono (⊤ : SimpleGraph (Fin n)) hp
    rw [pCenteredChromaticNumber_one_eq_chromaticNumber, chromaticNumber_top] at h1
    simpa using h1

/-- For every `n : ℕ`, the complete graph `⊤ : SimpleGraph (Fin n)` has centered chromatic
number `n`. -/
theorem centeredChromaticNumber_top_fin (n : ℕ) :
    centeredChromaticNumber (⊤ : SimpleGraph (Fin n)) = n := by
  refine le_antisymm ?_ ?_
  · simpa using centeredChromaticNumber_le_natCard (⊤ : SimpleGraph (Fin n))
  · exact (pCenteredChromaticNumber_top_fin n le_rfl).symm.trans_le
      (pCenteredChromaticNumber_le_centeredChromaticNumber _ 1)

end PCenteredChromatic

/-! ### 4. Concrete Separation Witnesses -/

section Witnesses

/-- The $4$-cycle `cycleGraph 4` admits a $(1, 2)$-centered coloring. -/
theorem isPCenteredColorable_cycleGraph_four_one_two :
    IsPCenteredColorable (cycleGraph 4) 1 2 := by
  refine ⟨fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rw [isPCenteredColoring_one_iff_isProperColoring, SimpleGraph.isProperColoring_iff]
  intro u v huv
  fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

/-- The $4$-cycle `cycleGraph 4` does not admit a $(2, 2)$-centered coloring: every proper
$2$-coloring repeats both colors across opposite vertices of the $4$-cycle. -/
theorem not_isPCenteredColorable_cycleGraph_four_two_two :
    ¬ IsPCenteredColorable (cycleGraph 4) 2 2 := by
  intro ⟨φ, hφ⟩
  have hprop : (cycleGraph 4).IsProperColoring φ := hφ.isProperColoring (by decide)
  have h01 : φ 0 ≠ φ 1 := hprop (by decide)
  have h12 : φ 1 ≠ φ 2 := hprop (by decide)
  have h23 : φ 2 ≠ φ 3 := hprop (by decide)
  have h0lt : (φ 0).1 < 2 := (φ 0).2
  have h1lt : (φ 1).1 < 2 := (φ 1).2
  have h2lt : (φ 2).1 < 2 := (φ 2).2
  have h3lt : (φ 3).1 < 2 := (φ 3).2
  have h02 : φ 0 = φ 2 := Fin.ext (by omega)
  have h13 : φ 1 = φ 3 := Fin.ext (by omega)
  have hconn : (⊤ : (cycleGraph 4).Subgraph).Connected := by
    rw [Subgraph.connected_iff']
    exact Subgraph.topIso.connected_iff.mpr (connected_cycleGraph_add_one (n := 3))
  rcases hφ ⊤ hconn with ⟨v, _, huniq⟩ | hcard
  · fin_cases v
    · exact absurd (huniq 2 (by simp) h02.symm) (by decide)
    · exact absurd (huniq 3 (by simp) h13.symm) (by decide)
    · exact absurd (huniq 0 (by simp) h02) (by decide)
    · exact absurd (huniq 1 (by simp) h13) (by decide)
  · have hle : (φ '' (⊤ : (cycleGraph 4).Subgraph).verts).encard ≤ 2 := by
      calc (φ '' (⊤ : (cycleGraph 4).Subgraph).verts).encard
          ≤ (Set.univ : Set (Fin 2)).encard := Set.encard_le_encard (Set.subset_univ _)
        _ = 2 := by simp
    exact lt_irrefl (2 : ℕ∞) (hcard.trans_le hle)

/-- The $4$-cycle `cycleGraph 4` does not admit a $2$-centered coloring. -/
theorem not_isCenteredColorable_cycleGraph_four_two :
    ¬ IsCenteredColorable (cycleGraph 4) 2 :=
  fun h ↦ not_isPCenteredColorable_cycleGraph_four_two_two (h.isPCenteredColorable 2)

/-- The $4$-cycle `cycleGraph 4` admits a full $3$-centered coloring. -/
theorem isCenteredColorable_cycleGraph_four_three :
    IsCenteredColorable (cycleGraph 4) 3 := by
  let φ : Fin 4 → Fin 3 := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1
  refine ⟨φ, fun H hH ↦ ?_⟩
  by_cases h0 : (0 : Fin 4) ∈ H.verts
  · exact ⟨0, h0, fun w _ hw ↦ by fin_cases w <;> simp_all [φ]⟩
  · by_cases h2 : (2 : Fin 4) ∈ H.verts
    · exact ⟨2, h2, fun w _ hw ↦ by fin_cases w <;> simp_all [φ]⟩
    · obtain ⟨v₀, hv₀⟩ := hH.nonempty
      refine ⟨v₀, hv₀, fun w hw _ ↦ ?_⟩
      obtain ⟨p⟩ := hH.preconnected.coe ⟨w, hw⟩ ⟨v₀, hv₀⟩
      cases p with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        rcases z with ⟨z, hz⟩
        have hadjG : (cycleGraph 4).Adj w z := H.adj_sub hadj
        have hmem13 : ∀ {x : Fin 4}, x ∈ H.verts → x = 1 ∨ x = 3 := fun {x} hx ↦ by
          have hlt := x.2
          have hx0 : x.1 ≠ 0 := fun h ↦ h0 ((Fin.ext h : x = 0) ▸ hx)
          have hx2 : x.1 ≠ 2 := fun h ↦ h2 ((Fin.ext h : x = 2) ▸ hx)
          rcases (by omega : x.1 = 1 ∨ x.1 = 3) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hmem13 hw with rfl | rfl <;> rcases hmem13 hz with rfl | rfl <;>
          exact absurd hadjG (by decide)

/-- The $4$-cycle `cycleGraph 4` admits a $(2, 3)$-centered coloring. -/
theorem isPCenteredColorable_cycleGraph_four_two_three :
    IsPCenteredColorable (cycleGraph 4) 2 3 :=
  isCenteredColorable_cycleGraph_four_three.isPCenteredColorable 2

/-- The $1$-centered chromatic number of `cycleGraph 4` is `2`. -/
theorem pCenteredChromaticNumber_cycleGraph_four_one :
    pCenteredChromaticNumber (cycleGraph 4) 1 = 2 := by
  rw [show (2 : ℕ∞) = ((1 + 1 : ℕ) : ℕ∞) by rfl, pCenteredChromaticNumber_eq_succ_iff]
  refine ⟨isPCenteredColorable_cycleGraph_four_one_two, fun h1 ↦ ?_⟩
  rw [isPCenteredColorable_one_iff_colorable] at h1
  obtain ⟨C⟩ := h1
  have h01 : C 0 ≠ C 1 := C.valid (by decide)
  exact Subsingleton.elim (C 0) (C 1) |> h01

/-- The $2$-centered chromatic number of `cycleGraph 4` is `3`. -/
theorem pCenteredChromaticNumber_cycleGraph_four_two :
    pCenteredChromaticNumber (cycleGraph 4) 2 = 3 := by
  rw [show (3 : ℕ∞) = ((2 + 1 : ℕ) : ℕ∞) by rfl, pCenteredChromaticNumber_eq_succ_iff]
  exact ⟨isPCenteredColorable_cycleGraph_four_two_three,
    not_isPCenteredColorable_cycleGraph_four_two_two⟩

/-- The full centered chromatic number of `cycleGraph 4` is `3`. -/
theorem centeredChromaticNumber_cycleGraph_four :
    centeredChromaticNumber (cycleGraph 4) = 3 := by
  rw [show (3 : ℕ∞) = ((2 + 1 : ℕ) : ℕ∞) by rfl, centeredChromaticNumber_eq_succ_iff]
  exact ⟨isCenteredColorable_cycleGraph_four_three, not_isCenteredColorable_cycleGraph_four_two⟩

/-- Concrete nontrivial witness separating `pCenteredChromaticNumber` at `p = 1` from `p = 2`. -/
theorem exists_nontrivial_pCenteredChromaticNumber_ne :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V),
      pCenteredChromaticNumber G 1 ≠ pCenteredChromaticNumber G 2 := by
  refine ⟨Fin 4, inferInstance, cycleGraph 4, ?_⟩
  rw [pCenteredChromaticNumber_cycleGraph_four_one, pCenteredChromaticNumber_cycleGraph_four_two]
  decide

end Witnesses

end PaperLib.SimpleGraph
