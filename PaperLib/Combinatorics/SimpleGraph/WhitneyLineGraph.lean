/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.LineGraph.ForbiddenSubgraphs
public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz
public import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree
public import PaperLib.Combinatorics.SimpleGraph.QuasiLine
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Line-Graph Characterization, Beineke's Forbidden Subgraphs, and Whitney's Isomorphism Theorem

Structural characterization and isomorphism theory of line graphs of simple graphs, building on
`PaperLib.SimpleGraph.IsLineGraph`, `PaperLib.SimpleGraph.Iso.isLineGraph_iff`,
`PaperLib.SimpleGraph.IsLineGraph.induce`, `PaperLib.SimpleGraph.isLineGraph_bot`, and
`PaperLib.SimpleGraph.isLineGraph_of_iso_lineGraph` from
`PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz` and
`PaperLib.SimpleGraph.IsLineGraph.isClawFree` from
`PaperLib.Combinatorics.SimpleGraph.LineGraph.ForbiddenSubgraphs`:

1. **Hereditary & finite bounds**: `IsLineGraph.of_embedding`, `IsLineGraph.isQuasiLine`,
   `disjointPairsGraph` (explicit matching witness for `⊥`), and the finite-vertex bound
   `isLineGraph_iff_exists_fin` (`n ≤ 2 * Fintype.card W`).
2. **Beineke's nine forbidden subgraphs**: `triangle_in_lineGraph`, `diamond_in_lineGraph`,
   `beinekeForbiddenGraph` (`K_{1,3}`, `L₂`, `L₃`, `L₄`, `L₇`, `L₅`, `L₈`, `L₉ = W₆`, `L₆`), and
   `IsLineGraph.isEmpty_embedding_beinekeForbiddenGraph`.
3. **Clique classification & Whitney's theorem**: `isClique_lineGraph_cases` and
   `Connected.iso_or_triangle_star_of_lineGraph_iso` (`G₁ ≃g G₂` outside `{K₃, K_{1,3}}`), plus
   `Connected.iso_of_lineGraph_iso`, `Connected.iso_of_lineGraph_iso_of_four_le_card_edgeSet`, and
   `Connected.iso_of_lineGraph_iso_of_five_le_card`.
4. **Witnesses**: `(completeGraph (Fin 3)).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph`,
   `IsEmpty (completeGraph (Fin 3) ≃g starGraph 0)`, and `beinekeForbiddenGraph_edge_counts`.

## Main declarations

- **Hereditary closure & matching witness**: `IsLineGraph.of_embedding`,
  `IsLineGraph.isQuasiLine`, `disjointPairsGraph`, `disjointPairsGraph_def`,
  `disjointPairsGraph_adj`, `isoLineGraphDisjointPairs`, `isoLineGraphDisjointPairs_apply_coe`,
  `exists_fin_two_mul_lineGraph_iso_bot`, `isLineGraph_bot_fin`, `isLineGraph_iff_exists_fin`
  (re-exporting `PaperLib.SimpleGraph.IsLineGraph`, its isomorphism/induce/edgeless API from
  `PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz`, and
  `PaperLib.SimpleGraph.IsLineGraph.isClawFree` from
  `PaperLib.Combinatorics.SimpleGraph.LineGraph.ForbiddenSubgraphs`).
- **Forbidden subgraphs**: `triangle_in_lineGraph`, `diamond_in_lineGraph`, `fromPairList`,
  `beinekeL2Graph`, `beinekeL4Graph`, `beinekeL5Graph`, `beinekeL6Graph`, `beinekeL7Graph`,
  `beinekeL8Graph`, `beinekeL9Graph`, `beinekeForbiddenGraph`, `wheelGraphFiveIsoBeinekeL9`,
  `isEmpty_embedding_beinekeForbiddenGraph_lineGraph`,
  `IsLineGraph.isEmpty_embedding_beinekeForbiddenGraph`,
  `not_isLineGraph_of_embedding_beinekeForbiddenGraph`.
- **Whitney's theorem**: `isClique_lineGraph_cases_of_nonempty`, `isClique_lineGraph_cases`,
  `isoOfIncidentEdgeSetEq`, `Connected.iso_or_triangle_star_of_lineGraph_iso`,
  `Connected.iso_of_lineGraph_iso`, `Connected.iso_of_lineGraph_iso_of_four_le_card_edgeSet`,
  `Connected.iso_of_lineGraph_iso_of_five_le_card`, `lineGraphCompleteThreeIsoTop`,
  `lineGraphCompleteThreeIsoStarFour`, `isEmpty_iso_completeGraph_three_starGraph_four`,
  `whitney_triangle_star_witness`, `not_isLineGraph_beinekeForbiddenGraph`,
  `beinekeForbiddenGraph_edge_counts` (all in `SimpleGraph`).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Hereditary Closure, Matching Realization, and Finite-Vertex Bound -/

section LineGraphPredicate
/-- Every induced subgraph (via a graph embedding) of a line graph is a line graph. -/
theorem IsLineGraph.of_embedding.{u} {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hH₂ : PaperLib.SimpleGraph.IsLineGraph H₂) (f : H₁ ↪g H₂) :
    PaperLib.SimpleGraph.IsLineGraph H₁ := by
  obtain ⟨V, G, ⟨ψ⟩⟩ := hH₂; let g : H₁ ↪g G.lineGraph := f.trans ψ.toEmbedding
  exact ⟨V, fromEdgeSet (Subtype.val '' Set.range g),
    ⟨g.isoInduceRange.trans (lineGraphInduceIso G (Set.range g)).symm⟩⟩
/-- Every line graph is quasi-line. -/
theorem IsLineGraph.isQuasiLine.{u} {W : Type u} {H : SimpleGraph W}
    (hH : PaperLib.SimpleGraph.IsLineGraph H) : H.IsQuasiLine := by
  obtain ⟨V, G, ⟨φ⟩⟩ := hH; exact φ.isQuasiLine_iff.mpr (isQuasiLine_lineGraph G)
/-- The `1`-regular matching graph on `W × Bool` with edges `{(w, false), (w, true)}`. -/
def disjointPairsGraph (W : Type*) : SimpleGraph (W × Bool) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ h rfl⟩
/-- Definitional expansion of `SimpleGraph.disjointPairsGraph`. -/
theorem disjointPairsGraph_def (W : Type*) (p q : W × Bool) :
    (disjointPairsGraph W).Adj p q = (p.1 = q.1 ∧ p.2 ≠ q.2) := rfl
/-- Adjacency characterization for `SimpleGraph.disjointPairsGraph`. -/
@[simp, grind =]
theorem disjointPairsGraph_adj (W : Type*) (p q : W × Bool) :
    (disjointPairsGraph W).Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := Iff.rfl
/-- Canonical isomorphism `(⊥ : SimpleGraph W) ≃g (disjointPairsGraph W).lineGraph`. -/
noncomputable def isoLineGraphDisjointPairs (W : Type*) :
    (⊥ : SimpleGraph W) ≃g (disjointPairsGraph W).lineGraph where
  toFun w := ⟨s((w, false), (w, true)), ⟨rfl, Bool.false_ne_true⟩⟩
  invFun e := e.1.out.1.1
  left_inv w := by
    rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s((w, false), (w, true))) with h | h <;>
      exact congrArg Prod.fst h
  right_inv e := by
    apply Subtype.ext
    have hadj : (disjointPairsGraph W).Adj e.1.out.1 e.1.out.2 := by
      rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact e.2
    rcases hadj with ⟨h1, h2⟩; rcases e with ⟨z, hz⟩; dsimp only at h1 h2 ⊢
    cases hb1 : z.out.1.2 <;> cases hb2 : z.out.2.2
    · exact absurd (hb1.trans hb2.symm) h2
    · have hp1 : z.out.1 = (z.out.1.1, false) := Prod.ext rfl hb1
      have hp2 : z.out.2 = (z.out.1.1, true) := Prod.ext h1.symm hb2
      rw [← hp1, ← hp2, Sym2.mk_fst_out_snd_out]
    · have hp1 : z.out.1 = (z.out.1.1, true) := Prod.ext rfl hb1
      have hp2 : z.out.2 = (z.out.1.1, false) := Prod.ext h1.symm hb2
      rw [Sym2.eq_swap, ← hp1, ← hp2, Sym2.mk_fst_out_snd_out]
    · exact absurd (hb1.trans hb2.symm) h2
  map_rel_iff' {w₁ w₂} := by
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    refine ⟨fun hne ↦ ?_, False.elim⟩
    obtain ⟨hne', p, hp1, hp2⟩ := lineGraph_adj_iff_exists.mp hne
    have h1 : p.1 = w₁ := by rcases Sym2.mem_iff.mp hp1 with rfl | rfl <;> rfl
    have h2 : p.1 = w₂ := by rcases Sym2.mem_iff.mp hp2 with rfl | rfl <;> rfl
    subst h1; subst h2; exact hne' rfl
/-- Evaluation of `SimpleGraph.isoLineGraphDisjointPairs` on underlying unordered pairs. -/
@[simp]
theorem isoLineGraphDisjointPairs_apply_coe (W : Type*) (w : W) :
    (isoLineGraphDisjointPairs W w).1 = s((w, false), (w, true)) := rfl
/-- Realization of `⊥ : SimpleGraph (Fin n)` as a line graph on `Fin (2 * n)`. -/
theorem exists_fin_two_mul_lineGraph_iso_bot (n : ℕ) :
    ∃ G : SimpleGraph (Fin (2 * n)), Nonempty ((⊥ : SimpleGraph (Fin n)) ≃g G.lineGraph) := by
  let e : Fin n × Bool ≃ Fin (2 * n) :=
    (Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans
      ((Equiv.prodComm (Fin n) (Fin 2)).trans finProdFinEquiv)
  refine ⟨(disjointPairsGraph (Fin n)).map e.toEmbedding,
    ⟨(isoLineGraphDisjointPairs (Fin n)).trans (Iso.map e _).lineGraph⟩⟩
/-- Every finite edgeless graph `⊥ : SimpleGraph (Fin n)` is a line graph. -/
theorem isLineGraph_bot_fin (n : ℕ) : PaperLib.SimpleGraph.IsLineGraph (⊥ : SimpleGraph (Fin n)) :=
  PaperLib.SimpleGraph.isLineGraph_bot
private lemma exists_quotient_lineGraph_iso.{u, v} {W : Type u} {V : Type v}
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ≃g G.lineGraph) :
    ∃ (V₀ : Type u) (G₀ : SimpleGraph V₀),
      (∃ f : W × Bool → V₀, Function.Surjective f) ∧ Nonempty (H ≃g G₀.lineGraph) := by
  classical
  let g : W × Bool → V := fun p ↦ if p.2 then (φ p.1).1.out.1 else (φ p.1).1.out.2
  let V₀ : Type u := Quotient (Setoid.ker g)
  let ι : V₀ → V := Quotient.lift g (fun _ _ h ↦ h)
  have hι_inj : Function.Injective ι := by rintro ⟨a⟩ ⟨b⟩ h; exact Quotient.sound h
  have hι_range : Set.range ι = G.support := by
    ext x; constructor
    · rintro ⟨⟨w, b⟩, rfl⟩
      have hadj : G.Adj (φ w).1.out.1 (φ w).1.out.2 := by
        rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact (φ w).2
      cases b with | false => exact ⟨_, hadj.symm⟩ | true => exact ⟨_, hadj⟩
    · rintro ⟨y, hadj⟩
      let w := φ.symm ⟨s(x, y), hadj⟩
      have hx : x ∈ (φ w).1 := by
        rw [φ.apply_symm_apply ⟨s(x, y), hadj⟩]; exact Sym2.mem_mk_left x y
      rw [← Sym2.mk_fst_out_snd_out (φ w).1] at hx
      rcases Sym2.mem_iff.mp hx with h | h
      exacts [⟨Quotient.mk _ (w, true), h.symm⟩, ⟨Quotient.mk _ (w, false), h.symm⟩]
  let G₀ : SimpleGraph V₀ := G.comap ι
  let emb : G₀ ↪g G := Embedding.comap ⟨ι, hι_inj⟩ G
  let f_emb : G₀.lineGraph ↪g G.lineGraph := emb.toCopy.toLineGraphEmbedding
  have hsurj : Function.Surjective f_emb := by
    rintro ⟨z, hz⟩; revert hz
    refine Sym2.ind (fun x y hxy ↦ ?_) z
    have hx : x ∈ Set.range ι := hι_range.symm ▸ ⟨y, hxy⟩
    have hy : y ∈ Set.range ι := hι_range.symm ▸ ⟨x, hxy.symm⟩
    obtain ⟨x₀, rfl⟩ := hx; obtain ⟨y₀, rfl⟩ := hy
    exact ⟨⟨s(x₀, y₀), hxy⟩, rfl⟩
  let iso₀ : G₀.lineGraph ≃g G.lineGraph :=
    { toEquiv := Equiv.ofBijective f_emb ⟨f_emb.injective, hsurj⟩,
      map_rel_iff' := f_emb.map_rel_iff' }
  exact ⟨V₀, G₀, ⟨Quotient.mk'', Quotient.mk''_surjective⟩, ⟨φ.trans iso₀.symm⟩⟩
/-- **Finite-vertex bound**: `H` on `W` is a line graph iff `H ≃g G.lineGraph` (`n ≤ 2 |W|`). -/
theorem isLineGraph_iff_exists_fin.{u} {W : Type u} [Fintype W] (H : SimpleGraph W) :
    PaperLib.SimpleGraph.IsLineGraph H ↔ ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      n ≤ 2 * Fintype.card W ∧ Nonempty (H ≃g G.lineGraph) := by
  constructor
  · rintro ⟨V, G, ⟨φ⟩⟩; classical
    obtain ⟨V₀, G₀, ⟨f, hf_surj⟩, ⟨iso₀⟩⟩ := exists_quotient_lineGraph_iso φ
    have : Fintype V₀ := Fintype.ofSurjective f hf_surj
    have hcard : Fintype.card V₀ ≤ 2 * Fintype.card W := by
      calc Fintype.card V₀ ≤ Fintype.card (W × Bool) := Fintype.card_le_of_surjective f hf_surj
        _ = 2 * Fintype.card W := by simp [Nat.mul_comm]
    exact ⟨Fintype.card V₀, G₀.overFin rfl, hcard, ⟨iso₀.trans (G₀.overFinIso rfl).lineGraph⟩⟩
  · rintro ⟨n, G, _, ⟨φ⟩⟩
    exact ⟨ULift.{u} (Fin n), G.comap Equiv.ulift, ⟨φ.trans (Iso.comap _ G).lineGraph.symm⟩⟩

end LineGraphPredicate

/-! ### 2. Structural Motifs and Beineke's Nine Forbidden Induced Subgraphs -/

section BeinekeForbidden
private lemma eq_sym2_of_adj_star_not_mem {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ e : G.edgeSet} {v x y : V} (hxy : x ≠ y)
    (he1 : e₁.1 = s(v, x)) (he2 : e₂.1 = s(v, y))
    (hv : v ∉ e.1) (h1 : G.lineGraph.Adj e e₁) (h2 : G.lineGraph.Adj e e₂) :
    e.1 = s(x, y) := by
  obtain ⟨_, a, ha, ha1⟩ := lineGraph_adj_iff_exists.mp h1
  obtain ⟨_, b, hb, hb2⟩ := lineGraph_adj_iff_exists.mp h2
  have hx : x ∈ e.1 := by
    rcases Sym2.mem_iff.mp (he1 ▸ ha1) with rfl | rfl; exacts [absurd ha hv, ha]
  have hy : y ∈ e.1 := by
    rcases Sym2.mem_iff.mp (he2 ▸ hb2) with rfl | rfl; exacts [absurd hb hv, hb]
  exact (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
/-- **Triangle dichotomy in line graphs**: any three pairwise adjacent vertices in `G.lineGraph`
either share a common endpoint in `G` or form the three edges of a triangle in `G`. -/
theorem triangle_in_lineGraph {V : Type*} {G : SimpleGraph V} {e₁ e₂ e₃ : G.edgeSet}
    (h12 : G.lineGraph.Adj e₁ e₂) (h13 : G.lineGraph.Adj e₁ e₃) (h23 : G.lineGraph.Adj e₂ e₃) :
    (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) ∧ v ∈ (e₃ : Sym2 V)) ∨
      ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        (e₁ : Sym2 V) = s(x, y) ∧ (e₂ : Sym2 V) = s(y, z) ∧ (e₃ : Sym2 V) = s(z, x) := by
  obtain ⟨hne12, v, hv1, hv2⟩ := lineGraph_adj_iff_exists.mp h12
  by_cases hv3 : v ∈ (e₃ : Sym2 V)
  · exact Or.inl ⟨v, hv1, hv2, hv3⟩
  · right; let x : V := hv1.other; let y : V := hv2.other
    have hx1 : s(v, x) = e₁.1 := Sym2.other_spec hv1
    have hy2 : s(v, y) = e₂.1 := Sym2.other_spec hv2
    have hxv : x ≠ v := Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e₁.2) hv1
    have hyv : y ≠ v := Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e₂.2) hv2
    have hxy : x ≠ y := fun h ↦ hne12 (Subtype.ext (hx1.symm.trans (h ▸ hy2)))
    have he3 := eq_sym2_of_adj_star_not_mem hxy hx1.symm hy2.symm hv3 h13.symm h23.symm
    exact ⟨x, v, y, hxv, hyv.symm, hxy, hx1.symm.trans Sym2.eq_swap, hy2.symm,
      he3.trans Sym2.eq_swap⟩
/-- **Diamond structure in line graphs**: any induced diamond in `G.lineGraph` (`e₁, e₂` adjacent,
`e₀, e₃` both adjacent to `e₁, e₂` and non-adjacent to each other) has `e₁ = s(v, x)`,
`e₂ = s(v, y)`, and `{e₀, e₃} = {s(v, z), s(x, y)}` for distinct `v, x, y, z : V`. -/
theorem diamond_in_lineGraph {V : Type*} {G : SimpleGraph V} {e₀ e₁ e₂ e₃ : G.edgeSet}
    (h01 : G.lineGraph.Adj e₀ e₁) (h02 : G.lineGraph.Adj e₀ e₂)
    (h12 : G.lineGraph.Adj e₁ e₂) (h13 : G.lineGraph.Adj e₁ e₃) (h23 : G.lineGraph.Adj e₂ e₃)
    (hne03 : e₀ ≠ e₃) (hn03 : ¬ G.lineGraph.Adj e₀ e₃) :
    ∃ v x y z : V, v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (e₁ : Sym2 V) = s(v, x) ∧ (e₂ : Sym2 V) = s(v, y) ∧
      (((e₀ : Sym2 V) = s(v, z) ∧ (e₃ : Sym2 V) = s(x, y)) ∨
        ((e₀ : Sym2 V) = s(x, y) ∧ (e₃ : Sym2 V) = s(v, z))) := by
  have hdisj : ∀ u : V, u ∈ e₀.1 → u ∈ e₃.1 → False :=
    fun u hu0 hu3 ↦ hn03 (lineGraph_adj_iff_exists.mpr ⟨hne03, u, hu0, hu3⟩)
  rcases triangle_in_lineGraph h01 h02 h12 with
    ⟨v, hv0, hv1, hv2⟩ | ⟨a, b, c, hab, hbc, hca, he0, he1, he2⟩
  · let z : V := hv0.other; let x : V := hv1.other; let y : V := hv2.other
    have hz0 : s(v, z) = e₀.1 := Sym2.other_spec hv0
    have hx1 : s(v, x) = e₁.1 := Sym2.other_spec hv1
    have hy2 : s(v, y) = e₂.1 := Sym2.other_spec hv2
    have hxy : x ≠ y := fun h ↦ h12.ne (Subtype.ext (hx1.symm.trans (h ▸ hy2)))
    have he3 := eq_sym2_of_adj_star_not_mem hxy hx1.symm hy2.symm
      (fun hv3 ↦ hdisj v hv0 hv3) h13.symm h23.symm
    exact ⟨v, x, y, z, (Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e₁.2) hv1).symm,
      (Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e₂.2) hv2).symm,
      (Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e₀.2) hv0).symm, hxy,
      fun h ↦ hdisj x (h ▸ (hz0 ▸ Sym2.mem_mk_right v z)) (he3 ▸ Sym2.mem_mk_left x y),
      fun h ↦ hdisj y (h ▸ (hz0 ▸ Sym2.mem_mk_right v z)) (he3 ▸ Sym2.mem_mk_right x y),
      hx1.symm, hy2.symm, Or.inl ⟨hz0.symm, he3⟩⟩
  · have hb3 : b ∉ e₃.1 := fun hb3 ↦ hdisj b (he0 ▸ Sym2.mem_mk_right a b) hb3
    obtain ⟨_, p, hp1, hp3⟩ := lineGraph_adj_iff_exists.mp h13
    have hc3 : c ∈ e₃.1 := by
      rcases Sym2.mem_iff.mp (he1 ▸ hp1) with rfl | rfl; exacts [absurd hp3 hb3, hp3]
    let z : V := hc3.other; have hz3 : s(c, z) = e₃.1 := Sym2.other_spec hc3
    exact ⟨c, b, a, z, hbc.symm, hca.symm,
      (Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e₃.2) hc3).symm, hab.symm,
      fun h ↦ hdisj b (he0 ▸ Sym2.mem_mk_right a b) (h ▸ (hz3 ▸ Sym2.mem_mk_right c z)),
      fun h ↦ hdisj a (he0 ▸ Sym2.mem_mk_left a b) (h ▸ (hz3 ▸ Sym2.mem_mk_right c z)),
      he1.trans Sym2.eq_swap, he2, Or.inr ⟨he0.trans Sym2.eq_swap, hz3.symm⟩⟩
/-- Simple graph on `Fin n` constructed from a list of endpoint pairs. -/
def fromPairList {n : ℕ} (pairs : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ pairs ∨ (v, u) ∈ pairs)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩
/-- Definitional expansion of `SimpleGraph.fromPairList`. -/
theorem fromPairList_def {n : ℕ} (pairs : List (Fin n × Fin n)) (u v : Fin n) :
    (fromPairList pairs).Adj u v = (u ≠ v ∧ ((u, v) ∈ pairs ∨ (v, u) ∈ pairs)) := rfl
/-- Adjacency characterization for `SimpleGraph.fromPairList`. -/
@[simp, grind =]
theorem fromPairList_adj {n : ℕ} (pairs : List (Fin n × Fin n)) (u v : Fin n) :
    (fromPairList pairs).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ pairs ∨ (v, u) ∈ pairs) := Iff.rfl
instance instDecidableRelFromPairListAdj {n : ℕ} (pairs : List (Fin n × Fin n)) :
    DecidableRel (fromPairList pairs).Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
/-- Beineke's forbidden graph `L₂` (`K₅ - (P₃ ⊔ K₂)`, 5 vertices, 7 edges). -/
def beinekeL2Graph : SimpleGraph (Fin 5) :=
  fromPairList [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (3, 4)]
/-- Definitional expansion of `SimpleGraph.beinekeL2Graph`. -/
theorem beinekeL2Graph_def :
    beinekeL2Graph = fromPairList [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (3, 4)] := rfl
instance instDecidableRelBeinekeL2GraphAdj : DecidableRel beinekeL2Graph.Adj :=
  instDecidableRelFromPairListAdj _
/-- Beineke's forbidden graph `L₄` (6 vertices, 7 edges): diamond with two pendant leaves. -/
def beinekeL4Graph : SimpleGraph (Fin 6) :=
  fromPairList [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (3, 5)]
/-- Definitional expansion of `SimpleGraph.beinekeL4Graph`. -/
theorem beinekeL4Graph_def :
    beinekeL4Graph = fromPairList [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (3, 5)] := rfl
instance instDecidableRelBeinekeL4GraphAdj : DecidableRel beinekeL4Graph.Adj :=
  instDecidableRelFromPairListAdj _
/-- Beineke's forbidden graph `L₅` (6 vertices, 9 edges): `K₄` plus triangle plus pendant leaf. -/
def beinekeL5Graph : SimpleGraph (Fin 6) :=
  fromPairList [(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (2, 4), (1, 3), (2, 3), (3, 5)]
/-- Definitional expansion of `SimpleGraph.beinekeL5Graph`. -/
theorem beinekeL5Graph_def : beinekeL5Graph =
    fromPairList [(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (2, 4), (1, 3), (2, 3), (3, 5)] := rfl
instance instDecidableRelBeinekeL5GraphAdj : DecidableRel beinekeL5Graph.Adj :=
  instDecidableRelFromPairListAdj _
/-- Beineke's forbidden graph `L₆` (`K₆ - C₄`, 6 vertices, 11 edges). -/
def beinekeL6Graph : SimpleGraph (Fin 6) :=
  fromPairList [(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (2, 4),
    (1, 3), (1, 5), (2, 3), (2, 5), (3, 5)]
/-- Definitional expansion of `SimpleGraph.beinekeL6Graph`. -/
theorem beinekeL6Graph_def : beinekeL6Graph =
    fromPairList [(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (2, 4),
      (1, 3), (1, 5), (2, 3), (2, 5), (3, 5)] := rfl
instance instDecidableRelBeinekeL6GraphAdj : DecidableRel beinekeL6Graph.Adj :=
  instDecidableRelFromPairListAdj _
/-- Beineke's forbidden graph `L₇` (6 vertices, 8 edges): diamond bridged by `P₄`. -/
def beinekeL7Graph : SimpleGraph (Fin 6) :=
  fromPairList [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (4, 5), (5, 3)]
/-- Definitional expansion of `SimpleGraph.beinekeL7Graph`. -/
theorem beinekeL7Graph_def : beinekeL7Graph =
    fromPairList [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (4, 5), (5, 3)] := rfl
instance instDecidableRelBeinekeL7GraphAdj : DecidableRel beinekeL7Graph.Adj :=
  instDecidableRelFromPairListAdj _
/-- Beineke's forbidden graph `L₈` (6 vertices, 9 edges): two triangles joined by three edges. -/
def beinekeL8Graph : SimpleGraph (Fin 6) :=
  fromPairList [(0, 1), (0, 3), (1, 3), (2, 4), (2, 5), (4, 5), (0, 2), (2, 3), (3, 5)]
/-- Definitional expansion of `SimpleGraph.beinekeL8Graph`. -/
theorem beinekeL8Graph_def : beinekeL8Graph =
    fromPairList [(0, 1), (0, 3), (1, 3), (2, 4), (2, 5), (4, 5), (0, 2), (2, 3), (3, 5)] := rfl
instance instDecidableRelBeinekeL8GraphAdj : DecidableRel beinekeL8Graph.Adj :=
  instDecidableRelFromPairListAdj _
/-- Beineke's forbidden graph `L₉` (`W₆ = K₁ + C₅`, 6 vertices, 10 edges). -/
def beinekeL9Graph : SimpleGraph (Fin 6) :=
  fromPairList [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
/-- Definitional expansion of `SimpleGraph.beinekeL9Graph`. -/
theorem beinekeL9Graph_def : beinekeL9Graph = fromPairList [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4),
      (0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] := rfl
instance instDecidableRelBeinekeL9GraphAdj : DecidableRel beinekeL9Graph.Adj :=
  instDecidableRelFromPairListAdj _
/-- **Beineke's nine minimal non-line-graphs** (`K_{1,3}, L₂, K₅-e, L₄, L₇, L₅, L₈, W₆, K₆-C₄`). -/
def beinekeForbiddenGraph : Fin 9 → Σ n : ℕ, SimpleGraph (Fin n)
  | 0 => ⟨4, starGraph 0⟩ | 1 => ⟨5, beinekeL2Graph⟩ | 2 => ⟨5, k5MinusEdgeGraph⟩
  | 3 => ⟨6, beinekeL4Graph⟩ | 4 => ⟨6, beinekeL7Graph⟩ | 5 => ⟨6, beinekeL5Graph⟩
  | 6 => ⟨6, beinekeL8Graph⟩ | 7 => ⟨6, beinekeL9Graph⟩ | 8 => ⟨6, beinekeL6Graph⟩
/-- Definitional expansion of `SimpleGraph.beinekeForbiddenGraph`. -/
theorem beinekeForbiddenGraph_def (i : Fin 9) : beinekeForbiddenGraph i = match i with
  | 0 => ⟨4, starGraph 0⟩ | 1 => ⟨5, beinekeL2Graph⟩ | 2 => ⟨5, k5MinusEdgeGraph⟩
  | 3 => ⟨6, beinekeL4Graph⟩ | 4 => ⟨6, beinekeL7Graph⟩ | 5 => ⟨6, beinekeL5Graph⟩
  | 6 => ⟨6, beinekeL8Graph⟩ | 7 => ⟨6, beinekeL9Graph⟩ | 8 => ⟨6, beinekeL6Graph⟩ := by
  fin_cases i <;> rfl
@[simp] theorem beinekeForbiddenGraph_zero : beinekeForbiddenGraph 0 = ⟨4, starGraph 0⟩ := rfl
@[simp] theorem beinekeForbiddenGraph_one : beinekeForbiddenGraph 1 = ⟨5, beinekeL2Graph⟩ := rfl
@[simp] theorem beinekeForbiddenGraph_two : beinekeForbiddenGraph 2 = ⟨5, k5MinusEdgeGraph⟩ := rfl
@[simp] theorem beinekeForbiddenGraph_three : beinekeForbiddenGraph 3 = ⟨6, beinekeL4Graph⟩ := rfl
@[simp] theorem beinekeForbiddenGraph_four : beinekeForbiddenGraph 4 = ⟨6, beinekeL7Graph⟩ := rfl
@[simp] theorem beinekeForbiddenGraph_five : beinekeForbiddenGraph 5 = ⟨6, beinekeL5Graph⟩ := rfl
@[simp] theorem beinekeForbiddenGraph_six : beinekeForbiddenGraph 6 = ⟨6, beinekeL8Graph⟩ := rfl
@[simp] theorem beinekeForbiddenGraph_seven : beinekeForbiddenGraph 7 = ⟨6, beinekeL9Graph⟩ := rfl
@[simp] theorem beinekeForbiddenGraph_eight : beinekeForbiddenGraph 8 = ⟨6, beinekeL6Graph⟩ := rfl
/-- Explicit isomorphism identifying `wheelGraph 5` with `beinekeL9Graph`. -/
def wheelGraphFiveIsoBeinekeL9 : wheelGraph 5 ≃g beinekeL9Graph where
  toFun | none => 5 | some i => i.castSucc
  invFun j := if h : j.1 < 5 then some ⟨j.1, h⟩ else none
  left_inv x := by cases x <;> simp
  right_inv j := by fin_cases j <;> simp
  map_rel_iff' {x y} := by
    rcases x with _ | i <;> rcases y with _ | j
    exacts [by decide, by fin_cases j <;> decide, by fin_cases i <;> decide,
      by fin_cases i <;> fin_cases j <;> decide]
@[simp] theorem wheelGraphFiveIsoBeinekeL9_apply_none : wheelGraphFiveIsoBeinekeL9 none = 5 := rfl
@[simp] theorem wheelGraphFiveIsoBeinekeL9_apply_some (i : Fin 5) :
    wheelGraphFiveIsoBeinekeL9 (some i) = i.castSucc := rfl
private lemma not_adj_of_mem_edge {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G.lineGraph) {a b : W} (hab : a ≠ b) (hnadj : ¬ H.Adj a b)
    {u : V} (ha : u ∈ (f a).1) (hb : u ∈ (f b).1) : False :=
  hnadj (f.map_adj_iff.mp (lineGraph_adj_iff_exists.mpr ⟨f.injective.ne hab, u, ha, hb⟩))
private lemma isEmpty_embedding_star_four_lineGraph {V : Type*} (G : SimpleGraph V) :
    IsEmpty (starGraph (0 : Fin 4) ↪g G.lineGraph) := by
  classical
  refine ⟨fun f ↦ ?_⟩
  have hcf := (isClawFree_iff _).mp (isClawFree_lineGraph G)
  let t : Finset G.edgeSet := {f 1, f 2, f 3}
  have ht : ∀ {e}, e ∈ (t : Set G.edgeSet) ↔ e = f 1 ∨ e = f 2 ∨ e = f 3 := by simp [t]
  refine hcf (f 0) t (fun x hx ↦ ?_) ⟨fun x hx y hy hxy hadj ↦ ?_, ?_⟩
  · rcases ht.mp hx with rfl | rfl | rfl <;> exact f.map_adj_iff.mpr (by decide)
  · rcases ht.mp hx with rfl | rfl | rfl <;> rcases ht.mp hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact (by decide : ¬ (starGraph (0 : Fin 4)).Adj _ _) (f.map_adj_iff.mp hadj)
  · have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
    have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
    have h23 : f 2 ≠ f 3 := f.injective.ne (by decide)
    simp [t, h12, h13, h23]
private lemma isEmpty_embedding_beinekeL2_lineGraph {V : Type*} (G : SimpleGraph V) :
    IsEmpty (beinekeL2Graph ↪g G.lineGraph) := by
  refine ⟨fun f ↦ ?_⟩
  have hadj : ∀ {a b : Fin 5}, beinekeL2Graph.Adj a b → G.lineGraph.Adj (f a) (f b) :=
    fun h ↦ f.map_adj_iff.mpr h
  obtain ⟨v, x, y, _, _, _, _, _, _, _, hf1, hf2, h03⟩ := diamond_in_lineGraph
    (hadj (by decide : beinekeL2Graph.Adj 0 1)) (hadj (by decide : beinekeL2Graph.Adj 0 2))
    (hadj (by decide : beinekeL2Graph.Adj 1 2)) (hadj (by decide : beinekeL2Graph.Adj 1 3))
    (hadj (by decide : beinekeL2Graph.Adj 2 3))
    (f.injective.ne (by decide : (0 : Fin 5) ≠ 3))
    (fun h ↦ (by decide : ¬ beinekeL2Graph.Adj 0 3) (f.map_adj_iff.mp h))
  obtain ⟨a, ha4, hfa⟩ : ∃ a : Fin 5, beinekeL2Graph.Adj a 4 ∧ (f a : Sym2 V) = s(x, y) := by
    rcases h03 with ⟨_, hf3⟩ | ⟨hf0, _⟩; exacts [⟨3, by decide, hf3⟩, ⟨0, by decide, hf0⟩]
  obtain ⟨_, w, hwa, hw4⟩ := lineGraph_adj_iff_exists.mp (hadj ha4)
  rcases Sym2.mem_iff.mp (hfa ▸ hwa) with rfl | rfl
  · exact not_adj_of_mem_edge f (by decide) (by decide : ¬ beinekeL2Graph.Adj 1 4)
      (hf1 ▸ Sym2.mem_mk_right v w) hw4
  · exact not_adj_of_mem_edge f (by decide) (by decide : ¬ beinekeL2Graph.Adj 2 4)
      (hf2 ▸ Sym2.mem_mk_right v w) hw4
private lemma isEmpty_embedding_diamond_pendants {V : Type*} (G : SimpleGraph V)
    (H : SimpleGraph (Fin 6))
    (h01 : H.Adj 0 1) (h02 : H.Adj 0 2) (h12 : H.Adj 1 2) (h13 : H.Adj 1 3) (h23 : H.Adj 2 3)
    (hn03 : ¬ H.Adj 0 3) (h04 : H.Adj 0 4) (hn14 : ¬ H.Adj 1 4) (hn24 : ¬ H.Adj 2 4)
    (h35 : H.Adj 3 5) (hn15 : ¬ H.Adj 1 5) (hn25 : ¬ H.Adj 2 5) :
    IsEmpty (H ↪g G.lineGraph) := by
  refine ⟨fun f ↦ ?_⟩
  have hadj : ∀ {a b : Fin 6}, H.Adj a b → G.lineGraph.Adj (f a) (f b) :=
    fun h ↦ f.map_adj_iff.mpr h
  obtain ⟨v, x, y, _, _, _, _, _, _, _, hf1, hf2, h03⟩ := diamond_in_lineGraph
    (hadj h01) (hadj h02) (hadj h12) (hadj h13) (hadj h23)
    (f.injective.ne (by decide : (0 : Fin 6) ≠ 3)) (fun h ↦ hn03 (f.map_adj_iff.mp h))
  rcases h03 with ⟨_, hf3⟩ | ⟨hf0, _⟩
  · obtain ⟨_, w, hw3, hw5⟩ := lineGraph_adj_iff_exists.mp (hadj h35)
    rcases Sym2.mem_iff.mp (hf3 ▸ hw3) with rfl | rfl
    · exact not_adj_of_mem_edge f (by decide) hn15 (hf1 ▸ Sym2.mem_mk_right v w) hw5
    · exact not_adj_of_mem_edge f (by decide) hn25 (hf2 ▸ Sym2.mem_mk_right v w) hw5
  · obtain ⟨_, w, hw0, hw4⟩ := lineGraph_adj_iff_exists.mp (hadj h04)
    rcases Sym2.mem_iff.mp (hf0 ▸ hw0) with rfl | rfl
    · exact not_adj_of_mem_edge f (by decide) hn14 (hf1 ▸ Sym2.mem_mk_right v w) hw4
    · exact not_adj_of_mem_edge f (by decide) hn24 (hf2 ▸ Sym2.mem_mk_right v w) hw4
private lemma isEmpty_embedding_beinekeL5_lineGraph {V : Type*} (G : SimpleGraph V) :
    IsEmpty (beinekeL5Graph ↪g G.lineGraph) := by
  refine ⟨fun f ↦ ?_⟩
  have hadj : ∀ {a b : Fin 6}, beinekeL5Graph.Adj a b → G.lineGraph.Adj (f a) (f b) :=
    fun h ↦ f.map_adj_iff.mpr h
  obtain ⟨v, hv0, hv1, hv2, _⟩ := lineGraph_four_adj_exists_mem
    (hadj (by decide : beinekeL5Graph.Adj 0 1)) (hadj (by decide : beinekeL5Graph.Adj 0 2))
    (hadj (by decide : beinekeL5Graph.Adj 0 4)) (hadj (by decide : beinekeL5Graph.Adj 1 2))
    (hadj (by decide : beinekeL5Graph.Adj 1 4)) (hadj (by decide : beinekeL5Graph.Adj 2 4))
  let x : V := hv1.other; let y : V := hv2.other
  have hx1 : s(v, x) = (f 1).1 := Sym2.other_spec hv1
  have hy2 : s(v, y) = (f 2).1 := Sym2.other_spec hv2
  have hxy : x ≠ y := fun h ↦ f.injective.ne (by decide : (1 : Fin 6) ≠ 2)
    (Subtype.ext (hx1.symm.trans (h ▸ hy2)))
  have hf3 := eq_sym2_of_adj_star_not_mem hxy hx1.symm hy2.symm
    (fun hv3 ↦ not_adj_of_mem_edge f (by decide) (by decide : ¬ beinekeL5Graph.Adj 0 3) hv0 hv3)
    (hadj (by decide : beinekeL5Graph.Adj 3 1)) (hadj (by decide : beinekeL5Graph.Adj 3 2))
  obtain ⟨_, w, hw3, hw5⟩ := lineGraph_adj_iff_exists.mp (hadj (by decide : beinekeL5Graph.Adj 3 5))
  rcases Sym2.mem_iff.mp (hf3 ▸ hw3) with hwx | hwy
  · rw [hwx] at hw5; exact not_adj_of_mem_edge f (by decide)
      (by decide : ¬ beinekeL5Graph.Adj 1 5) (hx1 ▸ Sym2.mem_mk_right v x) hw5
  · rw [hwy] at hw5; exact not_adj_of_mem_edge f (by decide)
      (by decide : ¬ beinekeL5Graph.Adj 2 5) (hy2 ▸ Sym2.mem_mk_right v y) hw5
private lemma adj_or_adj_of_graph_triangle_adj {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ e₃ e : G.edgeSet} {x y z : V}
    (he1 : (e₁ : Sym2 V) = s(x, y)) (he2 : (e₂ : Sym2 V) = s(y, z))
    (he3 : (e₃ : Sym2 V) = s(z, x))
    (hne1 : e ≠ e₁) (hne2 : e ≠ e₂) (hadj : G.lineGraph.Adj e e₃) :
    G.lineGraph.Adj e e₁ ∨ G.lineGraph.Adj e e₂ := by
  obtain ⟨_, w, hwe, hw3⟩ := lineGraph_adj_iff_exists.mp hadj
  rcases Sym2.mem_iff.mp (he3 ▸ hw3) with rfl | rfl
  · exact Or.inr (lineGraph_adj_iff_exists.mpr ⟨hne2, w, hwe, he2 ▸ Sym2.mem_mk_right y w⟩)
  · exact Or.inl (lineGraph_adj_iff_exists.mpr ⟨hne1, w, hwe, he1 ▸ Sym2.mem_mk_left w y⟩)
private lemma isEmpty_embedding_beinekeL8_lineGraph {V : Type*} (G : SimpleGraph V) :
    IsEmpty (beinekeL8Graph ↪g G.lineGraph) := by
  refine ⟨fun f ↦ ?_⟩
  have hadj : ∀ {a b : Fin 6}, beinekeL8Graph.Adj a b → G.lineGraph.Adj (f a) (f b) :=
    fun h ↦ f.map_adj_iff.mpr h
  have htri_of : ∀ (a b c d : Fin 6), d ≠ a → d ≠ b →
      beinekeL8Graph.Adj a b → beinekeL8Graph.Adj a c → beinekeL8Graph.Adj b c →
      beinekeL8Graph.Adj d c → ¬ beinekeL8Graph.Adj d a → ¬ beinekeL8Graph.Adj d b →
      ∃ u : V, u ∈ (f a).1 ∧ u ∈ (f b).1 ∧ u ∈ (f c).1 := by
    intro a b c d hda hdb hab hac hbc hdc hnda hndb
    rcases triangle_in_lineGraph (hadj hab) (hadj hac) (hadj hbc) with
      h | ⟨x, y, z, _, _, _, hea, heb, hec⟩
    · exact h
    · exfalso
      rcases adj_or_adj_of_graph_triangle_adj hea heb hec
        (f.injective.ne hda) (f.injective.ne hdb) (hadj hdc) with h1 | h2
      · exact hnda (f.map_adj_iff.mp h1)
      · exact hndb (f.map_adj_iff.mp h2)
  obtain ⟨u, hu0, hu1, hu3⟩ := htri_of 0 1 3 5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨w, hw4, hw5, hw2⟩ := htri_of 4 5 2 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, a, ha0, ha2⟩ := lineGraph_adj_iff_exists.mp (hadj (by decide : beinekeL8Graph.Adj 0 2))
  have hau : a ≠ u := fun h ↦
    not_adj_of_mem_edge f (by decide) (by decide : ¬ beinekeL8Graph.Adj 1 2) hu1 (h ▸ ha2)
  have haw : a ≠ w := fun h ↦
    not_adj_of_mem_edge f (by decide) (by decide : ¬ beinekeL8Graph.Adj 0 4) (h ▸ ha0) hw4
  have hf0 : (f 0).1 = s(u, a) := (Sym2.mem_and_mem_iff hau.symm).mp ⟨hu0, ha0⟩
  have hf2 : (f 2).1 = s(w, a) := (Sym2.mem_and_mem_iff haw.symm).mp ⟨hw2, ha2⟩
  obtain ⟨_, b, hb3, hb2⟩ := lineGraph_adj_iff_exists.mp (hadj (by decide : beinekeL8Graph.Adj 3 2))
  have ha3 : a ∈ (f 3).1 := by
    rcases Sym2.mem_iff.mp (hf2 ▸ hb2) with rfl | rfl
    · exact absurd (not_adj_of_mem_edge f (by decide) (by decide : ¬ beinekeL8Graph.Adj 3 4)
        hb3 hw4) id
    · exact hb3
  have hf3 : (f 3).1 = s(u, a) := (Sym2.mem_and_mem_iff hau.symm).mp ⟨hu3, ha3⟩
  exact f.injective.ne (by decide : (3 : Fin 6) ≠ 0) (Subtype.ext (hf3.trans hf0.symm))
private lemma isEmpty_embedding_beinekeL6_lineGraph {V : Type*} (G : SimpleGraph V) :
    IsEmpty (beinekeL6Graph ↪g G.lineGraph) := by
  refine ⟨fun f ↦ ?_⟩
  have hadj : ∀ {a b : Fin 6}, beinekeL6Graph.Adj a b → G.lineGraph.Adj (f a) (f b) :=
    fun h ↦ f.map_adj_iff.mpr h
  obtain ⟨v, hv0, hv1, hv2, _⟩ := lineGraph_four_adj_exists_mem
    (hadj (by decide : beinekeL6Graph.Adj 0 1)) (hadj (by decide : beinekeL6Graph.Adj 0 2))
    (hadj (by decide : beinekeL6Graph.Adj 0 4)) (hadj (by decide : beinekeL6Graph.Adj 1 2))
    (hadj (by decide : beinekeL6Graph.Adj 1 4)) (hadj (by decide : beinekeL6Graph.Adj 2 4))
  obtain ⟨w, hw1, hw2, hw3, _⟩ := lineGraph_four_adj_exists_mem
    (hadj (by decide : beinekeL6Graph.Adj 1 2)) (hadj (by decide : beinekeL6Graph.Adj 1 3))
    (hadj (by decide : beinekeL6Graph.Adj 1 5)) (hadj (by decide : beinekeL6Graph.Adj 2 3))
    (hadj (by decide : beinekeL6Graph.Adj 2 5)) (hadj (by decide : beinekeL6Graph.Adj 3 5))
  have hvw : v = w := by
    by_contra hne
    exact f.injective.ne (by decide : (1 : Fin 6) ≠ 2)
      (Subtype.ext (Sym2.eq_of_ne_mem hne hv1 hw1 hv2 hw2))
  exact not_adj_of_mem_edge f (by decide) (by decide : ¬ beinekeL6Graph.Adj 0 3) hv0 (hvw ▸ hw3)
/-- **Beineke's necessity**: none of Beineke's nine graphs embeds into `G.lineGraph`. -/
theorem isEmpty_embedding_beinekeForbiddenGraph_lineGraph {V : Type*} (G : SimpleGraph V)
    (i : Fin 9) : IsEmpty ((beinekeForbiddenGraph i).2 ↪g G.lineGraph) := by
  fin_cases i
  · exact isEmpty_embedding_star_four_lineGraph G
  · exact isEmpty_embedding_beinekeL2_lineGraph G
  · exact isEmpty_embedding_k5MinusEdgeGraph_lineGraph G
  · exact isEmpty_embedding_diamond_pendants G beinekeL4Graph (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact isEmpty_embedding_diamond_pendants G beinekeL7Graph (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact isEmpty_embedding_beinekeL5_lineGraph G
  · exact isEmpty_embedding_beinekeL8_lineGraph G
  · refine ⟨fun f ↦ not_isQuasiLine_wheelGraph_five ?_⟩
    exact (isQuasiLine_lineGraph G).of_embedding (wheelGraphFiveIsoBeinekeL9.toEmbedding.trans f)
  · exact isEmpty_embedding_beinekeL6_lineGraph G
/-- No line graph contains any of Beineke's nine forbidden graphs as an induced subgraph. -/
theorem IsLineGraph.isEmpty_embedding_beinekeForbiddenGraph {W : Type*} {H : SimpleGraph W}
    (hH : PaperLib.SimpleGraph.IsLineGraph H) (i : Fin 9) :
    IsEmpty ((beinekeForbiddenGraph i).2 ↪g H) := by
  obtain ⟨V, G, ⟨φ⟩⟩ := hH
  exact ⟨fun f ↦ (isEmpty_embedding_beinekeForbiddenGraph_lineGraph G i).false
    (f.trans φ.toEmbedding)⟩
/-- Any graph containing an induced copy of one of Beineke's nine graphs is not a line graph. -/
theorem not_isLineGraph_of_embedding_beinekeForbiddenGraph {W : Type*} {H : SimpleGraph W}
    (i : Fin 9) (f : (beinekeForbiddenGraph i).2 ↪g H) : ¬ PaperLib.SimpleGraph.IsLineGraph H :=
  fun hH ↦ (IsLineGraph.isEmpty_embedding_beinekeForbiddenGraph hH i).false f

end BeinekeForbidden

/-! ### 3. Clique Classification and Whitney's Isomorphism Theorem -/

section WhitneyTheorem
/-- Every nonempty clique `K : Set G.edgeSet` in `G.lineGraph` is either contained in the
incident-edge star `G.incidentEdgeSet v` of some `v : V`, or equals a triangle's edge set. -/
theorem isClique_lineGraph_cases_of_nonempty {V : Type*} {G : SimpleGraph V} {K : Set G.edgeSet}
    (hK : G.lineGraph.IsClique K) (hKne : K.Nonempty) :
    (∃ v : V, K ⊆ G.incidentEdgeSet v) ∨ ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        ∃ (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x),
          K = {⟨s(x, y), hxy⟩, ⟨s(y, z), hyz⟩, ⟨s(z, x), hzx⟩} := by
  obtain ⟨⟨e₁, he₁_mem⟩, he₁⟩ := hKne; revert he₁_mem he₁
  refine Sym2.ind (fun u v huv he₁ ↦ ?_) e₁
  by_cases hSubU : K ⊆ G.incidentEdgeSet u; · exact Or.inl ⟨u, hSubU⟩
  by_cases hSubV : K ⊆ G.incidentEdgeSet v; · exact Or.inl ⟨v, hSubV⟩
  right; rw [Set.not_subset] at hSubU hSubV
  obtain ⟨e₂, he₂, hu₂⟩ := hSubU; obtain ⟨e₃, he₃, hv₃⟩ := hSubV
  obtain ⟨_, a, ha1, ha2⟩ := lineGraph_adj_iff_exists.mp
    (hK he₁ he₂ fun h ↦ hu₂ (h ▸ Sym2.mem_mk_left u v))
  obtain ⟨_, b, hb1, hb3⟩ := lineGraph_adj_iff_exists.mp
    (hK he₁ he₃ fun h ↦ hv₃ (h ▸ Sym2.mem_mk_right u v))
  have hv2 : v ∈ e₂.1 := by rcases Sym2.mem_iff.mp ha1 with rfl | rfl; exacts [absurd ha2 hu₂, ha2]
  have hu3 : u ∈ e₃.1 := by rcases Sym2.mem_iff.mp hb1 with rfl | rfl; exacts [hb3, absurd hb3 hv₃]
  obtain ⟨_, w, hw2, hw3⟩ := lineGraph_adj_iff_exists.mp (hK he₂ he₃ fun h ↦ hv₃ (h ▸ hv2))
  have hwu : w ≠ u := fun h ↦ hu₂ (h ▸ hw2)
  have hwv : w ≠ v := fun h ↦ hv₃ (h ▸ hw3)
  have he2_eq : e₂.1 = s(v, w) := (Sym2.mem_and_mem_iff hwv.symm).mp ⟨hv2, hw2⟩
  have he3_eq : e₃.1 = s(w, u) := (Sym2.mem_and_mem_iff hwu).mp ⟨hw3, hu3⟩
  have hvw : G.Adj v w := by rw [← mem_edgeSet, ← he2_eq]; exact e₂.2
  have hwu_adj : G.Adj w u := by rw [← mem_edgeSet, ← he3_eq]; exact e₃.2
  refine ⟨u, v, w, huv.ne, hwv.symm, hwu.symm, huv, hvw, hwu_adj, ?_⟩
  ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun he ↦ ?_, ?_⟩
  · by_cases h1 : e = ⟨s(u, v), huv⟩; · exact Or.inl h1
    by_cases h2 : e = ⟨s(v, w), hvw⟩; · exact Or.inr (Or.inl h2)
    by_cases h3 : e = ⟨s(w, u), hwu_adj⟩; · exact Or.inr (Or.inr h3)
    exfalso
    obtain ⟨_, p, hpe, hp1⟩ := lineGraph_adj_iff_exists.mp (hK he he₁ h1)
    obtain ⟨_, q, hqe, hq2⟩ := lineGraph_adj_iff_exists.mp
      (hK he he₂ fun h ↦ h2 (h.trans (Subtype.ext he2_eq)))
    obtain ⟨_, r, hre, hr3⟩ := lineGraph_adj_iff_exists.mp
      (hK he he₃ fun h ↦ h3 (h.trans (Subtype.ext he3_eq)))
    rcases Sym2.mem_iff.mp hp1 with rfl | rfl
    · rcases Sym2.mem_iff.mp (he2_eq ▸ hq2) with rfl | rfl
      · exact h1 (Subtype.ext ((Sym2.mem_and_mem_iff huv.ne).mp ⟨hpe, hqe⟩))
      · exact h3 (Subtype.ext ((Sym2.mem_and_mem_iff hwu).mp ⟨hqe, hpe⟩))
    · rcases Sym2.mem_iff.mp (he3_eq ▸ hr3) with rfl | rfl
      · exact h2 (Subtype.ext ((Sym2.mem_and_mem_iff hwv.symm).mp ⟨hpe, hre⟩))
      · exact h1 (Subtype.ext ((Sym2.mem_and_mem_iff huv.ne).mp ⟨hre, hpe⟩))
  · rintro (rfl | rfl | rfl)
    exacts [he₁, (Subtype.ext he2_eq : e₂ = ⟨s(v, w), hvw⟩) ▸ he₂,
      (Subtype.ext he3_eq : e₃ = ⟨s(w, u), hwu_adj⟩) ▸ he₃]
/-- **Clique classification in `G.lineGraph`**: when `V` is nonempty, every clique
`K : Set G.edgeSet` in `G.lineGraph` is either a star clique or a triangle's edge set. -/
theorem isClique_lineGraph_cases {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {K : Set G.edgeSet} (hK : G.lineGraph.IsClique K) :
    (∃ v : V, K ⊆ G.incidentEdgeSet v) ∨ ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        ∃ (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x),
          K = {⟨s(x, y), hxy⟩, ⟨s(y, z), hyz⟩, ⟨s(z, x), hzx⟩} := by
  by_cases hKne : K.Nonempty
  · exact isClique_lineGraph_cases_of_nonempty hK hKne
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
    obtain ⟨v₀⟩ := ‹Nonempty V›; exact Or.inl ⟨v₀, Set.empty_subset _⟩
/-- Any vertex bijection `ψ : V₁ ≃ V₂` sending each incident-edge star `G₁.incidentEdgeSet v`
onto `G₂.incidentEdgeSet (ψ v)` under `φ : G₁.lineGraph ≃g G₂.lineGraph` is `G₁ ≃g G₂`. -/
def isoOfIncidentEdgeSetEq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁.lineGraph ≃g G₂.lineGraph) (ψ : V₁ ≃ V₂)
    (hψ : ∀ v, φ '' G₁.incidentEdgeSet v = G₂.incidentEdgeSet (ψ v)) : G₁ ≃g G₂ where
  toEquiv := ψ
  map_rel_iff' {u v} := by
    by_cases huv : u = v
    · subst huv; simp
    · constructor
      · intro hadj₂
        have hmem : ∀ w : V₁, ψ w ∈ s(ψ u, ψ v) →
            φ.symm ⟨s(ψ u, ψ v), hadj₂⟩ ∈ G₁.incidentEdgeSet w := fun w hw ↦ by
          have hf_mem : (⟨s(ψ u, ψ v), hadj₂⟩ : G₂.edgeSet) ∈ G₂.incidentEdgeSet (ψ w) := hw
          rw [← hψ w] at hf_mem
          obtain ⟨e, he, hfe⟩ := hf_mem; simpa [← hfe] using he
        have heq : (φ.symm ⟨s(ψ u, ψ v), hadj₂⟩).1 = s(u, v) := (Sym2.mem_and_mem_iff huv).mp
          ⟨hmem u (Sym2.mem_mk_left _ _), hmem v (Sym2.mem_mk_right _ _)⟩
        rw [← mem_edgeSet, ← heq]; exact (φ.symm ⟨s(ψ u, ψ v), hadj₂⟩).2
      · intro hadj₁
        have heu : φ ⟨s(u, v), hadj₁⟩ ∈ G₂.incidentEdgeSet (ψ u) := by
          rw [← hψ u]; exact ⟨⟨s(u, v), hadj₁⟩, Sym2.mem_mk_left u v, rfl⟩
        have hev : φ ⟨s(u, v), hadj₁⟩ ∈ G₂.incidentEdgeSet (ψ v) := by
          rw [← hψ v]; exact ⟨⟨s(u, v), hadj₁⟩, Sym2.mem_mk_right u v, rfl⟩
        have heq : (φ ⟨s(u, v), hadj₁⟩).1 = s(ψ u, ψ v) :=
          (Sym2.mem_and_mem_iff (ψ.injective.ne huv)).mp ⟨heu, hev⟩
        rw [← mem_edgeSet, ← heq]; exact (φ ⟨s(u, v), hadj₁⟩).2
@[simp]
theorem isoOfIncidentEdgeSetEq_apply {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁.lineGraph ≃g G₂.lineGraph) (ψ : V₁ ≃ V₂)
    (hψ : ∀ v, φ '' G₁.incidentEdgeSet v = G₂.incidentEdgeSet (ψ v)) (v : V₁) :
    isoOfIncidentEdgeSetEq φ ψ hψ v = ψ v := rfl
/-- The line-graph isomorphism induced by `isoOfIncidentEdgeSetEq φ ψ hψ` agrees with `φ`. -/
theorem isoOfIncidentEdgeSetEq_lineGraph {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁.lineGraph ≃g G₂.lineGraph) (ψ : V₁ ≃ V₂)
    (hψ : ∀ v, φ '' G₁.incidentEdgeSet v = G₂.incidentEdgeSet (ψ v)) :
    (isoOfIncidentEdgeSetEq φ ψ hψ).lineGraph = φ := by
  refine RelIso.ext fun e ↦ Subtype.ext ?_
  revert e; rintro ⟨z, hz⟩; revert hz
  refine Sym2.ind (fun u v huv ↦ ?_) z
  have hu : φ ⟨s(u, v), huv⟩ ∈ G₂.incidentEdgeSet (ψ u) := by
    rw [← hψ u]; exact ⟨⟨s(u, v), huv⟩, Sym2.mem_mk_left u v, rfl⟩
  have hv : φ ⟨s(u, v), huv⟩ ∈ G₂.incidentEdgeSet (ψ v) := by
    rw [← hψ v]; exact ⟨⟨s(u, v), huv⟩, Sym2.mem_mk_right u v, rfl⟩
  exact ((Sym2.mem_and_mem_iff (ψ.injective.ne huv.ne)).mp ⟨hu, hv⟩).symm
private lemma walk_mem_closed_set {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ {u w : V}, G.Adj u w → u ∈ S → w ∈ S)
    {v x : V} (hv : v ∈ S) (p : G.Walk v x) : x ∈ S := by
  induction p with
  | nil => exact hv
  | cons hadj _ ih => exact ih (hclosed hadj hv)
private lemma connected_iso_top_two_of_card_edgeSet_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (h1 : Fintype.card G.edgeSet = 1) : Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨e₀, he₀_eq⟩ := Fintype.card_eq_one_iff.mp h1
  rcases e₀ with ⟨z, hz⟩; revert hz he₀_eq
  refine Sym2.ind (fun u v huv he₀_eq ↦ ?_) z
  have hclosed : ∀ {a b : V}, G.Adj a b → a ∈ ({u, v} : Set V) → b ∈ ({u, v} : Set V) := by
    intro a b hab _
    have hval : s(a, b) = s(u, v) := congrArg Subtype.val (he₀_eq ⟨s(a, b), hab⟩)
    simpa using (hval ▸ Sym2.mem_mk_right a b : b ∈ s(u, v))
  have hcover : ∀ x : V, x = u ∨ x = v := fun x ↦ by
    obtain ⟨p⟩ := hG u x; simpa using walk_mem_closed_set hclosed (by simp) p
  let f : Fin 2 → V := fun | 0 => u | 1 => v
  have hinj : Function.Injective f := fun i j h ↦ by
    fin_cases i <;> fin_cases j; exacts [rfl, absurd h huv.ne, absurd h huv.ne.symm, rfl]
  have hsurj : Function.Surjective f := fun x ↦ by
    rcases hcover x with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  let iso : (⊤ : SimpleGraph (Fin 2)) ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩,
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (f i) (f j) ↔ (⊤ : SimpleGraph (Fin 2)).Adj i j
        fin_cases i <;> fin_cases j
        · simp [f]
        · simpa [f] using huv
        · simpa [f] using huv.symm
        · simp [f] }
  exact ⟨iso.symm⟩
private lemma subsingleton_of_connected_card_edgeSet_eq_zero {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (h0 : Fintype.card G.edgeSet = 0) :
    Subsingleton V := ⟨fun x y ↦ by
    obtain ⟨p⟩ := hG x y
    cases p with
    | nil => rfl
    | @cons _ z _ hadj _ => exact (Fintype.card_eq_zero_iff.mp h0).elim ⟨s(x, z), hadj⟩⟩
private lemma whitney_small_edge_case {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [Fintype G₁.edgeSet]
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (φ : G₁.lineGraph ≃g G₂.lineGraph) (hle : Fintype.card G₁.edgeSet ≤ 1) :
    Nonempty (G₁ ≃g G₂) := by
  classical
  have : Fintype G₂.edgeSet := Fintype.ofFinite _
  have hcardE : Fintype.card G₁.edgeSet = Fintype.card G₂.edgeSet := Fintype.card_congr φ.toEquiv
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hsub₁ := subsingleton_of_connected_card_edgeSet_eq_zero hG₁ h0
    have hsub₂ := subsingleton_of_connected_card_edgeSet_eq_zero hG₂ (hcardE ▸ h0)
    obtain ⟨v₁⟩ := hG₁.nonempty; obtain ⟨v₂⟩ := hG₂.nonempty
    let eV : V₁ ≃ V₂ := ⟨fun _ ↦ v₂, fun _ ↦ v₁,
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
    refine ⟨{ toEquiv := eV, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    rw [Subsingleton.elim a b]; simp
  · obtain ⟨ψ₁⟩ := connected_iso_top_two_of_card_edgeSet_eq_one hG₁ h1
    obtain ⟨ψ₂⟩ := connected_iso_top_two_of_card_edgeSet_eq_one hG₂ (hcardE ▸ h1)
    exact ⟨ψ₁.trans ψ₂.symm⟩
private lemma connected_one_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableRel G.Adj] (hG : G.Connected) (h2 : 2 ≤ Fintype.card G.edgeSet)
    (v : V) : 1 ≤ G.degree v := by
  classical
  obtain ⟨e₀⟩ : Nonempty G.edgeSet := Fintype.card_pos_iff.mp (by omega)
  rcases e₀ with ⟨z, hz⟩; revert hz
  refine Sym2.ind (fun a b hab ↦ ?_) z
  have hw : ∃ w : V, w ≠ v := if hav : a = v then ⟨b, hav ▸ hab.ne.symm⟩ else ⟨a, hav⟩
  obtain ⟨w, hwv⟩ := hw; obtain ⟨p⟩ := hG v w
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr
    ⟨p.snd, (mem_neighborFinset ..).mpr (p.adj_snd (Walk.not_nil_of_ne hwv.symm))⟩
private lemma connected_exists_adj_two_le_degree_of_degree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj]
    (hG : G.Connected) (h2 : 2 ≤ Fintype.card G.edgeSet) {u : V} (hu1 : G.degree u = 1) :
    ∃ (v : V) (huv : G.Adj u v), 2 ≤ G.degree v ∧ G.incidentEdgeSet u = {⟨s(u, v), huv⟩} := by
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp
    (by rw [card_incidentEdgeSetFinset_eq_degree G u, hu1])
  have hu_e₀ : u ∈ e₀.1 := mem_incidentEdgeSetFinset_iff.mp
    (he₀_eq.symm ▸ Finset.mem_singleton_self e₀)
  let v : V := hu_e₀.other; have hv_spec : s(u, v) = e₀.1 := Sym2.other_spec hu_e₀
  have huv : G.Adj u v := by rw [← mem_edgeSet, hv_spec]; exact e₀.2
  have hinc_of_deg_one : ∀ {x : V}, G.degree x = 1 →
      (⟨s(u, v), huv⟩ : G.edgeSet) ∈ G.incidentEdgeSet x →
      G.incidentEdgeSet x = {⟨s(u, v), huv⟩} := by
    intro x hx1 hmem
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp
      (by rw [card_incidentEdgeSetFinset_eq_degree G x, hx1])
    have he_val : e = ⟨s(u, v), huv⟩ :=
      (Finset.mem_singleton.mp (he_eq ▸ mem_incidentEdgeSetFinset_iff.mpr hmem)).symm
    rw [← coe_incidentEdgeSetFinset, he_eq, he_val, Finset.coe_singleton]
  have hinc_u := hinc_of_deg_one hu1 (Sym2.mem_mk_left u v)
  refine ⟨v, huv, ?_, hinc_u⟩
  by_contra hlt
  have hv1 : G.degree v = 1 := by have hpos := connected_one_le_degree hG h2 v; omega
  have hinc_v := hinc_of_deg_one hv1 (Sym2.mem_mk_right u v)
  have hclosed : ∀ {a b : V}, G.Adj a b → a ∈ ({u, v} : Set V) → b ∈ ({u, v} : Set V) := by
    intro a b hab ha
    have hmem_of : ∀ {w : V}, G.incidentEdgeSet w = {⟨s(u, v), huv⟩} →
        G.Adj w b → b ∈ ({u, v} : Set V) := by
      intro w hinc hwb
      have hm : (⟨s(w, b), hwb⟩ : G.edgeSet) ∈ G.incidentEdgeSet w := Sym2.mem_mk_left w b
      rw [hinc, Set.mem_singleton_iff] at hm
      have hval : s(w, b) = s(u, v) := congrArg Subtype.val hm
      rcases Sym2.mem_iff.mp (hval ▸ Sym2.mem_mk_right w b) with h | h; exacts [Or.inl h, Or.inr h]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl; exacts [hmem_of hinc_u hab, hmem_of hinc_v hab]
  obtain ⟨e_a, e_b, hab_ne⟩ := Fintype.exists_pair_of_one_lt_card
    (by omega : 1 < Fintype.card G.edgeSet)
  have eq_e₀ : ∀ e : G.edgeSet, e = ⟨s(u, v), huv⟩ := by
    rintro ⟨z, hz⟩; revert hz
    refine Sym2.ind (fun a b hab ↦ ?_) z
    obtain ⟨pa⟩ := hG u a; obtain ⟨pb⟩ := hG u b
    rcases walk_mem_closed_set hclosed (by simp) pa with rfl | rfl <;>
      rcases walk_mem_closed_set hclosed (by simp) pb with rfl | rfl
    exacts [absurd rfl hab.ne, rfl, Subtype.ext Sym2.eq_swap, absurd rfl hab.ne]
  exact hab_ne ((eq_e₀ e_a).trans (eq_e₀ e_b).symm)
private lemma connected_incidentEdgeSet_injective {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (h2 : 2 ≤ Nat.card G.edgeSet) : Function.Injective G.incidentEdgeSet := by
  classical
  have : Fintype V := Fintype.ofFinite V; have : Fintype G.edgeSet := Fintype.ofFinite _
  have h2' : 2 ≤ Fintype.card G.edgeSet := by simpa [Nat.card_eq_fintype_card] using h2
  intro u v hEq; by_contra hne
  have hu_lt : ¬ 2 ≤ G.degree u := fun hu2 ↦ not_subset_incidentEdgeSet hne hu2 hEq.subset
  have hu1 : G.degree u = 1 := by have hpos := connected_one_le_degree hG h2' u; omega
  obtain ⟨w, huw, hw2, hinc_u⟩ := connected_exists_adj_two_le_degree_of_degree_eq_one hG h2' hu1
  have hw_mem : (⟨s(u, w), huw⟩ : G.edgeSet) ∈ G.incidentEdgeSet v := by
    rw [← hEq, hinc_u]; exact Set.mem_singleton _
  have hvw : v = w := by
    rcases Sym2.mem_iff.mp hw_mem with h | h; exacts [absurd h.symm hne, h]
  subst hvw; exact not_subset_incidentEdgeSet (Ne.symm hne) hw2 hEq.symm.subset
private lemma star_image_eq_of_two_le_degree {A B : Type*} [Fintype A]
    {GA : SimpleGraph A} {GB : SimpleGraph B} [DecidableRel GA.Adj]
    (ψ : GA.lineGraph ≃g GB.lineGraph) (f₁ : A → B) (f₂ : B → A)
    (h₁ : ∀ a, ψ '' GA.incidentEdgeSet a ⊆ GB.incidentEdgeSet (f₁ a))
    (h₂ : ∀ b, ψ.symm '' GB.incidentEdgeSet b ⊆ GA.incidentEdgeSet (f₂ b))
    (a : A) (ha2 : 2 ≤ GA.degree a) :
    f₂ (f₁ a) = a ∧ ψ '' GA.incidentEdgeSet a = GB.incidentEdgeSet (f₁ a) := by
  have hsub : GA.incidentEdgeSet a ⊆ GA.incidentEdgeSet (f₂ (f₁ a)) :=
    fun e he ↦ h₂ (f₁ a) ⟨ψ e, h₁ a ⟨e, he, rfl⟩, ψ.symm_apply_apply e⟩
  have hinv : f₂ (f₁ a) = a := by
    by_contra hne; exact not_subset_incidentEdgeSet (Ne.symm hne) ha2 hsub
  refine ⟨hinv, Set.Subset.antisymm (h₁ a) fun e₂ he₂ ↦ ?_⟩
  exact ⟨ψ.symm e₂, hinv ▸ h₂ (f₁ a) ⟨e₂, he₂, rfl⟩, ψ.apply_symm_apply e₂⟩
private lemma whitney_star_to_star_case {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (φ : G₁.lineGraph ≃g G₂.lineGraph) (h2 : 2 ≤ Nat.card G₁.edgeSet)
    (hf : ∀ v : V₁, ∃ w : V₂, φ '' G₁.incidentEdgeSet v ⊆ G₂.incidentEdgeSet w)
    (hg : ∀ w : V₂, ∃ v : V₁, φ.symm '' G₂.incidentEdgeSet w ⊆ G₁.incidentEdgeSet v) :
    Nonempty (G₁ ≃g G₂) := by
  classical
  have : Fintype V₁ := Fintype.ofFinite V₁; have : Fintype V₂ := Fintype.ofFinite V₂
  have : Fintype G₁.edgeSet := Fintype.ofFinite _; have : Fintype G₂.edgeSet := Fintype.ofFinite _
  have h2_fin : 2 ≤ Fintype.card G₁.edgeSet := by simpa [Nat.card_eq_fintype_card] using h2
  have h2' : 2 ≤ Fintype.card G₂.edgeSet := (Fintype.card_congr φ.toEquiv) ▸ h2_fin
  let f := fun v ↦ (hf v).choose; have hf_sub := fun v ↦ (hf v).choose_spec
  let g := fun w ↦ (hg w).choose; have hg_sub := fun w ↦ (hg w).choose_spec
  have hdeg_g : ∀ w : V₂, G₂.degree w ≤ G₁.degree (g w) := fun w ↦ by
    rw [← card_incidentEdgeSetFinset_eq_degree G₂ w,
      ← card_incidentEdgeSetFinset_eq_degree G₁ (g w)]
    have hsub : (G₂.incidentEdgeSetFinset w).map φ.symm.toEquiv.toEmbedding ⊆
        G₁.incidentEdgeSetFinset (g w) := by
      intro e₁ he₁; obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_map.mp he₁
      exact mem_incidentEdgeSetFinset_iff.mpr
        (hg_sub w ⟨e₂, mem_incidentEdgeSetFinset_iff.mp he₂, rfl⟩)
    simpa using Finset.card_le_card hsub
  have hgf_eq := star_image_eq_of_two_le_degree φ f g hf_sub hg_sub
  have hfg_eq := star_image_eq_of_two_le_degree φ.symm g f hg_sub hf_sub
  have hleaf : ∀ x : V₁, ¬ 2 ≤ G₁.degree x →
      ∃ y : V₂, φ '' G₁.incidentEdgeSet x = G₂.incidentEdgeSet y := fun x hx2 ↦ by
    have hx1 : G₁.degree x = 1 := by have hpos := connected_one_le_degree hG₁ h2_fin x; omega
    obtain ⟨v, hxv, hv2, hinc_x⟩ :=
      connected_exists_adj_two_le_degree_of_degree_eq_one hG₁ h2_fin hx1
    have hmem : f v ∈ (φ ⟨s(x, v), hxv⟩).1 := by
      have hm : φ ⟨s(x, v), hxv⟩ ∈ G₂.incidentEdgeSet (f v) := by
        rw [← (hgf_eq v hv2).2]; exact ⟨⟨s(x, v), hxv⟩, Sym2.mem_mk_right x v, rfl⟩
      exact hm
    let y := hmem.other; have hy_spec : s(f v, y) = (φ ⟨s(x, v), hxv⟩).1 := Sym2.other_spec hmem
    have hy_ne : y ≠ f v := Sym2.other_ne (G₂.not_isDiag_of_mem_edgeSet (φ _).2) hmem
    have hy_lt : ¬ 2 ≤ G₂.degree y := fun hy2 ↦ by
      have hg_mem : (⟨s(x, v), hxv⟩ : G₁.edgeSet) ∈ G₁.incidentEdgeSet (g y) := by
        rw [← (hfg_eq y hy2).2]
        refine ⟨φ ⟨s(x, v), hxv⟩, ?_, φ.symm_apply_apply _⟩
        change y ∈ (φ ⟨s(x, v), hxv⟩).1; rw [← hy_spec]; exact Sym2.mem_mk_right (f v) y
      rcases Sym2.mem_iff.mp hg_mem with hgx | hgv
      · have hg2 : 2 ≤ G₁.degree (g y) := hy2.trans (hdeg_g y); rw [hgx] at hg2; omega
      · have hfg_y := (hfg_eq y hy2).1; rw [hgv] at hfg_y; exact hy_ne hfg_y.symm
    have hy1 : G₂.degree y = 1 := by have hpos := connected_one_le_degree hG₂ h2' y; omega
    obtain ⟨f₀, hf₀_eq⟩ := Finset.card_eq_one.mp
      (by rw [card_incidentEdgeSetFinset_eq_degree G₂ y, hy1])
    have hφ_in : φ ⟨s(x, v), hxv⟩ ∈ G₂.incidentEdgeSetFinset y := by
      rw [mem_incidentEdgeSetFinset_iff, ← hy_spec]; exact Sym2.mem_mk_right (f v) y
    have hf₀_val : f₀ = φ ⟨s(x, v), hxv⟩ := (Finset.mem_singleton.mp (hf₀_eq ▸ hφ_in)).symm
    exact ⟨y, by rw [hinc_x, Set.image_singleton, ← coe_incidentEdgeSetFinset, hf₀_eq,
      hf₀_val, Finset.coe_singleton]⟩
  let ψ : V₁ → V₂ := fun x ↦ if hx2 : 2 ≤ G₁.degree x then f x else (hleaf x hx2).choose
  have hψ_star : ∀ x : V₁, φ '' G₁.incidentEdgeSet x = G₂.incidentEdgeSet (ψ x) := fun x ↦ by
    by_cases hx2 : 2 ≤ G₁.degree x
    · simp only [ψ, hx2, ↓reduceDIte]; exact (hgf_eq x hx2).2
    · simp only [ψ, hx2, ↓reduceDIte]; exact (hleaf x hx2).choose_spec
  have hψ_inj : Function.Injective ψ := fun x₁ x₂ hEq ↦
    connected_incidentEdgeSet_injective hG₁ h2 (Set.image_injective.mpr φ.injective
      (by rw [hψ_star x₁, hψ_star x₂, hEq]))
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    have hy1 : 1 ≤ G₂.degree y := connected_one_le_degree hG₂ h2' y
    rw [← card_incidentEdgeSetFinset_eq_degree G₂ y] at hy1
    obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp hy1
    have hy_e₂ : y ∈ e₂.1 := mem_incidentEdgeSetFinset_iff.mp he₂
    obtain ⟨u, v, huv⟩ : ∃ u v, (φ.symm e₂).1 = s(u, v) :=
      Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) (φ.symm e₂).1
    have hadj : G₁.Adj u v := by rw [← mem_edgeSet, ← huv]; exact (φ.symm e₂).2
    have he₂_eq : φ ⟨s(u, v), hadj⟩ = e₂ := by
      have : φ.symm e₂ = ⟨s(u, v), hadj⟩ := Subtype.ext huv; rw [← this, φ.apply_symm_apply]
    have hu : e₂ ∈ G₂.incidentEdgeSet (ψ u) := by
      rw [← hψ_star u, ← he₂_eq]; exact ⟨⟨s(u, v), hadj⟩, Sym2.mem_mk_left u v, rfl⟩
    have hv : e₂ ∈ G₂.incidentEdgeSet (ψ v) := by
      rw [← hψ_star v, ← he₂_eq]; exact ⟨⟨s(u, v), hadj⟩, Sym2.mem_mk_right u v, rfl⟩
    have he₂_val : e₂.1 = s(ψ u, ψ v) := (Sym2.mem_and_mem_iff (hψ_inj.ne hadj.ne)).mp ⟨hu, hv⟩
    rcases Sym2.mem_iff.mp (he₂_val ▸ hy_e₂) with hyu | hyv
    exacts [⟨u, hyu.symm⟩, ⟨v, hyv.symm⟩]
  exact ⟨isoOfIncidentEdgeSetEq φ (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩) hψ_star⟩
private def whitneyH1Adj (p₀ p₁ p₂ : Bool) (u v : Fin 4) : Bool :=
  (u != v) && ((u == 0 || v == 0) ||
    (p₀ && ((u == 1 && v == 2) || (u == 2 && v == 1))) ||
    (p₁ && ((u == 2 && v == 3) || (u == 3 && v == 2))) ||
    (p₂ && ((u == 3 && v == 1) || (u == 1 && v == 3))))
private def whitneyH2Adj (p₀ p₁ p₂ : Bool) (u v : Fin 4) : Bool :=
  (u != v) && (((u == 0 || u == 1 || u == 2) && (v == 0 || v == 1 || v == 2)) ||
    (p₀ && ((u == 1 && v == 3) || (u == 3 && v == 1))) ||
    (p₁ && ((u == 2 && v == 3) || (u == 3 && v == 2))) ||
    (p₂ && ((u == 0 && v == 3) || (u == 3 && v == 0))))
private def whitneyH1 (p₀ p₁ p₂ : Bool) : SimpleGraph (Fin 4) where
  Adj u v := whitneyH1Adj p₀ p₁ p₂ u v = true
  symm := ⟨fun {u v} h ↦ by revert u v h; cases p₀ <;> cases p₁ <;> cases p₂ <;> decide⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [whitneyH1Adj] at h⟩
private def whitneyH2 (p₀ p₁ p₂ : Bool) : SimpleGraph (Fin 4) where
  Adj u v := whitneyH2Adj p₀ p₁ p₂ u v = true
  symm := ⟨fun {u v} h ↦ by revert u v h; cases p₀ <;> cases p₁ <;> cases p₂ <;> decide⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [whitneyH2Adj] at h⟩
private instance (p₀ p₁ p₂ : Bool) : DecidableRel (whitneyH1 p₀ p₁ p₂).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (whitneyH1Adj p₀ p₁ p₂ u v = true))
private instance (p₀ p₁ p₂ : Bool) : DecidableRel (whitneyH2 p₀ p₁ p₂).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (whitneyH2Adj p₀ p₁ p₂ u v = true))
private lemma whitneyH1_adj_iff (p₀ p₁ p₂ : Bool) (i j : Fin 4) :
    (whitneyH1 p₀ p₁ p₂).Adj i j ↔ match i, j with
      | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0 => True
      | 1, 2 | 2, 1 => p₀ = true
      | 2, 3 | 3, 2 => p₁ = true
      | 3, 1 | 1, 3 => p₂ = true
      | _, _ => False := by
  cases p₀ <;> cases p₁ <;> cases p₂ <;> fin_cases i <;> fin_cases j <;>
    simp [whitneyH1, whitneyH1Adj]
private lemma whitneyH2_adj_iff (p₀ p₁ p₂ : Bool) (i j : Fin 4) :
    (whitneyH2 p₀ p₁ p₂).Adj i j ↔ match i, j with
      | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 0 | 0, 2 => True
      | 1, 3 | 3, 1 => p₀ = true
      | 2, 3 | 3, 2 => p₁ = true
      | 0, 3 | 3, 0 => p₂ = true
      | _, _ => False := by
  cases p₀ <;> cases p₁ <;> cases p₂ <;> fin_cases i <;> fin_cases j <;>
    simp [whitneyH2, whitneyH2Adj]
private lemma whitneyH1_iso_whitneyH2 (p₀ p₁ p₂ : Bool) (hne : p₀ = true ∨ p₁ = true ∨ p₂ = true) :
    Nonempty ((whitneyH1 p₀ p₁ p₂) ≃g (whitneyH2 p₀ p₁ p₂)) := by
  let mkInv (f : Fin 4 → Fin 4) (hinv : ∀ i, f (f i) = i)
      (hrel : ∀ u v : Fin 4, (whitneyH2 p₀ p₁ p₂).Adj (f u) (f v) ↔ (whitneyH1 p₀ p₁ p₂).Adj u v) :
      (whitneyH1 p₀ p₁ p₂) ≃g (whitneyH2 p₀ p₁ p₂) := ⟨⟨f, f, hinv, hinv⟩, fun {u v} ↦ hrel u v⟩
  cases p₀ <;> cases p₁ <;> cases p₂
  exacts [by simp at hne, ⟨mkInv ![0, 1, 3, 2] (by decide) (by decide)⟩,
    ⟨mkInv ![2, 3, 0, 1] (by decide) (by decide)⟩, ⟨mkInv ![0, 1, 3, 2] (by decide) (by decide)⟩,
    ⟨mkInv ![1, 0, 2, 3] (by decide) (by decide)⟩, ⟨mkInv ![0, 1, 2, 3] (by decide) (by decide)⟩,
    ⟨mkInv ![1, 0, 2, 3] (by decide) (by decide)⟩, ⟨mkInv ![0, 1, 2, 3] (by decide) (by decide)⟩]
private lemma whitneyH2_rel_of_adj {V : Type*} {G : SimpleGraph V} {x y z w : V}
    {p₀ p₁ p₂ : Bool} {P₀ P₁ P₂ : Prop} (hp₀ : p₀ = true ↔ P₀) (hp₁ : p₁ = true ↔ P₁)
    (hp₂ : p₂ = true ↔ P₂) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hyw : G.Adj y w ↔ P₀) (hzw : G.Adj z w ↔ P₁) (hxw : G.Adj x w ↔ P₂) (g : Fin 4 → V)
    (hg0 : g 0 = x) (hg1 : g 1 = y) (hg2 : g 2 = z) (hg3 : g 3 = w) (i j : Fin 4) :
    G.Adj (g i) (g j) ↔ (whitneyH2 p₀ p₁ p₂).Adj i j := by
  rw [whitneyH2_adj_iff]
  fin_cases i <;> fin_cases j <;>
    simp [hg0, hg1, hg2, hg3, hp₀, hp₁, hp₂, hxy, hxy.symm, hyz, hyz.symm, hzx, hzx.symm,
      hyw, hzw, hxw, G.adj_comm w y, G.adj_comm w z, G.adj_comm w x]
private lemma extra_triangle_edge {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁.lineGraph ≃g G₂.lineGraph) {e₁ e₃ e : G₁.edgeSet}
    {f₁ f₃ : G₂.edgeSet} (hφ1 : φ e₁ = f₁) (hφ3 : φ e₃ = f₃)
    {x y z : V₂} (hf1 : f₁.1 = s(x, y)) (hf3 : f₃.1 = s(z, x))
    (he1 : G₁.lineGraph.Adj e e₁) (hne3 : e ≠ e₃) (hn3 : ¬ G₁.lineGraph.Adj e e₃) :
    ∃ (w : V₂) (hyw : G₂.Adj y w), w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ φ e = ⟨s(y, w), hyw⟩ := by
  have hφ_e1 : G₂.lineGraph.Adj (φ e) f₁ := hφ1 ▸ φ.map_adj_iff.mpr he1
  have hφ_ne3 : φ e ≠ f₃ := hφ3 ▸ φ.injective.ne hne3
  have hφ_n3 : ¬ G₂.lineGraph.Adj (φ e) f₃ := fun h ↦ hn3 (φ.map_adj_iff.mp (hφ3 ▸ h))
  have hx_not : x ∉ (φ e).1 := fun hx ↦ hφ_n3
    (lineGraph_adj_iff_exists.mpr ⟨hφ_ne3, x, hx, hf3 ▸ Sym2.mem_mk_right z x⟩)
  have hz_not : z ∉ (φ e).1 := fun hz ↦ hφ_n3
    (lineGraph_adj_iff_exists.mpr ⟨hφ_ne3, z, hz, hf3 ▸ Sym2.mem_mk_left z x⟩)
  obtain ⟨_, p, hp_e, hp_1⟩ := lineGraph_adj_iff_exists.mp hφ_e1
  have hy_in : y ∈ (φ e).1 := by
    rcases Sym2.mem_iff.mp (hf1 ▸ hp_1) with rfl | rfl; exacts [absurd hp_e hx_not, hp_e]
  let w : V₂ := hy_in.other; have hw_spec : s(y, w) = (φ e).1 := Sym2.other_spec hy_in
  have hyw : G₂.Adj y w := by rw [← mem_edgeSet, hw_spec]; exact (φ e).2
  exact ⟨w, hyw, fun h ↦ hx_not (by rw [← hw_spec, h]; exact Sym2.mem_mk_right y x),
    Sym2.other_ne (G₂.not_isDiag_of_mem_edgeSet (φ e).2) hy_in,
    fun h ↦ hz_not (by rw [← hw_spec, h]; exact Sym2.mem_mk_right y z), Subtype.ext hw_spec.symm⟩
private lemma whitney_triangle_case {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (v : V₁) (x y z : V₂) (hxy_ne : x ≠ y) (hyz_ne : y ≠ z) (hzx_ne : z ≠ x)
    (hxy : G₂.Adj x y) (hyz : G₂.Adj y z) (hzx : G₂.Adj z x)
    (himg : φ '' G₁.incidentEdgeSet v = {⟨s(x, y), hxy⟩, ⟨s(y, z), hyz⟩, ⟨s(z, x), hzx⟩}) :
    Nonempty (G₁ ≃g G₂) ∨
      (Nonempty (G₁ ≃g starGraph (0 : Fin 4)) ∧ Nonempty (G₂ ≃g completeGraph (Fin 3))) := by
  classical
  let f₁ : G₂.edgeSet := ⟨s(x, y), hxy⟩; let f₂ : G₂.edgeSet := ⟨s(y, z), hyz⟩
  let f₃ : G₂.edgeSet := ⟨s(z, x), hzx⟩
  let e₁ := φ.symm f₁; let e₂ := φ.symm f₂; let e₃ := φ.symm f₃
  have hφ_e1 : φ e₁ = f₁ := φ.apply_symm_apply f₁
  have hφ_e2 : φ e₂ = f₂ := φ.apply_symm_apply f₂
  have hφ_e3 : φ e₃ = f₃ := φ.apply_symm_apply f₃
  have hstar_v : G₁.incidentEdgeSet v = {e₁, e₂, e₃} := by
    ext e
    have hiff : e ∈ G₁.incidentEdgeSet v ↔ φ e ∈ φ '' G₁.incidentEdgeSet v :=
      ⟨fun h ↦ ⟨e, h, rfl⟩, fun ⟨e', he', hEq⟩ ↦ φ.injective hEq ▸ he'⟩
    rw [hiff, himg]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e₁, e₂, e₃, f₁, f₂, f₃]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (φ.injective (by simpa using h1)))
      (fun h2 ↦ h2.elim (fun h2' ↦ Or.inr (Or.inl (φ.injective (by simpa using h2'))))
        (fun h3' ↦ Or.inr (Or.inr (φ.injective (by simpa using h3'))))),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (by simp [h1]))
        (fun h2 ↦ h2.elim (fun h2' ↦ Or.inr (Or.inl (by simp [h2'])))
          (fun h3' ↦ Or.inr (Or.inr (by simp [h3']))))⟩
  have he₁v : v ∈ e₁.1 := mem_incidentEdgeSet_iff.mp (by rw [hstar_v]; simp)
  have he₂v : v ∈ e₂.1 := mem_incidentEdgeSet_iff.mp (by rw [hstar_v]; simp)
  have he₃v : v ∈ e₃.1 := mem_incidentEdgeSet_iff.mp (by rw [hstar_v]; simp)
  let a : V₁ := he₁v.other; let b : V₁ := he₂v.other; let c : V₁ := he₃v.other
  have ha_spec : s(v, a) = e₁.1 := Sym2.other_spec he₁v
  have hb_spec : s(v, b) = e₂.1 := Sym2.other_spec he₂v
  have hc_spec : s(v, c) = e₃.1 := Sym2.other_spec he₃v
  have hva : G₁.Adj v a := by rw [← mem_edgeSet, ha_spec]; exact e₁.2
  have hvb : G₁.Adj v b := by rw [← mem_edgeSet, hb_spec]; exact e₂.2
  have hvc : G₁.Adj v c := by rw [← mem_edgeSet, hc_spec]; exact e₃.2
  have hpair_ne : ∀ {a₁ b₁ a₂ b₂ : V₂} {h₁ : G₂.Adj a₁ b₁} {h₂ : G₂.Adj a₂ b₂},
      b₂ ≠ a₁ → b₂ ≠ b₁ → (⟨s(a₁, b₁), h₁⟩ : G₂.edgeSet) ≠ ⟨s(a₂, b₂), h₂⟩ := by
    intro a₁ b₁ a₂ b₂ _ _ hba hbb h
    have hval : s(a₁, b₁) = s(a₂, b₂) := congrArg Subtype.val h
    rcases Sym2.mem_iff.mp (by rw [hval]; exact Sym2.mem_mk_right a₂ b₂) with h' | h'
    exacts [hba h', hbb h']
  have hf12 : f₁ ≠ f₂ := hpair_ne hzx_ne hyz_ne.symm
  have hf23 : f₂ ≠ f₃ := hpair_ne hxy_ne hzx_ne.symm
  have hf13 : f₁ ≠ f₃ := (hpair_ne (h₁ := hzx) hyz_ne hxy_ne.symm).symm
  have hab : a ≠ b :=
    fun h ↦ hf12 (φ.symm.injective (Subtype.ext (ha_spec.symm.trans (h ▸ hb_spec))))
  have hbc : b ≠ c :=
    fun h ↦ hf23 (φ.symm.injective (Subtype.ext (hb_spec.symm.trans (h ▸ hc_spec))))
  have hca : c ≠ a :=
    fun h ↦ hf13.symm (φ.symm.injective (Subtype.ext (hc_spec.symm.trans (h ▸ ha_spec))))
  have hf_two_of_one : ∀ f : G₂.edgeSet, f ∉ ({f₁, f₂, f₃} : Set G₂.edgeSet) →
      (G₂.lineGraph.Adj f f₁ ∨ G₂.lineGraph.Adj f f₂ ∨ G₂.lineGraph.Adj f f₃) →
      (G₂.lineGraph.Adj f f₁ ∧ G₂.lineGraph.Adj f f₂) ∨
        (G₂.lineGraph.Adj f f₂ ∧ G₂.lineGraph.Adj f f₃) ∨
        (G₂.lineGraph.Adj f f₃ ∧ G₂.lineGraph.Adj f f₁) := by
    intro f hfnot h1
    have hne1 : f ≠ f₁ := fun h ↦ hfnot (h ▸ Set.mem_insert _ _)
    have hne2 : f ≠ f₂ := fun h ↦ hfnot (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hne3 : f ≠ f₃ := fun h ↦ hfnot (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have h_cyc : ∀ {f_a f_b f_c : G₂.edgeSet} {u₁ u₂ : V₂},
        f ≠ f_b → f ≠ f_c → f_a.1 = s(u₁, u₂) → u₁ ∈ f_c.1 → u₂ ∈ f_b.1 → G₂.lineGraph.Adj f f_a →
        (G₂.lineGraph.Adj f f_a ∧ G₂.lineGraph.Adj f f_b) ∨
          (G₂.lineGraph.Adj f f_c ∧ G₂.lineGraph.Adj f f_a) := by
      intro f_a f_b f_c u₁ u₂ hneb hnec hfa hu1 hu2 ha
      obtain ⟨_, p, hpf, hpa⟩ := lineGraph_adj_iff_exists.mp ha
      rcases Sym2.mem_iff.mp (hfa ▸ hpa) with rfl | rfl
      · exact Or.inr ⟨lineGraph_adj_iff_exists.mpr ⟨hnec, p, hpf, hu1⟩, ha⟩
      · exact Or.inl ⟨ha, lineGraph_adj_iff_exists.mpr ⟨hneb, p, hpf, hu2⟩⟩
    rcases h1 with h | h | h
    exacts [(h_cyc hne2 hne3 rfl (Sym2.mem_mk_right z x) (Sym2.mem_mk_left y z) h).elim
      Or.inl (Or.inr ∘ Or.inr),
      (h_cyc hne3 hne1 rfl (Sym2.mem_mk_right x y) (Sym2.mem_mk_left z x) h).elim
        (Or.inr ∘ Or.inl) Or.inl,
      (h_cyc hne1 hne2 rfl (Sym2.mem_mk_right y z) (Sym2.mem_mk_left x y) h).elim
        (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)]
  have he_abc : ∀ e : G₁.edgeSet, v ∉ e.1 → (a ∈ e.1 ∨ b ∈ e.1 ∨ c ∈ e.1) →
      e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, a) := by
    intro e hve habc
    have henot : φ e ∉ ({f₁, f₂, f₃} : Set G₂.edgeSet) := by
      rw [← himg]; rintro ⟨e', he', hEq⟩; exact hve (φ.injective hEq ▸ he')
    have hadj_one : G₂.lineGraph.Adj (φ e) f₁ ∨ G₂.lineGraph.Adj (φ e) f₂ ∨
        G₂.lineGraph.Adj (φ e) f₃ := by
      rcases habc with ha | hb | hc
      exacts [Or.inl (hφ_e1 ▸ φ.map_adj_iff.mpr (lineGraph_adj_iff_exists.mpr
        ⟨fun h : e = e₁ ↦ hve ((congrArg Subtype.val h) ▸ he₁v), a, ha,
          by rw [← ha_spec]; exact Sym2.mem_mk_right v a⟩)),
        Or.inr (Or.inl (hφ_e2 ▸ φ.map_adj_iff.mpr (lineGraph_adj_iff_exists.mpr
        ⟨fun h : e = e₂ ↦ hve ((congrArg Subtype.val h) ▸ he₂v), b, hb,
          by rw [← hb_spec]; exact Sym2.mem_mk_right v b⟩))),
        Or.inr (Or.inr (hφ_e3 ▸ φ.map_adj_iff.mpr (lineGraph_adj_iff_exists.mpr
        ⟨fun h : e = e₃ ↦ hve ((congrArg Subtype.val h) ▸ he₃v), c, hc,
          by rw [← hc_spec]; exact Sym2.mem_mk_right v c⟩)))]
    have h_to_e1 : ∀ {e' : G₁.edgeSet} {w' : V₁}, s(v, w') = e'.1 →
        G₂.lineGraph.Adj (φ e) (φ e') → w' ∈ e.1 := fun hspec hφadj ↦ by
      obtain ⟨_, p, hpe, hpe'⟩ := lineGraph_adj_iff_exists.mp (φ.map_adj_iff.mp hφadj)
      rcases Sym2.mem_iff.mp (hspec ▸ hpe') with rfl | rfl; exacts [absurd hpe hve, hpe]
    rcases hf_two_of_one (φ e) henot hadj_one with ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h3, h1⟩
    exacts [Or.inl ((Sym2.mem_and_mem_iff hab).mp
      ⟨h_to_e1 ha_spec (hφ_e1 ▸ h1), h_to_e1 hb_spec (hφ_e2 ▸ h2)⟩),
      Or.inr (Or.inl ((Sym2.mem_and_mem_iff hbc).mp
        ⟨h_to_e1 hb_spec (hφ_e2 ▸ h2), h_to_e1 hc_spec (hφ_e3 ▸ h3)⟩)),
      Or.inr (Or.inr ((Sym2.mem_and_mem_iff hca).mp
        ⟨h_to_e1 hc_spec (hφ_e3 ▸ h3), h_to_e1 ha_spec (hφ_e1 ▸ h1)⟩))]
  have hadj_closed : ∀ {p₁ p₂ : V₁} (hadj : G₁.Adj p₁ p₂), p₁ ∈ ({v, a, b, c} : Set V₁) →
      (⟨s(p₁, p₂), hadj⟩ : G₁.edgeSet) ∈ ({e₁, e₂, e₃} : Set G₁.edgeSet) ∨
        s(p₁, p₂) = s(a, b) ∨ s(p₁, p₂) = s(b, c) ∨ s(p₁, p₂) = s(c, a) := by
    intro p₁ p₂ hadj hp₁
    by_cases hv : v ∈ s(p₁, p₂)
    · left; rw [← hstar_v]; exact hv
    · right; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁
      have hp₁_abc : a ∈ s(p₁, p₂) ∨ b ∈ s(p₁, p₂) ∨ c ∈ s(p₁, p₂) := by
        rcases hp₁ with hp | hp | hp | hp
        exacts [absurd (hp ▸ Sym2.mem_mk_left p₁ p₂) hv, Or.inl (hp ▸ Sym2.mem_mk_left p₁ p₂),
          Or.inr (Or.inl (hp ▸ Sym2.mem_mk_left p₁ p₂)),
          Or.inr (Or.inr (hp ▸ Sym2.mem_mk_left p₁ p₂))]
      exact he_abc ⟨s(p₁, p₂), hadj⟩ hv hp₁_abc
  have hV₁_cover : ∀ u : V₁, u ∈ ({v, a, b, c} : Set V₁) := fun u ↦ by
    obtain ⟨p⟩ := hG₁ v u
    refine walk_mem_closed_set (fun {p₁ p₂} hadj hp₁ ↦ ?_) (by simp) p
    have h_pair_mem : ∀ {w₁ w₂ : V₁}, s(p₁, p₂) = s(w₁, w₂) → w₁ ∈ ({v, a, b, c} : Set V₁) →
        w₂ ∈ ({v, a, b, c} : Set V₁) → p₂ ∈ ({v, a, b, c} : Set V₁) := fun heq hw₁ hw₂ ↦ by
      rcases Sym2.mem_iff.mp (by rw [← heq]; exact Sym2.mem_mk_right p₁ p₂) with rfl | rfl <;>
        assumption
    rcases hadj_closed hadj hp₁ with (hm | hm | hm) | heq | heq | heq
    exacts [h_pair_mem ((congrArg Subtype.val hm).trans ha_spec.symm) (by simp) (by simp),
      h_pair_mem ((congrArg Subtype.val hm).trans hb_spec.symm) (by simp) (by simp),
      h_pair_mem ((congrArg Subtype.val hm).trans hc_spec.symm) (by simp) (by simp),
      h_pair_mem heq (by simp) (by simp), h_pair_mem heq (by simp) (by simp),
      h_pair_mem heq (by simp) (by simp)]
  have hE₁_cases : ∀ e : G₁.edgeSet, e ∈ ({e₁, e₂, e₃} : Set G₁.edgeSet) ∨
      e.1 = s(a, b) ∨ e.1 = s(b, c) ∨ e.1 = s(c, a) := by
    rintro ⟨z₀, hz₀⟩; revert hz₀
    refine Sym2.ind (fun p₁ p₂ hp₁₂ ↦ hadj_closed hp₁₂ (hV₁_cover p₁)) z₀
  let g₁ : Fin 4 → V₁ := fun | 0 => v | 1 => a | 2 => b | 3 => c
  have hg₁_inj : Function.Injective g₁ := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [g₁] at h
    all_goals first
      | rfl | exact absurd h hva.ne | exact absurd h hva.ne.symm | exact absurd h hvb.ne
      | exact absurd h hvb.ne.symm | exact absurd h hvc.ne | exact absurd h hvc.ne.symm
      | exact absurd h hab | exact absurd h hab.symm | exact absurd h hbc
      | exact absurd h hbc.symm | exact absurd h hca | exact absurd h hca.symm
  have hg₁_surj : Function.Surjective g₁ := fun u ↦ by
    have hu := hV₁_cover u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  let p₀ : Bool := decide (G₁.Adj a b); let p₁ : Bool := decide (G₁.Adj b c)
  let p₂ : Bool := decide (G₁.Adj c a)
  have hp₀ : p₀ = true ↔ G₁.Adj a b := iff_of_eq decide_eq_true_eq
  have hp₁ : p₁ = true ↔ G₁.Adj b c := iff_of_eq decide_eq_true_eq
  have hp₂ : p₂ = true ↔ G₁.Adj c a := iff_of_eq decide_eq_true_eq
  let iso₁ : whitneyH1 p₀ p₁ p₂ ≃g G₁ :=
    { toEquiv := Equiv.ofBijective g₁ ⟨hg₁_inj, hg₁_surj⟩,
      map_rel_iff' := fun {i j} ↦ by
        change G₁.Adj (g₁ i) (g₁ j) ↔ (whitneyH1 p₀ p₁ p₂).Adj i j
        rw [whitneyH1_adj_iff]
        fin_cases i <;> fin_cases j <;>
          simp [g₁, hp₀, hp₁, hp₂, hva, hva.symm, hvb, hvb.symm, hvc, hvc.symm,
            G₁.adj_comm a b, G₁.adj_comm b c, G₁.adj_comm c a] }
  have hG₁_iso : G₁ ≃g whitneyH1 p₀ p₁ p₂ := iso₁.symm
  by_cases hp_all : p₀ = false ∧ p₁ = false ∧ p₂ = false
  · obtain ⟨hp0, hp1, hp2⟩ := hp_all
    have hnab := of_decide_eq_false hp0; have hnbc := of_decide_eq_false hp1
    have hnca := of_decide_eq_false hp2
    have hG₁_star : G₁ ≃g starGraph (0 : Fin 4) := by
      refine hG₁_iso.trans { toEquiv := Equiv.refl _, map_rel_iff' := fun {i j} ↦ ?_ }
      rw [whitneyH1_adj_iff]; fin_cases i <;> fin_cases j <;> simp [hp0, hp1, hp2]
    have hV₂_cover : ∀ u : V₂, u ∈ ({x, y, z} : Set V₂) := fun u ↦ by
      obtain ⟨p⟩ := hG₂ x u
      refine walk_mem_closed_set (fun {q₁ q₂} hadj _ ↦ ?_) (by simp) p
      let f : G₂.edgeSet := ⟨s(q₁, q₂), hadj⟩
      rcases hE₁_cases (φ.symm f) with hm | heq | heq | heq
      · have hf_mem : f ∈ ({f₁, f₂, f₃} : Set G₂.edgeSet) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
          rcases hm with hm | hm | hm
          exacts [Or.inl ((φ.symm_apply_eq.mp hm).trans hφ_e1),
            Or.inr (Or.inl ((φ.symm_apply_eq.mp hm).trans hφ_e2)),
            Or.inr (Or.inr ((φ.symm_apply_eq.mp hm).trans hφ_e3))]
        have hq_tri : ∀ (u₁ u₂ : V₂) {h' : G₂.Adj u₁ u₂}, f = ⟨s(u₁, u₂), h'⟩ →
            u₁ ∈ ({x, y, z} : Set V₂) → u₂ ∈ ({x, y, z} : Set V₂) → q₂ ∈ ({x, y, z} : Set V₂) :=
          fun u₁ u₂ _ h hu1 hu2 ↦ by
            have hval : s(q₁, q₂) = s(u₁, u₂) := congrArg Subtype.val h
            rcases Sym2.mem_iff.mp (by rw [← hval]; exact Sym2.mem_mk_right q₁ q₂) with h' | h'
            exacts [h' ▸ hu1, h' ▸ hu2]
        rcases hf_mem with h | h | h
        exacts [hq_tri x y h (by simp) (by simp), hq_tri y z h (by simp) (by simp),
          hq_tri z x h (by simp) (by simp)]
      · exact absurd (by rw [← mem_edgeSet, ← heq]; exact (φ.symm f).2) hnab
      · exact absurd (by rw [← mem_edgeSet, ← heq]; exact (φ.symm f).2) hnbc
      · exact absurd (by rw [← mem_edgeSet, ← heq]; exact (φ.symm f).2) hnca
    let g₂ : Fin 3 → V₂ := fun | 0 => x | 1 => y | 2 => z
    have hg₂_inj : Function.Injective g₂ := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only [g₂] at h
      all_goals first
        | rfl | exact absurd h hxy_ne | exact absurd h hxy_ne.symm
        | exact absurd h hyz_ne | exact absurd h hyz_ne.symm
        | exact absurd h hzx_ne | exact absurd h hzx_ne.symm
    have hg₂_surj : Function.Surjective g₂ := fun u ↦ by
      have hu := hV₂_cover u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    let iso₂ : completeGraph (Fin 3) ≃g G₂ :=
      { toEquiv := Equiv.ofBijective g₂ ⟨hg₂_inj, hg₂_surj⟩,
        map_rel_iff' := fun {i j} ↦ by
          change G₂.Adj (g₂ i) (g₂ j) ↔ (completeGraph (Fin 3)).Adj i j
          fin_cases i <;> fin_cases j <;> simp [g₂, hxy, hxy.symm, hyz, hyz.symm, hzx, hzx.symm] }
    exact Or.inr ⟨⟨hG₁_star⟩, ⟨iso₂.symm⟩⟩
  · have hex_pair : ∀ {p q r : V₁} {e_p e_q e_r : G₁.edgeSet}
        {u₁ u₂ u₃ : V₂} {f_p f_q f_r : G₂.edgeSet}, v ≠ p → v ≠ q → v ≠ r → p ≠ q → q ≠ r → r ≠ p →
        e_p.1 = s(v, p) → e_q.1 = s(v, q) → e_r.1 = s(v, r) →
        φ e_p = f_p → φ e_q = f_q → φ e_r = f_r → f_p.1 = s(u₁, u₂) → f_r.1 = s(u₃, u₁) →
        ∀ hpq_adj : G₁.Adj p q, ∃ (w : V₂) (huw : G₂.Adj u₂ w), w ≠ u₁ ∧ w ≠ u₂ ∧ w ≠ u₃ ∧
            φ ⟨s(p, q), hpq_adj⟩ = ⟨s(u₂, w), huw⟩ := by
      intro p q r e_p _ e_r u₁ u₂ u₃ f_p _ f_r hvp hvq hvr _ hqr hrp
        hep _ her hφp _ hφr hfp hfr hpq_adj
      refine extra_triangle_edge φ hφp hφr hfp hfr
        (lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hvp (by
          have hval : s(p, q) = s(v, p) := (congrArg Subtype.val h).trans hep
          rcases Sym2.mem_iff.mp (hval ▸ Sym2.mem_mk_left v p) with h' | h'
          exacts [h', absurd h' hvq]), p, Sym2.mem_mk_left p q, hep ▸ Sym2.mem_mk_right v p⟩)
        (fun h ↦ hrp (by
          have hval : s(p, q) = s(v, r) := (congrArg Subtype.val h).trans her
          rcases Sym2.mem_iff.mp (hval ▸ Sym2.mem_mk_left v r) with h' | h'
          exacts [absurd h' hvp, absurd h' hvq]))
        (fun h ↦ by
          obtain ⟨_, t, ht1, ht2⟩ := lineGraph_adj_iff_exists.mp h
          rcases Sym2.mem_iff.mp ht1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp (her ▸ ht2) with h' | h'
          exacts [hvp h'.symm, hrp h'.symm, hvq h'.symm, hqr h'])
    have hex_ab := hex_pair hva.ne hvb.ne hvc.ne hab hbc hca
      ha_spec.symm hb_spec.symm hc_spec.symm hφ_e1 hφ_e2 hφ_e3 rfl rfl
    have hex_bc := hex_pair hvb.ne hvc.ne hva.ne hbc hca hab
      hb_spec.symm hc_spec.symm ha_spec.symm hφ_e2 hφ_e3 hφ_e1 rfl rfl
    have hex_ca := hex_pair hvc.ne hva.ne hvb.ne hca hab hbc
      hc_spec.symm ha_spec.symm hb_spec.symm hφ_e3 hφ_e1 hφ_e2 rfl rfl
    have h_same_w : ∀ {u₁ u₂ w₁ w₂ : V₂} {e_₁ e_₂ : G₁.edgeSet}
        {h₁ : G₂.Adj u₁ w₁} {h₂ : G₂.Adj u₂ w₂}, u₁ ≠ u₂ → u₁ ∈ ({x, y, z} : Set V₂) →
        u₂ ∈ ({x, y, z} : Set V₂) → w₁ ≠ x → w₁ ≠ y → w₁ ≠ z → w₂ ≠ x → w₂ ≠ y → w₂ ≠ z →
        φ e_₁ = ⟨s(u₁, w₁), h₁⟩ → φ e_₂ = ⟨s(u₂, w₂), h₂⟩ → G₁.lineGraph.Adj e_₁ e_₂ → w₁ = w₂ := by
      intro u₁ u₂ w₁ w₂ e_₁ e_₂ _ _ hu12 hu1 hu2 hw1x hw1y hw1z hw2x hw2y hw2z he1 he2 hadj
      obtain ⟨_, p, hp1, hp2⟩ := lineGraph_adj_iff_exists.mp (φ.map_adj_iff.mpr hadj)
      rcases Sym2.mem_iff.mp ((congrArg Subtype.val he1) ▸ hp1) with rfl | rfl <;>
        rcases Sym2.mem_iff.mp ((congrArg Subtype.val he2) ▸ hp2) with h | h
      · exact absurd h hu12
      · exfalso; rcases hu1 with rfl | rfl | rfl
        exacts [hw2x h.symm, hw2y h.symm, hw2z h.symm]
      · exfalso; rcases hu2 with rfl | rfl | rfl
        exacts [hw1x h, hw1y h, hw1z h]
      · exact h
    have h_line_adj : ∀ {p q r : V₁} {hpq : G₁.Adj p q} {hqr : G₁.Adj q r},
        p ≠ q → q ≠ r → p ≠ r → G₁.lineGraph.Adj ⟨s(p, q), hpq⟩ ⟨s(q, r), hqr⟩ :=
      fun hpqr _ hpr ↦ lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hpr (by
        have hval : s(_, _) = s(_, _) := congrArg Subtype.val h
        rcases Sym2.mem_iff.mp (by rw [← hval]; exact Sym2.mem_mk_left _ _) with h' | h'
        exacts [absurd h' hpqr, h']), _, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    have hex_w : ∃ w : V₂, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧
        (∀ h : G₁.Adj a b, ∃ hyw : G₂.Adj y w, φ ⟨s(a, b), h⟩ = ⟨s(y, w), hyw⟩) ∧
        (∀ h : G₁.Adj b c, ∃ hzw : G₂.Adj z w, φ ⟨s(b, c), h⟩ = ⟨s(z, w), hzw⟩) ∧
        (∀ h : G₁.Adj c a, ∃ hxw : G₂.Adj x w, φ ⟨s(c, a), h⟩ = ⟨s(x, w), hxw⟩) := by
      by_cases hab_adj : G₁.Adj a b
      · obtain ⟨w, hyw, hwx, hwy, hwz, hφ_ab⟩ := hex_ab hab_adj
        refine ⟨w, hwx, hwy, hwz, fun _ ↦ ⟨hyw, hφ_ab⟩, fun hbc_adj ↦ ?_, fun hca_adj ↦ ?_⟩
        · obtain ⟨w', hzw', hw'y, hw'z, hw'x, hφ_bc⟩ := hex_bc hbc_adj
          have hww' := h_same_w hyz_ne (by simp) (by simp) hwx hwy hwz hw'x hw'y hw'z
            hφ_ab hφ_bc (h_line_adj hab hbc hca.symm)
          subst hww'; exact ⟨hzw', hφ_bc⟩
        · obtain ⟨w', hxw', hw'z, hw'x, hw'y, hφ_ca⟩ := hex_ca hca_adj
          have hww' := h_same_w hxy_ne.symm (by simp) (by simp) hwx hwy hwz hw'x hw'y hw'z
            hφ_ab hφ_ca (h_line_adj hca hab hbc.symm).symm
          subst hww'; exact ⟨hxw', hφ_ca⟩
      · by_cases hbc_adj : G₁.Adj b c
        · obtain ⟨w, hzw, hwy, hwz, hwx, hφ_bc⟩ := hex_bc hbc_adj
          refine ⟨w, hwx, hwy, hwz, fun h ↦ absurd h hab_adj, fun _ ↦ ⟨hzw, hφ_bc⟩,
            fun hca_adj ↦ ?_⟩
          obtain ⟨w', hxw', hw'z, hw'x, hw'y, hφ_ca⟩ := hex_ca hca_adj
          have hww' := h_same_w hzx_ne (by simp) (by simp) hwx hwy hwz hw'x hw'y hw'z
            hφ_bc hφ_ca (h_line_adj hbc hca hab.symm)
          subst hww'; exact ⟨hxw', hφ_ca⟩
        · have hca_adj : G₁.Adj c a := by
            by_contra hnca
            exact hp_all ⟨decide_eq_false hab_adj, decide_eq_false hbc_adj, decide_eq_false hnca⟩
          obtain ⟨w, hxw, hwz, hwx, hwy, hφ_ca⟩ := hex_ca hca_adj
          exact ⟨w, hwx, hwy, hwz, fun h ↦ absurd h hab_adj, fun h ↦ absurd h hbc_adj,
            fun _ ↦ ⟨hxw, hφ_ca⟩⟩
    obtain ⟨w, hwx, hwy, hwz, hw_ab, hw_bc, hw_ca⟩ := hex_w
    have hE₂_cases : ∀ f : G₂.edgeSet, f ∈ ({f₁, f₂, f₃} : Set G₂.edgeSet) ∨
        (∃ h : G₁.Adj a b, f = ⟨s(y, w), (hw_ab h).1⟩) ∨
        (∃ h : G₁.Adj b c, f = ⟨s(z, w), (hw_bc h).1⟩) ∨
        (∃ h : G₁.Adj c a, f = ⟨s(x, w), (hw_ca h).1⟩) := by
      intro f
      rcases hE₁_cases (φ.symm f) with hm | heq | heq | heq
      · left; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
        rcases hm with hm | hm | hm
        exacts [Or.inl ((φ.symm_apply_eq.mp hm).trans hφ_e1),
          Or.inr (Or.inl ((φ.symm_apply_eq.mp hm).trans hφ_e2)),
          Or.inr (Or.inr ((φ.symm_apply_eq.mp hm).trans hφ_e3))]
      · have hab_adj : G₁.Adj a b := by rw [← mem_edgeSet, ← heq]; exact (φ.symm f).2
        exact Or.inr (Or.inl ⟨hab_adj, (φ.apply_symm_apply f).symm.trans
          ((congrArg φ (Subtype.ext heq)).trans (hw_ab hab_adj).2)⟩)
      · have hbc_adj : G₁.Adj b c := by rw [← mem_edgeSet, ← heq]; exact (φ.symm f).2
        exact Or.inr (Or.inr (Or.inl ⟨hbc_adj, (φ.apply_symm_apply f).symm.trans
          ((congrArg φ (Subtype.ext heq)).trans (hw_bc hbc_adj).2)⟩))
      · have hca_adj : G₁.Adj c a := by rw [← mem_edgeSet, ← heq]; exact (φ.symm f).2
        exact Or.inr (Or.inr (Or.inr ⟨hca_adj, (φ.apply_symm_apply f).symm.trans
          ((congrArg φ (Subtype.ext heq)).trans (hw_ca hca_adj).2)⟩))
    have hf_extra : ∀ {u : V₂} (huw : G₂.Adj u w),
        (∃ h : G₁.Adj a b, (⟨s(u, w), huw⟩ : G₂.edgeSet) = ⟨s(y, w), (hw_ab h).1⟩) ∨
        (∃ h : G₁.Adj b c, (⟨s(u, w), huw⟩ : G₂.edgeSet) = ⟨s(z, w), (hw_bc h).1⟩) ∨
        (∃ h : G₁.Adj c a, (⟨s(u, w), huw⟩ : G₂.edgeSet) = ⟨s(x, w), (hw_ca h).1⟩) := by
      intro u huw
      rcases hE₂_cases ⟨s(u, w), huw⟩ with hf_mem | h | h | h
      · exfalso; rcases hf_mem with h | h | h
        · have hval : s(u, w) = s(x, y) := congrArg Subtype.val h
          rcases Sym2.mem_iff.mp (hval ▸ Sym2.mem_mk_right u w) with rfl | rfl <;> contradiction
        · have hval : s(u, w) = s(y, z) := congrArg Subtype.val h
          rcases Sym2.mem_iff.mp (hval ▸ Sym2.mem_mk_right u w) with rfl | rfl <;> contradiction
        · have hval : s(u, w) = s(z, x) := congrArg Subtype.val h
          rcases Sym2.mem_iff.mp (hval ▸ Sym2.mem_mk_right u w) with rfl | rfl <;> contradiction
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
    have hV₂_cover : ∀ u : V₂, u ∈ ({x, y, z, w} : Set V₂) := fun u ↦ by
      obtain ⟨p⟩ := hG₂ x u
      refine walk_mem_closed_set (fun {q₁ q₂} hadj _ ↦ ?_) (by simp) p
      have hq_mem : ∀ (u₁ u₂ : V₂) {h' : G₂.Adj u₁ u₂},
          (⟨s(q₁, q₂), hadj⟩ : G₂.edgeSet) = ⟨s(u₁, u₂), h'⟩ → u₁ ∈ ({x, y, z, w} : Set V₂) →
          u₂ ∈ ({x, y, z, w} : Set V₂) → q₂ ∈ ({x, y, z, w} : Set V₂) :=
        fun u₁ u₂ _ heq hu1 hu2 ↦ by
          have hval : s(q₁, q₂) = s(u₁, u₂) := congrArg Subtype.val heq
          rcases Sym2.mem_iff.mp (by rw [← hval]; exact Sym2.mem_mk_right q₁ q₂) with h' | h'
          exacts [h' ▸ hu1, h' ▸ hu2]
      rcases hE₂_cases ⟨s(q₁, q₂), hadj⟩ with (h | h | h) | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      exacts [hq_mem x y h (by simp) (by simp), hq_mem y z h (by simp) (by simp),
        hq_mem z x h (by simp) (by simp), hq_mem y w h (by simp) (by simp),
        hq_mem z w h (by simp) (by simp), hq_mem x w h (by simp) (by simp)]
    have h_neq_w : ∀ (u₁ u₂ : V₂) {h₁ : G₂.Adj u₁ w} {h₂ : G₂.Adj u₂ w},
        u₁ ≠ u₂ → u₁ ≠ w → (⟨s(u₁, w), h₁⟩ : G₂.edgeSet) ≠ ⟨s(u₂, w), h₂⟩ :=
      fun u₁ u₂ _ _ hu12 hu1w heq ↦ by
        have hval : s(u₁, w) = s(u₂, w) := congrArg Subtype.val heq
        rcases Sym2.mem_iff.mp (by rw [← hval]; exact Sym2.mem_mk_left u₁ w) with h | h
        exacts [hu12 h, hu1w h]
    have hyw_iff : G₂.Adj y w ↔ G₁.Adj a b := ⟨fun h ↦ (hf_extra h).elim (fun ⟨h, _⟩ ↦ h)
      (fun h ↦ h.elim (fun ⟨_, heq⟩ ↦ absurd heq (h_neq_w y z hyz_ne hwy.symm))
        (fun ⟨_, heq⟩ ↦ absurd heq (h_neq_w y x hxy_ne.symm hwy.symm))), fun h ↦ (hw_ab h).1⟩
    have hzw_iff : G₂.Adj z w ↔ G₁.Adj b c := ⟨fun h ↦ (hf_extra h).elim
      (fun ⟨_, heq⟩ ↦ absurd heq (h_neq_w z y hyz_ne.symm hwz.symm))
      (fun h ↦ h.elim (fun ⟨h, _⟩ ↦ h)
        (fun ⟨_, heq⟩ ↦ absurd heq (h_neq_w z x hzx_ne hwz.symm))), fun h ↦ (hw_bc h).1⟩
    have hxw_iff : G₂.Adj x w ↔ G₁.Adj c a := ⟨fun h ↦ (hf_extra h).elim
      (fun ⟨_, heq⟩ ↦ absurd heq (h_neq_w x y hxy_ne hwx.symm))
      (fun h ↦ h.elim (fun ⟨_, heq⟩ ↦ absurd heq (h_neq_w x z hzx_ne.symm hwx.symm))
        (fun ⟨h, _⟩ ↦ h)), fun h ↦ (hw_ca h).1⟩
    let g₂ : Fin 4 → V₂ := fun | 0 => x | 1 => y | 2 => z | 3 => w
    have hg₂_inj : Function.Injective g₂ := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only [g₂] at h
      all_goals first
        | rfl | exact absurd h hxy_ne | exact absurd h hxy_ne.symm | exact absurd h hyz_ne
        | exact absurd h hyz_ne.symm | exact absurd h hzx_ne | exact absurd h hzx_ne.symm
        | exact absurd h hwx | exact absurd h hwx.symm | exact absurd h hwy
        | exact absurd h hwy.symm | exact absurd h hwz | exact absurd h hwz.symm
    have hg₂_surj : Function.Surjective g₂ := fun u ↦ by
      have hu := hV₂_cover u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    let iso₂ : whitneyH2 p₀ p₁ p₂ ≃g G₂ :=
      { toEquiv := Equiv.ofBijective g₂ ⟨hg₂_inj, hg₂_surj⟩,
        map_rel_iff' := fun {i j} ↦ whitneyH2_rel_of_adj hp₀ hp₁ hp₂ hxy hyz hzx
          hyw_iff hzw_iff hxw_iff g₂ rfl rfl rfl rfl i j }
    have hp_one : p₀ = true ∨ p₁ = true ∨ p₂ = true := by
      revert hp_all; cases p₀ <;> cases p₁ <;> cases p₂ <;> decide
    obtain ⟨hmid⟩ := whitneyH1_iso_whitneyH2 p₀ p₁ p₂ hp_one
    exact Or.inl ⟨(hG₁_iso.trans hmid).trans iso₂⟩
private lemma star_subset_of_no_triangle_image {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (hGB : GB.Connected) (ψ : GA.lineGraph ≃g GB.lineGraph)
    (hno : ¬ ∃ a : A, ∃ x y z : B, ∃ (_ : x ≠ y) (_ : y ≠ z) (_ : x ≠ z)
      (hxy : GB.Adj x y) (hyz : GB.Adj y z) (hzx : GB.Adj z x),
      ψ '' GA.incidentEdgeSet a = {⟨s(x, y), hxy⟩, ⟨s(y, z), hyz⟩, ⟨s(z, x), hzx⟩})
    (a : A) : ∃ b : B, ψ '' GA.incidentEdgeSet a ⊆ GB.incidentEdgeSet b := by
  have : Nonempty B := hGB.nonempty
  have hcl : GB.lineGraph.IsClique (ψ '' GA.incidentEdgeSet a) := by
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    exact ψ.map_adj_iff.mpr
      (GA.isClique_incidentEdgeSet a he₁ he₂ fun h ↦ hne (congrArg ψ h))
  rcases isClique_lineGraph_cases hcl with
    h | ⟨x, y, z, hxy_ne, hyz_ne, hxz_ne, hxy, hyz, hzx, himg⟩
  exacts [h, absurd ⟨a, x, y, z, hxy_ne, hyz_ne, hxz_ne, hxy, hyz, hzx, himg⟩ hno]
/-- **Whitney's Isomorphism Theorem**: if `G₁` and `G₂` are finite connected simple graphs and
`φ : G₁.lineGraph ≃g G₂.lineGraph`, then `G₁ ≃g G₂`, except when `{G₁, G₂} = {K₃, K_{1,3}}`. -/
theorem Connected.iso_or_triangle_star_of_lineGraph_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (φ : G₁.lineGraph ≃g G₂.lineGraph) :
    Nonempty (G₁ ≃g G₂) ∨
      (Nonempty (G₁ ≃g completeGraph (Fin 3)) ∧ Nonempty (G₂ ≃g starGraph (0 : Fin 4))) ∨
      (Nonempty (G₁ ≃g starGraph (0 : Fin 4)) ∧ Nonempty (G₂ ≃g completeGraph (Fin 3))) := by
  classical
  have : Fintype G₁.edgeSet := Fintype.ofFinite _
  by_cases hle : Fintype.card G₁.edgeSet ≤ 1
  · exact Or.inl (whitney_small_edge_case hG₁ hG₂ φ hle)
  · have h2 : 2 ≤ Nat.card G₁.edgeSet := by rw [Nat.card_eq_fintype_card]; omega
    by_cases hf_tri : ∃ v : V₁, ∃ x y z : V₂, ∃ (_ : x ≠ y) (_ : y ≠ z) (_ : x ≠ z)
        (hxy : G₂.Adj x y) (hyz : G₂.Adj y z) (hzx : G₂.Adj z x),
        φ '' G₁.incidentEdgeSet v = {⟨s(x, y), hxy⟩, ⟨s(y, z), hyz⟩, ⟨s(z, x), hzx⟩}
    · obtain ⟨v, x, y, z, hxy_ne, hyz_ne, hxz_ne, hxy, hyz, hzx, himg⟩ := hf_tri
      rcases whitney_triangle_case hG₁ hG₂ φ v x y z hxy_ne hyz_ne hxz_ne.symm
          hxy hyz hzx himg with h | h
      exacts [Or.inl h, Or.inr (Or.inr h)]
    · by_cases hg_tri : ∃ w : V₂, ∃ a b c : V₁, ∃ (_ : a ≠ b) (_ : b ≠ c) (_ : a ≠ c)
          (hab : G₁.Adj a b) (hbc : G₁.Adj b c) (hca : G₁.Adj c a),
          φ.symm '' G₂.incidentEdgeSet w = {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, a), hca⟩}
      · obtain ⟨w, a, b, c, hab_ne, hbc_ne, hac_ne, hab, hbc, hca, himg⟩ := hg_tri
        rcases whitney_triangle_case hG₂ hG₁ φ.symm w a b c hab_ne hbc_ne hac_ne.symm
            hab hbc hca himg with h | h
        exacts [Or.inl (h.map RelIso.symm), Or.inr (Or.inl ⟨h.2, h.1⟩)]
      · exact Or.inl (whitney_star_to_star_case hG₁ hG₂ φ h2
          (star_subset_of_no_triangle_image hG₂ φ hf_tri)
          (star_subset_of_no_triangle_image hG₁ φ.symm hg_tri))
/-- **Whitney's Isomorphism Theorem (unique-reconstruction form)**: if `G₁` and `G₂` are finite
connected simple graphs with `G₁.lineGraph ≃g G₂.lineGraph` and `{G₁, G₂} ≠ {K₃, K_{1,3}}`, then
`G₁ ≃g G₂`. -/
theorem Connected.iso_of_lineGraph_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (h₁ : ¬ (Nonempty (G₁ ≃g completeGraph (Fin 3)) ∧ Nonempty (G₂ ≃g starGraph (0 : Fin 4))))
    (h₂ : ¬ (Nonempty (G₁ ≃g starGraph (0 : Fin 4)) ∧ Nonempty (G₂ ≃g completeGraph (Fin 3)))) :
    Nonempty (G₁ ≃g G₂) := by
  rcases hG₁.iso_or_triangle_star_of_lineGraph_iso hG₂ φ with h | h | h
  exacts [h, absurd h h₁, absurd h h₂]
/-- **Whitney's theorem (`≥ 4` edges)**: `4 ≤ |E(G₁)|` and `L(G₁) ≃g L(G₂)` imply `G₁ ≃g G₂`. -/
theorem Connected.iso_of_lineGraph_iso_of_four_le_card_edgeSet {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [Fintype G₁.edgeSet]
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (h4 : 4 ≤ Fintype.card G₁.edgeSet) : Nonempty (G₁ ≃g G₂) := by
  classical
  have hcard_k3 : Fintype.card (completeGraph (Fin 3)).edgeSet = 3 := by decide
  have hcard_star : Fintype.card (starGraph (0 : Fin 4)).edgeSet = 3 := by decide
  refine hG₁.iso_of_lineGraph_iso hG₂ φ ?_ ?_
  · rintro ⟨⟨ψ⟩, _⟩; have := Fintype.card_congr ψ.mapEdgeSet; omega
  · rintro ⟨⟨ψ⟩, _⟩; have := Fintype.card_congr ψ.mapEdgeSet; omega
/-- **Whitney's theorem (`≥ 5` vertices)**: `5 ≤ |V₁|` and `L(G₁) ≃g L(G₂)` imply `G₁ ≃g G₂`. -/
theorem Connected.iso_of_lineGraph_iso_of_five_le_card {V₁ V₂ : Type*} [Fintype V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (φ : G₁.lineGraph ≃g G₂.lineGraph) (h5 : 5 ≤ Fintype.card V₁) : Nonempty (G₁ ≃g G₂) := by
  refine hG₁.iso_of_lineGraph_iso hG₂ φ ?_ ?_
  · rintro ⟨⟨ψ⟩, _⟩; have := Fintype.card_congr ψ.toEquiv; simp at this; omega
  · rintro ⟨⟨ψ⟩, _⟩; have := Fintype.card_congr ψ.toEquiv; simp at this; omega

end WhitneyTheorem

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses
/-- The line graph of `completeGraph (Fin 3)` is isomorphic to `⊤ : SimpleGraph (Fin 3)`. -/
noncomputable def lineGraphCompleteThreeIsoTop :
    (completeGraph (Fin 3)).lineGraph ≃g (⊤ : SimpleGraph (Fin 3)) := by
  let f : Fin 3 → (completeGraph (Fin 3)).edgeSet := fun
    | 0 => ⟨s(0, 1), by decide⟩ | 1 => ⟨s(1, 2), by decide⟩ | 2 => ⟨s(2, 0), by decide⟩
  have hinj : Function.Injective f := fun a b h ↦ by
    have hval := congrArg Subtype.val h; fin_cases a <;> fin_cases b <;> simp [f] at hval ⊢
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨u, v⟩, he⟩; fin_cases u <;> fin_cases v <;> simp at he
    exacts [⟨0, rfl⟩, ⟨2, Subtype.ext Sym2.eq_swap⟩, ⟨0, Subtype.ext Sym2.eq_swap⟩,
      ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨1, Subtype.ext Sym2.eq_swap⟩]
  exact RelIso.symm
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩,
      map_rel_iff' := fun {a b} ↦ by
        change (completeGraph (Fin 3)).lineGraph.Adj (f a) (f b) ↔
          (⊤ : SimpleGraph (Fin 3)).Adj a b
        rw [lineGraph_adj_iff_exists, hinj.ne_iff]; fin_cases a <;> fin_cases b <;> simp [f] }
/-- Isomorphism `(completeGraph (Fin 3)).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph`. -/
noncomputable def lineGraphCompleteThreeIsoStarFour :
    (completeGraph (Fin 3)).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph :=
  lineGraphCompleteThreeIsoTop.trans lineGraphStarGraphFourIso.symm
/-- `completeGraph (Fin 3)` and `starGraph (0 : Fin 4)` are not isomorphic. -/
theorem isEmpty_iso_completeGraph_three_starGraph_four :
    IsEmpty (completeGraph (Fin 3) ≃g starGraph (0 : Fin 4)) :=
  ⟨fun φ ↦ by have := Fintype.card_congr φ.toEquiv; simp at this⟩
/-- **Sharpness witness**: `K₃` and `K_{1,3}` are non-isomorphic with isomorphic line graphs. -/
theorem whitney_triangle_star_witness :
    Nonempty ((completeGraph (Fin 3)).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph) ∧
      IsEmpty (completeGraph (Fin 3) ≃g starGraph (0 : Fin 4)) ∧
      (completeGraph (Fin 3)).Connected ∧ (starGraph (0 : Fin 4)).Connected :=
  ⟨⟨lineGraphCompleteThreeIsoStarFour⟩, isEmpty_iso_completeGraph_three_starGraph_four,
    connected_top, connected_starGraph 0⟩
/-- None of Beineke's nine forbidden graphs is a line graph. -/
theorem not_isLineGraph_beinekeForbiddenGraph (i : Fin 9) :
    ¬ PaperLib.SimpleGraph.IsLineGraph (beinekeForbiddenGraph i).2 :=
  not_isLineGraph_of_embedding_beinekeForbiddenGraph i (Embedding.refl)
/-- Exact edge counts `(3, 7, 9, 7, 8, 9, 9, 10, 11)` of Beineke's nine minimal non-line-graphs. -/
theorem beinekeForbiddenGraph_edge_counts :
    (starGraph (0 : Fin 4)).edgeFinset.card = 3 ∧ beinekeL2Graph.edgeFinset.card = 7 ∧
      k5MinusEdgeGraph.edgeFinset.card = 9 ∧ beinekeL4Graph.edgeFinset.card = 7 ∧
      beinekeL7Graph.edgeFinset.card = 8 ∧ beinekeL5Graph.edgeFinset.card = 9 ∧
      beinekeL8Graph.edgeFinset.card = 9 ∧ beinekeL9Graph.edgeFinset.card = 10 ∧
      beinekeL6Graph.edgeFinset.card = 11 := by decide

end Witnesses

end SimpleGraph
