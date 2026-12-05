module

public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Geodetic Digraphs, Geodetic Girth, Directed Moore Bound, and Permutation Digraphs

This module develops `k`-geodetic directed graphs (`Digraph V`, permitting self-loops unless
excluded by `1 ≤ k`), extended geodetic girth (`Digraph.geodeticGirth`), the directed Moore bound
(`Digraph.mooreBound`), and permutation digraphs (`Digraph.permDigraph`):

1. **`k`-geodecity (`Digraph.IsGeodetic`)**:
   uniqueness of directed walks (`TauCeti.ArrowWalk D.AdjHom u v`) of length at most `k`, closure
   under injective homomorphisms, spanning/induced subdigraphs, `j ≤ k`, converse, and isomorphism;
   triviality at `k = 0` and on `⊥`; structural consequences `IsLoopless` (`1 ≤ k`), `IsOriented`
   (`2 ≤ k`), `(k + 1 : ℕ∞) ≤ D.egirth`, unique `2`-step paths and triangle exclusion (`2 ≤ k`);
   and `IsOrientationOf.isGeodetic_of_le_egirth` (`(2 * k + 1 : ℕ∞) ≤ H.egirth`).
2. **Extended geodetic girth (`Digraph.geodeticGirth`)**:
   `⨆ (k : ℕ) (_ : D.IsGeodetic k), (k : ℕ∞)`, order characterizations `le_geodeticGirth_iff` and
   `geodeticGirth_eq_coe_iff`, antitonicity, converse/isomorphism invariance, `geodeticGirth_bot`,
   and `D.geodeticGirth + 1 ≤ D.egirth`.
3. **Directed Moore bound (`Digraph.mooreBound`)**:
   `∑ i ∈ Finset.range (k + 1), d ^ i`, layer lower bounds `d ^ i ≤ (D.distLayer u i).ncard`,
   `mooreBound d k ≤ Fintype.card V`, and `∃ v, (D.outDegree v) ^ k < Fintype.card V` and
   `∃ v, (D.outDegree v : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / k)`.
4. **Permutation digraphs (`Digraph.permDigraph d k`)**:
   digraphs on `Fin k ↪ Fin (d + k)` with looplessness, vertex count `(d + k).descFactorial k`,
   `k`-geodecity, `permDigraphReverseIso`, `d`-diregularity (`1 ≤ k`), and arc count
   `d * (d + k).descFactorial k`.
5. **Finite witnesses**:
   explicit witnesses on `Digraph.cycleFinFive` and `permDigraph 2 2`.

## Main declarations

- `Digraph.IsGeodetic`, `Digraph.Hom.isGeodetic_of_injective`, `Digraph.IsGeodetic.anti`,
  `Digraph.IsGeodetic.of_le`, `Digraph.IsGeodetic.induce`, `Digraph.isGeodetic_reverse_iff`,
  `Digraph.Iso.isGeodetic_iff`, `Digraph.isGeodetic_bot`, `Digraph.isGeodetic_zero`,
  `Digraph.IsGeodetic.isLoopless`, `Digraph.IsGeodetic.isOriented`, `Digraph.IsGeodetic.le_egirth`,
  `Digraph.IsGeodetic.two_paths_eq`, `Digraph.IsGeodetic.not_adj_of_two_path`,
  `Digraph.IsOrientationOf.isGeodetic_of_le_egirth`
- `Digraph.geodeticGirth`, `Digraph.le_geodeticGirth_iff`, `Digraph.IsGeodetic.le_geodeticGirth`,
  `Digraph.isGeodetic_of_le_geodeticGirth`, `Digraph.geodeticGirth_eq_coe_iff`,
  `Digraph.geodeticGirth_add_one_le_egirth`
- `Digraph.mooreBound`, `Digraph.mooreBound_zero`, `Digraph.mooreBound_succ`,
  `Digraph.pow_le_mooreBound`, `Digraph.pow_lt_mooreBound`,
  `Digraph.IsGeodetic.card_distLayer_ge`, `Digraph.IsGeodetic.mooreBound_le_card`,
  `Digraph.IsGeodetic.exists_outDegree_pow_lt_card`, `Digraph.IsGeodetic.exists_outDegree_le_rpow`
- `Digraph.permDigraph`, `Digraph.isLoopless_permDigraph`, `Digraph.card_permDigraph_vertex`,
  `Digraph.isGeodetic_permDigraph`, `Digraph.permDigraphReverseIso`,
  `Digraph.outDegree_permDigraph`, `Digraph.inDegree_permDigraph`, `Digraph.arcCount_permDigraph`
- `Digraph.cycleFinFive`, `Digraph.cycleFinFive_geodetic_witness`,
  `Digraph.permDigraph_two_two_witness`
-/

@[expose] public section

open Finset Function

namespace Digraph

section Helpers
variable {V : Type*}

private def reverseArrowWalk {D : Digraph V} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk D.AdjHom u v → TauCeti.ArrowWalk D.reverse.AdjHom v u
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    ((TauCeti.ArrowWalk.nil _).cons ⟨(reverse_adj D _ _).mpr e.down⟩).comp (reverseArrowWalk p)

private lemma length_reverseArrowWalk {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : (reverseArrowWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    let s : TauCeti.ArrowWalk D.reverse.AdjHom y x :=
      (TauCeti.ArrowWalk.nil (Q := D.reverse.AdjHom) y).cons ⟨(reverse_adj D y x).mpr e.down⟩
    have hcomp : (s.comp (reverseArrowWalk q)).length = s.length + (reverseArrowWalk q).length :=
      @Quiver.Path.length_comp V ⟨D.reverse.AdjHom⟩ y x s u (reverseArrowWalk q)
    change (s.comp (reverseArrowWalk q)).length = TauCeti.ArrowWalk.length q + 1
    rw [hcomp, ih]; change 1 + TauCeti.ArrowWalk.length q = TauCeti.ArrowWalk.length q + 1; omega

private lemma vertices_reverseArrowWalk {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : (reverseArrowWalk p).vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    let e' : D.reverse.AdjHom y x := ⟨(reverse_adj D y x).mpr e.down⟩
    change (((TauCeti.ArrowWalk.nil y).cons e').comp (reverseArrowWalk q)).vertices =
      (TauCeti.ArrowWalk.cons q e).vertices.reverse
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

private def toSimpleGraphWalk {D : Digraph V} {H : SimpleGraph V} (h : D.IsOrientationOf H)
    {u : V} : ∀ {v : V}, TauCeti.ArrowWalk D.AdjHom u v → H.Walk u v
  | _, @Quiver.Path.nil _ .(_) _ => SimpleGraph.Walk.nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (toSimpleGraphWalk h p).concat (h.adj_of_adj e.down)

private lemma length_toSimpleGraphWalk {D : Digraph V} {H : SimpleGraph V}
    (h : D.IsOrientationOf H) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (toSimpleGraphWalk h p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    change ((toSimpleGraphWalk h q).concat (h.adj_of_adj e.down)).length =
      TauCeti.ArrowWalk.length q + 1
    rw [SimpleGraph.Walk.length_concat, ih]

private lemma support_toSimpleGraphWalk {D : Digraph V} {H : SimpleGraph V}
    (h : D.IsOrientationOf H) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (toSimpleGraphWalk h p).support = p.vertices := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    change ((toSimpleGraphWalk h q).concat (h.adj_of_adj e.down)).support =
      (TauCeti.ArrowWalk.cons q e).vertices
    rw [SimpleGraph.Walk.support_concat, ih, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]

private lemma mem_edges_toSimpleGraphWalk {D : Digraph V} {H : SimpleGraph V}
    (h : D.IsOrientationOf H) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v)
    {e : Sym2 V} (he : e ∈ (toSimpleGraphWalk h p).edges) :
    ∃ (x y : V) (a : D.AdjHom x y), ⟨x, y, a⟩ ∈ p.arrows ∧ e = s(x, y) := by
  induction p with
  | nil => simp [toSimpleGraphWalk] at he
  | @cons x y q a ih =>
    change e ∈ ((toSimpleGraphWalk h q).concat (h.adj_of_adj a.down)).edges at he
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨x', y', a', ha', heq⟩ := ih he
      refine ⟨x', y', a', ?_, heq⟩
      rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append]; exact .inl ha'
    · refine ⟨x, y, a, ?_, rfl⟩
      rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]; exact .inr rfl

private lemma isPath_of_isOrientationOf_of_length_le {D : Digraph V} {H : SimpleGraph V}
    (h : D.IsOrientationOf H) {k : ℕ} (heg : (k + 1 : ℕ∞) ≤ H.egirth) {u : V} :
    ∀ {v : V} (p : TauCeti.ArrowWalk D.AdjHom u v), p.length ≤ k → p.IsPath
  | _, @Quiver.Path.nil _ .(_) _, _ => TauCeti.ArrowWalk.isPath_nil u
  | _, @Quiver.Path.cons _ .(_) _ x y q e, hlen => by
    have hqlen : TauCeti.ArrowWalk.length q ≤ k := by
      change TauCeti.ArrowWalk.length q + 1 ≤ k at hlen; omega
    have hq : TauCeti.ArrowWalk.IsPath q := isPath_of_isOrientationOf_of_length_le h heg q hqlen
    by_cases hy : y ∈ TauCeti.ArrowWalk.vertices q
    · exfalso
      obtain ⟨q₁, q₂, hqeq⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u x q y hy
      have hqcomp : TauCeti.ArrowWalk.IsPath (TauCeti.ArrowWalk.comp q₁ q₂) := by
        have hqeq' : q = TauCeti.ArrowWalk.comp q₁ q₂ := hqeq; rw [← hqeq']; exact hq
      have hq₂ : TauCeti.ArrowWalk.IsPath q₂ := TauCeti.ArrowWalk.IsPath.of_comp_right hqcomp
      let wq₂ : H.Walk y x := toSimpleGraphWalk h q₂
      have hwq₂_path : wq₂.IsPath := SimpleGraph.Walk.IsPath.mk' <| by
        rw [support_toSimpleGraphWalk]; exact (TauCeti.ArrowWalk.isPath_def _).mp hq₂
      have hedge : s(y, x) ∉ wq₂.reverse.edges := by
        intro hmem; rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem
        obtain ⟨a, b, a', ha', hs⟩ := mem_edges_toSimpleGraphWalk h q₂ hmem
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h.isOriented.not_adj_symm e.down a'.down
        · exact TauCeti.ArrowWalk.IsPath.fst_ne_of_mem_arrows hq₂ ha' rfl
      have hcyc : (SimpleGraph.Walk.cons (h.adj_of_adj e.down).symm wq₂.reverse).IsCycle :=
        (SimpleGraph.Walk.cons_isCycle_iff wq₂.reverse (h.adj_of_adj e.down).symm).mpr
          ⟨(SimpleGraph.Walk.isPath_reverse_iff wq₂).mpr hwq₂_path, hedge⟩
      have hq₂_len : TauCeti.ArrowWalk.length q₂ ≤ TauCeti.ArrowWalk.length q := by
        have hcomp_len : TauCeti.ArrowWalk.length q₁ + TauCeti.ArrowWalk.length q₂ =
            TauCeti.ArrowWalk.length q := by
          rw [← @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u y q₁ x q₂, ← hqeq]
        omega
      have hcast : k + 1 ≤
          (SimpleGraph.Walk.cons (h.adj_of_adj e.down).symm wq₂.reverse).length :=
        Nat.cast_le.mp (heg.trans hcyc.egirth_le_length)
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse,
        length_toSimpleGraphWalk] at hcast
      change TauCeti.ArrowWalk.length q + 1 ≤ k at hlen; omega
    · rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons]
      exact ((TauCeti.ArrowWalk.isPath_def _).mp hq).concat hy

end Helpers

section IsGeodetic
variable {V W : Type*}

/-- A digraph `D` is `k`-geodetic if between every ordered pair `(u, v)` there is at most one
directed walk (`TauCeti.ArrowWalk D.AdjHom u v`) of length at most `k`. -/
def IsGeodetic (D : Digraph V) (k : ℕ) : Prop :=
  ∀ u v : V, ∀ p q : TauCeti.ArrowWalk D.AdjHom u v, p.length ≤ k → q.length ≤ k → p = q

/-- Definitional unfolding of `Digraph.IsGeodetic`. -/
lemma isGeodetic_def (D : Digraph V) (k : ℕ) :
    D.IsGeodetic k =
      ∀ u v : V, ∀ p q : TauCeti.ArrowWalk D.AdjHom u v, p.length ≤ k → q.length ≤ k → p = q := rfl

/-- Characterization of `Digraph.IsGeodetic`. -/
@[grind =] theorem isGeodetic_iff {D : Digraph V} {k : ℕ} :
    D.IsGeodetic k ↔
      ∀ u v : V, ∀ p q : TauCeti.ArrowWalk D.AdjHom u v, p.length ≤ k → q.length ≤ k → p = q := .rfl

/-- Pulling back along an injective digraph homomorphism preserves `k`-geodecity. -/
theorem Hom.isGeodetic_of_injective {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    (hinj : Injective φ) {k : ℕ} (h : E.IsGeodetic k) : D.IsGeodetic k := by
  intro u v p q hp hq
  have hverts : (φ.mapArrowWalk p).vertices = (φ.mapArrowWalk q).vertices :=
    congrArg TauCeti.ArrowWalk.vertices
      (h (φ u) (φ v) (φ.mapArrowWalk p) (φ.mapArrowWalk q) (by simpa using hp) (by simpa using hq))
  rw [φ.vertices_mapArrowWalk, φ.vertices_mapArrowWalk] at hverts
  exact TauCeti.ArrowWalk.vertices_injective ((List.map_injective_iff.mpr hinj) hverts)

/-- `k`-geodecity is downward closed under spanning subdigraph inclusion. -/
theorem IsGeodetic.anti {D₁ D₂ : Digraph V} {k : ℕ} (hle : D₁ ≤ D₂) (h : D₂.IsGeodetic k) :
    D₁.IsGeodetic k :=
  Hom.isGeodetic_of_injective (⟨id, fun hadj ↦ hle hadj⟩ : D₁.Hom D₂) injective_id h

/-- A `k`-geodetic digraph is `j`-geodetic for every `j ≤ k`. -/
theorem IsGeodetic.of_le {D : Digraph V} {j k : ℕ} (hjk : j ≤ k) (h : D.IsGeodetic k) :
    D.IsGeodetic j := fun u v p q hp hq ↦ h u v p q (hp.trans hjk) (hq.trans hjk)

/-- Induced subdigraphs of a `k`-geodetic digraph are `k`-geodetic. -/
theorem IsGeodetic.induce {D : Digraph V} {k : ℕ} (h : D.IsGeodetic k) (S : Set V) :
    (D.induce S).IsGeodetic k :=
  Hom.isGeodetic_of_injective
    (⟨Subtype.val, fun hadj ↦ induce_adj.mp hadj⟩ : (D.induce S).Hom D) Subtype.val_injective h

/-- Reversing all arcs preserves `k`-geodecity. -/
theorem IsGeodetic.reverse {D : Digraph V} {k : ℕ} (h : D.IsGeodetic k) :
    D.reverse.IsGeodetic k := by
  intro u v p q hp hq
  have hverts := congrArg TauCeti.ArrowWalk.vertices
    (h v u (reverseArrowWalk p) (reverseArrowWalk q)
      ((length_reverseArrowWalk p).le.trans hp) ((length_reverseArrowWalk q).le.trans hq))
  rw [vertices_reverseArrowWalk, vertices_reverseArrowWalk] at hverts
  exact TauCeti.ArrowWalk.vertices_injective (List.reverse_injective hverts)

/-- Arc reversal preserves and reflects `k`-geodecity. -/
@[simp] theorem isGeodetic_reverse_iff {D : Digraph V} {k : ℕ} :
    D.reverse.IsGeodetic k ↔ D.IsGeodetic k :=
  ⟨fun h ↦ by simpa [reverse_reverse] using h.reverse, fun h ↦ h.reverse⟩

/-- Digraph isomorphisms preserve and reflect `k`-geodecity. -/
theorem Iso.isGeodetic_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ} :
    D.IsGeodetic k ↔ E.IsGeodetic k :=
  ⟨fun h ↦ Hom.isGeodetic_of_injective φ.symm.toRelEmbedding.toRelHom φ.symm.injective h,
   fun h ↦ Hom.isGeodetic_of_injective φ.toRelEmbedding.toRelHom φ.injective h⟩

/-- The empty digraph `⊥` is `k`-geodetic for every `k`. -/
@[simp] theorem isGeodetic_bot (k : ℕ) : (⊥ : Digraph V).IsGeodetic k := by
  intro u v p q _ _
  cases p with
  | nil => cases q with | nil => rfl | cons _ e => exact e.down.elim
  | cons _ e => exact e.down.elim

/-- Every digraph is `0`-geodetic. -/
@[simp] theorem isGeodetic_zero (D : Digraph V) : D.IsGeodetic 0 := by
  intro u v p q hp hq
  cases p with
  | nil => cases q with | nil => rfl | cons _ _ => simp at hq
  | cons _ _ => simp at hp

/-- Every `k`-geodetic digraph with `1 ≤ k` is loopless. -/
theorem IsGeodetic.isLoopless {D : Digraph V} {k : ℕ} (hk : 1 ≤ k) (h : D.IsGeodetic k) :
    D.IsLoopless := by
  intro v hv
  let p : TauCeti.ArrowWalk D.AdjHom v v := (TauCeti.ArrowWalk.nil v).cons ⟨hv⟩
  have hlen : p.length = 0 :=
    congrArg TauCeti.ArrowWalk.length (h v v p (TauCeti.ArrowWalk.nil v) hk (Nat.zero_le k))
  simp [p] at hlen

/-- Every `k`-geodetic digraph with `2 ≤ k` is oriented (asymmetric). -/
theorem IsGeodetic.isOriented {D : Digraph V} {k : ℕ} (hk : 2 ≤ k) (h : D.IsGeodetic k) :
    D.IsOriented := by
  intro u v huv hvu
  let p : TauCeti.ArrowWalk D.AdjHom u u := ((TauCeti.ArrowWalk.nil u).cons ⟨huv⟩).cons ⟨hvu⟩
  have hlen : p.length = 0 :=
    congrArg TauCeti.ArrowWalk.length (h u u p (TauCeti.ArrowWalk.nil u) hk (Nat.zero_le k))
  simp [p] at hlen

/-- Every `k`-geodetic digraph has extended digirth at least `k + 1`. -/
theorem IsGeodetic.le_egirth {D : Digraph V} {k : ℕ} (h : D.IsGeodetic k) :
    (k + 1 : ℕ∞) ≤ D.egirth := by
  rw [le_egirth_iff]; intro v c hc
  have hpos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  by_contra! hlt
  have hle : c.length ≤ k :=
    Nat.lt_succ_iff.mp (Nat.cast_lt.mp (by simpa using hlt : (c.length : ℕ∞) < ((k + 1 : ℕ) : ℕ∞)))
  have hlen : c.length = 0 :=
    congrArg TauCeti.ArrowWalk.length (h v v c (TauCeti.ArrowWalk.nil v) hle (Nat.zero_le k))
  omega

/-- In a `k`-geodetic digraph with `2 ≤ k`, any two directed paths of length `2` between the same
endpoints share the same intermediate vertex. -/
theorem IsGeodetic.two_paths_eq {D : Digraph V} {k : ℕ} (hk : 2 ≤ k) (h : D.IsGeodetic k)
    {u x y v : V} (hux : D.Adj u x) (hxv : D.Adj x v) (huy : D.Adj u y) (hyv : D.Adj y v) :
    x = y := by
  let p : TauCeti.ArrowWalk D.AdjHom u v := ((TauCeti.ArrowWalk.nil u).cons ⟨hux⟩).cons ⟨hxv⟩
  let q : TauCeti.ArrowWalk D.AdjHom u v := ((TauCeti.ArrowWalk.nil u).cons ⟨huy⟩).cons ⟨hyv⟩
  have hverts : p.vertices = q.vertices := congrArg TauCeti.ArrowWalk.vertices (h u v p q hk hk)
  simp only [p, q, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
    List.concat_eq_append, List.cons_append, List.nil_append, List.cons.injEq] at hverts
  exact hverts.2.1

/-- In a `k`-geodetic digraph with `2 ≤ k`, a directed `2`-step path from `u` to `v` excludes a
direct arc `(u, v)`. -/
theorem IsGeodetic.not_adj_of_two_path {D : Digraph V} {k : ℕ} (hk : 2 ≤ k)
    (h : D.IsGeodetic k) {u x v : V} (hux : D.Adj u x) (hxv : D.Adj x v) : ¬ D.Adj u v := by
  intro huv
  let p : TauCeti.ArrowWalk D.AdjHom u v := ((TauCeti.ArrowWalk.nil u).cons ⟨hux⟩).cons ⟨hxv⟩
  let q : TauCeti.ArrowWalk D.AdjHom u v := (TauCeti.ArrowWalk.nil u).cons ⟨huv⟩
  have hlen : p.length = q.length :=
    congrArg TauCeti.ArrowWalk.length (h u v p q hk (by change 1 ≤ k; omega))
  simp [p, q] at hlen

/-- Any orientation of a simple graph `H` of extended girth at least `2 * k + 1` is `k`-geodetic. -/
theorem IsOrientationOf.isGeodetic_of_le_egirth {D : Digraph V} {H : SimpleGraph V}
    (h : D.IsOrientationOf H) {k : ℕ} (heg : (2 * k + 1 : ℕ∞) ≤ H.egirth) :
    D.IsGeodetic k := by
  rcases eq_or_ne k 0 with rfl | _
  · exact isGeodetic_zero D
  have heg_k : (k + 1 : ℕ∞) ≤ H.egirth :=
    (show (k + 1 : ℕ∞) ≤ (2 * k + 1 : ℕ∞) by exact_mod_cast show k + 1 ≤ 2 * k + 1 by omega).trans
      heg
  intro u v p q hp hq; by_contra hne
  let wp : H.Walk u v := toSimpleGraphWalk h p
  let wq : H.Walk u v := toSimpleGraphWalk h q
  have hwp_path : wp.IsPath := SimpleGraph.Walk.IsPath.mk' <| by
    rw [support_toSimpleGraphWalk]
    exact (TauCeti.ArrowWalk.isPath_def _).mp (isPath_of_isOrientationOf_of_length_le h heg_k p hp)
  have hwq_path : wq.IsPath := SimpleGraph.Walk.IsPath.mk' <| by
    rw [support_toSimpleGraphWalk]
    exact (TauCeti.ArrowWalk.isPath_def _).mp (isPath_of_isOrientationOf_of_length_le h heg_k q hq)
  have hw_ne : wp ≠ wq := fun heq ↦ hne <| TauCeti.ArrowWalk.vertices_injective <| by
    rw [← support_toSimpleGraphWalk h p, ← support_toSimpleGraphWalk h q]
    exact congrArg SimpleGraph.Walk.support heq
  obtain ⟨_, _, _, c, hc_cyc, hc_len⟩ := hwp_path.exists_isCycle_length_le_add_of_ne hwq_path hw_ne
  have hle_eg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (c.length : ℕ∞) := by
    have h1 := heg.trans hc_cyc.egirth_le_length
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h1
  have hcast : 2 * k + 1 ≤ c.length := Nat.cast_le.mp hle_eg
  rw [length_toSimpleGraphWalk, length_toSimpleGraphWalk] at hc_len; omega

end IsGeodetic

section GeodeticGirth
variable {V W : Type*}

/-- The extended geodetic girth of a digraph `D`: the supremum in `ℕ∞` of all `k : ℕ` for which
`D` is `k`-geodetic (`⊤` when `D` is `k`-geodetic for every `k`). -/
noncomputable def geodeticGirth (D : Digraph V) : ℕ∞ :=
  ⨆ (k : ℕ) (_ : D.IsGeodetic k), (k : ℕ∞)

/-- Definitional unfolding of `Digraph.geodeticGirth`. -/
lemma geodeticGirth_def (D : Digraph V) :
    D.geodeticGirth = ⨆ (k : ℕ) (_ : D.IsGeodetic k), (k : ℕ∞) := rfl

/-- `(n : ℕ∞) ≤ D.geodeticGirth` holds if and only if `D` is `n`-geodetic. -/
theorem le_geodeticGirth_iff {D : Digraph V} {n : ℕ} :
    (n : ℕ∞) ≤ D.geodeticGirth ↔ D.IsGeodetic n := by
  refine ⟨fun h ↦ ?_, fun hn ↦ le_iSup_of_le n (le_iSup_of_le hn le_rfl)⟩
  by_contra hnot
  have hn1 : 1 ≤ n := by by_contra h0; exact hnot ((show n = 0 by omega) ▸ isGeodetic_zero D)
  have hle : D.geodeticGirth ≤ ((n - 1 : ℕ) : ℕ∞) := iSup₂_le fun k hk ↦ by
    have hkn : k < n := by by_contra hge; exact hnot (hk.of_le (not_lt.mp hge))
    exact Nat.cast_le.mpr (by omega)
  have hnat : n ≤ n - 1 := Nat.cast_le.mp (h.trans hle); omega

/-- If `D` is `n`-geodetic, then `(n : ℕ∞) ≤ D.geodeticGirth`. -/
theorem IsGeodetic.le_geodeticGirth {D : Digraph V} {n : ℕ} (h : D.IsGeodetic n) :
    (n : ℕ∞) ≤ D.geodeticGirth := le_geodeticGirth_iff.mpr h

/-- If `(n : ℕ∞) ≤ D.geodeticGirth`, then `D` is `n`-geodetic. -/
theorem isGeodetic_of_le_geodeticGirth {D : Digraph V} {n : ℕ}
    (h : (n : ℕ∞) ≤ D.geodeticGirth) : D.IsGeodetic n := le_geodeticGirth_iff.mp h

/-- `D.geodeticGirth = (g : ℕ∞)` holds if and only if `D` is `g`-geodetic and not
`(g + 1)`-geodetic. -/
theorem geodeticGirth_eq_coe_iff {D : Digraph V} {g : ℕ} :
    D.geodeticGirth = g ↔ D.IsGeodetic g ∧ ¬ D.IsGeodetic (g + 1) := by
  constructor
  · intro heq; refine ⟨isGeodetic_of_le_geodeticGirth heq.symm.le, fun h1 ↦ ?_⟩
    have hnat : g + 1 ≤ g := Nat.cast_le.mp (heq ▸ h1.le_geodeticGirth); omega
  · rintro ⟨hg, hnot⟩; refine le_antisymm ?_ hg.le_geodeticGirth
    exact Order.le_of_lt_add_one <| by
      simpa using lt_of_not_ge (fun hle ↦ hnot (isGeodetic_of_le_geodeticGirth hle))

/-- Extended geodetic girth is antitone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem geodeticGirth_anti {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₂.geodeticGirth ≤ D₁.geodeticGirth := iSup₂_le fun _ hk ↦ (hk.anti h).le_geodeticGirth

/-- Arc reversal preserves extended geodetic girth. -/
@[simp] theorem geodeticGirth_reverse (D : Digraph V) :
    D.reverse.geodeticGirth = D.geodeticGirth := by simp [geodeticGirth_def]

/-- Digraph isomorphisms preserve extended geodetic girth. -/
theorem Iso.geodeticGirth_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.geodeticGirth = D.geodeticGirth := by simp only [geodeticGirth_def, ← φ.isGeodetic_iff]

/-- The empty digraph `⊥` has infinite extended geodetic girth `⊤`. -/
@[simp] theorem geodeticGirth_bot : (⊥ : Digraph V).geodeticGirth = ⊤ :=
  eq_top_iff.mpr <| le_of_forall_lt fun a ha ↦ by
    lift a to ℕ using ha.ne_top
    exact (le_geodeticGirth_iff.mpr (isGeodetic_bot (a + 1))).trans_lt' (by norm_cast; omega)

/-- For every digraph `D`, `D.geodeticGirth + 1 ≤ D.egirth`. -/
theorem geodeticGirth_add_one_le_egirth (D : Digraph V) : D.geodeticGirth + 1 ≤ D.egirth := by
  rw [geodeticGirth_def, ENat.iSup_add]; refine iSup_le fun k ↦ ?_
  by_cases hk : D.IsGeodetic k <;> [simp [hk, hk.le_egirth]; simp [hk, D.one_le_egirth]]

end GeodeticGirth

section MooreBound
variable {V : Type*}

/-- The directed Moore bound `M(d, k) = ∑ i ∈ Finset.range (k + 1), d ^ i`. -/
def mooreBound (d k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), d ^ i

/-- Definitional unfolding of `Digraph.mooreBound`. -/
lemma mooreBound_def (d k : ℕ) : mooreBound d k = ∑ i ∈ Finset.range (k + 1), d ^ i := rfl

/-- At `k = 0`, the directed Moore bound equals `1`. -/
@[simp, grind =] theorem mooreBound_zero (d : ℕ) : mooreBound d 0 = 1 := by simp [mooreBound_def]

/-- Step recurrence for `Digraph.mooreBound`. -/
theorem mooreBound_succ (d k : ℕ) : mooreBound d (k + 1) = mooreBound d k + d ^ (k + 1) := by
  simp [mooreBound_def, Finset.sum_range_succ]

/-- Always `d ^ k ≤ mooreBound d k`. -/
theorem pow_le_mooreBound (d k : ℕ) : d ^ k ≤ mooreBound d k :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))

/-- For `1 ≤ k`, `d ^ k < mooreBound d k`. -/
theorem pow_lt_mooreBound {d k : ℕ} (hk : 1 ≤ k) : d ^ k < mooreBound d k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [mooreBound_succ]
  have h1 : 1 ≤ mooreBound d m := by
    simpa [mooreBound_def] using Finset.single_le_sum (f := fun i ↦ d ^ i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos m))
  omega

/-- **Layer-size lower bound in `k`-geodetic digraphs**: if `1 ≤ k`, `D` is `k`-geodetic on a
finite vertex type `V`, and every vertex has outdegree at least `d`, then for every root `u` and
every `i ≤ k`, the `i`-th distance layer `D.distLayer u i` has cardinality at least `d ^ i`. -/
theorem IsGeodetic.card_distLayer_ge [Fintype V] {D : Digraph V} {k d : ℕ} (hk : 1 ≤ k)
    (hgeo : D.IsGeodetic k) (hd : ∀ v : V, d ≤ D.outDegree v) (u : V) {i : ℕ} (hi : i ≤ k) :
    d ^ i ≤ (D.distLayer u i).ncard := by
  classical
  have hloop : D.IsLoopless := hgeo.isLoopless hk
  induction i with
  | zero => simp [distLayer_zero]
  | succ j ih =>
    have hj_le : j ≤ k := by omega
    have ihj : d ^ j ≤ (D.distLayer u j).ncard := ih hj_le
    let A : Finset V := (D.distLayer u j).toFinset
    let B : Finset V := (D.distLayer u (j + 1)).toFinset
    let S : Finset ((_ : V) × V) := A.sigma fun w ↦ Finset.univ.filter fun z ↦ D.Adj w z
    have hmaps : Set.MapsTo Sigma.snd (S : Set ((_ : V) × V)) (B : Set V) := by
      rintro ⟨w, z⟩ hmem
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
        true_and, S, A, B, Set.mem_toFinset, mem_distLayer_iff] at hmem ⊢
      rcases hmem with ⟨hw, hwz⟩
      rcases eq_or_ne j 0 with rfl | _
      · have hwu : u = w := edist_eq_zero_iff.mp hw
        subst hwu; simpa using hloop.edist_eq_one_iff_adj.mpr hwz
      · obtain ⟨p, _, hp_len⟩ := exists_isPath_length_eq_of_edist_eq_coe hw
        let p' : TauCeti.ArrowWalk D.AdjHom u z := p.cons ⟨hwz⟩
        refine le_antisymm (by simpa [p', hp_len] using edist_le_length p') ?_
        by_contra! hlt
        obtain ⟨q, hq_len⟩ := edist_le_iff_exists_arrowWalk.mp
          (Order.le_of_lt_add_one (by simpa using hlt : D.edist u z < (j : ℕ∞) + 1))
        have hp'k : p'.length ≤ k := by change p.length + 1 ≤ k; rw [hp_len]; exact hi
        have hlen_eq : p'.length = q.length :=
          congrArg TauCeti.ArrowWalk.length (hgeo u z p' q hp'k (hq_len.trans hj_le))
        change p.length + 1 = q.length at hlen_eq; omega
    have hinj : (S : Set ((_ : V) × V)).InjOn Sigma.snd := by
      rintro ⟨w₁, z₁⟩ h₁ ⟨w₂, z₂⟩ h₂ heqz; dsimp only at heqz; subst heqz
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
        true_and, S, A, Set.mem_toFinset, mem_distLayer_iff] at h₁ h₂
      obtain ⟨p₁, _, hp₁_len⟩ := exists_isPath_length_eq_of_edist_eq_coe h₁.1
      obtain ⟨p₂, _, hp₂_len⟩ := exists_isPath_length_eq_of_edist_eq_coe h₂.1
      have heq := hgeo u z₁ (p₁.cons ⟨h₁.2⟩) (p₂.cons ⟨h₂.2⟩)
        (by change p₁.length + 1 ≤ k; rw [hp₁_len]; exact hi)
        (by change p₂.length + 1 ≤ k; rw [hp₂_len]; exact hi)
      have hrev := congrArg (List.reverse ∘ TauCeti.ArrowWalk.vertices) heq
      simp only [Function.comp_apply, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.reverse_append, List.reverse_singleton, List.singleton_append,
        TauCeti.ArrowWalk.reverse_vertices, List.cons.injEq] at hrev
      obtain ⟨_, hw_eq, _⟩ := hrev; subst hw_eq; rfl
    have hS_le_B : #S ≤ #B := Finset.card_le_card_of_injOn Sigma.snd hmaps hinj
    have hpow_le_S : d ^ (j + 1) ≤ #S := by
      rw [Finset.card_sigma, pow_succ]
      calc d ^ j * d ≤ #A * d :=
            Nat.mul_le_mul_right d (by simpa [A, Set.ncard_eq_toFinset_card'] using ihj)
        _ = ∑ _w ∈ A, d := by simp [mul_comm]
        _ ≤ ∑ w ∈ A, #(Finset.univ.filter fun z ↦ D.Adj w z) :=
          Finset.sum_le_sum fun w _ ↦ by simpa [outDegree_eq_card_filter] using hd w
    rw [← Set.ncard_eq_toFinset_card' _] at hS_le_B; exact hpow_le_S.trans hS_le_B

/-- **Directed Moore bound**: if `1 ≤ k`, `D` is `k`-geodetic on a finite nonempty vertex type `V`,
and every vertex has outdegree at least `d`, then `mooreBound d k ≤ Fintype.card V`. -/
theorem IsGeodetic.mooreBound_le_card [Fintype V] [Nonempty V] {D : Digraph V} {k d : ℕ}
    (hk : 1 ≤ k) (hgeo : D.IsGeodetic k) (hd : ∀ v : V, d ≤ D.outDegree v) :
    mooreBound d k ≤ Fintype.card V := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  let s : Finset ℕ := Finset.range (k + 1)
  have hdisj : (s : Set ℕ).PairwiseDisjoint (fun i ↦ (D.distLayer u i).toFinset) :=
    fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hwi hwj ↦
      Set.disjoint_left.mp (D.pairwise_disjoint_distLayer u hij)
        (Set.mem_toFinset.mp hwi) (Set.mem_toFinset.mp hwj)
  calc mooreBound d k = ∑ i ∈ s, d ^ i := rfl
    _ ≤ ∑ i ∈ s, (D.distLayer u i).ncard := Finset.sum_le_sum fun i hi ↦
      hgeo.card_distLayer_ge hk hd u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = ∑ i ∈ s, #(D.distLayer u i).toFinset :=
      Finset.sum_congr rfl fun i _ ↦ Set.ncard_eq_toFinset_card' _
    _ = #(s.biUnion fun i ↦ (D.distLayer u i).toFinset) := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card V := by simpa [Finset.card_univ] using Finset.card_le_univ _

/-- In any `k`-geodetic digraph (`1 ≤ k`) on a finite nonempty vertex type `V`, some vertex
satisfies `(D.outDegree v) ^ k < Fintype.card V`. -/
theorem IsGeodetic.exists_outDegree_pow_lt_card [Fintype V] [Nonempty V] {D : Digraph V}
    {k : ℕ} (hk : 1 ≤ k) (hgeo : D.IsGeodetic k) :
    ∃ v : V, (D.outDegree v) ^ k < Fintype.card V := by
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ D.outDegree Finset.univ_nonempty
  exact ⟨v, (pow_lt_mooreBound hk).trans_le
    (hgeo.mooreBound_le_card hk fun w ↦ hv w (Finset.mem_univ w))⟩

/-- In any `k`-geodetic digraph (`1 ≤ k`) on a finite nonempty vertex type `V`, some vertex
satisfies `(D.outDegree v : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / k)`. -/
theorem IsGeodetic.exists_outDegree_le_rpow [Fintype V] [Nonempty V] {D : Digraph V}
    {k : ℕ} (hk : 1 ≤ k) (hgeo : D.IsGeodetic k) :
    ∃ v : V, (D.outDegree v : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) := by
  obtain ⟨v, hv⟩ := hgeo.exists_outDegree_pow_lt_card hk; refine ⟨v, ?_⟩
  have hle : ((D.outDegree v : ℝ) ^ (k : ℝ)) ≤ (Fintype.card V : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hv.le
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hle
    (one_div_nonneg.mpr hkpos.le)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hkpos.ne', Real.rpow_one] at hrpow
  exact hrpow

end MooreBound

section PermDigraph

/-- The permutation digraph `P(d, k)` on embeddings `Fin k ↪ Fin (d + k)`, with an arc from `x`
to `y` when `0 < k`, `y` shifts `x` left by one position (`x(i + 1) = y(i)` for `i + 1 < k`), and
the newly appended symbol `y(k - 1)` differs from `x(0)`. -/
def permDigraph (d k : ℕ) : Digraph (Fin k ↪ Fin (d + k)) where
  Adj x y :=
    0 < k ∧ (∀ (i : ℕ) (hi : i + 1 < k), x ⟨i + 1, hi⟩ = y ⟨i, by omega⟩) ∧
      ∀ hk0 : 0 < k, y ⟨k - 1, Nat.sub_lt hk0 one_pos⟩ ≠ x ⟨0, hk0⟩

/-- Definitional unfolding of `Digraph.permDigraph`. -/
lemma permDigraph_def (d k : ℕ) :
    permDigraph d k = ⟨fun x y ↦ 0 < k ∧
      (∀ (i : ℕ) (hi : i + 1 < k), x ⟨i + 1, hi⟩ = y ⟨i, by omega⟩) ∧
      ∀ hk0 : 0 < k, y ⟨k - 1, Nat.sub_lt hk0 one_pos⟩ ≠ x ⟨0, hk0⟩⟩ := rfl

/-- Adjacency characterization for `Digraph.permDigraph`. -/
@[simp, grind =] theorem permDigraph_adj {d k : ℕ} (x y : Fin k ↪ Fin (d + k)) :
    (permDigraph d k).Adj x y ↔ 0 < k ∧
      (∀ (i : ℕ) (hi : i + 1 < k), x ⟨i + 1, hi⟩ = y ⟨i, by omega⟩) ∧
      ∀ hk0 : 0 < k, y ⟨k - 1, Nat.sub_lt hk0 one_pos⟩ ≠ x ⟨0, hk0⟩ := .rfl

/-- Adjacency in `permDigraph d k` is decidable. -/
instance instDecidableRelPermDigraphAdj (d k : ℕ) : DecidableRel (permDigraph d k).Adj :=
  fun x y ↦ if hk0 : 0 < k then by
      refine decidable_of_iff
        ((∀ i : Fin (k - 1), x ⟨i.1 + 1, by omega⟩ = y ⟨i.1, by omega⟩) ∧
          y ⟨k - 1, Nat.sub_lt hk0 one_pos⟩ ≠ x ⟨0, hk0⟩) ?_
      exact ⟨fun ⟨hshift, hne⟩ ↦ ⟨hk0, fun i hi ↦ hshift ⟨i, by omega⟩, fun _ ↦ hne⟩,
        fun ⟨_, hshift, hne⟩ ↦ ⟨fun i ↦ hshift i.1 (by omega), hne hk0⟩⟩
    else isFalse (fun h ↦ hk0 h.1)

/-- Every permutation digraph `permDigraph d k` is loopless. -/
theorem isLoopless_permDigraph (d k : ℕ) : (permDigraph d k).IsLoopless := by
  intro x h; rw [permDigraph_adj] at h; rcases h with ⟨hk0, hshift, hne⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk0) with hk1 | hk2
  · subst hk1; exact hne hk0 rfl
  · have hval : (1 : ℕ) = 0 := congrArg Fin.val (x.injective (hshift 0 hk2)); omega

/-- The number of vertices of `permDigraph d k` is `(d + k).descFactorial k`. -/
theorem card_permDigraph_vertex (d k : ℕ) :
    Fintype.card (Fin k ↪ Fin (d + k)) = (d + k).descFactorial k := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private lemma permDigraph_walk_get_add {d k : ℕ} {x : Fin k ↪ Fin (d + k)} :
    ∀ {y : Fin k ↪ Fin (d + k)} (p : TauCeti.ArrowWalk (permDigraph d k).AdjHom x y)
      (i : ℕ) (hi : i + p.length < k), y ⟨i, by omega⟩ = x ⟨i + p.length, hi⟩
  | _, @Quiver.Path.nil _ .(_) _, _, _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e, i, hi => by
    have hq : i + 1 + TauCeti.ArrowWalk.length q < k := by
      change i + (TauCeti.ArrowWalk.length q + 1) < k at hi; omega
    rw [(e.down.2.1 i (by omega)).symm, permDigraph_walk_get_add q (i + 1) hq]
    congr 1; exact Fin.ext (by dsimp; change i + 1 + TauCeti.ArrowWalk.length q = i +
      (TauCeti.ArrowWalk.length q + 1); omega)

private lemma permDigraph_walk_drop_not_mem_range {d k : ℕ} (hk0 : 0 < k)
    {x : Fin k ↪ Fin (d + k)} :
    ∀ {y : Fin k ↪ Fin (d + k)} (p : TauCeti.ArrowWalk (permDigraph d k).AdjHom x y)
      (hp0 : 0 < p.length) (hpk : p.length ≤ k), y ⟨k - p.length, by omega⟩ ∉ Set.range x
  | _, @Quiver.Path.nil _ .(_) _, hp_pos, _ => by simp [TauCeti.ArrowWalk.length] at hp_pos
  | _, @Quiver.Path.cons _ .(_) _ z y q e, _, hp_le => by
    change TauCeti.ArrowWalk.length q + 1 ≤ k at hp_le
    rcases Nat.eq_zero_or_pos (TauCeti.ArrowWalk.length q) with hq0 | hq_pos
    · have hxz : x = z := @Quiver.Path.eq_of_length_zero _ ⟨(permDigraph d k).AdjHom⟩ x z q hq0
      subst hxz; change y ⟨k - (TauCeti.ArrowWalk.length q + 1), by omega⟩ ∉ Set.range x
      rw [(Fin.ext (by dsimp; omega) : (⟨k - (TauCeti.ArrowWalk.length q + 1), by omega⟩ : Fin k) =
        ⟨k - 1, Nat.sub_lt hk0 one_pos⟩)]
      rintro ⟨j, hj⟩
      by_cases hj0 : j.1 = 0
      · exact e.down.2.2 hk0 (hj.symm.trans (congrArg x (Fin.ext hj0)))
      · obtain ⟨i, hi⟩ : ∃ i, j.1 = i + 1 := ⟨j.1 - 1, by omega⟩
        have hik : i + 1 < k := by rw [← hi]; exact j.isLt
        have hxy : y ⟨k - 1, Nat.sub_lt hk0 one_pos⟩ = y ⟨i, by omega⟩ :=
          hj.symm.trans ((Fin.ext hi : j = ⟨i + 1, hik⟩) ▸ e.down.2.1 i hik)
        have hval := congrArg Fin.val (y.injective hxy); dsimp only at hval; omega
    · change y ⟨k - (TauCeti.ArrowWalk.length q + 1), by omega⟩ ∉ Set.range x
      have hstep := e.down.2.1 (k - (TauCeti.ArrowWalk.length q + 1)) (by omega)
      have hidx : (⟨k - (TauCeti.ArrowWalk.length q + 1) + 1, by omega⟩ : Fin k) =
          ⟨k - TauCeti.ArrowWalk.length q, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hstep, hidx]; exact permDigraph_walk_drop_not_mem_range hk0 q hq_pos (by omega)

private lemma permDigraph_walk_length_eq {d k : ℕ} (hk0 : 0 < k)
    {x y : Fin k ↪ Fin (d + k)} (p q : TauCeti.ArrowWalk (permDigraph d k).AdjHom x y)
    (hp : p.length ≤ k) (hq : q.length ≤ k) : p.length = q.length := by
  rcases lt_or_eq_of_le hp with hp_lt | hp_eq <;> rcases lt_or_eq_of_le hq with hq_lt | hq_eq
  · have h1 := permDigraph_walk_get_add p 0 (by simpa using hp_lt)
    have h2 := permDigraph_walk_get_add q 0 (by simpa using hq_lt)
    simpa using congrArg Fin.val (x.injective (h1.symm.trans h2))
  · exfalso
    have hnot := permDigraph_walk_drop_not_mem_range hk0 q (by rw [hq_eq]; exact hk0) hq
    rw [(Fin.ext (by dsimp; omega) : (⟨k - q.length, by omega⟩ : Fin k) = ⟨0, hk0⟩)] at hnot
    exact hnot ⟨⟨0 + p.length, by simpa using hp_lt⟩,
      (permDigraph_walk_get_add p 0 (by simpa using hp_lt)).symm⟩
  · exfalso
    have hnot := permDigraph_walk_drop_not_mem_range hk0 p (by rw [hp_eq]; exact hk0) hp
    rw [(Fin.ext (by dsimp; omega) : (⟨k - p.length, by omega⟩ : Fin k) = ⟨0, hk0⟩)] at hnot
    exact hnot ⟨⟨0 + q.length, by simpa using hq_lt⟩,
      (permDigraph_walk_get_add q 0 (by simpa using hq_lt)).symm⟩
  · exact hp_eq.trans hq_eq.symm

private lemma permDigraph_walk_eq_of_length_eq {d k : ℕ} (hk0 : 0 < k)
    {x : Fin k ↪ Fin (d + k)} :
    ∀ (n : ℕ), n ≤ k → ∀ (y : Fin k ↪ Fin (d + k))
      (p q : TauCeti.ArrowWalk (permDigraph d k).AdjHom x y),
      p.length = n → q.length = n → p = q
  | 0, _, _, p, q, hp, hq => by
    cases p with
    | nil => cases q with | nil => rfl | cons _ _ => simp at hq
    | cons _ _ => simp at hp
  | m + 1, hnk, _, p, q, hp, hq => by
    cases p with
    | nil => simp at hp
    | @cons z₁ _ p' e₁ =>
      cases q with
      | nil => simp at hq
      | @cons z₂ _ q' e₂ =>
        have hp' : TauCeti.ArrowWalk.length p' = m := by
          change TauCeti.ArrowWalk.length p' + 1 = m + 1 at hp; omega
        have hq' : TauCeti.ArrowWalk.length q' = m := by
          change TauCeti.ArrowWalk.length q' + 1 = m + 1 at hq; omega
        have hz : z₁ = z₂ := DFunLike.ext z₁ z₂ fun j ↦ by
          by_cases hj0 : j.1 = 0
          · rw [(Fin.ext hj0 : j = ⟨0, hk0⟩), permDigraph_walk_get_add p' 0 (by omega),
              permDigraph_walk_get_add q' 0 (by omega)]
            congr 1; exact Fin.ext (by dsimp; rw [hp', hq'])
          · obtain ⟨i, hi⟩ : ∃ i, j.1 = i + 1 := ⟨j.1 - 1, by omega⟩
            have hik : i + 1 < k := by rw [← hi]; exact j.isLt
            rw [(Fin.ext hi : j = ⟨i + 1, hik⟩), e₁.down.2.1 i hik, e₂.down.2.1 i hik]
        subst hz
        have hsub := permDigraph_walk_eq_of_length_eq hk0 m (by omega) z₁ p' q' hp' hq'
        subst hsub; cases e₁; cases e₂; rfl

/-- Every permutation digraph `permDigraph d k` is `k`-geodetic. -/
theorem isGeodetic_permDigraph (d k : ℕ) : (permDigraph d k).IsGeodetic k := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact isGeodetic_zero _
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  intro x y p q hp hq
  exact permDigraph_walk_eq_of_length_eq hk0 p.length hp y p q rfl
    (permDigraph_walk_length_eq hk0 p q hp hq).symm

private lemma finRev_mk {k : ℕ} (a b : ℕ) (ha : a < k) (hb : b < k) (hab : k - 1 - a = b) :
    Fin.rev ⟨a, ha⟩ = ⟨b, hb⟩ := Fin.ext (by simp [Fin.val_rev]; omega)

/-- Reversing tuples via `Fin.rev` gives an isomorphism from `permDigraph d k` onto its converse
`(permDigraph d k).reverse`. -/
def permDigraphReverseIso (d k : ℕ) :
    (permDigraph d k).Iso (permDigraph d k).reverse where
  toFun x := Fin.revPerm.toEmbedding.trans x
  invFun x := Fin.revPerm.toEmbedding.trans x
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, reverse_adj, permDigraph_adj, Embedding.trans_apply,
      Equiv.toEmbedding_apply, Fin.revPerm_apply]
    refine ⟨fun ⟨hk0, hshift, hne⟩ ↦ ⟨hk0, fun i hi ↦ ?_, fun hk0' ↦ ?_⟩,
      fun ⟨hk0, hshift, hne⟩ ↦ ⟨hk0, fun i hi ↦ ?_, fun hk0' ↦ ?_⟩⟩
    · have h := hshift (k - 2 - i) (by omega)
      rw [finRev_mk (k - 2 - i + 1) i (by omega) (by omega) (by omega),
        finRev_mk (k - 2 - i) (i + 1) (by omega) hi (by omega)] at h; exact h.symm
    · have h := hne hk0
      rw [finRev_mk (k - 1) 0 (Nat.sub_lt hk0 one_pos) hk0' (by omega),
        finRev_mk 0 (k - 1) hk0 (Nat.sub_lt hk0' one_pos) (by omega)] at h; exact h.symm
    · have h := hshift (k - 2 - i) (by omega)
      rw [← finRev_mk i (k - 2 - i + 1) (by omega) (by omega) (by omega),
        ← finRev_mk (i + 1) (k - 2 - i) hi (by omega) (by omega)] at h; exact h.symm
    · have h := hne hk0
      rw [finRev_mk (k - 1) 0 (Nat.sub_lt hk0' one_pos) hk0 (by omega),
        finRev_mk 0 (k - 1) hk0' (Nat.sub_lt hk0 one_pos) (by omega)]; exact h.symm

/-- For `1 ≤ k`, every vertex of `permDigraph d k` has outdegree `d`. -/
theorem outDegree_permDigraph {d k : ℕ} (hk : 1 ≤ k) (x : Fin k ↪ Fin (d + k)) :
    (permDigraph d k).outDegree x = d := by
  rw [outDegree_eq_card_filter]
  let S : Finset (Fin (d + k)) := (Finset.univ.image x)ᶜ
  have hS : #S = d := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ x.injective, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]; omega
  calc
    #{w : Fin k ↪ Fin (d + k) | (permDigraph d k).Adj x w} = #S := by
      refine Finset.card_bij (fun y _ ↦ y ⟨k - 1, Nat.sub_lt hk one_pos⟩)
        (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_) (fun a ha ↦ ?_)
      · have hadj : (permDigraph d k).Adj x y := (Finset.mem_filter.mp hy).2
        simp only [S, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hxj
        by_cases hj0 : j.1 = 0
        · exact hadj.2.2 hk (hxj.symm.trans (congrArg x (Fin.ext hj0)))
        · obtain ⟨i, hi⟩ : ∃ i, j.1 = i + 1 := ⟨j.1 - 1, by omega⟩
          have hik : i + 1 < k := by rw [← hi]; exact j.isLt
          have hxy : x j = y ⟨i, by omega⟩ := (Fin.ext hi : j = ⟨i + 1, hik⟩) ▸ hadj.2.1 i hik
          have hval := congrArg Fin.val (y.injective (hxj.symm.trans hxy))
          dsimp only at hval; omega
      · have h₁ : (permDigraph d k).Adj x y₁ := (Finset.mem_filter.mp hy₁).2
        have h₂ : (permDigraph d k).Adj x y₂ := (Finset.mem_filter.mp hy₂).2
        ext j
        by_cases hj : j.1 + 1 < k
        · rw [(Fin.ext rfl : j = ⟨j.1, by omega⟩), ← h₁.2.1 j.1 hj, ← h₂.2.1 j.1 hj]
        · rw [(Fin.ext (by have := j.isLt; dsimp; omega) :
              j = ⟨k - 1, Nat.sub_lt hk one_pos⟩)]
          exact congrArg Fin.val heq
      · simp only [S, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
          not_exists] at ha
        let y : Fin k ↪ Fin (d + k) :=
          ⟨fun i ↦ if hi : i.1 + 1 < k then x ⟨i.1 + 1, hi⟩ else a, fun i j hij ↦ by
            dsimp only at hij
            by_cases hi : i.1 + 1 < k <;> by_cases hj : j.1 + 1 < k
            · simp only [hi, hj, ↓reduceDIte] at hij
              exact Fin.ext (by have := congrArg Fin.val (x.injective hij); dsimp at this; omega)
            · simp only [hi, hj, ↓reduceDIte] at hij; exact (ha ⟨i.1 + 1, hi⟩ hij).elim
            · simp only [hi, hj, ↓reduceDIte] at hij; exact (ha ⟨j.1 + 1, hj⟩ hij.symm).elim
            · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩
        have hnot : ¬ (k - 1 + 1 < k) := by omega
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hk, fun i hi ↦ ?_, fun _ ↦ ?_⟩, ?_⟩
        · change x ⟨i + 1, hi⟩ = if h' : i + 1 < k then x ⟨i + 1, h'⟩ else a
          split_ifs; rfl
        · change (if h' : k - 1 + 1 < k then x ⟨k - 1 + 1, h'⟩ else a) ≠ x ⟨0, hk⟩
          split_ifs; exact fun hax ↦ ha ⟨0, hk⟩ hax.symm
        · change (if h' : k - 1 + 1 < k then x ⟨k - 1 + 1, h'⟩ else a) = a
          split_ifs; rfl
    _ = d := hS

/-- For `1 ≤ k`, every vertex of `permDigraph d k` has indegree `d`. -/
theorem inDegree_permDigraph {d k : ℕ} (hk : 1 ≤ k) (x : Fin k ↪ Fin (d + k)) :
    (permDigraph d k).inDegree x = d := by
  rw [← outDegree_reverse, ← Digraph.Iso.outDegree_eq (permDigraphReverseIso d k).symm x]
  exact outDegree_permDigraph hk _

/-- For `1 ≤ k`, the total arc count of `permDigraph d k` is `d * (d + k).descFactorial k`. -/
theorem arcCount_permDigraph {d k : ℕ} (hk : 1 ≤ k) :
    (permDigraph d k).arcCount = d * (d + k).descFactorial k := by
  rw [← sum_outDegree_eq_arcCount]; simp [outDegree_permDigraph hk, mul_comm]

end PermDigraph

section Witnesses

/-- The directed `5`-cycle on `Fin 5`. -/
def cycleFinFive : Digraph (Fin 5) where Adj u v := (u.val + 1) % 5 = v.val

/-- Definitional unfolding of `Digraph.cycleFinFive`. -/
lemma cycleFinFive_def : cycleFinFive = ⟨fun u v : Fin 5 ↦ (u.val + 1) % 5 = v.val⟩ := rfl

/-- Adjacency characterization in `Digraph.cycleFinFive`. -/
@[simp, grind =] theorem cycleFinFive_adj (u v : Fin 5) :
    cycleFinFive.Adj u v ↔ (u.val + 1) % 5 = v.val := .rfl

private lemma cycleFinFive_walk_endpoint {u : Fin 5} :
    ∀ {v : Fin 5} (p : TauCeti.ArrowWalk cycleFinFive.AdjHom u v), v.val = (u.val + p.length) % 5
  | _, @Quiver.Path.nil _ .(_) _ => (Nat.mod_eq_of_lt u.isLt).symm
  | _, @Quiver.Path.cons _ .(_) _ x y q e => by
    change y.val = (u.val + (TauCeti.ArrowWalk.length q + 1)) % 5
    rw [← (e.down : (x.val + 1) % 5 = y.val), cycleFinFive_walk_endpoint q, Nat.mod_add_mod,
      add_assoc]

private lemma cycleFinFive_walk_eq_of_length_eq :
    ∀ (n : ℕ) {u v : Fin 5} (p q : TauCeti.ArrowWalk cycleFinFive.AdjHom u v),
      p.length = n → q.length = n → p = q
  | 0, _, _, p, q, hp, hq => by
    cases p with
    | nil => cases q with | nil => rfl | cons _ _ => simp at hq
    | cons _ _ => simp at hp
  | m + 1, _, v, p, q, hp, hq => by
    cases p with
    | nil => simp at hp
    | @cons z₁ _ p' e₁ =>
      cases q with
      | nil => simp at hq
      | @cons z₂ _ q' e₂ =>
        have h1 : (z₁.val + 1) % 5 = v.val := e₁.down
        have h2 : (z₂.val + 1) % 5 = v.val := e₂.down
        have hz : z₁ = z₂ := Fin.ext (by have := z₁.isLt; have := z₂.isLt; omega)
        subst hz
        have hsub := cycleFinFive_walk_eq_of_length_eq m p' q'
          (by change TauCeti.ArrowWalk.length p' + 1 = m + 1 at hp; omega)
          (by change TauCeti.ArrowWalk.length q' + 1 = m + 1 at hq; omega)
        subst hsub; cases e₁; cases e₂; rfl

/-- Active non-vacuity and sharpness witness on `Fin 5`: `cycleFinFive` is `4`-geodetic, is not
`5`-geodetic, and has exact extended geodetic girth `4`. -/
theorem cycleFinFive_geodetic_witness :
    cycleFinFive.IsGeodetic 4 ∧ ¬ cycleFinFive.IsGeodetic 5 ∧ cycleFinFive.geodeticGirth = 4 := by
  have h4 : cycleFinFive.IsGeodetic 4 := fun u v p q hp hq ↦ by
    have hmod : (u.val + p.length) % 5 = (u.val + q.length) % 5 :=
      (cycleFinFive_walk_endpoint p).symm.trans (cycleFinFive_walk_endpoint q)
    exact cycleFinFive_walk_eq_of_length_eq p.length p q rfl (by omega)
  have hnot5 : ¬ cycleFinFive.IsGeodetic 5 := fun h5 ↦ by
    let c : TauCeti.ArrowWalk cycleFinFive.AdjHom (0 : Fin 5) (0 : Fin 5) :=
      (((((TauCeti.ArrowWalk.nil (0 : Fin 5)).cons ⟨(cycleFinFive_adj 0 1).mpr rfl⟩).cons
        ⟨(cycleFinFive_adj 1 2).mpr rfl⟩).cons ⟨(cycleFinFive_adj 2 3).mpr rfl⟩).cons
          ⟨(cycleFinFive_adj 3 4).mpr rfl⟩).cons ⟨(cycleFinFive_adj 4 0).mpr rfl⟩
    have hlen := congrArg TauCeti.ArrowWalk.length
      (h5 0 0 c (TauCeti.ArrowWalk.nil 0) (le_refl 5) (Nat.zero_le 5))
    simp [c] at hlen
  exact ⟨h4, hnot5, geodeticGirth_eq_coe_iff.mpr ⟨h4, hnot5⟩⟩

/-- Active Moore-tight permutation-digraph witness: `permDigraph 2 2` has `12` vertices, `24`
arcs, constant outdegree and indegree `2`, is `2`-geodetic, is not `3`-geodetic, and has exact
extended geodetic girth `2`. -/
theorem permDigraph_two_two_witness :
    (permDigraph 2 2).IsGeodetic 2 ∧
      (∀ x : Fin 2 ↪ Fin (2 + 2), (permDigraph 2 2).outDegree x = 2) ∧
      (∀ x : Fin 2 ↪ Fin (2 + 2), (permDigraph 2 2).inDegree x = 2) ∧
      (permDigraph 2 2).arcCount = 24 ∧ Fintype.card (Fin 2 ↪ Fin (2 + 2)) = 12 ∧
      ¬ (permDigraph 2 2).IsGeodetic 3 ∧ (permDigraph 2 2).geodeticGirth = 2 := by
  have hgeo2 : (permDigraph 2 2).IsGeodetic 2 := isGeodetic_permDigraph 2 2
  have hnot3 : ¬ (permDigraph 2 2).IsGeodetic 3 := fun h3 ↦ by
    let x0 : Fin 2 ↪ Fin (2 + 2) := ⟨![0, 1], by decide⟩
    let x1 : Fin 2 ↪ Fin (2 + 2) := ⟨![1, 2], by decide⟩
    let x2 : Fin 2 ↪ Fin (2 + 2) := ⟨![2, 0], by decide⟩
    have mkAdj : ∀ a b : Fin 2 ↪ Fin (2 + 2),
        a ⟨1, by decide⟩ = b ⟨0, by decide⟩ → b ⟨1, by decide⟩ ≠ a ⟨0, by decide⟩ →
        (permDigraph 2 2).Adj a b := fun a b h1 h2 ↦ (permDigraph_adj a b).mpr
      ⟨by decide, fun i hi ↦ (by have hi0 : i = 0 := (by omega); subst hi0; exact h1), fun _ ↦ h2⟩
    let c : TauCeti.ArrowWalk (permDigraph 2 2).AdjHom x0 x0 :=
      (((TauCeti.ArrowWalk.nil x0).cons ⟨mkAdj x0 x1 rfl (by dsimp [x0, x1]; decide)⟩).cons
        ⟨mkAdj x1 x2 rfl (by dsimp [x1, x2]; decide)⟩).cons
      ⟨mkAdj x2 x0 rfl (by dsimp [x2, x0]; decide)⟩
    have hlen := congrArg TauCeti.ArrowWalk.length
      (h3 x0 x0 c (TauCeti.ArrowWalk.nil x0) (le_refl 3) (Nat.zero_le 3))
    simp [c] at hlen
  exact ⟨hgeo2, fun x ↦ outDegree_permDigraph (by decide) x,
    fun x ↦ inDegree_permDigraph (by decide) x,
    by rw [arcCount_permDigraph (by decide)]; decide,
    by rw [card_permDigraph_vertex]; decide,
    hnot3, geodeticGirth_eq_coe_iff.mpr ⟨hgeo2, hnot3⟩⟩

end Witnesses

end Digraph
