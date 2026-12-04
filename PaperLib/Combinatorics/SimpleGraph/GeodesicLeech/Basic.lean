module

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FinCases

/-!
# Geodesic Paths, Geodesic Leech Labelings, and Edge-Transitive Double Counting

This module establishes the general finite-graph theory of geodesic paths, the geodesic path
number $t_{\mathrm{gp}}(G)$, geodesic edge incidence counts, geodesic Leech labelings,
almost geodesic Leech labelings, edge-transitive double counting, and the smallest-missing-weight
(mex) principle on Mathlib's `SimpleGraph`.

## Main definitions

- `PaperLib.SimpleGraph.DirectedGeodesic`, `PaperLib.SimpleGraph.DirectedGeodesic.reverse`,
  `PaperLib.SimpleGraph.DirectedGeodesic.setoid`: directed geodesics and reversal quotient.
- `PaperLib.SimpleGraph.GeodesicPath`, `PaperLib.SimpleGraph.GeodesicPath.length`,
  `PaperLib.SimpleGraph.GeodesicPath.edgeFinset`, `PaperLib.SimpleGraph.GeodesicPath.ofEdge`,
  `PaperLib.SimpleGraph.GeodesicPath.mapIso`, `PaperLib.SimpleGraph.GeodesicPath.weight`:
  undirected geodesic paths and their invariants.
- `PaperLib.SimpleGraph.geodesicPathNum`, `PaperLib.SimpleGraph.edgeGeodesicCount`:
  $t_{\mathrm{gp}}(G)$ and edge geodesic incidence counts $k_G(e)$.
- `PaperLib.SimpleGraph.IsGeodesicLeechLabeling`, `PaperLib.SimpleGraph.IsGeodesicLeech`,
  `PaperLib.SimpleGraph.IsAlmostGeodesicLeechLabeling`,
  `PaperLib.SimpleGraph.IsAlmostGeodesicLeech`: geodesic Leech and almost geodesic Leech graphs.

## Main results

- `PaperLib.SimpleGraph.DirectedGeodesic.ext_support`,
  `PaperLib.SimpleGraph.GeodesicPath.card_directedGeodesic_eq_two_mul`: walk rigidity and 2-to-1
  reversal fibers.
- `PaperLib.SimpleGraph.Iso.geodesicPathNum_eq`,
  `PaperLib.SimpleGraph.Iso.edgeGeodesicCount_eq`,
  `PaperLib.SimpleGraph.IsEdgeTransitive.edgeGeodesicCount_eq`,
  `PaperLib.SimpleGraph.Iso.isGeodesicLeech_iff`,
  `PaperLib.SimpleGraph.Iso.isAlmostGeodesicLeech_iff`: isomorphism invariance.
- `PaperLib.SimpleGraph.isAlmostGeodesicLeechLabeling_iff_ncard_range`: range-cardinality
  characterization of almost geodesic Leech labelings.
- `PaperLib.SimpleGraph.sum_weight_eq_sum_edgeGeodesicCount`,
  `PaperLib.SimpleGraph.IsEdgeTransitive.mul_sum_eq_half_of_isGeodesicLeechLabeling`,
  `PaperLib.SimpleGraph.IsEdgeTransitive.two_mul_dvd_of_isGeodesicLeech`: double-counting
  identities and the edge-transitive divisibility obstruction.
- `PaperLib.SimpleGraph.IsGeodesicLeechLabeling.le_of_not_mem_of_mex`,
  `PaperLib.SimpleGraph.IsGeodesicLeechLabeling.exists_edge_weight_eq_of_mex`: mex principle.
- `PaperLib.SimpleGraph.isGeodesicLeech_top_fin_two`,
  `PaperLib.SimpleGraph.isGeodesicLeech_top_fin_three`,
  `PaperLib.SimpleGraph.not_isGeodesicLeech_starGraph_fin_five`: status of $K_2$, $K_3$, $K_{1,4}$.

## References

- B. Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: 10.1007/978-1-4612-0619-4.
- R. Diestel, *Graph Theory*, Springer, 2025. DOI: 10.1007/978-3-662-70107-2.
- J. A. Gallian, *A Dynamic Survey of Graph Labeling*, Electron. J. Combin., 2022.
  DOI: 10.37236/11668.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge Univ. Press, 1997.
  DOI: 10.1017/cbo9780511805967.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Directed and Undirected Positive-Length Geodesic Paths -/

section GeodesicPathDef

variable {V : Type*} (G : SimpleGraph V)

/-- A directed positive-length geodesic walk in a simple graph `G`. -/
structure DirectedGeodesic where
  /-- Starting vertex of the geodesic walk. -/
  fst : V
  /-- Ending vertex of the geodesic walk. -/
  snd : V
  /-- Underlying walk in `G`. -/
  walk : G.Walk fst snd
  /-- Proof that `walk` has length equal to the graph distance `G.dist fst snd`. -/
  isGeodesic : walk.IsGeodesic
  /-- Positivity of walk length (excluding zero-length trivial walks). -/
  length_pos : 0 < walk.length

variable {G}

namespace DirectedGeodesic

/-- A directed geodesic has distinct endpoints because `G.dist fst snd = walk.length > 0`. -/
theorem fst_ne_snd (p : DirectedGeodesic G) : p.fst ≠ p.snd := by
  intro h
  obtain ⟨fst, snd, walk, hg, hpos⟩ := p
  dsimp at h
  subst h
  rw [Walk.isGeodesic_iff, dist_self] at hg
  omega

/-- Reversing a directed geodesic yields a directed geodesic between the swapped endpoints. -/
@[expose] def reverse (p : DirectedGeodesic G) : DirectedGeodesic G where
  fst := p.snd
  snd := p.fst
  walk := p.walk.reverse
  isGeodesic := p.isGeodesic.reverse
  length_pos := by simpa using p.length_pos

/-- Definitional expansion of `DirectedGeodesic.reverse`. -/
theorem reverse_def (p : DirectedGeodesic G) :
    p.reverse =
      { fst := p.snd, snd := p.fst, walk := p.walk.reverse,
        isGeodesic := p.isGeodesic.reverse, length_pos := by simpa using p.length_pos } := rfl

@[simp, grind =]
theorem reverse_fst (p : DirectedGeodesic G) : p.reverse.fst = p.snd := rfl

@[simp, grind =]
theorem reverse_snd (p : DirectedGeodesic G) : p.reverse.snd = p.fst := rfl

@[simp, grind =]
theorem reverse_walk (p : DirectedGeodesic G) : p.reverse.walk = p.walk.reverse := rfl

@[simp, grind =]
theorem support_reverse_walk (p : DirectedGeodesic G) :
    p.reverse.walk.support = p.walk.reverse.support := rfl

private theorem walk_ext_support :
    ∀ {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂},
      p.support = q.support → ∃ hu : u₁ = u₂, ∃ hv : v₁ = v₂, p.copy hu hv = q
  | _, _, _, _, .nil, .nil, h => by
    simp only [Walk.support_nil, List.cons.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | _, _, _, _, .nil, .cons _ _, h => by simp [Walk.support_nil, Walk.support_cons] at h
  | _, _, _, _, .cons _ _, .nil, h => by simp [Walk.support_nil, Walk.support_cons] at h
  | _, _, _, _, .cons h₁ p', .cons h₂ q', h => by
    simp only [Walk.support_cons, List.cons.injEq] at h
    obtain ⟨rfl, hsupp⟩ := h
    obtain ⟨rfl, rfl, hcopy⟩ := walk_ext_support hsupp
    exact ⟨rfl, rfl, by cases hcopy; rfl⟩

/-- Two directed geodesics with equal vertex support lists are equal. -/
theorem ext_support {p q : (DirectedGeodesic G)} (h : p.walk.support = q.walk.support) :
    p = q := by
  obtain ⟨u₁, v₁, w₁, hg₁, hp₁⟩ := p
  obtain ⟨u₂, v₂, w₂, hg₂, hp₂⟩ := q
  change w₁.support = w₂.support at h
  obtain ⟨rfl, rfl, rfl⟩ := walk_ext_support h
  rfl

@[simp, grind =]
theorem reverse_reverse (p : DirectedGeodesic G) : p.reverse.reverse = p :=
  ext_support (by simp)

/-- Reversing a positive-length directed geodesic produces a distinct directed geodesic. -/
theorem reverse_ne_self (p : DirectedGeodesic G) : p.reverse ≠ p := by
  intro h
  have hfst : p.reverse.fst = p.fst := congrArg fst h
  exact p.fst_ne_snd hfst.symm

end DirectedGeodesic

variable (G) in
/-- Equivalence relation on directed positive-length geodesics identifying a walk with its
reversal. -/
def DirectedGeodesic.setoid : Setoid (DirectedGeodesic G) where
  r p q := p = q ∨ p = q.reverse
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro p q (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (by simp)
      trans := by
        rintro p q r (rfl | rfl) (rfl | rfl) <;> simp }

@[simp, grind =]
theorem DirectedGeodesic.setoid_iff (p q : DirectedGeodesic G) :
    (DirectedGeodesic.setoid G).r p q ↔ p = q ∨ p = q.reverse := Iff.rfl

variable (G) in
/-- An undirected positive-length geodesic path in a simple graph `G`. -/
def GeodesicPath : Type _ := Quotient (DirectedGeodesic.setoid G)

namespace GeodesicPath

/-- Quotient projection of a directed geodesic to an undirected geodesic path. -/
def mk (p : DirectedGeodesic G) : GeodesicPath G :=
  Quotient.mk (DirectedGeodesic.setoid G) p

@[simp]
theorem mk_reverse (p : DirectedGeodesic G) : mk p.reverse = mk p :=
  Quotient.sound (Or.inr (by simp))

@[simp, grind =]
theorem mk_eq_mk_iff {p q : (DirectedGeodesic G)} :
    mk p = mk q ↔ p = q ∨ p = q.reverse :=
  Quotient.eq (r := DirectedGeodesic.setoid G)

/-- Induction principle for `GeodesicPath`. -/
theorem ind {motive : GeodesicPath G → Prop} (h : ∀ p : DirectedGeodesic G, motive (mk p)) :
    ∀ P : GeodesicPath G, motive P :=
  Quotient.ind h

/-- Number of edges in an undirected geodesic path. -/
def length (P : GeodesicPath G) : ℕ :=
  Quotient.lift (fun p : DirectedGeodesic G ↦ p.walk.length)
    (fun _ _ h ↦ Or.elim h (fun h1 ↦ by subst h1; rfl) (fun h2 ↦ by subst h2; simp)) P

@[simp, grind =]
theorem length_mk (p : DirectedGeodesic G) : (mk p).length = p.walk.length := by rfl

/-- Every undirected geodesic path has positive length. -/
theorem length_pos (P : GeodesicPath G) : 0 < P.length := by
  induction P using ind with | h p => exact p.length_pos

/-- Finite set of undirected edges traversed by a geodesic path `P`. -/
noncomputable def edgeFinset (P : GeodesicPath G) : Finset (Sym2 V) := by
  classical
  exact Quotient.lift (fun p : DirectedGeodesic G ↦ p.walk.edges.toFinset)
    (fun p q h ↦ Or.elim h (fun h1 ↦ by subst h1; rfl) (fun h2 ↦ by subst h2; simp)) P

@[simp, grind =]
theorem edgeFinset_mk (p : DirectedGeodesic G) [DecidableEq (Sym2 V)] :
    (mk p).edgeFinset = p.walk.edges.toFinset := by
  classical
  ext x
  simp [edgeFinset, mk]

/-- Membership in `P.edgeFinset` for a quotient representative. -/
theorem mem_edgeFinset_mk {p : (DirectedGeodesic G)} {e : Sym2 V} :
    e ∈ (mk p).edgeFinset ↔ e ∈ p.walk.edges := by
  classical
  rw [edgeFinset_mk]
  exact List.mem_toFinset

/-- Every edge of a geodesic path lies in `G.edgeSet`. -/
theorem edgeFinset_subset_edgeSet (P : GeodesicPath G) {e : Sym2 V} (he : e ∈ P.edgeFinset) :
    e ∈ G.edgeSet := by
  induction P using ind with
  | h p => exact p.walk.edges_subset_edgeSet (mem_edgeFinset_mk.mp he)

/-- A geodesic path of length `ℓ` has exactly `ℓ` distinct edges. -/
theorem card_edgeFinset (P : GeodesicPath G) : P.edgeFinset.card = P.length := by
  classical
  induction P using ind with
  | h p =>
    rw [edgeFinset_mk, length_mk,
      List.toFinset_card_of_nodup p.isGeodesic.isPath.edges_nodup, Walk.length_edges]

/-- Construct the length-1 directed geodesic corresponding to an adjacency `G.Adj u v`. -/
def directedOfAdj {u v : V} (h : G.Adj u v) : DirectedGeodesic G where
  fst := u
  snd := v
  walk := Walk.cons h Walk.nil
  isGeodesic := Walk.isGeodesic_cons_nil h
  length_pos := by simp

@[simp, grind =]
theorem support_directedOfAdj {u v : V} (h : G.Adj u v) :
    (directedOfAdj h).walk.support = [u, v] := by simp [directedOfAdj]

private theorem mk_directedOfAdj_symm {u v : V} (h : G.Adj u v) :
    mk (directedOfAdj h) = mk (directedOfAdj h.symm) := by
  rw [← mk_reverse]
  apply congrArg mk
  apply DirectedGeodesic.ext_support
  simp [directedOfAdj]

/-- The unique length-1 geodesic path corresponding to an edge `e : G.edgeSet`. -/
noncomputable def ofEdge (e : G.edgeSet) : GeodesicPath G := by
  classical
  let opt : Option (GeodesicPath G) :=
    Quot.lift
      (fun (p : V × V) ↦ if h : G.Adj p.1 p.2 then some (mk (directedOfAdj h)) else none)
      (fun (u, v) (u', v') h ↦ by
        rcases Sym2.rel_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · by_cases huv : G.Adj u v
          · have hvu : G.Adj v u := huv.symm
            simp [huv, hvu, mk_directedOfAdj_symm huv]
          · have hvu : ¬ G.Adj v u := fun h' ↦ huv h'.symm
            simp [huv, hvu])
      e.1
  exact opt.get (by
    obtain ⟨p, hp⟩ := e
    induction p using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := hp
      change (if h : G.Adj u v then some (mk (directedOfAdj h)) else none).isSome = true
      simp [hadj])

@[simp, grind =]
theorem ofEdge_s {u v : V} (h : G.Adj u v) :
    ofEdge ⟨s(u, v), h⟩ = mk (directedOfAdj h) := by
  classical
  change (if h' : G.Adj u v then some (mk (directedOfAdj h')) else none).get _ = _
  simp [h]

@[simp, grind =]
theorem length_ofEdge (e : G.edgeSet) : (ofEdge e).length = 1 := by
  obtain ⟨p, he⟩ := e
  induction p using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    rw [show (⟨s(u, v), he⟩ : G.edgeSet) = ⟨s(u, v), hadj⟩ from rfl, ofEdge_s hadj]
    simp [directedOfAdj]

@[simp, grind =]
theorem edgeFinset_ofEdge (e : G.edgeSet) : (ofEdge e).edgeFinset = {(e : Sym2 V)} := by
  obtain ⟨p, he⟩ := e
  induction p using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    ext x
    rw [show (⟨s(u, v), he⟩ : G.edgeSet) = ⟨s(u, v), hadj⟩ from rfl,
      ofEdge_s hadj, mem_edgeFinset_mk]
    simp [directedOfAdj]

/-- Distinct edges yield distinct length-1 geodesic paths. -/
theorem ofEdge_injective : Function.Injective (ofEdge (G := G)) := by
  intro e₁ e₂ h
  have hset : (ofEdge e₁).edgeFinset = (ofEdge e₂).edgeFinset := congrArg edgeFinset h
  simp only [edgeFinset_ofEdge, Finset.singleton_inj] at hset
  exact Subtype.ext hset

/-- Every geodesic path of length `1` is `ofEdge e` for a unique edge `e`. -/
theorem exists_ofEdge_of_length_eq_one {P : (GeodesicPath G)} (hP : P.length = 1) :
    ∃ e : G.edgeSet, P = ofEdge e := by
  induction P using ind with
  | h p =>
    obtain ⟨u, v, w, hg, hpos⟩ := p
    change w.length = 1 at hP
    cases w with
    | nil => simp at hP
    | cons hadj w' =>
      cases w' with
      | nil => exact ⟨⟨s(u, v), hadj⟩, by rw [ofEdge_s hadj]; rfl⟩
      | cons _ _ => simp at hP

/-- A geodesic path has length `1` if and only if it equals `ofEdge e` for some edge `e`. -/
theorem length_eq_one_iff_exists_ofEdge {P : (GeodesicPath G)} :
    P.length = 1 ↔ ∃ e : G.edgeSet, P = ofEdge e :=
  ⟨exists_ofEdge_of_length_eq_one, fun ⟨e, he⟩ ↦ by rw [he, length_ofEdge]⟩

/-- Transport of directed geodesics along a graph isomorphism. -/
def mapDirectedIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (p : DirectedGeodesic G) : DirectedGeodesic H where
  fst := e p.fst
  snd := e p.snd
  walk := p.walk.map e.toHom
  isGeodesic := p.isGeodesic.map_iso e
  length_pos := by simpa using p.length_pos

private theorem mapDirectedIso_reverse {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (p : DirectedGeodesic G) : mapDirectedIso e p.reverse = (mapDirectedIso e p).reverse := by
  apply DirectedGeodesic.ext_support
  simp [mapDirectedIso, DirectedGeodesic.reverse]

private theorem mapDirectedIso_symm_self {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (p : DirectedGeodesic G) : mapDirectedIso e.symm (mapDirectedIso e p) = p := by
  apply DirectedGeodesic.ext_support
  dsimp only [mapDirectedIso]
  rw [Walk.support_map, Walk.support_map, List.map_map]
  simp

private theorem mapDirectedIso_self_symm {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (p : DirectedGeodesic H) : mapDirectedIso e (mapDirectedIso e.symm p) = p := by
  apply DirectedGeodesic.ext_support
  dsimp only [mapDirectedIso]
  rw [Walk.support_map, Walk.support_map, List.map_map]
  simp

/-- Graph isomorphism induces a bijection between undirected geodesic paths. -/
def mapIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) : GeodesicPath G ≃ (GeodesicPath H) where
  toFun := Quotient.lift (fun p ↦ mk (mapDirectedIso e p)) fun p q h ↦ by
    rcases h with rfl | rfl
    · rfl
    · simp [mapDirectedIso_reverse]
  invFun := Quotient.lift (fun p ↦ mk (mapDirectedIso e.symm p)) fun p q h ↦ by
    rcases h with rfl | rfl
    · rfl
    · simp [mapDirectedIso_reverse]
  left_inv P := by
    induction P using ind with
    | h p =>
      change mk (mapDirectedIso e.symm (mapDirectedIso e p)) = mk p
      rw [mapDirectedIso_symm_self]
  right_inv P := by
    induction P using ind with
    | h p =>
      change mk (mapDirectedIso e (mapDirectedIso e.symm p)) = mk p
      rw [mapDirectedIso_self_symm]

@[simp, grind =]
theorem mapIso_mk {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (p : DirectedGeodesic G) :
    mapIso e (mk p) = mk (mapDirectedIso e p) := by rfl

@[simp, grind =]
theorem mapIso_symm {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    (mapIso e).symm = mapIso e.symm := by rfl

@[simp, grind =]
theorem length_mapIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (P : GeodesicPath G) :
    (mapIso e P).length = P.length := by
  induction P using ind with | h p => simp [mapDirectedIso]

@[simp, grind =]
theorem mem_edgeFinset_mapIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (P : GeodesicPath G) (x : Sym2 W) :
    x ∈ (mapIso e P).edgeFinset ↔ Sym2.map e.symm x ∈ P.edgeFinset := by
  induction P using ind with
  | h p =>
    simp only [mapIso_mk, mem_edgeFinset_mk, mapDirectedIso, Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa [Sym2.map_map] using ha
    · intro hx
      exact ⟨Sym2.map e.symm x, hx, by simp [Sym2.map_map]⟩

@[simp, grind =]
theorem mapIso_ofEdge {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (x : G.edgeSet) :
    mapIso e (ofEdge x) = ofEdge (e.mapEdgeSet x) := by
  obtain ⟨p, hp⟩ := x
  induction p using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := hp
    have he : e.mapEdgeSet ⟨s(u, v), hp⟩ = ⟨s(e u, e v), e.map_rel_iff.mpr huv⟩ := by
      ext1
      change Sym2.map e s(u, v) = s(e u, e v)
      simp [Sym2.map_mk]
    rw [he, show (⟨s(u, v), hp⟩ : G.edgeSet) = ⟨s(u, v), huv⟩ from rfl,
      ofEdge_s huv, ofEdge_s (e.map_rel_iff.mpr huv), mapIso_mk]
    apply congrArg mk
    apply DirectedGeodesic.ext_support
    simp [mapDirectedIso, directedOfAdj]

/-- Any finite simple graph has finitely many directed geodesic paths. -/
instance instFiniteDirectedGeodesic [Finite V] : Finite (DirectedGeodesic G) := by
  classical
  have := Fintype.ofFinite V
  refine Finite.of_injective
    (fun p : DirectedGeodesic G ↦
      fun i : Fin (Fintype.card V) ↦ p.walk.support[i.val]?) ?_
  intro p q h
  apply DirectedGeodesic.ext_support
  have hp_len : p.walk.support.length ≤ Fintype.card V :=
    p.isGeodesic.isPath.support_nodup.length_le_card
  have hq_len : q.walk.support.length ≤ Fintype.card V :=
    q.isGeodesic.isPath.support_nodup.length_le_card
  apply List.ext_getElem?
  intro i
  by_cases hi : i < Fintype.card V
  · exact congrFun h ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Any finite simple graph has finitely many undirected geodesic paths (`Finite` instance). -/
instance instFinite [Finite V] : Finite (GeodesicPath G) :=
  Quotient.finite _

/-- Any finite graph has finitely many undirected geodesic paths (`Fintype` instance). -/
noncomputable instance instFintype [Finite V] : Fintype (GeodesicPath G) :=
  Fintype.ofFinite (GeodesicPath G)

/-- Every undirected geodesic path corresponds to exactly two directed geodesics (`p` and
`p.reverse`), so `Nat.card (DirectedGeodesic G) = 2 * Nat.card (GeodesicPath G)`. -/
theorem card_directedGeodesic_eq_two_mul [Finite V] :
    Nat.card (DirectedGeodesic G) = 2 * Nat.card (GeodesicPath G) := by
  classical
  have := Fintype.ofFinite (DirectedGeodesic G)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsum :
      Fintype.card (DirectedGeodesic G) =
        ∑ P : GeodesicPath G, (Finset.univ.filter fun p : DirectedGeodesic G ↦ mk p = P).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ (mk p)
  rw [hsum]
  have h2 : ∀ P : GeodesicPath G,
      (Finset.univ.filter fun p : DirectedGeodesic G ↦ mk p = P).card = 2 := by
    intro P
    induction P using ind with
    | h p =>
      have hpair : (Finset.univ.filter fun q : DirectedGeodesic G ↦ mk q = mk p) =
          {p, p.reverse} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mk_eq_mk_iff,
          Finset.mem_insert, Finset.mem_singleton]
      rw [hpair, Finset.card_pair p.reverse_ne_self.symm]
  simp [h2, Finset.sum_const, mul_comm]

end GeodesicPath

end GeodesicPathDef

/-! ### 2. Geodesic Path Number and Edge Incidence Count -/

section CountingInvariants

variable {V W : Type*} (G : SimpleGraph V) {H : SimpleGraph W}

/-- The geodesic path number $t_{\mathrm{gp}}(G)$, i.e., the number of undirected positive-length
geodesic paths in `G`. -/
noncomputable def geodesicPathNum : ℕ := Nat.card (GeodesicPath G)

/-- Definitional unfolding of `PaperLib.SimpleGraph.geodesicPathNum`. -/
theorem geodesicPathNum_def : geodesicPathNum G = Nat.card (GeodesicPath G) := by rfl

/-- Graph isomorphisms preserve `geodesicPathNum`. -/
theorem Iso.geodesicPathNum_eq {G : SimpleGraph V} (e : G ≃g H) :
    geodesicPathNum H = geodesicPathNum G :=
  (Nat.card_congr (GeodesicPath.mapIso e)).symm

/-- Number of undirected positive-length geodesic paths in `G` containing edge `e`. -/
noncomputable def edgeGeodesicCount (e : G.edgeSet) : ℕ :=
  Nat.card { P : GeodesicPath G // (e : Sym2 V) ∈ P.edgeFinset }

/-- Definitional unfolding of `PaperLib.SimpleGraph.edgeGeodesicCount`. -/
theorem edgeGeodesicCount_def (e : G.edgeSet) :
    edgeGeodesicCount G e = Nat.card { P : GeodesicPath G // (e : Sym2 V) ∈ P.edgeFinset } := by
  rfl

/-- Graph isomorphisms preserve `edgeGeodesicCount`. -/
theorem Iso.edgeGeodesicCount_eq {G : SimpleGraph V} (e : G ≃g H) (x : G.edgeSet) :
    edgeGeodesicCount H (e.mapEdgeSet x) = edgeGeodesicCount G x := by
  refine (Nat.card_congr ?_).symm
  refine
    { toFun := fun ⟨P, hP⟩ ↦ ⟨GeodesicPath.mapIso e P, ?_⟩
      invFun := fun ⟨Q, hQ⟩ ↦ ⟨(GeodesicPath.mapIso e).symm Q, ?_⟩
      left_inv := fun ⟨P, _⟩ ↦ Subtype.ext ((GeodesicPath.mapIso e).left_inv P)
      right_inv := fun ⟨Q, _⟩ ↦ Subtype.ext ((GeodesicPath.mapIso e).right_inv Q) }
  · rw [GeodesicPath.mem_edgeFinset_mapIso]
    change Sym2.map e.symm (Sym2.map e x.1) ∈ P.edgeFinset
    simpa [Sym2.map_map] using hP
  · rw [GeodesicPath.mapIso_symm, GeodesicPath.mem_edgeFinset_mapIso]
    simpa using hQ

/-- In an edge-transitive graph, every edge belongs to the same number of geodesic paths. -/
theorem IsEdgeTransitive.edgeGeodesicCount_eq {G : SimpleGraph V} (het : G.IsEdgeTransitive)
    (e₁ e₂ : G.edgeSet) : edgeGeodesicCount G e₁ = edgeGeodesicCount G e₂ := by
  obtain ⟨⟨u₁, v₁⟩, h₁⟩ := e₁
  obtain ⟨⟨u₂, v₂⟩, h₂⟩ := e₂
  obtain ⟨σ, hσ⟩ := het h₁ h₂
  have heq := Iso.edgeGeodesicCount_eq σ ⟨s(u₁, v₁), h₁⟩
  have hsub : σ.mapEdgeSet ⟨s(u₁, v₁), h₁⟩ = ⟨s(u₂, v₂), h₂⟩ := by
    ext1
    change Sym2.map σ s(u₁, v₁) = s(u₂, v₂)
    simpa [Sym2.map_mk] using hσ
  rw [hsub] at heq
  exact heq.symm

end CountingInvariants

/-! ### 3. Edge Labelings, Geodesic Leech Labelings, and Double Counting -/

section LeechLabeling

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

namespace GeodesicPath

/-- Weight of a geodesic path `P` under an edge labeling `f : G.EdgeLabeling ℕ`: the sum of
labels assigned to its edges. -/
noncomputable def weight (f : G.EdgeLabeling ℕ) (P : GeodesicPath G) : ℕ :=
  ∑ e ∈ P.edgeFinset.attach, f ⟨e.1, P.edgeFinset_subset_edgeSet e.2⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.GeodesicPath.weight`. -/
theorem weight_def (f : G.EdgeLabeling ℕ) (P : GeodesicPath G) :
    P.weight f = ∑ e ∈ P.edgeFinset.attach, f ⟨e.1, P.edgeFinset_subset_edgeSet e.2⟩ := by rfl

@[simp, grind =]
theorem weight_ofEdge (f : G.EdgeLabeling ℕ) (e : G.edgeSet) :
    (ofEdge e).weight f = f e := by
  classical
  rw [weight_def]
  have hattach : (ofEdge e).edgeFinset.attach =
      {⟨(e : Sym2 V), by simp⟩} := by
    ext ⟨x, hx⟩
    have hx' : x = (e : Sym2 V) := by simpa using hx
    simp [hx']
  rw [hattach, Finset.sum_singleton]

/-- Under a positive edge labeling, every geodesic path has positive weight. -/
theorem weight_pos {f : G.EdgeLabeling ℕ} (hf : ∀ e, 0 < f e) (P : GeodesicPath G) :
    0 < P.weight f := by
  classical
  have hne : P.edgeFinset.Nonempty := by
    rw [← Finset.card_pos, P.card_edgeFinset]
    exact P.length_pos
  obtain ⟨e₀, he₀⟩ := hne
  have hmem : (⟨e₀, he₀⟩ : P.edgeFinset) ∈ P.edgeFinset.attach := Finset.mem_attach _ _
  calc
    0 < f ⟨e₀, P.edgeFinset_subset_edgeSet he₀⟩ := hf _
    _ ≤ ∑ e ∈ P.edgeFinset.attach, f ⟨e.1, P.edgeFinset_subset_edgeSet e.2⟩ :=
        Finset.single_le_sum (f := fun e : P.edgeFinset ↦ f ⟨e.1, P.edgeFinset_subset_edgeSet e.2⟩)
          (fun _ _ ↦ Nat.zero_le _) hmem

/-- Graph isomorphisms preserve path weights under pullback of edge labelings. -/
@[simp, grind =]
theorem weight_mapIso (e : G ≃g H) (f : H.EdgeLabeling ℕ) (P : GeodesicPath G) :
    (mapIso e P).weight f = P.weight (f.pullback e.toHom) := by
  classical
  simp only [weight_def]
  refine Finset.sum_bij
    (fun y _ ↦ ⟨Sym2.map e.symm y.1, (mem_edgeFinset_mapIso e P y.1).mp y.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro y₁ _ y₂ _ hy
    exact Subtype.ext (by
      have := congrArg Subtype.val hy
      have hinj : Function.Injective (Sym2.map (e.symm : W → V)) :=
        Sym2.map.injective e.symm.injective
      exact hinj this)
  · intro x _
    refine ⟨⟨Sym2.map e x.1, ?_⟩, Finset.mem_attach _ _, ?_⟩
    · rw [mem_edgeFinset_mapIso]
      simp [Sym2.map_map]
    · exact Subtype.ext (by simp [Sym2.map_map])
  · intro y _
    rw [EdgeLabeling.pullback_apply]
    congr 1
    exact Subtype.ext (by simp [Sym2.map_map])

end GeodesicPath

variable (G) in
/-- An edge labeling `f : G.EdgeLabeling ℕ` is a **geodesic Leech labeling** of `G` if all edge
labels are positive and the set of weights of geodesic paths in `G` equals
`{1, 2, ..., t_{gp}(G)}`. -/
def IsGeodesicLeechLabeling (f : G.EdgeLabeling ℕ) : Prop :=
  (∀ e, 0 < f e) ∧ Set.range (GeodesicPath.weight f) = Set.Icc 1 (geodesicPathNum G)

theorem isGeodesicLeechLabeling_def (f : G.EdgeLabeling ℕ) :
    IsGeodesicLeechLabeling G f ↔
      (∀ e, 0 < f e) ∧ Set.range (GeodesicPath.weight f) = Set.Icc 1 (geodesicPathNum G) :=
  Iff.rfl

variable (G) in
/-- A simple graph `G` is a **geodesic Leech graph** if it admits a geodesic Leech labeling. -/
def IsGeodesicLeech : Prop := ∃ f : G.EdgeLabeling ℕ, IsGeodesicLeechLabeling G f

theorem isGeodesicLeech_def :
    IsGeodesicLeech G ↔ ∃ f : G.EdgeLabeling ℕ, IsGeodesicLeechLabeling G f := Iff.rfl

variable (G) in
/-- An edge labeling `f : G.EdgeLabeling ℕ` is an **almost geodesic Leech labeling** of `G` if
all edge labels are positive, every geodesic path weight lies in `{1, ..., t_{gp}(G)}`,
the set of realized weights omits a unique element of `{1, ..., t_{gp}(G)}`, and there is a
unique weight attained by more than one geodesic path. -/
def IsAlmostGeodesicLeechLabeling (f : G.EdgeLabeling ℕ) : Prop :=
  (∀ e, 0 < f e) ∧
    (∀ P : GeodesicPath G, P.weight f ∈ Set.Icc 1 (geodesicPathNum G)) ∧
    (∃! k ∈ Set.Icc 1 (geodesicPathNum G), k ∉ Set.range (GeodesicPath.weight f)) ∧
    (∃! w : ℕ, 2 ≤ Nat.card { P : GeodesicPath G // P.weight f = w })

theorem isAlmostGeodesicLeechLabeling_def (f : G.EdgeLabeling ℕ) :
    IsAlmostGeodesicLeechLabeling G f ↔
      (∀ e, 0 < f e) ∧
        (∀ P : GeodesicPath G, P.weight f ∈ Set.Icc 1 (geodesicPathNum G)) ∧
        (∃! k ∈ Set.Icc 1 (geodesicPathNum G), k ∉ Set.range (GeodesicPath.weight f)) ∧
        (∃! w : ℕ, 2 ≤ Nat.card { P : GeodesicPath G // P.weight f = w }) :=
  Iff.rfl

variable (G) in
/-- A simple graph `G` is an **almost geodesic Leech graph** if it admits an almost geodesic
Leech labeling. -/
def IsAlmostGeodesicLeech : Prop :=
  ∃ f : G.EdgeLabeling ℕ, IsAlmostGeodesicLeechLabeling G f

theorem isAlmostGeodesicLeech_def :
    IsAlmostGeodesicLeech G ↔ ∃ f : G.EdgeLabeling ℕ, IsAlmostGeodesicLeechLabeling G f :=
  Iff.rfl

/-- Characterization of almost geodesic Leech labelings on finite graphs via the cardinality of the
set of realized path weights. -/
theorem isAlmostGeodesicLeechLabeling_iff_ncard_range [Finite V] (f : G.EdgeLabeling ℕ) :
    IsAlmostGeodesicLeechLabeling G f ↔
      (∀ e, 0 < f e) ∧
        (∀ P : GeodesicPath G, P.weight f ∈ Set.Icc 1 (geodesicPathNum G)) ∧
        (Set.range (GeodesicPath.weight f)).ncard + 1 = geodesicPathNum G := by
  classical
  set img : Finset ℕ := Finset.univ.image (GeodesicPath.weight f)
  have himg_eq : (Set.range (GeodesicPath.weight f) : Set ℕ) = img := by
    ext x; simp [img]
  have hncard : (Set.range (GeodesicPath.weight f)).ncard = img.card := by
    rw [himg_eq, Set.ncard_coe_finset]
  have htgp : geodesicPathNum G = Fintype.card (GeodesicPath G) := by
    rw [geodesicPathNum_def, Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨hpos, hmem, ⟨k, hk, huniq⟩, -⟩
    have hsub : img ⊆ Finset.Icc 1 (geodesicPathNum G) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨P, -, rfl⟩
      simpa using hmem P
    have hk_mem : k ∈ Finset.Icc 1 (geodesicPathNum G) := by simpa using hk.1
    have hdiff : Finset.Icc 1 (geodesicPathNum G) \ img = {k} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton, img, Finset.mem_image,
        Finset.mem_univ, true_and, not_exists]
      constructor
      · rintro ⟨hx1, hx2⟩
        exact huniq x ⟨hx1, by simpa using hx2⟩
      · rintro rfl
        exact ⟨hk.1, by simpa using hk.2⟩
    have hcard_sum := Finset.card_sdiff_add_card_inter (Finset.Icc 1 (geodesicPathNum G)) img
    rw [Finset.inter_eq_right.mpr hsub, hdiff, Finset.card_singleton, Nat.card_Icc] at hcard_sum
    have ht_pos : 1 ≤ geodesicPathNum G := by
      have := hk.1.1; have := hk.1.2; omega
    refine ⟨hpos, hmem, ?_⟩
    rw [hncard]
    omega
  · rintro ⟨hpos, hmem, hcard⟩
    have hsub : img ⊆ Finset.Icc 1 (geodesicPathNum G) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨P, -, rfl⟩
      simpa using hmem P
    have hdiff_card : (Finset.Icc 1 (geodesicPathNum G) \ img).card = 1 := by
      have hcard_sum := Finset.card_sdiff_add_card_inter (Finset.Icc 1 (geodesicPathNum G)) img
      rw [Finset.inter_eq_right.mpr hsub, Nat.card_Icc] at hcard_sum
      rw [hncard] at hcard
      have _ht_pos : 1 ≤ geodesicPathNum G := by omega
      omega
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hk_miss : ∃! k ∈ Set.Icc 1 (geodesicPathNum G), k ∉ Set.range (GeodesicPath.weight f) := by
      refine ⟨k, ⟨?_, ?_⟩, ?_⟩
      · have : k ∈ Finset.Icc 1 (geodesicPathNum G) \ img := by rw [hk_eq]; simp
        exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp this).1
      · have : k ∈ Finset.Icc 1 (geodesicPathNum G) \ img := by rw [hk_eq]; simp
        simpa [himg_eq] using (Finset.mem_sdiff.mp this).2
      · intro y ⟨hy1, hy2⟩
        have : y ∈ Finset.Icc 1 (geodesicPathNum G) \ img := by
          rw [Finset.mem_sdiff, Finset.mem_Icc]
          exact ⟨hy1, by simpa [himg_eq] using hy2⟩
        rw [hk_eq, Finset.mem_singleton] at this
        exact this
    -- Count fiber sizes over `img`.
    let fib (w : ℕ) : Finset (GeodesicPath G) := Finset.univ.filter fun P ↦ P.weight f = w
    have hfib_card :
        ∀ w : ℕ, Nat.card { P : GeodesicPath G // P.weight f = w } = (fib w).card := by
      intro w
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfib_pos : ∀ w ∈ img, 1 ≤ (fib w).card := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨P, -, rfl⟩
      exact Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hfib_sum : ∑ w ∈ img, (fib w).card = Fintype.card (GeodesicPath G) := by
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f := GeodesicPath.weight f)
        (s := Finset.univ) (t := img) fun P _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)).symm
    have hexcess : ∑ w ∈ img, ((fib w).card - 1) = 1 := by
      have hsplit : ∑ w ∈ img, ((fib w).card - 1 + 1) = ∑ w ∈ img, (fib w).card :=
        Finset.sum_congr rfl fun w hw ↦ Nat.sub_add_cancel (hfib_pos w hw)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsplit
      have _hcard_img : img.card + 1 = Fintype.card (GeodesicPath G) := by
        rw [← hncard, ← htgp]; exact hcard
      omega
    have hexists_two : ∃ w ∈ img, (fib w).card - 1 = 1 := by
      by_contra hno
      push Not at hno
      have hzero : ∀ w ∈ img, (fib w).card - 1 = 0 := fun w hw ↦ by
        have hle : (fib w).card - 1 ≤ 1 := by
          have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((fib x).card - 1)) hw
          omega
        have hne := hno w hw
        omega
      rw [Finset.sum_eq_zero hzero] at hexcess
      omega
    obtain ⟨w₀, hw₀_img, hw₀_eq⟩ := hexists_two
    have hw₀_uniq : ∃! w : ℕ, 2 ≤ Nat.card { P : GeodesicPath G // P.weight f = w } := by
      refine ⟨w₀, ?_, ?_⟩
      · change 2 ≤ Nat.card { P : GeodesicPath G // P.weight f = w₀ }
        rw [hfib_card]; omega
      · intro w hw
        change 2 ≤ Nat.card { P : GeodesicPath G // P.weight f = w } at hw
        rw [hfib_card] at hw
        have hw_img : w ∈ img := by
          have : 0 < (fib w).card := by omega
          obtain ⟨P, hP⟩ := Finset.card_pos.mp this
          rw [Finset.mem_filter] at hP
          rw [← hP.2]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        by_contra hne
        have hsub_le :
            ((fib w₀).card - 1) + ((fib w).card - 1) ≤ ∑ x ∈ img, ((fib x).card - 1) := by
          have hsub2 : {w₀, w} ⊆ img := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun x ↦ (fib x).card - 1) hsub2 (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair (Ne.symm hne)] at hsum2
          exact hsum2
        omega
    exact ⟨hpos, hmem, hk_miss, hw₀_uniq⟩

private theorem isGeodesicLeech_map {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (h : IsGeodesicLeech G₁) : IsGeodesicLeech G₂ := by
  obtain ⟨f, hf_pos, hf_ran⟩ := h
  let g : G₂.EdgeLabeling ℕ := f.pullback φ.symm.toHom
  have hg_weight : ∀ Q : GeodesicPath G₂,
      Q.weight g = ((GeodesicPath.mapIso φ).symm Q).weight f := fun Q ↦ by
    rw [GeodesicPath.mapIso_symm, GeodesicPath.weight_mapIso]
  refine ⟨g, fun y ↦ hf_pos _, ?_⟩
  rw [Iso.geodesicPathNum_eq φ]
  ext k
  simp only [Set.mem_range]
  constructor
  · rintro ⟨Q, rfl⟩
    have hk : ((GeodesicPath.mapIso φ).symm Q).weight f ∈ Set.range (GeodesicPath.weight f) :=
      Set.mem_range_self _
    rw [hf_ran] at hk
    simpa [hg_weight] using hk
  · intro hk
    have hk' : k ∈ Set.range (GeodesicPath.weight f) := by rwa [hf_ran]
    obtain ⟨P, rfl⟩ := hk'
    refine ⟨GeodesicPath.mapIso φ P, ?_⟩
    rw [hg_weight, (GeodesicPath.mapIso φ).symm_apply_apply]

/-- Being a geodesic Leech graph is invariant under graph isomorphism. -/
theorem Iso.isGeodesicLeech_iff {G : SimpleGraph V} (e : G ≃g H) :
    IsGeodesicLeech G ↔ IsGeodesicLeech H :=
  ⟨isGeodesicLeech_map e, isGeodesicLeech_map e.symm⟩

private theorem isAlmostGeodesicLeech_map {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (h : IsAlmostGeodesicLeech G₁) :
    IsAlmostGeodesicLeech G₂ := by
  obtain ⟨f, hf_pos, hf_mem, hf_miss, hf_dup⟩ := h
  let g : G₂.EdgeLabeling ℕ := f.pullback φ.symm.toHom
  have hg_weight : ∀ Q : GeodesicPath G₂,
      Q.weight g = ((GeodesicPath.mapIso φ).symm Q).weight f := fun Q ↦ by
    rw [GeodesicPath.mapIso_symm, GeodesicPath.weight_mapIso]
  have hran : Set.range (GeodesicPath.weight g) = Set.range (GeodesicPath.weight f) := by
    ext k
    simp only [Set.mem_range]
    constructor
    · rintro ⟨Q, rfl⟩; exact ⟨_, (hg_weight Q).symm⟩
    · rintro ⟨P, rfl⟩
      refine ⟨GeodesicPath.mapIso φ P, ?_⟩
      rw [hg_weight, (GeodesicPath.mapIso φ).symm_apply_apply]
  refine ⟨g, fun y ↦ hf_pos _, fun Q ↦ ?_, ?_, ?_⟩
  · rw [hg_weight, Iso.geodesicPathNum_eq φ]; exact hf_mem _
  · rw [Iso.geodesicPathNum_eq φ, hran]; exact hf_miss
  · obtain ⟨w, hw, huniq⟩ := hf_dup
    refine ⟨w, ?_, fun w' hw' ↦ huniq w' ?_⟩
    · have hcongr :
          { Q : GeodesicPath G₂ // Q.weight g = w } ≃
            { P : GeodesicPath G₁ // P.weight f = w } :=
        { toFun := fun ⟨Q, hQ⟩ ↦ ⟨(GeodesicPath.mapIso φ).symm Q, (hg_weight Q).symm.trans hQ⟩
          invFun := fun ⟨P, hP⟩ ↦ ⟨GeodesicPath.mapIso φ P, by
            rw [hg_weight, (GeodesicPath.mapIso φ).symm_apply_apply]; exact hP⟩
          left_inv := fun ⟨Q, _⟩ ↦ Subtype.ext ((GeodesicPath.mapIso φ).apply_symm_apply Q)
          right_inv := fun ⟨P, _⟩ ↦ Subtype.ext ((GeodesicPath.mapIso φ).symm_apply_apply P) }
      dsimp only
      rwa [Nat.card_congr hcongr]
    · have hcongr :
          { Q : GeodesicPath G₂ // Q.weight g = w' } ≃
            { P : GeodesicPath G₁ // P.weight f = w' } :=
        { toFun := fun ⟨Q, hQ⟩ ↦ ⟨(GeodesicPath.mapIso φ).symm Q, (hg_weight Q).symm.trans hQ⟩
          invFun := fun ⟨P, hP⟩ ↦ ⟨GeodesicPath.mapIso φ P, by
            rw [hg_weight, (GeodesicPath.mapIso φ).symm_apply_apply]; exact hP⟩
          left_inv := fun ⟨Q, _⟩ ↦ Subtype.ext ((GeodesicPath.mapIso φ).apply_symm_apply Q)
          right_inv := fun ⟨P, _⟩ ↦ Subtype.ext ((GeodesicPath.mapIso φ).symm_apply_apply P) }
      dsimp only at hw' ⊢
      rwa [← Nat.card_congr hcongr]

/-- Being an almost geodesic Leech graph is invariant under graph isomorphism. -/
theorem Iso.isAlmostGeodesicLeech_iff {G : SimpleGraph V} (e : G ≃g H) :
    IsAlmostGeodesicLeech G ↔ IsAlmostGeodesicLeech H :=
  ⟨isAlmostGeodesicLeech_map e, isAlmostGeodesicLeech_map e.symm⟩

namespace IsGeodesicLeechLabeling

/-- Every geodesic path under a geodesic Leech labeling has weight in `{1, ..., t_{gp}(G)}`. -/
theorem mem_Icc_weight {f : G.EdgeLabeling ℕ} (hf : IsGeodesicLeechLabeling G f)
    (P : GeodesicPath G) : P.weight f ∈ Set.Icc 1 (geodesicPathNum G) :=
  hf.2 ▸ Set.mem_range_self P

/-- On a finite graph, the weight map of a geodesic Leech labeling is injective on geodesic
paths. -/
theorem injective_weight [Finite V] {f : G.EdgeLabeling ℕ} (hf : IsGeodesicLeechLabeling G f) :
    Function.Injective (GeodesicPath.weight f) := by
  classical
  let g : GeodesicPath G → Finset.Icc 1 (geodesicPathNum G) :=
    fun P ↦ ⟨P.weight f, Finset.mem_Icc.mpr (hf.mem_Icc_weight P)⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨k, hk⟩
    have hk' : k ∈ Set.range (GeodesicPath.weight f) := by
      rw [hf.2]; exact Finset.mem_Icc.mp hk
    obtain ⟨P, hP⟩ := hk'
    exact ⟨P, Subtype.ext hP⟩
  have hcard : Fintype.card (GeodesicPath G) = Fintype.card (Finset.Icc 1 (geodesicPathNum G)) := by
    rw [Fintype.card_coe, Nat.card_Icc, ← Nat.card_eq_fintype_card, ← geodesicPathNum_def]
    rcases Nat.eq_zero_or_pos (geodesicPathNum G) with h0 | hpos
    · simp [h0]
    · omega
  have hinj := (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, hcard⟩ |>.1
  intro P Q hPQ
  exact hinj (Subtype.ext hPQ)

/-- On a finite graph, any geodesic Leech labeling is injective on edges. -/
theorem injective [Finite V] {f : G.EdgeLabeling ℕ} (hf : IsGeodesicLeechLabeling G f) :
    Function.Injective f := by
  intro e₁ e₂ h
  apply GeodesicPath.ofEdge_injective
  apply hf.injective_weight
  simpa using h

/-- Twice the sum of all geodesic path weights under a geodesic Leech labeling equals
$t_{\mathrm{gp}}(G)(t_{\mathrm{gp}}(G) + 1)$. -/
theorem two_mul_sum_weight_eq [Finite V] {f : G.EdgeLabeling ℕ}
    (hf : IsGeodesicLeechLabeling G f) :
    2 * ∑ P : GeodesicPath G, P.weight f = geodesicPathNum G * ((geodesicPathNum G) + 1) := by
  classical
  have hinj : ∀ P ∈ (Finset.univ : Finset (GeodesicPath G)),
      ∀ Q ∈ (Finset.univ : Finset (GeodesicPath G)), P.weight f = Q.weight f → P = Q :=
    fun P _ Q _ h ↦ hf.injective_weight h
  have himg : (Finset.univ : Finset (GeodesicPath G)).image (GeodesicPath.weight f) =
      Finset.Icc 1 (geodesicPathNum G) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    have hk : k ∈ Set.range (GeodesicPath.weight f) ↔ k ∈ Set.Icc 1 (geodesicPathNum G) := by
      rw [hf.2]
    simpa [Set.mem_range, Set.mem_Icc] using hk
  have hsum_img :
      ∑ P : GeodesicPath G, P.weight f = ∑ k ∈ Finset.Icc 1 (geodesicPathNum G), k := by
    calc ∑ P : GeodesicPath G, P.weight f
        = ∑ P : GeodesicPath G, id (P.weight f) := rfl
      _ = ∑ k ∈ (Finset.univ : Finset (GeodesicPath G)).image (GeodesicPath.weight f), id k :=
          (Finset.sum_image (f := id) hinj).symm
      _ = ∑ k ∈ Finset.Icc 1 (geodesicPathNum G), k := by rw [himg]; simp
  rw [hsum_img]
  have htri : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range (m + 1), i = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have h0 : ∑ i ∈ Finset.Icc 0 (geodesicPathNum G), i =
      ∑ i ∈ Finset.range ((geodesicPathNum G) + 1), i := by
    congr 1; ext x; simp [Finset.mem_Icc, Finset.mem_range]
  have h1 : ∑ i ∈ Finset.Icc 1 (geodesicPathNum G), i =
    ∑ i ∈ Finset.Icc 0 (geodesicPathNum G), i := by
    have hsplit : Finset.Icc 0 (geodesicPathNum G) =
      insert 0 (Finset.Icc 1 (geodesicPathNum G)) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), zero_add]
  rw [h1, h0]
  exact htri (geodesicPathNum G)

end IsGeodesicLeechLabeling

/-- General double-counting identity: for any edge labeling `f`, the sum of weights of all
geodesic paths equals the sum over edges `e` of `edgeGeodesicCount G e * f e`. -/
theorem sum_weight_eq_sum_edgeGeodesicCount [Fintype G.edgeSet] [Fintype (GeodesicPath G)]
    (f : G.EdgeLabeling ℕ) :
    ∑ P : GeodesicPath G, P.weight f = ∑ e : G.edgeSet, edgeGeodesicCount G e * f e := by
  classical
  let fv : G.edgeSet → ℕ := f
  have hinner : ∀ P : GeodesicPath G,
      P.weight f = ∑ e : G.edgeSet, if (e : Sym2 V) ∈ P.edgeFinset then fv e else 0 := by
    intro P
    rw [GeodesicPath.weight_def]
    have h1 :
        ∑ e : G.edgeSet, (if (e : Sym2 V) ∈ P.edgeFinset then fv e else 0) =
          ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (e : Sym2 V) ∈ P.edgeFinset), fv e := by
      rw [← Finset.sum_filter]
    rw [h1]
    refine Finset.sum_bij (fun y _ ↦ ⟨y.1, P.edgeFinset_subset_edgeSet y.2⟩) ?_ ?_ ?_ ?_
    · intro y _
      simp [y.2]
    · intro y₁ _ y₂ _ hy
      exact Subtype.ext (congrArg (fun x : G.edgeSet ↦ x.1) hy)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨⟨e.1, he⟩, Finset.mem_attach _ _, rfl⟩
    · intro y _; rfl
  change ∑ P : GeodesicPath G, P.weight f = ∑ e : G.edgeSet, edgeGeodesicCount G e * fv e
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [edgeGeodesicCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

namespace IsGeodesicLeechLabeling

/-- Weighted double-counting identity under a geodesic Leech labeling. -/
theorem two_mul_sum_edgeGeodesicCount_mul_eq [Finite V] [Fintype G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : IsGeodesicLeechLabeling G f) :
    2 * ∑ e : G.edgeSet, edgeGeodesicCount G e * f e =
      geodesicPathNum G * ((geodesicPathNum G) + 1) := by
  rw [← sum_weight_eq_sum_edgeGeodesicCount, hf.two_mul_sum_weight_eq]

/-- If every edge belongs to `k` geodesic paths and `f` is a geodesic Leech labeling, then
`2 * k * ∑ e, f e = t_{gp}(G) * (t_{gp}(G) + 1)` and
`k * ∑ e, f e = t_{gp}(G) * (t_{gp}(G) + 1) / 2`. -/
theorem two_mul_mul_sum_eq_of_forall_edgeGeodesicCount_eq [Finite V] [Fintype G.edgeSet]
    {f : G.EdgeLabeling ℕ} (hf : IsGeodesicLeechLabeling G f) (k : ℕ)
    (hk : ∀ e : G.edgeSet, edgeGeodesicCount G e = k) :
    2 * k * ∑ e : G.edgeSet, f e = geodesicPathNum G * ((geodesicPathNum G) + 1) := by
  have hsum : ∑ e : G.edgeSet, edgeGeodesicCount G e * f e = k * ∑ e : G.edgeSet, f e := by
    calc ∑ e : G.edgeSet, edgeGeodesicCount G e * f e
        = ∑ e : G.edgeSet, k * f e := Finset.sum_congr rfl fun e _ ↦ by rw [hk e]
      _ = k * ∑ e : G.edgeSet, f e := (Finset.mul_sum _ _ _).symm
  rw [mul_assoc, ← hsum]
  exact hf.two_mul_sum_edgeGeodesicCount_mul_eq

/-- Division-based form of the constant-incidence double-counting equation. -/
theorem mul_sum_eq_half_of_forall_edgeGeodesicCount_eq [Finite V] [Fintype G.edgeSet]
    {f : G.EdgeLabeling ℕ} (hf : IsGeodesicLeechLabeling G f) (k : ℕ)
    (hk : ∀ e : G.edgeSet, edgeGeodesicCount G e = k) :
    k * ∑ e : G.edgeSet, f e = geodesicPathNum G * ((geodesicPathNum G) + 1) / 2 := by
  have h := hf.two_mul_mul_sum_eq_of_forall_edgeGeodesicCount_eq k hk
  exact Nat.eq_div_of_mul_eq_right (by decide : 2 ≠ 0) (by linarith)

/-- Divisibility obstruction from constant edge geodesic incidence: `2 * k` divides
`t_{gp}(G) * (t_{gp}(G) + 1)`. -/
theorem two_mul_dvd_of_forall_edgeGeodesicCount_eq [Finite V]
    {f : G.EdgeLabeling ℕ} (hf : IsGeodesicLeechLabeling G f) (k : ℕ)
    (hk : ∀ e : G.edgeSet, edgeGeodesicCount G e = k) :
    2 * k ∣ geodesicPathNum G * ((geodesicPathNum G) + 1) := by
  classical
  have := Fintype.ofFinite G.edgeSet
  exact ⟨∑ e : G.edgeSet, f e, (hf.two_mul_mul_sum_eq_of_forall_edgeGeodesicCount_eq k hk).symm⟩

end IsGeodesicLeechLabeling

/-- **Edge-Transitive Double-Counting Identity**: in a finite edge-transitive geodesic Leech
graph with any edge `e₀`, `edgeGeodesicCount G e₀ * ∑ e, f e = t_{gp}(G) * (t_{gp}(G) + 1) / 2`. -/
theorem IsEdgeTransitive.mul_sum_eq_half_of_isGeodesicLeechLabeling [Finite V] [Fintype G.edgeSet]
    (het : G.IsEdgeTransitive) {f : G.EdgeLabeling ℕ} (hf : IsGeodesicLeechLabeling G f)
    (e₀ : G.edgeSet) :
    edgeGeodesicCount G e₀ * ∑ e : G.edgeSet, f e =
      geodesicPathNum G * ((geodesicPathNum G) + 1) / 2 :=
  hf.mul_sum_eq_half_of_forall_edgeGeodesicCount_eq (edgeGeodesicCount G e₀)
    (fun e ↦ IsEdgeTransitive.edgeGeodesicCount_eq het e e₀)

/-- Division-free divisibility obstruction for finite edge-transitive geodesic Leech graphs. -/
theorem IsEdgeTransitive.two_mul_dvd_of_isGeodesicLeech [Finite V]
    (het : G.IsEdgeTransitive) (hgl : IsGeodesicLeech G) (e₀ : G.edgeSet) :
    2 * edgeGeodesicCount G e₀ ∣ geodesicPathNum G * ((geodesicPathNum G) + 1) := by
  obtain ⟨f, hf⟩ := hgl
  exact hf.two_mul_dvd_of_forall_edgeGeodesicCount_eq (edgeGeodesicCount G e₀)
    (fun e ↦ IsEdgeTransitive.edgeGeodesicCount_eq het e e₀)

namespace IsGeodesicLeechLabeling

/-- **Smallest-Missing-Weight (Mex) Lower Bound**: if every weight in `{1, ..., w - 1}` is
already attained by a geodesic path whose edges all belong to `S`, then every edge `e ∉ S` must
have label `w ≤ f e`. -/
theorem le_of_not_mem_of_mex [Finite V] {f : G.EdgeLabeling ℕ}
    (hf : IsGeodesicLeechLabeling G f) (S : Finset G.edgeSet) {w : ℕ}
    (hcov : ∀ j ∈ Set.Ico 1 w, ∃ P : GeodesicPath G,
      (∀ e ∈ P.edgeFinset, ∃ he, (⟨e, he⟩ : G.edgeSet) ∈ S) ∧ P.weight f = j)
    {e : G.edgeSet} (heS : e ∉ S) : w ≤ f e := by
  by_contra hlt
  push Not at hlt
  have hmem : f e ∈ Set.Ico 1 w := ⟨hf.1 e, hlt⟩
  obtain ⟨P, hPS, hPw⟩ := hcov (f e) hmem
  have hPeq : P = GeodesicPath.ofEdge e := by
    apply hf.injective_weight
    rw [hPw, GeodesicPath.weight_ofEdge]
  have heP : (e : Sym2 V) ∈ P.edgeFinset := by
    rw [hPeq, GeodesicPath.edgeFinset_ofEdge]
    exact Finset.mem_singleton_self _
  obtain ⟨_, hmemS⟩ := hPS (e : Sym2 V) heP
  exact heS hmemS

/-- **Smallest-Missing-Weight (Mex) Existence**: if every weight in `{1, ..., w - 1}` is attained
by a geodesic path inside `S`, no geodesic path inside `S` attains `w`, and `1 ≤ w ≤ t_{gp}(G)`,
then there exists an edge `e ∉ S` with `f e = w`. -/
theorem exists_edge_weight_eq_of_mex [Finite V] {f : G.EdgeLabeling ℕ}
    (hf : IsGeodesicLeechLabeling G f) (S : Finset G.edgeSet) {w : ℕ}
    (hw1 : 1 ≤ w) (hwt : w ≤ geodesicPathNum G)
    (hcov : ∀ j ∈ Set.Ico 1 w, ∃ P : GeodesicPath G,
      (∀ e ∈ P.edgeFinset, ∃ he, (⟨e, he⟩ : G.edgeSet) ∈ S) ∧ P.weight f = j)
    (hmiss : ¬ ∃ P : GeodesicPath G,
      (∀ e ∈ P.edgeFinset, ∃ he, (⟨e, he⟩ : G.edgeSet) ∈ S) ∧ P.weight f = w) :
    ∃ e : G.edgeSet, e ∉ S ∧ f e = w := by
  classical
  have hw_ran : w ∈ Set.range (GeodesicPath.weight f) := by
    rw [hf.2]; exact ⟨hw1, hwt⟩
  obtain ⟨P, hPw⟩ := hw_ran
  have hnot_sub : ¬ ∀ e ∈ P.edgeFinset, ∃ he, (⟨e, he⟩ : G.edgeSet) ∈ S := by
    intro hsub
    exact hmiss ⟨P, hsub, hPw⟩
  push Not at hnot_sub
  obtain ⟨eRaw, heRaw_mem, hnotS⟩ := hnot_sub
  let e₀ : G.edgeSet := ⟨eRaw, P.edgeFinset_subset_edgeSet heRaw_mem⟩
  have he₀S : e₀ ∉ S := fun h ↦ hnotS e₀.2 h
  have hge : w ≤ f e₀ := hf.le_of_not_mem_of_mex S hcov he₀S
  have hsingle : f e₀ ≤ P.weight f := by
    rw [GeodesicPath.weight_def]
    exact Finset.single_le_sum
      (f := fun e : P.edgeFinset ↦ f ⟨e.1, P.edgeFinset_subset_edgeSet e.2⟩)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach P.edgeFinset ⟨eRaw, heRaw_mem⟩)
  have hle : f e₀ ≤ w := hPw ▸ hsingle
  exact ⟨e₀, he₀S, le_antisymm hle hge⟩

end IsGeodesicLeechLabeling

end LeechLabeling

/-! ### 4. Concrete Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

private theorem card_geodesicPath_top_fin_two :
    geodesicPathNum (⊤ : SimpleGraph (Fin 2)) = 1 := by
  classical
  rw [geodesicPathNum_def]
  have h1 : (DirectedGeodesic (⊤ : SimpleGraph (Fin 2))) ≃ Bool :=
    { toFun := fun p ↦ p.fst == (0 : Fin 2)
      invFun := fun b ↦
        if b then
          { fst := 0, snd := 1, walk := Walk.cons (by decide) Walk.nil,
            isGeodesic := Walk.isGeodesic_cons_nil (by decide), length_pos := by simp }
        else
          { fst := 1, snd := 0, walk := Walk.cons (by decide) Walk.nil,
            isGeodesic := Walk.isGeodesic_cons_nil (by decide), length_pos := by simp }
      left_inv := fun p ↦ by
        obtain ⟨u, v, w, hg, hpos⟩ := p
        have hne : u ≠ v :=
          (⟨u, v, w, hg, hpos⟩ : (DirectedGeodesic (⊤ : SimpleGraph (Fin 2)))).fst_ne_snd
        have hdist : (⊤ : SimpleGraph (Fin 2)).dist u v = 1 := dist_eq_one_iff_adj.mpr hne
        have hlen : w.length = 1 := by
          change w.length = (⊤ : SimpleGraph (Fin 2)).dist u v at hg
          omega
        cases w with
        | nil => simp at hlen
        | cons hadj w' =>
          cases w' with
          | nil =>
            apply DirectedGeodesic.ext_support
            fin_cases u <;> fin_cases v <;> simp_all
          | cons _ _ => simp at hlen
      right_inv := fun b ↦ by cases b <;> decide }
  have hcard : Nat.card (DirectedGeodesic (⊤ : SimpleGraph (Fin 2))) = 2 := by
    rw [Nat.card_congr h1, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hmul := GeodesicPath.card_directedGeodesic_eq_two_mul (G := (⊤ : SimpleGraph (Fin 2)))
  omega

/-- Positive witness: $K_2$ (`⊤ : SimpleGraph (Fin 2)`) is a geodesic Leech graph. -/
theorem isGeodesicLeech_top_fin_two : IsGeodesicLeech (⊤ : SimpleGraph (Fin 2)) := by
  let f : (⊤ : SimpleGraph (Fin 2)).EdgeLabeling ℕ := fun _ ↦ 1
  refine ⟨f, fun _ ↦ Nat.one_pos, ?_⟩
  rw [card_geodesicPath_top_fin_two]
  ext k
  simp only [Set.mem_range, Set.mem_Icc]
  constructor
  · rintro ⟨P, rfl⟩
    have hP : P.length = 1 := by
      induction P using GeodesicPath.ind with
      | h p =>
        have hne := p.fst_ne_snd
        have hg := p.isGeodesic
        change p.walk.length = (⊤ : SimpleGraph (Fin 2)).dist p.fst p.snd at hg
        rw [dist_eq_one_iff_adj.mpr hne] at hg
        exact hg
    obtain ⟨e, rfl⟩ := GeodesicPath.exists_ofEdge_of_length_eq_one hP
    rw [GeodesicPath.weight_ofEdge]
    simp [f]
  · rintro ⟨hk1, hk2⟩
    obtain rfl : k = 1 := by omega
    refine ⟨GeodesicPath.ofEdge ⟨s(0, 1), by decide⟩, ?_⟩
    rw [GeodesicPath.weight_ofEdge]

private theorem directedGeodesic_top_fin_three_length_eq_one
    (p : (DirectedGeodesic (⊤ : SimpleGraph (Fin 3)))) : p.walk.length = 1 := by
  have hg := p.isGeodesic
  change p.walk.length = (⊤ : SimpleGraph (Fin 3)).dist p.fst p.snd at hg
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj p.fst p.snd := p.fst_ne_snd
  rw [dist_eq_one_iff_adj.mpr hadj] at hg
  exact hg

/-- Positive witness: $K_3$ (`⊤ : SimpleGraph (Fin 3)`) is a geodesic Leech graph. -/
theorem isGeodesicLeech_top_fin_three : IsGeodesicLeech (⊤ : SimpleGraph (Fin 3)) := by
  classical
  have hlen1 : ∀ P : (GeodesicPath (⊤ : SimpleGraph (Fin 3))), P.length = 1 := fun P ↦ by
    induction P using GeodesicPath.ind with
    | h p => exact directedGeodesic_top_fin_three_length_eq_one p
  have hequiv : (GeodesicPath (⊤ : SimpleGraph (Fin 3))) ≃ (⊤ : SimpleGraph (Fin 3)).edgeSet :=
    { toFun := fun P ↦ (GeodesicPath.exists_ofEdge_of_length_eq_one (hlen1 P)).choose
      invFun := GeodesicPath.ofEdge
      left_inv := fun P ↦
        ((GeodesicPath.exists_ofEdge_of_length_eq_one (hlen1 P)).choose_spec).symm
      right_inv := fun e ↦ by
        apply GeodesicPath.ofEdge_injective
        exact ((GeodesicPath.exists_ofEdge_of_length_eq_one
          (GeodesicPath.length_ofEdge e)).choose_spec).symm }
  have htgp : geodesicPathNum (⊤ : SimpleGraph (Fin 3)) = 3 := by
    rw [geodesicPathNum_def, Nat.card_congr hequiv, Nat.card_eq_fintype_card,
      ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  let f : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling ℕ := fun e ↦
    if e.1 = s(0, 1) then 1 else if e.1 = s(0, 2) then 2 else 3
  refine ⟨f, fun e ↦ by dsimp [f]; split_ifs <;> omega, ?_⟩
  rw [htgp]
  ext k
  simp only [Set.mem_range, Set.mem_Icc]
  constructor
  · rintro ⟨P, rfl⟩
    obtain ⟨e, rfl⟩ := GeodesicPath.exists_ofEdge_of_length_eq_one (hlen1 P)
    rw [GeodesicPath.weight_ofEdge]
    dsimp [f]
    split_ifs <;> omega
  · rintro ⟨hk1, hk3⟩
    interval_cases k
    · refine ⟨GeodesicPath.ofEdge ⟨s(0, 1), by decide⟩, ?_⟩
      rw [GeodesicPath.weight_ofEdge]
      dsimp [f]
    · refine ⟨GeodesicPath.ofEdge ⟨s(0, 2), by decide⟩, ?_⟩
      rw [GeodesicPath.weight_ofEdge]
      dsimp [f]
    · refine ⟨GeodesicPath.ofEdge ⟨s(1, 2), by decide⟩, ?_⟩
      rw [GeodesicPath.weight_ofEdge]
      dsimp [f]

private theorem isEdgeTransitive_starGraph_fin_five :
    (starGraph (0 : Fin 5)).IsEdgeTransitive := by
  intro u₁ v₁ u₂ v₂ h₁ h₂
  have flip : ∀ a b : Fin 5, (0 : Fin 5) ≠ a → (0 : Fin 5) ≠ b →
      ∃ σ : starGraph (0 : Fin 5) ≃g starGraph (0 : Fin 5), σ 0 = 0 ∧ σ a = b := by
    intro a b ha hb
    refine ⟨{ toEquiv := Equiv.swap a b, map_rel_iff' := ?_ }, ?_, ?_⟩
    · intro x y
      simp only [starGraph_adj]
      have h0 : Equiv.swap a b 0 = 0 := Equiv.swap_apply_of_ne_of_ne ha hb
      constructor
      · intro h
        rcases h with ⟨hxy, hx | hy⟩
        · refine ⟨(Equiv.swap a b).injective.ne_iff.mp hxy, Or.inl ?_⟩
          exact (Equiv.swap a b).injective (hx.trans h0.symm)
        · refine ⟨(Equiv.swap a b).injective.ne_iff.mp hxy, Or.inr ?_⟩
          exact (Equiv.swap a b).injective (hy.trans h0.symm)
      · rintro ⟨hxy, rfl | rfl⟩
        · exact ⟨(Equiv.swap a b).injective.ne hxy, Or.inl h0⟩
        · exact ⟨(Equiv.swap a b).injective.ne hxy, Or.inr h0⟩
    · exact Equiv.swap_apply_of_ne_of_ne ha hb
    · exact Equiv.swap_apply_left a b
  rw [starGraph_adj] at h₁ h₂
  rcases h₁ with ⟨h1ne, rfl | rfl⟩ <;> rcases h₂ with ⟨h2ne, rfl | rfl⟩
  · obtain ⟨σ, h0, hab⟩ := flip v₁ v₂ h1ne h2ne
    exact ⟨σ, by simp [h0, hab]⟩
  · obtain ⟨σ, h0, hab⟩ := flip v₁ u₂ h1ne h2ne.symm
    exact ⟨σ, by simp [h0, hab, Sym2.eq_swap]⟩
  · obtain ⟨σ, h0, hab⟩ := flip u₁ v₂ h1ne.symm h2ne
    exact ⟨σ, by simp [h0, hab, Sym2.eq_swap]⟩
  · obtain ⟨σ, h0, hab⟩ := flip u₁ u₂ h1ne.symm h2ne.symm
    exact ⟨σ, by simp [h0, hab]⟩

private def starGraph_fin_five_directed_equiv :
    (DirectedGeodesic (starGraph (0 : Fin 5))) ≃
      { uv : Fin 5 × Fin 5 // uv.1 ≠ uv.2 } := by
  let mkWalk : ∀ a b : Fin 5, a ≠ b → (DirectedGeodesic (starGraph (0 : Fin 5))) := fun a b hab ↦
    if ha : a = 0 then
      let hadj : (starGraph (0 : Fin 5)).Adj a b := starGraph_adj.mpr ⟨hab, Or.inl ha⟩
      { fst := a, snd := b, walk := Walk.cons hadj Walk.nil,
        isGeodesic := Walk.isGeodesic_cons_nil hadj, length_pos := by simp }
    else if hb : b = 0 then
      let hadj : (starGraph (0 : Fin 5)).Adj a b := starGraph_adj.mpr ⟨hab, Or.inr hb⟩
      { fst := a, snd := b, walk := Walk.cons hadj Walk.nil,
        isGeodesic := Walk.isGeodesic_cons_nil hadj, length_pos := by simp }
    else
      let h1 : (starGraph (0 : Fin 5)).Adj a 0 := starGraph_adj.mpr ⟨ha, Or.inr rfl⟩
      let h2 : (starGraph (0 : Fin 5)).Adj 0 b := starGraph_adj.mpr ⟨Ne.symm hb, Or.inl rfl⟩
      { fst := a, snd := b,
        walk := Walk.cons h1 (Walk.cons h2 Walk.nil),
        isGeodesic := by
          rw [Walk.isGeodesic_iff_edist]
          have hna : ¬ (starGraph (0 : Fin 5)).Adj a b := by simp [ha, hb]
          have hed : (starGraph (0 : Fin 5)).edist a b = 2 := by
            rw [edist_eq_two_iff]
            exact ⟨hab, hna, ⟨0, by simp [mem_commonNeighbors, ha, hb]⟩⟩
          simp [hed],
        length_pos := by simp }
  refine
    { toFun := fun p ↦ ⟨(p.fst, p.snd), p.fst_ne_snd⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ ↦ mkWalk a b hab
      left_inv := fun p ↦ by
        apply DirectedGeodesic.ext_support
        obtain ⟨u, v, w, hg, hpos⟩ := p
        have hlen2 : w.length ≤ 2 := by
          change w.length = (starGraph (0 : Fin 5)).dist u v at hg
          have hadj : ∀ x : Fin 5, x ≠ 0 → (starGraph (0 : Fin 5)).Adj x 0 :=
            fun x hx ↦ starGraph_adj.mpr ⟨hx, Or.inr rfl⟩
          have hd : (starGraph (0 : Fin 5)).dist u v ≤ 2 := by
            by_cases hu : u = 0
            · by_cases hv : v = 0
              · subst hu hv; simp
              · subst hu
                have huv : (starGraph (0 : Fin 5)).Adj 0 v :=
                  starGraph_adj.mpr ⟨Ne.symm hv, Or.inl rfl⟩
                rw [dist_eq_one_iff_adj.mpr huv]; decide
            · by_cases hv : v = 0
              · subst hv
                have huv : (starGraph (0 : Fin 5)).Adj u 0 :=
                  starGraph_adj.mpr ⟨hu, Or.inr rfl⟩
                rw [dist_eq_one_iff_adj.mpr huv]; decide
              · exact (dist_le (Walk.cons (hadj u hu) (Walk.cons (hadj v hv).symm Walk.nil))).trans
                  (by simp)
          omega
        cases w with
        | nil => simp at hpos
        | @cons _ b _ h1 w1 =>
          cases w1 with
          | nil =>
            have h1' := starGraph_adj.mp h1
            fin_cases u <;> fin_cases v <;> simp_all [mkWalk]
          | cons h2 w2 =>
            cases w2 with
            | nil =>
              have hu0 : u ≠ 0 := by
                intro h; subst h
                have hne : (0 : Fin 5) ≠ v :=
                  (⟨0, v, _, hg, hpos⟩ : (DirectedGeodesic (starGraph (0 : Fin 5)))).fst_ne_snd
                have hd : (starGraph (0 : Fin 5)).dist 0 v = 1 :=
                  dist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨hne, Or.inl rfl⟩)
                change 2 = (starGraph (0 : Fin 5)).dist 0 v at hg; omega
              have hv0 : v ≠ 0 := by
                intro h; subst h
                have hd : (starGraph (0 : Fin 5)).dist u 0 = 1 :=
                  dist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨hu0, Or.inr rfl⟩)
                change 2 = (starGraph (0 : Fin 5)).dist u 0 at hg; omega
              obtain rfl : b = 0 := ((starGraph_adj.mp h1).2).resolve_left hu0
              fin_cases u <;> fin_cases v <;> simp_all [mkWalk]
            | cons _ _ => simp at hlen2
      right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
        apply Subtype.ext; dsimp [mkWalk]; split_ifs <;> rfl }

/-- Negative witness: $K_{1, 4}$ (`starGraph (0 : Fin 5)`) is not a geodesic Leech graph because
it is edge-transitive with $t_{\mathrm{gp}}(K_{1, 4}) = 10$ and every edge lies in $k = 4$ geodesic
paths, violating $2k \mid t_{\mathrm{gp}}(G)(t_{\mathrm{gp}}(G) + 1)$ (`8 ∤ 110`). -/
theorem not_isGeodesicLeech_starGraph_fin_five :
    ¬ IsGeodesicLeech (starGraph (0 : Fin 5)) := by
  intro hgl
  have hdir_card : Nat.card (DirectedGeodesic (starGraph (0 : Fin 5))) = 20 := by
    rw [Nat.card_congr starGraph_fin_five_directed_equiv, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    decide
  have htgp : geodesicPathNum (starGraph (0 : Fin 5)) = 10 := by
    have hmul := GeodesicPath.card_directedGeodesic_eq_two_mul (G := starGraph (0 : Fin 5))
    rw [geodesicPathNum_def]; omega
  let e₀ : (starGraph (0 : Fin 5)).edgeSet := ⟨s(0, 1), by simp⟩
  have hecount : edgeGeodesicCount (starGraph (0 : Fin 5)) e₀ = 4 := by
    classical
    let φ : { b : Fin 5 // b ≠ 0 } →
        { P : (GeodesicPath (starGraph (0 : Fin 5))) // (e₀ : Sym2 (Fin 5)) ∈ P.edgeFinset } :=
      fun ⟨b, hb⟩ ↦
        if hb1 : b = 1 then
          ⟨GeodesicPath.ofEdge e₀, by simp⟩
        else
          let h1 : (starGraph (0 : Fin 5)).Adj 1 0 :=
            starGraph_adj.mpr ⟨by decide, Or.inr rfl⟩
          let h2 : (starGraph (0 : Fin 5)).Adj 0 b :=
            starGraph_adj.mpr ⟨Ne.symm hb, Or.inl rfl⟩
          let w : (starGraph (0 : Fin 5)).Walk 1 b := Walk.cons h1 (Walk.cons h2 Walk.nil)
          have hg : w.IsGeodesic := by
            rw [Walk.isGeodesic_iff_edist]
            have hna : ¬ (starGraph (0 : Fin 5)).Adj 1 b := by simp [hb]
            have hed : (starGraph (0 : Fin 5)).edist 1 b = 2 := by
              rw [edist_eq_two_iff]
              exact ⟨Ne.symm hb1, hna, ⟨0, by simp [mem_commonNeighbors, hb]⟩⟩
            simp [w, hed]
          ⟨GeodesicPath.mk ⟨1, b, w, hg, by simp [w]⟩, by
            rw [GeodesicPath.mem_edgeFinset_mk]; simp [w, e₀, Sym2.eq_swap]⟩
    have hφ_edges : ∀ x : { b : Fin 5 // b ≠ 0 },
        (φ x).1.edgeFinset = {s(0, 1), s(0, x.1)} := by
      rintro ⟨b, hb⟩
      by_cases hb1 : b = 1
      · subst hb1; simp [φ, e₀]
      · ext z
        simp only [φ, hb1, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
        rw [GeodesicPath.mem_edgeFinset_mk]
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
        rw [show s((1 : Fin 5), 0) = s(0, 1) from Sym2.eq_swap]
    have hinj : Function.Injective φ := by
      rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ h
      have he : (φ ⟨b₁, hb₁⟩).1.edgeFinset = (φ ⟨b₂, hb₂⟩).1.edgeFinset :=
        congrArg (fun q ↦ q.1.edgeFinset) h
      rw [hφ_edges ⟨b₁, hb₁⟩, hφ_edges ⟨b₂, hb₂⟩] at he
      have hsym : ∀ {a c : Fin 5}, a ≠ 0 → c ≠ 0 → s((0 : Fin 5), a) = s(0, c) → a = c := by
        intro a c _ hc hs
        rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨h0, _⟩
        · rfl
        · exact (hc h0.symm).elim
      have hm1 : s((0 : Fin 5), b₁) ∈ ({s(0, 1), s(0, b₂)} : Finset (Sym2 (Fin 5))) :=
        he ▸ by simp
      have hm2 : s((0 : Fin 5), b₂) ∈ ({s(0, 1), s(0, b₁)} : Finset (Sym2 (Fin 5))) :=
        he.symm ▸ by simp
      apply Subtype.ext
      rcases Finset.mem_insert.mp hm1 with h1 | h1
      · have hb1_eq : b₁ = 1 := hsym hb₁ (by decide) h1
        rcases Finset.mem_insert.mp hm2 with h2 | h2
        · exact hb1_eq.trans (hsym hb₂ (by decide) h2).symm
        · exact (hsym hb₂ hb₁ (Finset.mem_singleton.mp h2)).symm
      · exact hsym hb₁ hb₂ (Finset.mem_singleton.mp h1)
    have hsurj : Function.Surjective φ := by
      rintro ⟨P, hP⟩
      induction P using GeodesicPath.ind with
      | h p =>
        rw [GeodesicPath.mem_edgeFinset_mk] at hP
        obtain ⟨u, v, w, hg, hpos⟩ := p
        have hne_uv : u ≠ v :=
          (⟨u, v, w, hg, hpos⟩ : (DirectedGeodesic (starGraph (0 : Fin 5)))).fst_ne_snd
        have hlen2 : w.length ≤ 2 := by
          change w.length = (starGraph (0 : Fin 5)).dist u v at hg
          by_cases hu : u = 0
          · have huv : (starGraph (0 : Fin 5)).Adj u v := ⟨hne_uv, Or.inl hu⟩
            rw [dist_eq_one_iff_adj.mpr huv] at hg; omega
          · by_cases hv : v = 0
            · have huv : (starGraph (0 : Fin 5)).Adj u v := ⟨hne_uv, Or.inr hv⟩
              rw [dist_eq_one_iff_adj.mpr huv] at hg; omega
            · have hu_adj : (starGraph (0 : Fin 5)).Adj u 0 := ⟨hu, Or.inr rfl⟩
              have hv_adj : (starGraph (0 : Fin 5)).Adj 0 v := ⟨Ne.symm hv, Or.inl rfl⟩
              have hd : (starGraph (0 : Fin 5)).dist u v ≤ 2 :=
                (dist_le (Walk.cons hu_adj (Walk.cons hv_adj Walk.nil))).trans (by simp)
              omega
        cases w with
        | nil => simp at hpos
        | @cons _ b _ h1 w1 =>
          cases w1 with
          | nil =>
            refine ⟨⟨1, by decide⟩, Subtype.ext ?_⟩
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hP
            simp only [φ, ↓reduceDIte, e₀]
            rw [GeodesicPath.ofEdge_s (by simp : (starGraph (0 : Fin 5)).Adj 0 1),
              GeodesicPath.mk_eq_mk_iff]
            rcases Sym2.eq_iff.mp hP.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; apply DirectedGeodesic.ext_support
              simp [GeodesicPath.directedOfAdj, Walk.support_cons, Walk.support_nil]
            · right; apply DirectedGeodesic.ext_support
              simp [GeodesicPath.directedOfAdj, Walk.support_cons, Walk.support_nil]
          | cons h2 w2 =>
            cases w2 with
            | nil =>
              have hu0 : u ≠ 0 := by
                intro rfl
                have hadj0 : (starGraph (0 : Fin 5)).Adj 0 v := ⟨hne_uv, Or.inl rfl⟩
                have hd : (starGraph (0 : Fin 5)).dist 0 v = 1 := dist_eq_one_iff_adj.mpr hadj0
                change 2 = (starGraph (0 : Fin 5)).dist 0 v at hg
                omega
              have hv0 : v ≠ 0 := by
                intro rfl
                have hadj0 : (starGraph (0 : Fin 5)).Adj u 0 := ⟨hu0, Or.inr rfl⟩
                have hd : (starGraph (0 : Fin 5)).dist u 0 = 1 := dist_eq_one_iff_adj.mpr hadj0
                change 2 = (starGraph (0 : Fin 5)).dist u 0 at hg
                omega
              have hb0 : b = 0 := by
                rw [starGraph_adj] at h1
                rcases h1 with ⟨_, rfl | rfl⟩
                · exact (hu0 rfl).elim
                · rfl
              subst hb0
              by_cases hu1 : u = 1
              · subst hu1; refine ⟨⟨v, hv0⟩, Subtype.ext ?_⟩
                simp [φ, Ne.symm hne_uv]
              · have hv1 : v = 1 := by
                  fin_cases u <;> fin_cases v <;> simp_all [e₀]
                subst hv1; refine ⟨⟨u, hu0⟩, Subtype.ext ?_⟩
                simp only [φ, hu1, ↓reduceDIte, GeodesicPath.mk_eq_mk_iff]
                apply Or.inr; apply DirectedGeodesic.ext_support
                simp [Walk.support_cons, Walk.support_nil]
            | cons _ _ => simp at hlen2
    rw [edgeGeodesicCount_def, ← Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have hdvd :=
    IsEdgeTransitive.two_mul_dvd_of_isGeodesicLeech isEdgeTransitive_starGraph_fin_five hgl e₀
  rw [htgp, hecount] at hdvd; norm_num at hdvd

end Witnesses

end PaperLib.SimpleGraph
