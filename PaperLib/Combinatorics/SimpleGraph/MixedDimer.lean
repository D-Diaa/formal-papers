/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Mixed Dimer Covers of Simple Graphs

This module develops **mixed dimer covers** (`d`-dimer covers / integral `b`-matchings) on a
simple graph `G : SimpleGraph V`:

1. **Core definition & bounds (`SimpleGraph.MixedDimerCover`)**: edge multiplicity assignments
   `mult : G.edgeSet → ℕ` whose incident sum at each `v` equals `d v : ℕ`, with incidence-set,
   incidence-finset, and neighbor-set sum identities and edge bounds `D.mult e ≤ d u`.
2. **Finiteness & handshaking**: `Finite`/`Fintype` instances, the handshaking identity
   `∑ v : V, d v = 2 * ∑ e : G.edgeSet, D.mult e`, and odd-sum emptiness.
3. **Graph isomorphism transport**: `Iso.mixedDimerCoverEquiv` sending `G.MixedDimerCover (d ∘ e)`
   to `H.MixedDimerCover d` along `e : G ≃g H`.
4. **Perfect matchings as `1`-dimer covers**: `SimpleGraph.perfectMatchingEquiv` identifying
   perfect matchings of `G` with `1`-dimer covers.
5. **Concrete witnesses**: positive and negative witnesses on `K₂`, `C₄`, and `K₃`.

## Main declarations

- `SimpleGraph.MixedDimerCover`, `MixedDimerCover.ext_mult`, `MixedDimerCover.ext_mult_iff`,
  `MixedDimerCover.sum_incidence_eq`, `MixedDimerCover.sum_incidenceFinset_eq`,
  `MixedDimerCover.sum_neighborSet_eq`, `MixedDimerCover.sum_neighborFinset_eq`,
  `MixedDimerCover.mult_le_weight`, `MixedDimerCover.mult_le_weight_left`,
  `MixedDimerCover.mult_le_weight_right`, `MixedDimerCover.mult_eq_zero_of_weight_eq_zero`,
  `MixedDimerCover.weight_eq_zero_of_isIsolated`.
- `SimpleGraph.instFiniteMixedDimerCover`, `SimpleGraph.instFintypeMixedDimerCover`,
  `MixedDimerCover.sum_weight_eq_two_mul_sum_mult`, `MixedDimerCover.even_sum_weight`,
  `MixedDimerCover.isEmpty_of_odd_sum_weight`.
- `Iso.mapIncidenceSet`, `Iso.mixedDimerCoverEquiv`, `Iso.mixedDimerCoverEquiv_def`,
  `Iso.mixedDimerCoverEquiv_apply_mult`, `Iso.mixedDimerCoverEquiv_symm_apply_mult`,
  `Iso.mixedDimerCoverEquiv_apply_mult_mk`, `Iso.mixedDimerCoverEquiv_symm_apply_mult_mk`,
  `Iso.mixedDimerCoverEquiv_refl`, `Iso.mixedDimerCoverEquiv_comp`,
  `Iso.nonempty_mixedDimerCover_iff`.
- `MixedDimerCover.mult_le_one`, `MixedDimerCover.mult_eq_zero_or_one`,
  `MixedDimerCover.mult_ne_zero_iff`, `MixedDimerCover.existsUnique_incidence_mult_eq_one`,
  `SimpleGraph.perfectMatchingEquiv`, `SimpleGraph.perfectMatchingEquiv_def`,
  `SimpleGraph.perfectMatchingEquiv_apply_mult_eq_one_iff`,
  `SimpleGraph.perfectMatchingEquiv_apply_mult_eq_zero_iff`,
  `SimpleGraph.perfectMatchingEquiv_apply_mult_of_mem`,
  `SimpleGraph.perfectMatchingEquiv_apply_mult_of_notMem`,
  `SimpleGraph.perfectMatchingEquiv_symm_apply_mem_edgeSet_iff`,
  `SimpleGraph.perfectMatchingEquiv_symm_apply_adj_iff`,
  `SimpleGraph.nonempty_mixedDimerCover_const_one_iff_exists_isPerfectMatching`,
  `SimpleGraph.isEmpty_mixedDimerCover_const_one_iff_isMatchingFree`.
- `SimpleGraph.nonempty_mixedDimerCover_top_finTwo_const`,
  `SimpleGraph.subsingleton_mixedDimerCover_top_finTwo`,
  `SimpleGraph.uniqueMixedDimerCoverTopFinTwo`,
  `SimpleGraph.isEmpty_mixedDimerCover_top_finTwo_of_ne`,
  `SimpleGraph.nonempty_mixedDimerCover_cycleGraph_four_one`,
  `SimpleGraph.nontrivial_mixedDimerCover_cycleGraph_four_one`,
  `SimpleGraph.nonempty_mixedDimerCover_cycleGraph_four_mixed`,
  `SimpleGraph.isEmpty_mixedDimerCover_top_finThree_one`,
  `SimpleGraph.nonempty_mixedDimerCover_top_finThree_two`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Mixed Dimer Covers and Incidence Identities -/

/-- A **mixed dimer cover** (or `d`-dimer cover) of a locally finite simple graph `G` with vertex
weight function `d : V → ℕ` is an assignment `mult : G.edgeSet → ℕ` of nonnegative integer edge
multiplicities such that at every vertex `v`, the sum of multiplicities of edges incident to `v`
equals `d v`. -/
@[ext]
structure MixedDimerCover {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.incidenceSet v)] (d : V → ℕ) where
  /-- Multiplicity assigned to each edge of `G`. -/
  mult : G.edgeSet → ℕ
  /-- At each vertex `v`, incident edge multiplicities sum to `d v`. -/
  sum_incidence : ∀ v : V, ∑ e : G.incidenceSet v, mult ⟨e.1, G.incidenceSet_subset v e.2⟩ = d v

namespace MixedDimerCover

section Incidence

variable {V : Type*} {G : SimpleGraph V} [∀ v, Fintype (G.incidenceSet v)] {d : V → ℕ}

/-- Pointwise extensionality for `SimpleGraph.MixedDimerCover`. -/
theorem ext_mult {D₁ D₂ : G.MixedDimerCover d} (h : ∀ e : G.edgeSet, D₁.mult e = D₂.mult e) :
    D₁ = D₂ :=
  MixedDimerCover.ext (funext h)

/-- Pointwise characterization of equality for `SimpleGraph.MixedDimerCover`. -/
theorem ext_mult_iff {D₁ D₂ : G.MixedDimerCover d} :
    D₁ = D₂ ↔ ∀ e : G.edgeSet, D₁.mult e = D₂.mult e :=
  ⟨fun h _ ↦ h ▸ rfl, ext_mult⟩

/-- At every vertex `v`, the sum of multiplicities over `G.incidenceSet v` equals `d v`. -/
@[simp]
theorem sum_incidence_eq (D : G.MixedDimerCover d) (v : V) :
    ∑ e : G.incidenceSet v, D.mult ⟨e.1, G.incidenceSet_subset v e.2⟩ = d v :=
  D.sum_incidence v

/-- At every vertex `v`, the sum of multiplicities over `(G.incidenceFinset v).attach` equals
`d v`. -/
@[simp]
theorem sum_incidenceFinset_eq (D : G.MixedDimerCover d) (v : V) :
    ∑ e ∈ (G.incidenceFinset v).attach,
      D.mult ⟨e.1, G.incidenceSet_subset v (G.mem_incidenceFinset.mp e.2)⟩ = d v := by
  rw [← D.sum_incidence_eq v]
  exact Fintype.sum_equiv
    ⟨fun e ↦ ⟨e.1, G.mem_incidenceFinset.mp e.2⟩, fun e ↦ ⟨e.1, G.mem_incidenceFinset.mpr e.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ _ _ fun _ ↦ rfl

/-- At every vertex `v`, summing `D.mult ⟨s(v, w.1), w.2⟩` over `w : G.neighborSet v` equals
`d v`, via `SimpleGraph.incidenceSetEquivNeighborSet`. -/
@[simp]
theorem sum_neighborSet_eq (D : G.MixedDimerCover d) (v : V) [Fintype (G.neighborSet v)] :
    ∑ w : G.neighborSet v, D.mult ⟨s(v, w.1), w.2⟩ = d v := by
  classical
  rw [← D.sum_incidence_eq v]
  exact Fintype.sum_equiv (G.incidenceSetEquivNeighborSet v).symm _ _ fun _ ↦ rfl

/-- At every vertex `v`, summing `D.mult` over `(G.neighborFinset v).attach` equals `d v`. -/
theorem sum_neighborFinset_eq (D : G.MixedDimerCover d) (v : V) [Fintype (G.neighborSet v)] :
    ∑ w ∈ (G.neighborFinset v).attach,
      D.mult ⟨s(v, w.1), (G.mem_neighborFinset v w.1).mp w.2⟩ = d v := by
  rw [← D.sum_neighborSet_eq v]
  exact Fintype.sum_equiv
    ⟨fun w ↦ ⟨w.1, (G.mem_neighborFinset v w.1).mp w.2⟩,
      fun w ↦ ⟨w.1, (G.mem_neighborFinset v w.1).mpr w.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ _ _ fun _ ↦ rfl

/-- The multiplicity of an edge is at most the vertex weight at any of its endpoints. -/
theorem mult_le_weight (D : G.MixedDimerCover d) {e : G.edgeSet} {u : V}
    (hu : u ∈ (e : Sym2 V)) : D.mult e ≤ d u := by
  rw [← D.sum_incidence_eq u]
  let eInc : G.incidenceSet u := ⟨e.1, e.2, hu⟩
  exact Finset.single_le_sum
    (f := fun x : G.incidenceSet u ↦ D.mult ⟨x.1, G.incidenceSet_subset u x.2⟩)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ eInc)

/-- The multiplicity of an edge `{u, v}` is at most the weight `d u` of its left endpoint. -/
theorem mult_le_weight_left (D : G.MixedDimerCover d) {u v : V} (huv : G.Adj u v) :
    D.mult ⟨s(u, v), huv⟩ ≤ d u :=
  D.mult_le_weight (Sym2.mem_mk_left u v)

/-- The multiplicity of an edge `{u, v}` is at most the weight `d v` of its right endpoint. -/
theorem mult_le_weight_right (D : G.MixedDimerCover d) {u v : V} (huv : G.Adj u v) :
    D.mult ⟨s(u, v), huv⟩ ≤ d v :=
  D.mult_le_weight (Sym2.mem_mk_right u v)

/-- If a vertex `u` incident to `e` has weight `d u = 0`, then `D.mult e = 0`. -/
theorem mult_eq_zero_of_weight_eq_zero (D : G.MixedDimerCover d) {e : G.edgeSet} {u : V}
    (hu : u ∈ (e : Sym2 V)) (hdu : d u = 0) : D.mult e = 0 :=
  Nat.eq_zero_of_le_zero (hdu ▸ D.mult_le_weight hu)

/-- Any isolated vertex must have weight `0` whenever a mixed dimer cover exists. -/
theorem weight_eq_zero_of_isIsolated (D : G.MixedDimerCover d) {v : V} (hv : G.IsIsolated v) :
    d v = 0 := by
  have hempty : IsEmpty (G.incidenceSet v) :=
    ⟨fun ⟨e, heG, hve⟩ ↦ (SimpleGraph.isIsolated_iff_forall_edgeSet_notMem.mp hv) e heG hve⟩
  rw [← D.sum_incidence_eq v, Fintype.sum_empty]

end Incidence

end MixedDimerCover

/-! ### 2. Finiteness and Handshaking Identity -/

section Handshaking

private lemma exists_mem_edge {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ u : V, u ∈ (e : Sym2 V) :=
  Sym2.ind (fun u _ _ ↦ ⟨u, Sym2.mem_mk_left u _⟩) e.1 e.2

variable {V : Type*} {G : SimpleGraph V} [∀ v, Fintype (G.incidenceSet v)] {d : V → ℕ}

private lemma mult_le_sum_weight [Fintype V] (D : G.MixedDimerCover d) (e : G.edgeSet) :
    D.mult e ≤ ∑ v : V, d v := by
  obtain ⟨u, hu⟩ := exists_mem_edge e
  exact (D.mult_le_weight hu).trans
    (Finset.single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))

/-- A mixed dimer cover type on a graph with finitely many vertices and edges is finite. -/
instance instFiniteMixedDimerCover (G : SimpleGraph V) [∀ v, Fintype (G.incidenceSet v)]
    (d : V → ℕ) [Finite V] [Finite G.edgeSet] : Finite (G.MixedDimerCover d) := by
  have : Fintype V := Fintype.ofFinite V
  refine Finite.of_injective
    (fun D e ↦ (⟨D.mult e, Nat.lt_succ_of_le (mult_le_sum_weight D e)⟩ :
      Fin ((∑ v : V, d v) + 1))) ?_
  intro D₁ D₂ h
  exact MixedDimerCover.ext_mult fun e ↦ congrArg Fin.val (congrFun h e)

/-- Canonical `Fintype` instance for `SimpleGraph.MixedDimerCover` when `V` and `G.edgeSet` are
finite. -/
noncomputable instance instFintypeMixedDimerCover (G : SimpleGraph V)
    [∀ v, Fintype (G.incidenceSet v)] (d : V → ℕ) [Finite V] [Finite G.edgeSet] :
    Fintype (G.MixedDimerCover d) :=
  Fintype.ofFinite _

namespace MixedDimerCover

/-- **Handshaking identity** for mixed dimer covers: the sum of vertex weights equals twice the sum
of all edge multiplicities. -/
theorem sum_weight_eq_two_mul_sum_mult [Fintype V] [Fintype G.edgeSet]
    (D : G.MixedDimerCover d) :
    ∑ v : V, d v = 2 * ∑ e : G.edgeSet, D.mult e := by
  classical
  have hvert : ∀ v : V, d v = ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then D.mult e else 0 := by
    intro v
    rw [← D.sum_incidence_eq v, ← Finset.sum_filter]
    refine (Fintype.sum_equiv
      ({ toFun := fun e : G.incidenceSet v ↦
           ⟨⟨e.1, G.incidenceSet_subset v e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2⟩⟩
         invFun := fun e ↦ ⟨e.1.1, e.1.2, (Finset.mem_filter.mp e.2).2⟩
         left_inv := fun ⟨_, _⟩ ↦ rfl
         right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl } :
        G.incidenceSet v ≃ { x : G.edgeSet //
          x ∈ Finset.univ.filter fun y : G.edgeSet ↦ v ∈ (y : Sym2 V) })
      (fun e ↦ D.mult ⟨e.1, G.incidenceSet_subset v e.2⟩) (fun e ↦ D.mult e.1)
      fun _ ↦ rfl).trans ?_
    exact Finset.sum_coe_sort (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) D.mult
  simp_rw [hvert]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hcard : ∑ v : V, (if v ∈ (e : Sym2 V) then D.mult e else 0) =
      ((Finset.univ : Finset V).filter fun v ↦ v ∈ (e : Sym2 V)).card * D.mult e := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [hcard]
  congr 1
  rcases e with ⟨⟨a, b⟩, hab⟩
  have hfilt : ((Finset.univ : Finset V).filter fun v ↦ v ∈ s(a, b)) = {a, b} := by
    ext v; simp [Sym2.mem_iff]
  rw [hfilt, Finset.card_pair (G.ne_of_adj hab)]

/-- Every graph admitting a mixed dimer cover has even total vertex weight. -/
theorem even_sum_weight [Fintype V] (D : G.MixedDimerCover d) : Even (∑ v : V, d v) := by
  have : Fintype G.edgeSet := Fintype.ofFinite _
  exact ⟨∑ e : G.edgeSet, D.mult e, by rw [D.sum_weight_eq_two_mul_sum_mult, two_mul]⟩

/-- Odd total vertex weight obstructs the existence of any mixed dimer cover. -/
theorem isEmpty_of_odd_sum_weight {G : SimpleGraph V} [∀ v, Fintype (G.incidenceSet v)]
    {d : V → ℕ} [Fintype V] (hodd : Odd (∑ v : V, d v)) : IsEmpty (G.MixedDimerCover d) :=
  ⟨fun D ↦ Nat.not_even_iff_odd.mpr hodd D.even_sum_weight⟩

end MixedDimerCover

end Handshaking

/-! ### 3. Graph Isomorphism Transport -/

section IsoTransport

variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- A graph isomorphism `e : G ≃g H` induces an equivalence
`G.incidenceSet v ≃ H.incidenceSet (e v)` at every vertex `v`. -/
def Iso.mapIncidenceSet (e : G ≃g H) (v : V) : G.incidenceSet v ≃ H.incidenceSet (e v) where
  toFun x :=
    ⟨x.1.map e, (Iso.map_mem_edgeSet_iff e).mpr x.2.1, Sym2.mem_map.mpr ⟨v, x.2.2, rfl⟩⟩
  invFun y := ⟨y.1.map e.symm, (Iso.map_mem_edgeSet_iff e.symm).mpr y.2.1, by
    simpa [Sym2.mem_map] using ⟨e v, y.2.2, e.symm_apply_apply v⟩⟩
  left_inv x := by ext : 1; simp [Sym2.map_map]
  right_inv y := by ext : 1; simp [Sym2.map_map]

@[simp]
theorem Iso.mapIncidenceSet_apply_coe (e : G ≃g H) (v : V) (x : G.incidenceSet v) :
    (e.mapIncidenceSet v x : Sym2 W) = x.1.map e := rfl

@[simp]
theorem Iso.mapIncidenceSet_symm_apply_coe (e : G ≃g H) (v : V) (y : H.incidenceSet (e v)) :
    ((e.mapIncidenceSet v).symm y : Sym2 V) = y.1.map e.symm := rfl

/-- Transport of mixed dimer covers along a graph isomorphism `e : G ≃g H`:
`G.MixedDimerCover (d ∘ e) ≃ H.MixedDimerCover d`. -/
def Iso.mixedDimerCoverEquiv [∀ v, Fintype (G.incidenceSet v)]
    [∀ w, Fintype (H.incidenceSet w)] (e : G ≃g H) (d : W → ℕ) :
    G.MixedDimerCover (d ∘ e) ≃ H.MixedDimerCover d where
  toFun D :=
    { mult := fun edgeH ↦ D.mult ((Iso.mapEdgeSet e).symm edgeH)
      sum_incidence := fun w ↦ by
        have hsum := D.sum_incidence_eq (e.symm w)
        have heq := Fintype.sum_equiv (Iso.mapIncidenceSet e.symm w)
          (fun y ↦ D.mult ((Iso.mapEdgeSet e).symm ⟨y.1, H.incidenceSet_subset w y.2⟩))
          (fun x ↦ D.mult ⟨x.1, G.incidenceSet_subset (e.symm w) x.2⟩) fun _ ↦ rfl
        rw [heq, hsum, Function.comp_apply, e.apply_symm_apply] }
  invFun D' :=
    { mult := fun edgeG ↦ D'.mult (Iso.mapEdgeSet e edgeG)
      sum_incidence := fun v ↦ by
        have hsum := D'.sum_incidence_eq (e v)
        have heq := Fintype.sum_equiv (Iso.mapIncidenceSet e v)
          (fun x ↦ D'.mult (Iso.mapEdgeSet e ⟨x.1, G.incidenceSet_subset v x.2⟩))
          (fun y ↦ D'.mult ⟨y.1, H.incidenceSet_subset (e v) y.2⟩) fun _ ↦ rfl
        rw [heq, hsum, Function.comp_apply] }
  left_inv D := MixedDimerCover.ext_mult fun edgeG ↦
    congrArg D.mult ((Iso.mapEdgeSet e).symm_apply_apply edgeG)
  right_inv D' := MixedDimerCover.ext_mult fun edgeH ↦
    congrArg D'.mult ((Iso.mapEdgeSet e).apply_symm_apply edgeH)

/-- Definitional expansion of `SimpleGraph.Iso.mixedDimerCoverEquiv` on edge multiplicities. -/
theorem Iso.mixedDimerCoverEquiv_def [∀ v, Fintype (G.incidenceSet v)]
    [∀ w, Fintype (H.incidenceSet w)] (e : G ≃g H) (d : W → ℕ)
    (D : G.MixedDimerCover (d ∘ e)) (edgeH : H.edgeSet) :
    (Iso.mixedDimerCoverEquiv e d D).mult edgeH = D.mult ((Iso.mapEdgeSet e).symm edgeH) := rfl

@[simp, grind =]
theorem Iso.mixedDimerCoverEquiv_apply_mult [∀ v, Fintype (G.incidenceSet v)]
    [∀ w, Fintype (H.incidenceSet w)] (e : G ≃g H) (d : W → ℕ)
    (D : G.MixedDimerCover (d ∘ e)) (edgeH : H.edgeSet) :
    (Iso.mixedDimerCoverEquiv e d D).mult edgeH = D.mult ((Iso.mapEdgeSet e).symm edgeH) := rfl

@[simp, grind =]
theorem Iso.mixedDimerCoverEquiv_symm_apply_mult [∀ v, Fintype (G.incidenceSet v)]
    [∀ w, Fintype (H.incidenceSet w)] (e : G ≃g H) (d : W → ℕ)
    (D' : H.MixedDimerCover d) (edgeG : G.edgeSet) :
    ((Iso.mixedDimerCoverEquiv e d).symm D').mult edgeG = D'.mult (Iso.mapEdgeSet e edgeG) := rfl

theorem Iso.mixedDimerCoverEquiv_apply_mult_mk [∀ v, Fintype (G.incidenceSet v)]
    [∀ w, Fintype (H.incidenceSet w)] (e : G ≃g H) (d : W → ℕ)
    (D : G.MixedDimerCover (d ∘ e)) {u v : V} (h : H.Adj (e u) (e v)) :
    (Iso.mixedDimerCoverEquiv e d D).mult ⟨s(e u, e v), h⟩ =
      D.mult ⟨s(u, v), (Iso.map_adj_iff e).mp h⟩ := by
  rw [Iso.mixedDimerCoverEquiv_apply_mult]
  exact congrArg D.mult (Subtype.ext (by simp))

theorem Iso.mixedDimerCoverEquiv_symm_apply_mult_mk [∀ v, Fintype (G.incidenceSet v)]
    [∀ w, Fintype (H.incidenceSet w)] (e : G ≃g H) (d : W → ℕ)
    (D' : H.MixedDimerCover d) {u v : V} (h : G.Adj u v) :
    ((Iso.mixedDimerCoverEquiv e d).symm D').mult ⟨s(u, v), h⟩ =
      D'.mult ⟨s(e u, e v), (Iso.map_adj_iff e).mpr h⟩ := rfl

@[simp]
theorem Iso.mixedDimerCoverEquiv_refl [∀ v, Fintype (G.incidenceSet v)] (d : V → ℕ) :
    Iso.mixedDimerCoverEquiv (Iso.refl : G ≃g G) d = Equiv.refl _ := by
  ext D edgeG
  simp only [Equiv.refl_apply]
  exact congrArg D.mult (Subtype.ext (by simp))

/-- Transport of mixed dimer covers is functorial under graph isomorphism composition. -/
theorem Iso.mixedDimerCoverEquiv_comp [∀ v, Fintype (G.incidenceSet v)]
    [∀ w, Fintype (H.incidenceSet w)] [∀ u, Fintype (K.incidenceSet u)]
    (e₁ : G ≃g H) (e₂ : H ≃g K) (d : U → ℕ) :
    Iso.mixedDimerCoverEquiv (e₂.comp e₁) d =
      (Iso.mixedDimerCoverEquiv e₁ (d ∘ e₂)).trans (Iso.mixedDimerCoverEquiv e₂ d) := by
  ext D edgeK
  simp only [Iso.mixedDimerCoverEquiv_apply_mult]
  exact congrArg D.mult (Subtype.ext (by
    simp only [Iso.mapEdgeSet_symm_apply, Hom.mapEdgeSet_coe, Sym2.map_map]; rfl))

/-- Graph isomorphisms preserve and reflect existence of mixed dimer covers. -/
theorem Iso.nonempty_mixedDimerCover_iff [∀ v, Fintype (G.incidenceSet v)]
    [∀ w, Fintype (H.incidenceSet w)] (e : G ≃g H) (d : W → ℕ) :
    Nonempty (G.MixedDimerCover (d ∘ e)) ↔ Nonempty (H.MixedDimerCover d) :=
  (Iso.mixedDimerCoverEquiv e d).nonempty_congr

end IsoTransport

/-! ### 4. Equivalence with Perfect Matchings -/

section PerfectMatching

variable {V : Type*} {G : SimpleGraph V} [∀ v, Fintype (G.incidenceSet v)]

namespace MixedDimerCover

/-- In any `1`-dimer cover (`d = fun _ ↦ 1`), every edge has multiplicity at most `1`. -/
@[simp]
theorem mult_le_one (D : G.MixedDimerCover (fun _ ↦ 1)) (e : G.edgeSet) : D.mult e ≤ 1 := by
  obtain ⟨u, hu⟩ := exists_mem_edge e
  exact D.mult_le_weight hu

/-- In any `1`-dimer cover, every edge multiplicity is either `0` or `1`. -/
theorem mult_eq_zero_or_one (D : G.MixedDimerCover (fun _ ↦ 1)) (e : G.edgeSet) :
    D.mult e = 0 ∨ D.mult e = 1 := by
  have h := D.mult_le_one e; omega

/-- In any `1`-dimer cover, nonzero multiplicity is equivalent to multiplicity `1`. -/
theorem mult_ne_zero_iff (D : G.MixedDimerCover (fun _ ↦ 1)) (e : G.edgeSet) :
    D.mult e ≠ 0 ↔ D.mult e = 1 := by
  have h := D.mult_le_one e; omega

/-- At every vertex `v`, a `1`-dimer cover assigns multiplicity `1` to a unique incident edge. -/
theorem existsUnique_incidence_mult_eq_one (D : G.MixedDimerCover (fun _ ↦ 1)) (v : V) :
    ∃! e : G.incidenceSet v, D.mult ⟨e.1, G.incidenceSet_subset v e.2⟩ = 1 := by
  classical
  have hsum := D.sum_incidence_eq v
  have hne : ∃ e : G.incidenceSet v, D.mult ⟨e.1, G.incidenceSet_subset v e.2⟩ ≠ 0 := by
    by_contra! hall; simp [hall] at hsum
  obtain ⟨e₀, he₀⟩ := hne
  have he₀_one : D.mult ⟨e₀.1, G.incidenceSet_subset v e₀.2⟩ = 1 :=
    (D.mult_ne_zero_iff ⟨e₀.1, G.incidenceSet_subset v e₀.2⟩).mp he₀
  refine ⟨e₀, he₀_one, fun e₁ he₁ ↦ ?_⟩
  by_contra hne_e
  have hsum2 : D.mult ⟨e₀.1, G.incidenceSet_subset v e₀.2⟩ +
      D.mult ⟨e₁.1, G.incidenceSet_subset v e₁.2⟩ ≤
      ∑ e : G.incidenceSet v, D.mult ⟨e.1, G.incidenceSet_subset v e.2⟩ := by
    calc D.mult ⟨e₀.1, G.incidenceSet_subset v e₀.2⟩ +
          D.mult ⟨e₁.1, G.incidenceSet_subset v e₁.2⟩
        = ∑ e ∈ ({e₀, e₁} : Finset (G.incidenceSet v)),
            D.mult ⟨e.1, G.incidenceSet_subset v e.2⟩ :=
          (Finset.sum_pair (f := fun e : G.incidenceSet v ↦
            D.mult ⟨e.1, G.incidenceSet_subset v e.2⟩) (Ne.symm hne_e)).symm
      _ ≤ ∑ e : G.incidenceSet v, D.mult ⟨e.1, G.incidenceSet_subset v e.2⟩ :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

end MixedDimerCover

/-- The canonical equivalence between perfect matchings of `G` and `1`-dimer covers of `G`. -/
noncomputable def perfectMatchingEquiv (G : SimpleGraph V) [∀ v, Fintype (G.incidenceSet v)] :
    { M : G.Subgraph // M.IsPerfectMatching } ≃ G.MixedDimerCover (fun _ ↦ 1) where
  toFun M :=
    { mult := fun e ↦ @ite ℕ (e.1 ∈ M.1.edgeSet) (Classical.propDecidable _) 1 0
      sum_incidence := fun v ↦ by
        classical
        obtain ⟨w, hw, hw_uniq⟩ := Subgraph.isPerfectMatching_iff.mp M.2 v
        let e₀ : G.incidenceSet v := ⟨s(v, w), G.mk'_mem_incidenceSet_left_iff.mpr (M.1.adj_sub hw)⟩
        have huniq : ∀ e : G.incidenceSet v, e.1 ∈ M.1.edgeSet ↔ e = e₀ := fun e ↦ by
          refine ⟨fun heM ↦ ?_, fun he ↦ he ▸ by simpa [e₀] using hw⟩
          rcases e with ⟨⟨a, b⟩, ⟨heG, hve⟩⟩
          rw [Sym2.mem_iff] at hve; rw [Subgraph.mem_edgeSet] at heM
          rcases hve with rfl | rfl
          · have hbw : b = w := hw_uniq b heM; subst hbw; rfl
          · have haw : a = w := hw_uniq a heM.symm; subst haw; ext : 1; exact Sym2.eq_swap
        rw [Finset.sum_eq_single e₀]
        · simp [(huniq e₀).mpr rfl]
        · intro e _ hne; simp [mt (huniq e).mp hne]
        · intro hmem; exact (hmem (Finset.mem_univ e₀)).elim }
  invFun D :=
    ⟨{ verts := Set.univ
       Adj := fun u v ↦ ∃ huv : G.Adj u v, D.mult ⟨s(u, v), huv⟩ = 1
       adj_sub := fun h ↦ h.1
       edge_vert := fun _ ↦ Set.mem_univ _
       symm.symm := fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩ }, by
      rw [Subgraph.isPerfectMatching_iff]
      intro v
      obtain ⟨e₀, he₀_one, he₀_uniq⟩ := D.existsUnique_incidence_mult_eq_one v
      obtain ⟨w, hvw, hw_one⟩ : ∃ w : V, ∃ hvw : G.Adj v w, D.mult ⟨s(v, w), hvw⟩ = 1 := by
        rcases e₀ with ⟨⟨a, b⟩, ⟨hab, hv⟩⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ⟨b, hab, he₀_one⟩
        · exact ⟨a, hab.symm, by simpa only [Sym2.eq_swap] using he₀_one⟩
      refine ⟨w, ⟨hvw, hw_one⟩, fun y ⟨hvy, hy_one⟩ ↦ ?_⟩
      have he₁ : (⟨s(v, y), G.mk'_mem_incidenceSet_left_iff.mpr hvy⟩ : G.incidenceSet v) = e₀ :=
        he₀_uniq _ hy_one
      have hew : (⟨s(v, w), G.mk'_mem_incidenceSet_left_iff.mpr hvw⟩ : G.incidenceSet v) = e₀ :=
        he₀_uniq _ hw_one
      have hsym : s(v, y) = s(v, w) := congrArg Subtype.val (he₁.trans hew.symm)
      rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨hvy_eq, _⟩
      · rfl
      · exact absurd hvy_eq hvw.ne⟩
  left_inv M := by
    classical
    refine Subtype.ext (Subgraph.ext (Set.ext fun v ↦ ?_) (funext₂ fun u v ↦ propext ?_))
    · simp [M.2.2.verts_eq_univ]
    · constructor
      · rintro ⟨_, h1⟩; dsimp only at h1; split_ifs at h1 with hmem; exact M.1.mem_edgeSet.mp hmem
      · intro hM; refine ⟨M.1.adj_sub hM, ?_⟩; dsimp only; simp [M.1.mem_edgeSet.mpr hM]
  right_inv D := by
    classical
    refine MixedDimerCover.ext_mult fun e ↦ ?_
    rcases e with ⟨⟨u, v⟩, huv⟩
    dsimp only; simp only [Subgraph.mem_edgeSet]
    split_ifs with hs
    · exact hs.choose_spec.symm
    · exact ((D.mult_eq_zero_or_one ⟨s(u, v), huv⟩).resolve_right fun h1 ↦ hs ⟨huv, h1⟩).symm

/-- Definitional expansion of `SimpleGraph.perfectMatchingEquiv` on edge multiplicities. -/
theorem perfectMatchingEquiv_def (G : SimpleGraph V) [∀ v, Fintype (G.incidenceSet v)]
    (M : { M : G.Subgraph // M.IsPerfectMatching }) (e : G.edgeSet) :
    (G.perfectMatchingEquiv M).mult e =
      @ite ℕ (e.1 ∈ M.1.edgeSet) (Classical.propDecidable _) 1 0 := rfl

/-- An edge has multiplicity `1` in the `1`-dimer cover of a perfect matching `M` iff it belongs
to `M.edgeSet`. -/
@[simp, grind =]
theorem perfectMatchingEquiv_apply_mult_eq_one_iff
    (M : { M : G.Subgraph // M.IsPerfectMatching }) (e : G.edgeSet) :
    (G.perfectMatchingEquiv M).mult e = 1 ↔ (e : Sym2 V) ∈ M.1.edgeSet := by
  classical
  rw [perfectMatchingEquiv_def]; split_ifs with h <;> simp [h]

/-- An edge has multiplicity `0` in the `1`-dimer cover of a perfect matching `M` iff it does not
belong to `M.edgeSet`. -/
@[simp, grind =]
theorem perfectMatchingEquiv_apply_mult_eq_zero_iff
    (M : { M : G.Subgraph // M.IsPerfectMatching }) (e : G.edgeSet) :
    (G.perfectMatchingEquiv M).mult e = 0 ↔ (e : Sym2 V) ∉ M.1.edgeSet := by
  classical
  rw [perfectMatchingEquiv_def]; split_ifs with h <;> simp [h]

@[simp]
theorem perfectMatchingEquiv_apply_mult_of_mem
    (M : { M : G.Subgraph // M.IsPerfectMatching }) {e : G.edgeSet}
    (he : (e : Sym2 V) ∈ M.1.edgeSet) : (G.perfectMatchingEquiv M).mult e = 1 :=
  (perfectMatchingEquiv_apply_mult_eq_one_iff M e).mpr he

@[simp]
theorem perfectMatchingEquiv_apply_mult_of_notMem
    (M : { M : G.Subgraph // M.IsPerfectMatching }) {e : G.edgeSet}
    (he : (e : Sym2 V) ∉ M.1.edgeSet) : (G.perfectMatchingEquiv M).mult e = 0 :=
  (perfectMatchingEquiv_apply_mult_eq_zero_iff M e).mpr he

/-- An edge belongs to the perfect matching associated to a `1`-dimer cover `D` iff its
multiplicity in `D` is `1`. -/
@[simp, grind =]
theorem perfectMatchingEquiv_symm_apply_mem_edgeSet_iff
    (D : G.MixedDimerCover (fun _ ↦ 1)) (e : G.edgeSet) :
    (e : Sym2 V) ∈ (G.perfectMatchingEquiv.symm D).1.edgeSet ↔ D.mult e = 1 := by
  rw [← perfectMatchingEquiv_apply_mult_eq_one_iff (G.perfectMatchingEquiv.symm D) e,
    Equiv.apply_symm_apply]

/-- Two vertices are adjacent in the perfect matching associated to `D` iff they are adjacent in
`G` and the connecting edge has multiplicity `1` in `D`. -/
@[simp, grind =]
theorem perfectMatchingEquiv_symm_apply_adj_iff
    (D : G.MixedDimerCover (fun _ ↦ 1)) {u v : V} :
    (G.perfectMatchingEquiv.symm D).1.Adj u v ↔ ∃ huv : G.Adj u v, D.mult ⟨s(u, v), huv⟩ = 1 :=
  Iff.rfl

/-- `G` admits a `1`-dimer cover if and only if `G` has a perfect matching. -/
theorem nonempty_mixedDimerCover_const_one_iff_exists_isPerfectMatching :
    Nonempty (G.MixedDimerCover (fun _ ↦ 1)) ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rw [← G.perfectMatchingEquiv.nonempty_congr]
  exact ⟨fun ⟨M⟩ ↦ ⟨M.1, M.2⟩, fun ⟨M, hM⟩ ↦ ⟨⟨M, hM⟩⟩⟩

/-- `G` has no `1`-dimer cover if and only if `G` is matching-free. -/
theorem isEmpty_mixedDimerCover_const_one_iff_isMatchingFree :
    IsEmpty (G.MixedDimerCover (fun _ ↦ 1)) ↔ G.IsMatchingFree := by
  rw [← not_nonempty_iff, nonempty_mixedDimerCover_const_one_iff_exists_isPerfectMatching]
  simp [IsMatchingFree]

end PerfectMatching

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma top_finTwo_unique_edge (e : (⊤ : SimpleGraph (Fin 2)).edgeSet) : e.1 = s(0, 1) := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  have hne : a ≠ b := (⊤ : SimpleGraph (Fin 2)).ne_of_adj hab
  fin_cases a <;> fin_cases b <;> first | exact (hne rfl).elim | rfl | exact Sym2.eq_swap

private lemma sum_incidence_top_finTwo (f : (⊤ : SimpleGraph (Fin 2)).edgeSet → ℕ) (v : Fin 2) :
    ∑ e : (⊤ : SimpleGraph (Fin 2)).incidenceSet v,
      f ⟨e.1, (⊤ : SimpleGraph (Fin 2)).incidenceSet_subset v e.2⟩ = f ⟨s(0, 1), by decide⟩ := by
  classical
  let e₀ : (⊤ : SimpleGraph (Fin 2)).incidenceSet v := ⟨s(v, 1 - v), by fin_cases v <;> decide⟩
  have huniq : ∀ e : (⊤ : SimpleGraph (Fin 2)).incidenceSet v, e = e₀ := fun e ↦ by
    ext : 1
    have he01 : e.1 = s(0, 1) := top_finTwo_unique_edge ⟨e.1, e.2.1⟩
    fin_cases v <;> [exact he01; exact he01.trans Sym2.eq_swap]
  rw [Finset.sum_eq_single e₀]
  · fin_cases v <;> simp [e₀, Sym2.eq_swap]
  · exact fun _ _ hne ↦ absurd (huniq _) hne
  · exact fun hmem ↦ (hmem (Finset.mem_univ e₀)).elim

/-- `K₂` admits a mixed dimer cover for every uniform vertex weight `k : ℕ`. -/
theorem nonempty_mixedDimerCover_top_finTwo_const (k : ℕ) :
    Nonempty ((⊤ : SimpleGraph (Fin 2)).MixedDimerCover (fun _ ↦ k)) :=
  ⟨{ mult := fun _ ↦ k, sum_incidence := fun v ↦ sum_incidence_top_finTwo (fun _ ↦ k) v }⟩

/-- Any two mixed dimer covers of `K₂` with the same vertex weight function are equal. -/
theorem subsingleton_mixedDimerCover_top_finTwo (d : Fin 2 → ℕ) :
    Subsingleton ((⊤ : SimpleGraph (Fin 2)).MixedDimerCover d) := by
  refine ⟨fun D₁ D₂ ↦ MixedDimerCover.ext_mult fun e ↦ ?_⟩
  have h1 := D₁.sum_incidence_eq 0; have h2 := D₂.sum_incidence_eq 0
  rw [sum_incidence_top_finTwo D₁.mult 0] at h1; rw [sum_incidence_top_finTwo D₂.mult 0] at h2
  rw [(Subtype.ext (top_finTwo_unique_edge e) : e = ⟨s(0, 1), by decide⟩), h1, h2]

/-- For any uniform weight `k : ℕ`, the complete graph `K₂` has a unique mixed dimer cover,
assigning multiplicity `k` to its unique edge. -/
@[instance_reducible]
noncomputable def uniqueMixedDimerCoverTopFinTwo (k : ℕ) :
    Unique ((⊤ : SimpleGraph (Fin 2)).MixedDimerCover (fun _ ↦ k)) where
  default := Classical.choice (nonempty_mixedDimerCover_top_finTwo_const k)
  uniq a := @Subsingleton.elim _ (subsingleton_mixedDimerCover_top_finTwo (fun _ ↦ k)) a _

/-- Negative witness on `K₂`: any unequal weight pair `d 0 ≠ d 1` admits no mixed dimer cover. -/
theorem isEmpty_mixedDimerCover_top_finTwo_of_ne {d : Fin 2 → ℕ} (h : d 0 ≠ d 1) :
    IsEmpty ((⊤ : SimpleGraph (Fin 2)).MixedDimerCover d) := by
  refine ⟨fun D ↦ h ?_⟩
  have h0 := D.sum_incidence_eq 0; have h1 := D.sum_incidence_eq 1
  rw [sum_incidence_top_finTwo D.mult 0] at h0; rw [sum_incidence_top_finTwo D.mult 1] at h1
  exact h0.symm.trans h1

private lemma cycleGraph_four_adj_sub_one (v : Fin 4) : (cycleGraph 4).Adj v (v - 1) :=
  (cycleGraph_adj.mpr (Or.inl (by simp)))

private lemma cycleGraph_four_adj_add_one (v : Fin 4) : (cycleGraph 4).Adj v (v + 1) :=
  (cycleGraph_adj.mpr (Or.inr (by simp)))

private lemma sum_incidence_cycleGraph_four (f : (cycleGraph 4).edgeSet → ℕ) (v : Fin 4) :
    ∑ e : (cycleGraph 4).incidenceSet v,
      f ⟨e.1, (cycleGraph 4).incidenceSet_subset v e.2⟩ =
      f ⟨s(v, v - 1), cycleGraph_four_adj_sub_one v⟩ +
        f ⟨s(v, v + 1), cycleGraph_four_adj_add_one v⟩ := by
  classical
  let e₁ : (cycleGraph 4).incidenceSet v :=
    ⟨s(v, v - 1), (cycleGraph 4).mk'_mem_incidenceSet_left_iff.mpr (cycleGraph_four_adj_sub_one v)⟩
  let e₂ : (cycleGraph 4).incidenceSet v :=
    ⟨s(v, v + 1), (cycleGraph 4).mk'_mem_incidenceSet_left_iff.mpr (cycleGraph_four_adj_add_one v)⟩
  have heq_univ : (Finset.univ : Finset ((cycleGraph 4).incidenceSet v)) = {e₁, e₂} := by
    ext ⟨⟨a, b⟩, ⟨hab, hv⟩⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hnb : ∀ x : Fin 4, (cycleGraph 4).Adj v x → x = v - 1 ∨ x = v + 1 := fun x hx ↦ by
      rw [← mem_neighborSet, cycleGraph_neighborSet] at hx; exact hx
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rcases hnb b hab with rfl | rfl <;> [left; right] <;> rfl
    · rcases hnb a hab.symm with rfl | rfl <;> [left; right] <;> exact Subtype.ext Sym2.eq_swap
  have hne_e : e₁ ≠ e₂ := fun h ↦ by
    have hne_pair : v - 1 ≠ v + 1 := by fin_cases v <;> decide
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hne_pair h'
    · exact (cycleGraph_four_adj_add_one v).ne h'
  rw [heq_univ, Finset.sum_pair hne_e]

/-- Multiplicity witness on `C₄`: `cycleGraph 4` has at least two distinct `1`-dimer covers. -/
theorem nontrivial_mixedDimerCover_cycleGraph_four_one :
    Nontrivial ((cycleGraph 4).MixedDimerCover (fun _ ↦ 1)) := by
  classical
  let f₁ : (cycleGraph 4).edgeSet → ℕ := fun e ↦ if e.1 = s(0, 1) ∨ e.1 = s(2, 3) then 1 else 0
  let f₂ : (cycleGraph 4).edgeSet → ℕ := fun e ↦ if e.1 = s(1, 2) ∨ e.1 = s(3, 0) then 1 else 0
  let D₁ : (cycleGraph 4).MixedDimerCover (fun _ ↦ 1) :=
    ⟨f₁, fun v ↦ (sum_incidence_cycleGraph_four f₁ v).trans (by fin_cases v <;> decide)⟩
  let D₂ : (cycleGraph 4).MixedDimerCover (fun _ ↦ 1) :=
    ⟨f₂, fun v ↦ (sum_incidence_cycleGraph_four f₂ v).trans (by fin_cases v <;> decide)⟩
  refine ⟨⟨D₁, D₂, fun h ↦ ?_⟩⟩
  have heq : D₁.mult ⟨s(0, 1), by decide⟩ = D₂.mult ⟨s(0, 1), by decide⟩ :=
    congrArg (fun D : (cycleGraph 4).MixedDimerCover (fun _ ↦ 1) ↦ D.mult ⟨s(0, 1), by decide⟩) h
  simp [D₁, D₂, f₁, f₂] at heq

/-- Positive witness on `C₄`: `cycleGraph 4` admits a `1`-dimer cover (perfect matching). -/
theorem nonempty_mixedDimerCover_cycleGraph_four_one :
    Nonempty ((cycleGraph 4).MixedDimerCover (fun _ ↦ 1)) :=
  let _ := nontrivial_mixedDimerCover_cycleGraph_four_one
  inferInstance

/-- Heterogeneous mixed-weight witness on `C₄`: `cycleGraph 4` admits a mixed dimer cover for the
non-uniform weight vector `![2, 1, 0, 1]`. -/
theorem nonempty_mixedDimerCover_cycleGraph_four_mixed :
    Nonempty ((cycleGraph 4).MixedDimerCover ![2, 1, 0, 1]) := by
  classical
  let f : (cycleGraph 4).edgeSet → ℕ := fun e ↦ if e.1 = s(0, 1) ∨ e.1 = s(0, 3) then 1 else 0
  exact ⟨⟨f, fun v ↦ (sum_incidence_cycleGraph_four f v).trans (by fin_cases v <;> decide)⟩⟩

/-- Negative witness on `K₃`: the complete graph on `3` vertices admits no `1`-dimer cover. -/
theorem isEmpty_mixedDimerCover_top_finThree_one :
    IsEmpty ((⊤ : SimpleGraph (Fin 3)).MixedDimerCover (fun _ ↦ 1)) :=
  MixedDimerCover.isEmpty_of_odd_sum_weight (by decide)

/-- Positive witness on `K₃`: assigning multiplicity `1` to every edge yields a mixed dimer cover
for constant vertex weight `2`. -/
theorem nonempty_mixedDimerCover_top_finThree_two :
    Nonempty ((⊤ : SimpleGraph (Fin 3)).MixedDimerCover (fun _ ↦ 2)) := by
  refine ⟨{
    mult := fun _ ↦ 1
    sum_incidence := fun v ↦ by
      classical
      have h1 := (Fintype.sum_equiv ((⊤ : SimpleGraph (Fin 3)).incidenceSetEquivNeighborSet v).symm
        (fun _ ↦ (1 : ℕ)) (fun _ ↦ (1 : ℕ)) fun _ ↦ rfl).symm
      rw [h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        card_neighborSet_eq_degree, complete_graph_degree]
      rfl }⟩

end Witnesses

end SimpleGraph
