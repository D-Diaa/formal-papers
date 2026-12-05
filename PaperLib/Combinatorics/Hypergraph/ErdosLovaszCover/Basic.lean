/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import PaperLib.Combinatorics.Hypergraph.Uniform.GreedyTransversal
public import Mathlib.Combinatorics.SetFamily.Intersecting

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Erdős–Lovász Cover-Number Problem for Intersecting Uniform Hypergraphs

This module develops the foundational theory of the Erdős–Lovász cover-number extremal function
`n(r)` (`erdosLovaszCoverNum r`), defined as the minimum number of hyperedges of a finite
`r`-uniform intersecting hypergraph `H` whose vertex-cover (transversal) number equals `r`,
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Combinatorics.Hypergraph.IsErdosLovaszExtremal`: predicate that `H` has finite vertex
  set `V(H)`, is `r`-uniform, has intersecting edge set `E(H)`, and satisfies
  `H.vertexCoverNum = (r : ℕ∞)`.
- `PaperLib.Combinatorics.Hypergraph.erdosLovaszRealizedSizes`: set `S_r` of realized hyperedge
  counts `H.size` of `r`-uniform intersecting hypergraphs on `Fin n` with `τ(H) = r`.
- `PaperLib.Combinatorics.Hypergraph.erdosLovaszCoverNum`: the Erdős–Lovász extremal function
  `n(r) = sInf (erdosLovaszRealizedSizes r)`.
- `PaperLib.Combinatorics.Hypergraph.singleEdgeFinOne`,
  `PaperLib.Combinatorics.Hypergraph.triangleHypergraph`,
  `PaperLib.Combinatorics.Hypergraph.fanoPlaneHypergraph`,
  `PaperLib.Combinatorics.Hypergraph.completeIntersectingHypergraph`: explicit extremal witnesses
  for `r = 1`, `r = 2` (`K_3`), `r = 3` (the Fano plane `PG(2, 2)`), and `K_{2r - 1}^{(r)}` for
  `1 ≤ r`.

## Main results

- `PaperLib.Combinatorics.Hypergraph.iso_erdosLovaszInvariants`,
  `PaperLib.Combinatorics.Hypergraph.mem_erdosLovaszRealizedSizes_iff_exists`,
  `PaperLib.Combinatorics.Hypergraph.exists_isErdosLovaszExtremal_iff_uniformHypergraph`:
  isomorphism transport of hypergraph invariants, universe-polymorphic characterization of
  `erdosLovaszRealizedSizes r`, and equivalence with `Combinatorics.UniformHypergraph` for `1 ≤ r`.
- `PaperLib.Combinatorics.Hypergraph.vertexCoverNum_eq_iff_nonempty_and_not_isVertexCover`,
  `PaperLib.Combinatorics.Hypergraph.vertexCoverNum_eq_iff_nonempty_and_not_isVertexCover_finite`,
  `PaperLib.Combinatorics.Hypergraph.three_le_size_of_two_le`: structural bounds on `τ(H)` and
  edge-count lower bound `3 ≤ H.size` for `2 ≤ r`.
- `PaperLib.Combinatorics.Hypergraph.erdosLovaszCoverNum_zero`,
  `PaperLib.Combinatorics.Hypergraph.erdosLovaszCoverNum_one`,
  `PaperLib.Combinatorics.Hypergraph.erdosLovaszCoverNum_two`,
  `PaperLib.Combinatorics.Hypergraph.three_le_erdosLovaszCoverNum_three_le_seven`: exact values for
  `r = 0, 1, 2` and explicit Fano-plane bounds `3 ≤ n(3) ≤ 7`.
- `PaperLib.Combinatorics.Hypergraph.completeIntersectingHypergraph_isErdosLovaszExtremal`,
  `PaperLib.Combinatorics.Hypergraph.erdosLovaszCoverNum_mem_erdosLovaszRealizedSizes`,
  `PaperLib.Combinatorics.Hypergraph.erdosLovaszCoverNum_le_choose`,
  `PaperLib.Combinatorics.Hypergraph.exists_erdosLovaszCoverNum_le_mul_of_eventually`: attainment
  of `n(r)`, the `C(2r - 1, r)` upper bound, and the finite-prefix reduction lemma.

## References

- P. Erdős and L. Lovász, *Problems and results on 3-chromatic hypergraphs and some related
  questions*, in *Infinite and Finite Sets* (Keszthely, 1973), Colloq. Math. Soc. János Bolyai
  **10**, North-Holland, Amsterdam, 1975, pp. 609–627.
- C. Berge, *Hypergraphs: Combinatorics of Finite Sets*, North-Holland Mathematical Library,
  North-Holland, 1989, `doi:10.1016/s0924-6509(08)x7007-2`.
- Z. Füredi, *Matchings and covers in hypergraphs*, Graphs and Combinatorics **4** (1988),
  pp. 115–206, `doi:10.1007/bf01864160`.
- S. Jukna, *Extremal Combinatorics*, Springer, Berlin, 2011, `doi:10.1007/978-3-642-17364-6`.
-/

universe u v

public section

open Hypergraph
open scoped Finset

namespace PaperLib.Combinatorics.Hypergraph

section Definitions

/-- A hypergraph `H : Hypergraph V` satisfies the *Erdős–Lovász cover-number property at
uniformity `r`* if `V(H)` is finite, `H` is `r`-uniform, `E(H)` is intersecting, and
`H.vertexCoverNum = (r : ℕ∞)`. -/
@[expose] def IsErdosLovaszExtremal {V : Type*} (H : Hypergraph V) (r : ℕ) : Prop :=
  V(H).Finite ∧ H.IsUniform r ∧ E(H).Intersecting ∧ H.vertexCoverNum = (r : ℕ∞)

/-- Characterization of `IsErdosLovaszExtremal H r`. -/
theorem isErdosLovaszExtremal_iff {V : Type*} {H : Hypergraph V} {r : ℕ} :
    IsErdosLovaszExtremal H r ↔
      V(H).Finite ∧ H.IsUniform r ∧ E(H).Intersecting ∧ H.vertexCoverNum = (r : ℕ∞) :=
  Iff.rfl

/-- The set `S_r` of realized hyperedge counts `H.size` of `r`-uniform intersecting hypergraphs
`H : Hypergraph (Fin n)` with `H.vertexCoverNum = (r : ℕ∞)`. -/
@[expose] def erdosLovaszRealizedSizes (r : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)),
    H.IsUniform r ∧ E(H).Intersecting ∧ H.vertexCoverNum = (r : ℕ∞) ∧ H.size = m}

/-- Membership characterization for `erdosLovaszRealizedSizes r`. -/
theorem mem_erdosLovaszRealizedSizes_iff {r m : ℕ} :
    m ∈ erdosLovaszRealizedSizes r ↔
      ∃ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsUniform r ∧ E(H).Intersecting ∧ H.vertexCoverNum = (r : ℕ∞) ∧ H.size = m :=
  Iff.rfl

/-- The *Erdős–Lovász cover-number extremal function* `n(r)`: the minimum hyperedge count
`sInf (erdosLovaszRealizedSizes r)` of a finite `r`-uniform intersecting hypergraph with
vertex-cover number `r`. -/
@[expose] noncomputable def erdosLovaszCoverNum (r : ℕ) : ℕ :=
  sInf (erdosLovaszRealizedSizes r)

/-- Any realized edge count `m ∈ erdosLovaszRealizedSizes r` bounds `erdosLovaszCoverNum r` from
above. -/
theorem erdosLovaszCoverNum_le {r m : ℕ} (hm : m ∈ erdosLovaszRealizedSizes r) :
    erdosLovaszCoverNum r ≤ m :=
  Nat.sInf_le hm

end Definitions

section IsomorphismTransport

private lemma iso_intersecting_imp {V : Type u} {W : Type v} {G : Hypergraph V}
    {H : Hypergraph W} (φ : G.Iso H) (hG : E(G).Intersecting) : E(H).Intersecting := by
  intro f₁ hf₁ f₂ hf₂ hdisj
  obtain ⟨v, hv₁, hv₂⟩ :=
    hG.exists_mem_set (φ.symm_mapSet_mem_edgeSet hf₁) (φ.symm_mapSet_mem_edgeSet hf₂)
  obtain ⟨_, hvf₁⟩ := φ.symm.mem_mapSet_iff.mp hv₁
  obtain ⟨_, hvf₂⟩ := φ.symm.mem_mapSet_iff.mp hv₂
  exact Set.disjoint_left.mp hdisj hvf₁ hvf₂

/-- Hypergraph isomorphisms preserve and reflect finiteness of vertex sets. -/
theorem iso_finite_vertexSet_iff {V : Type u} {W : Type v} {G : Hypergraph V}
    {H : Hypergraph W} (φ : G.Iso H) : V(G).Finite ↔ V(H).Finite := by
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact Equiv.finite_iff φ.toEquiv

/-- Hypergraph isomorphisms preserve and reflect the intersecting property of edge sets. -/
theorem iso_intersecting_iff {V : Type u} {W : Type v} {G : Hypergraph V}
    {H : Hypergraph W} (φ : G.Iso H) : E(G).Intersecting ↔ E(H).Intersecting :=
  ⟨iso_intersecting_imp φ, iso_intersecting_imp φ.symm⟩

/-- **Isomorphism transport of Erdős–Lovász cover-number invariants**: a hypergraph isomorphism
`φ : G.Iso H` preserves and reflects vertex finiteness, `r`-uniformity, the intersecting
property, `vertexCoverNum`, and `size`. -/
theorem iso_erdosLovaszInvariants {V : Type u} {W : Type v} {G : Hypergraph V}
    {H : Hypergraph W} (φ : G.Iso H) (r : ℕ) :
    (V(G).Finite ↔ V(H).Finite) ∧
      (G.IsUniform r ↔ H.IsUniform r) ∧
      (E(G).Intersecting ↔ E(H).Intersecting) ∧
      G.vertexCoverNum = H.vertexCoverNum ∧
      G.size = H.size :=
  ⟨iso_finite_vertexSet_iff φ, φ.isUniform_iff, iso_intersecting_iff φ,
    φ.vertexCoverNum_eq, φ.size_eq⟩

/-- Hypergraph isomorphisms preserve and reflect `IsErdosLovaszExtremal · r`. -/
theorem isErdosLovaszExtremal_iff_of_iso {V : Type u} {W : Type v} {G : Hypergraph V}
    {H : Hypergraph W} (φ : G.Iso H) {r : ℕ} :
    IsErdosLovaszExtremal G r ↔ IsErdosLovaszExtremal H r := by
  obtain ⟨hfin, hunif, hinter, hcov, -⟩ := iso_erdosLovaszInvariants φ r
  simp only [isErdosLovaszExtremal_iff, hfin, hunif, hinter, hcov]

private def isoULift {n : ℕ} (H : Hypergraph (Fin n)) : H.Iso (H.image ULift.up.{u}) where
  toEquiv :=
    { toFun := fun x ↦ ⟨ULift.up x.val, Set.mem_image_of_mem ULift.up x.property⟩
      invFun := fun y ↦ ⟨y.val.down, by
        obtain ⟨x, hx, hxy⟩ := y.property
        exact (congrArg ULift.down hxy) ▸ hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_edgeSet' := by
    ext f
    simp only [Set.mem_image, Hypergraph.image_edgeSet]
    have himg : ∀ e ∈ E(H), Hypergraph.mapSet
        ({ toFun := fun x : V(H) ↦ ⟨ULift.up x.val, Set.mem_image_of_mem ULift.up x.property⟩
           invFun := fun y ↦ ⟨y.val.down, by
             obtain ⟨x, hx, hxy⟩ := y.property
             exact (congrArg ULift.down hxy) ▸ hx⟩
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
          V(H) ≃ V(H.image ULift.up.{u})) e = ULift.up '' e := fun e he ↦ by
      ext y
      simp only [Hypergraph.mem_mapSet_iff, Set.mem_image, Equiv.coe_fn_mk, Subtype.exists]
      exact ⟨fun ⟨x, _, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx, hx, hxy⟩⟩
    exact ⟨fun ⟨e, he, hf⟩ ↦ ⟨e, he, (himg e he).symm.trans hf⟩,
      fun ⟨e, he, hf⟩ ↦ ⟨e, he, (himg e he).trans hf⟩⟩

/-- **Universe-polymorphic characterization of `erdosLovaszRealizedSizes r`**: for every universe
`u` and `m : ℕ`, `m ∈ erdosLovaszRealizedSizes r` holds if and only if there exist `V : Type u`
and `H : Hypergraph V` satisfying `IsErdosLovaszExtremal H r` and `H.size = m`. -/
theorem mem_erdosLovaszRealizedSizes_iff_exists {r m : ℕ} :
    m ∈ erdosLovaszRealizedSizes r ↔
      ∃ (V : Type u) (H : Hypergraph V), IsErdosLovaszExtremal H r ∧ H.size = m := by
  constructor
  · rintro ⟨n, H, hunif, hinter, hcov, hsize⟩
    let φ := isoULift.{u} H
    refine ⟨ULift.{u} (Fin n), H.image ULift.up.{u}, ?_, ?_⟩
    · exact (isErdosLovaszExtremal_iff_of_iso φ).mp ⟨Set.toFinite _, hunif, hinter, hcov⟩
    · exact φ.size_eq.symm.trans hsize
  · rintro ⟨V, H, ⟨hV, hunif, hinter, hcov⟩, hsize⟩
    let _ : Finite V(H) := hV.to_subtype
    let ψ : V(H) ≃ Fin V(H).ncard := by
      have hcard : Nat.card V(H) = V(H).ncard := Nat.card_coe_set_eq V(H)
      exact (Finite.equivFin V(H)).trans (Fin.castOrderIso hcard).toEquiv
    let φ := H.transportToUnivIso ψ
    refine ⟨V(H).ncard, H.transportToUniv ψ, ?_, ?_, ?_, ?_⟩
    · exact φ.isUniform_iff.mp hunif
    · exact (iso_intersecting_iff φ).mp hinter
    · rw [← φ.vertexCoverNum_eq, hcov]
    · exact φ.size_eq.symm.trans hsize

private lemma uniformHypergraph_intersecting_iff_toHypergraph {W : Type u} {r : ℕ}
    [DecidableEq W] (H' : Combinatorics.UniformHypergraph W r) :
    H'.edges.Intersecting ↔ E(H'.toHypergraph).Intersecting := by
  constructor
  · intro hinter s₁ hs₁ s₂ hs₂ hdisj
    rw [Combinatorics.UniformHypergraph.toHypergraph_def] at hs₁ hs₂
    rcases hs₁ with ⟨e₁, he₁, rfl⟩
    rcases hs₂ with ⟨e₂, he₂, rfl⟩
    refine hinter he₁ he₂ (Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_)
    exact Set.disjoint_left.mp hdisj hw₁ hw₂
  · intro hinter e₁ he₁ e₂ he₂ hdisj
    have h₁ : (e₁ : Set W) ∈ E(H'.toHypergraph) :=
      (Combinatorics.UniformHypergraph.coe_mem_toHypergraph_edgeSet H').mpr he₁
    have h₂ : (e₂ : Set W) ∈ E(H'.toHypergraph) :=
      (Combinatorics.UniformHypergraph.coe_mem_toHypergraph_edgeSet H').mpr he₂
    refine hinter h₁ h₂ (Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_)
    exact Finset.disjoint_left.mp hdisj hw₁ hw₂

private lemma uniformHypergraph_toHypergraph_isUniform {W : Type u} {r : ℕ}
    (H' : Combinatorics.UniformHypergraph W r) :
    H'.toHypergraph.IsUniform r := by
  intro s hs
  rw [Combinatorics.UniformHypergraph.toHypergraph_def] at hs
  rcases hs with ⟨e, he, rfl⟩
  exact ⟨e.finite_toSet, by rw [Set.ncard_coe_finset, H'.edge_card he]⟩

private lemma uniformHypergraph_toHypergraph_size {W : Type u} {r : ℕ}
    (H' : Combinatorics.UniformHypergraph W r) :
    H'.toHypergraph.size = H'.edges.ncard := by
  rw [Hypergraph.size_def, Combinatorics.UniformHypergraph.toHypergraph_def]
  exact Set.ncard_image_of_injective H'.edges Finset.coe_injective

private lemma mem_toHypergraph_edgeSet_iff {W : Type u} {r : ℕ}
    (H' : Combinatorics.UniformHypergraph W r) {s : Set W} :
    s ∈ E(H'.toHypergraph) ↔ ∃ e ∈ H'.edges, (e : Set W) = s := by
  rw [Combinatorics.UniformHypergraph.toHypergraph_def]
  rfl

private def uniformPullbackIso {V : Type u} {r : ℕ} {H : Hypergraph V} (hV : V(H).Finite)
    (H' : Combinatorics.UniformHypergraph V(H) r)
    (hEdges : H'.edges = {e : Finset V(H) | Subtype.val '' (e : Set V(H)) ∈ E(H)}) :
    H'.toHypergraph.Iso H where
  toEquiv :=
    { toFun := fun x ↦ x.val
      invFun := fun x ↦
        ⟨x, by rw [Combinatorics.UniformHypergraph.toHypergraph_vertexSet]; exact Set.mem_univ _⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  map_edgeSet' := by
    have _ : Finite V(H) := hV.to_subtype
    have himg_map : ∀ (e : Finset V(H)),
        Hypergraph.mapSet
          ({ toFun := fun x : V(H'.toHypergraph) ↦ x.val
             invFun := fun x ↦ ⟨x, by
               rw [Combinatorics.UniformHypergraph.toHypergraph_vertexSet]; exact Set.mem_univ _⟩
             left_inv := fun _ ↦ Subtype.ext rfl
             right_inv := fun _ ↦ Subtype.ext rfl } : V(H'.toHypergraph) ≃ V(H))
          (e : Set V(H)) = Subtype.val '' (e : Set V(H)) := fun e ↦ by
      ext v
      simp only [Hypergraph.mem_mapSet_iff, Set.mem_image, Equiv.coe_fn_mk, Finset.mem_coe]
      constructor
      · rintro ⟨x, hx_mem, hxv⟩
        exact ⟨x.val, hx_mem, hxv⟩
      · rintro ⟨x, hx_mem, hxv⟩
        refine ⟨⟨x, ?_⟩, hx_mem, hxv⟩
        rw [Combinatorics.UniformHypergraph.toHypergraph_vertexSet]
        exact Set.mem_univ _
    ext s
    simp only [Set.mem_image, mem_toHypergraph_edgeSet_iff]
    constructor
    · rintro ⟨_, ⟨e, heH, rfl⟩, rfl⟩
      rw [himg_map e]
      rw [hEdges] at heH
      exact heH
    · intro hs
      have hs_fin : (Subtype.val ⁻¹' s : Set V(H)).Finite := Set.toFinite _
      let e : Finset V(H) := hs_fin.toFinset
      have he_coe : (e : Set V(H)) = Subtype.val ⁻¹' s := hs_fin.coe_toFinset
      have himg : Subtype.val '' (e : Set V(H)) = s := by
        rw [he_coe, Subtype.image_preimage_coe,
          Set.inter_eq_right.mpr (H.subset_vertexSet_of_mem_edgeSet hs)]
      have he_mem : e ∈ H'.edges := by
        rw [hEdges, Set.mem_ofPred_eq, himg]
        exact hs
      exact ⟨(e : Set V(H)), ⟨e, he_mem, rfl⟩, (himg_map e).trans himg⟩

/-- **Uniform-hypergraph equivalence (`1 ≤ r`)**: realizing `IsErdosLovaszExtremal H r` with
`H.size = m` on a type `V : Type u` is equivalent to realizing a finite type `W : Type u` and an
`r`-uniform hypergraph `H' : Combinatorics.UniformHypergraph W r` with `H'.edges.Intersecting`,
`H'.transversalNumber = r`, and `H'.edges.ncard = m`. -/
theorem exists_isErdosLovaszExtremal_iff_uniformHypergraph {r m : ℕ} (hr : 1 ≤ r) :
    (∃ (V : Type u) (H : Hypergraph V), IsErdosLovaszExtremal H r ∧ H.size = m) ↔
      ∃ (W : Type u) (_ : Finite W) (_ : DecidableEq W)
          (H' : Combinatorics.UniformHypergraph W r),
        H'.edges.Intersecting ∧ H'.transversalNumber = r ∧ H'.edges.ncard = m := by
  constructor
  · rintro ⟨V, H, ⟨hV, hunif, hinter, hcov⟩, hsize⟩
    classical
    have _ : Finite V(H) := hV.to_subtype
    let H' : Combinatorics.UniformHypergraph V(H) r :=
      { edges := {e : Finset V(H) | Subtype.val '' (e : Set V(H)) ∈ E(H)}
        edge_card := fun e he ↦ by
          have hecard : (Subtype.val '' (e : Set V(H))).ncard = r := hunif.ncard_eq he
          rwa [Set.ncard_image_of_injective _ Subtype.val_injective,
            Set.ncard_coe_finset] at hecard }
    let φ : H'.toHypergraph.Iso H := uniformPullbackIso hV H' rfl
    refine ⟨V(H), hV.to_subtype, inferInstance, H', ?_, ?_, ?_⟩
    · exact (uniformHypergraph_intersecting_iff_toHypergraph H').mpr
        ((iso_intersecting_iff φ).mpr hinter)
    · have hcov' : H'.toHypergraph.vertexCoverNum = (r : ℕ∞) := by
        rw [φ.vertexCoverNum_eq, hcov]
      rw [PaperLib.UniformHypergraph.toHypergraph_vertexCoverNum H' hr] at hcov'
      exact Nat.cast_injective hcov'
    · rw [← uniformHypergraph_toHypergraph_size H', φ.size_eq, hsize]
  · rintro ⟨W, _, _, H', hinter, htau, hcard⟩
    have hVfin : V(H'.toHypergraph).Finite := by
      rw [Combinatorics.UniformHypergraph.toHypergraph_vertexSet]
      exact Set.finite_univ
    refine ⟨W, H'.toHypergraph, ⟨hVfin, uniformHypergraph_toHypergraph_isUniform H',
      (uniformHypergraph_intersecting_iff_toHypergraph H').mp hinter, ?_⟩, ?_⟩
    · rw [PaperLib.UniformHypergraph.toHypergraph_vertexCoverNum H' hr, htau]
    · rw [uniformHypergraph_toHypergraph_size H', hcard]

end IsomorphismTransport

section BasicBounds

/-- A hypergraph with no hyperedges has extended vertex-cover number `0`. -/
theorem vertexCoverNum_eq_zero_of_edgeSet_eq_empty {V : Type*} {H : Hypergraph V}
    (hE : E(H) = ∅) : H.vertexCoverNum = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have hcov : H.IsVertexCover ∅ := fun e he ↦ False.elim (by rw [hE] at he; exact he)
  simpa using hcov.vertexCoverNum_le_encard

/-- In an `r`-uniform intersecting hypergraph, every hyperedge `e ∈ E(H)` is a vertex cover of
cardinality `r`. -/
theorem isVertexCover_and_ncard_eq_of_mem_edgeSet {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hunif : H.IsUniform r) (hinter : E(H).Intersecting) {e : Set V} (he : e ∈ E(H)) :
    H.IsVertexCover e ∧ e.ncard = r := by
  refine ⟨fun f hf ↦ ?_, hunif.ncard_eq he⟩
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot
  exact hinter hf he hnot

/-- Every nonempty `r`-uniform intersecting hypergraph satisfies `H.vertexCoverNum ≤ (r : ℕ∞)`. -/
theorem vertexCoverNum_le_of_isUniform_intersecting {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hunif : H.IsUniform r) (hinter : E(H).Intersecting) (hne : E(H).Nonempty) :
    H.vertexCoverNum ≤ (r : ℕ∞) := by
  obtain ⟨e, he⟩ := hne
  have hvc := (isVertexCover_and_ncard_eq_of_mem_edgeSet hunif hinter he).left
  calc
    H.vertexCoverNum ≤ e.encard := hvc.vertexCoverNum_le_encard
    _ = (e.ncard : ℕ∞) := (hunif.finite_of_mem he).encard_eq_coe
    _ = (r : ℕ∞) := by rw [hunif.ncard_eq he]

/-- Characterization of `H.vertexCoverNum = (r : ℕ∞)` for an `r`-uniform intersecting hypergraph
with `1 ≤ r`: `E(H)` is nonempty and no subset `T : Set V` with `T.encard < r` is a vertex cover. -/
theorem vertexCoverNum_eq_iff_nonempty_and_not_isVertexCover {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 1 ≤ r) (hunif : H.IsUniform r) (hinter : E(H).Intersecting) :
    H.vertexCoverNum = (r : ℕ∞) ↔
      E(H).Nonempty ∧ ∀ T : Set V, T.encard < (r : ℕ∞) → ¬ H.IsVertexCover T := by
  constructor
  · intro hτ
    have hne : E(H).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [vertexCoverNum_eq_zero_of_edgeSet_eq_empty hempty] at hτ
      have hpos : (0 : ℕ∞) < (r : ℕ∞) := Nat.cast_pos.mpr (by omega)
      exact ne_of_lt hpos hτ
    refine ⟨hne, fun T hTcard hTvc ↦ ?_⟩
    have hle : H.vertexCoverNum ≤ T.encard := hTvc.vertexCoverNum_le_encard
    rw [hτ] at hle
    exact (not_le_of_gt hTcard) hle
  · rintro ⟨hne, hno⟩
    refine le_antisymm (vertexCoverNum_le_of_isUniform_intersecting hunif hinter hne) ?_
    rw [Hypergraph.vertexCoverNum_def]
    refine le_sInf ?_
    rintro _ ⟨T, hTvc, rfl⟩
    by_contra hlt
    exact hno T (lt_of_not_ge hlt) hTvc

private lemma exists_superset_ncard_eq {V : Type*} {S A : Set V} (hA : A.Finite)
    (hSA : S ⊆ A) {k : ℕ} (hklo : S.ncard ≤ k) (hkhi : k ≤ A.ncard) :
    ∃ T ⊆ A, S ⊆ T ∧ T.Finite ∧ T.ncard = k := by
  classical
  have hSfin : S.Finite := hA.subset hSA
  have hA_eq : A.ncard = hA.toFinset.card := by
    rw [Set.ncard_def, hA.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
  have hS_eq : S.ncard = hSfin.toFinset.card := by
    rw [Set.ncard_def, hSfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
  have hsub : hSfin.toFinset ⊆ hA.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact hSA hx
  have hdiff_card : k - S.ncard ≤ (hA.toFinset \ hSfin.toFinset).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hdiff_card
  refine ⟨(hSfin.toFinset ∪ D : Finset V), ?_, ?_, Finset.finite_toSet _, ?_⟩
  · intro x hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset] at hx
    rcases hx with hxS | hxD
    · exact hSA hxS
    · exact hA.mem_toFinset.mp (Finset.sdiff_subset (hDsub hxD))
  · intro x hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]
    exact Or.inl hx
  · have hdisj : Disjoint hSfin.toFinset D :=
      Finset.disjoint_of_subset_right hDsub disjoint_sdiff_self_right
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hDcard]
    omega

/-- Finite-vertex-set criterion for `H.vertexCoverNum = (r : ℕ∞)` when `1 ≤ r`: `E(H)` is
nonempty and no subset `T ⊆ V(H)` of cardinality `r - 1` is a vertex cover. -/
theorem vertexCoverNum_eq_iff_nonempty_and_not_isVertexCover_finite {V : Type*}
    {H : Hypergraph V} {r : ℕ} (hr : 1 ≤ r) (hV : V(H).Finite) (hunif : H.IsUniform r)
    (hinter : E(H).Intersecting) :
    H.vertexCoverNum = (r : ℕ∞) ↔
      E(H).Nonempty ∧ ∀ T ⊆ V(H), T.Finite ∧ T.ncard = r - 1 → ¬ H.IsVertexCover T := by
  rw [vertexCoverNum_eq_iff_nonempty_and_not_isVertexCover hr hunif hinter]
  refine and_congr_right fun hne ↦ ⟨fun hno T _ ⟨hTfin, hTcard⟩ ↦ ?_, fun hno T hTcard hTvc ↦ ?_⟩
  · refine hno T ?_
    have hT_coe : (T.ncard : ℕ∞) = T.encard := hTfin.encard_eq_coe.symm
    rw [← hT_coe, hTcard]
    exact Nat.cast_lt.mpr (by omega)
  · have hTV : T ∩ V(H) ⊆ V(H) := Set.inter_subset_right
    have hTVcard : (T ∩ V(H)).encard < (r : ℕ∞) :=
      lt_of_le_of_lt (Set.encard_le_encard Set.inter_subset_left) hTcard
    have hTVfin : (T ∩ V(H)).Finite := hV.subset hTV
    have hTVlt : (T ∩ V(H)).ncard < r := by
      have h_coe : ((T ∩ V(H)).ncard : ℕ∞) = (T ∩ V(H)).encard := hTVfin.encard_eq_coe.symm
      rw [← h_coe, Nat.cast_lt] at hTVcard
      exact hTVcard
    have hTVncard : (T ∩ V(H)).ncard ≤ r - 1 := Nat.le_pred_of_lt hTVlt
    obtain ⟨e, he⟩ := hne
    have hleV : r - 1 ≤ V(H).ncard := by
      calc
        r - 1 ≤ r := Nat.sub_le r 1
        _ = e.ncard := (hunif.ncard_eq he).symm
        _ ≤ V(H).ncard := Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he) hV
    obtain ⟨T', hT'V, hsub, hT'fin, hT'card⟩ :=
      exists_superset_ncard_eq hV hTV hTVncard hleV
    exact hno T' hT'V ⟨hT'fin, hT'card⟩ (hTvc.inter_vertexSet.mono hsub)

/-- If `2 ≤ r` and `H` is `r`-uniform, intersecting, with `H.vertexCoverNum = (r : ℕ∞)`, then
`E(H)` cannot have extended cardinality `0`, `1`, or `2` (and `(3 : ℕ∞) ≤ E(H).encard`). -/
theorem encard_edgeSet_ne_zero_one_two {V : Type*} {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hunif : H.IsUniform r) (hinter : E(H).Intersecting) (hτ : H.vertexCoverNum = (r : ℕ∞)) :
    E(H).encard ≠ 0 ∧ E(H).encard ≠ 1 ∧ E(H).encard ≠ 2 ∧ (3 : ℕ∞) ≤ E(H).encard := by
  have hcrit := (vertexCoverNum_eq_iff_nonempty_and_not_isVertexCover (by omega) hunif hinter).mp hτ
  have hne0 : E(H).encard ≠ 0 := by
    intro h0
    rw [Set.encard_eq_zero] at h0
    exact Set.not_nonempty_empty (h0 ▸ hcrit.left)
  have hne1 : E(H).encard ≠ 1 := by
    intro h1
    obtain ⟨e, he_eq⟩ := Set.encard_eq_one.mp h1
    have he_mem : e ∈ E(H) := he_eq ▸ Set.mem_singleton e
    have he_pos : 0 < e.ncard := by rw [hunif.ncard_eq he_mem]; omega
    obtain ⟨v, hv⟩ := (Set.ncard_pos (hunif.finite_of_mem he_mem)).mp he_pos
    have hcov : H.IsVertexCover {v} := by
      intro f hf
      rw [he_eq, Set.mem_singleton_iff] at hf
      subst hf
      exact ⟨v, hv, rfl⟩
    have hlt : ({v} : Set V).encard < (r : ℕ∞) := by
      rw [Set.encard_singleton]
      exact Nat.cast_lt.mpr (by omega)
    exact hcrit.right {v} hlt hcov
  have hne2 : E(H).encard ≠ 2 := by
    intro h2
    obtain ⟨e₁, e₂, _, he_eq⟩ := Set.encard_eq_two.mp h2
    have he₁ : e₁ ∈ E(H) := he_eq ▸ Set.mem_insert e₁ {e₂}
    have he₂ : e₂ ∈ E(H) := he_eq ▸ Set.mem_insert_of_mem e₁ rfl
    have hinter12 : (e₁ ∩ e₂).Nonempty := by
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot
      exact hinter he₁ he₂ hnot
    obtain ⟨v, hv₁, hv₂⟩ := hinter12
    have hcov : H.IsVertexCover {v} := by
      intro f hf
      rw [he_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · exact ⟨v, hv₁, rfl⟩
      · exact ⟨v, hv₂, rfl⟩
    have hlt : ({v} : Set V).encard < (r : ℕ∞) := by
      rw [Set.encard_singleton]
      exact Nat.cast_lt.mpr (by omega)
    exact hcrit.right {v} hlt hcov
  refine ⟨hne0, hne1, hne2, ?_⟩
  by_contra hlt3
  have hle2 : E(H).encard ≤ 2 := Order.le_of_lt_succ (lt_of_not_ge hlt3)
  cases hcard : E(H).encard with
  | top => simp [hcard] at hle2
  | coe k =>
      have hk : k ≤ 2 := Nat.cast_le.mp (hcard ▸ hle2)
      interval_cases k
      · exact hne0 hcard
      · exact hne1 hcard
      · exact hne2 hcard

/-- If `2 ≤ r`, `E(H)` is finite, `H` is `r`-uniform and intersecting, and
`H.vertexCoverNum = (r : ℕ∞)`, then `3 ≤ H.size`. -/
theorem three_le_size_of_two_le {V : Type*} {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hEfin : E(H).Finite) (hunif : H.IsUniform r) (hinter : E(H).Intersecting)
    (hτ : H.vertexCoverNum = (r : ℕ∞)) : 3 ≤ H.size := by
  have h3 := (encard_edgeSet_ne_zero_one_two hr hunif hinter hτ).right.right.right
  have h3' : ((3 : ℕ) : ℕ∞) ≤ (E(H).ncard : ℕ∞) := by
    rw [hEfin.cast_ncard_eq]
    exact h3
  rw [Hypergraph.size_def]
  exact Nat.cast_le.mp h3'

end BasicBounds

section SmallCases

/-- The empty hypergraph `⊥ : Hypergraph (Fin 0)` satisfies `IsErdosLovaszExtremal (⊥) 0`
with `size = 0`. -/
theorem bot_fin_zero_isErdosLovaszExtremal :
    IsErdosLovaszExtremal (⊥ : Hypergraph (Fin 0)) 0 ∧ (⊥ : Hypergraph (Fin 0)).size = 0 :=
  ⟨⟨Set.finite_empty, Hypergraph.bot_isUniform 0, fun _ h ↦ False.elim h,
    by simp⟩, Hypergraph.bot_size⟩

/-- `erdosLovaszRealizedSizes 0 = {0}`. -/
theorem erdosLovaszRealizedSizes_zero : erdosLovaszRealizedSizes 0 = {0} := by
  ext m
  simp only [mem_erdosLovaszRealizedSizes_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, H, hunif, hinter, -, rfl⟩
    have hE : E(H) = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      have he0 : e = ∅ :=
        (Set.ncard_eq_zero (hunif.finite_of_mem he)).mp (hunif.ncard_eq he)
      rw [he0] at he
      exact hinter he he (disjoint_bot_left : Disjoint (∅ : Set (Fin n)) ∅)
    simp [Hypergraph.size_def, hE]
  · rintro rfl
    exact ⟨0, ⊥, Hypergraph.bot_isUniform 0, fun _ h ↦ False.elim h, by simp, Hypergraph.bot_size⟩

/-- Exact boundary value at `r = 0`: `erdosLovaszCoverNum 0 = 0`. -/
@[simp]
theorem erdosLovaszCoverNum_zero : erdosLovaszCoverNum 0 = 0 := by
  simp [erdosLovaszCoverNum, erdosLovaszRealizedSizes_zero]

/-- The single-edge `1`-uniform hypergraph on `Fin 1` with edge set `{{0}}`. -/
@[expose] def singleEdgeFinOne : Hypergraph (Fin 1) where
  vertexSet := Set.univ
  edgeSet := {{0}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- `singleEdgeFinOne` has full vertex set `Set.univ`. -/
@[simp]
theorem singleEdgeFinOne_vertexSet : V(singleEdgeFinOne) = Set.univ := rfl

/-- `singleEdgeFinOne` has unique hyperedge `{0}`. -/
@[simp]
theorem singleEdgeFinOne_edgeSet : E(singleEdgeFinOne) = {{0}} := rfl

/-- `singleEdgeFinOne` satisfies `IsErdosLovaszExtremal singleEdgeFinOne 1` with `size = 1`. -/
theorem singleEdgeFinOne_isErdosLovaszExtremal :
    IsErdosLovaszExtremal singleEdgeFinOne 1 ∧ singleEdgeFinOne.size = 1 := by
  have hunif : singleEdgeFinOne.IsUniform 1 := by
    intro e he
    rw [singleEdgeFinOne_edgeSet, Set.mem_singleton_iff] at he
    subst he
    exact ⟨Set.finite_singleton 0, Set.ncard_singleton 0⟩
  have hinter : E(singleEdgeFinOne).Intersecting := by
    intro e₁ he₁ e₂ he₂
    rw [singleEdgeFinOne_edgeSet, Set.mem_singleton_iff] at he₁ he₂
    subst he₁; subst he₂
    rw [Set.not_disjoint_iff]
    exact ⟨0, rfl, rfl⟩
  have hcov : singleEdgeFinOne.vertexCoverNum = (1 : ℕ∞) := by
    change singleEdgeFinOne.vertexCoverNum = ((1 : ℕ) : ℕ∞)
    rw [vertexCoverNum_eq_iff_nonempty_and_not_isVertexCover (le_refl 1) hunif hinter]
    refine ⟨⟨{0}, rfl⟩, fun T hT hTvc ↦ ?_⟩
    have hT0 : T = ∅ := by
      have hlt1 : T.encard < (1 : ℕ∞) := hT
      have hle0 : T.encard ≤ 0 := Order.le_of_lt_succ hlt1
      exact Set.encard_eq_zero.mp (nonpos_iff_eq_zero.mp hle0)
    obtain ⟨v, _, hvT⟩ := hTvc {0} rfl
    rw [hT0] at hvT
    exact hvT
  have hsize : singleEdgeFinOne.size = 1 := by
    rw [Hypergraph.size_def, singleEdgeFinOne_edgeSet, Set.ncard_singleton]
  exact ⟨⟨Set.finite_univ, hunif, hinter, hcov⟩, hsize⟩

/-- `erdosLovaszRealizedSizes 1 = {1}`. -/
theorem erdosLovaszRealizedSizes_one : erdosLovaszRealizedSizes 1 = {1} := by
  ext m
  simp only [mem_erdosLovaszRealizedSizes_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, H, hunif, hinter, hcov, rfl⟩
    have hne : E(H).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [vertexCoverNum_eq_zero_of_edgeSet_eq_empty hempty] at hcov
      exact (by simp : (0 : ℕ∞) ≠ 1) hcov
    obtain ⟨e₀, he₀⟩ := hne
    have hE_eq : E(H) = {e₀} := by
      ext e
      refine ⟨fun he ↦ ?_, fun h ↦ by rwa [Set.mem_singleton_iff.mp h]⟩
      obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp (hunif.ncard_eq he₀)
      obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hunif.ncard_eq he)
      have hinter0 : ¬ Disjoint e e₀ := hinter he he₀
      rw [Set.not_disjoint_iff] at hinter0
      obtain ⟨y, hy, hy₀⟩ := hinter0
      rw [hx, Set.mem_singleton_iff] at hy
      rw [hx₀, Set.mem_singleton_iff] at hy₀
      have hxx₀ : x = x₀ := hy.symm.trans hy₀
      rw [hx, hx₀, hxx₀]
      rfl
    rw [Hypergraph.size_def, hE_eq, Set.ncard_singleton]
  · rintro rfl
    obtain ⟨⟨-, hunif, hinter, hcov⟩, hsize⟩ := singleEdgeFinOne_isErdosLovaszExtremal
    exact ⟨1, singleEdgeFinOne, hunif, hinter, hcov, hsize⟩

/-- Exact boundary value at `r = 1`: `erdosLovaszCoverNum 1 = 1`. -/
@[simp]
theorem erdosLovaszCoverNum_one : erdosLovaszCoverNum 1 = 1 := by
  simp [erdosLovaszCoverNum, erdosLovaszRealizedSizes_one]

/-- The `2`-uniform triangle `K_3` on `Fin 3` with edge set `{{0, 1}, {1, 2}, {0, 2}}`. -/
@[expose] def triangleHypergraph : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}, {0, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- `triangleHypergraph` has full vertex set `Set.univ`. -/
@[simp]
theorem triangleHypergraph_vertexSet : V(triangleHypergraph) = Set.univ := rfl

/-- `triangleHypergraph` has edge set `{{0, 1}, {1, 2}, {0, 2}}`. -/
@[simp]
theorem triangleHypergraph_edgeSet :
    E(triangleHypergraph) = {{0, 1}, {1, 2}, {0, 2}} := rfl

/-- `triangleHypergraph` (`K_3`) satisfies `IsErdosLovaszExtremal triangleHypergraph 2`. -/
theorem triangleHypergraph_isErdosLovaszExtremal :
    IsErdosLovaszExtremal triangleHypergraph 2 := by
  have hunif : triangleHypergraph.IsUniform 2 := by
    intro e he
    rw [triangleHypergraph_edgeSet] at he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩
    · exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩
    · exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩
  have hinter : E(triangleHypergraph).Intersecting := by
    intro e₁ he₁ e₂ he₂
    rw [triangleHypergraph_edgeSet] at he₁ he₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;>
      rw [Set.not_disjoint_iff]
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
  have hcov : triangleHypergraph.vertexCoverNum = (2 : ℕ∞) := by
    change triangleHypergraph.vertexCoverNum = ((2 : ℕ) : ℕ∞)
    rw [vertexCoverNum_eq_iff_nonempty_and_not_isVertexCover_finite (by omega) Set.finite_univ
      hunif hinter]
    refine ⟨⟨{0, 1}, Set.mem_insert _ _⟩, fun T _ ⟨_, hTcard⟩ hTvc ↦ ?_⟩
    obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1)
    fin_cases v
    · obtain ⟨w, hwE, hwT⟩ := hTvc {1, 2} (Or.inr (Or.inl rfl))
      simp only [Set.mem_singleton_iff] at hwT
      subst hwT
      simp at hwE
    · obtain ⟨w, hwE, hwT⟩ := hTvc {0, 2} (Or.inr (Or.inr rfl))
      simp only [Set.mem_singleton_iff] at hwT
      subst hwT
      simp at hwE
    · obtain ⟨w, hwE, hwT⟩ := hTvc {0, 1} (Or.inl rfl)
      simp only [Set.mem_singleton_iff] at hwT
      subst hwT
      simp at hwE
  exact ⟨Set.finite_univ, hunif, hinter, hcov⟩

/-- `triangleHypergraph` has size `3`. -/
theorem triangleHypergraph_size : triangleHypergraph.size = 3 := by
  have hE : E(triangleHypergraph) =
      ((({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))).image
        fun e : Finset (Fin 3) ↦ (e : Set (Fin 3))) := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      triangleHypergraph_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨{0, 1}, Or.inl rfl, by simp⟩
      · exact ⟨{1, 2}, Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨{0, 2}, Or.inr (Or.inr rfl), by simp⟩
    · rintro ⟨s, (rfl | rfl | rfl), rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (by simp))
  rw [Hypergraph.size_def, hE, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]
  decide

/-- Exact extremal value at `r = 2`: `erdosLovaszCoverNum 2 = 3`. -/
@[simp]
theorem erdosLovaszCoverNum_two : erdosLovaszCoverNum 2 = 3 := by
  obtain ⟨-, hunif, hinter, hcov⟩ := triangleHypergraph_isErdosLovaszExtremal
  have h3mem : 3 ∈ erdosLovaszRealizedSizes 2 :=
    ⟨3, triangleHypergraph, hunif, hinter, hcov, triangleHypergraph_size⟩
  refine le_antisymm (erdosLovaszCoverNum_le h3mem) ?_
  have hne : (erdosLovaszRealizedSizes 2).Nonempty := ⟨3, h3mem⟩
  obtain ⟨n, H, hunifH, hinterH, hcovH, hsizeH⟩ := Nat.sInf_mem hne
  rw [erdosLovaszCoverNum, ← hsizeH]
  exact three_le_size_of_two_le (le_refl 2) (Set.toFinite E(H)) hunifH hinterH hcovH

/-- The `3`-uniform Fano plane `PG(2, 2)` on `Fin 7` realized as a `Hypergraph (Fin 7)`. -/
abbrev fanoPlaneHypergraph : Hypergraph (Fin 7) :=
  Combinatorics.UniformHypergraph.fanoHypergraph.toHypergraph

/-- Explicit edge set of `fanoPlaneHypergraph`. -/
theorem fanoPlaneHypergraph_edgeSet :
    E(fanoPlaneHypergraph) =
      {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}} := by
  ext s
  rw [fanoPlaneHypergraph, Combinatorics.UniformHypergraph.toHypergraph_def]
  simp only [Set.mem_image, Combinatorics.UniformHypergraph.mem_edges_fanoHypergraph]
  rw [Combinatorics.UniformHypergraph.fanoEdgeFinset_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, (rfl | rfl | rfl | rfl | rfl | rfl | rfl), rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨{0, 1, 3}, Or.inl rfl, by simp⟩
    · exact ⟨{1, 2, 4}, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨{2, 3, 5}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨{3, 4, 6}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩
    · exact ⟨{4, 5, 0}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp⟩
    · exact ⟨{5, 6, 1}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by simp⟩
    · exact ⟨{6, 0, 2}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), by simp⟩

/-- `fanoPlaneHypergraph` satisfies `IsErdosLovaszExtremal fanoPlaneHypergraph 3`. -/
theorem fanoPlaneHypergraph_isErdosLovaszExtremal :
    IsErdosLovaszExtremal fanoPlaneHypergraph 3 := by
  have hinterEdges : Combinatorics.UniformHypergraph.fanoHypergraph.edges.Intersecting := by
    intro e₁ he₁ e₂ he₂ hdisj
    rcases eq_or_ne e₁ e₂ with rfl | hne
    · have hcard := Combinatorics.UniformHypergraph.fanoHypergraph.edge_card he₁
      rw [Finset.disjoint_self_iff_empty] at hdisj
      simp [hdisj] at hcard
    · have hM : Combinatorics.UniformHypergraph.fanoHypergraph.IsMatching
          (({e₁, e₂} : Finset (Finset (Fin 7))) : Set (Finset (Fin 7))) := by
        rw [Combinatorics.UniformHypergraph.isMatching_iff]
        refine ⟨?_, ?_⟩
        · intro e he
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at he
          rcases he with rfl | rfl
          · exact he₁
          · exact he₂
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hdisj
          · exact hdisj.symm
          · exact absurd rfl hxy
      have h2 := hM.card_le_matchingNumber
      rw [Finset.card_pair hne, Combinatorics.UniformHypergraph.matchingNumber_fanoHypergraph] at h2
      omega
  have hcov : fanoPlaneHypergraph.vertexCoverNum = (3 : ℕ∞) := by
    rw [fanoPlaneHypergraph, PaperLib.UniformHypergraph.toHypergraph_vertexCoverNum _ (by omega),
      Combinatorics.UniformHypergraph.transversalNumber_fanoHypergraph]
    norm_num
  have hVfin : V(fanoPlaneHypergraph).Finite := by
    rw [fanoPlaneHypergraph, Combinatorics.UniformHypergraph.toHypergraph_vertexSet]
    exact Set.finite_univ
  exact ⟨hVfin,
    uniformHypergraph_toHypergraph_isUniform Combinatorics.UniformHypergraph.fanoHypergraph,
    (uniformHypergraph_intersecting_iff_toHypergraph
      Combinatorics.UniformHypergraph.fanoHypergraph).mp hinterEdges,
    hcov⟩

/-- `fanoPlaneHypergraph` has `7` hyperedges. -/
theorem fanoPlaneHypergraph_size : fanoPlaneHypergraph.size = 7 := by
  rw [fanoPlaneHypergraph, uniformHypergraph_toHypergraph_size,
    ← (Combinatorics.UniformHypergraph.coe_edgeFinset
      Combinatorics.UniformHypergraph.fanoHypergraph),
    Set.ncard_coe_finset, Combinatorics.UniformHypergraph.card_edgeFinset_fanoHypergraph]

/-- Exact small-case bounds at `r = 3`: `3 ≤ erdosLovaszCoverNum 3 ≤ 7`. -/
theorem three_le_erdosLovaszCoverNum_three_le_seven :
    3 ≤ erdosLovaszCoverNum 3 ∧ erdosLovaszCoverNum 3 ≤ 7 := by
  obtain ⟨-, hunif, hinter, hcov⟩ := fanoPlaneHypergraph_isErdosLovaszExtremal
  have h7mem : 7 ∈ erdosLovaszRealizedSizes 3 :=
    ⟨7, fanoPlaneHypergraph, hunif, hinter, hcov, fanoPlaneHypergraph_size⟩
  refine ⟨?_, erdosLovaszCoverNum_le h7mem⟩
  obtain ⟨n, H, hunifH, hinterH, hcovH, hsizeH⟩ := Nat.sInf_mem ⟨7, h7mem⟩
  rw [erdosLovaszCoverNum, ← hsizeH]
  exact three_le_size_of_two_le (by omega) (Set.toFinite E(H)) hunifH hinterH hcovH

end SmallCases

section CompleteIntersectingAndReduction

/-- The complete `r`-uniform hypergraph `K_{2r - 1}^{(r)}` on `Fin (2 * r - 1)`. -/
@[expose] def completeIntersectingHypergraph (r : ℕ) : Hypergraph (Fin (2 * r - 1)) :=
  (⊤ : Combinatorics.UniformHypergraph (Fin (2 * r - 1)) r).toHypergraph

/-- `completeIntersectingHypergraph r` has full vertex set `Set.univ`. -/
@[simp]
theorem completeIntersectingHypergraph_vertexSet (r : ℕ) :
    V(completeIntersectingHypergraph r) = Set.univ :=
  Combinatorics.UniformHypergraph.toHypergraph_vertexSet _

/-- Hyperedge membership characterization for `completeIntersectingHypergraph r`. -/
theorem mem_completeIntersectingHypergraph_edgeSet_iff {r : ℕ} {e : Set (Fin (2 * r - 1))} :
    e ∈ E(completeIntersectingHypergraph r) ↔ e.Finite ∧ e.ncard = r := by
  rw [completeIntersectingHypergraph, Combinatorics.UniformHypergraph.toHypergraph_def]
  simp only [Combinatorics.UniformHypergraph.mem_edges_top, Set.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f.finite_toSet, by simpa using hf⟩
  · rintro ⟨hfin, hcard⟩
    refine ⟨hfin.toFinset, ?_, hfin.coe_toFinset⟩
    rwa [← Set.ncard_coe_finset, hfin.coe_toFinset]

/-- For every `r ≥ 1`, `completeIntersectingHypergraph r` satisfies
`IsErdosLovaszExtremal (completeIntersectingHypergraph r) r`. -/
theorem completeIntersectingHypergraph_isErdosLovaszExtremal {r : ℕ} (hr : 1 ≤ r) :
    IsErdosLovaszExtremal (completeIntersectingHypergraph r) r := by
  have hinterEdges :
      (⊤ : Combinatorics.UniformHypergraph (Fin (2 * r - 1)) r).edges.Intersecting := by
    intro e₁ he₁ e₂ he₂ hdisj
    rw [Combinatorics.UniformHypergraph.mem_edges_top] at he₁ he₂
    have hcard_union : (e₁ ∪ e₂).card = e₁.card + e₂.card :=
      Finset.card_union_of_disjoint hdisj
    have hle : (e₁ ∪ e₂).card ≤ Fintype.card (Fin (2 * r - 1)) := Finset.card_le_univ _
    rw [Fintype.card_fin] at hle
    omega
  have hcov : (completeIntersectingHypergraph r).vertexCoverNum = (r : ℕ∞) := by
    rw [completeIntersectingHypergraph,
      PaperLib.UniformHypergraph.toHypergraph_vertexCoverNum _ hr,
      Combinatorics.UniformHypergraph.transversalNumber_top_two_mul_sub_one hr]
  have hVfin : V(completeIntersectingHypergraph r).Finite := by
    rw [completeIntersectingHypergraph_vertexSet]
    exact Set.finite_univ
  exact ⟨hVfin, uniformHypergraph_toHypergraph_isUniform _,
    (uniformHypergraph_intersecting_iff_toHypergraph _).mp hinterEdges, hcov⟩

/-- `completeIntersectingHypergraph r` has order `2 * r - 1`. -/
theorem completeIntersectingHypergraph_order (r : ℕ) :
    (completeIntersectingHypergraph r).order = 2 * r - 1 := by
  rw [Hypergraph.order_def, completeIntersectingHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]

/-- `completeIntersectingHypergraph r` has size `Nat.choose (2 * r - 1) r`. -/
theorem completeIntersectingHypergraph_size (r : ℕ) :
    (completeIntersectingHypergraph r).size = (2 * r - 1).choose r := by
  rw [completeIntersectingHypergraph, uniformHypergraph_toHypergraph_size,
    ← (Combinatorics.UniformHypergraph.coe_edgeFinset
      (⊤ : Combinatorics.UniformHypergraph (Fin (2 * r - 1)) r)),
    Set.ncard_coe_finset, Combinatorics.UniformHypergraph.card_edgeFinset_top, Fintype.card_fin]

/-- For every `r : ℕ`, `erdosLovaszRealizedSizes r` is nonempty. -/
theorem erdosLovaszRealizedSizes_nonempty (r : ℕ) : (erdosLovaszRealizedSizes r).Nonempty := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, by rw [erdosLovaszRealizedSizes_zero]; exact rfl⟩
  · obtain ⟨-, hunif, hinter, hcov⟩ := completeIntersectingHypergraph_isErdosLovaszExtremal hr
    exact ⟨(completeIntersectingHypergraph r).size, 2 * r - 1, completeIntersectingHypergraph r,
      hunif, hinter, hcov, rfl⟩

/-- For every `r : ℕ`, the minimum `erdosLovaszCoverNum r` belongs to
`erdosLovaszRealizedSizes r`. -/
theorem erdosLovaszCoverNum_mem_erdosLovaszRealizedSizes (r : ℕ) :
    erdosLovaszCoverNum r ∈ erdosLovaszRealizedSizes r :=
  Nat.sInf_mem (erdosLovaszRealizedSizes_nonempty r)

/-- For every universe `u` and `r : ℕ`, `erdosLovaszCoverNum r` is attained by a hypergraph
`H : Hypergraph V` on some `V : Type u` satisfying `IsErdosLovaszExtremal H r`. -/
theorem exists_isErdosLovaszExtremal_size_eq_erdosLovaszCoverNum (r : ℕ) :
    ∃ (V : Type u) (H : Hypergraph V),
      IsErdosLovaszExtremal H r ∧ H.size = erdosLovaszCoverNum r :=
  mem_erdosLovaszRealizedSizes_iff_exists.{u}.mp
    (erdosLovaszCoverNum_mem_erdosLovaszRealizedSizes r)

/-- For every `1 ≤ r`, `erdosLovaszCoverNum r ≤ (2 * r - 1).choose r`. -/
theorem erdosLovaszCoverNum_le_choose {r : ℕ} (hr : 1 ≤ r) :
    erdosLovaszCoverNum r ≤ (2 * r - 1).choose r := by
  obtain ⟨-, hunif, hinter, hcov⟩ := completeIntersectingHypergraph_isErdosLovaszExtremal hr
  have hmem : (2 * r - 1).choose r ∈ erdosLovaszRealizedSizes r :=
    ⟨2 * r - 1, completeIntersectingHypergraph r, hunif, hinter, hcov,
      completeIntersectingHypergraph_size r⟩
  exact erdosLovaszCoverNum_le hmem

/-- **Finite-prefix reduction**: if `n(r) ≤ B₀ * r` holds for all `r ≥ r₀` (`r₀ ≥ 2`, `B₀ > 0`),
then there exists `B > 0` such that `n(r) ≤ B * r` holds for all `r ≥ 2`. -/
theorem exists_erdosLovaszCoverNum_le_mul_of_eventually {r₀ : ℕ} {B₀ : ℝ} (hr₀ : 2 ≤ r₀)
    (hB₀ : 0 < B₀) (hbound : ∀ r : ℕ, r₀ ≤ r → (erdosLovaszCoverNum r : ℝ) ≤ B₀ * (r : ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℕ, 2 ≤ r → (erdosLovaszCoverNum r : ℝ) ≤ B * (r : ℝ) := by
  have _ := hr₀
  let S : Finset ℝ :=
    insert B₀ ((Finset.Ico 2 r₀).image fun r : ℕ ↦ ((2 * r - 1).choose r : ℝ) / (r : ℝ))
  have hB₀S : B₀ ∈ S := Finset.mem_insert_self B₀ _
  have hS_ne : S.Nonempty := ⟨B₀, hB₀S⟩
  let B : ℝ := S.max' hS_ne
  have hB₀le : B₀ ≤ B := Finset.le_max' S B₀ hB₀S
  refine ⟨B, lt_of_lt_of_le hB₀ hB₀le, fun r hr ↦ ?_⟩
  rcases le_or_gt r₀ r with hge | hlt
  · have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    exact (hbound r hge).trans (mul_le_mul_of_nonneg_right hB₀le hr0)
  · have hr_ico : r ∈ Finset.Ico 2 r₀ := Finset.mem_Ico.mpr ⟨hr, hlt⟩
    have hratio_mem : ((2 * r - 1).choose r : ℝ) / (r : ℝ) ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr_ico)
    have hratio_le : ((2 * r - 1).choose r : ℝ) / (r : ℝ) ≤ B :=
      Finset.le_max' S _ hratio_mem
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hchoose_le : ((2 * r - 1).choose r : ℝ) ≤ B * (r : ℝ) :=
      (div_le_iff₀ hr_pos).mp hratio_le
    have hnr : (erdosLovaszCoverNum r : ℝ) ≤ ((2 * r - 1).choose r : ℝ) :=
      Nat.cast_le.mpr (erdosLovaszCoverNum_le_choose (by omega))
    exact hnr.trans hchoose_le

end CompleteIntersectingAndReduction

end PaperLib.Combinatorics.Hypergraph

end
