/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.OrbitRigidity.QuotientGain
public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Combinatorics.Graph.Serre.Multigraph

/-!
# Harmonic Morphisms and Harmonic Galois Covers of Serre Graphs

This module develops vertex valency, graph genus, harmonic morphisms, and harmonic $G$-covers on
Serre graphs (`TauCeti.SerreGraph`), with equivalence to inversion-free edge-free group actions
and quotient graphs:

1. **Tangent sets, valency, handshaking, and genus (`section ValencyAndGenus`)**:
   `tangentSet`, `valency`, `edgeBoolEquiv`, `sum_valency_eq_two_mul_card_edge`, `genus`,
   `genus_eq_cyclomaticNumber`, and `genus_add_card_V_eq`.
2. **Induced undirected edge maps (`section HomEdge`)**: `Hom.toEdge` (`@[simp, grind =]`) and
   `Hom.dartFiberEquivEdgeFiber`.
3. **Harmonic morphisms (`section Harmonic`)**: `Hom.IsHarmonic`, `Hom.IsFreeHarmonic`,
   `Hom.IsHarmonic.sum_fiber_deg_eq_card_edge_fiber`, `Hom.IsHarmonic.sum_fiber_deg_const`, and
   `Hom.IsHarmonic.surjective_mapV`.
4. **Automorphism actions and freeness (`section ActionFree`)**: `smulEdge` (`MulAction Γ.Aut
   Γ.Edge`), `vertexStabilizer`, `IsInversionFreeAction`, `IsEdgeFreeAction`, `IsFreeAction`, and
   `isEdgeFreeAction_iff_smulEdge`.
5. **Harmonic $G$-covers and quotient equivalence (`section HarmonicCover`,
   `section CoverIsoAndDerived`)**: `IsHarmonicCover`, `isInversionFreeAction`, `isEdgeFreeAction`,
   `deg_eq_card_stabilizer`, `isHarmonicCover_quotientProj`, `IsHarmonicCover.quotientIso`,
   `isFree_iff_isFreeAction`, `HarmonicCoverIso`, `isHarmonicCover_derivedProj`, and
   `trivialHarmonicCover`.
6. **Non-free concrete witness (`section Witnesses`)**: the degree-2 cover of `segment` by
   `bananaTwo` with `G = Multiplicative (ZMod 2)` and `deg = 2` (`isHarmonicCover_bananaTwo`,
   `not_isFreeAction_bananaTwoAction`).

## Main definitions and results

* `PaperLib.HarmonicCover.tangentSet`, `PaperLib.HarmonicCover.valency`,
  `PaperLib.HarmonicCover.sum_valency_eq_two_mul_card_edge`, `PaperLib.HarmonicCover.genus`,
  `PaperLib.HarmonicCover.genus_add_card_V_eq`, `PaperLib.HarmonicCover.genus_eq_cyclomaticNumber`.
* `PaperLib.HarmonicCover.Hom.toEdge`, `PaperLib.HarmonicCover.Hom.IsHarmonic`,
  `PaperLib.HarmonicCover.Hom.IsFreeHarmonic`,
  `PaperLib.HarmonicCover.Hom.IsHarmonic.sum_fiber_deg_eq_card_edge_fiber`,
  `PaperLib.HarmonicCover.Hom.IsHarmonic.sum_fiber_deg_const`,
  `PaperLib.HarmonicCover.Hom.IsHarmonic.surjective_mapV`.
* `PaperLib.HarmonicCover.smulEdge`, `PaperLib.HarmonicCover.vertexStabilizer`,
  `PaperLib.HarmonicCover.IsInversionFreeAction`, `PaperLib.HarmonicCover.IsEdgeFreeAction`,
  `PaperLib.HarmonicCover.IsFreeAction`, `PaperLib.HarmonicCover.isEdgeFreeAction_iff_smulEdge`.
* `PaperLib.HarmonicCover.IsHarmonicCover`,
  `PaperLib.HarmonicCover.IsHarmonicCover.isInversionFreeAction`,
  `PaperLib.HarmonicCover.IsHarmonicCover.isEdgeFreeAction`,
  `PaperLib.HarmonicCover.IsHarmonicCover.deg_eq_card_stabilizer`,
  `PaperLib.HarmonicCover.isHarmonicCover_quotientProj`,
  `PaperLib.HarmonicCover.IsHarmonicCover.quotientIso`,
  `PaperLib.HarmonicCover.IsHarmonicCover.isFree_iff_isFreeAction`,
  `PaperLib.HarmonicCover.HarmonicCoverIso`, `PaperLib.HarmonicCover.trivialHarmonicCover`.
* `PaperLib.HarmonicCover.bananaTwo`, `PaperLib.HarmonicCover.isHarmonicCover_bananaTwo`,
  `PaperLib.HarmonicCover.not_isFreeAction_bananaTwoAction`.

## References

* M. Baker and S. Norine, *Harmonic morphisms and hyperelliptic graphs*,
  Int. Math. Res. Not. IMRN (2009), 2914--2955.
* H. M. Stark and A. A. Terras, *Zeta functions of finite graphs and coverings, Part II*,
  Adv. Math. 154 (2000), 132--195.
* J.-P. Serre, *Trees*, Springer, 1980.
-/

public section

universe u v w x y z u₁ v₁ u₂ v₂

namespace PaperLib.HarmonicCover

open TauCeti TauCeti.SerreGraph

/-! ### Tangent sets, valency, handshaking, and genus -/

section ValencyAndGenus

variable (Γ : SerreGraph.{u, v})

/-- The set of darts in `Γ` whose source vertex is `v`. -/
@[expose] def tangentSet (v : Γ.V) : Set Γ.E := {e : Γ.E | Γ.src e = v}

theorem tangentSet_def (v : Γ.V) : (tangentSet Γ) v = {e : Γ.E | Γ.src e = v} := by rfl

@[simp, grind =] theorem mem_tangentSet_iff (v : Γ.V) (e : Γ.E) :
    e ∈ (tangentSet Γ) v ↔ Γ.src e = v := by exact Iff.rfl

/-- Darts in two tangent sets determine the same base vertex. -/
theorem eq_of_mem_tangentSet {u v : Γ.V} {e : Γ.E}
    (hu : e ∈ (tangentSet Γ) u) (hv : e ∈ (tangentSet Γ) v) : u = v := hu.symm.trans hv

/-- Every vertex in a connected Serre graph with at least one edge has a nonempty tangent set. -/
theorem Connected.nonempty_tangentSet {Γ : SerreGraph.{u, v}} (hΓ : Γ.Connected)
    (hne : Nonempty Γ.E) (v : Γ.V) : ((tangentSet Γ) v).Nonempty := by
  obtain ⟨e⟩ := hne
  by_cases hv : Γ.src e = v
  · exact ⟨e, hv⟩
  · obtain ⟨p⟩ := (Γ.preconnected_iff.mp (Γ.connected_iff.mp hΓ).2) (Γ.src e) v
    cases p with
    | nil => exact False.elim (hv rfl)
    | cons _ d =>
      obtain ⟨d, _, hd_tgt⟩ := d
      exact ⟨Γ.rev d, by rw [mem_tangentSet_iff, Γ.src_rev]; exact hd_tgt⟩

/-- All darts of `Γ` partition cleanly into the tangent sets over `Γ.V`. -/
def sigmaTangentSetEquiv : (v : Γ.V) × (tangentSet Γ) v ≃ Γ.E where
  toFun p := p.2.1
  invFun e := ⟨Γ.src e, e, rfl⟩
  left_inv p := by rcases p with ⟨v, e, he⟩; have h : Γ.src e = v := he; subst h; rfl
  right_inv _ := by rfl

@[simp, grind =] theorem sigmaTangentSetEquiv_apply (p : (v : Γ.V) × (tangentSet Γ) v) :
    (sigmaTangentSetEquiv Γ) p = p.2.1 := by rfl

@[simp, grind =] theorem sigmaTangentSetEquiv_symm_apply (e : Γ.E) :
    (sigmaTangentSetEquiv Γ).symm e = ⟨Γ.src e, e, rfl⟩ := by rfl

/-- Choosing one representative dart per undirected edge gives `Γ.Edge × Bool ≃ Γ.E`. -/
noncomputable def edgeBoolEquiv : Γ.Edge × Bool ≃ Γ.E := by
  classical
  let rep : Γ.Edge → Γ.E := fun q ↦ Classical.choose (Γ.edge_surjective q)
  have hrep : ∀ q, Γ.edge (rep q) = q := fun q ↦ Classical.choose_spec (Γ.edge_surjective q)
  refine Equiv.ofBijective (fun qb ↦ if qb.2 then rep qb.1 else Γ.rev (rep qb.1))
    ⟨fun ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ h ↦ ?_, fun e ↦ ?_⟩
  · have hq : q₁ = q₂ := by
      have hed := congrArg Γ.edge h; cases b₁ <;> cases b₂ <;> simpa [hrep] using hed
    subst hq; cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (Γ.rev_ne (rep q₁) h)
    · exact False.elim (Γ.rev_ne (rep q₁) h.symm)
    · rfl
  · rcases (Γ.edge_eq_iff (rep (Γ.edge e)) e).mp (hrep (Γ.edge e)) with h | h
    · exact ⟨(Γ.edge e, true), by simpa using h⟩
    · exact ⟨(Γ.edge e, false), by simpa using (congrArg Γ.rev h).trans (Γ.rev_rev e)⟩

/-- The number of darts of `Γ` is twice the number of undirected edges. -/
theorem card_E_eq_two_mul_card_edge : Nat.card Γ.E = 2 * Nat.card Γ.Edge := by
  have hbool : Nat.card Bool = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool
  rw [← Nat.card_congr (edgeBoolEquiv Γ), Nat.card_prod, hbool, mul_comm]

/-- The valency of a vertex `v` in `Γ` is the cardinality of its tangent dart set. -/
@[expose] noncomputable def valency (v : Γ.V) : ℕ := Nat.card ((tangentSet Γ) v)

theorem valency_def (v : Γ.V) : (valency Γ) v = Nat.card ((tangentSet Γ) v) := by rfl

@[simp, grind =] theorem valency_smul (φ : Γ.Aut) (v : Γ.V) :
    (valency Γ) (φ • v) = (valency Γ) v := by
  rw [valency_def, valency_def]
  refine Nat.card_congr
    { toFun := fun e ↦ ⟨φ⁻¹ • e.1, by
        rw [mem_tangentSet_iff, Aut.src_smul, ((mem_tangentSet_iff Γ) (φ • v) e.1).mp e.2,
          inv_smul_smul]⟩
      invFun := fun e ↦ ⟨φ • e.1, by
        rw [mem_tangentSet_iff, Aut.src_smul, ((mem_tangentSet_iff Γ) v e.1).mp e.2]⟩
      left_inv := fun e ↦ Subtype.ext (smul_inv_smul φ e.1)
      right_inv := fun e ↦ Subtype.ext (inv_smul_smul φ e.1) }

/-- Summing valencies over all vertices of a finite Serre graph recovers `Nat.card Γ.E`. -/
theorem sum_valency_eq_card_E [Finite Γ.V] [Finite Γ.E] :
    (∑ᶠ v : Γ.V, (valency Γ) v) = Nat.card Γ.E := by
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V; let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  let _ : ∀ v : Γ.V, Fintype ((tangentSet Γ) v) := fun v ↦ Fintype.ofFinite ((tangentSet Γ) v)
  rw [finsum_eq_sum_of_fintype, ← Nat.card_congr (sigmaTangentSetEquiv Γ), Nat.card_sigma]; rfl

/-- **Handshaking Lemma**: for any finite Serre graph `Γ`, the sum of vertex valencies equals twice
the number of undirected edges. -/
theorem sum_valency_eq_two_mul_card_edge [Finite Γ.V] [Finite Γ.E] :
    (∑ᶠ v : Γ.V, (valency Γ) v) = 2 * Nat.card Γ.Edge :=
  (sum_valency_eq_card_E Γ).trans (card_E_eq_two_mul_card_edge Γ)

/-- Combinatorial genus (first Betti number) `|Edge(Γ)| + 1 - |V(Γ)|` of a Serre graph `Γ`. -/
noncomputable def genus : ℕ := Nat.card Γ.Edge + 1 - Nat.card Γ.V

theorem genus_def : (genus Γ) = Nat.card Γ.Edge + 1 - Nat.card Γ.V := by rfl

/-- For any connected Serre graph `Γ`, `(genus Γ)` agrees with `Γ.toGraph.cyclomaticNumber`. -/
theorem genus_eq_cyclomaticNumber (hΓ : Γ.Connected) : (genus Γ) = Γ.toGraph.cyclomaticNumber := by
  have hcomp : Γ.toGraph.componentCount = 1 :=
    Graph.componentCount_eq_one_iff.mpr (Γ.connected_toGraph_iff.mpr hΓ)
  rw [genus_def, Graph.cyclomaticNumber_def, vertexSet_toGraph, edgeSet_toGraph,
    Set.ncard_univ, Set.ncard_univ, hcomp]

/-- In a finite connected Serre graph, `|V(Γ)| ≤ |Edge(Γ)| + 1`. -/
theorem card_V_le_card_edge_add_one [Finite Γ.V] [Finite Γ.E] (hΓ : Γ.Connected) :
    Nat.card Γ.V ≤ Nat.card Γ.Edge + 1 := by
  have hV : Finite Γ.toGraph.vertexSet := by rw [vertexSet_toGraph]; infer_instance
  have hE : Finite Γ.toGraph.edgeSet := by rw [edgeSet_toGraph]; infer_instance
  have hle := @Graph.ncard_vertexSet_le_ncard_edgeSet_add_componentCount _ _ Γ.toGraph hV hE
  have hcomp : Γ.toGraph.componentCount = 1 :=
    Graph.componentCount_eq_one_iff.mpr (Γ.connected_toGraph_iff.mpr hΓ)
  rwa [vertexSet_toGraph, edgeSet_toGraph, Set.ncard_univ, Set.ncard_univ, hcomp] at hle

/-- In a finite connected Serre graph, `(genus Γ) + Nat.card Γ.V = Nat.card Γ.Edge + 1`. -/
theorem genus_add_card_V_eq [Finite Γ.V] [Finite Γ.E] (hΓ : Γ.Connected) :
    (genus Γ) + Nat.card Γ.V = Nat.card Γ.Edge + 1 := by
  have hle := (card_V_le_card_edge_add_one Γ) hΓ; rw [genus_def]; omega

variable {Γ}

/-- A Serre-graph isomorphism preserves vertex cardinality. -/
theorem Iso.card_V_eq {Δ : SerreGraph.{w, x}} (φ : Γ.Iso Δ) : Nat.card Γ.V = Nat.card Δ.V :=
  Nat.card_congr φ.equivV

/-- A Serre-graph isomorphism preserves dart cardinality. -/
theorem Iso.card_E_eq {Δ : SerreGraph.{w, x}} (φ : Γ.Iso Δ) : Nat.card Γ.E = Nat.card Δ.E :=
  Nat.card_congr φ.equivE

/-- A Serre-graph isomorphism preserves undirected edge cardinality. -/
theorem Iso.card_Edge_eq {Δ : SerreGraph.{w, x}} (φ : Γ.Iso Δ) :
    Nat.card Γ.Edge = Nat.card Δ.Edge :=
  Nat.mul_left_cancel (by decide : 0 < 2)
    ((card_E_eq_two_mul_card_edge Γ).symm.trans
      ((Iso.card_E_eq φ).trans (card_E_eq_two_mul_card_edge Δ)))

/-- Combinatorial genus is invariant under Serre-graph isomorphism. -/
theorem Iso.genus_eq {Δ : SerreGraph.{w, x}} (φ : Γ.Iso Δ) : (genus Γ) = (genus Δ) := by
  rw [genus_def, genus_def, (Iso.card_Edge_eq φ), (Iso.card_V_eq φ)]

end ValencyAndGenus

/-! ### Induced maps on undirected edges -/

section HomEdge

variable {Γ' : SerreGraph.{u, v}} {Γ : SerreGraph.{w, x}} {Θ : SerreGraph.{y, z}}

/-- The map on undirected edges induced by a Serre-graph morphism. -/
noncomputable def Hom.toEdge (f : Γ'.Hom Γ) (e : Γ'.Edge) : Γ.Edge :=
  Γ.edge (f.mapE (Classical.choose (Γ'.edge_surjective e)))

theorem Hom.toEdge_def (f : Γ'.Hom Γ) (e : Γ'.Edge) :
    (Hom.toEdge f) e = Γ.edge (f.mapE (Classical.choose (Γ'.edge_surjective e))) := by rfl

@[simp, grind =] theorem Hom.toEdge_edge (f : Γ'.Hom Γ) (e : Γ'.E) :
    (Hom.toEdge f) (Γ'.edge e) = Γ.edge (f.mapE e) := by
  rcases (Γ'.edge_eq_iff _ e).mp (Classical.choose_spec (Γ'.edge_surjective (Γ'.edge e))) with
    h | h
  · rw [Hom.toEdge_def, h]
  · rw [Hom.toEdge_def, h, f.map_rev, Γ.edge_rev]

@[simp, grind =] theorem Hom.toEdge_id (Γ : SerreGraph.{u, v}) :
    Hom.toEdge (TauCeti.SerreGraph.Hom.id Γ) = _root_.id := by
  ext e; obtain ⟨d, rfl⟩ := Γ.edge_surjective e; simp

@[simp, grind =] theorem Hom.toEdge_comp (g : Γ.Hom Θ) (f : Γ'.Hom Γ) :
    Hom.toEdge (TauCeti.SerreGraph.Hom.comp g f) = Hom.toEdge g ∘ Hom.toEdge f := by
  ext e; obtain ⟨d, rfl⟩ := Γ'.edge_surjective e; simp

@[simp, grind =] theorem Hom.edgeEnds_toEdge (f : Γ'.Hom Γ) (e : Γ'.Edge) :
    Γ.edgeEnds ((Hom.toEdge f) e) = Sym2.map f.mapV (Γ'.edgeEnds e) := by
  obtain ⟨d, rfl⟩ := Γ'.edge_surjective e; simp

/-- For any dart `h : Γ.E`, `{h' : Γ'.E // f.mapE h' = h}` is equivalent to
`{e' : Γ'.Edge // (Hom.toEdge f) e' = Γ.edge h}`. -/
noncomputable def Hom.dartFiberEquivEdgeFiber (f : Γ'.Hom Γ) (h : Γ.E) :
    {h' : Γ'.E // f.mapE h' = h} ≃ {e' : Γ'.Edge // (Hom.toEdge f) e' = Γ.edge h} :=
  Equiv.ofBijective (fun h' ↦ ⟨Γ'.edge h'.1, by simp [h'.2]⟩)
    ⟨fun h₁' h₂' heq ↦ by
      rcases (Γ'.edge_eq_iff h₁'.1 h₂'.1).mp (Subtype.mk.inj heq) with h1 | h2
      · exact Subtype.ext h1
      · exfalso; have hf := congrArg f.mapE h2; rw [f.map_rev, h₁'.2, h₂'.2] at hf
        exact Γ.rev_ne h hf.symm,
     fun ⟨e', he'⟩ ↦ by
      obtain ⟨d, rfl⟩ := Γ'.edge_surjective e'; rw [Hom.toEdge_edge, Γ.edge_eq_iff] at he'
      rcases he' with hd | hrev
      · exact ⟨⟨d, hd⟩, rfl⟩
      · exact ⟨⟨Γ'.rev d, by rw [f.map_rev, hrev, Γ.rev_rev]⟩, Subtype.ext (Γ'.edge_rev d)⟩⟩

end HomEdge

/-! ### Harmonic morphisms -/

section Harmonic

variable {Γ' : SerreGraph.{u, v}} {Γ : SerreGraph.{w, x}}

/-- A morphism `f : Γ'.Hom Γ` (with `Γ'` finite) is *harmonic* with respect to `deg : Γ'.V → ℕ`
if `0 < deg v'` for every `v'` and each outgoing dart `h` at `f.mapV v'` has `deg v'` lifts at
`v'`. -/
structure Hom.IsHarmonic [Finite Γ'.V] [Finite Γ'.E]
    (f : Γ'.Hom Γ) (deg : Γ'.V → ℕ) : Prop where
  /-- Every vertex has positive local degree. -/
  pos_deg : ∀ v' : Γ'.V, 0 < deg v'
  /-- Local balancing condition at every vertex `v'` and outgoing dart `h` at `f.mapV v'`. -/
  local_balancing : ∀ (v' : Γ'.V) (h : Γ.E), Γ.src h = f.mapV v' →
    Nat.card {h' : Γ'.E // Γ'.src h' = v' ∧ f.mapE h' = h} = deg v'

theorem Hom.isHarmonic_iff [Finite Γ'.V] [Finite Γ'.E] (f : Γ'.Hom Γ) (deg : Γ'.V → ℕ) :
    (Hom.IsHarmonic f) deg ↔ (∀ v' : Γ'.V, 0 < deg v') ∧
      ∀ (v' : Γ'.V) (h : Γ.E), Γ.src h = f.mapV v' →
        Nat.card {h' : Γ'.E // Γ'.src h' = v' ∧ f.mapE h' = h} = deg v' :=
  ⟨fun h ↦ ⟨h.pos_deg, h.local_balancing⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A morphism `f : Γ'.Hom Γ` is *free harmonic* if it is harmonic with local degree `1`. -/
def Hom.IsFreeHarmonic [Finite Γ'.V] [Finite Γ'.E] (f : Γ'.Hom Γ) : Prop :=
  (Hom.IsHarmonic f) (fun _ ↦ 1)

theorem Hom.isFreeHarmonic_def [Finite Γ'.V] [Finite Γ'.E] (f : Γ'.Hom Γ) :
    (Hom.IsFreeHarmonic f) = (Hom.IsHarmonic f) (fun _ ↦ 1) := by rfl

@[simp, grind =] theorem Hom.isFreeHarmonic_iff [Finite Γ'.V] [Finite Γ'.E] (f : Γ'.Hom Γ) :
    (Hom.IsFreeHarmonic f) ↔ (Hom.IsHarmonic f) (fun _ ↦ 1) := by exact Iff.rfl

private def dartFiberSigmaEquiv (f : Γ'.Hom Γ) (h : Γ.E) :
    (v' : {v' : Γ'.V // f.mapV v' = Γ.src h}) ×
      {h' : Γ'.E // Γ'.src h' = v'.1 ∧ f.mapE h' = h} ≃ {h' : Γ'.E // f.mapE h' = h} where
  toFun p := ⟨p.2.1, p.2.2.2⟩
  invFun h' := ⟨⟨Γ'.src h'.1, by rw [← f.map_src, h'.2]⟩, h'.1, rfl, h'.2⟩
  left_inv p := by rcases p with ⟨⟨v', _⟩, h', hs, _⟩; have h0 : Γ'.src h' = v' := hs; subst h0; rfl
  right_inv _ := by rfl

/-- For any dart `h : Γ.E`, the sum of `deg` over `(f.mapV)⁻¹ (Γ.src h)` equals
`Nat.card {h' : Γ'.E // f.mapE h' = h}`. -/
theorem Hom.IsHarmonic.sum_fiber_deg_eq_card_dart_fiber [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : (Hom.IsHarmonic f) deg) (h : Γ.E) :
    (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = Γ.src h}, deg v') =
      Nat.card {h' : Γ'.E // f.mapE h' = h} := by
  let _ : Fintype Γ'.V := Fintype.ofFinite Γ'.V; let _ : Fintype Γ'.E := Fintype.ofFinite Γ'.E
  let _ : Fintype {v' : Γ'.V // f.mapV v' = Γ.src h} := Fintype.ofFinite _
  let _ : ∀ v' : {v' : Γ'.V // f.mapV v' = Γ.src h},
      Fintype {h' : Γ'.E // Γ'.src h' = v'.1 ∧ f.mapE h' = h} := fun _ ↦ Fintype.ofFinite _
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  calc
    ∑ v' : {v' : Γ'.V // f.mapV v' = Γ.src h}, deg v'.1
      = ∑ v' : {v' : Γ'.V // f.mapV v' = Γ.src h},
          Nat.card {h' : Γ'.E // Γ'.src h' = v'.1 ∧ f.mapE h' = h} :=
        Finset.sum_congr rfl fun v' _ ↦ (hf.local_balancing v'.1 h v'.2.symm).symm
    _ = Nat.card ((v' : {v' : Γ'.V // f.mapV v' = Γ.src h}) ×
          {h' : Γ'.E // Γ'.src h' = v'.1 ∧ f.mapE h' = h}) := by rw [Nat.card_sigma]
    _ = Nat.card {h' : Γ'.E // f.mapE h' = h} := Nat.card_congr (dartFiberSigmaEquiv f h)

/-- Along any Serre path `p : Γ.Path u v`, the vertex-fiber degree sum is constant. -/
theorem Hom.IsHarmonic.sum_fiber_deg_eq_of_path [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : (Hom.IsHarmonic f) deg) {u v : Γ.V} (p : Γ.Path u v) :
    (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = u}, deg v') =
      ∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v' := by
  induction p with
  | nil => rfl
  | @cons b c q d ih =>
    refine ih.trans ?_; obtain ⟨d, rfl, rfl⟩ := d
    rw [hf.sum_fiber_deg_eq_card_dart_fiber d, Nat.card_congr ((Hom.dartFiberEquivEdgeFiber f) d),
      ← Γ.src_rev d, hf.sum_fiber_deg_eq_card_dart_fiber (Γ.rev d),
      Nat.card_congr ((Hom.dartFiberEquivEdgeFiber f) (Γ.rev d))]
    simp only [Γ.edge_rev]

/-- On a connected target graph `Γ`, the vertex-fiber degree sum is independent of `v : Γ.V`. -/
theorem Hom.IsHarmonic.sum_fiber_deg_const [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : (Hom.IsHarmonic f) deg) (hΓ : Γ.Connected) (u v : Γ.V) :
    (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = u}, deg v') =
      ∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v' := by
  obtain ⟨p⟩ := (Γ.preconnected_iff.mp (Γ.connected_iff.mp hΓ).2) u v
  exact hf.sum_fiber_deg_eq_of_path p

/-- **Global Degree Theorem**: for a harmonic morphism `f : Γ'.Hom Γ` into a connected graph `Γ`,
the vertex-fiber degree sum over `v` equals `Nat.card {e' : Γ'.Edge // (Hom.toEdge f) e' = e}`. -/
theorem Hom.IsHarmonic.sum_fiber_deg_eq_card_edge_fiber [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : (Hom.IsHarmonic f) deg) (hΓ : Γ.Connected)
    (v : Γ.V) (e : Γ.Edge) :
    (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v') =
      Nat.card {e' : Γ'.Edge // (Hom.toEdge f) e' = e} := by
  obtain ⟨h, rfl⟩ := Γ.edge_surjective e
  rw [hf.sum_fiber_deg_const hΓ v (Γ.src h), hf.sum_fiber_deg_eq_card_dart_fiber h,
    Nat.card_congr ((Hom.dartFiberEquivEdgeFiber f) h)]

/-- Every harmonic morphism from a nonempty finite graph into a connected graph is surjective on
vertices. -/
theorem Hom.IsHarmonic.surjective_mapV [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : (Hom.IsHarmonic f) deg) (hΓ : Γ.Connected)
    [Nonempty Γ'.V] : Function.Surjective f.mapV := by
  intro v; obtain ⟨v₀'⟩ := ‹Nonempty Γ'.V›; let _ : Fintype Γ'.V := Fintype.ofFinite Γ'.V
  have hpos₀ : 0 < ∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = f.mapV v₀'}, deg v' := by
    have hfin : {v' : Γ'.V | f.mapV v' = f.mapV v₀'}.Finite := Set.toFinite _
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact lt_of_lt_of_le (hf.pos_deg v₀')
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hfin.mem_toFinset.mpr rfl))
  have hpos : 0 < ∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v' := by
    rwa [← hf.sum_fiber_deg_const hΓ (f.mapV v₀') v]
  by_contra hne
  have hempty : {v' : Γ'.V | f.mapV v' = v} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v' h ↦ hne ⟨v', h⟩
  rw [hempty, finsum_mem_empty] at hpos; exact Nat.lt_irrefl 0 hpos

/-- Every harmonic morphism from a nonempty finite graph into a connected graph is surjective on
darts. -/
theorem Hom.IsHarmonic.surjective_mapE [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : (Hom.IsHarmonic f) deg) (hΓ : Γ.Connected)
    [Nonempty Γ'.V] : Function.Surjective f.mapE := by
  intro h; obtain ⟨v', hv'⟩ := hf.surjective_mapV hΓ (Γ.src h)
  have hpos : 0 < Nat.card {h' : Γ'.E // Γ'.src h' = v' ∧ f.mapE h' = h} := by
    rw [hf.local_balancing v' h hv'.symm]; exact hf.pos_deg v'
  obtain ⟨h', _, hh'⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨h', hh'⟩

/-- Every harmonic morphism from a nonempty finite graph into a connected graph is surjective on
undirected edges. -/
theorem Hom.IsHarmonic.surjective_toEdge [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : (Hom.IsHarmonic f) deg) (hΓ : Γ.Connected)
    [Nonempty Γ'.V] : Function.Surjective (Hom.toEdge f) := by
  intro e; obtain ⟨h, rfl⟩ := Γ.edge_surjective e
  obtain ⟨h', hh'⟩ := hf.surjective_mapE hΓ h; exact ⟨Γ'.edge h', by simp [hh']⟩

/-- At any vertex `v'` whose image has nonempty tangent set, the local degree is unique. -/
theorem Hom.IsHarmonic.deg_unique_of_nonempty_tangentSet [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg₁ deg₂ : Γ'.V → ℕ} (hf₁ : Hom.IsHarmonic f deg₁)
    (hf₂ : Hom.IsHarmonic f deg₂)
    {v' : Γ'.V} (hne : ((tangentSet Γ) (f.mapV v')).Nonempty) : deg₁ v' = deg₂ v' := by
  obtain ⟨h, hh⟩ := hne
  exact (hf₁.local_balancing v' h hh).symm.trans (hf₂.local_balancing v' h hh)

/-- Every Serre-graph isomorphism between finite graphs is free harmonic. -/
theorem Iso.toHom_isFreeHarmonic [Finite Γ'.V] [Finite Γ'.E] (φ : Γ'.Iso Γ) :
    Hom.IsFreeHarmonic φ.toHom := by
  refine ⟨fun _ ↦ Nat.one_pos, fun v' h hv' ↦ ?_⟩
  have huniq : Unique {h' : Γ'.E // Γ'.src h' = v' ∧ φ.toHom.mapE h' = h} :=
    { default := ⟨φ.equivE.symm h, by
        apply φ.equivV.injective; rw [← φ.map_src, Equiv.apply_symm_apply, hv']; rfl, by simp⟩
      uniq := fun ⟨h', _, hh'⟩ ↦ Subtype.ext (φ.equivE.injective (by simpa using hh')) }
  exact Nat.card_unique

end Harmonic

/-! ### Automorphism actions on edges, stabilizers, and freeness conditions -/

section ActionFree

variable {Γ : SerreGraph.{u, v}} {G : Type w} [Group G]

/-- The induced action of a Serre-graph automorphism on undirected edges `Γ.Edge`. -/
noncomputable def smulEdge (φ : Γ.Aut) (e : Γ.Edge) : Γ.Edge :=
  Γ.edge (φ • Classical.choose (Γ.edge_surjective e))

theorem smulEdge_def (φ : Γ.Aut) (e : Γ.Edge) :
    smulEdge φ e = Γ.edge (φ • Classical.choose (Γ.edge_surjective e)) := by rfl

@[simp, grind =] theorem smulEdge_edge (φ : Γ.Aut) (d : Γ.E) :
    smulEdge φ (Γ.edge d) = Γ.edge (φ • d) := by
  rcases (Γ.edge_eq_iff _ d).mp (Classical.choose_spec (Γ.edge_surjective (Γ.edge d))) with h | h
  · rw [smulEdge_def, h]
  · rw [smulEdge_def, h, ← Aut.rev_smul, Γ.edge_rev]

@[simp, grind =] theorem smulEdge_one (e : Γ.Edge) : smulEdge (1 : Γ.Aut) e = e := by
  obtain ⟨d, rfl⟩ := Γ.edge_surjective e; simp

@[simp, grind =] theorem smulEdge_mul (φ ψ : Γ.Aut) (e : Γ.Edge) :
    smulEdge (φ * ψ) e = smulEdge φ (smulEdge ψ e) := by
  obtain ⟨d, rfl⟩ := Γ.edge_surjective e; simp [mul_smul]

/-- Graph automorphisms act multiplicatively on undirected edges `Γ.Edge`. -/
noncomputable scoped instance instMulActionAutEdge : MulAction Γ.Aut Γ.Edge where
  smul := smulEdge; one_smul := smulEdge_one; mul_smul := smulEdge_mul

theorem smul_edge_def (φ : Γ.Aut) (e : Γ.Edge) : φ • e = smulEdge φ e := by rfl

@[scoped simp, scoped grind =] theorem smul_edge (φ : Γ.Aut) (d : Γ.E) :
    φ • Γ.edge d = Γ.edge (φ • d) := smulEdge_edge φ d

/-- The stabilizer subgroup of a vertex `v : Γ.V` under a group action `α : G →* Γ.Aut`. -/
def vertexStabilizer (α : G →* Γ.Aut) (v : Γ.V) : Subgroup G :=
  @MulAction.stabilizer G Γ.V inferInstance (MulAction.compHom Γ.V α) v

@[simp, grind =] theorem mem_vertexStabilizer_iff (α : G →* Γ.Aut) (v : Γ.V) (g : G) :
    g ∈ (vertexStabilizer (Γ := Γ)) α v ↔ α g • v = v := by exact Iff.rfl

theorem card_vertexStabilizer_eq (α : G →* Γ.Aut) (v : Γ.V) :
    Nat.card ((vertexStabilizer (Γ := Γ)) α v) = Nat.card {g : G // α g • v = v} := by rfl

/-- Stabilizers of vertices in the same `α`-orbit are isomorphic. -/
noncomputable def vertexStabilizerEquiv (α : G →* Γ.Aut) {u v : Γ.V} {g : G}
    (hg : v = α g • u) : (vertexStabilizer (Γ := Γ)) α u ≃* (vertexStabilizer (Γ := Γ)) α v :=
  let _ : MulAction G Γ.V := MulAction.compHom Γ.V α
  MulAction.stabilizerEquivStabilizer (G := G) (a := u) (b := v) hg

/-- A group action `α : G →* Γ.Aut` is *inversion-free* if no element maps a dart to its
reverse. -/
@[expose] def IsInversionFreeAction (α : G →* Γ.Aut) : Prop :=
  ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e

theorem isInversionFreeAction_def (α : G →* Γ.Aut) :
    IsInversionFreeAction α = ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e := by rfl

theorem isInversionFreeAction_iff (α : G →* Γ.Aut) :
    IsInversionFreeAction α ↔ ∀ (g : G) (e : Γ.E), α g • e ≠ Γ.rev e := by exact Iff.rfl

/-- A group action `α : G →* Γ.Aut` is *edge-free* if no nontrivial element fixes a dart. -/
def IsEdgeFreeAction (α : G →* Γ.Aut) : Prop := ∀ g : G, g ≠ 1 → ∀ (e : Γ.E), α g • e ≠ e

theorem isEdgeFreeAction_def (α : G →* Γ.Aut) :
    IsEdgeFreeAction α = ∀ g : G, g ≠ 1 → ∀ (e : Γ.E), α g • e ≠ e := by rfl

theorem isEdgeFreeAction_iff (α : G →* Γ.Aut) :
    IsEdgeFreeAction α ↔ ∀ g : G, g ≠ 1 → ∀ (e : Γ.E), α g • e ≠ e := by exact Iff.rfl

/-- Under an inversion-free action, freeness on darts is equivalent to freeness on `Γ.Edge`. -/
theorem isEdgeFreeAction_iff_smulEdge {α : G →* Γ.Aut} (hnoInv : IsInversionFreeAction α) :
    IsEdgeFreeAction α ↔ ∀ g : G, g ≠ 1 → ∀ (e : Γ.Edge), smulEdge (α g) e ≠ e := by
  refine ⟨fun hedge g hg e ↦ ?_, fun hedge g hg d hd ↦ ?_⟩
  · obtain ⟨d, rfl⟩ := Γ.edge_surjective e; intro heq; rw [smulEdge_edge, Γ.edge_eq_iff] at heq
    rcases heq with h1 | h2
    · exact hedge g hg d h1
    · exact hnoInv g d h2
  · exact hedge g hg (Γ.edge d) (by rw [smulEdge_edge, hd])

/-- A group action `α : G →* Γ.Aut` is *free* if no nontrivial element fixes any vertex. -/
def IsFreeAction (α : G →* Γ.Aut) : Prop := ∀ g : G, g ≠ 1 → ∀ (v : Γ.V), α g • v ≠ v

theorem isFreeAction_def (α : G →* Γ.Aut) :
    IsFreeAction α = ∀ g : G, g ≠ 1 → ∀ (v : Γ.V), α g • v ≠ v := by rfl

theorem isFreeAction_iff (α : G →* Γ.Aut) :
    IsFreeAction α ↔ ∀ g : G, g ≠ 1 → ∀ (v : Γ.V), α g • v ≠ v := by exact Iff.rfl

/-- Every vertex-free group action on a Serre graph is edge-free. -/
theorem IsFreeAction.isEdgeFreeAction {α : G →* Γ.Aut} (hfree : IsFreeAction α) :
    IsEdgeFreeAction α :=
  fun g hg e he ↦ hfree g hg (Γ.src e) (by rw [← Aut.src_smul, he])

end ActionFree

/-! ### Harmonic G-covers, quotient correspondence, and isomorphisms -/

section HarmonicCover

variable {Γ' : SerreGraph.{u, v}} {Γ : SerreGraph.{w, x}} {G : Type y} [Group G]

/-- A *harmonic $G$-cover* is a harmonic morphism `p : Γ'.Hom Γ` with local degree `deg` and a
`G`-action `α : G →* Γ'.Aut` preserving `p` and `deg`, acting transitively on vertex fibers with
global degree `|G|`, and acting freely and transitively on undirected-edge fibers. -/
structure IsHarmonicCover [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    (p : Γ'.Hom Γ) (deg : Γ'.V → ℕ) (α : G →* Γ'.Aut) : Prop where
  /-- The underlying morphism is harmonic with local degree `deg`. -/
  harmonic : (Hom.IsHarmonic p) deg
  /-- The sum of local degrees over every vertex fiber equals `Nat.card G`. -/
  globalDeg : ∀ v : Γ.V, (∑ᶠ v' ∈ {v' : Γ'.V | p.mapV v' = v}, deg v') = Nat.card G
  /-- The vertex map `p.mapV` is `G`-invariant. -/
  equivariantV : ∀ (g : G) (v' : Γ'.V), p.mapV (α g • v') = p.mapV v'
  /-- The dart map `p.mapE` is `G`-invariant. -/
  equivariantE : ∀ (g : G) (e' : Γ'.E), p.mapE (α g • e') = p.mapE e'
  /-- The local degree function `deg` is `G`-invariant. -/
  equivariantDeg : ∀ (g : G) (v' : Γ'.V), deg (α g • v') = deg v'
  /-- `G` acts transitively on every vertex fiber. -/
  transitiveV : ∀ (v : Γ.V) (v₁' v₂' : {v' : Γ'.V // p.mapV v' = v}), ∃ g : G, α g • v₁'.1 = v₂'.1
  /-- `G` acts freely and transitively on every undirected-edge fiber. -/
  freeTransitiveE : ∀ (e : Γ.Edge) (e₁' e₂' : {e' : Γ'.Edge // (Hom.toEdge p) e' = e}),
    ∃! g : G, smulEdge (α g) e₁'.1 = e₂'.1

theorem isHarmonicCover_iff [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    (p : Γ'.Hom Γ) (deg : Γ'.V → ℕ) (α : G →* Γ'.Aut) :
    IsHarmonicCover p deg α ↔
      (Hom.IsHarmonic p) deg ∧
      (∀ v : Γ.V, (∑ᶠ v' ∈ {v' : Γ'.V | p.mapV v' = v}, deg v') = Nat.card G) ∧
      (∀ (g : G) (v' : Γ'.V), p.mapV (α g • v') = p.mapV v') ∧
      (∀ (g : G) (e' : Γ'.E), p.mapE (α g • e') = p.mapE e') ∧
      (∀ (g : G) (v' : Γ'.V), deg (α g • v') = deg v') ∧
      (∀ (v : Γ.V) (v₁' v₂' : {v' : Γ'.V // p.mapV v' = v}), ∃ g : G, α g • v₁'.1 = v₂'.1) ∧
      (∀ (e : Γ.Edge) (e₁' e₂' : {e' : Γ'.Edge // (Hom.toEdge p) e' = e}),
        ∃! g : G, smulEdge (α g) e₁'.1 = e₂'.1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- The Galois action of a harmonic $G$-cover never inverts a dart. -/
theorem IsHarmonicCover.isInversionFreeAction [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) : IsInversionFreeAction α := by
  intro g e heq; have hp := congrArg p.mapE heq
  rw [hcov.equivariantE, p.map_rev] at hp; exact Γ.rev_ne (p.mapE e) hp.symm

/-- The Galois action of a harmonic $G$-cover acts freely on darts. -/
theorem IsHarmonicCover.isEdgeFreeAction [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) : IsEdgeFreeAction α := by
  intro g hg e heq
  have h1 : smulEdge (α (1 : G)) (Γ'.edge e) = Γ'.edge e := by simp
  have hg' : smulEdge (α g) (Γ'.edge e) = Γ'.edge e := by rw [smulEdge_edge, heq]
  exact hg ((hcov.freeTransitiveE ((Hom.toEdge p) (Γ'.edge e))
    ⟨Γ'.edge e, rfl⟩ ⟨Γ'.edge e, rfl⟩).unique hg' h1)

/-- The projection of a harmonic $G$-cover is surjective on vertices. -/
theorem IsHarmonicCover.surjective_mapV [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) : Function.Surjective p.mapV := by
  intro v
  have hpos : 0 < ∑ᶠ v' ∈ {v' : Γ'.V | p.mapV v' = v}, deg v' := by
    rw [hcov.globalDeg v]; exact Nat.card_pos
  by_contra hne
  have hempty : {v' : Γ'.V | p.mapV v' = v} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v' h ↦ hne ⟨v', h⟩
  rw [hempty, finsum_mem_empty] at hpos; exact Nat.lt_irrefl 0 hpos

/-- The projection of a harmonic $G$-cover is surjective on darts. -/
theorem IsHarmonicCover.surjective_mapE [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) : Function.Surjective p.mapE := by
  intro h; obtain ⟨v', hv'⟩ := hcov.surjective_mapV (Γ.src h)
  have hpos : 0 < Nat.card {h' : Γ'.E // Γ'.src h' = v' ∧ p.mapE h' = h} := by
    rw [hcov.harmonic.local_balancing v' h hv'.symm]; exact hcov.harmonic.pos_deg v'
  obtain ⟨h', _, hh'⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨h', hh'⟩

/-- The projection of a harmonic $G$-cover is surjective on undirected edges. -/
theorem IsHarmonicCover.surjective_toEdge [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) : Function.Surjective (Hom.toEdge p) := by
  intro e; obtain ⟨h, rfl⟩ := Γ.edge_surjective e
  obtain ⟨h', hh'⟩ := hcov.surjective_mapE h; exact ⟨Γ'.edge h', by simp [hh']⟩

private theorem card_orbit_mul_card_vertexStabilizer (α : G →* Γ'.Aut) (v₀' : Γ'.V)
    {fib : Set Γ'.V}
    (hfib_eq : fib = @MulAction.orbit G Γ'.V (MulAction.compHom Γ'.V α).toSMul v₀') :
    Nat.card fib * Nat.card ((vertexStabilizer (Γ := Γ')) α v₀') = Nat.card G := by
  let _ : MulAction G Γ'.V := MulAction.compHom Γ'.V α
  have heq := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G v₀')
  have hlag := ((vertexStabilizer (Γ := Γ')) α v₀').card_mul_index
  rw [Subgroup.index_eq_card] at hlag
  change Nat.card ((vertexStabilizer (Γ := Γ')) α v₀') *
      Nat.card (G ⧸ @MulAction.stabilizer G Γ'.V inferInstance
        (MulAction.compHom Γ'.V α) v₀') = Nat.card G at hlag
  rw [← heq, ← hfib_eq, mul_comm] at hlag; exact hlag

private theorem sum_const_on_finite_fib [Finite Γ'.V] (fib : Set Γ'.V) (f : Γ'.V → ℕ)
    (v₀' : Γ'.V) (hconst : ∀ w' ∈ fib, f w' = f v₀') :
    (∑ᶠ w' ∈ fib, f w') = Nat.card fib * f v₀' := by
  have hfin : fib.Finite := Set.toFinite fib; let _ : Fintype fib := Fintype.ofFinite fib
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hcongr : ∑ w' ∈ hfin.toFinset, f w' = ∑ _ ∈ hfin.toFinset, f v₀' :=
    Finset.sum_congr rfl fun w' hw' ↦ hconst w' (hfin.mem_toFinset.mp hw')
  rw [hcongr, Finset.sum_const, smul_eq_mul, Set.Finite.card_toFinset]; simp

/-- In a harmonic $G$-cover, `deg v'` equals the cardinality of the stabilizer of `v'` in `G`. -/
theorem IsHarmonicCover.deg_eq_card_stabilizer [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (v' : Γ'.V) :
    deg v' = Nat.card ((vertexStabilizer (Γ := Γ')) α v') := by
  let _ : MulAction G Γ'.V := MulAction.compHom Γ'.V α
  let fib : Set Γ'.V := {w' : Γ'.V | p.mapV w' = p.mapV v'}
  have hfib_eq : fib = MulAction.orbit G v' := by
    ext w'; exact ⟨fun hw' ↦ hcov.transitiveV (p.mapV v') ⟨v', rfl⟩ ⟨w', hw'⟩,
      fun ⟨g, hg⟩ ↦ hg ▸ hcov.equivariantV g v'⟩
  have hsum := sum_const_on_finite_fib fib deg v' fun w' hw' ↦ by
    obtain ⟨g, rfl⟩ := hcov.transitiveV (p.mapV v') ⟨v', rfl⟩ ⟨w', hw'⟩
    exact hcov.equivariantDeg g v'
  have horb := card_orbit_mul_card_vertexStabilizer α v' hfib_eq
  have hpos : 0 < Nat.card fib := by have : Nonempty fib := ⟨⟨v', rfl⟩⟩; exact Nat.card_pos
  exact Nat.mul_left_cancel hpos (hsum.symm.trans ((hcov.globalDeg (p.mapV v')).trans horb.symm))

/-- A harmonic $G$-cover has local degree `1` everywhere iff `α` is free on vertices. -/
theorem IsHarmonicCover.isFree_iff_isFreeAction [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) : (∀ v' : Γ'.V, deg v' = 1) ↔ IsFreeAction α := by
  have hsub : ∀ v' : Γ'.V, deg v' = 1 ↔ ∀ g : G, α g • v' = v' → g = 1 := by
    intro v'; rw [hcov.deg_eq_card_stabilizer v', Nat.card_eq_one_iff_exists]
    refine ⟨fun ⟨_, huniq⟩ g hg ↦ congrArg Subtype.val
        ((huniq ⟨g, hg⟩).trans (huniq ⟨1, by simp⟩).symm),
      fun hfix ↦ ⟨⟨1, by simp⟩, fun ⟨g, hg⟩ ↦ Subtype.ext (hfix g hg)⟩⟩
  refine ⟨fun hdeg g hg v' heq ↦ hg ((hsub v').mp (hdeg v') g heq),
    fun hfree v' ↦ (hsub v').mpr fun g hg ↦ by_contra fun hg1 ↦ hfree g hg1 v' hg⟩

/-- When every vertex of `Γ` has nonempty tangent set, `(Hom.IsFreeHarmonic p) ↔ IsFreeAction α`. -/
theorem IsHarmonicCover.isFreeHarmonic_iff_isFreeAction [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (hΓ : ∀ v : Γ.V, ((tangentSet Γ) v).Nonempty) :
    (Hom.IsFreeHarmonic p) ↔ IsFreeAction α := by
  rw [← hcov.isFree_iff_isFreeAction, Hom.isFreeHarmonic_iff]
  refine ⟨fun hfree v' ↦ hcov.harmonic.deg_unique_of_nonempty_tangentSet hfree (hΓ (p.mapV v')),
    fun hdeg ↦ ?_⟩
  have heq : deg = fun _ ↦ 1 := funext hdeg; exact heq ▸ hcov.harmonic

/-- When `Γ` is connected with at least one dart, `(Hom.IsFreeHarmonic p) ↔ IsFreeAction α`. -/
theorem IsHarmonicCover.isFreeHarmonic_iff_isFreeAction_of_connected
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (hΓ : Γ.Connected) (hne : Nonempty Γ.E) :
    (Hom.IsFreeHarmonic p) ↔ IsFreeAction α :=
  hcov.isFreeHarmonic_iff_isFreeAction (Connected.nonempty_tangentSet hΓ hne)

private theorem quotientProj_mapV_eq_iff (α : G →* Γ'.Aut)
    (hnoInv : ∀ (g : G) (e : Γ'.E), α g • e ≠ Γ'.rev e) (x y : Γ'.V) :
    (Γ'.quotientProj α hnoInv).mapV x = (Γ'.quotientProj α hnoInv).mapV y ↔
      ∃ g : G, α g • x = y := by
  rw [quotientProj_def]
  exact (Quotient.eq (r := Γ'.orbitSetoidV α)).trans (Γ'.orbitSetoidV_rel_iff α x y)

private theorem quotientProj_mapE_eq_iff (α : G →* Γ'.Aut)
    (hnoInv : ∀ (g : G) (e : Γ'.E), α g • e ≠ Γ'.rev e) (d₁ d₂ : Γ'.E) :
    (Γ'.quotientProj α hnoInv).mapE d₁ = (Γ'.quotientProj α hnoInv).mapE d₂ ↔
      ∃ g : G, α g • d₁ = d₂ := by
  rw [quotientProj_def]
  exact (Quotient.eq (r := Γ'.orbitSetoidE α)).trans (Γ'.orbitSetoidE_rel_iff α d₁ d₂)

private theorem eq_of_smulEdge_eq {α : G →* Γ'.Aut} (hnoInv : IsInversionFreeAction α)
    (hedgeFree : IsEdgeFreeAction α) {e : Γ'.Edge} {g k : G}
    (hg : smulEdge (α g) e = smulEdge (α k) e) : k = g := by
  have hfix : smulEdge (α (g⁻¹ * k)) e = e := by
    rw [map_mul, smulEdge_mul, ← hg, ← smulEdge_mul, ← map_mul, inv_mul_cancel,
      map_one, smulEdge_one]
  by_contra hne
  exact ((isEdgeFreeAction_iff_smulEdge hnoInv).mp hedgeFree)
    (g⁻¹ * k) (fun h1 ↦ hne (eq_of_inv_mul_eq_one h1).symm) e hfix

private noncomputable def localDartStabilizerEquiv (α : G →* Γ'.Aut)
    (hnoInv : IsInversionFreeAction α) (hedgeFree : IsEdgeFreeAction α)
    (v' : Γ'.V) (h₀ : (Γ'.orbitQuotientGraph α hnoInv).E)
    (hh₀ : (Γ'.orbitQuotientGraph α hnoInv).src h₀ = (Γ'.quotientProj α hnoInv).mapV v') :
    (vertexStabilizer (Γ := Γ')) α v' ≃
      {h' : Γ'.E // Γ'.src h' = v' ∧ (Γ'.quotientProj α hnoInv).mapE h' = h₀} := by
  classical
  have hex : ∃ h₁ : Γ'.E, Γ'.src h₁ = v' ∧ (Γ'.quotientProj α hnoInv).mapE h₁ = h₀ := by
    obtain ⟨d₀, hd₀⟩ := Γ'.quotientProj_mapE_surjective α hnoInv h₀
    have hsrc : (Γ'.quotientProj α hnoInv).mapV (Γ'.src d₀) =
        (Γ'.quotientProj α hnoInv).mapV v' := by
      rw [← (Γ'.quotientProj α hnoInv).map_src d₀, hd₀, hh₀]
    obtain ⟨g, hg⟩ := (quotientProj_mapV_eq_iff α hnoInv (Γ'.src d₀) v').mp hsrc
    exact ⟨α g • d₀, by rw [Aut.src_smul, hg],
      by rw [Γ'.quotientProj_mapE_smul α (fun k e ↦ hnoInv k e) g d₀, hd₀]⟩
  let h₁ : Γ'.E := Classical.choose hex
  have hh₁ : Γ'.src h₁ = v' ∧ (Γ'.quotientProj α hnoInv).mapE h₁ = h₀ := Classical.choose_spec hex
  refine Equiv.ofBijective
    (fun s ↦ ⟨α s.1 • h₁,
      by rw [Aut.src_smul, hh₁.1, ((mem_vertexStabilizer_iff (Γ := Γ')) α v' s.1).mp s.2],
      by rw [Γ'.quotientProj_mapE_smul α (fun k e ↦ hnoInv k e) s.1 h₁, hh₁.2]⟩)
    ⟨fun s₁ s₂ hs ↦ ?_, fun ⟨h', hh'_src, hh'_map⟩ ↦ ?_⟩
  · apply Subtype.ext
    have heq : α (s₂.1⁻¹ * s₁.1) • h₁ = h₁ := by
      rw [map_mul, mul_smul, Subtype.mk.inj hs, map_inv, inv_smul_smul]
    by_contra hne
    exact hedgeFree (s₂.1⁻¹ * s₁.1) (fun h1 ↦ hne (eq_of_inv_mul_eq_one h1).symm) h₁ heq
  · obtain ⟨g, hg⟩ := (quotientProj_mapE_eq_iff α hnoInv h₁ h').mp (hh₁.2.trans hh'_map.symm)
    have hstab : g ∈ (vertexStabilizer (Γ := Γ')) α v' := by
      rw [mem_vertexStabilizer_iff]; nth_rw 1 [← hh₁.1]; rw [← Aut.src_smul, hg, hh'_src]
    exact ⟨⟨g, hstab⟩, Subtype.ext hg⟩

/-- Any inversion-free, edge-free action `α : G →* Γ'.Aut` on a finite Serre graph induces a
harmonic $G$-cover `Γ'.quotientProj α hnoInv` with local degrees
`deg v' = Nat.card ((vertexStabilizer (Γ := Γ')) α v')`. -/
theorem isHarmonicCover_quotientProj [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    (α : G →* Γ'.Aut) (hnoInv : IsInversionFreeAction α) (hedgeFree : IsEdgeFreeAction α) :
    IsHarmonicCover (Γ'.quotientProj α hnoInv)
      (fun v' ↦ Nat.card ((vertexStabilizer (Γ := Γ')) α v')) α where
  harmonic :=
    { pos_deg := fun _ ↦ Nat.card_pos
      local_balancing := fun v' h₀ hh₀ ↦
        (Nat.card_congr (localDartStabilizerEquiv α hnoInv hedgeFree v' h₀ hh₀)).symm }
  globalDeg := fun v ↦ by
    let _ : MulAction G Γ'.V := MulAction.compHom Γ'.V α
    obtain ⟨v₀', rfl⟩ := Γ'.quotientProj_mapV_surjective α hnoInv v
    let fib : Set Γ'.V :=
      {v' : Γ'.V | (Γ'.quotientProj α hnoInv).mapV v' = (Γ'.quotientProj α hnoInv).mapV v₀'}
    have hfib_eq : fib = MulAction.orbit G v₀' := by
      ext v'; refine ⟨fun hv' ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
      · obtain ⟨g, hg⟩ := (quotientProj_mapV_eq_iff α hnoInv v' v₀').mp hv'
        exact ⟨g⁻¹, by change α g⁻¹ • v₀' = v'; rw [← hg, map_inv, inv_smul_smul]⟩
      · subst hg; exact Γ'.quotientProj_mapV_smul α hnoInv g v₀'
    have hsum := sum_const_on_finite_fib fib
      (fun v' ↦ Nat.card (vertexStabilizer (Γ := Γ') α v')) v₀'
      fun w' hw' ↦ by
        obtain ⟨g, hg⟩ := hfib_eq ▸ hw'
        exact (Nat.card_congr (vertexStabilizerEquiv α hg.symm).toEquiv).symm
    exact hsum.trans (card_orbit_mul_card_vertexStabilizer α v₀' hfib_eq)
  equivariantV := fun g v' ↦ Γ'.quotientProj_mapV_smul α hnoInv g v'
  equivariantE := fun g e' ↦ Γ'.quotientProj_mapE_smul α hnoInv g e'
  equivariantDeg := fun g v' ↦
    (Nat.card_congr (vertexStabilizerEquiv α (rfl : α g • v' = α g • v')).toEquiv).symm
  transitiveV := fun _ v₁' v₂' ↦
    (quotientProj_mapV_eq_iff α hnoInv v₁'.1 v₂'.1).mp (v₁'.2.trans v₂'.2.symm)
  freeTransitiveE := fun _ e₁' e₂' ↦ by
    obtain ⟨d₁, hd₁⟩ := Γ'.edge_surjective e₁'.1; obtain ⟨d₂, hd₂⟩ := Γ'.edge_surjective e₂'.1
    rw [← hd₁, ← hd₂]
    have hquot : Hom.toEdge (Γ'.quotientProj α hnoInv) (Γ'.edge d₁) =
        Hom.toEdge (Γ'.quotientProj α hnoInv) (Γ'.edge d₂) := by
      rw [hd₁, hd₂]; exact e₁'.2.trans e₂'.2.symm
    rw [Hom.toEdge_edge, Hom.toEdge_edge,
      (Γ'.orbitQuotientGraph α hnoInv).edge_eq_iff] at hquot
    have hex : ∃ g : G, smulEdge (α g) (Γ'.edge d₁) = Γ'.edge d₂ := by
      rcases hquot with h | h
      · obtain ⟨g, hg⟩ := (quotientProj_mapE_eq_iff α hnoInv d₁ d₂).mp h
        exact ⟨g, by rw [smulEdge_edge, hg]⟩
      · have hrev : (Γ'.quotientProj α hnoInv).mapE d₁ =
            (Γ'.quotientProj α hnoInv).mapE (Γ'.rev d₂) := by
          rw [(Γ'.quotientProj α hnoInv).map_rev, h]
        obtain ⟨g, hg⟩ := (quotientProj_mapE_eq_iff α hnoInv d₁ (Γ'.rev d₂)).mp hrev
        exact ⟨g, by rw [smulEdge_edge, hg, Γ'.edge_rev]⟩
    obtain ⟨g, hg⟩ := hex
    exact ⟨g, hg, fun k hk ↦ eq_of_smulEdge_eq hnoInv hedgeFree (hg.trans hk.symm)⟩

/-- **Quotient Isomorphism of a Harmonic $G$-Cover**: any harmonic $G$-cover `p : Γ'.Hom Γ` induces
a canonical Serre-graph isomorphism `(Γ'.orbitQuotientGraph α ...).Iso Γ`. -/
noncomputable def IsHarmonicCover.quotientIso [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) :
    (Γ'.orbitQuotientGraph α (fun g e ↦ hcov.isInversionFreeAction g e)).Iso Γ := by
  let liftV : (Γ'.orbitQuotientGraph α (fun g e ↦ hcov.isInversionFreeAction g e)).V → Γ.V :=
    Quotient.lift p.mapV fun v₁' v₂' ⟨g, hg⟩ ↦ by rw [← hg, hcov.equivariantV]
  let liftE : (Γ'.orbitQuotientGraph α (fun g e ↦ hcov.isInversionFreeAction g e)).E → Γ.E :=
    Quotient.lift p.mapE fun e₁' e₂' ⟨g, hg⟩ ↦ by rw [← hg, hcov.equivariantE]
  refine
    { equivV := Equiv.ofBijective liftV
        ⟨fun x₁ x₂ hx ↦ by
          induction x₁ using Quotient.inductionOn with | _ v₁' => ?_
          induction x₂ using Quotient.inductionOn with | _ v₂' => ?_
          obtain ⟨g, hg⟩ := hcov.transitiveV (p.mapV v₁') ⟨v₁', rfl⟩ ⟨v₂', hx.symm⟩
          exact Quotient.sound ⟨g, hg⟩,
         fun v ↦ by obtain ⟨v', hv'⟩ := hcov.surjective_mapV v; exact ⟨Quotient.mk _ v', hv'⟩⟩
      equivE := Equiv.ofBijective liftE
        ⟨fun x₁ x₂ hx ↦ by
          induction x₁ using Quotient.inductionOn with | _ d₁' => ?_
          induction x₂ using Quotient.inductionOn with | _ d₂' => ?_
          have hmap : p.mapE d₁' = p.mapE d₂' := hx
          have htoEdge : (Hom.toEdge p) (Γ'.edge d₁') = (Hom.toEdge p) (Γ'.edge d₂') := by
            rw [Hom.toEdge_edge, Hom.toEdge_edge, hmap]
          obtain ⟨g, hg, _⟩ := hcov.freeTransitiveE ((Hom.toEdge p) (Γ'.edge d₁'))
            ⟨Γ'.edge d₁', rfl⟩ ⟨Γ'.edge d₂', htoEdge.symm⟩
          rw [smulEdge_edge, Γ'.edge_eq_iff] at hg
          rcases hg with h1 | h2
          · exact Quotient.sound ⟨g, h1⟩
          · exfalso; have hp := congrArg p.mapE h2
            rw [hcov.equivariantE, p.map_rev, hmap] at hp; exact Γ.rev_ne (p.mapE d₂') hp.symm,
         fun h ↦ by obtain ⟨h', hh'⟩ := hcov.surjective_mapE h; exact ⟨Quotient.mk _ h', hh'⟩⟩
      map_src := fun e₀ ↦ by
        induction e₀ using Quotient.inductionOn with | _ d' => ?_
        have hsrc := (Γ'.quotientProj α (fun g e ↦ hcov.isInversionFreeAction g e)).map_src d'
        rw [quotientProj_def] at hsrc
        change Γ.src (liftE (Quotient.mk (Γ'.orbitSetoidE α) d')) =
          liftV ((Γ'.orbitQuotientGraph α (fun g e ↦ hcov.isInversionFreeAction g e)).src
            (Quotient.mk (Γ'.orbitSetoidE α) d'))
        rw [hsrc]; exact p.map_src d'
      map_rev := fun e₀ ↦ by
        induction e₀ using Quotient.inductionOn with | _ d' => ?_
        have hrev := (Γ'.quotientProj α (fun g e ↦ hcov.isInversionFreeAction g e)).map_rev d'
        rw [quotientProj_def] at hrev
        change liftE ((Γ'.orbitQuotientGraph α (fun g e ↦ hcov.isInversionFreeAction g e)).rev
            (Quotient.mk (Γ'.orbitSetoidE α) d')) =
          Γ.rev (liftE (Quotient.mk (Γ'.orbitSetoidE α) d'))
        rw [← hrev]; exact p.map_rev d' }

@[simp, grind =] theorem IsHarmonicCover.quotientIso_equivV_mk
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (v' : Γ'.V) :
    hcov.quotientIso.equivV
      ((Γ'.quotientProj α (fun g e ↦ hcov.isInversionFreeAction g e)).mapV v') = p.mapV v' := by
  rw [quotientProj_def]; rfl

@[simp, grind =] theorem IsHarmonicCover.quotientIso_equivE_mk
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (e' : Γ'.E) :
    hcov.quotientIso.equivE
      ((Γ'.quotientProj α (fun g e ↦ hcov.isInversionFreeAction g e)).mapE e') = p.mapE e' := by
  rw [quotientProj_def]; rfl

@[simp, grind =] theorem IsHarmonicCover.quotientIso_comp_quotientProj
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) :
    TauCeti.SerreGraph.Hom.comp hcov.quotientIso.toHom
        (Γ'.quotientProj α (fun g e ↦ hcov.isInversionFreeAction g e)) = p := by
  apply TauCeti.SerreGraph.Hom.ext <;> ext x <;> simp

@[simp, grind =] theorem IsHarmonicCover.quotientIso_symm_comp_proj
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) :
    TauCeti.SerreGraph.Hom.comp hcov.quotientIso.symm.toHom p =
      Γ'.quotientProj α (fun g e ↦ hcov.isInversionFreeAction g e) := by
  apply TauCeti.SerreGraph.Hom.ext
  · ext v'
    rw [TauCeti.SerreGraph.Hom.comp_mapV, Function.comp_apply,
      TauCeti.SerreGraph.Iso.toHom_mapV, TauCeti.SerreGraph.Iso.symm_equivV]
    exact hcov.quotientIso.equivV.symm_apply_eq.mpr (hcov.quotientIso_equivV_mk v').symm
  · ext e'
    rw [TauCeti.SerreGraph.Hom.comp_mapE, Function.comp_apply,
      TauCeti.SerreGraph.Iso.toHom_mapE, TauCeti.SerreGraph.Iso.symm_equivE]
    exact hcov.quotientIso.equivE.symm_apply_eq.mpr (hcov.quotientIso_equivE_mk e').symm

end HarmonicCover

section CoverIsoAndDerived

variable {G : Type y} [Group G]

/-- A $G$-equivariant isomorphism of harmonic $G$-covers over `Γ`. -/
structure HarmonicCoverIso {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
    {Γ : SerreGraph.{u, v}}
    (p₁ : Γ₁.Hom Γ) (α₁ : G →* Γ₁.Aut) (p₂ : Γ₂.Hom Γ) (α₂ : G →* Γ₂.Aut) where
  /-- Underlying isomorphism of Serre graphs. -/
  toIso : Γ₁.Iso Γ₂
  /-- Compatibility with the covering projections onto `Γ`. -/
  comm_proj : TauCeti.SerreGraph.Hom.comp p₂ toIso.toHom = p₁
  /-- `G`-equivariance on vertices. -/
  equivariantV : ∀ (g : G) (v : Γ₁.V), toIso.equivV (α₁ g • v) = α₂ g • toIso.equivV v
  /-- `G`-equivariance on darts. -/
  equivariantE : ∀ (g : G) (e : Γ₁.E), toIso.equivE (α₁ g • e) = α₂ g • toIso.equivE e

namespace HarmonicCoverIso

variable {Γ₁ : SerreGraph.{u₁, v₁}} {Γ₂ : SerreGraph.{u₂, v₂}}
  {Γ₃ : SerreGraph.{w, x}} {Γ : SerreGraph.{u, v}}
variable {p₁ : Γ₁.Hom Γ} {α₁ : G →* Γ₁.Aut} {p₂ : Γ₂.Hom Γ} {α₂ : G →* Γ₂.Aut}
variable {p₃ : Γ₃.Hom Γ} {α₃ : G →* Γ₃.Aut}

@[ext]
theorem ext {φ ψ : HarmonicCoverIso p₁ α₁ p₂ α₂}
    (hV : φ.toIso.equivV = ψ.toIso.equivV) (hE : φ.toIso.equivE = ψ.toIso.equivE) :
    φ = ψ := by
  cases φ; cases ψ; congr
  exact TauCeti.SerreGraph.Iso.ext (DFunLike.congr_fun hV) (DFunLike.congr_fun hE)

@[simp, grind =] theorem mapV_equivV (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) (v : Γ₁.V) :
    p₂.mapV (φ.toIso.equivV v) = p₁.mapV v := by
  simpa using congrArg (fun f ↦ f.mapV v) φ.comm_proj

@[simp, grind =] theorem mapE_equivE (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) (e : Γ₁.E) :
    p₂.mapE (φ.toIso.equivE e) = p₁.mapE e := by
  simpa using congrArg (fun f ↦ f.mapE e) φ.comm_proj

@[simp, grind =] theorem equivV_smul (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) (g : G) (v : Γ₁.V) :
    φ.toIso.equivV (α₁ g • v) = α₂ g • φ.toIso.equivV v := φ.equivariantV g v

@[simp, grind =] theorem equivE_smul (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) (g : G) (e : Γ₁.E) :
    φ.toIso.equivE (α₁ g • e) = α₂ g • φ.toIso.equivE e := φ.equivariantE g e

/-- Reflexive isomorphism of a harmonic $G$-cover. -/
def refl (p : Γ₁.Hom Γ) (α : G →* Γ₁.Aut) : HarmonicCoverIso p α p α where
  toIso := TauCeti.SerreGraph.Iso.refl Γ₁
  comm_proj := by simp
  equivariantV _ _ := by rfl
  equivariantE _ _ := by rfl

@[simp, grind =] theorem refl_toIso (p : Γ₁.Hom Γ) (α : G →* Γ₁.Aut) :
    (refl p α).toIso = TauCeti.SerreGraph.Iso.refl Γ₁ := by rfl

/-- Inverse of an isomorphism of harmonic $G$-covers. -/
def symm (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) : HarmonicCoverIso p₂ α₂ p₁ α₁ where
  toIso := φ.toIso.symm
  comm_proj := by
    calc
      TauCeti.SerreGraph.Hom.comp p₁ φ.toIso.symm.toHom
          = TauCeti.SerreGraph.Hom.comp (TauCeti.SerreGraph.Hom.comp p₂ φ.toIso.toHom)
              φ.toIso.symm.toHom := by rw [φ.comm_proj]
      _ = TauCeti.SerreGraph.Hom.comp p₂
            (TauCeti.SerreGraph.Hom.comp φ.toIso.toHom φ.toIso.symm.toHom) :=
          (TauCeti.SerreGraph.Hom.comp_assoc _ φ.toIso.symm.toHom φ.toIso.toHom p₂).symm
      _ = p₂ := by rw [TauCeti.SerreGraph.Iso.toHom_comp_symm, TauCeti.SerreGraph.Hom.comp_id]
  equivariantV g v := by
    rw [TauCeti.SerreGraph.Iso.symm_equivV, Equiv.symm_apply_eq,
      φ.equivariantV, Equiv.apply_symm_apply]
  equivariantE g e := by
    rw [TauCeti.SerreGraph.Iso.symm_equivE, Equiv.symm_apply_eq,
      φ.equivariantE, Equiv.apply_symm_apply]

@[simp, grind =] theorem symm_toIso (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) :
    φ.symm.toIso = φ.toIso.symm := by rfl

@[simp, grind =] theorem symm_symm (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) :
    φ.symm.symm = φ := by ext <;> simp

/-- Composition of isomorphisms of harmonic $G$-covers (`φ` followed by `ψ`). -/
def trans (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) (ψ : HarmonicCoverIso p₂ α₂ p₃ α₃) :
    HarmonicCoverIso p₁ α₁ p₃ α₃ where
  toIso := φ.toIso.trans ψ.toIso
  comm_proj := by
    calc
      TauCeti.SerreGraph.Hom.comp p₃ (φ.toIso.trans ψ.toIso).toHom
          = TauCeti.SerreGraph.Hom.comp p₃
              (TauCeti.SerreGraph.Hom.comp ψ.toIso.toHom φ.toIso.toHom) := by
          rw [TauCeti.SerreGraph.Iso.trans_toHom]
      _ = TauCeti.SerreGraph.Hom.comp
            (TauCeti.SerreGraph.Hom.comp p₃ ψ.toIso.toHom) φ.toIso.toHom :=
          TauCeti.SerreGraph.Hom.comp_assoc _ φ.toIso.toHom ψ.toIso.toHom p₃
      _ = p₁ := by rw [ψ.comm_proj, φ.comm_proj]
  equivariantV g v := by simp [φ.equivariantV]
  equivariantE g e := by simp [φ.equivariantE]

@[simp, grind =] theorem trans_toIso (φ : HarmonicCoverIso p₁ α₁ p₂ α₂)
    (ψ : HarmonicCoverIso p₂ α₂ p₃ α₃) : (φ.trans ψ).toIso = φ.toIso.trans ψ.toIso := by rfl

@[simp, grind =] theorem refl_trans (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) :
    (refl p₁ α₁).trans φ = φ := by ext <;> simp

@[simp, grind =] theorem trans_refl (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) :
    φ.trans (refl p₂ α₂) = φ := by ext <;> simp

@[simp, grind =] theorem self_trans_symm (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) :
    φ.trans φ.symm = refl p₁ α₁ := by ext <;> simp

@[simp, grind =] theorem symm_trans_self (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) :
    φ.symm.trans φ = refl p₂ α₂ := by ext <;> simp

/-- Any $G$-cover isomorphism between harmonic $G$-covers preserves local degrees. -/
theorem deg_eq [Finite Γ₁.V] [Finite Γ₁.E] [Finite Γ₂.V] [Finite Γ₂.E] [Finite G]
    {deg₁ : Γ₁.V → ℕ} {deg₂ : Γ₂.V → ℕ}
    (h₁ : IsHarmonicCover p₁ deg₁ α₁) (h₂ : IsHarmonicCover p₂ deg₂ α₂)
    (φ : HarmonicCoverIso p₁ α₁ p₂ α₂) (v : Γ₁.V) : deg₂ (φ.toIso.equivV v) = deg₁ v := by
  rw [h₂.deg_eq_card_stabilizer, h₁.deg_eq_card_stabilizer]
  refine Nat.card_congr
    { toFun := fun g ↦ ⟨g.1, by
        rw [mem_vertexStabilizer_iff]; apply φ.toIso.equivV.injective; rw [φ.equivariantV]
        exact ((mem_vertexStabilizer_iff (Γ := Γ₂)) α₂ (φ.toIso.equivV v) g.1).mp g.2⟩
      invFun := fun g ↦ ⟨g.1, by
        rw [mem_vertexStabilizer_iff, ← φ.equivariantV,
          ((mem_vertexStabilizer_iff (Γ := Γ₁)) α₁ v g.1).mp g.2]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end HarmonicCoverIso

/-- Finite vertex type of a derived covering graph when both base vertices and group are finite. -/
instance instFiniteDerivedGraphV (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite G]
    {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) : Finite (Γ.derivedGraph ψ hψ).V := by
  rw [derivedGraph_V]; infer_instance

/-- Finite dart type of a derived covering graph when both base darts and group are finite. -/
instance instFiniteDerivedGraphE (Γ : SerreGraph.{u, v}) [Finite Γ.E] [Finite G]
    {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) : Finite (Γ.derivedGraph ψ hψ).E := by
  rw [derivedGraph_E]; infer_instance

/-- Every derived voltage covering `Γ.derivedProj hψ : (Γ.derivedGraph ψ hψ).Hom Γ` is a free
harmonic $G$-cover with respect to the deck action `Γ.derivedDeckHom hψ`. -/
theorem isHarmonicCover_derivedProj (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] [Finite G] {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) :
    IsHarmonicCover (Γ.derivedProj hψ) (fun _ ↦ 1) (Γ.derivedDeckHom hψ) where
  harmonic :=
    { pos_deg := fun _ ↦ Nat.one_pos
      local_balancing := fun ⟨g, v⟩ h hv ↦ by
        have hv' : Γ.src h = v := by simpa only [derivedProj_mapV] using hv
        have huniq : Unique {h' : (Γ.derivedGraph ψ hψ).E //
            (Γ.derivedGraph ψ hψ).src h' = (g, v) ∧ (Γ.derivedProj hψ).mapE h' = h} :=
          { default := ⟨(g, h), by simp [hv'], rfl⟩
            uniq := fun ⟨⟨g', d'⟩, hsrc, hmap⟩ ↦ by
              have hd' : d' = h := by simpa only [derivedProj_mapE] using hmap
              have hg' : g' = g := by
                have hs := congrArg Prod.fst hsrc; simpa only [derivedGraph_src] using hs
              subst hd'; subst hg'; rfl }
        exact Nat.card_unique }
  globalDeg := fun v ↦ by
    have hfin : {v' : (Γ.derivedGraph ψ hψ).V | (Γ.derivedProj hψ).mapV v' = v}.Finite :=
      Set.toFinite _
    let _ : Fintype {v' : (Γ.derivedGraph ψ hψ).V | (Γ.derivedProj hψ).mapV v' = v} :=
      Fintype.ofFinite _
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, smul_eq_mul, mul_one,
      Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
    symm
    exact Nat.card_congr
      { toFun := fun g ↦ ⟨(g, v), rfl⟩
        invFun := fun v' ↦ v'.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨g, u⟩, hu⟩ ↦ by have hu' : u = v := hu; subst hu'; rfl }
  equivariantV := fun g v' ↦ by simp
  equivariantE := fun g e' ↦ by simp
  equivariantDeg := fun _ _ ↦ rfl
  transitiveV := fun _ v₁' v₂' ↦
    (Γ.derivedProj_mapV_eq_iff_exists_deck hψ v₁'.1 v₂'.1).mp (v₁'.2.trans v₂'.2.symm)
  freeTransitiveE := fun _ e₁' e₂' ↦ by
    obtain ⟨⟨g₁, d₁⟩, hd₁⟩ := (Γ.derivedGraph ψ hψ).edge_surjective e₁'.1
    obtain ⟨⟨g₂, d₂⟩, hd₂⟩ := (Γ.derivedGraph ψ hψ).edge_surjective e₂'.1
    rw [← hd₁, ← hd₂]
    have hproj : Γ.edge d₁ = Γ.edge d₂ := by
      have h1 := e₁'.2; have h2 := e₂'.2
      rw [← hd₁, Hom.toEdge_edge, derivedProj_mapE] at h1
      rw [← hd₂, Hom.toEdge_edge, derivedProj_mapE] at h2
      exact h1.trans h2.symm
    have hex : ∃ g : G, smulEdge (Γ.derivedDeckHom hψ g) ((Γ.derivedGraph ψ hψ).edge (g₁, d₁)) =
        (Γ.derivedGraph ψ hψ).edge (g₂, d₂) := by
      rcases (Γ.edge_eq_iff d₁ d₂).mp hproj with rfl | hrev
      · exact ⟨g₂ * g₁⁻¹, by rw [smulEdge_edge, derivedDeckHom_smul_dart, inv_mul_cancel_right]⟩
      · refine ⟨(g₂ * ψ d₂) * g₁⁻¹, ?_⟩
        rw [smulEdge_edge, derivedDeckHom_smul_dart]; dsimp only
        rw [inv_mul_cancel_right, hrev, ← Γ.derivedGraph_rev ψ hψ (g₂, d₂),
          (Γ.derivedGraph ψ hψ).edge_rev]
    obtain ⟨g, hg⟩ := hex
    exact ⟨g, hg, fun k hk ↦ eq_of_smulEdge_eq (Γ.derivedDeckHom_smul_ne_rev hψ)
      (fun _ hh _ he ↦ hh (Γ.eq_one_of_derivedDeckHom_smul_dart_eq hψ he)) (hg.trans hk.symm)⟩

/-- **Trivial Harmonic $G$-Cover** `Γ × G → Γ`: the derived cover for the trivial gain assignment
`1 : Γ.E → G` is a free harmonic $G$-cover. -/
theorem trivialHarmonicCover (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E] [Finite G] :
    IsHarmonicCover (Γ.derivedProj (Γ.isGainAssignment_one (G := G))) (fun _ ↦ 1)
      (Γ.derivedDeckHom (Γ.isGainAssignment_one (G := G))) :=
  isHarmonicCover_derivedProj Γ Γ.isGainAssignment_one

end CoverIsoAndDerived

/-! ### Non-free degree-2 harmonic cover witness (banana over segment) -/

section Witnesses

/-- The 2-vertex 2-edge banana Serre graph: vertices `Bool`, darts `Bool × Bool` with
`src (v, k) = v` and `rev (v, k) = (!v, k)`. -/
@[expose] def bananaTwo : SerreGraph.{0, 0} where
  V := Bool
  E := Bool × Bool
  src e := e.1
  rev e := (!e.1, e.2)
  rev_rev := by intro ⟨v, k⟩; simp
  rev_ne := by intro ⟨v, k⟩ h; exact Bool.not_ne_self v (congrArg Prod.fst h)

/-- `bananaTwo` has finitely many vertices. -/
instance instFiniteBananaTwoV : Finite bananaTwo.V := inferInstanceAs (Finite Bool)

/-- `bananaTwo` has finitely many darts. -/
instance instFiniteBananaTwoE : Finite bananaTwo.E := inferInstanceAs (Finite (Bool × Bool))

/-- `Multiplicative (ZMod 2)` is finite. -/
local instance instFiniteMultZModTwoDefs : Finite (Multiplicative (ZMod 2)) :=
  Finite.of_equiv (ZMod 2) Multiplicative.ofAdd

@[simp, grind =] theorem bananaTwo_src (e : Bool × Bool) : bananaTwo.src e = e.1 := by rfl

@[simp, grind =] theorem bananaTwo_rev (e : Bool × Bool) : bananaTwo.rev e = (!e.1, e.2) := by rfl

@[simp, grind =] theorem bananaTwo_tgt (e : Bool × Bool) : bananaTwo.tgt e = !e.1 := by rfl

/-- `bananaTwo` is connected. -/
theorem bananaTwo_connected : bananaTwo.Connected := by
  rw [bananaTwo.connected_iff, bananaTwo.preconnected_iff]; refine ⟨⟨false⟩, fun a b ↦ ?_⟩
  by_cases hab : a = b
  · subst hab; exact ⟨.nil⟩
  · exact ⟨Quiver.Hom.toPath ⟨(a, false), rfl, by
      cases a <;> cases b <;> first | rfl | exact (hab rfl).elim⟩⟩

/-- `bananaTwo` has combinatorial genus `1`. -/
theorem bananaTwo_genus_eq_one : (genus bananaTwo) = 1 := by
  have hbool : Nat.card Bool = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool
  have hE : Nat.card bananaTwo.E = 4 := by
    change Nat.card (Bool × Bool) = 4; rw [Nat.card_prod, hbool]
  have hEdge : Nat.card bananaTwo.Edge = 2 := by
    have h := (card_E_eq_two_mul_card_edge bananaTwo); omega
  have hV : Nat.card bananaTwo.V = 2 := by change Nat.card Bool = 2; exact hbool
  rw [genus_def, hEdge, hV]

/-- `segment` has combinatorial genus `0`. -/
theorem segment_genus_eq_zero : (genus segment) = 0 := by
  have hbool : Nat.card Bool = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool
  have hE : Nat.card segment.E = 2 := by change Nat.card Bool = 2; exact hbool
  have hEdge : Nat.card segment.Edge = 1 := by
    have h := (card_E_eq_two_mul_card_edge segment); omega
  have hV : Nat.card segment.V = 2 := by change Nat.card Bool = 2; exact hbool
  rw [genus_def, hEdge, hV]

/-- Covering projection `bananaTwo → segment` fixing vertices and collapsing parallel edges. -/
def bananaTwoProj : bananaTwo.Hom segment where
  mapV := id
  mapE := Prod.fst
  map_src _ := by rfl
  map_rev _ := by rfl

@[simp, grind =] theorem bananaTwoProj_mapV (v : bananaTwo.V) : bananaTwoProj.mapV v = v := by rfl

@[simp, grind =] theorem bananaTwoProj_mapE (e : bananaTwo.E) : bananaTwoProj.mapE e = e.1 := by rfl

/-- Underlying dart permutation of `bananaTwoAction` for `g : Multiplicative (ZMod 2)`. -/
def zmodTwoBoolPerm (g : Multiplicative (ZMod 2)) : Equiv.Perm (Bool × Bool) :=
  if Multiplicative.toAdd g = 0 then Equiv.refl _
  else
    { toFun := fun e ↦ (e.1, !e.2)
      invFun := fun e ↦ (e.1, !e.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem zmodTwoBoolPerm_mul (g₁ g₂ : Multiplicative (ZMod 2)) :
    zmodTwoBoolPerm (g₁ * g₂) = zmodTwoBoolPerm g₁ * zmodTwoBoolPerm g₂ := by
  apply Equiv.Perm.ext; intro ⟨v, k⟩; simp only [Equiv.Perm.mul_apply]
  have hmul : Multiplicative.toAdd (g₁ * g₂) = Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ :=
    rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_eq_zero_or_one g₁.toAdd with h₁ | h₁ <;>
    rcases zmod_two_eq_zero_or_one g₂.toAdd with h₂ | h₂ <;>
    simp [zmodTwoBoolPerm, hmul, h₁, h₂, h11]

/-- The `ZMod 2`-action on `bananaTwo` fixing both vertices and swapping the two parallel edges. -/
def bananaTwoAction : Multiplicative (ZMod 2) →* bananaTwo.Aut where
  toFun g :=
    { equivV := Equiv.refl _
      equivE := zmodTwoBoolPerm g
      map_src := fun ⟨v, k⟩ ↦ by simp only [zmodTwoBoolPerm]; split_ifs <;> rfl
      map_rev := fun ⟨v, k⟩ ↦ by simp only [zmodTwoBoolPerm]; split_ifs <;> rfl }
  map_one' := by
    apply TauCeti.SerreGraph.Iso.ext
    · intro _; rfl
    · intro e; change zmodTwoBoolPerm 1 e = e; simp [zmodTwoBoolPerm]; rfl
  map_mul' g₁ g₂ := by
    apply TauCeti.SerreGraph.Iso.ext
    · intro _; rfl
    · intro e
      change (zmodTwoBoolPerm (g₁ * g₂)) e = (zmodTwoBoolPerm g₁) ((zmodTwoBoolPerm g₂) e)
      rw [zmodTwoBoolPerm_mul]; rfl

@[simp, grind =]
theorem bananaTwoAction_smul_vertex (g : Multiplicative (ZMod 2)) (v : bananaTwo.V) :
    bananaTwoAction g • v = v := by rw [Aut.smul_vertex_def]; rfl

/-- Swap the two parallel edges of `bananaTwo` at a dart `e`. -/
def bananaTwoFlip (e : bananaTwo.E) : bananaTwo.E := (e.1, !e.2)

@[simp, grind =] theorem bananaTwoFlip_fst (e : bananaTwo.E) : (bananaTwoFlip e).1 = e.1 := by rfl

@[simp, grind =] theorem bananaTwoFlip_snd (e : bananaTwo.E) : (bananaTwoFlip e).2 = !e.2 := by rfl

@[simp, grind =]
theorem bananaTwoAction_smul_dart (g : Multiplicative (ZMod 2)) (e : bananaTwo.E) :
    bananaTwoAction g • e = if Multiplicative.toAdd g = 0 then e else bananaTwoFlip e := by
  rw [Aut.smul_dart_def]; change zmodTwoBoolPerm g e = _; rw [zmodTwoBoolPerm]
  by_cases h : Multiplicative.toAdd g = 0
  · simp [h]; rfl
  · simp [h]; rfl

/-- Concrete non-free harmonic cover witness: `bananaTwoProj : bananaTwo.Hom segment` with
`G = Multiplicative (ZMod 2)` and local degree `2` at both vertices. -/
theorem isHarmonicCover_bananaTwo :
    IsHarmonicCover bananaTwoProj (fun _ ↦ 2) bananaTwoAction where
  harmonic :=
    { pos_deg := fun _ ↦ by decide
      local_balancing := fun v h hv ↦ by
        have hv' : (v : Bool) = (h : Bool) := hv.symm
        have hbool : Nat.card Bool = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool
        refine (Nat.card_congr
          { toFun := fun ⟨e, _⟩ ↦ e.2
            invFun := fun k ↦ ⟨((v, k) : bananaTwo.E), rfl, by exact hv'⟩
            left_inv := fun ⟨⟨v', k⟩, hsrc, _⟩ ↦ by
              have hv'' : v' = v := hsrc; subst hv''; rfl
            right_inv := fun _ ↦ rfl }).trans hbool }
  globalDeg := fun v ↦ by
    let v₀ : bananaTwo.V := v
    have hfib : {v' : bananaTwo.V | bananaTwoProj.mapV v' = v} = {v₀} := by ext _; exact Iff.rfl
    have hG : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
    rw [hfib, finsum_mem_singleton, hG]
  equivariantV := fun _ _ ↦ rfl
  equivariantE := fun g e ↦ by
    by_cases h : Multiplicative.toAdd g = 0 <;> simp [bananaTwoAction_smul_dart, h] <;> rfl
  equivariantDeg := fun _ _ ↦ rfl
  transitiveV := fun _ v₁' v₂' ↦
    ⟨1, by rw [bananaTwoAction_smul_vertex]; exact v₁'.2.trans v₂'.2.symm⟩
  freeTransitiveE := fun _ e₁' e₂' ↦ by
    obtain ⟨d₁, hd₁⟩ := bananaTwo.edge_surjective e₁'.1
    obtain ⟨d₂, hd₂⟩ := bananaTwo.edge_surjective e₂'.1
    rw [← hd₁, ← hd₂]
    have hv : d₁.1 = d₂.1 ∨ d₁.1 = !d₂.1 := by
      have h1 := e₁'.2; have h2 := e₂'.2
      rw [← hd₁, Hom.toEdge_edge, bananaTwoProj_mapE] at h1
      rw [← hd₂, Hom.toEdge_edge, bananaTwoProj_mapE] at h2
      exact (segment.edge_eq_iff d₁.1 d₂.1).mp (h1.trans h2.symm)
    have hex : ∃ g : Multiplicative (ZMod 2),
        smulEdge (bananaTwoAction g) (bananaTwo.edge d₁) = bananaTwo.edge d₂ := by
      by_cases hkk : d₁.2 = d₂.2
      · refine ⟨1, ?_⟩
        rcases hv with hv' | hrev
        · simp [Prod.ext hv' hkk]
        · rw [smulEdge_edge, bananaTwoAction_smul_dart]
          have h0 : Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 := by rfl
          simp only [h0, ↓reduceIte]
          have hd : d₁ = bananaTwo.rev d₂ := Prod.ext hrev hkk; rw [hd, bananaTwo.edge_rev]
      · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
        have h10 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 := by decide
        have hk : (!d₁.2) = d₂.2 := by revert hkk; cases d₁.2 <;> cases d₂.2 <;> simp
        rw [smulEdge_edge, bananaTwoAction_smul_dart]; simp only [h10, ↓reduceIte]
        rcases hv with hv' | hrev
        · exact congrArg bananaTwo.edge (Prod.ext hv' hk)
        · have hd : bananaTwoFlip d₁ = bananaTwo.rev d₂ := Prod.ext hrev hk
          rw [hd, bananaTwo.edge_rev]
    obtain ⟨g, hg⟩ := hex; refine ⟨g, hg, fun g' hg' ↦ ?_⟩
    have hdiff : smulEdge (bananaTwoAction (g⁻¹ * g')) (bananaTwo.edge d₁) = bananaTwo.edge d₁ := by
      rw [map_mul, smulEdge_mul, hg', ← hg, ← smulEdge_mul, ← map_mul,
        inv_mul_cancel, map_one, smulEdge_one]
    have hne_abs : Multiplicative.toAdd (g⁻¹ * g') ≠ 0 → False := fun hne ↦ by
      rw [smulEdge_edge, bananaTwoAction_smul_dart] at hdiff
      simp only [hne, ↓reduceIte] at hdiff; rw [bananaTwo.edge_eq_iff] at hdiff
      rcases hdiff with h | h <;> exact Bool.not_ne_self d₁.2 (by
        have hs := congrArg Prod.snd h; rw [bananaTwoFlip_snd] at hs; exact hs)
    have hto :
        Multiplicative.toAdd (g⁻¹ * g') =
          -Multiplicative.toAdd g + Multiplicative.toAdd g' := by rfl
    rcases zmod_two_eq_zero_or_one g.toAdd with ha | ha <;>
      rcases zmod_two_eq_zero_or_one g'.toAdd with hb | hb
    · exact Multiplicative.toAdd.injective (hb.trans ha.symm)
    · exact False.elim (hne_abs (by rw [hto, ha, hb]; decide))
    · exact False.elim (hne_abs (by rw [hto, ha, hb]; decide))
    · exact Multiplicative.toAdd.injective (hb.trans ha.symm)

/-- `bananaTwoAction` is not a free action on vertices. -/
theorem not_isFreeAction_bananaTwoAction : ¬ IsFreeAction bananaTwoAction := fun hfree ↦
  hfree (Multiplicative.ofAdd (1 : ZMod 2)) (by decide) false (bananaTwoAction_smul_vertex _ false)

/-- `bananaTwoProj` is not a free harmonic morphism. -/
theorem not_isFreeHarmonic_bananaTwoProj : ¬ (Hom.IsFreeHarmonic bananaTwoProj) := by
  intro hfree
  have h1 : (2 : ℕ) = 1 :=
    isHarmonicCover_bananaTwo.harmonic.deg_unique_of_nonempty_tangentSet hfree ⟨true, rfl⟩
  omega

end Witnesses

end PaperLib.HarmonicCover
