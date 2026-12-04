/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Combinatorics.Graph.Serre.Basic

/-!
# Dart Graphs with Semi-Edges, Fundamental Groupoids, and Voltage Coverings

General theory of dart graphs allowing semi-edges, loops, and parallel links, with morphisms,
right-acting automorphism groups, graph-homotopy fundamental groupoids, anti-multiplicative
voltage assignments, derived graphs, and Malnič's split-extension automorphism lifting theorem.

## Main declarations

* `PaperLib.Maniplex.DartGraph`, `PaperLib.Maniplex.DartGraph.tgt`,
  `PaperLib.Maniplex.DartGraph.IsSemiedge`, `PaperLib.Maniplex.DartGraph.IsLoopDart`,
  `PaperLib.Maniplex.DartGraph.IsLinkDart`,
  `PaperLib.Maniplex.DartGraph.isSemiedge_or_isLoopDart_or_isLinkDart`,
  `PaperLib.Maniplex.DartGraph.Edge`, `PaperLib.Maniplex.DartGraph.toEdge`,
  `PaperLib.Maniplex.DartGraph.ofSerreGraph`, `PaperLib.Maniplex.DartGraph.toSerreGraph`.
* `PaperLib.Maniplex.DartGraph.Hom`, `PaperLib.Maniplex.DartGraph.Iso`,
  `PaperLib.Maniplex.DartGraph.Aut`, `PaperLib.Maniplex.DartGraph.Hom.toIsoOfBijective`,
  `PaperLib.Maniplex.DartGraph.Aut.actV`, `PaperLib.Maniplex.DartGraph.Aut.actD`.
* `PaperLib.Maniplex.DartGraph.Path`, `PaperLib.Maniplex.DartGraph.Connected`,
  `PaperLib.Maniplex.DartGraph.ElementaryMove`, `PaperLib.Maniplex.DartGraph.PathHomotopic`,
  `PaperLib.Maniplex.DartGraph.FundGroupoid`, `PaperLib.Maniplex.DartGraph.FundGroup`,
  `PaperLib.Maniplex.DartGraph.FundGroup.conjMulEquiv`.
* `PaperLib.Maniplex.DartGraph.IsDartVoltage`, `PaperLib.Maniplex.DartGraph.pathVoltage`,
  `PaperLib.Maniplex.DartGraph.fundGroupoidVoltage`,
  `PaperLib.Maniplex.DartGraph.derivedGraph`, `PaperLib.Maniplex.DartGraph.derivedProj`,
  `PaperLib.Maniplex.DartGraph.liftPath`, `PaperLib.Maniplex.DartGraph.existsUnique_liftPath`,
  `PaperLib.Maniplex.DartGraph.deckAut`, `PaperLib.Maniplex.DartGraph.deckHom`.
* `PaperLib.Maniplex.DartGraph.liftedAutSubgroup`,
  `PaperLib.Maniplex.DartGraph.malnicLiftSection`,
  `PaperLib.Maniplex.DartGraph.malnicActionHom`,
  `PaperLib.Maniplex.DartGraph.malnicLiftedAutEquiv`,
  `PaperLib.Maniplex.DartGraph.malnic_split_lifting`.

## References

* A. Malnič, *Group actions, coverings and lifts of automorphisms*, Discrete Mathematics
  182 (1998), 203–218, DOI: 10.1016/s0012-365x(97)00141-6.
* A. Malnič, R. Nedela, M. Škoviera, *Lifting Graph Automorphisms by Voltage Assignments*,
  European Journal of Combinatorics 21 (2000), 927–947, DOI: 10.1006/eujc.2000.0390.
* J. R. Stallings, *Topology of finite graphs*, Inventiones mathematicae 71 (1983), 551–565,
  DOI: 10.1007/bf02095993.
-/

public section

universe u v w x y z

namespace PaperLib.Maniplex

/-! ### 1. Dart graphs, incidence, edge classification, and `TauCeti.SerreGraph` bridge -/

/-- A combinatorial dart graph allowing semi-edges, loops, and parallel links: vertices `V`,
darts `D`, source map `src : D → V`, and an involutive dart-reversal map `inv : D → D`. -/
@[ext]
structure DartGraph where
  /-- Vertex type. -/
  V : Type u
  /-- Dart (half-edge) type. -/
  D : Type v
  /-- Initial vertex (starting point) of a dart. -/
  src : D → V
  /-- Involutive dart reversal; fixed points are semi-edges. -/
  inv : D → D
  /-- Applying dart reversal twice returns the original dart. -/
  inv_inv : Function.Involutive inv

namespace DartGraph

section
variable (X : DartGraph.{u, v})

/-- Terminal vertex (endpoint) of a dart `d`, defined as `X.src (X.inv d)`. -/
@[expose] def tgt (d : X.D) : X.V := X.src (X.inv d)
theorem tgt_def (d : X.D) : X.tgt d = X.src (X.inv d) := rfl
@[simp, grind =] theorem inv_inv_apply (d : X.D) : X.inv (X.inv d) = d := X.inv_inv d
@[simp, grind =] theorem src_inv (d : X.D) : X.src (X.inv d) = X.tgt d := rfl
@[simp, grind =] theorem tgt_inv (d : X.D) : X.tgt (X.inv d) = X.src d := by
  simp only [tgt, X.inv_inv_apply]

/-- A dart `d` is a *semi-edge* if `X.inv d = d`. -/
@[expose] def IsSemiedge (d : X.D) : Prop := X.inv d = d
@[simp, grind =] theorem isSemiedge_iff (d : X.D) : X.IsSemiedge d ↔ X.inv d = d := Iff.rfl

/-- A dart `d` is a *loop dart* if `X.inv d ≠ d` and `X.src (X.inv d) = X.src d`. -/
@[expose] def IsLoopDart (d : X.D) : Prop := X.inv d ≠ d ∧ X.src (X.inv d) = X.src d
@[grind =] theorem isLoopDart_iff (d : X.D) :
    X.IsLoopDart d ↔ X.inv d ≠ d ∧ X.src (X.inv d) = X.src d := Iff.rfl

/-- A dart `d` is a *link dart* if `X.inv d ≠ d` and `X.src (X.inv d) ≠ X.src d`. -/
@[expose] def IsLinkDart (d : X.D) : Prop := X.inv d ≠ d ∧ X.src (X.inv d) ≠ X.src d
@[grind =] theorem isLinkDart_iff (d : X.D) :
    X.IsLinkDart d ↔ X.inv d ≠ d ∧ X.src (X.inv d) ≠ X.src d := Iff.rfl

/-- Trichotomy of darts: every dart is exclusively a semi-edge, a loop dart, or a link dart. -/
theorem isSemiedge_or_isLoopDart_or_isLinkDart (d : X.D) :
    X.IsSemiedge d ∨ X.IsLoopDart d ∨ X.IsLinkDart d := by
  classical
  by_cases hinv : X.inv d = d
  · exact Or.inl hinv
  · by_cases hsrc : X.src (X.inv d) = X.src d
    · exact Or.inr (Or.inl ⟨hinv, hsrc⟩)
    · exact Or.inr (Or.inr ⟨hinv, hsrc⟩)

/-- A semi-edge is not a loop dart. -/
theorem IsSemiedge.not_isLoopDart {d : X.D} (h : X.IsSemiedge d) : ¬ X.IsLoopDart d := fun l ↦ l.1 h
/-- A semi-edge is not a link dart. -/
theorem IsSemiedge.not_isLinkDart {d : X.D} (h : X.IsSemiedge d) : ¬ X.IsLinkDart d := fun l ↦ l.1 h
/-- A loop dart is not a link dart. -/
theorem IsLoopDart.not_isLinkDart {d : X.D} (h : X.IsLoopDart d) : ¬ X.IsLinkDart d :=
  fun l ↦ l.2 h.2

theorem isSemiedge_inv_iff (d : X.D) :
    X.IsSemiedge (X.inv d) ↔ X.IsSemiedge d := by simp [IsSemiedge, eq_comm]
theorem isLoopDart_inv_iff (d : X.D) :
    X.IsLoopDart (X.inv d) ↔ X.IsLoopDart d := by simp [IsLoopDart, eq_comm]
theorem isLinkDart_inv_iff (d : X.D) :
    X.IsLinkDart (X.inv d) ↔ X.IsLinkDart d := by simp [IsLinkDart, ne_comm]

/-- The geometric edges of `X`, namely the orbits of `X.D` under `X.inv`. -/
@[expose] def Edge : Type v := Quot fun d₁ d₂ : X.D ↦ d₂ = X.inv d₁
/-- Canonical projection sending a dart to its geometric edge. -/
@[expose] def toEdge (d : X.D) : X.Edge := Quot.mk _ d
@[simp, grind =] theorem toEdge_inv (d : X.D) : X.toEdge (X.inv d) = X.toEdge d :=
  Quot.sound (X.inv_inv_apply d).symm

/-- Two darts map to the same geometric edge iff they are equal or mutually inverse. -/
theorem toEdge_eq_iff {d₁ d₂ : X.D} : X.toEdge d₁ = X.toEdge d₂ ↔ d₁ = d₂ ∨ d₂ = X.inv d₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ rfl) (fun e ↦ e ▸ (X.toEdge_inv d₁).symm)⟩
  have heqv := Quot.eqvGen_exact h; clear h
  induction heqv with
  | rel _ _ hr => exact Or.inr hr
  | refl => exact Or.inl rfl
  | symm _ _ _ ih => rcases ih with rfl | rfl <;> simp
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | rfl <;> rcases ih₂ with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (X.inv_inv_apply _).symm]

/-- Descends an `inv`-invariant function on darts to geometric edges `X.Edge`. -/
@[expose] def liftEdge {β : Sort*} (f : X.D → β) (hf : ∀ d, f (X.inv d) = f d) :
    X.Edge → β := Quot.lift f fun d₁ _ h ↦ h ▸ (hf d₁).symm
@[simp, grind =] theorem liftEdge_toEdge {β : Sort*} (f : X.D → β)
    (hf : ∀ d, f (X.inv d) = f d) (d : X.D) : X.liftEdge f hf (X.toEdge d) = f d := rfl
end

section
/-- Views a `TauCeti.SerreGraph` as a `DartGraph` without semi-edges. -/
@[expose] def ofSerreGraph (Γ : TauCeti.SerreGraph.{u, v}) : DartGraph.{u, v} where
  V := Γ.V; D := Γ.E; src := Γ.src; inv := Γ.rev; inv_inv := Γ.rev_rev
/-- A dart graph built from a `TauCeti.SerreGraph` has no semi-edges. -/
theorem not_isSemiedge_ofSerreGraph (Γ : TauCeti.SerreGraph.{u, v}) (d : (ofSerreGraph Γ).D) :
    ¬ (ofSerreGraph Γ).IsSemiedge d := Γ.rev_ne d
/-- Converts a semi-edge-free dart graph into a `TauCeti.SerreGraph`. -/
@[expose] def toSerreGraph (X : DartGraph.{u, v}) (h : ∀ d : X.D, ¬ X.IsSemiedge d) :
    TauCeti.SerreGraph.{u, v} where
  V := X.V; E := X.D; src := X.src; rev := X.inv; rev_rev := X.inv_inv; rev_ne := h
/-- Round-tripping `Γ : TauCeti.SerreGraph` via `ofSerreGraph` and `toSerreGraph` is `Γ`. -/
theorem toSerreGraph_ofSerreGraph (Γ : TauCeti.SerreGraph.{u, v}) :
    (ofSerreGraph Γ).toSerreGraph (not_isSemiedge_ofSerreGraph Γ) = Γ := rfl
/-- Round-tripping a semi-edge-free `DartGraph` via `toSerreGraph` and `ofSerreGraph` is `X`. -/
theorem ofSerreGraph_toSerreGraph (X : DartGraph.{u, v}) (h : ∀ d : X.D, ¬ X.IsSemiedge d) :
    ofSerreGraph (X.toSerreGraph h) = X := rfl
end

/-! ### 2. Morphisms, isomorphisms, and right-acting automorphism group -/

section

/-- A homomorphism of dart graphs `X → Y` preserving `src` and `inv`. -/
@[ext]
structure Hom (X : DartGraph.{u, v}) (Y : DartGraph.{w, x}) where
  /-- Map on vertices. -/
  mapV : X.V → Y.V
  /-- Map on darts. -/
  mapD : X.D → Y.D
  /-- Preservation of dart sources. -/
  map_src : ∀ d : X.D, Y.src (mapD d) = mapV (X.src d)
  /-- Preservation of dart reversal. -/
  map_inv : ∀ d : X.D, mapD (X.inv d) = Y.inv (mapD d)

namespace Hom
attribute [simp, grind =] map_src map_inv
variable {X : DartGraph.{u, v}} {Y : DartGraph.{w, x}} {Z : DartGraph.{y, z}}

@[simp, grind =] theorem map_tgt (f : X.Hom Y) (d : X.D) :
    Y.tgt (f.mapD d) = f.mapV (X.tgt d) := by simp only [tgt, ← f.map_inv, f.map_src]
/-- Identity homomorphism of a dart graph `X`. -/
@[expose] def id (X : DartGraph.{u, v}) : X.Hom X where
  mapV := _root_.id; mapD := _root_.id; map_src := fun _ ↦ rfl; map_inv := fun _ ↦ rfl
/-- Composition `g.comp f : X → Z` of dart-graph homomorphisms (`f` followed by `g`). -/
@[expose] def comp (g : Y.Hom Z) (f : X.Hom Y) : X.Hom Z where
  mapV := g.mapV ∘ f.mapV; mapD := g.mapD ∘ f.mapD
  map_src d := by simp only [Function.comp_apply, g.map_src, f.map_src]
  map_inv d := by simp only [Function.comp_apply, f.map_inv, g.map_inv]

@[simp, grind =] theorem id_mapV (X : DartGraph.{u, v}) : (Hom.id X).mapV = _root_.id := rfl
@[simp, grind =] theorem id_mapD (X : DartGraph.{u, v}) : (Hom.id X).mapD = _root_.id := rfl
@[simp, grind =] theorem comp_mapV (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).mapV = g.mapV ∘ f.mapV := rfl
@[simp, grind =] theorem comp_mapD (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).mapD = g.mapD ∘ f.mapD := rfl
@[simp, grind =] theorem id_comp (f : X.Hom Y) : (Hom.id Y).comp f = f := by ext <;> rfl
@[simp, grind =] theorem comp_id (f : X.Hom Y) : f.comp (Hom.id X) = f := by ext <;> rfl
/-- Associativity of homomorphism composition. -/
theorem comp_assoc {W : DartGraph} (h : Z.Hom W) (g : Y.Hom Z) (f : X.Hom Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext <;> rfl
end Hom

/-- An isomorphism of dart graphs `X ≃ Y` consisting of bijections on vertices and darts
commuting with `src` and `inv`. -/
@[ext]
structure Iso (X : DartGraph.{u, v}) (Y : DartGraph.{w, x}) where
  /-- Equivalence on vertices. -/
  equivV : X.V ≃ Y.V
  /-- Equivalence on darts. -/
  equivD : X.D ≃ Y.D
  /-- Preservation of dart sources. -/
  map_src : ∀ d : X.D, Y.src (equivD d) = equivV (X.src d)
  /-- Preservation of dart reversal. -/
  map_inv : ∀ d : X.D, equivD (X.inv d) = Y.inv (equivD d)

namespace Iso
attribute [simp, grind =] map_src map_inv
variable {X : DartGraph.{u, v}} {Y : DartGraph.{w, x}} {Z : DartGraph.{y, z}}

@[simp, grind =] theorem map_tgt (φ : X.Iso Y) (d : X.D) :
    Y.tgt (φ.equivD d) = φ.equivV (X.tgt d) := by simp only [tgt, ← φ.map_inv, φ.map_src]
/-- The underlying homomorphism `X.Hom Y` of a graph isomorphism `φ : X.Iso Y`. -/
@[expose] def toHom (φ : X.Iso Y) : X.Hom Y where
  mapV := φ.equivV; mapD := φ.equivD; map_src := φ.map_src; map_inv := φ.map_inv
@[simp, grind =] theorem toHom_mapV (φ : X.Iso Y) (v : X.V) : φ.toHom.mapV v = φ.equivV v := rfl
@[simp, grind =] theorem toHom_mapD (φ : X.Iso Y) (d : X.D) : φ.toHom.mapD d = φ.equivD d := rfl
/-- Identity isomorphism of a dart graph `X`. -/
@[expose, refl] def refl (X : DartGraph.{u, v}) : X.Iso X where
  equivV := Equiv.refl X.V; equivD := Equiv.refl X.D
  map_src := fun _ ↦ rfl; map_inv := fun _ ↦ rfl
/-- Inverse of a dart-graph isomorphism. -/
@[expose, symm] def symm (φ : X.Iso Y) : Y.Iso X where
  equivV := φ.equivV.symm; equivD := φ.equivD.symm
  map_src d := by rw [Equiv.eq_symm_apply, ← φ.map_src, Equiv.apply_symm_apply]
  map_inv d := by rw [Equiv.symm_apply_eq, φ.map_inv, Equiv.apply_symm_apply]
/-- Composition of graph isomorphisms (`φ` followed by `ψ`). -/
@[expose, trans] def trans (φ : X.Iso Y) (ψ : Y.Iso Z) : X.Iso Z where
  equivV := φ.equivV.trans ψ.equivV; equivD := φ.equivD.trans ψ.equivD
  map_src d := by simp only [Equiv.trans_apply, φ.map_src, ψ.map_src]
  map_inv d := by simp only [Equiv.trans_apply, φ.map_inv, ψ.map_inv]

@[simp, grind =] theorem refl_toHom (X : DartGraph.{u, v}) : (refl X).toHom = Hom.id X := by
  ext <;> rfl
@[simp, grind =] theorem symm_symm (φ : X.Iso Y) : φ.symm.symm = φ := by ext <;> rfl
@[simp, grind =] theorem trans_toHom (φ : X.Iso Y) (ψ : Y.Iso Z) :
    (φ.trans ψ).toHom = ψ.toHom.comp φ.toHom := by ext <;> rfl
@[simp, grind =] theorem refl_trans (φ : X.Iso Y) : (refl X).trans φ = φ := by ext <;> rfl
@[simp, grind =] theorem trans_refl (φ : X.Iso Y) : φ.trans (refl Y) = φ := by ext <;> rfl
@[simp, grind =] theorem self_trans_symm (φ : X.Iso Y) : φ.trans φ.symm = refl X := by
  apply Iso.ext <;> ext x <;> simp [trans, symm, refl]
@[simp, grind =] theorem symm_trans_self (φ : X.Iso Y) : φ.symm.trans φ = refl Y := by
  apply Iso.ext <;> ext x <;> simp [trans, symm, refl]
end Iso

/-- Upgrades a homomorphism with bijective vertex and dart maps to an isomorphism `X.Iso Y`,
whose inverse `symm.toHom` is also a dart-graph homomorphism. -/
@[expose] noncomputable def Hom.toIsoOfBijective {X : DartGraph.{u, v}} {Y : DartGraph.{w, x}}
    (f : X.Hom Y) (hV : Function.Bijective f.mapV) (hD : Function.Bijective f.mapD) :
    X.Iso Y where
  equivV := Equiv.ofBijective f.mapV hV; equivD := Equiv.ofBijective f.mapD hD
  map_src := f.map_src; map_inv := f.map_inv
@[simp, grind =] theorem Hom.toIsoOfBijective_toHom {X : DartGraph.{u, v}}
    {Y : DartGraph.{w, x}} (f : X.Hom Y) (hV : Function.Bijective f.mapV)
    (hD : Function.Bijective f.mapD) : (f.toIsoOfBijective hV hD).toHom = f := by ext <;> rfl

/-- Automorphisms of a dart graph `X`, i.e., self-isomorphisms `X.Iso X`. -/
abbrev Aut (X : DartGraph.{u, v}) : Type (max u v) := X.Iso X

/-- Group structure on `X.Aut := X.Iso X` with **right-action composition**: `φ * ψ` applies `φ`
first and then `ψ`, so `(φ * ψ).equivV v = ψ.equivV (φ.equivV v)`. -/
instance instGroupAut {X : DartGraph.{u, v}} : Group X.Aut where
  one := Iso.refl X; mul := Iso.trans; inv := Iso.symm
  mul_assoc := fun _ _ _ ↦ rfl; one_mul := fun _ ↦ rfl; mul_one := fun _ ↦ rfl
  inv_mul_cancel := Iso.symm_trans_self

namespace Aut
variable {X : DartGraph.{u, v}}

/-- Evaluate an automorphism `φ : X.Aut` on a vertex `v : X.V` (right action `v ↦ v φ`). -/
@[expose] def actV (φ : X.Aut) (v : X.V) : X.V := φ.equivV v
/-- Evaluate an automorphism `φ : X.Aut` on a dart `d : X.D` (right action `d ↦ d φ`). -/
@[expose] def actD (φ : X.Aut) (d : X.D) : X.D := φ.equivD d

@[simp, grind =] theorem actV_one (v : X.V) : (1 : X.Aut).actV v = v := rfl
@[simp, grind =] theorem actV_mul (φ ψ : X.Aut) (v : X.V) :
    (φ * ψ).actV v = ψ.actV (φ.actV v) := rfl
@[simp, grind =] theorem actD_one (d : X.D) : (1 : X.Aut).actD d = d := rfl
@[simp, grind =] theorem actD_mul (φ ψ : X.Aut) (d : X.D) :
    (φ * ψ).actD d = ψ.actD (φ.actD d) := rfl
@[simp, grind =] theorem actV_inv_cancel (φ : X.Aut) (v : X.V) : φ.actV (φ⁻¹.actV v) = v :=
  φ.equivV.apply_symm_apply v
@[simp, grind =] theorem actV_cancel_inv (φ : X.Aut) (v : X.V) : φ⁻¹.actV (φ.actV v) = v :=
  φ.equivV.symm_apply_apply v
@[simp, grind =] theorem actD_inv_cancel (φ : X.Aut) (d : X.D) : φ.actD (φ⁻¹.actD d) = d :=
  φ.equivD.apply_symm_apply d
@[simp, grind =] theorem actD_cancel_inv (φ : X.Aut) (d : X.D) : φ⁻¹.actD (φ.actD d) = d :=
  φ.equivD.symm_apply_apply d
@[simp, grind =] theorem src_actD (φ : X.Aut) (d : X.D) :
    X.src (φ.actD d) = φ.actV (X.src d) := φ.map_src d
@[simp, grind =] theorem inv_actD (φ : X.Aut) (d : X.D) :
    X.inv (φ.actD d) = φ.actD (X.inv d) := (φ.map_inv d).symm
@[simp, grind =] theorem tgt_actD (φ : X.Aut) (d : X.D) :
    X.tgt (φ.actD d) = φ.actV (X.tgt d) := φ.map_tgt d
@[simp, grind =] theorem toHom_one : (1 : X.Aut).toHom = Hom.id X := by ext <;> rfl
@[simp, grind =] theorem toHom_mul (φ ψ : X.Aut) :
    (φ * ψ).toHom = ψ.toHom.comp φ.toHom := by ext <;> rfl

/-- Right action of `X.Aut` on vertices as a `MulAction X.Autᵐᵒᵖ X.V`. -/
instance instMulActionOpV : MulAction X.Autᵐᵒᵖ X.V where
  smul φ v := φ.unop.actV v; one_smul _ := rfl; mul_smul _ _ _ := rfl
/-- Right action of `X.Aut` on darts as a `MulAction X.Autᵐᵒᵖ X.D`. -/
instance instMulActionOpD : MulAction X.Autᵐᵒᵖ X.D where
  smul φ d := φ.unop.actD d; one_smul _ := rfl; mul_smul _ _ _ := rfl
end Aut

end

/-! ### 3. Paths, elementary graph moves, graph homotopy, and fundamental groupoid -/

section
variable (X : DartGraph.{u, v})

/-- Finite directed dart paths in `X` from vertex `u` to vertex `v`. -/
inductive Path (u : X.V) : X.V → Type (max u v)
  /-- Empty path at `u`. -/
  | nil : Path u u
  /-- Append a dart `d` from `v` to `w` onto a path from `u` to `v`. -/
  | cons {v w : X.V} (p : Path u v) (d : X.D) (hsrc : X.src d = v) (htgt : X.tgt d = w) :
      Path u w

namespace Path
variable {X}

/-- Single-dart path from `X.src d` to `X.tgt d`. -/
@[expose] def single (d : X.D) : X.Path (X.src d) (X.tgt d) := .cons .nil d rfl rfl
/-- Length (number of darts) of a path. -/
@[expose] def length {u : X.V} : ∀ {v : X.V}, X.Path u v → ℕ
  | _, .nil => 0 | _, .cons p _ _ _ => p.length + 1
@[simp, grind =] theorem length_nil (u : X.V) : (Path.nil : X.Path u u).length = 0 := rfl
@[simp, grind =] theorem length_cons {u v w : X.V} (p : X.Path u v) (d : X.D)
    (hsrc : X.src d = v) (htgt : X.tgt d = w) : (p.cons d hsrc htgt).length = p.length + 1 := rfl

/-- Concatenation `p.append q` of compatible paths. -/
@[expose] def append {u v : X.V} (p : X.Path u v) : ∀ {w : X.V}, X.Path v w → X.Path u w
  | _, .nil => p | _, .cons q d hsrc htgt => (p.append q).cons d hsrc htgt
@[simp, grind =] theorem append_nil {u v : X.V} (p : X.Path u v) : p.append .nil = p := rfl
@[simp, grind =] theorem nil_append {u v : X.V} (q : X.Path u v) :
    (Path.nil : X.Path u u).append q = q := by
  induction q with | nil => rfl | cons _ _ _ _ ih => simp only [append, ih]
@[simp, grind =] theorem append_cons {u v w z : X.V} (p : X.Path u v) (q : X.Path v w)
    (d : X.D) (hsrc : X.src d = w) (htgt : X.tgt d = z) :
    p.append (q.cons d hsrc htgt) = (p.append q).cons d hsrc htgt := rfl
/-- Associativity of path concatenation. -/
theorem append_assoc {u v w z : X.V} (p : X.Path u v) (q : X.Path v w) (r : X.Path w z) :
    (p.append q).append r = p.append (q.append r) := by
  induction r with | nil => rfl | cons _ _ _ _ ih => simp only [append, ih]
@[simp, grind =] theorem length_append {u v w : X.V} (p : X.Path u v) (q : X.Path v w) :
    (p.append q).length = p.length + q.length := by
  induction q with | nil => simp | cons _ _ _ _ ih => simp [ih, Nat.add_assoc]

/-- Reversal of a path `p : X.Path u v` to `X.Path v u`. -/
@[expose] def reverse {u : X.V} : ∀ {v : X.V}, X.Path u v → X.Path v u
  | _, .nil => .nil
  | _, .cons p d hsrc htgt =>
      (Path.cons .nil (X.inv d) (by simp [htgt]) (by simp [hsrc])).append p.reverse
@[simp, grind =] theorem reverse_nil (u : X.V) : (Path.nil : X.Path u u).reverse = .nil := rfl
@[simp, grind =] theorem reverse_cons {u v w : X.V} (p : X.Path u v) (d : X.D)
    (hsrc : X.src d = v) (htgt : X.tgt d = w) :
    (p.cons d hsrc htgt).reverse =
      (Path.cons .nil (X.inv d) (by simp [htgt]) (by simp [hsrc])).append p.reverse := rfl
@[simp, grind =] theorem reverse_append {u v w : X.V} (p : X.Path u v) (q : X.Path v w) :
    (p.append q).reverse = q.reverse.append p.reverse := by
  induction q with | nil => simp | cons _ _ _ _ ih => simp [ih, append_assoc]
@[simp, grind =] theorem reverse_reverse {u v : X.V} (p : X.Path u v) :
    p.reverse.reverse = p := by
  induction p with
  | nil => rfl
  | cons p d hsrc htgt ih =>
    simp only [reverse_cons, reverse_append, ih]
    change p.append ((Path.nil.cons (X.inv (X.inv d)) _ _).append .nil) = p.cons d hsrc htgt
    simp [X.inv_inv_apply]

/-- Push a path forward along a graph homomorphism `f : X.Hom Y`. -/
@[expose] def map {Y : DartGraph.{w, x}} (f : X.Hom Y) {u : X.V} :
    ∀ {v : X.V}, X.Path u v → Y.Path (f.mapV u) (f.mapV v)
  | _, .nil => .nil
  | _, .cons p d hsrc htgt => (p.map f).cons (f.mapD d) (by simp [hsrc]) (by simp [htgt])
@[simp, grind =] theorem map_nil {Y : DartGraph.{w, x}} (f : X.Hom Y) (u : X.V) :
    (Path.nil : X.Path u u).map f = .nil := rfl
@[simp, grind =] theorem map_cons {Y : DartGraph.{w, x}} (f : X.Hom Y) {u v w : X.V}
    (p : X.Path u v) (d : X.D) (hsrc : X.src d = v) (htgt : X.tgt d = w) :
    (p.cons d hsrc htgt).map f = (p.map f).cons (f.mapD d) (by simp [hsrc]) (by simp [htgt]) := rfl
@[simp, grind =] theorem map_append {Y : DartGraph.{w, x}} (f : X.Hom Y) {u v w : X.V}
    (p : X.Path u v) (q : X.Path v w) : (p.append q).map f = (p.map f).append (q.map f) := by
  induction q with | nil => rfl | cons _ _ _ _ ih => simp [ih]
@[simp, grind =] theorem map_reverse {Y : DartGraph.{w, x}} (f : X.Hom Y) {u v : X.V}
    (p : X.Path u v) : p.reverse.map f = (p.map f).reverse := by
  induction p with | nil => rfl | cons _ _ _ _ ih => simp [ih, f.map_inv]
@[simp, grind =] theorem map_id {u v : X.V} (p : X.Path u v) : p.map (Hom.id X) = p := by
  induction p with | nil => rfl | cons _ _ _ _ ih => simp [ih]

/-- Right action of an automorphism `φ : X.Aut` on paths `X.Path u v`. -/
@[expose] def actAut (φ : X.Aut) {u v : X.V} (p : X.Path u v) :
    X.Path (φ.actV u) (φ.actV v) := p.map φ.toHom
@[simp, grind =] theorem actAut_nil (φ : X.Aut) (u : X.V) :
    (Path.nil : X.Path u u).actAut φ = .nil := rfl
@[simp, grind =] theorem actAut_cons (φ : X.Aut) {u v w : X.V} (p : X.Path u v) (d : X.D)
    (hsrc : X.src d = v) (htgt : X.tgt d = w) : (p.cons d hsrc htgt).actAut φ =
      (p.actAut φ).cons (φ.actD d) (by simp [hsrc]) (by simp [htgt]) := rfl
@[simp, grind =] theorem actAut_one {u v : X.V} (p : X.Path u v) : p.actAut (1 : X.Aut) = p :=
  p.map_id
@[simp, grind =] theorem actAut_mul (φ ψ : X.Aut) {u v : X.V} (p : X.Path u v) :
    p.actAut (φ * ψ) = (p.actAut φ).actAut ψ := by
  induction p with
  | nil => rfl
  | cons _ _ _ _ ih => rw [actAut_cons, actAut_cons, actAut_cons, ih]; rfl
@[simp, grind =] theorem actAut_append (φ : X.Aut) {u v w : X.V} (p : X.Path u v)
    (q : X.Path v w) : (p.append q).actAut φ = (p.actAut φ).append (q.actAut φ) :=
  p.map_append φ.toHom q
@[simp, grind =] theorem actAut_reverse (φ : X.Aut) {u v : X.V} (p : X.Path u v) :
    p.reverse.actAut φ = (p.actAut φ).reverse := p.map_reverse φ.toHom

/-- Cast a path across endpoint equalities. -/
@[expose] def cast {u v u' v' : X.V} (hu : u = u') (hv : v = v') (p : X.Path u v) :
    X.Path u' v' := hu ▸ hv ▸ p
@[simp, grind =] theorem cast_rfl {u v : X.V} (p : X.Path u v) : p.cast rfl rfl = p := rfl
@[simp, grind =] theorem length_cast {u v u' v' : X.V} (hu : u = u') (hv : v = v')
    (p : X.Path u v) : (p.cast hu hv).length = p.length := by subst hu hv; rfl
theorem map_cast {Y : DartGraph.{w, x}} (f : X.Hom Y) {u v u' v' : X.V}
    (hu : u = u') (hv : v = v') (p : X.Path u v) :
    (p.cast hu hv).map f = (p.map f).cast (congrArg f.mapV hu) (congrArg f.mapV hv) := by
  subst hu hv; rfl
end Path

/-- A dart graph `X` is *connected* if `X.V` is nonempty and every two vertices are joined by a
path. -/
@[expose] def Connected (X : DartGraph.{u, v}) : Prop :=
  Nonempty X.V ∧ ∀ u v : X.V, Nonempty (X.Path u v)

/-- Connectedness holds once one vertex `u₀` reaches every vertex by a path. -/
theorem connected_of_forall_path {X : DartGraph.{u, v}} (u₀ : X.V)
    (h : ∀ v : X.V, Nonempty (X.Path u₀ v)) : X.Connected :=
  ⟨⟨u₀⟩, fun u v ↦ ⟨(h u).some.reverse.append (h v).some⟩⟩

/-- A vertex-surjective homomorphism preserves connectedness. -/
theorem Hom.connected_of_surjective {X : DartGraph.{u, v}} {Y : DartGraph.{w, x}}
    (f : X.Hom Y) (hf : Function.Surjective f.mapV) (hX : X.Connected) : Y.Connected := by
  refine ⟨⟨f.mapV hX.1.some⟩, fun u v ↦ ?_⟩
  obtain ⟨u₀, rfl⟩ := hf u; obtain ⟨v₀, rfl⟩ := hf v; obtain ⟨p⟩ := hX.2 u₀ v₀; exact ⟨p.map f⟩
end

section
variable (X : DartGraph.{u, v})

/-- An elementary graph move removing a consecutive pair `d` followed by `X.inv d`. -/
inductive ElementaryMove {u v : X.V} : X.Path u v → X.Path u v → Prop
  | remove {w z : X.V} (a : X.Path u w) (d : X.D) (hsrc : X.src d = w) (htgt : X.tgt d = z)
      (b : X.Path w v) : ElementaryMove (((a.cons d hsrc htgt).cons (X.inv d) (by simp [htgt])
        (by simp [hsrc])).append b) (a.append b)

/-- Graph-homotopy relation on `X.Path u v`: equivalence relation generated by inserting or
removing consecutive inverse darts `d` and `X.inv d`. -/
@[expose] def PathHomotopic {u v : X.V} : X.Path u v → X.Path u v → Prop :=
  Relation.EqvGen (ElementaryMove X)

variable {X}
@[refl] theorem PathHomotopic.refl {u v : X.V} (p : X.Path u v) : X.PathHomotopic p p :=
  Relation.EqvGen.refl p
@[symm] theorem PathHomotopic.symm {u v : X.V} {p q : X.Path u v} (h : X.PathHomotopic p q) :
    X.PathHomotopic q p := Relation.EqvGen.symm _ _ h
@[trans] theorem PathHomotopic.trans {u v : X.V} {p q r : X.Path u v}
    (h₁ : X.PathHomotopic p q) (h₂ : X.PathHomotopic q r) : X.PathHomotopic p r :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Cancelling a trailing pair `d, X.inv d` gives a graph-homotopic path. -/
theorem PathHomotopic.backtrack {u v w : X.V} (p : X.Path u v) (d : X.D)
    (hsrc : X.src d = v) (htgt : X.tgt d = w) :
    X.PathHomotopic ((p.cons d hsrc htgt).cons (X.inv d) (by simp [htgt]) (by simp [hsrc])) p :=
  Relation.EqvGen.rel _ _ (ElementaryMove.remove p d hsrc htgt .nil)

/-- Extending homotopic paths by the same dart preserves graph homotopy. -/
theorem PathHomotopic.cons {u v w : X.V} {p q : X.Path u v}
    (h : X.PathHomotopic p q) (d : X.D) (hsrc : X.src d = v) (htgt : X.tgt d = w) :
    X.PathHomotopic (p.cons d hsrc htgt) (q.cons d hsrc htgt) := by
  induction h with
  | rel _ _ hxy => cases hxy with | remove a d' hs ht b =>
    exact Relation.EqvGen.rel _ _ (ElementaryMove.remove a d' hs ht (b.cons d hsrc htgt))
  | refl => exact PathHomotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Prepending a fixed path `p` preserves graph homotopy. -/
theorem PathHomotopic.append_left {u v w : X.V} (p : X.Path u v) {q r : X.Path v w}
    (h : X.PathHomotopic q r) : X.PathHomotopic (p.append q) (p.append r) := by
  induction h with
  | rel _ _ hxy => cases hxy with | remove a d hs ht b =>
    rw [← Path.append_assoc, Path.append_cons, Path.append_cons, ← Path.append_assoc]
    exact Relation.EqvGen.rel _ _ (ElementaryMove.remove (p.append a) d hs ht b)
  | refl => exact PathHomotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Appending a fixed path `r` preserves graph homotopy. -/
theorem PathHomotopic.append_right {u v w : X.V} {p q : X.Path u v}
    (h : X.PathHomotopic p q) (r : X.Path v w) : X.PathHomotopic (p.append r) (q.append r) := by
  induction r with | nil => exact h | cons _ d hs ht ih => exact ih.cons d hs ht

/-- Graph homotopy is a congruence for path concatenation. -/
theorem PathHomotopic.append {u v w : X.V} {p₁ p₂ : X.Path u v} {q₁ q₂ : X.Path v w}
    (hp : X.PathHomotopic p₁ p₂) (hq : X.PathHomotopic q₁ q₂) :
    X.PathHomotopic (p₁.append q₁) (p₂.append q₂) := (hp.append_right q₁).trans (hq.append_left p₂)

/-- Graph homotopy is preserved by graph homomorphisms. -/
theorem PathHomotopic.map {Y : DartGraph.{w, x}} (f : X.Hom Y) {u v : X.V}
    {p q : X.Path u v} (h : X.PathHomotopic p q) : Y.PathHomotopic (p.map f) (q.map f) := by
  induction h with
  | rel _ _ hxy => cases hxy with | remove a d hs ht b =>
    simp only [Path.map_append, Path.map_cons]
    have hd := ElementaryMove.remove (a.map f) (f.mapD d)
      (by simp [hs]) ((f.map_tgt d).trans (congrArg f.mapV ht)) (b.map f)
    exact Relation.EqvGen.rel _ _ (by simpa only [f.map_inv] using hd)
  | refl => exact PathHomotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Concatenating a path with its reverse is graph-homotopic to `Path.nil`. -/
theorem PathHomotopic.append_reverse {u v : X.V} (p : X.Path u v) :
    X.PathHomotopic (p.append p.reverse) .nil := by
  induction p with
  | nil => exact PathHomotopic.refl _
  | cons p d hsrc htgt ih =>
    simp only [Path.reverse_cons]; rw [← Path.append_assoc]
    exact ((PathHomotopic.backtrack p d hsrc htgt).append_right p.reverse).trans ih

/-- Concatenating the reverse of a path with the path is graph-homotopic to `Path.nil`. -/
theorem PathHomotopic.reverse_append {u v : X.V} (p : X.Path u v) :
    X.PathHomotopic (p.reverse.append p) .nil := by
  simpa only [Path.reverse_reverse] using PathHomotopic.append_reverse p.reverse

/-- Reversing homotopic paths preserves graph homotopy. -/
theorem PathHomotopic.reverse {u v : X.V} {p q : X.Path u v} (h : X.PathHomotopic p q) :
    X.PathHomotopic p.reverse q.reverse := by
  have h1 : X.PathHomotopic p.reverse (p.reverse.append (q.append q.reverse)) := by
    simpa only [Path.append_nil] using (PathHomotopic.append_reverse q).symm.append_left p.reverse
  have h2 : X.PathHomotopic (p.reverse.append (q.append q.reverse)) q.reverse := by
    rw [← Path.append_assoc]; simpa only [Path.nil_append] using
      ((h.symm.append_left p.reverse).trans (PathHomotopic.reverse_append p)).append_right
        q.reverse
  exact h1.trans h2

/-- Setoid of paths from `u` to `v` under graph homotopy. -/
@[expose] def pathHomotopicSetoid (X : DartGraph.{u, v}) (u v : X.V) : Setoid (X.Path u v) where
  r := X.PathHomotopic; iseqv := ⟨PathHomotopic.refl, PathHomotopic.symm, PathHomotopic.trans⟩

/-- Fundamental groupoid `Π(X)`: morphisms `u → v` are homotopy classes of paths `u → v`. -/
@[expose] def FundGroupoid (X : DartGraph.{u, v}) (u v : X.V) : Type (max u v) :=
  Quotient (X.pathHomotopicSetoid u v)

namespace FundGroupoid
/-- Quotient projection sending a path to its homotopy class in `X.FundGroupoid u v`. -/
@[expose] def mk {u v : X.V} (p : X.Path u v) : X.FundGroupoid u v :=
  Quotient.mk (X.pathHomotopicSetoid u v) p
/-- Induction principle on `X.FundGroupoid u v` via path representatives. -/
@[elab_as_elim] theorem ind {u v : X.V} {P : X.FundGroupoid u v → Prop}
    (h : ∀ p : X.Path u v, P (mk p)) (w : X.FundGroupoid u v) : P w := Quotient.ind h w
theorem mk_eq_mk_iff {u v : X.V} (p q : X.Path u v) : mk p = mk q ↔ X.PathHomotopic p q :=
  Quotient.eq (r := X.pathHomotopicSetoid u v)
/-- Identity morphism in `X.FundGroupoid u u`. -/
@[expose] def id (u : X.V) : X.FundGroupoid u u := mk .nil
/-- Composition of compatible morphisms in the fundamental groupoid. -/
@[expose] def comp {u v w : X.V} :
    X.FundGroupoid u v → X.FundGroupoid v w → X.FundGroupoid u w :=
  Quotient.lift₂ (fun p q ↦ mk (p.append q)) fun _ _ _ _ hp hq ↦ Quotient.sound (hp.append hq)
@[simp, grind =] theorem mk_append {u v w : X.V} (p : X.Path u v) (q : X.Path v w) :
    mk (p.append q) = comp (mk p) (mk q) := rfl
/-- Inversion of a morphism in the fundamental groupoid via path reversal. -/
@[expose] def inv {u v : X.V} : X.FundGroupoid u v → X.FundGroupoid v u :=
  Quotient.lift (fun p ↦ mk p.reverse) fun _ _ h ↦ Quotient.sound h.reverse
@[simp, grind =] theorem mk_reverse {u v : X.V} (p : X.Path u v) :
    mk p.reverse = inv (mk p) := rfl
/-- Associativity of groupoid composition. -/
theorem comp_assoc {u v w z : X.V} (a : X.FundGroupoid u v) (b : X.FundGroupoid v w)
    (c : X.FundGroupoid w z) : comp (comp a b) c = comp a (comp b c) := by
  induction a using FundGroupoid.ind with | h p =>
  induction b using FundGroupoid.ind with | h q =>
  induction c using FundGroupoid.ind with | h r => exact Quotient.sound (by rw [Path.append_assoc])
@[simp, grind =] theorem id_comp {u v : X.V} (a : X.FundGroupoid u v) : comp (id u) a = a := by
  induction a using FundGroupoid.ind with | h p => exact Quotient.sound (by rw [Path.nil_append])
@[simp, grind =] theorem comp_id {u v : X.V} (a : X.FundGroupoid u v) : comp a (id v) = a := by
  induction a using FundGroupoid.ind with | h p => exact Quotient.sound (by rw [Path.append_nil])
@[simp, grind =] theorem comp_inv {u v : X.V} (a : X.FundGroupoid u v) : comp a (inv a) = id u := by
  induction a using FundGroupoid.ind with | h p =>
  exact Quotient.sound (PathHomotopic.append_reverse p)
@[simp, grind =] theorem inv_comp {u v : X.V} (a : X.FundGroupoid u v) : comp (inv a) a = id v := by
  induction a using FundGroupoid.ind with | h p =>
  exact Quotient.sound (PathHomotopic.reverse_append p)
@[simp, grind =] theorem inv_inv {u v : X.V} (a : X.FundGroupoid u v) : inv (inv a) = a := by
  induction a using FundGroupoid.ind with | h p =>
  exact Quotient.sound (by rw [Path.reverse_reverse])
/-- Functorial action of a graph homomorphism `f : X.Hom Y` on the fundamental groupoid. -/
@[expose] def map {Y : DartGraph.{w, x}} (f : X.Hom Y) {u v : X.V} :
    X.FundGroupoid u v → Y.FundGroupoid (f.mapV u) (f.mapV v) :=
  Quotient.lift (fun p ↦ mk (p.map f)) fun _ _ h ↦ Quotient.sound (h.map f)
@[simp, grind =] theorem map_mk {Y : DartGraph.{w, x}} (f : X.Hom Y) {u v : X.V}
    (p : X.Path u v) : map f (mk p) = mk (p.map f) := rfl
@[simp, grind =] theorem map_comp {Y : DartGraph.{w, x}} (f : X.Hom Y) {u v w : X.V}
    (a : X.FundGroupoid u v) (b : X.FundGroupoid v w) :
    map f (comp a b) = comp (map f a) (map f b) := by
  induction a using FundGroupoid.ind with | h p =>
  induction b using FundGroupoid.ind with | h q =>
  rw [← mk_append, map_mk, Path.map_append, mk_append, map_mk, map_mk]
end FundGroupoid

/-- Fundamental group `Π^u(X)` at vertex `u : X.V`. -/
abbrev FundGroup (X : DartGraph.{u, v}) (u : X.V) : Type (max u v) := X.FundGroupoid u u

namespace FundGroup
/-- Group structure on `X.FundGroup u` under `FundGroupoid.comp`. -/
instance instGroup (u : X.V) : Group (FundGroup X u) where
  mul := FundGroupoid.comp; one := FundGroupoid.id u; inv := FundGroupoid.inv
  mul_assoc := FundGroupoid.comp_assoc; one_mul := FundGroupoid.id_comp
  mul_one := FundGroupoid.comp_id; inv_mul_cancel := FundGroupoid.inv_comp

/-- Conjugation isomorphism `X.FundGroup v ≃* X.FundGroup u` along `W : X.FundGroupoid u v`. -/
@[expose] def conjMulEquiv {u v : X.V} (W : X.FundGroupoid u v) :
    FundGroup X v ≃* FundGroup X u where
  toFun γ := FundGroupoid.comp W (FundGroupoid.comp γ (FundGroupoid.inv W))
  invFun δ := FundGroupoid.comp (FundGroupoid.inv W) (FundGroupoid.comp δ W)
  left_inv γ := by
    dsimp only
    rw [FundGroupoid.comp_assoc W, ← FundGroupoid.comp_assoc W.inv W, FundGroupoid.inv_comp,
      FundGroupoid.id_comp, FundGroupoid.comp_assoc, FundGroupoid.inv_comp, FundGroupoid.comp_id]
  right_inv δ := by
    dsimp only
    rw [FundGroupoid.comp_assoc W.inv, ← FundGroupoid.comp_assoc W W.inv, FundGroupoid.comp_inv,
      FundGroupoid.id_comp, FundGroupoid.comp_assoc, FundGroupoid.comp_inv, FundGroupoid.comp_id]
  map_mul' γ₁ γ₂ := by
    change FundGroupoid.comp W (FundGroupoid.comp (FundGroupoid.comp γ₁ γ₂) W.inv) =
      FundGroupoid.comp (FundGroupoid.comp W (FundGroupoid.comp γ₁ W.inv))
        (FundGroupoid.comp W (FundGroupoid.comp γ₂ W.inv))
    rw [FundGroupoid.comp_assoc W,
      FundGroupoid.comp_assoc γ₁ W.inv (W.comp (FundGroupoid.comp γ₂ W.inv)),
      ← FundGroupoid.comp_assoc W.inv W, FundGroupoid.inv_comp, FundGroupoid.id_comp,
      ← FundGroupoid.comp_assoc γ₁ γ₂ W.inv]

@[simp, grind =] theorem conjMulEquiv_apply {u v : X.V} (W : X.FundGroupoid u v)
    (γ : FundGroup X v) :
    conjMulEquiv W γ = FundGroupoid.comp W (FundGroupoid.comp γ (FundGroupoid.inv W)) := rfl
@[simp, grind =] theorem conjMulEquiv_symm_apply {u v : X.V} (W : X.FundGroupoid u v)
    (δ : FundGroup X u) :
    (conjMulEquiv W).symm δ = FundGroupoid.comp (FundGroupoid.inv W) (FundGroupoid.comp δ W) := rfl
end FundGroup

end

/-! ### 4. Anti-multiplicative voltage assignments and derived graphs -/

section
variable (X : DartGraph.{u, v}) {G : Type w} [Group G]

/-- A dart labelling `ξ : X.D → G` is a *dart voltage assignment* if `ξ (X.inv d) = (ξ d)⁻¹`. -/
@[expose] def IsDartVoltage (ξ : X.D → G) : Prop := ∀ d : X.D, ξ (X.inv d) = (ξ d)⁻¹
theorem isDartVoltage_def (ξ : X.D → G) :
    X.IsDartVoltage ξ = ∀ d : X.D, ξ (X.inv d) = (ξ d)⁻¹ := rfl
@[grind =] theorem isDartVoltage_iff (ξ : X.D → G) :
    X.IsDartVoltage ξ ↔ ∀ d : X.D, ξ (X.inv d) = (ξ d)⁻¹ := Iff.rfl

/-- Anti-multiplicative path voltage `ξ(d₁ ⋯ d_k) = ξ(d_k) ⋯ ξ(d₁)`. -/
@[expose] def pathVoltage (ξ : X.D → G) {u : X.V} : ∀ {v : X.V}, X.Path u v → G
  | _, .nil => 1 | _, .cons p d _ _ => ξ d * pathVoltage ξ p
@[simp, grind =] theorem pathVoltage_nil (ξ : X.D → G) (u : X.V) :
    X.pathVoltage ξ (Path.nil : X.Path u u) = 1 := rfl
@[simp, grind =] theorem pathVoltage_cons (ξ : X.D → G) {u v w : X.V} (p : X.Path u v)
    (d : X.D) (hsrc : X.src d = v) (htgt : X.tgt d = w) :
    X.pathVoltage ξ (p.cons d hsrc htgt) = ξ d * X.pathVoltage ξ p := rfl
@[simp, grind =] theorem pathVoltage_single (ξ : X.D → G) (d : X.D) :
    X.pathVoltage ξ (Path.single d) = ξ d := by simp [Path.single]
@[simp, grind =] theorem pathVoltage_append (ξ : X.D → G) {u v w : X.V}
    (p : X.Path u v) (q : X.Path v w) :
    X.pathVoltage ξ (p.append q) = X.pathVoltage ξ q * X.pathVoltage ξ p := by
  induction q with | nil => simp | cons _ _ _ _ ih => simp [ih, mul_assoc]
theorem pathVoltage_reverse {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    {u v : X.V} (p : X.Path u v) : X.pathVoltage ξ p.reverse = (X.pathVoltage ξ p)⁻¹ := by
  induction p with
  | nil => simp
  | cons _ d _ _ ih =>
    simp only [Path.reverse_cons, pathVoltage_append, pathVoltage_cons, pathVoltage_nil,
      mul_one, ih, hξ d, mul_inv_rev]

/-- Path voltage is invariant under graph homotopy when `ξ` is a dart voltage assignment. -/
theorem pathVoltage_eq_of_pathHomotopic {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) {u v : X.V}
    {p q : X.Path u v} (h : X.PathHomotopic p q) : X.pathVoltage ξ p = X.pathVoltage ξ q := by
  induction h with
  | rel _ _ hxy => cases hxy with | remove => simp [hξ _]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Descent of a dart voltage assignment `ξ` to `X.FundGroupoid u v`. -/
@[expose] def fundGroupoidVoltage {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) {u v : X.V} :
    X.FundGroupoid u v → G :=
  Quotient.lift (X.pathVoltage ξ) fun _ _ h ↦ X.pathVoltage_eq_of_pathHomotopic hξ h
@[simp, grind =] theorem fundGroupoidVoltage_mk {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    {u v : X.V} (p : X.Path u v) :
    X.fundGroupoidVoltage hξ (FundGroupoid.mk p) = X.pathVoltage ξ p := rfl
@[simp, grind =] theorem fundGroupoidVoltage_id {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (u : X.V) : X.fundGroupoidVoltage hξ (FundGroupoid.id u) = 1 := rfl
@[simp, grind =] theorem fundGroupoidVoltage_comp {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    {u v w : X.V} (W₁ : X.FundGroupoid u v) (W₂ : X.FundGroupoid v w) :
    X.fundGroupoidVoltage hξ (FundGroupoid.comp W₁ W₂) =
      X.fundGroupoidVoltage hξ W₂ * X.fundGroupoidVoltage hξ W₁ := by
  induction W₁ using FundGroupoid.ind with | h p =>
  induction W₂ using FundGroupoid.ind with | h q =>
  rw [← FundGroupoid.mk_append, fundGroupoidVoltage_mk, fundGroupoidVoltage_mk,
    fundGroupoidVoltage_mk, pathVoltage_append]
@[simp, grind =] theorem fundGroupoidVoltage_inv {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    {u v : X.V} (W : X.FundGroupoid u v) :
    X.fundGroupoidVoltage hξ (FundGroupoid.inv W) = (X.fundGroupoidVoltage hξ W)⁻¹ := by
  induction W using FundGroupoid.ind with | h p =>
  rw [← FundGroupoid.mk_reverse, fundGroupoidVoltage_mk, fundGroupoidVoltage_mk,
    pathVoltage_reverse X hξ]

/-- Every anti-multiplicative map `η : ∀ {u v}, X.FundGroupoid u v → G` arises from the dart
voltage assignment `d ↦ η (FundGroupoid.mk (Path.single d))`. -/
theorem isDartVoltage_of_groupoid_antiMul (η : ∀ {u v : X.V}, X.FundGroupoid u v → G)
    (hη_comp : ∀ {u v w : X.V} (a : X.FundGroupoid u v) (b : X.FundGroupoid v w),
      η (FundGroupoid.comp a b) = η b * η a)
    (hη_id : ∀ u : X.V, η (FundGroupoid.id u) = 1) :
    X.IsDartVoltage (fun d ↦ η (FundGroupoid.mk (Path.single d))) ∧
      ∀ {u v : X.V} (p : X.Path u v),
        X.pathVoltage (fun d ↦ η (FundGroupoid.mk (Path.single d))) p = η (FundGroupoid.mk p) := by
  have hη_single : ∀ (d' : X.D) {u' v' : X.V} (hs : X.src d' = u') (ht : X.tgt d' = v'),
      η (FundGroupoid.mk (Path.cons .nil d' hs ht)) = η (FundGroupoid.mk (Path.single d')) := by
    intro d' u' v' hs ht; subst hs ht; rfl
  have hsingle_inv : ∀ d : X.D, FundGroupoid.comp (FundGroupoid.mk (Path.single d))
        (FundGroupoid.mk (Path.cons .nil (X.inv d) (X.src_inv d) (X.tgt_inv d))) =
      FundGroupoid.id (X.src d) := fun d ↦ by
    rw [← FundGroupoid.mk_append]; exact Quotient.sound (by
      change X.PathHomotopic _ _
      simpa only [Path.single, Path.append_cons, Path.append_nil] using
        PathHomotopic.backtrack (.nil : X.Path (X.src d) (X.src d)) d rfl rfl)
  refine ⟨fun d ↦ eq_inv_of_mul_eq_one_left (by
    dsimp only; rw [← hη_single (X.inv d) (X.src_inv d) (X.tgt_inv d), ← hη_comp,
      hsingle_inv d, hη_id]), fun {u v} p ↦ ?_⟩
  induction p with
  | nil => rw [pathVoltage_nil]; exact (hη_id u).symm
  | @cons v w p d hsrc htgt ih =>
    subst hsrc htgt; rw [pathVoltage_cons, ih]
    exact (hη_comp (FundGroupoid.mk p) (FundGroupoid.mk (Path.single d))).symm

/-- Constant-voltage path values are preserved by any graph homomorphism. -/
theorem pathVoltage_map_const (c : G) {Y : DartGraph.{x, y}} (f : X.Hom Y)
    {u v : X.V} (p : X.Path u v) :
    Y.pathVoltage (fun _ ↦ c) (p.map f) = X.pathVoltage (fun _ ↦ c) p := by
  induction p with | nil => rfl | cons _ _ _ _ ih => simp only [Path.map_cons, pathVoltage_cons, ih]

theorem pathVoltage_actAut_one {ξ : X.D → G} {u v : X.V} (p : X.Path u v) :
    X.pathVoltage ξ (p.actAut (1 : X.Aut)) = X.pathVoltage ξ p := by simp

/-- The derived graph `X^ξ` on `X.V × G` and `X.D × G` with `src (d, g) = (X.src d, g)` and
`inv (d, g) = (X.inv d, ξ d * g)`. -/
@[expose] def derivedGraph (ξ : X.D → G) (hξ : X.IsDartVoltage ξ) :
    DartGraph.{max u w, max v w} where
  V := X.V × G; D := X.D × G
  src dg := (X.src dg.1, dg.2); inv dg := (X.inv dg.1, ξ dg.1 * dg.2)
  inv_inv dg := Prod.ext (X.inv_inv_apply dg.1) (by simp [hξ dg.1])

@[simp, grind =] theorem derivedGraph_src (ξ : X.D → G) (hξ : X.IsDartVoltage ξ)
    (dg : X.D × G) : (X.derivedGraph ξ hξ).src dg = (X.src dg.1, dg.2) := rfl
@[simp, grind =] theorem derivedGraph_inv (ξ : X.D → G) (hξ : X.IsDartVoltage ξ)
    (dg : X.D × G) : (X.derivedGraph ξ hξ).inv dg = (X.inv dg.1, ξ dg.1 * dg.2) := rfl
@[simp, grind =] theorem derivedGraph_tgt (ξ : X.D → G) (hξ : X.IsDartVoltage ξ)
    (dg : X.D × G) : (X.derivedGraph ξ hξ).tgt dg = (X.tgt dg.1, ξ dg.1 * dg.2) := rfl
@[grind =] theorem derivedGraph_isSemiedge_iff {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (dg : X.D × G) : (X.derivedGraph ξ hξ).IsSemiedge dg ↔ X.IsSemiedge dg.1 ∧ ξ dg.1 = 1 := by
  change (X.inv dg.1, ξ dg.1 * dg.2) = dg ↔ X.IsSemiedge dg.1 ∧ ξ dg.1 = 1; rw [Prod.ext_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, mul_right_cancel (h2.trans (one_mul dg.2).symm)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h2, one_mul]⟩⟩

/-- Characterization of darts in `X.derivedGraph ξ hξ` with prescribed endpoints. -/
theorem derivedGraph_src_tgt_iff {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) (dg : X.D × G)
    (x y : X.V) (g₁ g₂ : G) :
    ((X.derivedGraph ξ hξ).src dg = (x, g₁) ∧ (X.derivedGraph ξ hξ).tgt dg = (y, g₂)) ↔
      (X.src dg.1 = x ∧ X.tgt dg.1 = y ∧ dg.2 = g₁ ∧ ξ dg.1 = g₂ * g₁⁻¹) := by
  simp only [derivedGraph_src, derivedGraph_tgt]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hs, ht, hg, hξg⟩ ↦ ?_⟩
  · rcases Prod.mk.inj h1 with ⟨hs, hg⟩; rcases Prod.mk.inj h2 with ⟨ht, hξg⟩
    exact ⟨hs, ht, hg, by subst hg; rw [← hξg, mul_inv_cancel_right]⟩
  · exact ⟨Prod.ext hs hg, Prod.ext ht (by rw [hg, hξg, inv_mul_cancel_right])⟩

/-- Canonical covering projection `(X.derivedGraph ξ hξ).Hom X` forgetting the group sheet. -/
@[expose] def derivedProj {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) :
    (X.derivedGraph ξ hξ).Hom X where
  mapV := Prod.fst; mapD := Prod.fst; map_src := fun _ ↦ rfl; map_inv := fun _ ↦ rfl
@[simp, grind =] theorem derivedProj_mapV {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) (vg : X.V × G) :
    (X.derivedProj hξ).mapV vg = vg.1 := rfl
@[simp, grind =] theorem derivedProj_mapD {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) (dg : X.D × G) :
    (X.derivedProj hξ).mapD dg = dg.1 := rfl

/-- Connectedness of `X.derivedGraph ξ hξ` implies connectedness of `X`. -/
theorem connected_of_derivedGraph_connected {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) : X.Connected :=
  (X.derivedProj hξ).connected_of_surjective (fun v ↦ ⟨(v, 1), rfl⟩) hconn

/-- Unique lift of `p : X.Path u v` to `X.derivedGraph ξ hξ` starting at `(u, g)`. -/
@[expose] def liftPath {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) {u : X.V} :
    ∀ {v : X.V} (p : X.Path u v) (g : G),
      (X.derivedGraph ξ hξ).Path (u, g) (v, X.pathVoltage ξ p * g)
  | _, .nil, g => @Path.cast (X.derivedGraph ξ hξ) (u, g) (u, g) (u, g)
      (u, X.pathVoltage ξ (Path.nil : X.Path u u) * g) rfl (Prod.ext rfl (one_mul g).symm) .nil
  | _, .cons p d hsrc htgt, g => (liftPath hξ p g).cons (d, X.pathVoltage ξ p * g)
      (Prod.ext hsrc rfl) (Prod.ext htgt (mul_assoc (ξ d) (X.pathVoltage ξ p) g).symm)
@[simp, grind =] theorem liftPath_length {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) {u v : X.V}
    (p : X.Path u v) (g : G) : (X.liftPath hξ p g).length = p.length := by
  induction p with
  | nil => rw [liftPath]; exact Path.length_cast _ _ _
  | cons _ _ _ _ ih =>
    rw [liftPath]; change (X.liftPath hξ _ g).length + 1 = _; rw [ih, Path.length_cons]
@[simp, grind =] theorem liftPath_map_derivedProj {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    {u v : X.V} (p : X.Path u v) (g : G) : (X.liftPath hξ p g).map (X.derivedProj hξ) = p := by
  induction p with
  | nil => rw [liftPath]; exact (Path.map_cast (X.derivedProj hξ) rfl _ .nil).trans rfl
  | cons p d hsrc htgt ih =>
    rw [liftPath]
    change ((X.liftPath hξ p g).map (X.derivedProj hξ)).cons d hsrc htgt = p.cons d hsrc htgt
    exact congrArg (fun r ↦ r.cons d hsrc htgt) ih

private theorem path_cons_eq_elim {u v₁ v₂ : X.V} {p₁ : X.Path u v₁} {p₂ : X.Path u v₂}
    {d₁ d₂ : X.D} {hs₁ : X.src d₁ = v₁} {hs₂ : X.src d₂ = v₂} {w : X.V}
    {ht₁ : X.tgt d₁ = w} {ht₂ : X.tgt d₂ = w}
    (h : p₁.cons d₁ hs₁ ht₁ = p₂.cons d₂ hs₂ ht₂) : ∃ _ : v₁ = v₂, p₁ ≍ p₂ ∧ d₁ = d₂ := by
  cases h; exact ⟨rfl, HEq.rfl, rfl⟩

private theorem eq_liftPath_aux {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    {x w : (X.derivedGraph ξ hξ).V} (q : (X.derivedGraph ξ hξ).Path x w) :
    ∀ {u v : X.V} (g : G) (p : X.Path u v) (hx : x = (u, g)) (hw : w.1 = v)
      (_ : (q.map (X.derivedProj hξ)).cast (congrArg Prod.fst hx) hw = p),
      w = (v, X.pathVoltage ξ p * g) ∧ HEq q (Path.cast hx.symm rfl (X.liftPath hξ p g)) := by
  induction q with
  | nil =>
    intro u v g p hx hw hmap; subst hx; cases hw
    have hp : (Path.nil : X.Path u u) = p := hmap; subst hp
    refine ⟨Prod.ext rfl (one_mul g).symm, ?_⟩
    change HEq (Path.nil : (X.derivedGraph ξ hξ).Path (u, g) (u, g))
      (X.liftPath hξ (Path.nil : X.Path u u) g); rw [liftPath]
    have hcast : ∀ {a b : (X.derivedGraph ξ hξ).V} (hb : a = b)
        (r : (X.derivedGraph ξ hξ).Path (u, g) a), HEq r (r.cast rfl hb) := by
      intro a b hb r; subst hb; exact HEq.rfl
    exact hcast _ .nil
  | @cons w₁ w₂ q₀ dg hsrc htgt ih =>
    intro u v g p hx hw hmap; subst hx
    rcases w₁ with ⟨v₁, g₁⟩; rcases w₂ with ⟨v₂, g₂⟩; change v₂ = v at hw; subst hw
    cases p with
    | nil => exact False.elim (Nat.succ_ne_zero _
        ((Path.length_cast rfl rfl _).symm.trans (congrArg Path.length hmap)))
    | @cons v₀ _ p₀ d hs₀ ht₀ =>
      change ((q₀.map (X.derivedProj hξ)).cons ((X.derivedProj hξ).mapD dg)
          (by rw [(X.derivedProj hξ).map_src, hsrc])
          (by rw [(X.derivedProj hξ).map_tgt, htgt]; rfl) : X.Path u v₂) =
        p₀.cons d hs₀ ht₀ at hmap
      obtain ⟨hv₁, hp₀_heq, hd_eq⟩ := path_cons_eq_elim X hmap
      have hv₁' : v₁ = v₀ := hv₁; subst hv₁'
      obtain ⟨hw₁, hq₀⟩ := ih g p₀ rfl rfl (eq_of_heq hp₀_heq)
      have hg₁ : g₁ = X.pathVoltage ξ p₀ * g := congrArg Prod.snd hw₁; subst hg₁
      have hq₀' : q₀ = X.liftPath hξ p₀ g := eq_of_heq hq₀; subst hq₀'
      rcases (dg : X.D × G) with ⟨d', g'⟩
      have hd' : d' = d := hd_eq; subst hd'
      have hg' : g' = X.pathVoltage ξ p₀ * g := congrArg Prod.snd hsrc; subst hg'
      have hg₂ : g₂ = X.pathVoltage ξ (p₀.cons d' hs₀ ht₀) * g := by
        simpa [mul_assoc] using (congrArg Prod.snd htgt).symm
      subst hg₂; exact ⟨rfl, heq_of_eq (by rw [liftPath]; rfl)⟩

/-- Uniqueness of path lifting in `X.derivedGraph ξ hξ`. -/
theorem eq_liftPath_of_map_derivedProj {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    {u v : X.V} (p : X.Path u v) (g : G) {w : X.V × G}
    (q : (X.derivedGraph ξ hξ).Path (u, g) w) (hw : w.1 = v)
    (hmap : (q.map (X.derivedProj hξ)).cast rfl hw = p) :
    (⟨w, q⟩ : Σ w : X.V × G, (X.derivedGraph ξ hξ).Path (u, g) w) =
      ⟨(v, X.pathVoltage ξ p * g), X.liftPath hξ p g⟩ := by
  obtain ⟨hw', hq'⟩ := eq_liftPath_aux X hξ q g p rfl hw hmap; exact Sigma.ext hw' hq'

/-- Existence and uniqueness of lifted paths in `X.derivedGraph ξ hξ`. -/
theorem existsUnique_liftPath {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    {u v : X.V} (p : X.Path u v) (g : G) :
    ∃! wq : Σ w : X.V × G, (X.derivedGraph ξ hξ).Path (u, g) w,
      ∃ hw : wq.1.1 = v, (wq.2.map (X.derivedProj hξ)).cast rfl hw = p := by
  refine ⟨⟨(v, X.pathVoltage ξ p * g), X.liftPath hξ p g⟩,
    ⟨rfl, X.liftPath_map_derivedProj hξ p g⟩, ?_⟩
  rintro ⟨w, q⟩ ⟨hw, hmap⟩; exact X.eq_liftPath_of_map_derivedProj hξ p g q hw hmap

/-- Right deck automorphism of `X.derivedGraph ξ hξ` acting on the right by `α : G`. -/
@[expose] def deckAut {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) (α : G) :
    (X.derivedGraph ξ hξ).Aut where
  equivV := ⟨fun vg ↦ (vg.1, vg.2 * α), fun vg ↦ (vg.1, vg.2 * α⁻¹),
    fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp [mul_assoc]),
    fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp [mul_assoc])⟩
  equivD := ⟨fun dg ↦ (dg.1, dg.2 * α), fun dg ↦ (dg.1, dg.2 * α⁻¹),
    fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp [mul_assoc]),
    fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp [mul_assoc])⟩
  map_src := fun _ ↦ rfl
  map_inv := fun ⟨d, g⟩ ↦ Prod.ext rfl (mul_assoc (ξ d) g α)

/-- Right deck action group homomorphism `G →* (X.derivedGraph ξ hξ).Aut`. -/
@[expose] def deckHom {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) :
    G →* (X.derivedGraph ξ hξ).Aut where
  toFun := X.deckAut hξ
  map_one' := Iso.ext (Equiv.ext fun ⟨_, _⟩ ↦ Prod.ext rfl (mul_one _))
    (Equiv.ext fun ⟨_, _⟩ ↦ Prod.ext rfl (mul_one _))
  map_mul' α β := Iso.ext (Equiv.ext fun ⟨_, _⟩ ↦ Prod.ext rfl (mul_assoc _ α β).symm)
    (Equiv.ext fun ⟨_, _⟩ ↦ Prod.ext rfl (mul_assoc _ α β).symm)

@[simp, grind =] theorem deckHom_actV {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) (α : G)
    (vg : X.V × G) : (X.deckHom hξ α).actV vg = (vg.1, vg.2 * α) := rfl
@[simp, grind =] theorem deckHom_actD {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) (α : G)
    (dg : X.D × G) : (X.deckHom hξ α).actD dg = (dg.1, dg.2 * α) := rfl
@[simp, grind =] theorem derivedProj_comp_deckHom {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (α : G) : (X.derivedProj hξ).comp (X.deckHom hξ α).toHom = X.derivedProj hξ := by ext <;> rfl

/-- Injectivity of `deckHom : G →* (X.derivedGraph ξ hξ).Aut` whenever `X.V` is nonempty. -/
theorem deckHom_injective {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) [Nonempty X.V] :
    Function.Injective (X.deckHom hξ) := by
  intro α β h; obtain ⟨v₀⟩ := ‹Nonempty X.V›
  simpa only [deckHom_actV, one_mul] using
    congrArg (fun φ : (X.derivedGraph ξ hξ).Aut ↦ (φ.actV (v₀, 1)).2) h

/-- Two vertices of `X.derivedGraph ξ hξ` lie in the same fiber iff in the same `G`-orbit. -/
theorem derivedProj_mapV_eq_iff_exists_deck {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (x y : (X.derivedGraph ξ hξ).V) : (X.derivedProj hξ).mapV x = (X.derivedProj hξ).mapV y ↔
      ∃ α : G, (X.deckHom hξ α).actV x = y := by
  refine ⟨fun hxy ↦ ⟨x.2⁻¹ * y.2, Prod.ext hxy (mul_inv_cancel_left x.2 y.2)⟩, ?_⟩
  rintro ⟨α, rfl⟩; rfl

/-- Characterization of connectedness of the derived graph `X.derivedGraph ξ hξ`. -/
theorem derivedGraph_connected_iff {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) :
    (X.derivedGraph ξ hξ).Connected ↔
      Nonempty X.V ∧ ∀ u v : X.V, ∀ g : G, ∃ p : X.Path u v, X.pathVoltage ξ p = g := by
  refine ⟨fun hconn ↦ ?_, fun ⟨⟨u₀⟩, hreach⟩ ↦ ?_⟩
  · refine ⟨⟨(hconn.1.some).1⟩, fun u v g ↦ ?_⟩
    obtain ⟨q⟩ := hconn.2 (u, 1) (v, g)
    have hq := X.eq_liftPath_of_map_derivedProj hξ (q.map (X.derivedProj hξ)) 1 q rfl rfl
    exact ⟨q.map (X.derivedProj hξ), (mul_one _).symm.trans (congrArg (fun s ↦ s.1.2) hq).symm⟩
  · refine connected_of_forall_path (u₀, 1) fun ⟨v, g⟩ ↦ ?_
    obtain ⟨p, hp⟩ := hreach u₀ v g
    exact ⟨@Path.cast (X.derivedGraph ξ hξ) (u₀, 1) (v, X.pathVoltage ξ p * 1) (u₀, 1) (v, g)
      rfl (Prod.ext rfl (by rw [hp, mul_one])) (X.liftPath hξ p 1)⟩
end

/-! ### 5. Malnič's split-extension automorphism lifting theorem -/

section
variable (X : DartGraph.{u, v}) {G : Type w} [Group G]

/-- An automorphism `φ` of `X.derivedGraph ξ hξ` *projects* to `τ : X.Aut` if
`(X.derivedProj hξ).comp φ.toHom = τ.toHom.comp (X.derivedProj hξ)`. -/
@[expose] def projectsTo {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (φ : (X.derivedGraph ξ hξ).Aut) (τ : X.Aut) : Prop :=
  (X.derivedProj hξ).comp φ.toHom = τ.toHom.comp (X.derivedProj hξ)

@[grind =] theorem projectsTo_iff {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (φ : (X.derivedGraph ξ hξ).Aut) (τ : X.Aut) : X.projectsTo hξ φ τ ↔
      (∀ v : X.V, ∀ g : G, (φ.actV (v, g)).1 = τ.actV v) ∧
        (∀ d : X.D, ∀ g : G, (φ.actD (d, g)).1 = τ.actD d) := by
  simp only [projectsTo, Hom.ext_iff, Hom.comp_mapV, Hom.comp_mapD]
  exact ⟨fun ⟨hV, hD⟩ ↦ ⟨fun v g ↦ congrFun hV (v, g), fun d g ↦ congrFun hD (d, g)⟩,
    fun ⟨hV, hD⟩ ↦ ⟨funext fun ⟨v, g⟩ ↦ hV v g, funext fun ⟨d, g⟩ ↦ hD d g⟩⟩

theorem projectsTo_one {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) : X.projectsTo hξ 1 1 := by
  rw [projectsTo_iff]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable {X} in
theorem projectsTo.mul {ξ : X.D → G} {hξ : X.IsDartVoltage ξ}
    {φ₁ φ₂ : (X.derivedGraph ξ hξ).Aut} {τ₁ τ₂ : X.Aut}
    (h₁ : X.projectsTo hξ φ₁ τ₁) (h₂ : X.projectsTo hξ φ₂ τ₂) :
    X.projectsTo hξ (φ₁ * φ₂) (τ₁ * τ₂) := by
  rw [projectsTo] at h₁ h₂ ⊢
  rw [Aut.toHom_mul, Aut.toHom_mul, ← Hom.comp_assoc, h₂, Hom.comp_assoc, h₁, ← Hom.comp_assoc]

variable {X} in
theorem projectsTo.inv {ξ : X.D → G} {hξ : X.IsDartVoltage ξ}
    {φ : (X.derivedGraph ξ hξ).Aut} {τ : X.Aut} (h : X.projectsTo hξ φ τ) :
    X.projectsTo hξ φ⁻¹ τ⁻¹ := by
  rw [projectsTo_iff] at h ⊢
  refine ⟨fun v g ↦ ?_, fun d g ↦ ?_⟩
  · let x : (X.derivedGraph ξ hξ).V := (v, g)
    have hv := h.1 (φ⁻¹.actV x).1 (φ⁻¹.actV x).2
    change (φ.actV (φ⁻¹.actV x)).1 = τ.actV (φ⁻¹.actV x).1 at hv; rw [Aut.actV_inv_cancel] at hv
    exact (Aut.actV_cancel_inv τ _).symm.trans (congrArg τ⁻¹.actV hv.symm)
  · let y : (X.derivedGraph ξ hξ).D := (d, g)
    have hd := h.2 (φ⁻¹.actD y).1 (φ⁻¹.actD y).2
    change (φ.actD (φ⁻¹.actD y)).1 = τ.actD (φ⁻¹.actD y).1 at hd; rw [Aut.actD_inv_cancel] at hd
    exact (Aut.actD_cancel_inv τ _).symm.trans (congrArg τ⁻¹.actD hd.symm)

/-- Any automorphism of `X.derivedGraph ξ hξ` projects to at most one automorphism of `X`. -/
theorem projectsTo_unique_proj {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    {φ : (X.derivedGraph ξ hξ).Aut} {τ₁ τ₂ : X.Aut}
    (h₁ : X.projectsTo hξ φ τ₁) (h₂ : X.projectsTo hξ φ τ₂) : τ₁ = τ₂ := by
  rw [projectsTo_iff] at h₁ h₂
  exact Iso.ext (Equiv.ext fun v ↦ (h₁.1 v 1).symm.trans (h₂.1 v 1))
    (Equiv.ext fun d ↦ (h₁.2 d 1).symm.trans (h₂.2 d 1))

private theorem actD_eq_of_projectsTo {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    {φ₁ φ₂ : (X.derivedGraph ξ hξ).Aut} {τ : X.Aut}
    (h₁ : X.projectsTo hξ φ₁ τ) (h₂ : X.projectsTo hξ φ₂ τ) (dg : (X.derivedGraph ξ hξ).D)
    (hsrc : φ₁.actV ((X.derivedGraph ξ hξ).src dg) =
      φ₂.actV ((X.derivedGraph ξ hξ).src dg)) : φ₁.actD dg = φ₂.actD dg := by
  rw [projectsTo_iff] at h₁ h₂; rcases (dg : X.D × G) with ⟨d, g⟩
  have hsnd := congrArg Prod.snd ((Aut.src_actD φ₁ (d, g)).trans
    (hsrc.trans (Aut.src_actD φ₂ (d, g)).symm))
  change (φ₁.actD (d, g)).2 = (φ₂.actD (d, g)).2 at hsnd
  exact Prod.ext ((h₁.2 d g).trans (h₂.2 d g).symm) hsnd

/-- On a connected derived graph, two lifts of `τ : X.Aut` agreeing at one vertex are equal. -/
theorem eq_of_projectsTo_of_actV_eq {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {φ₁ φ₂ : (X.derivedGraph ξ hξ).Aut} {τ : X.Aut}
    (h₁ : X.projectsTo hξ φ₁ τ) (h₂ : X.projectsTo hξ φ₂ τ)
    {x₀ : (X.derivedGraph ξ hξ).V} (hx : φ₁.actV x₀ = φ₂.actV x₀) : φ₁ = φ₂ := by
  have hV : ∀ x : (X.derivedGraph ξ hξ).V, φ₁.actV x = φ₂.actV x := by
    intro x; obtain ⟨q⟩ := hconn.2 x₀ x; induction q with
    | nil => exact hx
    | cons _ dg hsrc htgt ih =>
      have hd := X.actD_eq_of_projectsTo hξ h₁ h₂ dg (by rw [hsrc]; exact ih)
      rw [← htgt, ← Aut.tgt_actD φ₁, ← Aut.tgt_actD φ₂, hd]
  exact Iso.ext (Equiv.ext hV) (Equiv.ext fun dg ↦ X.actD_eq_of_projectsTo hξ h₁ h₂ dg (hV _))

/-- On a connected derived graph, every lift of `1 : X.Aut` is a deck automorphism. -/
theorem eq_deckHom_of_projectsTo_one {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected)
    {φ : (X.derivedGraph ξ hξ).Aut} (h : X.projectsTo hξ φ 1) : ∃ α : G, φ = X.deckHom hξ α := by
  let x₀ := hconn.1.some
  refine ⟨x₀.2⁻¹ * (φ.actV x₀).2, X.eq_of_projectsTo_of_actV_eq hξ hconn h ?_ (x₀ := x₀) ?_⟩
  · rw [projectsTo, X.derivedProj_comp_deckHom, Aut.toHom_one, Hom.id_comp]
  · have hfst := (X.projectsTo_iff hξ φ 1).mp h |>.1 x₀.1 x₀.2
    change (φ.actV x₀).1 = x₀.1 at hfst
    refine Prod.ext hfst ?_; change (φ.actV x₀).2 = x₀.2 * (x₀.2⁻¹ * (φ.actV x₀).2)
    rw [mul_inv_cancel_left]

/-- The subgroup of `(X.derivedGraph ξ hξ).Aut` of all automorphisms projecting into `A`. -/
@[expose] def liftedAutSubgroup {ξ : X.D → G} (hξ : X.IsDartVoltage ξ) (A : Subgroup X.Aut) :
    Subgroup (X.derivedGraph ξ hξ).Aut where
  carrier := {φ | ∃ τ ∈ A, X.projectsTo hξ φ τ}
  one_mem' := ⟨1, A.one_mem, X.projectsTo_one hξ⟩
  mul_mem' := by rintro _ _ ⟨_, h₁, p₁⟩ ⟨_, h₂, p₂⟩; exact ⟨_, A.mul_mem h₁ h₂, p₁.mul p₂⟩
  inv_mem' := by rintro _ ⟨_, h, p⟩; exact ⟨_, A.inv_mem h, p.inv⟩

@[grind =] theorem mem_liftedAutSubgroup {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (A : Subgroup X.Aut) (φ : (X.derivedGraph ξ hξ).Aut) :
    φ ∈ X.liftedAutSubgroup hξ A ↔ ∃ τ ∈ A, X.projectsTo hξ φ τ := Iff.rfl

noncomputable section

private def witnessPath {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) (u v : X.V) (g : G) : X.Path u v :=
  ((X.derivedGraph_connected_iff hξ).mp hconn).2 u v g |>.choose

private theorem pathVoltage_witnessPath {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) (u v : X.V) (g : G) :
    X.pathVoltage ξ (witnessPath X hξ hconn u v g) = g :=
  ((X.derivedGraph_connected_iff hξ).mp hconn).2 u v g |>.choose_spec

private def malnicLiftV {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) (u₀ : X.V) (τ : X.Aut)
    (vg : (X.derivedGraph ξ hξ).V) : (X.derivedGraph ξ hξ).V :=
  (τ.actV vg.1, X.pathVoltage ξ ((witnessPath X hξ hconn u₀ vg.1 vg.2).actAut τ))

private def malnicLiftD {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) (u₀ : X.V) (τ : X.Aut)
    (dg : (X.derivedGraph ξ hξ).D) : (X.derivedGraph ξ hξ).D :=
  (τ.actD dg.1, (malnicLiftV X hξ hconn u₀ τ (X.src dg.1, dg.2)).2)

private def malnicActionFun {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) (u₀ : X.V) (τ : X.Aut) (n : G) : G :=
  X.pathVoltage ξ ((witnessPath X hξ hconn u₀ u₀ n).actAut τ⁻¹)

private theorem malnicLiftV_eq_of_path {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {Ω : Set X.V} {u₀ : X.V} (hu₀ : u₀ ∈ Ω)
    {A : Subgroup X.Aut} (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.Path u v, X.pathVoltage ξ W = 1 →
      ∀ τ ∈ A, X.pathVoltage ξ (W.actAut τ) = 1) {u : X.V} (hu : u ∈ Ω) {x : X.V}
    (W : X.Path u x) {τ : X.Aut} (hτ : τ ∈ A) :
    (malnicLiftV X hξ hconn u₀ τ (x, X.pathVoltage ξ W)).2 = X.pathVoltage ξ (W.actAut τ) := by
  let P₀ := witnessPath X hξ hconn u₀ x (X.pathVoltage ξ W)
  have hP₀ : X.pathVoltage ξ P₀ = X.pathVoltage ξ W :=
    pathVoltage_witnessPath X hξ hconn u₀ x (X.pathVoltage ξ W)
  have hact := h_triv u hu u₀ hu₀ (W.append P₀.reverse)
    (by simp [pathVoltage_append, pathVoltage_reverse X hξ, hP₀]) τ hτ
  simp only [Path.actAut_append, Path.actAut_reverse, pathVoltage_append,
    pathVoltage_reverse X hξ] at hact
  exact eq_of_inv_mul_eq_one hact

private theorem malnicLiftV_mul {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {Ω : Set X.V} {u₀ : X.V} (hu₀ : u₀ ∈ Ω)
    {A : Subgroup X.Aut} (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.Path u v, X.pathVoltage ξ W = 1 →
      ∀ τ ∈ A, X.pathVoltage ξ (W.actAut τ) = 1) {τ₁ τ₂ : X.Aut} (hτ₁ : τ₁ ∈ A) (hτ₂ : τ₂ ∈ A)
    (vg : (X.derivedGraph ξ hξ).V) : malnicLiftV X hξ hconn u₀ τ₂
      (malnicLiftV X hξ hconn u₀ τ₁ vg) = malnicLiftV X hξ hconn u₀ (τ₁ * τ₂) vg := by
  let P := witnessPath X hξ hconn u₀ vg.1 vg.2
  have hw := malnicLiftV_eq_of_path X hξ hconn hu₀ h_triv (hΩ_inv u₀ hu₀ τ₁ hτ₁) (P.actAut τ₁) hτ₂
  rw [← Path.actAut_mul] at hw; exact Prod.ext rfl hw

private theorem malnicLiftD_mul {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {Ω : Set X.V} {u₀ : X.V} (hu₀ : u₀ ∈ Ω)
    {A : Subgroup X.Aut} (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.Path u v, X.pathVoltage ξ W = 1 →
      ∀ τ ∈ A, X.pathVoltage ξ (W.actAut τ) = 1) {τ₁ τ₂ : X.Aut} (hτ₁ : τ₁ ∈ A) (hτ₂ : τ₂ ∈ A)
    (dg : (X.derivedGraph ξ hξ).D) : malnicLiftD X hξ hconn u₀ τ₂
      (malnicLiftD X hξ hconn u₀ τ₁ dg) = malnicLiftD X hξ hconn u₀ (τ₁ * τ₂) dg := by
  have hV := congrArg Prod.snd (malnicLiftV_mul X hξ hconn hu₀ hΩ_inv h_triv hτ₁ hτ₂
    (X.src dg.1, dg.2))
  refine Prod.ext rfl ?_; dsimp only [malnicLiftD, malnicLiftV] at hV ⊢; rw [Aut.src_actD]; exact hV

/-- Canonical splitting homomorphism `A →* (X.derivedGraph ξ hξ).Aut` of Malnič's
split-extension theorem, lifting every `τ ∈ A` and mapping `(u, 1) ↦ (τ.actV u, 1)` for all
`u ∈ Ω`. -/
def malnicLiftSection {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {Ω : Set X.V} (hΩ_ne : Ω.Nonempty)
    (A : Subgroup X.Aut) (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.Path u v, X.pathVoltage ξ W = 1 →
      ∀ τ ∈ A, X.pathVoltage ξ (W.actAut τ) = 1) : A →* (X.derivedGraph ξ hξ).Aut where
  toFun τ :=
    { equivV := ⟨malnicLiftV X hξ hconn hΩ_ne.some τ.1, malnicLiftV X hξ hconn hΩ_ne.some τ.1⁻¹,
        fun vg ↦ by
          rw [malnicLiftV_mul X hξ hconn hΩ_ne.some_mem hΩ_inv h_triv τ.2 (A.inv_mem τ.2),
            mul_inv_cancel]; exact Prod.ext rfl (by simp [malnicLiftV, pathVoltage_witnessPath]),
        fun vg ↦ by
          rw [malnicLiftV_mul X hξ hconn hΩ_ne.some_mem hΩ_inv h_triv (A.inv_mem τ.2) τ.2,
            inv_mul_cancel]; exact Prod.ext rfl (by simp [malnicLiftV, pathVoltage_witnessPath])⟩
      equivD := ⟨malnicLiftD X hξ hconn hΩ_ne.some τ.1, malnicLiftD X hξ hconn hΩ_ne.some τ.1⁻¹,
        fun dg ↦ by
          rw [malnicLiftD_mul X hξ hconn hΩ_ne.some_mem hΩ_inv h_triv τ.2 (A.inv_mem τ.2)]
          refine Prod.ext (Aut.actD_cancel_inv τ.1 dg.1) ?_; dsimp only [malnicLiftD, malnicLiftV]
          rw [mul_inv_cancel, pathVoltage_actAut_one, pathVoltage_witnessPath],
        fun dg ↦ by
          rw [malnicLiftD_mul X hξ hconn hΩ_ne.some_mem hΩ_inv h_triv (A.inv_mem τ.2) τ.2]
          refine Prod.ext (Aut.actD_inv_cancel τ.1 dg.1) ?_; dsimp only [malnicLiftD, malnicLiftV]
          rw [inv_mul_cancel, pathVoltage_actAut_one, pathVoltage_witnessPath]⟩
      map_src := fun ⟨d, g⟩ ↦ Prod.ext (τ.1.map_src d) rfl
      map_inv := fun ⟨d, g⟩ ↦ by
        refine Prod.ext (τ.1.map_inv d) ?_
        let P := witnessPath X hξ hconn hΩ_ne.some (X.src d) g
        have hP : X.pathVoltage ξ P = g :=
          pathVoltage_witnessPath X hξ hconn hΩ_ne.some (X.src d) g
        let P' : X.Path hΩ_ne.some (X.tgt d) := P.cons d rfl rfl
        have hL := malnicLiftV_eq_of_path X hξ hconn hΩ_ne.some_mem h_triv hΩ_ne.some_mem P' τ.2
        have hR := malnicLiftV_eq_of_path X hξ hconn hΩ_ne.some_mem h_triv hΩ_ne.some_mem P τ.2
        rw [show X.pathVoltage ξ P' = ξ d * g by simp [P', hP]] at hL; rw [hP] at hR
        change (malnicLiftV X hξ hconn hΩ_ne.some τ.1 (X.tgt d, ξ d * g)).2 =
          ξ (τ.1.actD d) * (malnicLiftV X hξ hconn hΩ_ne.some τ.1 (X.src d, g)).2
        rw [hL, hR, Path.actAut_cons, pathVoltage_cons] }
  map_one' := Iso.ext
    (Equiv.ext fun vg ↦ Prod.ext rfl (by
      change (malnicLiftV X hξ hconn hΩ_ne.some (1 : X.Aut) vg).2 = vg.2
      simp [malnicLiftV, pathVoltage_witnessPath]))
    (Equiv.ext fun dg ↦ Prod.ext rfl (by
      change (malnicLiftD X hξ hconn hΩ_ne.some (1 : X.Aut) dg).2 = dg.2
      simp [malnicLiftD, malnicLiftV, pathVoltage_witnessPath]))
  map_mul' τ₁ τ₂ := Iso.ext
    (Equiv.ext fun vg ↦ (malnicLiftV_mul X hξ hconn hΩ_ne.some_mem hΩ_inv h_triv
      τ₁.2 τ₂.2 vg).symm)
    (Equiv.ext fun dg ↦ (malnicLiftD_mul X hξ hconn hΩ_ne.some_mem hΩ_inv h_triv
      τ₁.2 τ₂.2 dg).symm)

/-- Each lifted automorphism `malnicLiftSection ... τ` projects to `τ`. -/
theorem malnicLiftSection_projectsTo {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {Ω : Set X.V} (hΩ_ne : Ω.Nonempty)
    (A : Subgroup X.Aut) (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.Path u v, X.pathVoltage ξ W = 1 →
      ∀ τ ∈ A, X.pathVoltage ξ (W.actAut τ) = 1) (τ : A) :
    X.projectsTo hξ (X.malnicLiftSection hξ hconn hΩ_ne A hΩ_inv h_triv τ) τ.1 := by
  rw [projectsTo_iff]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- For every `u ∈ Ω`, `malnicLiftSection ... τ` sends `(u, 1)` to `(τ.actV u, 1)`. -/
theorem malnicLiftSection_actV_one {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {Ω : Set X.V} (hΩ_ne : Ω.Nonempty)
    (A : Subgroup X.Aut) (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.Path u v, X.pathVoltage ξ W = 1 →
      ∀ τ ∈ A, X.pathVoltage ξ (W.actAut τ) = 1) (τ : A) {u : X.V} (hu : u ∈ Ω) :
    (X.malnicLiftSection hξ hconn hΩ_ne A hΩ_inv h_triv τ).actV (u, 1) = (τ.1.actV u, 1) := by
  have hnil := malnicLiftV_eq_of_path X hξ hconn hΩ_ne.some_mem h_triv hu (.nil : X.Path u u) τ.2
  change (τ.1.actV u, (malnicLiftV X hξ hconn hΩ_ne.some τ.1 (u, 1)).2) = (τ.1.actV u, 1)
  exact Prod.ext rfl (by simpa using hnil)

private theorem malnicActionFun_one {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) (u₀ : X.V) (n : G) :
    malnicActionFun X hξ hconn u₀ 1 n = n := by
  rw [malnicActionFun, inv_one, pathVoltage_actAut_one, pathVoltage_witnessPath]

private theorem malnicActionFun_mul {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {Ω : Set X.V} {u₀ : X.V} (hu₀ : u₀ ∈ Ω)
    {A : Subgroup X.Aut} (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.Path u v, X.pathVoltage ξ W = 1 →
      ∀ τ ∈ A, X.pathVoltage ξ (W.actAut τ) = 1) {τ₁ τ₂ : X.Aut} (hτ₁ : τ₁ ∈ A) (hτ₂ : τ₂ ∈ A)
    (n : G) : malnicActionFun X hξ hconn u₀ (τ₁ * τ₂) n =
      malnicActionFun X hξ hconn u₀ τ₁ (malnicActionFun X hξ hconn u₀ τ₂ n) := by
  let L := witnessPath X hξ hconn u₀ u₀ n
  let P := witnessPath X hξ hconn u₀ (τ₂⁻¹.actV u₀) 1
  have hP : X.pathVoltage ξ P = 1 := pathVoltage_witnessPath X hξ hconn u₀ _ 1
  let W := (P.append (L.actAut τ₂⁻¹)).append P.reverse
  have hW : X.pathVoltage ξ W = malnicActionFun X hξ hconn u₀ τ₂ n := by
    simp [W, pathVoltage_append, pathVoltage_reverse X hξ, hP, malnicActionFun, L]
  have hPt : X.pathVoltage ξ (P.actAut τ₁⁻¹) = 1 :=
    h_triv u₀ hu₀ _ (hΩ_inv u₀ hu₀ _ (A.inv_mem hτ₂)) P hP _ (A.inv_mem hτ₁)
  have heq := malnicLiftV_eq_of_path X hξ hconn hu₀ h_triv hu₀ W (A.inv_mem hτ₁)
  rw [hW] at heq; change X.pathVoltage ξ (L.actAut (τ₁ * τ₂)⁻¹) = _
  rw [mul_inv_rev, Path.actAut_mul]
  change _ = (malnicLiftV X hξ hconn u₀ τ₁⁻¹ (u₀, malnicActionFun X hξ hconn u₀ τ₂ n)).2
  rw [heq]; simp [W, Path.actAut_append, Path.actAut_reverse, pathVoltage_append,
    pathVoltage_reverse X hξ, hPt]

/-- Monodromy conjugation action `A →* MulAut G` induced by Malnič's splitting on the base
fiber over `hΩ_ne.some`. -/
def malnicActionHom {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {Ω : Set X.V} (hΩ_ne : Ω.Nonempty)
    (A : Subgroup X.Aut) (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.Path u v, X.pathVoltage ξ W = 1 →
      ∀ τ ∈ A, X.pathVoltage ξ (W.actAut τ) = 1) : A →* MulAut G where
  toFun τ :=
    { toFun := malnicActionFun X hξ hconn hΩ_ne.some τ.1
      invFun := malnicActionFun X hξ hconn hΩ_ne.some τ.1⁻¹
      left_inv := fun n ↦ by
        rw [← malnicActionFun_mul X hξ hconn hΩ_ne.some_mem hΩ_inv h_triv
          (A.inv_mem τ.2) τ.2, inv_mul_cancel, malnicActionFun_one]
      right_inv := fun n ↦ by
        rw [← malnicActionFun_mul X hξ hconn hΩ_ne.some_mem hΩ_inv h_triv
          τ.2 (A.inv_mem τ.2), mul_inv_cancel, malnicActionFun_one]
      map_mul' := fun n₁ n₂ ↦ by
        let u₀ := hΩ_ne.some
        let L₁ := witnessPath X hξ hconn u₀ u₀ n₁; let L₂ := witnessPath X hξ hconn u₀ u₀ n₂
        have hL₁₂ : X.pathVoltage ξ (L₂.append L₁) = n₁ * n₂ := by
          simp [L₁, L₂, pathVoltage_witnessPath]
        have heq := malnicLiftV_eq_of_path X hξ hconn hΩ_ne.some_mem h_triv hΩ_ne.some_mem
          (L₂.append L₁) (A.inv_mem τ.2)
        rw [hL₁₂] at heq; simpa [malnicActionFun, malnicLiftV, Path.actAut_append] using heq }
  map_one' := MulEquiv.ext (malnicActionFun_one X hξ hconn hΩ_ne.some)
  map_mul' τ₁ τ₂ := MulEquiv.ext
    (malnicActionFun_mul X hξ hconn hΩ_ne.some_mem hΩ_inv h_triv τ₁.2 τ₂.2)

private theorem deckHom_malnicActionHom {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {Ω : Set X.V} (hΩ_ne : Ω.Nonempty)
    (A : Subgroup X.Aut) (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.Path u v, X.pathVoltage ξ W = 1 →
      ∀ τ ∈ A, X.pathVoltage ξ (W.actAut τ) = 1) (τ : A) (n : G) :
    X.deckHom hξ (X.malnicActionHom hξ hconn hΩ_ne A hΩ_inv h_triv τ n) =
      X.malnicLiftSection hξ hconn hΩ_ne A hΩ_inv h_triv τ * X.deckHom hξ n *
        (X.malnicLiftSection hξ hconn hΩ_ne A hΩ_inv h_triv τ)⁻¹ := by
  let s := X.malnicLiftSection hξ hconn hΩ_ne A hΩ_inv h_triv
  have hp1 : ∀ m : G, X.projectsTo hξ (X.deckHom hξ m) 1 := fun m ↦ by
    rw [projectsTo, X.derivedProj_comp_deckHom, Aut.toHom_one, Hom.id_comp]
  have hpτ := X.malnicLiftSection_projectsTo hξ hconn hΩ_ne A hΩ_inv h_triv τ
  let x₀ : (X.derivedGraph ξ hξ).V := (hΩ_ne.some, 1)
  refine X.eq_of_projectsTo_of_actV_eq hξ hconn (hp1 _)
    (by simpa using (hpτ.mul (hp1 n)).mul hpτ.inv) (x₀ := x₀) ?_
  have h1 := X.malnicLiftSection_actV_one hξ hconn hΩ_ne A hΩ_inv h_triv τ hΩ_ne.some_mem
  rw [Aut.actV_mul, Aut.actV_mul, h1]
  change (hΩ_ne.some, 1 * X.malnicActionHom hξ hconn hΩ_ne A hΩ_inv h_triv τ n) =
    ((s τ)⁻¹).actV (τ.1.actV hΩ_ne.some, 1 * n)
  rw [one_mul, one_mul, (map_inv s τ).symm]
  let u₀ := hΩ_ne.some; let L := witnessPath X hξ hconn u₀ u₀ n
  let P := witnessPath X hξ hconn u₀ (τ.1.actV u₀) 1
  have hP : X.pathVoltage ξ P = 1 := pathVoltage_witnessPath X hξ hconn u₀ _ 1
  have hL : X.pathVoltage ξ L = n := pathVoltage_witnessPath X hξ hconn u₀ u₀ n
  let W := (P.reverse.append L).append P
  have hW : X.pathVoltage ξ W = n := by
    simp [W, pathVoltage_append, pathVoltage_reverse X hξ, hP, hL]
  have hPt : X.pathVoltage ξ (P.actAut τ.1⁻¹) = 1 :=
    h_triv u₀ hΩ_ne.some_mem _ (hΩ_inv u₀ hΩ_ne.some_mem τ.1 τ.2) P hP _ (A.inv_mem τ.2)
  have heq := malnicLiftV_eq_of_path X hξ hconn hΩ_ne.some_mem h_triv
    (hΩ_inv u₀ hΩ_ne.some_mem τ.1 τ.2) W (A.inv_mem τ.2)
  rw [hW] at heq
  have hfst : ((s τ⁻¹).actV (τ.1.actV u₀, n)).1 = u₀ := by
    simpa using (X.projectsTo_iff hξ (s τ⁻¹) τ⁻¹.1).mp
      (X.malnicLiftSection_projectsTo hξ hconn hΩ_ne A hΩ_inv h_triv τ⁻¹) |>.1 (τ.1.actV u₀) n
  refine Prod.ext hfst.symm ?_
  have hsnd : ((s τ⁻¹).actV (τ.1.actV u₀, n)).2 = X.pathVoltage ξ (W.actAut τ.1⁻¹) := by
    change (malnicLiftV X hξ hconn hΩ_ne.some τ.1⁻¹ (τ.1.actV u₀, n)).2 = _; exact heq
  rw [hsnd]; change malnicActionFun X hξ hconn hΩ_ne.some τ.1 n = _; dsimp only [malnicActionFun]
  simp only [W, Path.actAut_append, Path.actAut_reverse, pathVoltage_append,
    pathVoltage_reverse X hξ, hPt, inv_one, mul_one, one_mul]; rfl

/-- Canonical group isomorphism `G ⋊[φ] A ≃* X.liftedAutSubgroup hξ A` in Malnič's
split-extension theorem. -/
def malnicLiftedAutEquiv {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {Ω : Set X.V} (hΩ_ne : Ω.Nonempty)
    (A : Subgroup X.Aut) (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.Path u v, X.pathVoltage ξ W = 1 →
      ∀ τ ∈ A, X.pathVoltage ξ (W.actAut τ) = 1) :
    G ⋊[X.malnicActionHom hξ hconn hΩ_ne A hΩ_inv h_triv] A ≃* X.liftedAutSubgroup hξ A := by
  let fn : G →* X.liftedAutSubgroup hξ A :=
    { toFun := fun n ↦ ⟨X.deckHom hξ n, 1, A.one_mem, by
        rw [projectsTo, X.derivedProj_comp_deckHom, Aut.toHom_one, Hom.id_comp]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  let fg : A →* X.liftedAutSubgroup hξ A :=
    { toFun := fun τ ↦ ⟨X.malnicLiftSection hξ hconn hΩ_ne A hΩ_inv h_triv τ, τ.1, τ.2,
        X.malnicLiftSection_projectsTo hξ hconn hΩ_ne A hΩ_inv h_triv τ⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  let F := SemidirectProduct.lift fn fg fun τ ↦ by
    apply MonoidHom.ext; intro n
    exact Subtype.ext (X.deckHom_malnicActionHom hξ hconn hΩ_ne A hΩ_inv h_triv τ n)
  have : Nonempty X.V := ⟨hΩ_ne.some⟩
  refine MulEquiv.ofBijective F ⟨(injective_iff_map_eq_one F).mpr ?_, ?_⟩
  · rintro ⟨n, τ⟩ hF
    have hval : X.deckHom hξ n * X.malnicLiftSection hξ hconn hΩ_ne A hΩ_inv h_triv τ = 1 :=
      congrArg Subtype.val hF
    have hproj1 : X.projectsTo hξ (X.deckHom hξ n) 1 := by
      rw [projectsTo, X.derivedProj_comp_deckHom, Aut.toHom_one, Hom.id_comp]
    have hproj_prod : X.projectsTo hξ 1 (1 * τ.1) := by
      simpa [hval] using
        hproj1.mul (X.malnicLiftSection_projectsTo hξ hconn hΩ_ne A hΩ_inv h_triv τ)
    have hτ1 : τ = 1 := Subtype.ext
      ((X.projectsTo_unique_proj hξ (X.projectsTo_one hξ) hproj_prod).trans (one_mul τ.1)).symm
    subst hτ1; have hn1 : n = 1 := X.deckHom_injective hξ (by simpa [map_one] using hval)
    subst hn1; rfl
  · rintro ⟨ψ, τ, hτ, hproj⟩
    let τ' : A := ⟨τ, hτ⟩; let sτ := X.malnicLiftSection hξ hconn hΩ_ne A hΩ_inv h_triv τ'
    have hproj_one : X.projectsTo hξ (ψ * sτ⁻¹) 1 := by
      simpa [sτ, τ'] using
        hproj.mul (X.malnicLiftSection_projectsTo hξ hconn hΩ_ne A hΩ_inv h_triv τ').inv
    obtain ⟨n, hn⟩ := X.eq_deckHom_of_projectsTo_one hξ hconn hproj_one
    refine ⟨⟨n, τ'⟩, Subtype.ext ?_⟩
    change X.deckHom hξ n * sτ = ψ; rw [← hn, mul_assoc, inv_mul_cancel, mul_one]

/-- **Malnič's split-extension lifting theorem**: when `X.derivedGraph ξ hξ` is connected, if
`A ≤ X.Aut` leaves `Ω ⊆ X.V` (`Ω.Nonempty`) invariant and preserves triviality of voltages on all
paths with both endpoints in `Ω`, then every `τ ∈ A` lifts to `(X.derivedGraph ξ hξ).Aut` and
the subgroup `X.liftedAutSubgroup hξ A` is isomorphic to a semidirect product `G ⋊[φ] A`. -/
theorem malnic_split_lifting {ξ : X.D → G} (hξ : X.IsDartVoltage ξ)
    (hconn : (X.derivedGraph ξ hξ).Connected) {Ω : Set X.V} (hΩ_ne : Ω.Nonempty)
    (A : Subgroup X.Aut) (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.Path u v, X.pathVoltage ξ W = 1 →
      ∀ τ ∈ A, X.pathVoltage ξ (W.actAut τ) = 1) :
    (∀ τ ∈ A, ∃ φ : (X.derivedGraph ξ hξ).Aut, X.projectsTo hξ φ τ) ∧
      ∃ φ : A →* MulAut G, Nonempty (G ⋊[φ] A ≃* X.liftedAutSubgroup hξ A) :=
  ⟨fun τ hτ ↦ ⟨X.malnicLiftSection hξ hconn hΩ_ne A hΩ_inv h_triv ⟨τ, hτ⟩,
      X.malnicLiftSection_projectsTo hξ hconn hΩ_ne A hΩ_inv h_triv ⟨τ, hτ⟩⟩,
    ⟨X.malnicActionHom hξ hconn hΩ_ne A hΩ_inv h_triv,
      ⟨X.malnicLiftedAutEquiv hξ hconn hΩ_ne A hΩ_inv h_triv⟩⟩⟩

end
end

/-! ### 6. Concrete benchmark witnesses -/

section

/-- Finite dart graph on `Bool` exhibiting a semi-edge (`0`), a loop (`1 ↔ 2`), and a link
(`3 ↔ 4`). -/
@[expose] def sampleDartGraph : DartGraph.{0, 0} where
  V := Bool; D := Fin 5
  src d := match d with | 0 => false | 1 => true | 2 => true | 3 => false | 4 => true
  inv d := match d with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3
  inv_inv d := by fin_cases d <;> rfl

/-- In `sampleDartGraph`, dart `0` is a semi-edge, `1` is a loop dart, and `3` is a link dart. -/
theorem sampleDartGraph_dart_types :
    sampleDartGraph.IsSemiedge (0 : Fin 5) ∧
      sampleDartGraph.IsLoopDart (1 : Fin 5) ∧ sampleDartGraph.IsLinkDart (3 : Fin 5) := by
  simp only [isSemiedge_iff, isLoopDart_iff, isLinkDart_iff, sampleDartGraph]; decide

/-- Single-vertex rose dart graph with one loop (`Bool` darts reversed by `not`). -/
@[expose] def roseLoopGraph : DartGraph.{0, 0} where
  V := Unit; D := Bool; src _ := (); inv := not; inv_inv := Bool.not_not

/-- Constant `1` (`Multiplicative.ofAdd 1`) dart voltage assignment on `roseLoopGraph`. -/
@[expose] def roseLoopVoltage : roseLoopGraph.D → Multiplicative (ZMod 2) :=
  fun _ ↦ Multiplicative.ofAdd 1

/-- `roseLoopVoltage` is a valid dart voltage assignment. -/
theorem isDartVoltage_roseLoopVoltage : roseLoopGraph.IsDartVoltage roseLoopVoltage := by
  intro d; change (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1; decide

/-- The derived graph of `(roseLoopGraph, roseLoopVoltage)` is connected and satisfies
`malnic_split_lifting` with `Ω = Set.univ` and `A = ⊤`. -/
theorem roseLoopGraph_derived_connected_and_lifts :
    (roseLoopGraph.derivedGraph roseLoopVoltage isDartVoltage_roseLoopVoltage).Connected ∧
      ∃ φ : (⊤ : Subgroup roseLoopGraph.Aut) →* MulAut (Multiplicative (ZMod 2)),
        Nonempty (Multiplicative (ZMod 2) ⋊[φ] (⊤ : Subgroup roseLoopGraph.Aut) ≃*
          roseLoopGraph.liftedAutSubgroup isDartVoltage_roseLoopVoltage ⊤) := by
  have hconn :
      (roseLoopGraph.derivedGraph roseLoopVoltage isDartVoltage_roseLoopVoltage).Connected := by
    rw [roseLoopGraph.derivedGraph_connected_iff isDartVoltage_roseLoopVoltage]
    refine ⟨⟨()⟩, fun u v g ↦ ?_⟩; cases u; cases v
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd g) with hg | hg
    · exact ⟨.nil, (Equiv.injective Multiplicative.toAdd hg).symm⟩
    · have hg' : g = Multiplicative.ofAdd 1 := hg; rw [hg']
      let d : roseLoopGraph.D := true
      exact ⟨Path.single d, by change roseLoopVoltage d * 1 = _; simp [roseLoopVoltage]⟩
  have htriv : ∀ u ∈ (Set.univ : Set Unit), ∀ v ∈ (Set.univ : Set Unit),
      ∀ W : roseLoopGraph.Path u v, roseLoopGraph.pathVoltage roseLoopVoltage W = 1 →
      ∀ τ ∈ (⊤ : Subgroup roseLoopGraph.Aut),
      roseLoopGraph.pathVoltage roseLoopVoltage (W.actAut τ) = 1 := fun _ _ _ _ W hW τ _ ↦
    (roseLoopGraph.pathVoltage_map_const (Multiplicative.ofAdd (1 : ZMod 2)) τ.toHom W).trans hW
  exact ⟨hconn, (roseLoopGraph.malnic_split_lifting isDartVoltage_roseLoopVoltage hconn
    ⟨(), Set.mem_univ _⟩ ⊤ (fun _ _ _ _ ↦ Set.mem_univ _) htriv).2⟩

end

end DartGraph

end PaperLib.Maniplex
