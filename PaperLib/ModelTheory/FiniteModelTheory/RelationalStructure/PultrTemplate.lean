/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure.Basic

import Mathlib.Basic.Finite.Sum

/-!
# Pultr Templates, Left/Central Pultr Functors, and Thin Adjunctions

This module develops Pultr's functorial construction of left/central adjoint pairs between
categories of relational structures (Pultr 1970) over arbitrary relational signatures
`σ : Language.{u₁, v₁}` and `τ : Language.{u₂, v₂}`:

1. **Pultr templates**: `PultrTemplate σ τ`, bundling a vertex `σ`-structure `P.vertex`, edge
   `σ`-structures `P.edge R` for each `R : τ.Relations k`, and connecting `σ`-homomorphisms
   `P.conn R : Fin k → (P.vertex →[σ] P.edge R)`, together with `PultrTemplate.IsFinite`.
2. **Left Pultr functor**: `LeftPultr P A` as the quotient of vertex copies `A × P.vertex` and
   edge-instance copies `Σ k R, { x : Fin k → A // RelMap R x } × P.edge R` identifying
   `P.conn R i p` in the `(R, x)`-copy of `P.edge R` with `p` in the `(x i)`-copy of `P.vertex`,
   equipped with `instStructureLeftPultr`, canonical homomorphisms `vertexHom`/`edgeHom`, the
   universal property `LeftPultr.liftHom` and `LeftPultr.hom_ext`, functoriality `LeftPultr.map`,
   and finiteness `instFiniteLeftPultr` and `finite_edges_leftPultr`.
3. **Central Pultr functor**: `CentralPultr P B` with carrier `P.vertex →[σ] B`, relation
   interpretation `RelMap R f ↔ ∃ g, ∀ i, g.comp (P.conn R i) = (f i).toHom`, functoriality
   `CentralPultr.map`, and finiteness `instFiniteCentralPultr`.
4. **Thin adjunctions and the Pultr adjunction**: `IsThinAdjoint`, universe lowering
   `IsThinAdjoint.down`, uniqueness of thin adjoints up to homomorphic equivalence
   `IsThinAdjoint.homEquiv_right`, composition `IsThinAdjoint.comp`, and the explicit natural
   surjection `LeftPultr.homToCentral` witnessing `LeftPultr P ⊣ CentralPultr P`.
5. **Small-structure evaluations and template composition**: isomorphisms
   `LeftPultr P (vertexOne τ) ≃[σ] P.vertex` and `LeftPultr P (singletonRel S) ≃[σ] P.edge S`,
   template composition `PultrTemplate.comp P₁ P₂`, and homomorphic equivalences
   `homEquiv_leftPultr_comp` and `homEquiv_centralPultr_comp`.
6. **Non-vacuity witness**: the directed arc-graph template `arcGraphTemplate`, verifying that
   `CentralPultr arcGraphTemplate G` encodes edges of `G` as vertices and consecutive edge pairs
   `((u, v), (v, w))` as directed edges.

## Main declarations

- `PaperLib.FirstOrder.Language.PultrTemplate`,
  `PaperLib.FirstOrder.Language.PultrTemplate.IsFinite`: Pultr templates and template finiteness.
- `PaperLib.FirstOrder.Language.LeftPultr`,
  `PaperLib.FirstOrder.Language.LeftPultr.vertexHom`,
  `PaperLib.FirstOrder.Language.LeftPultr.edgeHom`,
  `PaperLib.FirstOrder.Language.LeftPultr.liftHom`,
  `PaperLib.FirstOrder.Language.LeftPultr.map`: left Pultr functor, universal property, and
  finiteness.
- `PaperLib.FirstOrder.Language.CentralPultr`,
  `PaperLib.FirstOrder.Language.CentralPultr.map`: central Pultr functor and finiteness.
- `PaperLib.FirstOrder.Language.IsThinAdjoint`,
  `PaperLib.FirstOrder.Language.LeftPultr.homToCentral`,
  `PaperLib.FirstOrder.Language.isThinAdjoint_leftPultr_centralPultr`: thin adjunctions and the
  Pultr adjunction.
- `PaperLib.FirstOrder.Language.leftPultrVertexOneEquiv`,
  `PaperLib.FirstOrder.Language.leftPultrSingletonRelEquiv`,
  `PaperLib.FirstOrder.Language.PultrTemplate.comp`,
  `PaperLib.FirstOrder.Language.homEquiv_leftPultr_comp`,
  `PaperLib.FirstOrder.Language.homEquiv_centralPultr_comp`: small evaluations and template
  composition.
- `PaperLib.FirstOrder.Language.arcGraphTemplate`,
  `PaperLib.FirstOrder.Language.centralPultrArcGraphEquiv`,
  `PaperLib.FirstOrder.Language.centralPultr_arcGraph_relMap_iff`: directed arc-graph witness.
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃ wₚ wₑ wₚ₁ wₑ₁ wₚ₂ wₑ₂ wₐ wₐ' wₐ'' wb wb' wb'' wF wG wG₁ wG₂
universe w₁ w₂ w

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language Structure CategoryTheory

/-! ### 1. Pultr Templates -/

section PultrTemplate

/-- A *Pultr template* from `τ`-structures to `σ`-structures specifies a vertex `σ`-structure
`vertex`, an edge `σ`-structure `edge R` for each `τ`-relation symbol `R` of arity `k`, and
connecting `σ`-homomorphisms `conn R i : vertex →[σ] edge R` for `i : Fin k`. -/
structure PultrTemplate (σ : Language.{u₁, v₁}) (τ : Language.{u₂, v₂}) where
  /-- The vertex template `σ`-structure. -/
  vertex : Bundled.{wₚ} σ.Structure
  /-- The edge template `σ`-structure associated to each `τ`-relation symbol. -/
  edge : ∀ {k : ℕ}, τ.Relations k → Bundled.{wₑ} σ.Structure
  /-- The connecting `σ`-homomorphisms from `vertex` into `edge R`. -/
  conn : ∀ {k : ℕ} (R : τ.Relations k), Fin k → (vertex →[σ] edge R)

/-- A Pultr template `P` is *finite* if its vertex structure and every edge structure have finite
carriers. -/
def PultrTemplate.IsFinite {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ) : Prop :=
  Finite P.vertex ∧ ∀ {k : ℕ} (R : τ.Relations k), Finite (P.edge R)

/-- Definitional equality for `PaperLib.FirstOrder.Language.PultrTemplate.IsFinite`. -/
theorem PultrTemplate.isFinite_def {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ) :
    P.IsFinite = (Finite P.vertex ∧ ∀ {k : ℕ} (R : τ.Relations k), Finite (P.edge R)) := by
  rfl

/-- Unfolding equivalence for `PaperLib.FirstOrder.Language.PultrTemplate.IsFinite`. -/
@[grind =]
theorem PultrTemplate.isFinite_iff {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ) :
    P.IsFinite ↔ Finite P.vertex ∧ ∀ {k : ℕ} (R : τ.Relations k), Finite (P.edge R) :=
  Iff.rfl

/-- Extracting finiteness of the vertex template from `PultrTemplate.IsFinite`. -/
theorem PultrTemplate.IsFinite.finite_vertex {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    {P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ} (h : P.IsFinite) : Finite P.vertex :=
  h.1

/-- Extracting finiteness of each edge template from `PultrTemplate.IsFinite`. -/
theorem PultrTemplate.IsFinite.finite_edge {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    {P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ} (h : P.IsFinite) {k : ℕ}
    (R : τ.Relations k) : Finite (P.edge R) :=
  h.2 R

end PultrTemplate

/-! ### 2. Left Pultr Functor -/

section LeftPultr

/-- The generating gluing relation on the disjoint union of vertex copies `A × P.vertex` and
edge-instance copies `Σ k R, { x : Fin k → A // RelMap R x } × P.edge R` for `LeftPultr P A`:
each connecting image `P.conn R i p` in the `(R, x)`-edge copy is identified with `p` in the
`(x i)`-vertex copy. -/
inductive LeftPultrRel {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    (A : Type wₐ) [τ.Structure A] :
    (A × P.vertex) ⊕
      (Σ (k : ℕ) (R : τ.Relations k), { x : Fin k → A // RelMap R x } × P.edge R) →
    (A × P.vertex) ⊕
      (Σ (k : ℕ) (R : τ.Relations k), { x : Fin k → A // RelMap R x } × P.edge R) → Prop
  | glue {k : ℕ} (R : τ.Relations k) (x : Fin k → A) (hx : RelMap R x)
      (i : Fin k) (p : P.vertex) :
      LeftPultrRel P A
        (Sum.inr ⟨k, R, ⟨x, hx⟩, P.conn R i p⟩)
        (Sum.inl (x i, p))

/-- The *left Pultr functor* `LeftPultr P A`, defined as the quotient of the disjoint union of
vertex copies `A × P.vertex` and edge-instance copies by the equivalence relation generated by
gluing `P.conn R i p` in the `(R, x)`-copy to `(x i, p)`. -/
@[expose]
def LeftPultr {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    (A : Type wₐ) [τ.Structure A] : Type (max v₂ wₐ wₚ wₑ) :=
  Quot (LeftPultrRel P A)

/-- Relational `σ`-structure on `LeftPultr P A`: a tuple holds in `S : σ.Relations n` iff it is
the quotient image of a true `S`-tuple inside a single vertex copy `a : A` or a single
edge-instance copy `⟨k, R, ⟨x, hx⟩⟩`. -/
instance instStructureLeftPultr {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    (A : Type wₐ) [τ.Structure A] [σ.IsRelational] : σ.Structure (LeftPultr P A) where
  funMap {_} f := isEmptyElim f
  RelMap {n} S y :=
    (∃ (a : A) (z : Fin n → P.vertex),
      RelMap S z ∧ (fun i ↦ Quot.mk (LeftPultrRel P A) (Sum.inl (a, z i))) = y) ∨
    (∃ (k : ℕ) (R : τ.Relations k) (x : Fin k → A) (hx : RelMap R x)
      (z : Fin n → P.edge R),
      RelMap S z ∧ (fun i ↦ Quot.mk (LeftPultrRel P A) (Sum.inr ⟨k, R, ⟨x, hx⟩, z i⟩)) = y)

namespace LeftPultr

variable {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
variable {P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ}
variable {A : Type wₐ} [τ.Structure A]

/-- Canonical `σ`-homomorphism embedding the `a`-th vertex template copy `P.vertex` into
`LeftPultr P A`. -/
def vertexHom [σ.IsRelational] (a : A) : P.vertex →[σ] LeftPultr P A where
  toFun p := Quot.mk (LeftPultrRel P A) (Sum.inl (a, p))
  map_fun' {_} f := isEmptyElim f
  map_rel' _ z hz := Or.inl ⟨a, z, hz, rfl⟩

/-- Canonical `σ`-homomorphism embedding the `(R, x)`-edge template copy `P.edge R` into
`LeftPultr P A`. -/
def edgeHom [σ.IsRelational] {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x) :
    P.edge R →[σ] LeftPultr P A where
  toFun e := Quot.mk (LeftPultrRel P A) (Sum.inr ⟨k, R, ⟨x, hx⟩, e⟩)
  map_fun' {_} f := isEmptyElim f
  map_rel' _ z hz := Or.inr ⟨k, R, x, hx, z, hz, rfl⟩

/-- Definitional characterization of `RelMap` in `LeftPultr P A`. -/
theorem relMap_def [σ.IsRelational] {n : ℕ} (S : σ.Relations n) (y : Fin n → LeftPultr P A) :
    RelMap S y =
      ((∃ (a : A) (z : Fin n → P.vertex), RelMap S z ∧ (vertexHom a ∘ z) = y) ∨
        (∃ (k : ℕ) (R : τ.Relations k) (x : Fin k → A) (hx : RelMap R x)
          (z : Fin n → P.edge R), RelMap S z ∧ (edgeHom R hx ∘ z) = y)) := by
  rfl

/-- Unfolding characterization of `RelMap` in `LeftPultr P A`. -/
@[grind =]
theorem relMap_iff [σ.IsRelational] {n : ℕ} (S : σ.Relations n) (y : Fin n → LeftPultr P A) :
    RelMap S y ↔
      (∃ (a : A) (z : Fin n → P.vertex), RelMap S z ∧ (vertexHom a ∘ z) = y) ∨
      (∃ (k : ℕ) (R : τ.Relations k) (x : Fin k → A) (hx : RelMap R x)
        (z : Fin n → P.edge R), RelMap S z ∧ (edgeHom R hx ∘ z) = y) := by
  rfl

/-- Gluing compatibility on `LeftPultr`: `edgeHom R hx` composed with `P.conn R i` equals
`vertexHom (x i)`. -/
@[simp]
theorem edgeHom_comp_conn [σ.IsRelational] {k : ℕ} (R : τ.Relations k) {x : Fin k → A}
    (hx : RelMap R x) (i : Fin k) :
    (edgeHom R hx (P := P)).comp (P.conn R i) = vertexHom (x i) := by
  ext p
  exact Quot.sound (LeftPultrRel.glue R x hx i p)

/-- Pointwise gluing compatibility in `LeftPultr`: `edgeHom R hx (P.conn R i p)` equals
`vertexHom (x i) p`. -/
@[simp]
theorem edgeHom_conn_apply [σ.IsRelational] {k : ℕ} (R : τ.Relations k) {x : Fin k → A}
    (hx : RelMap R x) (i : Fin k) (p : P.vertex) :
    edgeHom R hx (P := P) (P.conn R i p) = vertexHom (x i) p :=
  Quot.sound (LeftPultrRel.glue R x hx i p)

/-- Induction principle on `LeftPultr P A` via `vertexHom` and `edgeHom`. -/
@[elab_as_elim]
theorem ind [σ.IsRelational] {Q : LeftPultr P A → Prop}
    (hv : ∀ (a : A) (p : P.vertex), Q (vertexHom a p))
    (he : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x)
      (e : P.edge R), Q (edgeHom R hx e))
    (q : LeftPultr P A) : Q q := by
  refine Quot.inductionOn q ?_
  rintro (⟨a, p⟩ | ⟨k, R, ⟨x, hx⟩, e⟩)
  · exact hv a p
  · exact he R hx e

/-- Universal property of `LeftPultr P A`: a compatible family of `σ`-homomorphisms
`hv a : P.vertex →[σ] B` and `he R hx : P.edge R →[σ] B` induces a `σ`-homomorphism
`LeftPultr P A →[σ] B`. -/
def liftHom [σ.IsRelational] {B : Type wb} [σ.Structure B]
    (hv : A → P.vertex →[σ] B)
    (he : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A}, RelMap R x → P.edge R →[σ] B)
    (hcompat : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x)
      (i : Fin k), (he R hx).comp (P.conn R i) = hv (x i)) :
    LeftPultr P A →[σ] B where
  toFun := Quot.lift
    (fun s ↦ match s with
      | Sum.inl (a, p) => hv a p
      | Sum.inr ⟨_, R, ⟨_, hx⟩, e⟩ => he R hx e)
    (fun _ _ h ↦ by
      cases h with
      | glue R x hx i p => exact DFunLike.congr_fun (hcompat R hx i) p)
  map_fun' {_} f := isEmptyElim f
  map_rel' {n} S y hy := by
    rw [relMap_iff] at hy
    rcases hy with ⟨a, z, hz, rfl⟩ | ⟨k, R, x, hx, z, hz, rfl⟩
    · exact (hv a).map_rel S z hz
    · exact (he R hx).map_rel S z hz

/-- Composing `liftHom` with `vertexHom a` recovers `hv a`. -/
@[simp]
theorem liftHom_comp_vertexHom [σ.IsRelational] {B : Type wb} [σ.Structure B]
    (hv : A → P.vertex →[σ] B)
    (he : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A}, RelMap R x → P.edge R →[σ] B)
    (hcompat : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x)
      (i : Fin k), (he R hx).comp (P.conn R i) = hv (x i))
    (a : A) :
    (liftHom hv he hcompat).comp (vertexHom a) = hv a := by
  rfl

/-- Evaluating `liftHom` on `vertexHom a p` yields `hv a p`. -/
@[simp]
theorem liftHom_vertexHom_apply [σ.IsRelational] {B : Type wb} [σ.Structure B]
    (hv : A → P.vertex →[σ] B)
    (he : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A}, RelMap R x → P.edge R →[σ] B)
    (hcompat : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x)
      (i : Fin k), (he R hx).comp (P.conn R i) = hv (x i))
    (a : A) (p : P.vertex) :
    liftHom hv he hcompat (vertexHom a p) = hv a p := by
  rfl

/-- Composing `liftHom` with `edgeHom R hx` recovers `he R hx`. -/
@[simp]
theorem liftHom_comp_edgeHom [σ.IsRelational] {B : Type wb} [σ.Structure B]
    (hv : A → P.vertex →[σ] B)
    (he : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A}, RelMap R x → P.edge R →[σ] B)
    (hcompat : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x)
      (i : Fin k), (he R hx).comp (P.conn R i) = hv (x i))
    {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x) :
    (liftHom hv he hcompat).comp (edgeHom R hx) = he R hx := by
  rfl

/-- Evaluating `liftHom` on `edgeHom R hx e` yields `he R hx e`. -/
@[simp]
theorem liftHom_edgeHom_apply [σ.IsRelational] {B : Type wb} [σ.Structure B]
    (hv : A → P.vertex →[σ] B)
    (he : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A}, RelMap R x → P.edge R →[σ] B)
    (hcompat : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x)
      (i : Fin k), (he R hx).comp (P.conn R i) = hv (x i))
    {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x) (e : P.edge R) :
    liftHom hv he hcompat (edgeHom R hx e) = he R hx e := by
  rfl

/-- Uniqueness of `σ`-homomorphisms out of `LeftPultr P A`: two homomorphisms agreeing on
every `vertexHom a` and every `edgeHom R hx` are equal. -/
theorem hom_ext [σ.IsRelational] {B : Type wb} [σ.Structure B]
    {φ ψ : LeftPultr P A →[σ] B}
    (hv : ∀ a : A, φ.comp (vertexHom a) = ψ.comp (vertexHom a))
    (he : ∀ {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x),
      φ.comp (edgeHom R hx) = ψ.comp (edgeHom R hx)) :
    φ = ψ := by
  ext q
  induction q using ind with
  | hv a p => exact DFunLike.congr_fun (hv a) p
  | he R hx e => exact DFunLike.congr_fun (he R hx) e

/-- Functorial action of `LeftPultr P` on a `τ`-homomorphism `f : A →[τ] A'`. -/
def map [σ.IsRelational] {A' : Type wₐ'} [τ.Structure A'] (f : A →[τ] A') :
    LeftPultr P A →[σ] LeftPultr P A' :=
  liftHom
    (fun a ↦ vertexHom (f a))
    (fun R _ hx ↦ edgeHom R (f.map_rel R _ hx))
    (fun R _ hx i ↦ by
      rw [edgeHom_comp_conn]
      rfl)

/-- Composing `LeftPultr.map f` with `vertexHom a` gives `vertexHom (f a)`. -/
@[simp]
theorem map_comp_vertexHom [σ.IsRelational] {A' : Type wₐ'} [τ.Structure A']
    (f : A →[τ] A') (a : A) :
    (map f (P := P)).comp (vertexHom a) = vertexHom (f a) := by
  rfl

/-- Applying `LeftPultr.map f` to `vertexHom a p` gives `vertexHom (f a) p`. -/
@[simp]
theorem map_vertexHom_apply [σ.IsRelational] {A' : Type wₐ'} [τ.Structure A']
    (f : A →[τ] A') (a : A) (p : P.vertex) :
    map f (P := P) (vertexHom a p) = vertexHom (f a) p := by
  rfl

/-- Composing `LeftPultr.map f` with `edgeHom R hx` gives `edgeHom R (f.map_rel R _ hx)`. -/
@[simp]
theorem map_comp_edgeHom [σ.IsRelational] {A' : Type wₐ'} [τ.Structure A']
    (f : A →[τ] A') {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x) :
    (map f (P := P)).comp (edgeHom R hx) = edgeHom R (f.map_rel R x hx) := by
  rfl

/-- Applying `LeftPultr.map f` to `edgeHom R hx e` gives `edgeHom R (f.map_rel R _ hx) e`. -/
@[simp]
theorem map_edgeHom_apply [σ.IsRelational] {A' : Type wₐ'} [τ.Structure A']
    (f : A →[τ] A') {k : ℕ} (R : τ.Relations k) {x : Fin k → A} (hx : RelMap R x)
    (e : P.edge R) :
    map f (P := P) (edgeHom R hx e) = edgeHom R (f.map_rel R x hx) e := by
  rfl

/-- `LeftPultr.map` preserves composition of homomorphisms. -/
theorem map_comp [σ.IsRelational] {A' : Type wₐ'} {A'' : Type wₐ''}
    [τ.Structure A'] [τ.Structure A''] (g : A' →[τ] A'') (f : A →[τ] A') :
    map (g.comp f) (P := P) = (map g (P := P)).comp (map f (P := P)) :=
  hom_ext (fun _ ↦ by rfl) (fun _ _ _ ↦ by rfl)

/-- `LeftPultr` preserves `NonemptyHom`. -/
theorem nonemptyHom_map [σ.IsRelational] {A' : Type wₐ'} [τ.Structure A']
    (h : NonemptyHom τ A A') : NonemptyHom σ (LeftPultr P A) (LeftPultr P A') := by
  rw [nonemptyHom_iff] at h ⊢
  exact Nonempty.map (map (P := P)) h

section

variable (P) (A)

/-- `LeftPultr.map` preserves identity homomorphisms. -/
@[simp]
theorem map_id [σ.IsRelational] :
    map (Hom.id τ A) (P := P) = Hom.id σ (LeftPultr P A) :=
  hom_ext (fun _ ↦ by rfl) (fun _ _ _ ↦ by rfl)

end

end LeftPultr

private theorem finite_sum_inst {α β : Type*} [Finite α] [Finite β] : Finite (α ⊕ β) :=
  inferInstance

/-- `LeftPultr P A` is finite whenever `A`, the edge-instance set of `A`, `P.vertex`, and each
`P.edge R` are finite. -/
instance instFiniteLeftPultr {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    (A : Type wₐ) [τ.Structure A] [Finite A]
    [Finite (Σ (k : ℕ) (R : τ.Relations k), { x : Fin k → A // RelMap R x })]
    [Finite P.vertex] [hEdge : ∀ {k : ℕ} (R : τ.Relations k), Finite (P.edge R)] :
    Finite (LeftPultr P A) := by
  let f : (A × P.vertex) ⊕
      (Σ t : (Σ (k : ℕ) (R : τ.Relations k), { x : Fin k → A // RelMap R x }),
        P.edge t.2.1) → LeftPultr P A := fun s ↦ match s with
    | Sum.inl (a, p) => Quot.mk (LeftPultrRel P A) (Sum.inl (a, p))
    | Sum.inr ⟨⟨k, R, x⟩, e⟩ => Quot.mk (LeftPultrRel P A) (Sum.inr ⟨k, R, x, e⟩)
  have hFin : Finite ((A × P.vertex) ⊕
      (Σ t : (Σ (k : ℕ) (R : τ.Relations k), { x : Fin k → A // RelMap R x }),
        P.edge t.2.1)) :=
    @finite_sum_inst _ _ inferInstance (@Finite.instSigma _ _ _ (fun t ↦ hEdge t.2.1))
  refine @Finite.of_surjective _ _ hFin f fun q ↦ ?_
  refine Quot.inductionOn q ?_
  rintro (⟨a, p⟩ | ⟨k, R, x, e⟩)
  · exact ⟨Sum.inl (a, p), rfl⟩
  · exact ⟨Sum.inr ⟨⟨k, R, x⟩, e⟩, rfl⟩

/-- `LeftPultr P A` has finitely many true relation tuples whenever `A` has finitely many true
tuples and `P.vertex` and every `P.edge R` have finitely many true tuples. -/
theorem finite_edges_leftPultr {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    (A : Type wₐ) [τ.Structure A] [σ.IsRelational] [Finite A]
    [Finite (Σ (k : ℕ) (R : τ.Relations k), { x : Fin k → A // RelMap R x })]
    [Finite (Σ (n : ℕ) (S : σ.Relations n), { z : Fin n → P.vertex // RelMap S z })]
    [hEdge : ∀ {k : ℕ} (R : τ.Relations k),
      Finite (Σ (n : ℕ) (S : σ.Relations n), { z : Fin n → P.edge R // RelMap S z })] :
    Finite (Σ (n : ℕ) (S : σ.Relations n), { y : Fin n → LeftPultr P A // RelMap S y }) := by
  let f : (A × Σ (n : ℕ) (S : σ.Relations n), { z : Fin n → P.vertex // RelMap S z }) ⊕
      (Σ t : (Σ (k : ℕ) (R : τ.Relations k), { x : Fin k → A // RelMap R x }),
        Σ (n : ℕ) (S : σ.Relations n), { z : Fin n → P.edge t.2.1 // RelMap S z }) →
      Σ (n : ℕ) (S : σ.Relations n), { y : Fin n → LeftPultr P A // RelMap S y } :=
    fun s ↦ match s with
    | Sum.inl (a, ⟨n, S, z, hz⟩) =>
        ⟨n, S, ⟨LeftPultr.vertexHom a ∘ z, (LeftPultr.vertexHom a).map_rel S z hz⟩⟩
    | Sum.inr ⟨⟨k, R, ⟨x, hx⟩⟩, ⟨n, S, z, hz⟩⟩ =>
        ⟨n, S, ⟨LeftPultr.edgeHom R hx ∘ z, (LeftPultr.edgeHom R hx).map_rel S z hz⟩⟩
  have hFin : Finite
      ((A × Σ (n : ℕ) (S : σ.Relations n), { z : Fin n → P.vertex // RelMap S z }) ⊕
      (Σ t : (Σ (k : ℕ) (R : τ.Relations k), { x : Fin k → A // RelMap R x }),
        Σ (n : ℕ) (S : σ.Relations n), { z : Fin n → P.edge t.2.1 // RelMap S z })) :=
    @finite_sum_inst _ _ inferInstance (@Finite.instSigma _ _ _ (fun t ↦ hEdge t.2.1))
  refine @Finite.of_surjective _ _ hFin f ?_
  rintro ⟨n, S, ⟨y, hy⟩⟩
  rw [LeftPultr.relMap_iff] at hy
  rcases hy with ⟨a, z, hz, rfl⟩ | ⟨k, R, x, hx, z, hz, rfl⟩
  · exact ⟨Sum.inl (a, ⟨n, S, z, hz⟩), rfl⟩
  · exact ⟨Sum.inr ⟨⟨k, R, ⟨x, hx⟩⟩, ⟨n, S, z, hz⟩⟩, rfl⟩

end LeftPultr

/-! ### 3. Central Pultr Functor -/

section CentralPultr

/-- The *central Pultr functor* `CentralPultr P B`: its elements are `σ`-homomorphisms
`P.vertex →[σ] B`. -/
@[ext]
structure CentralPultr {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    (B : Type wb) [σ.Structure B] where
  /-- The underlying `σ`-homomorphism from `P.vertex` to `B`. -/
  toHom : P.vertex →[σ] B

namespace CentralPultr

variable {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}

/-- Equivalence between `CentralPultr P B` and `P.vertex →[σ] B`. -/
def toHomEquiv (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    (B : Type wb) [σ.Structure B] : CentralPultr P B ≃ (P.vertex →[σ] B) where
  toFun := toHom
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

variable {P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ}
variable {B : Type wb} [σ.Structure B]

/-- Coercion from `CentralPultr P B` to functions `P.vertex → B`. -/
instance instCoeFun : CoeFun (CentralPultr P B) (fun _ ↦ P.vertex → B) where
  coe f := f.toHom

/-- Projection `toHom` of a constructor literal `⟨φ⟩ : CentralPultr P B`. -/
@[simp]
theorem toHom_mk (φ : P.vertex →[σ] B) : (⟨φ⟩ : CentralPultr P B).toHom = φ := by
  rfl

/-- Applying `⟨φ⟩ : CentralPultr P B` as a function evaluates `φ`. -/
@[simp]
theorem mk_apply (φ : P.vertex →[σ] B) (p : P.vertex) : (⟨φ⟩ : CentralPultr P B) p = φ p := by
  rfl

/-- Applying `toHomEquiv` extracts `toHom`. -/
@[simp]
theorem toHomEquiv_apply (f : CentralPultr P B) : toHomEquiv P B f = f.toHom := by
  rfl

/-- Applying `(toHomEquiv P B).symm` wraps `φ` as `⟨φ⟩`. -/
@[simp]
theorem toHomEquiv_symm_apply (φ : P.vertex →[σ] B) : (toHomEquiv P B).symm φ = ⟨φ⟩ := by
  rfl

end CentralPultr

/-- Relational `τ`-structure on `CentralPultr P B`: a tuple `f : Fin k → CentralPultr P B` lies in
`R` iff its components factor through a single homomorphism `g : P.edge R →[σ] B` along the
connecting maps `P.conn R i`. -/
instance instStructureCentralPultr {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    (B : Type wb) [σ.Structure B] [τ.IsRelational] : τ.Structure (CentralPultr P B) where
  funMap {_} f := isEmptyElim f
  RelMap {k} R f :=
    ∃ g : P.edge R →[σ] B, ∀ i : Fin k, g.comp (P.conn R i) = (f i).toHom

namespace CentralPultr

variable {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
variable {P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ}
variable {B : Type wb} [σ.Structure B]

/-- Definitional characterization of `RelMap` in `CentralPultr P B`. -/
theorem relMap_def [τ.IsRelational] {k : ℕ} (R : τ.Relations k)
    (f : Fin k → CentralPultr P B) :
    RelMap R f =
      (∃ g : P.edge R →[σ] B, ∀ i : Fin k, g.comp (P.conn R i) = (f i).toHom) := by
  rfl

/-- Unfolding characterization of `RelMap` in `CentralPultr P B`. -/
@[grind =]
theorem relMap_iff [τ.IsRelational] {k : ℕ} (R : τ.Relations k)
    (f : Fin k → CentralPultr P B) :
    RelMap R f ↔ ∃ g : P.edge R →[σ] B, ∀ i : Fin k, g.comp (P.conn R i) = (f i).toHom := by
  rfl

/-- Functorial action of `CentralPultr P` on a `σ`-homomorphism `β : B →[σ] B'`. -/
def map [τ.IsRelational] {B' : Type wb'} [σ.Structure B'] (β : B →[σ] B') :
    CentralPultr P B →[τ] CentralPultr P B' where
  toFun f := ⟨β.comp f.toHom⟩
  map_fun' {_} fn := isEmptyElim fn
  map_rel' R x hx := by
    obtain ⟨g, hg⟩ := hx
    refine ⟨β.comp g, fun i ↦ ?_⟩
    ext p
    simp [← hg i]

/-- Evaluating `CentralPultr.map β` on `f` composes `β` with `f.toHom`. -/
@[simp, grind =]
theorem map_toHom [τ.IsRelational] {B' : Type wb'} [σ.Structure B']
    (β : B →[σ] B') (f : CentralPultr P B) :
    (map β (P := P) f).toHom = β.comp f.toHom := by
  rfl

/-- `CentralPultr.map` preserves composition of homomorphisms. -/
theorem map_comp [τ.IsRelational] {B' : Type wb'} {B'' : Type wb''}
    [σ.Structure B'] [σ.Structure B''] (β' : B' →[σ] B'') (β : B →[σ] B') :
    map (β'.comp β) (P := P) = (map β' (P := P)).comp (map β (P := P)) := by
  ext f p
  rfl

/-- `CentralPultr` preserves `NonemptyHom`. -/
theorem nonemptyHom_map [τ.IsRelational] {B' : Type wb'} [σ.Structure B']
    (h : NonemptyHom σ B B') : NonemptyHom τ (CentralPultr P B) (CentralPultr P B') := by
  rw [nonemptyHom_iff] at h ⊢
  exact Nonempty.map (map (P := P)) h

section

variable (P) (B)

/-- `CentralPultr.map` preserves identity homomorphisms. -/
@[simp]
theorem map_id [τ.IsRelational] :
    map (Hom.id σ B) (P := P) = Hom.id τ (CentralPultr P B) := by
  ext f p
  rfl

end

end CentralPultr

/-- `CentralPultr P B` is finite whenever `P.vertex` and `B` are finite. -/
instance instFiniteCentralPultr {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    (B : Type wb) [σ.Structure B] [Finite P.vertex] [Finite B] :
    Finite (CentralPultr P B) :=
  Finite.of_injective (fun f : CentralPultr P B ↦ (f.toHom : P.vertex → B))
    (DFunLike.coe_injective.comp (CentralPultr.toHomEquiv P B).injective)

end CentralPultr

/-! ### 4. Thin Adjunctions and the Pultr Adjunction -/

section Adjunction

/-- A pair `(F, G)` of mappings between `τ`-structures and `σ`-structures is a *thin adjunction*
(preorder adjunction) if `NonemptyHom σ (F A) B ↔ NonemptyHom τ A (G B)` for all `A` and `B`. -/
def IsThinAdjoint (σ : Language.{u₁, v₁}) (τ : Language.{u₂, v₂})
    (F : ∀ (A : Type wₐ) [τ.Structure A], Bundled.{wF} σ.Structure)
    (G : ∀ (B : Type wb) [σ.Structure B], Bundled.{wG} τ.Structure) : Prop :=
  ∀ (A : Type wₐ) [τ.Structure A] (B : Type wb) [σ.Structure B],
    NonemptyHom σ (F A) B ↔ NonemptyHom τ A (G B)

/-- Definitional equality for `PaperLib.FirstOrder.Language.IsThinAdjoint`. -/
theorem isThinAdjoint_def (σ : Language.{u₁, v₁}) (τ : Language.{u₂, v₂})
    (F : ∀ (A : Type wₐ) [τ.Structure A], Bundled.{wF} σ.Structure)
    (G : ∀ (B : Type wb) [σ.Structure B], Bundled.{wG} τ.Structure) :
    IsThinAdjoint σ τ F G =
      (∀ (A : Type wₐ) [τ.Structure A] (B : Type wb) [σ.Structure B],
        NonemptyHom σ (F A) B ↔ NonemptyHom τ A (G B)) := by
  rfl

/-- Unfolding equivalence for `PaperLib.FirstOrder.Language.IsThinAdjoint`. -/
@[grind =]
theorem isThinAdjoint_iff (σ : Language.{u₁, v₁}) (τ : Language.{u₂, v₂})
    (F : ∀ (A : Type wₐ) [τ.Structure A], Bundled.{wF} σ.Structure)
    (G : ∀ (B : Type wb) [σ.Structure B], Bundled.{wG} τ.Structure) :
    IsThinAdjoint σ τ F G ↔
      ∀ (A : Type wₐ) [τ.Structure A] (B : Type wb) [σ.Structure B],
        NonemptyHom σ (F A) B ↔ NonemptyHom τ A (G B) :=
  Iff.rfl

/-- Lowering the domain and codomain target universes of a thin adjunction via `ULift`. -/
theorem IsThinAdjoint.down {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    {F : ∀ (A : Type (max wₐ wₐ')) [τ.Structure A], Bundled.{wF} σ.Structure}
    {G : ∀ (B : Type (max wb wb')) [σ.Structure B], Bundled.{wG} τ.Structure}
    (h : IsThinAdjoint σ τ F G) :
    IsThinAdjoint σ τ
      (fun (A : Type wₐ) [τ.Structure A] ↦
        F ((_root_.Equiv.ulift.{wₐ', wₐ} (α := A)).symm.bundledInduced τ))
      (fun (B : Type wb) [σ.Structure B] ↦
        G ((_root_.Equiv.ulift.{wb', wb} (α := B)).symm.bundledInduced σ)) := by
  intro A _ B _
  let uA := (_root_.Equiv.ulift.{wₐ', wₐ} (α := A)).symm.bundledInduced τ
  let eA : A ≃[τ] uA := (_root_.Equiv.ulift.{wₐ', wₐ} (α := A)).symm.bundledInducedEquiv τ
  let uB := (_root_.Equiv.ulift.{wb', wb} (α := B)).symm.bundledInduced σ
  let eB : B ≃[σ] uB := (_root_.Equiv.ulift.{wb', wb} (α := B)).symm.bundledInducedEquiv σ
  exact (NonemptyHom.congr_right eB).trans ((h uA uB).trans (NonemptyHom.congr_left eA).symm)

/-- Uniqueness of right thin adjoints up to homomorphic equivalence: if both `(F, G₁)` and
`(F, G₂)` are thin adjoints at `wₐ = max wG₁ wG₂`, then `HomEquiv τ (G₁ B) (G₂ B)`. -/
theorem IsThinAdjoint.homEquiv_right {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    {F : ∀ (A : Type (max wG₁ wG₂)) [τ.Structure A], Bundled.{wF} σ.Structure}
    {G₁ : ∀ (B : Type wb) [σ.Structure B], Bundled.{wG₁} τ.Structure}
    {G₂ : ∀ (B : Type wb) [σ.Structure B], Bundled.{wG₂} τ.Structure}
    (h₁ : IsThinAdjoint σ τ F G₁) (h₂ : IsThinAdjoint σ τ F G₂)
    (B : Type wb) [σ.Structure B] :
    HomEquiv τ (G₁ B) (G₂ B) := by
  let u₁ := (_root_.Equiv.ulift.{wG₂, wG₁} (α := G₁ B)).symm.bundledInduced τ
  let e₁ : G₁ B ≃[τ] u₁ :=
    (_root_.Equiv.ulift.{wG₂, wG₁} (α := G₁ B)).symm.bundledInducedEquiv τ
  let u₂ := (_root_.Equiv.ulift.{wG₁, wG₂} (α := G₂ B)).symm.bundledInduced τ
  let e₂ : G₂ B ≃[τ] u₂ :=
    (_root_.Equiv.ulift.{wG₁, wG₂} (α := G₂ B)).symm.bundledInducedEquiv τ
  have h12 : NonemptyHom τ (G₁ B) (G₂ B) :=
    (Equiv.nonemptyHom e₁).trans ((h₂ u₁ B).mp ((h₁ u₁ B).mpr (Equiv.nonemptyHom e₁.symm)))
  have h21 : NonemptyHom τ (G₂ B) (G₁ B) :=
    (Equiv.nonemptyHom e₂).trans ((h₁ u₂ B).mp ((h₂ u₂ B).mpr (Equiv.nonemptyHom e₂.symm)))
  exact (homEquiv_iff _ _ _).mpr ⟨h12, h21⟩

/-- Uniqueness of left thin adjoints up to homomorphic equivalence. -/
theorem IsThinAdjoint.homEquiv_left {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    {F₁ : ∀ (A : Type wₐ) [τ.Structure A], Bundled.{w₁} σ.Structure}
    {F₂ : ∀ (A : Type wₐ) [τ.Structure A], Bundled.{w₂} σ.Structure}
    {G : ∀ (B : Type (max w₁ w₂)) [σ.Structure B], Bundled.{wG} τ.Structure}
    (h₁ : IsThinAdjoint σ τ F₁ G) (h₂ : IsThinAdjoint σ τ F₂ G)
    (A : Type wₐ) [τ.Structure A] :
    HomEquiv σ (F₁ A) (F₂ A) := by
  let u₁ := (_root_.Equiv.ulift.{w₂, w₁} (α := F₁ A)).symm.bundledInduced σ
  let e₁ : F₁ A ≃[σ] u₁ :=
    (_root_.Equiv.ulift.{w₂, w₁} (α := F₁ A)).symm.bundledInducedEquiv σ
  let u₂ := (_root_.Equiv.ulift.{w₁, w₂} (α := F₂ A)).symm.bundledInduced σ
  let e₂ : F₂ A ≃[σ] u₂ :=
    (_root_.Equiv.ulift.{w₁, w₂} (α := F₂ A)).symm.bundledInducedEquiv σ
  have h12 : NonemptyHom σ (F₁ A) (F₂ A) :=
    ((h₁ A u₂).mpr ((h₂ A u₂).mp (Equiv.nonemptyHom e₂))).trans (Equiv.nonemptyHom e₂.symm)
  have h21 : NonemptyHom σ (F₂ A) (F₁ A) :=
    ((h₂ A u₁).mpr ((h₁ A u₁).mp (Equiv.nonemptyHom e₁))).trans (Equiv.nonemptyHom e₁.symm)
  exact (homEquiv_iff _ _ _).mpr ⟨h12, h21⟩

/-- Replacing `F` by a pointwise homomorphically equivalent functor preserves `IsThinAdjoint`. -/
theorem IsThinAdjoint.congr_left {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    {F₁ : ∀ (A : Type wₐ) [τ.Structure A], Bundled.{w₁} σ.Structure}
    {F₂ : ∀ (A : Type wₐ) [τ.Structure A], Bundled.{w₂} σ.Structure}
    {G : ∀ (B : Type wb) [σ.Structure B], Bundled.{wG} τ.Structure}
    (hF : ∀ (A : Type wₐ) [τ.Structure A], HomEquiv σ (F₁ A) (F₂ A)) :
    IsThinAdjoint σ τ F₁ G ↔ IsThinAdjoint σ τ F₂ G :=
  forall₄_congr fun A _ B _ ↦
    iff_congr ((hF A).nonemptyHom_right_congr B) Iff.rfl

/-- Composition of thin adjoints: if `F₁ ⊣ G₁` and `F₂ ⊣ G₂`, then `F₁ ∘ F₂ ⊣ G₂ ∘ G₁`. -/
theorem IsThinAdjoint.comp {σ : Language.{u₁, v₁}} {ρ : Language.{u₂, v₂}}
    {τ : Language.{u₃, v₃}}
    {F₁ : ∀ (C : Type w₂) [ρ.Structure C], Bundled.{w₁} σ.Structure}
    {G₁ : ∀ (B : Type wb) [σ.Structure B], Bundled.{wG₁} ρ.Structure}
    {F₂ : ∀ (A : Type wₐ) [τ.Structure A], Bundled.{w₂} ρ.Structure}
    {G₂ : ∀ (C : Type wG₁) [ρ.Structure C], Bundled.{wG₂} τ.Structure}
    (h₁ : IsThinAdjoint σ ρ F₁ G₁) (h₂ : IsThinAdjoint ρ τ F₂ G₂) :
    IsThinAdjoint σ τ (fun (A : Type wₐ) [τ.Structure A] ↦ F₁ (F₂ A))
      (fun (B : Type wb) [σ.Structure B] ↦ G₂ (G₁ B)) :=
  fun A _ B _ ↦ (h₁ (F₂ A) B).trans (h₂ A (G₁ B))

namespace LeftPultr

variable {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
variable {P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ}
variable {A : Type wₐ} [τ.Structure A] {B : Type wb} [σ.Structure B]

/-- The adjunction transpose sending a `σ`-homomorphism `h : LeftPultr P A →[σ] B` to a
`τ`-homomorphism `A →[τ] CentralPultr P B` via `a ↦ ⟨h.comp (LeftPultr.vertexHom a)⟩`. -/
def homToCentral [σ.IsRelational] [τ.IsRelational] (h : LeftPultr P A →[σ] B) :
    A →[τ] CentralPultr P B where
  toFun a := ⟨h.comp (vertexHom a)⟩
  map_fun' {_} fn := isEmptyElim fn
  map_rel' R x hx := by
    refine ⟨h.comp (edgeHom R hx), fun i ↦ ?_⟩
    ext p
    simp

/-- Evaluating `homToCentral h a` yields the composite homomorphism `h.comp (vertexHom a)`. -/
@[simp, grind =]
theorem homToCentral_apply [σ.IsRelational] [τ.IsRelational]
    (h : LeftPultr P A →[σ] B) (a : A) :
    (homToCentral h a).toHom = h.comp (vertexHom a) := by
  rfl

/-- Surjectivity of `LeftPultr.homToCentral`: every `k : A →[τ] CentralPultr P B` arises from at
least one `σ`-homomorphism `LeftPultr P A →[σ] B`. -/
theorem homToCentral_surjective [σ.IsRelational] [τ.IsRelational] :
    Function.Surjective (homToCentral (P := P) (A := A) (B := B)) := by
  intro k
  have hrel : ∀ {m : ℕ} (R : τ.Relations m) {x : Fin m → A}, RelMap R x →
      ∃ g : P.edge R →[σ] B, ∀ i : Fin m, g.comp (P.conn R i) = (k (x i)).toHom :=
    fun R _ hx ↦ (CentralPultr.relMap_iff R (k ∘ _)).mp (k.map_rel R _ hx)
  refine ⟨liftHom (fun a ↦ (k a).toHom)
    (fun R _ hx ↦ (hrel R hx).choose) (fun R _ hx i ↦ (hrel R hx).choose_spec i), ?_⟩
  ext a p
  rfl

/-- Naturality of `homToCentral` in the domain `A`. -/
theorem homToCentral_comp_map [σ.IsRelational] [τ.IsRelational]
    {A' : Type wₐ'} [τ.Structure A'] (f : A' →[τ] A) (h : LeftPultr P A →[σ] B) :
    homToCentral (h.comp (map f)) = (homToCentral h).comp f := by
  ext a p
  rfl

/-- Naturality of `homToCentral` in the codomain `B`. -/
theorem comp_homToCentral [σ.IsRelational] [τ.IsRelational]
    {B' : Type wb'} [σ.Structure B'] (β : B →[σ] B') (h : LeftPultr P A →[σ] B) :
    homToCentral (β.comp h) = (CentralPultr.map β).comp (homToCentral h) := by
  ext a p
  rfl

/-- Joint naturality of `homToCentral` in both arguments `(A, B)`. -/
theorem homToCentral_natural [σ.IsRelational] [τ.IsRelational]
    {A' : Type wₐ'} [τ.Structure A'] {B' : Type wb'} [σ.Structure B']
    (f : A' →[τ] A) (h : LeftPultr P A →[σ] B) (β : B →[σ] B') :
    homToCentral (β.comp (h.comp (map f))) =
      (CentralPultr.map β).comp ((homToCentral h).comp f) := by
  ext a p
  rfl

end LeftPultr

/-- Thin adjunction equivalence for a Pultr template `P`: `LeftPultr P A → B` iff
`A → CentralPultr P B`. -/
theorem nonemptyHom_leftPultr_iff {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    (A : Type wₐ) [τ.Structure A] (B : Type wb) [σ.Structure B]
    [σ.IsRelational] [τ.IsRelational] :
    NonemptyHom σ (LeftPultr P A) B ↔ NonemptyHom τ A (CentralPultr P B) := by
  rw [nonemptyHom_iff, nonemptyHom_iff]
  exact ⟨fun ⟨h⟩ ↦ ⟨LeftPultr.homToCentral h⟩, fun ⟨k⟩ ↦
    let ⟨h, _⟩ := LeftPultr.homToCentral_surjective (P := P) k
    ⟨h⟩⟩

/-- Every Pultr template `P` defines a thin adjunction `(LeftPultr P) ⊣ (CentralPultr P)`. -/
theorem isThinAdjoint_leftPultr_centralPultr {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    [σ.IsRelational] [τ.IsRelational] :
    IsThinAdjoint σ τ
      (fun (A : Type wₐ) [τ.Structure A] ↦ ⟨LeftPultr P A, inferInstance⟩)
      (fun (B : Type wb) [σ.Structure B] ↦ ⟨CentralPultr P B, inferInstance⟩) :=
  fun A _ B _ ↦ nonemptyHom_leftPultr_iff P A B

end Adjunction

/-! ### 5. Small-Structure Evaluations and Template Composition -/

section EvaluationAndComp

/-- Promoting a pair of mutually inverse `L`-homomorphisms to an `L`-isomorphism `A ≃[L] B`. -/
def Equiv.ofHomComp {L : Language.{u₁, v₁}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (φ : A →[L] B) (ψ : B →[L] A)
    (hleft : ψ.comp φ = Hom.id L A) (hright : φ.comp ψ = Hom.id L B) : A ≃[L] B where
  toFun := φ
  invFun := ψ
  left_inv a := DFunLike.congr_fun hleft a
  right_inv b := DFunLike.congr_fun hright b
  map_fun' f x := φ.map_fun f x
  map_rel' R x := ⟨fun h ↦ by
    have h' := ψ.map_rel R (φ ∘ x) h
    have hcomp : (ψ : B → A) ∘ (φ ∘ x) = x := funext fun i ↦ DFunLike.congr_fun hleft (x i)
    rwa [hcomp] at h', fun h ↦ φ.map_rel R x h⟩

/-- Applying `Equiv.ofHomComp` evaluates `φ`. -/
@[simp]
theorem Equiv.coe_ofHomComp {L : Language.{u₁, v₁}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (φ : A →[L] B) (ψ : B →[L] A)
    (hleft : ψ.comp φ = Hom.id L A) (hright : φ.comp ψ = Hom.id L B) :
    (Equiv.ofHomComp φ ψ hleft hright : A → B) = φ := by
  rfl

/-- Applying `(Equiv.ofHomComp φ ψ hleft hright).symm` evaluates `ψ`. -/
@[simp]
theorem Equiv.coe_symm_ofHomComp {L : Language.{u₁, v₁}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (φ : A →[L] B) (ψ : B →[L] A)
    (hleft : ψ.comp φ = Hom.id L A) (hright : φ.comp ψ = Hom.id L B) :
    ((Equiv.ofHomComp φ ψ hleft hright).symm : B → A) = ψ := by
  rfl

/-- Evaluating `LeftPultr P` on the one-vertex edgeless structure `vertexOne τ` yields a structure
isomorphic to `P.vertex`. -/
def leftPultrVertexOneEquiv {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ) [σ.IsRelational] :
    LeftPultr P (vertexOne τ) ≃[σ] P.vertex :=
  let φ : LeftPultr P (vertexOne τ) →[σ] P.vertex :=
    LeftPultr.liftHom
      (fun _ ↦ Hom.id σ P.vertex)
      (fun _ _ hx ↦ (vertexOne_relMap _ _ hx).elim)
      (fun _ _ hx _ ↦ (vertexOne_relMap _ _ hx).elim)
  let ψ : P.vertex →[σ] LeftPultr P (vertexOne τ) := LeftPultr.vertexHom ()
  Equiv.ofHomComp φ ψ
    (LeftPultr.hom_ext
      (fun a ↦ by
        rw [Subsingleton.elim a ()]
        rfl)
      (fun R _ hx ↦ (vertexOne_relMap R _ hx).elim))
    rfl

private def singletonRelEdgeCast {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    {k n : ℕ} {S : τ.Relations k} {R : τ.Relations n}
    (hn : n = k) (hR : hn ▸ R = S) : P.edge R →[σ] P.edge S :=
  match k, S, hn, hR with
  | _, _, rfl, rfl => Hom.id σ (P.edge R)

private theorem singletonRelEdgeCast_self {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ)
    {k : ℕ} (S : τ.Relations k) (hn : k = k) (hR : hn ▸ S = S) :
    singletonRelEdgeCast P hn hR = Hom.id σ (P.edge S) := by
  obtain rfl : hn = rfl := Subsingleton.elim hn rfl
  obtain rfl : hR = rfl := Subsingleton.elim hR rfl
  rfl

private def singletonRelEdgeHom {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ) [τ.IsRelational]
    {k : ℕ} (S : τ.Relations k) {n : ℕ} (R : τ.Relations n)
    {x : Fin n → singletonRel S} (hx : RelMap R x) : P.edge R →[σ] P.edge S :=
  let hn : n = k := by
    obtain ⟨hn, _⟩ := (singletonRel_relMap_iff S R x).mp hx
    exact hn
  let hR : hn ▸ R = S := by
    obtain ⟨_, hR, _⟩ := (singletonRel_relMap_iff S R x).mp hx
    exact hR
  singletonRelEdgeCast P hn hR

private theorem singletonRelEdgeHom_self {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ) [τ.IsRelational]
    {k : ℕ} (S : τ.Relations k) :
    singletonRelEdgeHom P S S (singletonRel_relMap_self S) = Hom.id σ (P.edge S) := by
  dsimp only [singletonRelEdgeHom]
  exact singletonRelEdgeCast_self P S _ _

private theorem singletonRelEdgeHom_compat {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ) [τ.IsRelational]
    {k : ℕ} (S : τ.Relations k) {n : ℕ} (R : τ.Relations n)
    {x : Fin n → singletonRel S} (hx : RelMap R x) (i : Fin n) :
    (singletonRelEdgeHom P S R hx).comp (P.conn R i) = P.conn S (x i) := by
  obtain ⟨hn, hR, hxeq⟩ := (singletonRel_relMap_iff S R x).mp hx
  subst hn
  have hR' : R = S := hR
  subst hR'
  have hxid : x = (id : singletonRel R → singletonRel R) :=
    funext fun j ↦ by simpa using hxeq j
  subst hxid
  rw [singletonRelEdgeHom_self]
  rfl

/-- Evaluating `LeftPultr P` on the single-tuple structure `singletonRel S` yields a structure
isomorphic to `P.edge S`. -/
def leftPultrSingletonRelEquiv {σ : Language.{u₁, v₁}} {τ : Language.{u₂, v₂}}
    (P : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ, wₑ} σ τ) [σ.IsRelational] [τ.IsRelational]
    {k : ℕ} (S : τ.Relations k) :
    LeftPultr P (singletonRel S) ≃[σ] P.edge S :=
  let φ : LeftPultr P (singletonRel S) →[σ] P.edge S :=
    LeftPultr.liftHom (fun i ↦ P.conn S i) (fun R _ hx ↦ singletonRelEdgeHom P S R hx)
      (fun R _ hx i ↦ singletonRelEdgeHom_compat P S R hx i)
  let ψ : P.edge S →[σ] LeftPultr P (singletonRel S) :=
    LeftPultr.edgeHom S (singletonRel_relMap_self S)
  Equiv.ofHomComp φ ψ
    (LeftPultr.hom_ext
      (fun i ↦ by
        change ψ.comp (φ.comp (LeftPultr.vertexHom i)) = LeftPultr.vertexHom i
        rw [LeftPultr.liftHom_comp_vertexHom]
        exact LeftPultr.edgeHom_comp_conn S (singletonRel_relMap_self S) i)
      (fun {n} R {x} hx ↦ by
        change ψ.comp (φ.comp (LeftPultr.edgeHom R hx)) = LeftPultr.edgeHom R hx
        rw [LeftPultr.liftHom_comp_edgeHom]
        obtain ⟨hn, hR, hxeq⟩ := (singletonRel_relMap_iff S R x).mp hx
        subst hn
        have hR' : R = S := hR
        subst hR'
        have hxid : x = (id : singletonRel R → singletonRel R) :=
          funext fun j ↦ by simpa using hxeq j
        subst hxid
        rw [singletonRelEdgeHom_self]
        rfl))
    ((LeftPultr.liftHom_comp_edgeHom (fun (i : singletonRel S) ↦ P.conn S i)
        (fun R _ hx ↦ singletonRelEdgeHom P S R hx)
        (fun R _ hx i ↦ singletonRelEdgeHom_compat P S R hx i)
        S (singletonRel_relMap_self S)).trans
      (singletonRelEdgeHom_self P S))

/-- Composition of Pultr templates: given `P₁ : PultrTemplate σ ρ` and `P₂ : PultrTemplate ρ τ`,
`P₁.comp P₂ : PultrTemplate σ τ` replaces the vertex and edge structures of `P₂` by their images
under `LeftPultr P₁`. -/
@[expose]
def PultrTemplate.comp {σ : Language.{u₁, v₁}} {ρ : Language.{u₂, v₂}} {τ : Language.{u₃, v₃}}
    (P₁ : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ₁, wₑ₁} σ ρ)
    (P₂ : PultrTemplate.{u₂, v₂, u₃, v₃, wₚ₂, wₑ₂} ρ τ) [σ.IsRelational] :
    PultrTemplate.{u₁, v₁, u₃, v₃, max v₂ wₚ₂ wₚ₁ wₑ₁, max v₂ wₑ₂ wₚ₁ wₑ₁} σ τ where
  vertex := ⟨LeftPultr P₁ P₂.vertex, inferInstance⟩
  edge R := ⟨LeftPultr P₁ (P₂.edge R), inferInstance⟩
  conn R i := LeftPultr.map (P₂.conn R i)

/-- Associativity of the left Pultr functor up to homomorphic equivalence:
`LeftPultr (P₁.comp P₂) A` is homomorphically equivalent to `LeftPultr P₁ (LeftPultr P₂ A)`. -/
theorem homEquiv_leftPultr_comp {σ : Language.{u₁, v₁}} {ρ : Language.{u₂, v₂}}
    {τ : Language.{u₃, v₃}}
    (P₁ : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ₁, wₑ₁} σ ρ)
    (P₂ : PultrTemplate.{u₂, v₂, u₃, v₃, wₚ₂, wₑ₂} ρ τ)
    (A : Type wₐ) [τ.Structure A] [σ.IsRelational] [ρ.IsRelational] :
    HomEquiv σ (LeftPultr (P₁.comp P₂) A) (LeftPultr P₁ (LeftPultr P₂ A)) := by
  rw [homEquiv_iff, nonemptyHom_iff, nonemptyHom_iff]
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · refine LeftPultr.liftHom
      (fun a ↦ LeftPultr.map (P := P₁) (LeftPultr.vertexHom a))
      (fun R _ hx ↦ LeftPultr.map (P := P₁) (LeftPultr.edgeHom R hx))
      (fun {k} R {x} hx i ↦ ?_)
    change (LeftPultr.map (P := P₁) (LeftPultr.edgeHom R hx)).comp
      (LeftPultr.map (P := P₁) (P₂.conn R i)) =
      LeftPultr.map (P := P₁) (LeftPultr.vertexHom (x i))
    rw [← LeftPultr.map_comp, LeftPultr.edgeHom_comp_conn]
  · let hv₁ : LeftPultr P₂ A → P₁.vertex →[σ] LeftPultr (P₁.comp P₂) A :=
      Quot.lift
        (fun s ↦ match s with
          | Sum.inl (a, p₂) =>
              (LeftPultr.vertexHom (P := P₁.comp P₂) a).comp (LeftPultr.vertexHom (P := P₁) p₂)
          | Sum.inr ⟨_, R, ⟨_, hx⟩, e₂⟩ =>
              (LeftPultr.edgeHom (P := P₁.comp P₂) R hx).comp
                (LeftPultr.vertexHom (P := P₁) e₂))
        (fun _ _ h ↦ by
          cases h with
          | glue R x hx i p₂ =>
              ext q
              change LeftPultr.edgeHom (P := P₁.comp P₂) R hx
                  (LeftPultr.vertexHom (P := P₁) (P₂.conn R i p₂) q) =
                LeftPultr.vertexHom (P := P₁.comp P₂) (x i)
                  (LeftPultr.vertexHom (P := P₁) p₂ q)
              rw [← LeftPultr.map_vertexHom_apply (P := P₁) (P₂.conn R i) p₂ q]
              exact LeftPultr.edgeHom_conn_apply (P := P₁.comp P₂) R hx i
                (LeftPultr.vertexHom (P := P₁) p₂ q))
    have hrel₁ : ∀ {m : ℕ} (Q : ρ.Relations m) {y : Fin m → LeftPultr P₂ A},
        RelMap Q y → ∃ f : P₁.edge Q →[σ] LeftPultr (P₁.comp P₂) A,
          ∀ j : Fin m, f.comp (P₁.conn Q j) = hv₁ (y j) := by
      intro m Q y hy
      rw [LeftPultr.relMap_iff] at hy
      rcases hy with ⟨a, z, hz, rfl⟩ | ⟨k, R, x, hx, z, hz, rfl⟩
      · refine ⟨(LeftPultr.vertexHom (P := P₁.comp P₂) a).comp
          (LeftPultr.edgeHom (P := P₁) Q hz), fun j ↦ ?_⟩
        ext p
        change LeftPultr.vertexHom (P := P₁.comp P₂) a
            (LeftPultr.edgeHom (P := P₁) Q hz (P₁.conn Q j p)) =
          hv₁ (LeftPultr.vertexHom a (z j)) p
        rw [LeftPultr.edgeHom_conn_apply]
        rfl
      · refine ⟨(LeftPultr.edgeHom (P := P₁.comp P₂) R hx).comp
          (LeftPultr.edgeHom (P := P₁) Q hz), fun j ↦ ?_⟩
        ext p
        change LeftPultr.edgeHom (P := P₁.comp P₂) R hx
            (LeftPultr.edgeHom (P := P₁) Q hz (P₁.conn Q j p)) =
          hv₁ (LeftPultr.edgeHom R hx (z j)) p
        rw [LeftPultr.edgeHom_conn_apply]
        rfl
    exact LeftPultr.liftHom hv₁ (fun Q _ hy ↦ (hrel₁ Q hy).choose)
      (fun Q _ hy j ↦ (hrel₁ Q hy).choose_spec j)

/-- Contravariant associativity of the central Pultr functor up to homomorphic equivalence:
`CentralPultr (P₁.comp P₂) B` is homomorphically equivalent to
`CentralPultr P₂ (CentralPultr P₁ B)`. -/
theorem homEquiv_centralPultr_comp {σ : Language.{u₁, v₁}} {ρ : Language.{u₂, v₂}}
    {τ : Language.{u₃, v₃}}
    (P₁ : PultrTemplate.{u₁, v₁, u₂, v₂, wₚ₁, wₑ₁} σ ρ)
    (P₂ : PultrTemplate.{u₂, v₂, u₃, v₃, wₚ₂, wₑ₂} ρ τ)
    (B : Type wb) [σ.Structure B] [σ.IsRelational] [ρ.IsRelational] [τ.IsRelational] :
    HomEquiv τ (CentralPultr (P₁.comp P₂) B) (CentralPultr P₂ (CentralPultr P₁ B)) := by
  have hadj_comp := IsThinAdjoint.comp (isThinAdjoint_leftPultr_centralPultr P₁)
    (isThinAdjoint_leftPultr_centralPultr P₂)
  have hadj₂ := (IsThinAdjoint.congr_left
    (F₁ := fun (A : Type _) [τ.Structure A] ↦
      (⟨LeftPultr P₁ (LeftPultr P₂ A), inferInstance⟩ : Bundled σ.Structure))
    (F₂ := fun (A : Type _) [τ.Structure A] ↦
      (⟨LeftPultr (P₁.comp P₂) A, inferInstance⟩ : Bundled σ.Structure))
    (fun A _ ↦ (homEquiv_leftPultr_comp P₁ P₂ A).symm)).mp hadj_comp
  exact IsThinAdjoint.homEquiv_right (isThinAdjoint_leftPultr_centralPultr (P₁.comp P₂)) hadj₂ B

end EvaluationAndComp

/-! ### 6. Concrete Non-Vacuity Witness (Arc-Graph Template) -/

section ArcGraphWitness

/-- Directed 2-edge path `0 → 1 → 2` on `Fin 3` in `FirstOrder.Language.graph`. -/
@[expose]
def dirPathTwo : Bundled.{0} Language.graph.Structure :=
  ⟨Fin 3,
    ⟨fun {_} ↦ isEmptyElim,
      fun {n} R x ↦ match n, R with
        | 2, .adj => (x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 2)⟩⟩

/-- The underlying carrier type of `dirPathTwo` is `Fin 3`. -/
@[simp]
theorem coe_dirPathTwo : (dirPathTwo : Type) = Fin 3 := by
  rfl

/-- Canonical `Fintype` instance on `dirPathTwo` inherited from `Fin 3`. -/
instance instFintypeDirPathTwo : Fintype dirPathTwo :=
  inferInstanceAs (Fintype (Fin 3))

/-- Characterization of adjacency in `dirPathTwo`. -/
@[simp]
theorem dirPathTwo_relMap_iff (x : Fin 2 → dirPathTwo) :
    RelMap Language.adj x ↔
      (x 0 = (0 : Fin 3) ∧ x 1 = (1 : Fin 3)) ∨ (x 0 = (1 : Fin 3) ∧ x 1 = (2 : Fin 3)) := by
  rfl

/-- First arc inclusion `0 ↦ 0, 1 ↦ 1` from `singletonRel adj` into `dirPathTwo`. -/
def arcGraphConn0 : singletonRel Language.adj →[Language.graph] dirPathTwo where
  toFun := Fin.castSucc
  map_fun' {_} f := isEmptyElim f
  map_rel' {n} R x hx := by
    obtain ⟨rfl, rfl, hxeq⟩ := (singletonRel_relMap_iff Language.adj R x).mp hx
    have hxid : x = id := funext fun j ↦ by simpa using hxeq j
    subst hxid
    exact Or.inl ⟨rfl, rfl⟩

/-- Second arc inclusion `0 ↦ 1, 1 ↦ 2` from `singletonRel adj` into `dirPathTwo`. -/
def arcGraphConn1 : singletonRel Language.adj →[Language.graph] dirPathTwo where
  toFun := Fin.succ
  map_fun' {_} f := isEmptyElim f
  map_rel' {n} R x hx := by
    obtain ⟨rfl, rfl, hxeq⟩ := (singletonRel_relMap_iff Language.adj R x).mp hx
    have hxid : x = id := funext fun j ↦ by simpa using hxeq j
    subst hxid
    exact Or.inr ⟨rfl, rfl⟩

/-- Applying `arcGraphConn0` evaluates `Fin.castSucc`. -/
theorem arcGraphConn0_apply (i : Fin 2) : arcGraphConn0 i = Fin.castSucc i := by
  rfl

/-- Applying `arcGraphConn1` evaluates `Fin.succ`. -/
theorem arcGraphConn1_apply (i : Fin 2) : arcGraphConn1 i = Fin.succ i := by
  rfl

/-- The directed *arc-graph template* (line digraph construction): `vertex` is the single directed
edge `singletonRel adj`, `edge` is the directed 2-edge path `dirPathTwo`, and `conn` embeds the
first and second arcs `0 → 1` and `1 → 2`. -/
@[expose]
def arcGraphTemplate : PultrTemplate.{0, 0, 0, 0, 0, 0} Language.graph Language.graph where
  vertex := singletonRel Language.adj
  edge {k} R := match k, R with | 2, .adj => dirPathTwo
  conn {k} R i := match k, R with
    | 2, .adj => if i = 0 then arcGraphConn0 else arcGraphConn1

/-- `arcGraphTemplate` is a finite Pultr template. -/
theorem arcGraphTemplate_isFinite : arcGraphTemplate.IsFinite := by
  refine ⟨inferInstanceAs (Finite (Fin 2)), fun {k} R ↦ ?_⟩
  cases R
  exact inferInstanceAs (Finite (Fin 3))

/-- The vertices of `CentralPultr arcGraphTemplate G` are canonically in bijection with the
directed edges `{ p : G × G // RelMap adj ![p.1, p.2] }` of `G`. -/
def centralPultrArcGraphEquiv (G : Type w) [Language.graph.Structure G] :
    CentralPultr arcGraphTemplate G ≃ { p : G × G // RelMap Language.adj ![p.1, p.2] } where
  toFun e := ⟨(e.toHom (0 : Fin 2), e.toHom (1 : Fin 2)), by
    have hrel := e.toHom.map_rel Language.adj id (singletonRel_relMap_self Language.adj)
    have hid : ![e.toHom (0 : Fin 2), e.toHom (1 : Fin 2)] =
        e.toHom ∘ (id : Fin 2 → Fin 2) :=
      funext fun (i : Fin 2) ↦ by fin_cases i <;> rfl
    rw [hid]
    exact hrel⟩
  invFun p := ⟨{
    toFun := ![p.1.1, p.1.2]
    map_fun' {_} f := isEmptyElim f
    map_rel' {n} R x hx := by
      cases R
      have hxid : x = (id : singletonRel Language.adj → singletonRel Language.adj) :=
        ((singletonRel_relMap_same Language.adj Language.adj x).mp hx).2
      have hcomp : ![p.1.1, p.1.2] ∘ x = ![p.1.1, p.1.2] := by
        rw [hxid]
        rfl
      change RelMap Language.adj (![p.1.1, p.1.2] ∘ x)
      rw [hcomp]
      exact p.2 }⟩
  left_inv e := by
    have hpt : ∀ j : Fin 2, (![e.toHom (0 : Fin 2), e.toHom (1 : Fin 2)] j) = e.toHom j :=
      fun j ↦ by fin_cases j <;> rfl
    exact CentralPultr.ext (Hom.ext fun i ↦ hpt i)
  right_inv p := by
    ext <;> rfl

/-- Evaluating `centralPultrArcGraphEquiv G` extracts the endpoint pair of an arc. -/
@[simp]
theorem centralPultrArcGraphEquiv_apply (G : Type w) [Language.graph.Structure G]
    (e : CentralPultr arcGraphTemplate G) :
    (centralPultrArcGraphEquiv G e).1 = (e.toHom (0 : Fin 2), e.toHom (1 : Fin 2)) := by
  rfl

/-- Applying `(centralPultrArcGraphEquiv G).symm` evaluates `![p.1.1, p.1.2]`. -/
@[simp]
theorem centralPultrArcGraphEquiv_symm_apply (G : Type w) [Language.graph.Structure G]
    (p : { p : G × G // RelMap Language.adj ![p.1, p.2] }) (i : Fin 2) :
    ((centralPultrArcGraphEquiv G).symm p).toHom i = ![p.1.1, p.1.2] i := by
  rfl

/-- Adjacency in `CentralPultr arcGraphTemplate G` holds between arcs `e₁` and `e₂` iff the head
of `e₁` equals the tail of `e₂` (encoding consecutive arc pairs `((u, v), (v, w))`). -/
theorem centralPultr_arcGraph_relMap_iff (G : Type w) [Language.graph.Structure G]
    (e₁ e₂ : CentralPultr arcGraphTemplate G) :
    RelMap Language.adj ![e₁, e₂] ↔ e₁.toHom (1 : Fin 2) = e₂.toHom (0 : Fin 2) := by
  rw [CentralPultr.relMap_iff]
  constructor
  · rintro ⟨g, hg⟩
    have h0 := DFunLike.congr_fun (hg 0) (1 : Fin 2)
    have h1 := DFunLike.congr_fun (hg 1) (0 : Fin 2)
    exact h0.symm.trans h1
  · intro hmid
    have he₁ : RelMap Language.adj ![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2)] := by
      have hrel := e₁.toHom.map_rel Language.adj id (singletonRel_relMap_self Language.adj)
      have hid : ![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2)] =
          e₁.toHom ∘ (id : Fin 2 → Fin 2) :=
        funext fun (i : Fin 2) ↦ by fin_cases i <;> rfl
      rw [hid]
      exact hrel
    have he₂ : RelMap Language.adj ![e₂.toHom (0 : Fin 2), e₂.toHom (1 : Fin 2)] := by
      have hrel := e₂.toHom.map_rel Language.adj id (singletonRel_relMap_self Language.adj)
      have hid : ![e₂.toHom (0 : Fin 2), e₂.toHom (1 : Fin 2)] =
          e₂.toHom ∘ (id : Fin 2 → Fin 2) :=
        funext fun (i : Fin 2) ↦ by fin_cases i <;> rfl
      rw [hid]
      exact hrel
    refine ⟨{
      toFun := ![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2), e₂.toHom (1 : Fin 2)]
      map_fun' {_} f := isEmptyElim f
      map_rel' {n} R x hx := by
        cases R
        have hx' : (x 0 = (0 : Fin 3) ∧ x 1 = (1 : Fin 3)) ∨
            (x 0 = (1 : Fin 3) ∧ x 1 = (2 : Fin 3)) := hx
        rcases hx' with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
        · have hxcomp :
              (![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2), e₂.toHom (1 : Fin 2)] :
                Fin 3 → G) ∘ x = ![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2)] := by
            ext j
            fin_cases j
            · change ![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2), e₂.toHom (1 : Fin 2)]
                (x 0) = e₁.toHom (0 : Fin 2)
              rw [hx0]
              rfl
            · change ![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2), e₂.toHom (1 : Fin 2)]
                (x 1) = e₁.toHom (1 : Fin 2)
              rw [hx1]
              rfl
          change RelMap Language.adj
            ((![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2), e₂.toHom (1 : Fin 2)] :
              Fin 3 → G) ∘ x)
          rw [hxcomp]
          exact he₁
        · have hxcomp :
              (![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2), e₂.toHom (1 : Fin 2)] :
                Fin 3 → G) ∘ x = ![e₂.toHom (0 : Fin 2), e₂.toHom (1 : Fin 2)] := by
            ext j
            fin_cases j
            · change ![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2), e₂.toHom (1 : Fin 2)]
                (x 0) = e₂.toHom (0 : Fin 2)
              rw [hx0, ← hmid]
              rfl
            · change ![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2), e₂.toHom (1 : Fin 2)]
                (x 1) = e₂.toHom (1 : Fin 2)
              rw [hx1]
              rfl
          change RelMap Language.adj
            ((![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2), e₂.toHom (1 : Fin 2)] :
              Fin 3 → G) ∘ x)
          rw [hxcomp]
          exact he₂ }, fun i ↦ ?_⟩
    fin_cases i
    · have h0 : ∀ j : Fin 2,
          ![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2), e₂.toHom (1 : Fin 2)]
            (arcGraphConn0 j) = e₁.toHom j :=
        fun j ↦ by fin_cases j <;> rfl
      exact Hom.ext fun j ↦ h0 j
    · have h1 : ∀ j : Fin 2,
          ![e₁.toHom (0 : Fin 2), e₁.toHom (1 : Fin 2), e₂.toHom (1 : Fin 2)]
            (arcGraphConn1 j) = e₂.toHom j :=
        fun j ↦ by
          fin_cases j
          · exact hmid
          · rfl
      exact Hom.ext fun j ↦ h1 j

/-- Evaluating `LeftPultr arcGraphTemplate` on `vertexOne` recovers `singletonRel adj`. -/
def leftPultrArcGraphVertexOneEquiv :
    LeftPultr arcGraphTemplate (vertexOne Language.graph) ≃[Language.graph]
      singletonRel Language.adj :=
  leftPultrVertexOneEquiv arcGraphTemplate

/-- Evaluating `LeftPultr arcGraphTemplate` on `singletonRel adj` recovers `dirPathTwo`. -/
def leftPultrArcGraphSingletonRelEquiv :
    LeftPultr arcGraphTemplate (singletonRel Language.adj) ≃[Language.graph] dirPathTwo :=
  leftPultrSingletonRelEquiv arcGraphTemplate Language.adj

end ArcGraphWitness

end PaperLib.FirstOrder.Language
