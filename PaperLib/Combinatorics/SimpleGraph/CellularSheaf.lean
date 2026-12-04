/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.OneComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cellular Sheaves on Simple Graphs, Coboundary Operators, and Sheaf Cohomology

This module develops cellular sheaves over a simple graph `G : SimpleGraph V` with coefficients
in a commutative ring `R`, dual to cellular cosheaves and proved under standard Lean axioms:

1. **Cellular sheaves, morphisms, and isomorphisms (`SimpleGraph.CellularSheaf`,
   `CellularSheaf.Hom`, `CellularSheaf.Iso`)**: a cellular sheaf assigns `R`-module stalks
   `vertexStalk v` to vertices `v : V`, `edgeStalk e` to edges `e : G.edgeSet`, and `R`-linear
   restriction maps `restrictMap v e hv : vertexStalk v →ₗ[R] edgeStalk e` for every incidence
   `v ∈ e.1`.
2. **Cochains, oriented coboundary operator, local consensus, and cohomology (`Cochain0`,
   `Cochain1`, `coboundary`, `IsGlobalSection`, `H0`, `H1`)**: for any edge orientation
   `orient : G.EdgeOrientation`, the coboundary map `coboundary F orient : F.Cochain0 →ₗ[R]
   F.Cochain1` sends `x` at edge `e` to `F_{dst(e) → e}(x_{dst(e)}) - F_{src(e) → e}(x_{src(e)})`.
   Orientation changes flip edge signs without changing `H0 = ker (coboundary F orient)`, which
   coincides with the orientation-free global consensus locus `IsGlobalSection`.
3. **Standard constructions (`constantSheaf`, `scalarCellularSheaf`, `induce`)**: constant
   cellular sheaves (whose zeroth cohomology on a connected graph is canonically isomorphic to
   the coefficient module), one-dimensional scalar cellular sheaves specified by incidence weights,
   and induced cellular sheaves on vertex subsets `S : Set V`.

## Main declarations

* `SimpleGraph.CellularSheaf`, `SimpleGraph.CellularSheaf.Hom`,
  `SimpleGraph.CellularSheaf.Iso`: cellular sheaves, morphisms, and isomorphisms on `G`.
* `SimpleGraph.CellularSheaf.Cochain0`, `SimpleGraph.CellularSheaf.Cochain1`,
  `SimpleGraph.CellularSheaf.coboundary`, `SimpleGraph.CellularSheaf.IsGlobalSection`,
  `SimpleGraph.CellularSheaf.H0`, `SimpleGraph.CellularSheaf.H1`: cochain spaces, oriented
  coboundary map, orientation-free global sections, and zeroth/first sheaf cohomology.
* `SimpleGraph.CellularSheaf.coboundary_reverse`,
  `SimpleGraph.CellularSheaf.coboundary_apply_eq_of_src_eq`,
  `SimpleGraph.CellularSheaf.coboundary_apply_eq_neg_of_src_ne`,
  `SimpleGraph.CellularSheaf.mem_h0_iff_isGlobalSection`,
  `SimpleGraph.CellularSheaf.h0_congr_orient`: orientation transformation and invariance of `H0`.
* `SimpleGraph.constantSheaf`, `SimpleGraph.constantSheafH0Equiv`,
  `SimpleGraph.scalarCellularSheaf`, `SimpleGraph.CellularSheaf.induce`: constant, scalar, and
  induced cellular sheaves.
-/

public section

namespace SimpleGraph

universe u v w

/-! ### Cellular Sheaves and Morphisms -/

@[expose] section Definitions

variable {V : Type u} (G : SimpleGraph V) (R : Type v) [CommRing R]

/-- A cellular sheaf over a simple graph `G` with coefficients in `R`, consisting of `R`-module
stalks over every vertex and edge together with `R`-linear restriction maps along every incidence
`v ∈ e.1`. -/
structure CellularSheaf where
  /-- The stalk `R`-module assigned to each vertex `v : V`. -/
  vertexStalk : V → Type w
  /-- The stalk `R`-module assigned to each edge `e : G.edgeSet`. -/
  edgeStalk : G.edgeSet → Type w
  /-- Additive commutative group structure on each vertex stalk. -/
  instAddCommGroupVertex : ∀ v : V, AddCommGroup (vertexStalk v) := by infer_instance
  /-- `R`-module structure on each vertex stalk. -/
  instModuleVertex : ∀ v : V, Module R (vertexStalk v) := by infer_instance
  /-- Additive commutative group structure on each edge stalk. -/
  instAddCommGroupEdge : ∀ e : G.edgeSet, AddCommGroup (edgeStalk e) := by infer_instance
  /-- `R`-module structure on each edge stalk. -/
  instModuleEdge : ∀ e : G.edgeSet, Module R (edgeStalk e) := by infer_instance
  /-- The linear incidence restriction map `F_{v → e} : F_v →ₗ[R] F_e` for `v ∈ e.1`. -/
  restrictMap : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → vertexStalk v →ₗ[R] edgeStalk e

attribute [instance] CellularSheaf.instAddCommGroupVertex CellularSheaf.instModuleVertex
  CellularSheaf.instAddCommGroupEdge CellularSheaf.instModuleEdge

end Definitions

namespace CellularSheaf

section Morphisms

variable {V : Type u} {G : SimpleGraph V} {R : Type v} [CommRing R]

/-- A morphism `φ : F → F'` of cellular sheaves over `(G, R)`, given by stalkwise `R`-linear maps
commuting with every incidence restriction map. -/
@[ext]
structure Hom (F F' : G.CellularSheaf R) where
  /-- Stalkwise linear map on vertices `φ_v : F_v →ₗ[R] F'_v`. -/
  onVertex : ∀ v : V, F.vertexStalk v →ₗ[R] F'.vertexStalk v
  /-- Stalkwise linear map on edges `φ_e : F_e →ₗ[R] F'_e`. -/
  onEdge : ∀ e : G.edgeSet, F.edgeStalk e →ₗ[R] F'.edgeStalk e
  /-- Compatibility with incidence restriction maps: `F'_{v → e} ∘ φ_v = φ_e ∘ F_{v → e}`. -/
  comm_restrict : ∀ (v : V) (e : G.edgeSet) (hv : v ∈ e.1) (x : F.vertexStalk v),
    F'.restrictMap v e hv (onVertex v x) = onEdge e (F.restrictMap v e hv x)

namespace Hom

/-- The identity morphism on a cellular sheaf `F`. -/
def id (F : G.CellularSheaf R) : Hom F F where
  onVertex _ := LinearMap.id
  onEdge _ := LinearMap.id
  comm_restrict _ _ _ _ := rfl

@[simp, grind =]
theorem id_onVertex (F : G.CellularSheaf R) (v : V) :
    (id F).onVertex v = LinearMap.id := by rfl

@[simp, grind =]
theorem id_onEdge (F : G.CellularSheaf R) (e : G.edgeSet) :
    (id F).onEdge e = LinearMap.id := by rfl

/-- Composition of cellular sheaf morphisms. -/
def comp {F₁ F₂ F₃ : G.CellularSheaf R} (ψ : Hom F₂ F₃) (φ : Hom F₁ F₂) : Hom F₁ F₃ where
  onVertex v := (ψ.onVertex v).comp (φ.onVertex v)
  onEdge e := (ψ.onEdge e).comp (φ.onEdge e)
  comm_restrict v e hv x := by
    simp only [LinearMap.comp_apply, ψ.comm_restrict, φ.comm_restrict]

@[simp, grind =]
theorem comp_onVertex {F₁ F₂ F₃ : G.CellularSheaf R} (ψ : Hom F₂ F₃) (φ : Hom F₁ F₂) (v : V) :
    (ψ.comp φ).onVertex v = (ψ.onVertex v).comp (φ.onVertex v) := by rfl

@[simp, grind =]
theorem comp_onEdge {F₁ F₂ F₃ : G.CellularSheaf R} (ψ : Hom F₂ F₃) (φ : Hom F₁ F₂)
    (e : G.edgeSet) :
    (ψ.comp φ).onEdge e = (ψ.onEdge e).comp (φ.onEdge e) := by rfl

@[simp]
theorem comp_id {F₁ F₂ : G.CellularSheaf R} (φ : Hom F₁ F₂) : φ.comp (id F₁) = φ := by
  ext <;> rfl

@[simp]
theorem id_comp {F₁ F₂ : G.CellularSheaf R} (φ : Hom F₁ F₂) : (id F₂).comp φ = φ := by
  ext <;> rfl

/-- Associativity of cellular sheaf morphism composition. -/
theorem comp_assoc {F₁ F₂ F₃ F₄ : G.CellularSheaf R}
    (χ : Hom F₃ F₄) (ψ : Hom F₂ F₃) (φ : Hom F₁ F₂) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  ext <;> rfl

end Hom

/-- An isomorphism `e : F ≃ F'` of cellular sheaves over `(G, R)`, consisting of stalkwise linear
equivalences commuting with every incidence restriction map. -/
@[ext]
structure Iso (F F' : G.CellularSheaf R) where
  /-- Stalkwise linear equivalence on vertices `F_v ≃ₗ[R] F'_v`. -/
  vertexEquiv : ∀ v : V, F.vertexStalk v ≃ₗ[R] F'.vertexStalk v
  /-- Stalkwise linear equivalence on edges `F_e ≃ₗ[R] F'_e`. -/
  edgeEquiv : ∀ e : G.edgeSet, F.edgeStalk e ≃ₗ[R] F'.edgeStalk e
  /-- Compatibility with incidence restriction maps. -/
  comm_restrict : ∀ (v : V) (e : G.edgeSet) (hv : v ∈ e.1) (x : F.vertexStalk v),
    F'.restrictMap v e hv (vertexEquiv v x) = edgeEquiv e (F.restrictMap v e hv x)

namespace Iso

/-- Reflexivity isomorphism of a cellular sheaf. -/
def refl (F : G.CellularSheaf R) : Iso F F where
  vertexEquiv _ := LinearEquiv.refl R _
  edgeEquiv _ := LinearEquiv.refl R _
  comm_restrict _ _ _ _ := rfl

/-- Symmetry of cellular sheaf isomorphisms. -/
def symm {F F' : G.CellularSheaf R} (e : Iso F F') : Iso F' F where
  vertexEquiv v := (e.vertexEquiv v).symm
  edgeEquiv ed := (e.edgeEquiv ed).symm
  comm_restrict v ed hv y := by
    apply (e.edgeEquiv ed).injective
    simp only [LinearEquiv.apply_symm_apply]
    rw [← e.comm_restrict v ed hv ((e.vertexEquiv v).symm y), LinearEquiv.apply_symm_apply]

/-- Transitivity of cellular sheaf isomorphisms. -/
def trans {F₁ F₂ F₃ : G.CellularSheaf R} (e₁ : Iso F₁ F₂) (e₂ : Iso F₂ F₃) : Iso F₁ F₃ where
  vertexEquiv v := (e₁.vertexEquiv v).trans (e₂.vertexEquiv v)
  edgeEquiv ed := (e₁.edgeEquiv ed).trans (e₂.edgeEquiv ed)
  comm_restrict v ed hv x := by
    simp only [LinearEquiv.trans_apply, e₂.comm_restrict, e₁.comm_restrict]

/-- Forgetful morphism `F → F'` underlying a cellular sheaf isomorphism. -/
def toHom {F F' : G.CellularSheaf R} (e : Iso F F') : Hom F F' where
  onVertex v := (e.vertexEquiv v).toLinearMap
  onEdge ed := (e.edgeEquiv ed).toLinearMap
  comm_restrict := e.comm_restrict

/-- Inverse morphism `F' → F` underlying a cellular sheaf isomorphism. -/
def invHom {F F' : G.CellularSheaf R} (e : Iso F F') : Hom F' F :=
  e.symm.toHom

@[simp]
theorem invHom_comp_toHom {F F' : G.CellularSheaf R} (e : Iso F F') :
    e.invHom.comp e.toHom = Hom.id F := by
  ext x y
  · exact (e.vertexEquiv x).symm_apply_apply y
  · exact (e.edgeEquiv x).symm_apply_apply y

@[simp]
theorem toHom_comp_invHom {F F' : G.CellularSheaf R} (e : Iso F F') :
    e.toHom.comp e.invHom = Hom.id F' :=
  e.symm.invHom_comp_toHom

end Iso

end Morphisms

/-! ### Cochains, Oriented Coboundary Operator, and Sheaf Cohomology -/

section Cohomology

variable {V : Type u} {G : SimpleGraph V} {R : Type v} [CommRing R]

/-- The `0`-cochain space `C^0(G; F) = ∏_{v ∈ V} F_v` of a cellular sheaf `F`. -/
abbrev Cochain0 (F : G.CellularSheaf R) : Type _ :=
  (v : V) → F.vertexStalk v

/-- The `1`-cochain space `C^1(G; F) = ∏_{e ∈ E} F_e` of a cellular sheaf `F`. -/
abbrev Cochain1 (F : G.CellularSheaf R) : Type _ :=
  (e : G.edgeSet) → F.edgeStalk e

/-- The coboundary operator `δ_F : C^0(G; F) →ₗ[R] C^1(G; F)` induced by an edge orientation
`orient : G.EdgeOrientation`, sending `x` on edge `e` to
`F_{dst(e) → e}(x_{dst(e)}) - F_{src(e) → e}(x_{src(e)})`. -/
def coboundary (F : G.CellularSheaf R) (orient : G.EdgeOrientation) :
    F.Cochain0 →ₗ[R] F.Cochain1 where
  toFun x e :=
    F.restrictMap (orient.dst e) e (orient.dst_mem e) (x (orient.dst e)) -
      F.restrictMap (orient.src e) e (orient.src_mem e) (x (orient.src e))
  map_add' x y := by
    ext e
    simp only [Pi.add_apply, map_add, sub_add_sub_comm]
  map_smul' r x := by
    ext e
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub]

/-- Definitional formula for `CellularSheaf.coboundary`. -/
theorem coboundary_def (F : G.CellularSheaf R) (orient : G.EdgeOrientation) :
    ⇑(F.coboundary orient) = fun (x : F.Cochain0) (e : G.edgeSet) ↦
      F.restrictMap (orient.dst e) e (orient.dst_mem e) (x (orient.dst e)) -
        F.restrictMap (orient.src e) e (orient.src_mem e) (x (orient.src e)) := by
  rfl

@[simp, grind =]
theorem coboundary_apply (F : G.CellularSheaf R) (orient : G.EdgeOrientation)
    (x : F.Cochain0) (e : G.edgeSet) :
    F.coboundary orient x e =
      F.restrictMap (orient.dst e) e (orient.dst_mem e) (x (orient.dst e)) -
        F.restrictMap (orient.src e) e (orient.src_mem e) (x (orient.src e)) := by
  rfl

private lemma restrictMap_eval_eq (F : G.CellularSheaf R) {u v : V} (h : u = v)
    (e : G.edgeSet) (hu : u ∈ e.1) (hv : v ∈ e.1) (x : F.Cochain0) :
    F.restrictMap u e hu (x u) = F.restrictMap v e hv (x v) := by
  subst h
  rfl

private lemma restrictMap_pair_eq (F : G.CellularSheaf R) (u v : V) {e₁ e₂ : G.edgeSet}
    (he : e₁ = e₂) (hu₁ : u ∈ e₁.1) (hv₁ : v ∈ e₁.1) (hu₂ : u ∈ e₂.1) (hv₂ : v ∈ e₂.1)
    (x : F.Cochain0) :
    (F.restrictMap u e₁ hu₁ (x u) = F.restrictMap v e₁ hv₁ (x v)) ↔
      (F.restrictMap u e₂ hu₂ (x u) = F.restrictMap v e₂ hv₂ (x v)) := by
  subst he
  rfl

/-- Reversing the edge orientation negates the coboundary operator. -/
@[simp]
theorem coboundary_reverse (F : G.CellularSheaf R) (orient : G.EdgeOrientation) :
    F.coboundary orient.reverse = - F.coboundary orient := by
  ext x e
  simp only [coboundary_apply, LinearMap.neg_apply, Pi.neg_apply, neg_sub]
  rw [restrictMap_eval_eq F (orient.reverse_dst e) e _ (orient.src_mem e) x,
    restrictMap_eval_eq F (orient.reverse_src e) e _ (orient.dst_mem e) x]

/-- If two edge orientations agree on the source of `e`, their coboundaries agree on `e`. -/
theorem coboundary_apply_eq_of_src_eq (F : G.CellularSheaf R)
    {orient₁ orient₂ : G.EdgeOrientation} {e : G.edgeSet}
    (hsrc : orient₁.src e = orient₂.src e) (x : F.Cochain0) :
    F.coboundary orient₁ x e = F.coboundary orient₂ x e := by
  have hdst : orient₁.dst e = orient₂.dst e := EdgeOrientation.dst_eq_of_src_eq hsrc
  simp only [coboundary_apply]
  rw [restrictMap_eval_eq F hdst e _ (orient₂.dst_mem e) x,
    restrictMap_eval_eq F hsrc e _ (orient₂.src_mem e) x]

/-- If two edge orientations disagree on the source of `e`, their coboundaries are negatives on
`e`. -/
theorem coboundary_apply_eq_neg_of_src_ne (F : G.CellularSheaf R)
    {orient₁ orient₂ : G.EdgeOrientation} {e : G.edgeSet}
    (hsrc : orient₁.src e ≠ orient₂.src e) (x : F.Cochain0) :
    F.coboundary orient₁ x e = - F.coboundary orient₂ x e := by
  have hsd : orient₁.src e = orient₂.dst e := EdgeOrientation.src_eq_dst_of_src_ne hsrc
  have hds : orient₁.dst e = orient₂.src e := EdgeOrientation.dst_eq_src_of_src_ne hsrc
  simp only [coboundary_apply, neg_sub]
  rw [restrictMap_eval_eq F hds e _ (orient₂.src_mem e) x,
    restrictMap_eval_eq F hsd e _ (orient₂.dst_mem e) x]

/-- Orientation-free global section (consensus) predicate: a `0`-cochain `x` satisfies local
agreement `F_{u → e}(x_u) = F_{v → e}(x_v)` across every adjacent pair `{u, v}`. -/
def IsGlobalSection (F : G.CellularSheaf R) (x : F.Cochain0) : Prop :=
  ∀ ⦃u v : V⦄ (hadj : G.Adj u v),
    F.restrictMap u ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ (Sym2.mem_mk_left u v) (x u) =
      F.restrictMap v ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ (Sym2.mem_mk_right u v) (x v)

/-- Unfolding of `CellularSheaf.IsGlobalSection`. -/
theorem isGlobalSection_def (F : G.CellularSheaf R) (x : F.Cochain0) :
    F.IsGlobalSection x = ∀ ⦃u v : V⦄ (hadj : G.Adj u v),
      F.restrictMap u ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ (Sym2.mem_mk_left u v) (x u) =
        F.restrictMap v ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ (Sym2.mem_mk_right u v) (x v) := by
  rfl

@[simp, grind =]
theorem isGlobalSection_iff (F : G.CellularSheaf R) (x : F.Cochain0) :
    F.IsGlobalSection x ↔ ∀ ⦃u v : V⦄ (hadj : G.Adj u v),
      F.restrictMap u ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ (Sym2.mem_mk_left u v) (x u) =
        F.restrictMap v ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ (Sym2.mem_mk_right u v) (x v) := by
  rfl

/-- The zeroth sheaf cohomology submodule `H^0(G; F) = ker(δ_F) ⊆ C^0(G; F)`. -/
def H0 (F : G.CellularSheaf R) (orient : G.EdgeOrientation) : Submodule R F.Cochain0 :=
  LinearMap.ker (F.coboundary orient)

/-- The first sheaf cohomology quotient module `H^1(G; F) = C^1(G; F) ⧸ im(δ_F)`. -/
abbrev H1 (F : G.CellularSheaf R) (orient : G.EdgeOrientation) : Type _ :=
  F.Cochain1 ⧸ LinearMap.range (F.coboundary orient)

@[simp, grind =]
theorem mem_h0_iff (F : G.CellularSheaf R) (orient : G.EdgeOrientation) (x : F.Cochain0) :
    x ∈ F.H0 orient ↔ F.coboundary orient x = 0 := by
  rfl

/-- Membership in `H^0(G; F)` is equivalent to the orientation-free global section condition
`IsGlobalSection`, showing that `H^0(G; F)` is independent of edge orientation. -/
theorem mem_h0_iff_isGlobalSection (F : G.CellularSheaf R) (orient : G.EdgeOrientation)
    (x : F.Cochain0) :
    x ∈ F.H0 orient ↔ F.IsGlobalSection x := by
  rw [mem_h0_iff, isGlobalSection_iff]
  constructor
  · intro hker u v hadj
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
    have he : F.coboundary orient x e = 0 := congr_fun hker e
    rw [coboundary_apply, sub_eq_zero] at he
    have hu : u ∈ e.1 := Sym2.mem_mk_left u v
    have hv : v ∈ e.1 := Sym2.mem_mk_right u v
    rcases orient.mem_iff.mp hu with hsu | hdu
    · rcases orient.mem_iff.mp hv with hsv | hdv
      · exact False.elim (G.ne_of_adj hadj (hsu.trans hsv.symm))
      · rw [restrictMap_eval_eq F hsu e hu (orient.src_mem e) x,
          restrictMap_eval_eq F hdv e hv (orient.dst_mem e) x]
        exact he.symm
    · rcases orient.mem_iff.mp hv with hsv | hdv
      · rw [restrictMap_eval_eq F hdu e hu (orient.dst_mem e) x,
          restrictMap_eval_eq F hsv e hv (orient.src_mem e) x]
        exact he
      · exact False.elim (G.ne_of_adj hadj (hdu.trans hdv.symm))
  · intro hglob
    ext e
    rw [Pi.zero_apply, coboundary_apply, sub_eq_zero]
    have hadj : G.Adj (orient.src e) (orient.dst e) := orient.adj_src_dst e
    have hmk : (⟨s(orient.src e, orient.dst e), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) = e :=
      Subtype.ext (orient.mk_eq e)
    exact ((restrictMap_pair_eq F (orient.src e) (orient.dst e) hmk
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
      (orient.src_mem e) (orient.dst_mem e) x).mp (hglob hadj)).symm

/-- Zeroth sheaf cohomology `H^0(G; F)` does not depend on the chosen edge orientation. -/
theorem h0_congr_orient (F : G.CellularSheaf R) (orient₁ orient₂ : G.EdgeOrientation) :
    F.H0 orient₁ = F.H0 orient₂ := by
  ext x
  rw [mem_h0_iff_isGlobalSection, mem_h0_iff_isGlobalSection]

/-- The `0`-cochain map induced by a cellular sheaf morphism. -/
def Hom.cochain0Map {F F' : G.CellularSheaf R} (φ : Hom F F') :
    F.Cochain0 →ₗ[R] F'.Cochain0 where
  toFun x v := φ.onVertex v (x v)
  map_add' _ _ := by ext v; exact map_add _ _ _
  map_smul' _ _ := by ext v; exact map_smul _ _ _

/-- The `1`-cochain map induced by a cellular sheaf morphism. -/
def Hom.cochain1Map {F F' : G.CellularSheaf R} (φ : Hom F F') :
    F.Cochain1 →ₗ[R] F'.Cochain1 where
  toFun y e := φ.onEdge e (y e)
  map_add' _ _ := by ext e; exact map_add _ _ _
  map_smul' _ _ := by ext e; exact map_smul _ _ _

@[simp, grind =]
theorem Hom.cochain0Map_apply {F F' : G.CellularSheaf R} (φ : Hom F F')
    (x : F.Cochain0) (v : V) :
    φ.cochain0Map x v = φ.onVertex v (x v) := by rfl

@[simp, grind =]
theorem Hom.cochain1Map_apply {F F' : G.CellularSheaf R} (φ : Hom F F')
    (y : F.Cochain1) (e : G.edgeSet) :
    φ.cochain1Map y e = φ.onEdge e (y e) := by rfl

/-- Cellular sheaf morphisms commute with the oriented coboundary operator. -/
theorem Hom.coboundary_comp {F F' : G.CellularSheaf R} (φ : Hom F F')
    (orient : G.EdgeOrientation) :
    (F'.coboundary orient).comp φ.cochain0Map = φ.cochain1Map.comp (F.coboundary orient) := by
  ext x e
  simp only [LinearMap.comp_apply, coboundary_apply, cochain0Map_apply, cochain1Map_apply,
    map_sub, φ.comm_restrict]

/-- Induced linear map on `H^0` for a cellular sheaf morphism. -/
def Hom.h0Map {F F' : G.CellularSheaf R} (φ : Hom F F') (orient : G.EdgeOrientation) :
    F.H0 orient →ₗ[R] F'.H0 orient :=
  φ.cochain0Map.restrict fun x hx ↦ by
    rw [mem_h0_iff] at hx ⊢
    have hcomm := LinearMap.congr_fun (φ.coboundary_comp orient) x
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, hx, map_zero]

/-- Induced linear map on `H^1` for a cellular sheaf morphism. -/
def Hom.h1Map {F F' : G.CellularSheaf R} (φ : Hom F F') (orient : G.EdgeOrientation) :
    F.H1 orient →ₗ[R] F'.H1 orient :=
  Submodule.mapQ (LinearMap.range (F.coboundary orient)) (LinearMap.range (F'.coboundary orient))
    φ.cochain1Map (by
      rintro _ ⟨x, rfl⟩
      refine ⟨φ.cochain0Map x, ?_⟩
      exact LinearMap.congr_fun (φ.coboundary_comp orient) x)

/-- Induced linear equivalence on `H^0` for a cellular sheaf isomorphism. -/
def Iso.h0Equiv {F F' : G.CellularSheaf R} (e : Iso F F') (orient : G.EdgeOrientation) :
    F.H0 orient ≃ₗ[R] F'.H0 orient :=
  LinearEquiv.ofLinearMap (e.toHom.h0Map orient) (e.invHom.h0Map orient)
    (by
      ext x v
      exact (e.vertexEquiv v).apply_symm_apply (x.1 v))
    (by
      ext x v
      exact (e.vertexEquiv v).symm_apply_apply (x.1 v))

/-- Induced linear equivalence on `H^1` for a cellular sheaf isomorphism. -/
def Iso.h1Equiv {F F' : G.CellularSheaf R} (e : Iso F F') (orient : G.EdgeOrientation) :
    F.H1 orient ≃ₗ[R] F'.H1 orient :=
  LinearEquiv.ofLinearMap (e.toHom.h1Map orient) (e.invHom.h1Map orient)
    (by
      ext1
      ext z
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1
      ext ed
      exact (e.edgeEquiv ed).apply_symm_apply (z ed))
    (by
      ext1
      ext z
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1
      ext ed
      exact (e.edgeEquiv ed).symm_apply_apply (z ed))

end Cohomology

end CellularSheaf

/-! ### Constant, Scalar, and Induced Cellular Sheaves -/

section Constructions

variable {V : Type u} (G : SimpleGraph V) (R : Type v) [CommRing R]

/-- The constant cellular sheaf on `G` with stalk module `W` and identity restriction maps. -/
@[expose]
def constantSheaf (W : Type w) [AddCommGroup W] [Module R W] : G.CellularSheaf R where
  vertexStalk _ := W
  edgeStalk _ := W
  restrictMap _ _ _ := LinearMap.id

/-- Vertex stalks of `constantSheaf G R W` are definitionally `W`. -/
theorem constantSheaf_vertexStalk (W : Type w) [AddCommGroup W] [Module R W] (v : V) :
    (constantSheaf G R W).vertexStalk v = W := rfl

/-- Edge stalks of `constantSheaf G R W` are definitionally `W`. -/
theorem constantSheaf_edgeStalk (W : Type w) [AddCommGroup W] [Module R W] (e : G.edgeSet) :
    (constantSheaf G R W).edgeStalk e = W := rfl

@[simp, grind =]
theorem constantSheaf_restrictMap (W : Type w) [AddCommGroup W] [Module R W]
    (v : V) (e : G.edgeSet) (hv : v ∈ e.1) (x : W) :
    (constantSheaf G R W).restrictMap v e hv x = x := rfl

/-- Sections in `H^0` of a constant sheaf are precisely functions constant along graph walks. -/
theorem mem_h0_constantSheaf_iff_forall_reachable {W : Type w} [AddCommGroup W] [Module R W]
    (orient : G.EdgeOrientation) (x : (constantSheaf G R W).Cochain0) :
    x ∈ (constantSheaf G R W).H0 orient ↔ ∀ u v : V, G.Reachable u v → x u = x v := by
  rw [CellularSheaf.mem_h0_iff_isGlobalSection, CellularSheaf.isGlobalSection_iff]
  constructor
  · intro hadj u v ⟨p⟩
    induction p with
    | nil => rfl
    | cons hbc _ ih => exact (hadj hbc).trans ih
  · intro hreach u v hadj
    exact hreach u v hadj.reachable

/-- On a connected graph, `H^0` of the constant cellular sheaf `W` is canonically linearly
isomorphic to `W` via evaluation at any vertex (obtained from connectedness). -/
noncomputable def constantSheafH0Equiv {G : SimpleGraph V} (hconn : G.Connected)
    (W : Type w) [AddCommGroup W] [Module R W] (orient : G.EdgeOrientation) :
    (constantSheaf G R W).H0 orient ≃ₗ[R] W :=
  let v₀ : V := hconn.nonempty.some
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ x.1 v₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    { toFun := fun w ↦ ⟨fun _ ↦ w,
        (mem_h0_constantSheaf_iff_forall_reachable G R orient _).mpr fun _ _ _ ↦ rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by ext w; rfl)
    (by
      ext x v
      exact (mem_h0_constantSheaf_iff_forall_reachable G R orient x.1).mp x.2 v₀ v (hconn v₀ v))

/-- A one-dimensional (scalar) cellular sheaf on `G` over `R`, with stalk `R` at every vertex and
edge and scalar-multiplication restriction maps `z ↦ w v e hv * z`. -/
@[expose]
def scalarCellularSheaf (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R) : G.CellularSheaf R where
  vertexStalk _ := R
  edgeStalk _ := R
  restrictMap v e hv :=
    { toFun := fun z ↦ w v e hv * z
      map_add' := mul_add (w v e hv)
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact mul_left_comm (w v e hv) r z }

@[simp, grind =]
theorem scalarCellularSheaf_restrictMap (w : ∀ (v : V) (e : G.edgeSet), v ∈ e.1 → R)
    (v : V) (e : G.edgeSet) (hv : v ∈ e.1) (z : R) :
    (scalarCellularSheaf G R w).restrictMap v e hv z = w v e hv * z := rfl

end Constructions

namespace CellularSheaf

/-- Canonical edge inclusion from an induced subgraph `(G.induce S).edgeSet` into `G.edgeSet`. -/
@[expose]
def induceEdgeLift {V : Type u} {G : SimpleGraph V} (S : Set V)
    (e : (G.induce S).edgeSet) : G.edgeSet :=
  ⟨Sym2.map Subtype.val e.1, by
    rcases e with ⟨ed, hed⟩
    induction ed using Sym2.ind with
    | _ a b => exact G.mem_edgeSet.mpr ((G.induce S).mem_edgeSet.mp hed)⟩

/-- Restriction (pullback) of a cellular sheaf `F` on `G` to the induced subgraph `G.induce S` on
a vertex subset `S : Set V`. -/
@[expose]
def induce {V : Type u} {G : SimpleGraph V} {R : Type v} [CommRing R]
    (F : G.CellularSheaf R) (S : Set V) : (G.induce S).CellularSheaf R where
  vertexStalk u := F.vertexStalk u.1
  edgeStalk e := F.edgeStalk (induceEdgeLift S e)
  restrictMap u e hu :=
    F.restrictMap u.1 (induceEdgeLift S e) (Sym2.mem_map.mpr ⟨u, hu, rfl⟩)

/-- Vertex stalks of `F.induce S` coincide definitionally with those of `F`. -/
theorem induce_vertexStalk {V : Type u} {G : SimpleGraph V} {R : Type v} [CommRing R]
    (F : G.CellularSheaf R) (S : Set V) (u : S) :
    (F.induce S).vertexStalk u = F.vertexStalk u.1 := rfl

/-- Edge stalks of `F.induce S` coincide definitionally with those of `F` along `induceEdgeLift`. -/
theorem induce_edgeStalk {V : Type u} {G : SimpleGraph V} {R : Type v} [CommRing R]
    (F : G.CellularSheaf R) (S : Set V) (e : (G.induce S).edgeSet) :
    (F.induce S).edgeStalk e = F.edgeStalk (induceEdgeLift S e) := rfl

@[simp, grind =]
theorem induce_restrictMap {V : Type u} {G : SimpleGraph V} {R : Type v} [CommRing R]
    (F : G.CellularSheaf R) (S : Set V) (u : S) (e : (G.induce S).edgeSet) (hu : u ∈ e.1)
    (x : (F.induce S).vertexStalk u) :
    (F.induce S).restrictMap u e hu x =
      F.restrictMap u.1 (induceEdgeLift S e) (Sym2.mem_map.mpr ⟨u, hu, rfl⟩) x := rfl

end CellularSheaf

end SimpleGraph
