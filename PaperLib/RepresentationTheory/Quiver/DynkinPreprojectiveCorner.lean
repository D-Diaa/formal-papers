/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Threefold.Flop
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimpleGraph
public import TauCeti.RepresentationTheory.Quiver.Preprojective.GraphOrientation
public import TauCeti.RepresentationTheory.Quiver.Preprojective.Signless
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.A1.Basic
import TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.FiniteDimensional
import TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.TypeD.Basis
import TauCeti.RepresentationTheory.Quiver.Preprojective.Isomorphism

/-!
# Contracted Preprojective Algebras of Dynkin Diagrams

This module defines the vertex corner algebras `e_v Π e_v` of both the oriented and signless
preprojective algebras associated with a standard Dynkin diagram `Δ`, together with the six
Katz--Morrison contracted preprojective algebras indexed by `Fin 6` (types `A₁, D₄, E₆, E₇`, and
the two distinct `E₈` vertices).

## Main definitions

* `AlgebraicGeometry.preprojectiveVertexIdempotent`: vertex idempotent `e_v` in the additive
  preprojective algebra of an oriented Dynkin diagram.
* `AlgebraicGeometry.DynkinPreprojectiveCorner`: corner algebra `e_v Π(Q) e_v` of an oriented
  Dynkin preprojective algebra.
* `AlgebraicGeometry.signlessPreprojectiveVertexIdempotent`: vertex idempotent `e_v` in the
  signless preprojective algebra of a doubled Dynkin diagram.
* `AlgebraicGeometry.DynkinCornerAlgebra`: orientation-independent contracted preprojective
  algebra `e_v Π_+(Δ) e_v`.
* `AlgebraicGeometry.KatzMorrisonCornerAlgebra`: the six Katz--Morrison contracted preprojective
  algebras indexed by `k : Fin 6`.

## Main results

* `AlgebraicGeometry.dynkinCornerAlgebraEquiv`: `K`-algebra isomorphism
  `DynkinCornerAlgebra K t v ≃ₐ[K] DynkinPreprojectiveCorner K t o v` for every orientation `o`.
* `AlgebraicGeometry.finiteDimensional_dynkinPreprojectiveCorner`,
  `AlgebraicGeometry.finiteDimensional_dynkinCornerAlgebra`,
  `AlgebraicGeometry.finiteDimensional_katzMorrisonCornerAlgebra`: finite-dimensionality over
  every field `K`.
* `AlgebraicGeometry.katzMorrisonCornerAlgebraZeroEquiv`: `KatzMorrisonCornerAlgebra K 0 ≃ₐ[K] K`
  over any commutative ring `K` (the `A₁` case).
* `AlgebraicGeometry.finrank_katzMorrisonCornerAlgebra_one` and
  `AlgebraicGeometry.finrank_katzMorrisonCornerAlgebra_one_le`: dimension `4` (and bound `≤ 4`)
  for the `D₄` fork corner algebra over any field `K`.
* `AlgebraicGeometry.exists_katzMorrisonCornerAlgebra_witnesses`: positive and separation witnesses
  over `ℚ`.

All results are proved under standard Lean axioms.
-/

public section

namespace AlgebraicGeometry

open TauCeti

attribute [local instance] SimpleGraph.neighborSetFintypeOfFinite

universe w

/-! ### Private corner algebra equivalence transport -/

private noncomputable def cornerAlgEquiv {K : Type w} [CommRing K]
    {A B : Type*} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (φ : A ≃ₐ[K] B) {e₁ : A} {e₂ : B}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) (hmap : φ e₁ = e₂) :
    he₁.Corner ≃ₐ[K] he₂.Corner where
  toFun x := he₂.compress (φ x.1)
  invFun y := he₁.compress (φ.symm y.1)
  left_inv x := by
    apply Subtype.ext
    rw [he₁.val_compress, he₂.val_compress, map_mul, map_mul, φ.symm_apply_apply]
    have hinv : φ.symm e₂ = e₁ := (φ.symm_apply_eq).2 hmap.symm
    rw [hinv, he₁.mul_corner_val, he₁.corner_val_mul, he₁.mul_corner_val, he₁.corner_val_mul]
  right_inv y := by
    apply Subtype.ext
    rw [he₂.val_compress, he₁.val_compress, map_mul, map_mul, φ.apply_symm_apply,
      hmap, he₂.mul_corner_val, he₂.corner_val_mul, he₂.mul_corner_val, he₂.corner_val_mul]
  map_mul' x y := by
    apply Subtype.ext
    have hx : e₂ * φ x.1 * e₂ = φ x.1 := by
      rw [← hmap, ← map_mul, ← map_mul, he₁.mul_corner_val, he₁.corner_val_mul]
    have hy : e₂ * φ y.1 * e₂ = φ y.1 := by
      rw [← hmap, ← map_mul, ← map_mul, he₁.mul_corner_val, he₁.corner_val_mul]
    have hxy : e₂ * φ (x.1 * y.1) * e₂ = φ (x.1 * y.1) := by
      rw [← hmap, ← map_mul, ← map_mul, ← mul_assoc, he₁.mul_corner_val,
        mul_assoc, he₁.corner_val_mul]
    calc
      (he₂.compress (φ (x * y).1)).1 = e₂ * φ (x.1 * y.1) * e₂ := by
        rw [he₂.val_compress, IsIdempotentElem.Corner.val_mul]
      _ = φ x.1 * φ y.1 := by rw [hxy, map_mul]
      _ = (he₂.compress (φ x.1)).1 * (he₂.compress (φ y.1)).1 := by
        rw [he₂.val_compress, he₂.val_compress, hx, hy]
      _ = (he₂.compress (φ x.1) * he₂.compress (φ y.1)).1 :=
        (IsIdempotentElem.Corner.val_mul _ _).symm
  map_add' x y := by
    apply Subtype.ext
    calc
      (he₂.compress (φ (x + y).1)).1 = e₂ * φ (x.1 + y.1) * e₂ := by
        rw [he₂.val_compress, IsIdempotentElem.Corner.val_add]
      _ = e₂ * φ x.1 * e₂ + e₂ * φ y.1 * e₂ := by rw [map_add, mul_add, add_mul]
      _ = (he₂.compress (φ x.1)).1 + (he₂.compress (φ y.1)).1 := by
        rw [he₂.val_compress, he₂.val_compress]
      _ = (he₂.compress (φ x.1) + he₂.compress (φ y.1)).1 :=
        (IsIdempotentElem.Corner.val_add _ _).symm
  commutes' r := by
    apply Subtype.ext
    calc
      (he₂.compress (φ (algebraMap K he₁.Corner r).1)).1
          = e₂ * φ (r • e₁) * e₂ := by
        rw [he₂.val_compress, IsIdempotentElem.Corner.val_algebraMap]
      _ = r • (e₂ * e₂ * e₂) := by
        rw [map_smul, hmap, mul_smul_comm, smul_mul_assoc]
      _ = r • e₂ := by rw [he₂.eq, he₂.eq]
      _ = (algebraMap K he₂.Corner r).1 :=
        (IsIdempotentElem.Corner.val_algebraMap r).symm

private theorem val_cornerAlgEquiv_apply {K : Type w} [CommRing K]
    {A B : Type*} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (φ : A ≃ₐ[K] B) {e₁ : A} {e₂ : B}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) (hmap : φ e₁ = e₂)
    (x : he₁.Corner) :
    (cornerAlgEquiv φ he₁ he₂ hmap x).1 = φ x.1 := by
  change (he₂.compress (φ x.1)).1 = φ x.1
  rw [he₂.val_compress, ← hmap, ← map_mul, ← map_mul, he₁.mul_corner_val, he₁.corner_val_mul]

private theorem val_cornerAlgEquiv_symm_apply {K : Type w} [CommRing K]
    {A B : Type*} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (φ : A ≃ₐ[K] B) {e₁ : A} {e₂ : B}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) (hmap : φ e₁ = e₂)
    (y : he₂.Corner) :
    ((cornerAlgEquiv φ he₁ he₂ hmap).symm y).1 = φ.symm y.1 := by
  change (he₁.compress (φ.symm y.1)).1 = φ.symm y.1
  have hinv : φ.symm e₂ = e₁ := (φ.symm_apply_eq).2 hmap.symm
  rw [he₁.val_compress, ← hinv, ← map_mul, ← map_mul, he₂.mul_corner_val, he₂.corner_val_mul]

/-! ### Oriented and Signless Dynkin Vertex Idempotents and Corner Algebras -/

/-- The vertex idempotent `e_v` in the additive preprojective algebra of an oriented Dynkin
diagram. -/
noncomputable def preprojectiveVertexIdempotent (K : Type w) [CommRing K]
    (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix))
    (v : Fin t.rank) :
    preprojectiveAlgebra K (DoubledQuiver.OrientedQuiver (diagramGraph t.cartanMatrix) o) :=
  preprojectiveMk K _
    (PathAlgebra.vertexIdempotent K
      (Quiver.Symmetrify.of.obj (DoubledQuiver.OrientedQuiver.vertex _ o v)))

/-- Definitional unfolding of `preprojectiveVertexIdempotent`. -/
theorem preprojectiveVertexIdempotent_def (K : Type w) [CommRing K]
    (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix))
    (v : Fin t.rank) :
    preprojectiveVertexIdempotent K t o v =
      preprojectiveMk K _
        (PathAlgebra.vertexIdempotent K
          (Quiver.Symmetrify.of.obj (DoubledQuiver.OrientedQuiver.vertex _ o v))) := by
  rfl

/-- The vertex element `preprojectiveVertexIdempotent K t o v` is idempotent. -/
theorem isIdempotentElem_preprojectiveVertexIdempotent (K : Type w) [CommRing K]
    (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix))
    (v : Fin t.rank) :
    IsIdempotentElem (preprojectiveVertexIdempotent K t o v) := by
  rw [IsIdempotentElem, preprojectiveVertexIdempotent_def, ← map_mul,
    PathAlgebra.vertexIdempotent_mul_self]

/-- The corner algebra `e_v Π(Q) e_v` of the oriented preprojective algebra of a Dynkin diagram
at vertex `v`. -/
noncomputable abbrev DynkinPreprojectiveCorner (K : Type w) [CommRing K]
    (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix))
    (v : Fin t.rank) : Type w :=
  (isIdempotentElem_preprojectiveVertexIdempotent K t o v).Corner

/-- Definitional unfolding of `DynkinPreprojectiveCorner`. -/
theorem DynkinPreprojectiveCorner_def (K : Type w) [CommRing K]
    (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix))
    (v : Fin t.rank) :
    DynkinPreprojectiveCorner K t o v =
      (isIdempotentElem_preprojectiveVertexIdempotent K t o v).Corner := rfl

/-- The vertex idempotent `e_v` in the signless preprojective algebra of the doubled Dynkin
diagram. -/
noncomputable def signlessPreprojectiveVertexIdempotent (K : Type w) [CommRing K]
    (t : DynkinType) (v : Fin t.rank) :
    signlessPreprojectiveAlgebra K (DoubledQuiver (diagramGraph t.cartanMatrix)) :=
  signlessPreprojectiveMk K _
    (PathAlgebra.vertexIdempotent K (DoubledQuiver.vertex (diagramGraph t.cartanMatrix) v))

/-- Definitional unfolding of `signlessPreprojectiveVertexIdempotent`. -/
theorem signlessPreprojectiveVertexIdempotent_def (K : Type w) [CommRing K]
    (t : DynkinType) (v : Fin t.rank) :
    signlessPreprojectiveVertexIdempotent K t v =
      signlessPreprojectiveMk K _
        (PathAlgebra.vertexIdempotent K
          (DoubledQuiver.vertex (diagramGraph t.cartanMatrix) v)) := by
  rfl

/-- The vertex element `signlessPreprojectiveVertexIdempotent K t v` is idempotent. -/
theorem isIdempotentElem_signlessPreprojectiveVertexIdempotent (K : Type w) [CommRing K]
    (t : DynkinType) (v : Fin t.rank) :
    IsIdempotentElem (signlessPreprojectiveVertexIdempotent K t v) := by
  rw [IsIdempotentElem, signlessPreprojectiveVertexIdempotent_def, ← map_mul,
    PathAlgebra.vertexIdempotent_mul_self]

/-- The orientation-independent contracted preprojective algebra `e_v Π_+(Δ) e_v` associated
with a Dynkin diagram and vertex `v`. -/
noncomputable abbrev DynkinCornerAlgebra (K : Type w) [CommRing K]
    (t : DynkinType) (v : Fin t.rank) : Type w :=
  (isIdempotentElem_signlessPreprojectiveVertexIdempotent K t v).Corner

/-- Definitional unfolding of `DynkinCornerAlgebra`. -/
theorem DynkinCornerAlgebra_def (K : Type w) [CommRing K]
    (t : DynkinType) (v : Fin t.rank) :
    DynkinCornerAlgebra K t v =
      (isIdempotentElem_signlessPreprojectiveVertexIdempotent K t v).Corner := rfl

/-- The `k`-th Katz--Morrison contracted preprojective algebra (`k : Fin 6`), corresponding to
`(A₁, 0), (D₄, 1), (E₆, 3), (E₇, 3), (E₈, 4), (E₈, 3)`. -/
noncomputable abbrev KatzMorrisonCornerAlgebra (K : Type w) [CommRing K] (k : Fin 6) : Type w :=
  DynkinCornerAlgebra K (katzMorrisonPair k).1 (katzMorrisonPair k).2

/-- Definitional unfolding of `KatzMorrisonCornerAlgebra`. -/
theorem KatzMorrisonCornerAlgebra_def (K : Type w) [CommRing K] (k : Fin 6) :
    KatzMorrisonCornerAlgebra K k =
      DynkinCornerAlgebra K (katzMorrisonPair k).1 (katzMorrisonPair k).2 := rfl

/-! ### Comparison Between Signless and Oriented Corner Algebras -/

private theorem signlessEquiv_vertexIdempotent (K : Type w) [CommRing K]
    (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix))
    (v : Fin t.rank) :
    t.isAcyclic_diagramGraph_cartanMatrix.isBipartite.signlessPreprojectiveAlgebraEquiv K o
        (signlessPreprojectiveVertexIdempotent K t v) =
      preprojectiveVertexIdempotent K t o v := by
  have hobj :
      (DoubledQuiver.unsymmetrifyMap (diagramGraph t.cartanMatrix) o).obj
          (DoubledQuiver.vertex (diagramGraph t.cartanMatrix) v) =
        Quiver.Symmetrify.of.obj
          (DoubledQuiver.OrientedQuiver.vertex (diagramGraph t.cartanMatrix) o v) :=
    DoubledQuiver.unsymmetrifyMap_obj (diagramGraph t.cartanMatrix) o v
  simp only [signlessPreprojectiveVertexIdempotent_def, preprojectiveVertexIdempotent_def,
    SimpleGraph.IsBipartite.signlessPreprojectiveAlgebraEquiv_signlessPreprojectiveMk,
    DoubledQuiver.orientationPathAlgebraEquiv_apply,
    PathAlgebra.mapAlgHom_vertexIdempotent, hobj, PathAlgebra.rescale_vertexIdempotent]

/-- For every Dynkin type `t`, orientation `o` of its diagram, and vertex `v`, the signless
corner algebra `DynkinCornerAlgebra K t v` is `K`-algebra isomorphic to the oriented corner
algebra `DynkinPreprojectiveCorner K t o v`. -/
noncomputable def dynkinCornerAlgebraEquiv (K : Type w) [CommRing K]
    (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix))
    (v : Fin t.rank) :
    DynkinCornerAlgebra K t v ≃ₐ[K] DynkinPreprojectiveCorner K t o v :=
  cornerAlgEquiv
    (t.isAcyclic_diagramGraph_cartanMatrix.isBipartite.signlessPreprojectiveAlgebraEquiv K o)
    (isIdempotentElem_signlessPreprojectiveVertexIdempotent K t v)
    (isIdempotentElem_preprojectiveVertexIdempotent K t o v)
    (signlessEquiv_vertexIdempotent K t o v)

/-- Definitional evaluation of `dynkinCornerAlgebraEquiv` via corner compression. -/
theorem dynkinCornerAlgebraEquiv_apply (K : Type w) [CommRing K]
    (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix))
    (v : Fin t.rank) (x : DynkinCornerAlgebra K t v) :
    dynkinCornerAlgebraEquiv K t o v x =
      (isIdempotentElem_preprojectiveVertexIdempotent K t o v).compress
        (t.isAcyclic_diagramGraph_cartanMatrix.isBipartite.signlessPreprojectiveAlgebraEquiv K o
          x.1) := by
  rfl

/-- On underlying elements, `dynkinCornerAlgebraEquiv` agrees with the bipartite comparison
between the signless and oriented preprojective algebras. -/
@[simp]
theorem val_dynkinCornerAlgebraEquiv_apply (K : Type w) [CommRing K]
    (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix))
    (v : Fin t.rank) (x : DynkinCornerAlgebra K t v) :
    (dynkinCornerAlgebraEquiv K t o v x).1 =
      t.isAcyclic_diagramGraph_cartanMatrix.isBipartite.signlessPreprojectiveAlgebraEquiv K o
        x.1 :=
  val_cornerAlgEquiv_apply _ _ _ _ x

/-- On underlying elements, `(dynkinCornerAlgebraEquiv K t o v).symm` agrees with the inverse
bipartite comparison. -/
@[simp]
theorem val_dynkinCornerAlgebraEquiv_symm_apply (K : Type w) [CommRing K]
    (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix))
    (v : Fin t.rank) (y : DynkinPreprojectiveCorner K t o v) :
    ((dynkinCornerAlgebraEquiv K t o v).symm y).1 =
      (t.isAcyclic_diagramGraph_cartanMatrix.isBipartite.signlessPreprojectiveAlgebraEquiv K o).symm
        y.1 :=
  val_cornerAlgEquiv_symm_apply _ _ _ _ y

/-! ### Finite-Dimensionality Over Fields -/

private theorem finiteDimensional_corner {K : Type w} [Field K]
    {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    {e : A} (he : IsIdempotentElem e) :
    FiniteDimensional K he.Corner :=
  (he.cornerLinearEquivCornerSubmodule (R := K)).symm.finiteDimensional

/-- Every oriented Dynkin preprojective corner algebra is finite-dimensional over any field. -/
theorem finiteDimensional_dynkinPreprojectiveCorner (K : Type w) [Field K]
    (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix))
    (v : Fin t.rank) :
    FiniteDimensional K (DynkinPreprojectiveCorner K t o v) := by
  have : FiniteDimensional K
      (preprojectiveAlgebra K
        (DoubledQuiver.OrientedQuiver (diagramGraph t.cartanMatrix) o)) :=
    finiteDimensional_preprojectiveAlgebra_ade K t o
  exact finiteDimensional_corner (isIdempotentElem_preprojectiveVertexIdempotent K t o v)

/-- Every signless Dynkin corner algebra is finite-dimensional over any field. -/
theorem finiteDimensional_dynkinCornerAlgebra (K : Type w) [Field K]
    (t : DynkinType) (v : Fin t.rank) :
    FiniteDimensional K (DynkinCornerAlgebra K t v) := by
  have : FiniteDimensional K
      (signlessPreprojectiveAlgebra K (DoubledQuiver (diagramGraph t.cartanMatrix))) :=
    finiteDimensional_signlessPreprojectiveAlgebra_of_iso K (t := t) SimpleGraph.Iso.refl
  exact finiteDimensional_corner (isIdempotentElem_signlessPreprojectiveVertexIdempotent K t v)

/-- Every Katz--Morrison contracted preprojective algebra is finite-dimensional over any field. -/
theorem finiteDimensional_katzMorrisonCornerAlgebra (K : Type w) [Field K] (k : Fin 6) :
    FiniteDimensional K (KatzMorrisonCornerAlgebra K k) :=
  finiteDimensional_dynkinCornerAlgebra K (katzMorrisonPair k).1 (katzMorrisonPair k).2

/-! ### Explicit Structure in Types `A₁` and `D₄` -/

private def diagramGraphA1Iso :
    diagramGraph (DynkinType.A 1).cartanMatrix ≃g preprojectiveA1Graph where
  toEquiv := Equiv.refl (Fin 1)
  map_rel_iff' := by
    intro a b
    rw [← preprojectiveA1Graph_eq_diagramGraph_cartanMatrix]
    rfl

private theorem isBipartite_preprojectiveA1Graph : preprojectiveA1Graph.IsBipartite := by
  rw [preprojectiveA1Graph_eq_diagramGraph_cartanMatrix]
  exact (DynkinType.A 1).isAcyclic_diagramGraph_cartanMatrix.isBipartite

private noncomputable def signlessPreprojectiveA1Equiv (K : Type w) [CommRing K] :
    signlessPreprojectiveAlgebra K
        (DoubledQuiver (diagramGraph (DynkinType.A 1).cartanMatrix)) ≃ₐ[K] K :=
  ((signlessPreprojectiveAlgebraEquiv K diagramGraphA1Iso).trans
    (isBipartite_preprojectiveA1Graph.signlessPreprojectiveAlgebraEquiv K
      (DoubledQuiver.Orientation.ofLinearOrder preprojectiveA1Graph))).trans
    (preprojectiveAlgebraEquivA1 K)

private theorem signlessPreprojectiveA1Equiv_vertexIdempotent (K : Type w) [CommRing K] :
    signlessPreprojectiveA1Equiv K
        (signlessPreprojectiveVertexIdempotent K (.A 1) ⟨0, by decide⟩) = 1 := by
  have h1 :
      signlessPreprojectiveAlgebraEquiv K diagramGraphA1Iso
          (signlessPreprojectiveVertexIdempotent K (.A 1) ⟨0, by decide⟩) =
        signlessPreprojectiveMk K _
          (PathAlgebra.vertexIdempotent K (DoubledQuiver.vertex preprojectiveA1Graph 0)) := by
    rw [signlessPreprojectiveVertexIdempotent_def,
      signlessPreprojectiveAlgebraEquiv_signlessPreprojectiveMk,
      DoubledQuiver.pathAlgebraEquiv_vertexIdempotent]
    rfl
  have hobj :
      (DoubledQuiver.unsymmetrifyMap preprojectiveA1Graph
          (DoubledQuiver.Orientation.ofLinearOrder preprojectiveA1Graph)).obj
          (DoubledQuiver.vertex preprojectiveA1Graph 0) =
        Quiver.Symmetrify.of.obj
          (DoubledQuiver.OrientedQuiver.vertex preprojectiveA1Graph
            (DoubledQuiver.Orientation.ofLinearOrder preprojectiveA1Graph) 0) :=
    DoubledQuiver.unsymmetrifyMap_obj preprojectiveA1Graph _ 0
  rw [signlessPreprojectiveA1Equiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply, h1]
  simp only [SimpleGraph.IsBipartite.signlessPreprojectiveAlgebraEquiv_signlessPreprojectiveMk,
    DoubledQuiver.orientationPathAlgebraEquiv_apply,
    PathAlgebra.mapAlgHom_vertexIdempotent, hobj, PathAlgebra.rescale_vertexIdempotent,
    preprojectiveAlgebraEquivA1_preprojectiveMk]
  classical
  rw [PathAlgebra.trivialCoeff_vertexIdempotent]
  simp

private noncomputable def dynkinCornerA1Equiv (K : Type w) [CommRing K] :
    DynkinCornerAlgebra K (.A 1) ⟨0, by decide⟩ ≃ₐ[K] K where
  toFun x := signlessPreprojectiveA1Equiv K x.1
  invFun r := algebraMap K (DynkinCornerAlgebra K (.A 1) ⟨0, by decide⟩) r
  left_inv x := by
    apply Subtype.ext
    apply (signlessPreprojectiveA1Equiv K).injective
    calc
      signlessPreprojectiveA1Equiv K
          (algebraMap K (DynkinCornerAlgebra K (.A 1) ⟨0, by decide⟩)
            (signlessPreprojectiveA1Equiv K x.1)).1
          = signlessPreprojectiveA1Equiv K
              ((signlessPreprojectiveA1Equiv K x.1) •
                signlessPreprojectiveVertexIdempotent K (.A 1) ⟨0, by decide⟩) := by
        rw [IsIdempotentElem.Corner.val_algebraMap]
      _ = signlessPreprojectiveA1Equiv K x.1 := by
        rw [map_smul, signlessPreprojectiveA1Equiv_vertexIdempotent, smul_eq_mul, mul_one]
  right_inv r := by
    calc
      signlessPreprojectiveA1Equiv K
          (algebraMap K (DynkinCornerAlgebra K (.A 1) ⟨0, by decide⟩) r).1
          = signlessPreprojectiveA1Equiv K
              (r • signlessPreprojectiveVertexIdempotent K (.A 1) ⟨0, by decide⟩) := by
        rw [IsIdempotentElem.Corner.val_algebraMap]
      _ = r := by
        rw [map_smul, signlessPreprojectiveA1Equiv_vertexIdempotent, smul_eq_mul, mul_one]
  map_mul' x y := by
    rw [IsIdempotentElem.Corner.val_mul, map_mul]
  map_add' x y := by
    rw [IsIdempotentElem.Corner.val_add, map_add]
  commutes' r := by
    calc
      signlessPreprojectiveA1Equiv K
          (algebraMap K (DynkinCornerAlgebra K (.A 1) ⟨0, by decide⟩) r).1
          = signlessPreprojectiveA1Equiv K
              (r • signlessPreprojectiveVertexIdempotent K (.A 1) ⟨0, by decide⟩) := by
        rw [IsIdempotentElem.Corner.val_algebraMap]
      _ = algebraMap K K r := by
        rw [map_smul, signlessPreprojectiveA1Equiv_vertexIdempotent, smul_eq_mul, mul_one,
          Algebra.algebraMap_self, RingHom.id_apply]

/-- The `A₁` Katz--Morrison contracted preprojective algebra (`k = 0`) is canonically isomorphic
to the base commutative ring `K`. -/
noncomputable def katzMorrisonCornerAlgebraZeroEquiv (K : Type w) [CommRing K] :
    KatzMorrisonCornerAlgebra K 0 ≃ₐ[K] K :=
  dynkinCornerA1Equiv K

/-- The inverse of `katzMorrisonCornerAlgebraZeroEquiv` is the structure map
`algebraMap K (KatzMorrisonCornerAlgebra K 0)`. -/
@[simp]
theorem katzMorrisonCornerAlgebraZeroEquiv_symm_apply (K : Type w) [CommRing K] (r : K) :
    (katzMorrisonCornerAlgebraZeroEquiv K).symm r =
      algebraMap K (KatzMorrisonCornerAlgebra K 0) r := by
  rfl

/-- Every element of `KatzMorrisonCornerAlgebra K 0` is the scalar image of its image under
`katzMorrisonCornerAlgebraZeroEquiv`. -/
@[simp]
theorem algebraMap_katzMorrisonCornerAlgebraZeroEquiv (K : Type w) [CommRing K]
    (x : KatzMorrisonCornerAlgebra K 0) :
    algebraMap K (KatzMorrisonCornerAlgebra K 0) (katzMorrisonCornerAlgebraZeroEquiv K x) = x := by
  rw [← katzMorrisonCornerAlgebraZeroEquiv_symm_apply]
  exact (katzMorrisonCornerAlgebraZeroEquiv K).symm_apply_apply x

/-- The `A₁` Katz--Morrison contracted preprojective algebra has dimension `1` over any field. -/
theorem finrank_katzMorrisonCornerAlgebra_zero (K : Type w) [Field K] :
    Module.finrank K (KatzMorrisonCornerAlgebra K 0) = 1 := by
  rw [(katzMorrisonCornerAlgebraZeroEquiv K).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- The `D₄` Katz--Morrison contracted preprojective algebra (`k = 1`, at the trivalent fork
vertex) has dimension `4` over any field. -/
theorem finrank_katzMorrisonCornerAlgebra_one (K : Type w) [Field K] :
    Module.finrank K (KatzMorrisonCornerAlgebra K 1) = 4 := by
  have hv : (⟨1, by decide⟩ : Fin (DynkinType.D 4).rank) =
      preprojectiveDForkVertex 4 (by omega) := by
    apply Fin.ext
    rw [preprojectiveDForkVertex_val]
  have heq :
      signlessPreprojectiveVertexIdempotent K (.D 4) ⟨1, by decide⟩ =
        signlessPreprojectiveMk K _
          (PathAlgebra.vertexIdempotent K
            (DoubledQuiver.vertex (diagramGraph (DynkinType.D 4).cartanMatrix)
              (preprojectiveDForkVertex 4 (by omega)))) := by
    rw [signlessPreprojectiveVertexIdempotent_def, hv]
  change Module.finrank K
      (isIdempotentElem_signlessPreprojectiveVertexIdempotent K (.D 4) ⟨1, by decide⟩).Corner = 4
  rw [((isIdempotentElem_signlessPreprojectiveVertexIdempotent K (.D 4) ⟨1, by decide⟩)
    |>.cornerLinearEquivCornerSubmodule (R := K)).finrank_eq]
  rw [heq]
  simpa using finrank_cornerSubmodule_signlessPreprojective_D_fork K (n := 4) (by omega)

/-- The `D₄` Katz--Morrison contracted preprojective algebra has dimension at most `4` over any
field. -/
theorem finrank_katzMorrisonCornerAlgebra_one_le (K : Type w) [Field K] :
    Module.finrank K (KatzMorrisonCornerAlgebra K 1) ≤ 4 :=
  (finrank_katzMorrisonCornerAlgebra_one K).le

/-! ### Positive and Separation Witnesses -/

/-- Compiled positive and separation witnesses over `ℚ`: the `A₁` contracted preprojective algebra
has dimension `1` and is nontrivial, the `D₄` contracted preprojective algebra has dimension `4`
(hence `≤ 4`) and is nontrivial, and the two `E₈` Katz--Morrison vertices are distinct. -/
theorem exists_katzMorrisonCornerAlgebra_witnesses :
    Module.finrank ℚ (KatzMorrisonCornerAlgebra ℚ 0) = 1 ∧
      Nontrivial (KatzMorrisonCornerAlgebra ℚ 0) ∧
      Module.finrank ℚ (KatzMorrisonCornerAlgebra ℚ 1) ≤ 4 ∧
      Nontrivial (KatzMorrisonCornerAlgebra ℚ 1) ∧
      katzMorrisonPair 4 ≠ katzMorrisonPair 5 := by
  have h0 : Module.finrank ℚ (KatzMorrisonCornerAlgebra ℚ 0) = 1 :=
    finrank_katzMorrisonCornerAlgebra_zero ℚ
  have h1 : Module.finrank ℚ (KatzMorrisonCornerAlgebra ℚ 1) = 4 :=
    finrank_katzMorrisonCornerAlgebra_one ℚ
  have hnt0 : Nontrivial (KatzMorrisonCornerAlgebra ℚ 0) :=
    Module.nontrivial_of_finrank_pos (R := ℚ) (by omega)
  have hnt1 : Nontrivial (KatzMorrisonCornerAlgebra ℚ 1) :=
    Module.nontrivial_of_finrank_pos (R := ℚ) (by omega)
  have hne : katzMorrisonPair 4 ≠ katzMorrisonPair 5 :=
    fun h => by
      have := katzMorrisonPair_injective h
      exact absurd this (by decide)
  exact ⟨h0, hnt0, h1.le, hnt1, hne⟩

end AlgebraicGeometry
