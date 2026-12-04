module

public import TauCeti.LowDimTopology.Plumbing.ChainComplex
public import TauCeti.LowDimTopology.Plumbing.Homology
public import TauCeti.LowDimTopology.Plumbing.Maslov.Basic
public import TauCeti.LowDimTopology.Plumbing.SpinC
public import TauCeti.LowDimTopology.Plumbing.Weight.Sublevel

import PaperLib.LowDimTopology.Plumbing.Basic
import TauCeti.LowDimTopology.Plumbing.DiagonalDominance

/-!
# Vertex Relabeling Equivalences for Plumbing Graphs and Lattice Homology

This module develops pushforward relabeling of plumbing graphs, cubes, and lattice chain complexes
along a vertex bijection `e : V₁ ≃ V₂`:

1. **Graph relabeling (`PlumbingGraph.map`)**: covariant functoriality (`map_id`, `map_trans`),
   matrix reindexing (`intersectionMatrix_map`), and invariance of determinants, intersection forms,
   and negative-definiteness (`isNegativeDefinite_map_iff`).
2. **Characteristic covectors, $\mathrm{Spin}^c$ orbits, and weights**: bijections
   `characteristicVectorsMapEquiv` and `characteristicOrbitsMapEquiv` preserving
   `canonicalCharacteristic`, $\mathrm{Spin}^c$ conjugation, `characteristicWeight`, and
   `sInfCharacteristicWeight`.
3. **Cubical, chain, and homology equivalences**: `PlumbingCube.map` and `PlumbingCube.mapEquiv`
   preserving cubical dimension, lower and upper faces, cube weights, face `U`-exponents, and
   `maslovDegree`; `PlumbingChain.mapLinearEquiv` and `PlumbingChain.degreePartMapLinearEquiv`
   intertwining `latticeDifferential` and `latticeDifferentialDegree`; universe-polymorphic
   `𝔽₂[U]`-linear equivalences `latticeHomologyMapLinearEquiv` and
   `latticeChainHomologyMapLinearEquiv`, together with same-universe categorical isomorphisms
   `latticeShortComplexMapIso`, `latticeHomologyMapIso`, `latticeChainComplexMapIso`, and
   `latticeChainHomologyMapIso`.

## Main declarations

- `TauCeti.PlumbingGraph.map`, `TauCeti.PlumbingGraph.mapEquiv`,
  `TauCeti.PlumbingGraph.intersectionMatrix_map`,
  `TauCeti.PlumbingGraph.det_intersectionMatrix_map`,
  `TauCeti.PlumbingGraph.intersectionForm_map`,
  `TauCeti.PlumbingGraph.isNegativeDefinite_map_iff`.
- `TauCeti.PlumbingGraph.characteristicVectorsMapEquiv`,
  `TauCeti.PlumbingGraph.characteristicOrbitsMapEquiv`,
  `TauCeti.PlumbingGraph.characteristicWeight_characteristicVectorsMapEquiv`,
  `TauCeti.PlumbingGraph.sInfCharacteristicWeight_characteristicVectorsMapEquiv`.
- `TauCeti.PlumbingCube.map`, `TauCeti.PlumbingCube.mapEquiv`,
  `TauCeti.PlumbingCube.characteristicWeight_map`, `TauCeti.PlumbingCube.maslovDegree_map`.
- `TauCeti.PlumbingChain.mapLinearEquiv`, `TauCeti.PlumbingChain.degreePartMapLinearEquiv`,
  `TauCeti.PlumbingGraph.latticeHomologyMapLinearEquiv`,
  `TauCeti.PlumbingGraph.latticeChainHomologyMapLinearEquiv`,
  `TauCeti.PlumbingGraph.latticeShortComplexMapIso`, `TauCeti.PlumbingGraph.latticeHomologyMapIso`,
  `TauCeti.PlumbingGraph.latticeChainComplexMapIso`,
  `TauCeti.PlumbingGraph.latticeChainHomologyMapIso`.
-/

open scoped Matrix
open CategoryTheory

public section

namespace TauCeti

namespace PlumbingGraph

/-! ### Part 1: Relabeling Plumbing Graphs Along Vertex Equivalences -/

section Map

variable {V₁ V₂ V₃ : Type*}

/-- Relabel the vertices of a plumbing graph `P` along an equivalence `e : V₁ ≃ V₂`. -/
def map (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) : PlumbingGraph V₂ where
  toSimpleGraph := P.toSimpleGraph.comap e.symm
  decidableAdj := inferInstance
  weight := P.weight ∘ e.symm

/-- Defining structural equation for `PlumbingGraph.map`. -/
theorem map_def (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    P.map e = ⟨P.toSimpleGraph.comap e.symm, inferInstance, P.weight ∘ e.symm⟩ := by rfl

/-- The underlying simple graph of `P.map e` is `P.toSimpleGraph.comap e.symm`. -/
@[simp] theorem map_toSimpleGraph (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    (P.map e).toSimpleGraph = P.toSimpleGraph.comap e.symm := by rfl

/-- The underlying simple graph of `P.map e` agrees with `SimpleGraph.map e.toEmbedding`. -/
theorem map_toSimpleGraph_eq_map (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    (P.map e).toSimpleGraph = P.toSimpleGraph.map e.toEmbedding :=
  SimpleGraph.comap_symm P.toSimpleGraph e

/-- Adjacency in `P.map e` pulls back along `e.symm`. -/
@[grind =] theorem map_adj (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (u v : V₂) :
    (P.map e).toSimpleGraph.Adj u v ↔ P.toSimpleGraph.Adj (e.symm u) (e.symm v) := Iff.rfl

/-- Applying `e` to both endpoints preserves and reflects adjacency in `P.map e`. -/
theorem map_adj_apply (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (a b : V₁) :
    (P.map e).toSimpleGraph.Adj (e a) (e b) ↔ P.toSimpleGraph.Adj a b := by simp

/-- The vertex weight of `P.map e` at `v` is `P.weight (e.symm v)`. -/
@[simp, grind =] theorem map_weight (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (v : V₂) :
    (P.map e).weight v = P.weight (e.symm v) := by rfl

/-- Evaluating `(P.map e).weight` at `e a` recovers `P.weight a`. -/
theorem map_weight_apply (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (a : V₁) :
    (P.map e).weight (e a) = P.weight a := by simp

/-- Relabeling along the identity equivalence acts as the identity on plumbing graphs. -/
@[simp] theorem map_id (P : PlumbingGraph V₁) : P.map (Equiv.refl V₁) = P :=
  PlumbingGraph.ext (by ext; rfl) rfl

/-- Relabeling composes covariantly under `Equiv.trans`. -/
@[simp] theorem map_trans (e : V₁ ≃ V₂) (e' : V₂ ≃ V₃) (P : PlumbingGraph V₁) :
    (P.map e).map e' = P.map (e.trans e') :=
  PlumbingGraph.ext (by ext; rfl) rfl

/-- Relabeling by `e` and then `e.symm` recovers the original plumbing graph. -/
theorem map_symm_map (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    (P.map e).map e.symm = P := by rw [map_trans, Equiv.self_trans_symm, map_id]

/-- Vertex relabeling packaged as a bijection `PlumbingGraph V₁ ≃ PlumbingGraph V₂`. -/
def mapEquiv (e : V₁ ≃ V₂) : PlumbingGraph V₁ ≃ PlumbingGraph V₂ where
  toFun := map e
  invFun := map e.symm
  left_inv := map_symm_map e
  right_inv P := by simp

/-- Applying `PlumbingGraph.mapEquiv e` to `P` yields `P.map e`. -/
@[simp] theorem mapEquiv_apply (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    mapEquiv e P = P.map e := by rfl

/-- The inverse of `PlumbingGraph.mapEquiv e` is `PlumbingGraph.mapEquiv e.symm`. -/
@[simp] theorem mapEquiv_symm (e : V₁ ≃ V₂) : (mapEquiv e).symm = mapEquiv e.symm := by rfl

/-- Relabeling vertices reindexes the intersection matrix along `e` on both rows and columns. -/
@[simp]
theorem intersectionMatrix_map [DecidableEq V₁] [DecidableEq V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    (P.map e).intersectionMatrix = Matrix.reindex e e P.intersectionMatrix := by
  ext u v
  simp only [intersectionMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    map_weight, map_adj, e.symm.injective.eq_iff]

/-- Relabeling vertices preserves the determinant of the intersection matrix. -/
theorem det_intersectionMatrix_map [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    (P.map e).intersectionMatrix.det = P.intersectionMatrix.det := by
  rw [intersectionMatrix_map, Matrix.det_reindex_self]

/-- Matrix-vector multiplication under `P.map e` conjugates by precomposition with `e`. -/
theorem mulVec_intersectionMatrix_map [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (x : V₁ → ℤ) :
    (P.map e).intersectionMatrix *ᵥ (x ∘ e.symm) = (P.intersectionMatrix *ᵥ x) ∘ e.symm := by
  rw [intersectionMatrix_map, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_assoc]

/-- Relabeling vertices pulls back the intersection form by precomposition with `e`. -/
theorem intersectionForm_map [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (x y : V₂ → ℤ) :
    (P.map e).intersectionForm x y = P.intersectionForm (x ∘ e) (y ∘ e) := by
  rw [intersectionForm_apply, intersectionForm_apply, intersectionMatrix_map]
  refine (e.sum_comp fun i ↦
    ∑ j, x i * (Matrix.reindex e e P.intersectionMatrix) i j * y j).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (e.sum_comp fun j ↦
    x (e i) * (Matrix.reindex e e P.intersectionMatrix) (e i) j * y j).symm.trans ?_
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Evaluating `(P.map e).intersectionForm` on vectors pushed forward by `e.symm` recovers
`P.intersectionForm`. -/
@[simp]
theorem intersectionForm_map_comp_symm [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (x y : V₁ → ℤ) :
    (P.map e).intersectionForm (x ∘ e.symm) (y ∘ e.symm) = P.intersectionForm x y := by
  simp [intersectionForm_map, Function.comp_assoc]

/-- Negative-definiteness is invariant under vertex relabeling. -/
@[simp, grind =]
theorem isNegativeDefinite_map_iff [DecidableEq V₁] [DecidableEq V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    (P.map e).IsNegativeDefinite ↔ P.IsNegativeDefinite := by
  rw [isNegativeDefinite_iff, isNegativeDefinite_iff]
  constructor
  · intro h
    have hsub : -P.intersectionMatrix = (-(P.map e).intersectionMatrix).submatrix e e := by
      ext a b; simp [intersectionMatrix_map]
    rw [hsub]; exact h.submatrix e.injective
  · intro h
    have hsub : -(P.map e).intersectionMatrix =
        (-P.intersectionMatrix).submatrix e.symm e.symm := by
      ext u v; simp [intersectionMatrix_map]
    rw [hsub]; exact h.submatrix e.symm.injective

/-- The canonical characteristic covector of `P.map e` is `P.canonicalCharacteristic ∘ e.symm`. -/
@[simp] theorem canonicalCharacteristic_map (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    (P.map e).canonicalCharacteristic = P.canonicalCharacteristic ∘ e.symm := by
  funext v; simp [canonicalCharacteristic_apply]

/-- A covector `k` is characteristic on `P.map e` iff `k ∘ e` is characteristic on `P`. -/
@[simp, grind =]
theorem isCharacteristicVector_map_iff (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (k : V₂ → ℤ) :
    (P.map e).IsCharacteristicVector k ↔ P.IsCharacteristicVector (k ∘ e) := by
  rw [isCharacteristicVector_iff, isCharacteristicVector_iff]
  exact ⟨fun h a ↦ by simpa using h (e a), fun h v ↦ by simpa using h (e.symm v)⟩

/-- Precomposition with `e.symm` identifies characteristic covectors of `P` with those of
`P.map e`. -/
def characteristicVectorsMapEquiv (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    P.characteristicVectors ≃ (P.map e).characteristicVectors where
  toFun k := ⟨k.val ∘ e.symm, (isCharacteristicVector_map_iff e P _).mpr <| by
    have hcomp : (k.val ∘ e.symm) ∘ e = k.val := funext fun a ↦ by simp
    rw [hcomp]; exact k.property⟩
  invFun k' := ⟨k'.val ∘ e, (isCharacteristicVector_map_iff e P k'.val).mp k'.property⟩
  left_inv k := Subtype.ext <| funext fun a ↦ by simp
  right_inv k' := Subtype.ext <| funext fun v ↦ by simp

/-- Forward evaluation of `characteristicVectorsMapEquiv` precomposes with `e.symm`. -/
@[simp] theorem characteristicVectorsMapEquiv_apply_val (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) (v : V₂) :
    (P.characteristicVectorsMapEquiv e k).val v = k.val (e.symm v) := by rfl

/-- Inverse evaluation of `characteristicVectorsMapEquiv` precomposes with `e`. -/
@[simp] theorem characteristicVectorsMapEquiv_symm_apply_val (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k' : (P.map e).characteristicVectors) (a : V₁) :
    ((P.characteristicVectorsMapEquiv e).symm k').val a = k'.val (e a) := by rfl

/-- `characteristicVectorsMapEquiv` sends `P.canonicalCharacteristic` to
`(P.map e).canonicalCharacteristic`. -/
@[simp]
theorem characteristicVectorsMapEquiv_canonicalCharacteristic (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    P.characteristicVectorsMapEquiv e
        ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ =
      ⟨(P.map e).canonicalCharacteristic,
        (P.map e).isCharacteristicVector_canonicalCharacteristic⟩ := by ext v; simp

/-- `characteristicVectorsMapEquiv` commutes with $\mathrm{Spin}^c$ conjugation. -/
@[simp]
theorem conjugate_characteristicVectorsMapEquiv (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) :
    (P.map e).conjugate (P.characteristicVectorsMapEquiv e k) =
      P.characteristicVectorsMapEquiv e (P.conjugate k) := by ext v; simp

/-- `characteristicVectorsMapEquiv` preserves and reflects $\mathrm{Spin}^c$ equivalence. -/
@[simp]
theorem isSpinCEquivalent_characteristicVectorsMapEquiv_iff
    [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (k l : P.characteristicVectors) :
    (P.map e).IsSpinCEquivalent
        (P.characteristicVectorsMapEquiv e k) (P.characteristicVectorsMapEquiv e l) ↔
      P.IsSpinCEquivalent k l := by
  rw [isSpinCEquivalent_iff, isSpinCEquivalent_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ e, funext fun a ↦ ?_⟩
    have hv := congrFun hy (e a)
    have hy' : (y ∘ e) ∘ e.symm = y := funext fun v ↦ by simp
    have hmul : ((P.map e).intersectionMatrix *ᵥ y) (e a) =
        (P.intersectionMatrix *ᵥ (y ∘ e)) a := by
      have h := congrFun (mulVec_intersectionMatrix_map e P (y ∘ e)) (e a)
      rw [hy'] at h; simpa using h
    rw [hmul] at hv; simpa using hv
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ e.symm, funext fun v ↦ ?_⟩
    have ha := congrFun hx (e.symm v)
    have hmul := congrFun (mulVec_intersectionMatrix_map e P x) v
    rw [hmul]; exact ha

/-- Bijection between characteristic-covector orbits of `P` and those of `P.map e`. -/
def characteristicOrbitsMapEquiv [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) :
    P.characteristicOrbits ≃ (P.map e).characteristicOrbits where
  toFun := Quotient.lift
    (fun k ↦ (P.map e).characteristicOrbit (P.characteristicVectorsMapEquiv e k))
    fun k l h ↦ ((P.map e).characteristicOrbit_eq_iff _ _).mpr <|
      (isSpinCEquivalent_characteristicVectorsMapEquiv_iff e P k l).mpr
        ((spinCSetoid_equiv_iff P k l).mp h)
  invFun := Quotient.lift
    (fun k' ↦ P.characteristicOrbit ((P.characteristicVectorsMapEquiv e).symm k'))
    fun k' l' h ↦ (P.characteristicOrbit_eq_iff _ _).mpr <| by
      have hk := (spinCSetoid_equiv_iff (P.map e) k' l').mp h
      rw [← (P.characteristicVectorsMapEquiv e).apply_symm_apply k',
        ← (P.characteristicVectorsMapEquiv e).apply_symm_apply l'] at hk
      exact (isSpinCEquivalent_characteristicVectorsMapEquiv_iff e P _ _).mp hk
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ k =>
      simp only [Quotient.lift_mk, characteristicOrbit_eq_mk, Equiv.symm_apply_apply]
  right_inv q' := by
    induction q' using Quotient.inductionOn with
    | _ k' =>
      simp only [Quotient.lift_mk, characteristicOrbit_eq_mk, Equiv.apply_symm_apply]

/-- Forward evaluation of `characteristicOrbitsMapEquiv` on a characteristic orbit. -/
@[simp]
theorem characteristicOrbitsMapEquiv_characteristicOrbit
    [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (k : P.characteristicVectors) :
    P.characteristicOrbitsMapEquiv e (P.characteristicOrbit k) =
      (P.map e).characteristicOrbit (P.characteristicVectorsMapEquiv e k) := by
  simp only [characteristicOrbitsMapEquiv, Equiv.coe_fn_mk, characteristicOrbit_eq_mk,
    Quotient.lift_mk]

/-- Inverse evaluation of `characteristicOrbitsMapEquiv` on a characteristic orbit. -/
@[simp]
theorem characteristicOrbitsMapEquiv_symm_characteristicOrbit
    [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (k' : (P.map e).characteristicVectors) :
    (P.characteristicOrbitsMapEquiv e).symm ((P.map e).characteristicOrbit k') =
      P.characteristicOrbit ((P.characteristicVectorsMapEquiv e).symm k') := by
  simp only [characteristicOrbitsMapEquiv, Equiv.coe_fn_symm_mk, characteristicOrbit_eq_mk,
    Quotient.lift_mk]

/-- Characteristic-weight numerators are preserved under vertex relabeling. -/
theorem characteristicWeightNumerator_map
    [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (k x : V₁ → ℤ) :
    (P.map e).characteristicWeightNumerator (k ∘ e.symm) (x ∘ e.symm) =
      P.characteristicWeightNumerator k x := by
  rw [characteristicWeightNumerator_def, characteristicWeightNumerator_def,
    intersectionForm_map_comp_symm]
  exact congrArg (· + P.intersectionForm x x) (e.symm.sum_comp fun a ↦ k a * x a)

/-- Characteristic weights are preserved under `characteristicVectorsMapEquiv`. -/
@[simp]
theorem characteristicWeight_characteristicVectorsMapEquiv
    [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (k : P.characteristicVectors) (x : V₁ → ℤ) :
    (P.map e).characteristicWeight (P.characteristicVectorsMapEquiv e k) (x ∘ e.symm) =
      P.characteristicWeight k x := by
  have h1 := (P.map e).two_mul_characteristicWeight
    (P.characteristicVectorsMapEquiv e k) (x ∘ e.symm)
  have h2 := P.two_mul_characteristicWeight k x
  have hnum : (P.map e).characteristicWeightNumerator
      (P.characteristicVectorsMapEquiv e k).val (x ∘ e.symm) =
      P.characteristicWeightNumerator k.val x :=
    characteristicWeightNumerator_map e P k.val x
  omega

/-- Minimal characteristic weights are invariant under vertex relabeling. -/
@[simp]
theorem sInfCharacteristicWeight_characteristicVectorsMapEquiv
    [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (k : P.characteristicVectors) :
    (P.map e).sInfCharacteristicWeight (P.characteristicVectorsMapEquiv e k) =
      P.sInfCharacteristicWeight k := by
  rw [sInfCharacteristicWeight_def, sInfCharacteristicWeight_def]
  congr 1; ext c
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    have hy : (y ∘ e) ∘ e.symm = y := funext fun v ↦ by simp
    exact ⟨y ∘ e, by
      simpa [hy] using (characteristicWeight_characteristicVectorsMapEquiv e P k (y ∘ e)).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x ∘ e.symm, characteristicWeight_characteristicVectorsMapEquiv e P k x⟩

end Map

end PlumbingGraph

/-! ### Part 2: Cube Relabeling and Maslov Degree Invariance -/

namespace PlumbingCube

section CubeMap

variable {V₁ V₂ V₃ : Type*}

/-- Push a plumbing cube forward along a vertex equivalence `e : V₁ ≃ V₂`. -/
def map (e : V₁ ≃ V₂) (C : PlumbingCube V₁) : PlumbingCube V₂ where
  base := C.base ∘ e.symm
  directions := C.directions.map e.toEmbedding

/-- Defining structural equation for `PlumbingCube.map`. -/
theorem map_def (e : V₁ ≃ V₂) (C : PlumbingCube V₁) :
    C.map e = ⟨C.base ∘ e.symm, C.directions.map e.toEmbedding⟩ := by rfl

/-- The base point of `C.map e` is `C.base ∘ e.symm`. -/
@[simp] theorem map_base (e : V₁ ≃ V₂) (C : PlumbingCube V₁) :
    (C.map e).base = C.base ∘ e.symm := by rfl

/-- The direction set of `C.map e` is `C.directions.map e.toEmbedding`. -/
@[simp] theorem map_directions (e : V₁ ≃ V₂) (C : PlumbingCube V₁) :
    (C.map e).directions = C.directions.map e.toEmbedding := by rfl

/-- Pushing a plumbing cube forward along `Equiv.refl` leaves it unchanged. -/
@[simp] theorem map_id (C : PlumbingCube V₁) : C.map (Equiv.refl V₁) = C := by
  ext x <;> simp

/-- Pushing a plumbing cube forward composes covariantly under `Equiv.trans`. -/
@[simp] theorem map_trans (e : V₁ ≃ V₂) (e' : V₂ ≃ V₃) (C : PlumbingCube V₁) :
    (C.map e).map e' = C.map (e.trans e') := by
  ext x
  · rfl
  · simp [Finset.map_map]

/-- Pushing a cube forward along `e` and then `e.symm` recovers the original cube. -/
theorem map_symm_map (e : V₁ ≃ V₂) (C : PlumbingCube V₁) :
    (C.map e).map e.symm = C := by rw [map_trans, Equiv.self_trans_symm, map_id]

/-- Vertex relabeling packaged as a bijection `PlumbingCube V₁ ≃ PlumbingCube V₂`. -/
def mapEquiv (e : V₁ ≃ V₂) : PlumbingCube V₁ ≃ PlumbingCube V₂ where
  toFun := map e
  invFun := map e.symm
  left_inv := map_symm_map e
  right_inv C := by simp

/-- Applying `PlumbingCube.mapEquiv e` to `C` yields `C.map e`. -/
@[simp] theorem mapEquiv_apply (e : V₁ ≃ V₂) (C : PlumbingCube V₁) :
    mapEquiv e C = C.map e := by rfl

/-- The inverse of `PlumbingCube.mapEquiv e` is `PlumbingCube.mapEquiv e.symm`. -/
@[simp] theorem mapEquiv_symm (e : V₁ ≃ V₂) :
    (mapEquiv e).symm = mapEquiv e.symm := by rfl

/-- Pushing a plumbing cube forward along a vertex bijection preserves its cubical dimension. -/
@[simp] theorem dimension_map (e : V₁ ≃ V₂) (C : PlumbingCube V₁) :
    (C.map e).dimension = C.dimension :=
  Finset.card_map e.toEmbedding

/-- If `v` is a direction of `C`, then `e v` is a direction of `C.map e`. -/
theorem mem_map_directions_of_mem (e : V₁ ≃ V₂) {C : PlumbingCube V₁} {v : V₁}
    (hv : v ∈ C.directions) : e v ∈ (C.map e).directions := by
  simp [hv]

section Decidable

variable [DecidableEq V₁] [DecidableEq V₂]

/-- Erasing direction `e v` from `C.map e` agrees with pushing `C.eraseDirection v` forward by
`e`. -/
@[simp] theorem eraseDirection_map (e : V₁ ≃ V₂) (C : PlumbingCube V₁) (v : V₁) :
    (C.map e).eraseDirection (e v) = (C.eraseDirection v).map e := by
  apply PlumbingCube.ext
  · simp
  · ext u; simp [Finset.mem_erase]

/-- Lower codimension-one faces commute with `PlumbingCube.map`. -/
@[simp] theorem lowerFace_map (e : V₁ ≃ V₂) (C : PlumbingCube V₁) {v : V₁}
    (hv : v ∈ C.directions) (hev : e v ∈ (C.map e).directions := mem_map_directions_of_mem e hv) :
    (C.map e).lowerFace (e v) hev = (C.lowerFace v hv).map e := by
  apply PlumbingCube.ext
  · simp
  · ext u; simp [Finset.mem_erase]

/-- Upper codimension-one faces commute with `PlumbingCube.map`. -/
@[simp] theorem upperFace_map (e : V₁ ≃ V₂) (C : PlumbingCube V₁) {v : V₁}
    (hv : v ∈ C.directions) (hev : e v ∈ (C.map e).directions := mem_map_directions_of_mem e hv) :
    (C.map e).upperFace (e v) hev = (C.upperFace v hv).map e := by
  apply PlumbingCube.ext
  · funext u
    have heq : (u = e v) ↔ (e.symm u = v) := e.symm_apply_eq.symm
    simp only [upperFace_base, map_base, Pi.add_apply, Function.comp_apply, Pi.single_apply, heq]
  · ext u; simp [Finset.mem_erase]

private lemma cubeVertex_map_aux (e : V₁ ≃ V₂) (x : V₁ → ℤ) (T : Finset V₁) :
    PlumbingGraph.cubeVertex (x ∘ e.symm) (T.map e.toEmbedding) =
      PlumbingGraph.cubeVertex x T ∘ e.symm := by
  funext u
  simp only [PlumbingGraph.cubeVertex_apply, Function.comp_apply, Finset.mem_map_equiv]

/-- Cube characteristic weights are invariant under `PlumbingCube.map`. -/
@[simp]
theorem characteristicWeight_map [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (k : P.characteristicVectors) (C : PlumbingCube V₁) :
    characteristicWeight (P.map e) (P.characteristicVectorsMapEquiv e k) (C.map e) =
      characteristicWeight P k C := by
  classical
  rw [characteristicWeight_def, characteristicWeight_def, map_base, map_directions]
  apply le_antisymm
  · refine (P.map e).characteristicCubeWeight_le _ fun y hy ↦ ?_
    obtain ⟨U, hU, rfl⟩ := (PlumbingGraph.mem_cubeVertices _ _ y).mp hy
    let T : Finset V₁ := U.map e.symm.toEmbedding
    have hTU : T.map e.toEmbedding = U := by
      ext u; simp [T]
    have hTC : T ⊆ C.directions := fun a ha ↦ by
      simpa [Finset.mem_map_equiv] using hU (Finset.mem_map_equiv.mp ha)
    rw [← hTU, cubeVertex_map_aux,
      PlumbingGraph.characteristicWeight_characteristicVectorsMapEquiv]
    exact P.characteristicWeight_cubeVertex_le_characteristicCubeWeight k hTC C.base
  · refine P.characteristicCubeWeight_le k fun z hz ↦ ?_
    obtain ⟨T, hTC, rfl⟩ := (PlumbingGraph.mem_cubeVertices _ _ z).mp hz
    rw [← PlumbingGraph.characteristicWeight_characteristicVectorsMapEquiv e P k,
      ← cubeVertex_map_aux]
    exact (P.map e).characteristicWeight_cubeVertex_le_characteristicCubeWeight _
      (Finset.map_subset_map.mpr hTC) (C.base ∘ e.symm)

/-- Lower-face `U`-exponents are invariant under `PlumbingCube.map`. -/
@[simp]
theorem characteristicLowerFaceExponent_map [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (k : P.characteristicVectors)
    (C : PlumbingCube V₁) (v : V₁) :
    characteristicLowerFaceExponent (P.map e) (P.characteristicVectorsMapEquiv e k)
        (C.map e) (e v) =
      characteristicLowerFaceExponent P k C v := by
  apply Nat.cast_injective (R := ℤ)
  rw [characteristicLowerFaceExponent_natCast, characteristicLowerFaceExponent_natCast,
    eraseDirection_map, characteristicWeight_map, characteristicWeight_map]

/-- Upper-face `U`-exponents are invariant under `PlumbingCube.map`. -/
@[simp]
theorem characteristicUpperFaceExponent_map [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (k : P.characteristicVectors)
    (C : PlumbingCube V₁) {v : V₁} (hv : v ∈ C.directions)
    (hev : e v ∈ (C.map e).directions := mem_map_directions_of_mem e hv) :
    characteristicUpperFaceExponent (P.map e) (P.characteristicVectorsMapEquiv e k)
        (C.map e) hev =
      characteristicUpperFaceExponent P k C hv := by
  apply Nat.cast_injective (R := ℤ)
  rw [characteristicUpperFaceExponent_natCast, characteristicUpperFaceExponent_natCast,
    upperFace_map, characteristicWeight_map, characteristicWeight_map]

/-- Relative Maslov degrees are invariant under `PlumbingCube.map`. -/
@[simp]
theorem maslovDegree_map [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (P : PlumbingGraph V₁) (k : P.characteristicVectors)
    (C : PlumbingCube V₁) (j : ℕ) :
    maslovDegree (P.map e) (P.characteristicVectorsMapEquiv e k) (C.map e) j =
      maslovDegree P k C j := by
  simp [maslovDegree_def]

end Decidable

end CubeMap

end PlumbingCube

/-! ### Part 3: Chain Complex and Homology Equivalences Under Relabeling -/

namespace PlumbingChain

/-- `𝔽₂[U]`-linear equivalence on plumbing chains induced by a vertex equivalence `e : V₁ ≃ V₂`. -/
noncomputable def mapLinearEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) :
    PlumbingChain V₁ ≃ₗ[PlumbingCoefficient] PlumbingChain V₂ :=
  Finsupp.domLCongr (PlumbingCube.mapEquiv e)

/-- Evaluating `PlumbingChain.mapLinearEquiv e` on a single basis cube pushes the cube forward by
`e`. -/
@[simp] theorem mapLinearEquiv_single {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    (C : PlumbingCube V₁) (a : PlumbingCoefficient) :
    mapLinearEquiv e (Finsupp.single C a) = Finsupp.single (C.map e) a :=
  Finsupp.domLCongr_single (PlumbingCube.mapEquiv e) C a

/-- The inverse of `PlumbingChain.mapLinearEquiv e` is `PlumbingChain.mapLinearEquiv e.symm`. -/
@[simp] theorem mapLinearEquiv_symm {V₁ V₂ : Type*} (e : V₁ ≃ V₂) :
    (mapLinearEquiv e).symm = mapLinearEquiv e.symm :=
  Finsupp.domLCongr_symm (PlumbingCube.mapEquiv e)

private lemma mapLinearEquiv_mem_degreePart {V₁ V₂ : Type*} (e : V₁ ≃ V₂) {q : ℕ}
    {c : PlumbingChain V₁} (hc : c ∈ degreePart V₁ q) :
    mapLinearEquiv e c ∈ degreePart V₂ q := by
  rw [mem_degreePart] at hc ⊢
  intro D hD
  have hmem : D.map e.symm ∈ c.support := by
    rw [Finsupp.mem_support_iff] at hD ⊢
    simpa [mapLinearEquiv, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply] using hD
  simpa using hc (D.map e.symm) hmem

/-- Restriction of `PlumbingChain.mapLinearEquiv` to cubical degree `q`. -/
noncomputable def degreePartMapLinearEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) (q : ℕ) :
    degreePart V₁ q ≃ₗ[PlumbingCoefficient] degreePart V₂ q :=
  (mapLinearEquiv e).ofSubmodules (degreePart V₁ q) (degreePart V₂ q) <| by
    ext c'
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact mapLinearEquiv_mem_degreePart e hc
    · intro hc'
      exact ⟨mapLinearEquiv e.symm c', mapLinearEquiv_mem_degreePart e.symm hc', by
        simpa using (mapLinearEquiv e).apply_symm_apply c'⟩

/-- Coercing `degreePartMapLinearEquiv e q c` to `PlumbingChain V₂` agrees with
`mapLinearEquiv e c`. -/
@[simp] theorem degreePartMapLinearEquiv_coe {V₁ V₂ : Type*} (e : V₁ ≃ V₂) (q : ℕ)
    (c : degreePart V₁ q) :
    (degreePartMapLinearEquiv e q c : PlumbingChain V₂) = mapLinearEquiv e c.1 := by rfl

end PlumbingChain

namespace PlumbingGraph

private noncomputable def shortComplexHomologyLinearEquiv.{u₁, u₂}
    {R : Type*} [CommRing R]
    (S₁ : ShortComplex (ModuleCat.{u₁} R)) (S₂ : ShortComplex (ModuleCat.{u₂} R))
    (e₁ : S₁.X₁ ≃ₗ[R] S₂.X₁) (e₂ : S₁.X₂ ≃ₗ[R] S₂.X₂) (e₃ : S₁.X₃ ≃ₗ[R] S₂.X₃)
    (hf : ∀ x, e₂ (S₁.f.hom x) = S₂.f.hom (e₁ x))
    (hg : ∀ x, e₃ (S₁.g.hom x) = S₂.g.hom (e₂ x)) :
    S₁.homology ≃ₗ[R] S₂.homology := by
  have hker : (LinearMap.ker S₁.g.hom).map e₂.toLinearMap = LinearMap.ker S₂.g.hom := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hg z, hz, map_zero]
    · intro hw
      exact ⟨e₂.symm w, e₃.injective (by rw [hg, e₂.apply_symm_apply, hw, map_zero]),
        e₂.apply_symm_apply w⟩
  let eK : LinearMap.ker S₁.g.hom ≃ₗ[R] LinearMap.ker S₂.g.hom :=
    e₂.ofSubmodules (LinearMap.ker S₁.g.hom) (LinearMap.ker S₂.g.hom) hker
  have hrange : Submodule.map eK.toLinearMap (LinearMap.range S₁.moduleCatToCycles) =
      LinearMap.range S₂.moduleCatToCycles := by
    ext w; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e₁ x, Subtype.ext (hf x).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨S₁.moduleCatToCycles (e₁.symm y), ⟨e₁.symm y, rfl⟩, Subtype.ext ?_⟩
      change e₂ (S₁.f.hom (e₁.symm y)) = S₂.f.hom y
      rw [hf (e₁.symm y), e₁.apply_symm_apply]
  exact S₁.moduleCatHomologyIso.toLinearEquiv.trans <|
    (Submodule.Quotient.equiv _ _ eK hrange).trans
      S₂.moduleCatHomologyIso.toLinearEquiv.symm

section MapChainAndHomology

variable {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]

/-- `PlumbingChain.mapLinearEquiv` intertwines `latticeDifferentialOnGenerator`. -/
theorem latticeDifferentialOnGenerator_map (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) (C : PlumbingCube V₁) :
    (P.map e).latticeDifferentialOnGenerator (P.characteristicVectorsMapEquiv e k) (C.map e) =
      PlumbingChain.mapLinearEquiv e (P.latticeDifferentialOnGenerator k C) := by
  classical
  rw [latticeDifferentialOnGenerator_def, latticeDifferentialOnGenerator_def, map_sum,
    Finset.attach_eq_univ, Finset.attach_eq_univ]
  let f : {v // v ∈ C.directions} ≃ {u // u ∈ (C.map e).directions} :=
    e.subtypeEquiv fun v ↦ by simp
  refine (f.sum_comp _).symm.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
  simp [f, v.2]

/-- `PlumbingChain.mapLinearEquiv` intertwines `latticeDifferential`. -/
theorem latticeDifferential_mapLinearEquiv (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) (c : PlumbingChain V₁) :
    (P.map e).latticeDifferential (P.characteristicVectorsMapEquiv e k)
        (PlumbingChain.mapLinearEquiv e c) =
      PlumbingChain.mapLinearEquiv e (P.latticeDifferential k c) := by
  classical
  have hcomp : ((P.map e).latticeDifferential (P.characteristicVectorsMapEquiv e k)).comp
      (PlumbingChain.mapLinearEquiv e).toLinearMap =
      (PlumbingChain.mapLinearEquiv e).toLinearMap.comp (P.latticeDifferential k) := by
    refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_
    simp [latticeDifferentialOnGenerator_map]
  exact LinearMap.congr_fun hcomp c

/-- `PlumbingChain.degreePartMapLinearEquiv` intertwines `latticeDifferentialDegree`. -/
theorem latticeDifferentialDegree_map (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) (q : ℕ) (c : PlumbingChain.degreePart V₁ (q + 1)) :
    (P.map e).latticeDifferentialDegree (P.characteristicVectorsMapEquiv e k) q
        (PlumbingChain.degreePartMapLinearEquiv e (q + 1) c) =
      PlumbingChain.degreePartMapLinearEquiv e q (P.latticeDifferentialDegree k q c) := by
  apply Subtype.ext
  rw [PlumbingChain.degreePartMapLinearEquiv_coe, latticeDifferentialDegree_apply,
    PlumbingChain.degreePartMapLinearEquiv_coe, latticeDifferentialDegree_apply]
  exact latticeDifferential_mapLinearEquiv e P k c.1

private lemma shortComplex_hom_intertwine (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) {X₁ X₂ : ModuleCat PlumbingCoefficient}
    {Y₁ Y₂ : ModuleCat PlumbingCoefficient}
    (hX₁ : X₁ = ModuleCat.of PlumbingCoefficient (PlumbingChain V₁))
    (hX₂ : X₂ = ModuleCat.of PlumbingCoefficient (PlumbingChain V₁))
    (hY₁ : Y₁ = ModuleCat.of PlumbingCoefficient (PlumbingChain V₂))
    (hY₂ : Y₂ = ModuleCat.of PlumbingCoefficient (PlumbingChain V₂))
    (f₁ : X₁ ⟶ X₂) (f₂ : Y₁ ⟶ Y₂)
    (hf₁ : HEq f₁ (ModuleCat.ofHom (P.latticeDifferential k)))
    (hf₂ : HEq f₂ (ModuleCat.ofHom
      ((P.map e).latticeDifferential (P.characteristicVectorsMapEquiv e k))))
    (x : X₁) :
    ((eqToIso hX₂).toLinearEquiv.trans <|
        (PlumbingChain.mapLinearEquiv e).trans (eqToIso hY₂).toLinearEquiv.symm) (f₁.hom x) =
      f₂.hom (((eqToIso hX₁).toLinearEquiv.trans <|
        (PlumbingChain.mapLinearEquiv e).trans (eqToIso hY₁).toLinearEquiv.symm) x) := by
  subst hX₁; subst hX₂; subst hY₁; subst hY₂
  cases hf₁; cases hf₂
  exact (latticeDifferential_mapLinearEquiv e P k x).symm

/-- Universe-polymorphic `𝔽₂[U]`-linear equivalence on total `latticeHomology` induced by a vertex
bijection `e : V₁ ≃ V₂`. -/
noncomputable def latticeHomologyMapLinearEquiv (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) :
    P.latticeHomology k ≃ₗ[PlumbingCoefficient]
      (P.map e).latticeHomology (P.characteristicVectorsMapEquiv e k) := by
  let k' := P.characteristicVectorsMapEquiv e k
  exact (eqToIso (P.latticeHomology_def k)).toLinearEquiv.trans <|
    (shortComplexHomologyLinearEquiv
      (P.latticeShortComplex k) ((P.map e).latticeShortComplex k')
      ((eqToIso (P.latticeShortComplex_X₁ k)).toLinearEquiv.trans <|
        (PlumbingChain.mapLinearEquiv e).trans
          (eqToIso ((P.map e).latticeShortComplex_X₁ k')).toLinearEquiv.symm)
      ((eqToIso (P.latticeShortComplex_X₂ k)).toLinearEquiv.trans <|
        (PlumbingChain.mapLinearEquiv e).trans
          (eqToIso ((P.map e).latticeShortComplex_X₂ k')).toLinearEquiv.symm)
      ((eqToIso (P.latticeShortComplex_X₃ k)).toLinearEquiv.trans <|
        (PlumbingChain.mapLinearEquiv e).trans
          (eqToIso ((P.map e).latticeShortComplex_X₃ k')).toLinearEquiv.symm)
      (shortComplex_hom_intertwine e P k (P.latticeShortComplex_X₁ k)
        (P.latticeShortComplex_X₂ k) ((P.map e).latticeShortComplex_X₁ k')
        ((P.map e).latticeShortComplex_X₂ k') _ _
        (P.latticeShortComplex_f k) ((P.map e).latticeShortComplex_f k'))
      (shortComplex_hom_intertwine e P k (P.latticeShortComplex_X₂ k)
        (P.latticeShortComplex_X₃ k) ((P.map e).latticeShortComplex_X₂ k')
        ((P.map e).latticeShortComplex_X₃ k') _ _
        (P.latticeShortComplex_g k) ((P.map e).latticeShortComplex_g k'))).trans
      (eqToIso ((P.map e).latticeHomology_def k')).toLinearEquiv.symm

private lemma chainComplex_d_intertwine_aux (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) (j : ℕ)
    {X₁ X₂ : ModuleCat PlumbingCoefficient} {Y₁ Y₂ : ModuleCat PlumbingCoefficient}
    (hX₁ : X₁ = ModuleCat.of PlumbingCoefficient (PlumbingChain.degreePart V₁ (j + 1)))
    (hX₂ : X₂ = ModuleCat.of PlumbingCoefficient (PlumbingChain.degreePart V₁ j))
    (hY₁ : Y₁ = ModuleCat.of PlumbingCoefficient (PlumbingChain.degreePart V₂ (j + 1)))
    (hY₂ : Y₂ = ModuleCat.of PlumbingCoefficient (PlumbingChain.degreePart V₂ j))
    (d₁ : X₁ ⟶ X₂) (d₂ : Y₁ ⟶ Y₂)
    (hd₁ : d₁ = eqToHom hX₁ ≫ ModuleCat.ofHom (P.latticeDifferentialDegree k j) ≫ eqToHom hX₂.symm)
    (hd₂ : d₂ = eqToHom hY₁ ≫ ModuleCat.ofHom
      ((P.map e).latticeDifferentialDegree (P.characteristicVectorsMapEquiv e k) j) ≫
      eqToHom hY₂.symm)
    (x : X₁) :
    ((eqToIso hX₂).toLinearEquiv.trans <|
        (PlumbingChain.degreePartMapLinearEquiv e j).trans (eqToIso hY₂).toLinearEquiv.symm)
        (d₁.hom x) =
      d₂.hom (((eqToIso hX₁).toLinearEquiv.trans <|
        (PlumbingChain.degreePartMapLinearEquiv e (j + 1)).trans
          (eqToIso hY₁).toLinearEquiv.symm) x) := by
  subst hX₁; subst hX₂; subst hY₁; subst hY₂; subst hd₁; subst hd₂
  exact (latticeDifferentialDegree_map e P k j x).symm

private lemma chainComplex_d_intertwine (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) (i j : ℕ)
    (x : (P.latticeChainComplex k).X i) :
    ((eqToIso (P.latticeChainComplex_X k j)).toLinearEquiv.trans <|
        (PlumbingChain.degreePartMapLinearEquiv e j).trans
          (eqToIso ((P.map e).latticeChainComplex_X
            (P.characteristicVectorsMapEquiv e k) j)).toLinearEquiv.symm)
        (((P.latticeChainComplex k).d i j).hom x) =
      (((P.map e).latticeChainComplex (P.characteristicVectorsMapEquiv e k)).d i j).hom
        (((eqToIso (P.latticeChainComplex_X k i)).toLinearEquiv.trans <|
          (PlumbingChain.degreePartMapLinearEquiv e i).trans
            (eqToIso ((P.map e).latticeChainComplex_X
              (P.characteristicVectorsMapEquiv e k) i)).toLinearEquiv.symm) x) := by
  let k' := P.characteristicVectorsMapEquiv e k
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · have hij' : j + 1 = i := hij
    subst hij'
    exact chainComplex_d_intertwine_aux e P k j
      (P.latticeChainComplex_X k (j + 1)) (P.latticeChainComplex_X k j)
      ((P.map e).latticeChainComplex_X k' (j + 1)) ((P.map e).latticeChainComplex_X k' j)
      _ _ (P.latticeChainComplex_d k j) ((P.map e).latticeChainComplex_d k' j) x
  · rw [(P.latticeChainComplex k).shape i j hij,
      ((P.map e).latticeChainComplex k').shape i j hij]
    simp

/-- Universe-polymorphic `𝔽₂[U]`-linear equivalence on cubical degree-`q` `latticeChainHomology`
induced by a vertex bijection `e : V₁ ≃ V₂`. -/
noncomputable def latticeChainHomologyMapLinearEquiv (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) (q : ℕ) :
    P.latticeChainHomology k q ≃ₗ[PlumbingCoefficient]
      (P.map e).latticeChainHomology (P.characteristicVectorsMapEquiv e k) q :=
  let k' := P.characteristicVectorsMapEquiv e k
  let eDeg (r : ℕ) := (eqToIso (P.latticeChainComplex_X k r)).toLinearEquiv.trans <|
    (PlumbingChain.degreePartMapLinearEquiv e r).trans
      (eqToIso ((P.map e).latticeChainComplex_X k' r)).toLinearEquiv.symm
  (eqToIso (P.latticeChainHomology_def k q)).toLinearEquiv.trans <|
    (shortComplexHomologyLinearEquiv
      ((P.latticeChainComplex k).sc q) (((P.map e).latticeChainComplex k').sc q)
      (eDeg ((ComplexShape.down ℕ).prev q)) (eDeg q) (eDeg ((ComplexShape.down ℕ).next q))
      (chainComplex_d_intertwine e P k _ _) (chainComplex_d_intertwine e P k _ _)).trans
      (eqToIso ((P.map e).latticeChainHomology_def k' q)).toLinearEquiv.symm

end MapChainAndHomology

section MapIsoSameUniverse

universe u
variable {V₁ V₂ : Type u} [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]

private lemma shortComplex_hom_comm (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) {X₁ X₂ Y₁ Y₂ : ModuleCat PlumbingCoefficient}
    (hX₁ : X₁ = ModuleCat.of PlumbingCoefficient (PlumbingChain V₁))
    (hX₂ : X₂ = ModuleCat.of PlumbingCoefficient (PlumbingChain V₁))
    (hY₁ : Y₁ = ModuleCat.of PlumbingCoefficient (PlumbingChain V₂))
    (hY₂ : Y₂ = ModuleCat.of PlumbingCoefficient (PlumbingChain V₂))
    (f₁ : X₁ ⟶ X₂) (f₂ : Y₁ ⟶ Y₂)
    (hf₁ : HEq f₁ (ModuleCat.ofHom (P.latticeDifferential k)))
    (hf₂ : HEq f₂ (ModuleCat.ofHom
      ((P.map e).latticeDifferential (P.characteristicVectorsMapEquiv e k)))) :
    (eqToIso hX₁ ≪≫ (PlumbingChain.mapLinearEquiv e).toModuleIso ≪≫ (eqToIso hY₁).symm).hom ≫
        f₂ =
      f₁ ≫ (eqToIso hX₂ ≪≫ (PlumbingChain.mapLinearEquiv e).toModuleIso ≪≫
        (eqToIso hY₂).symm).hom := by
  subst hX₁; subst hX₂; subst hY₁; subst hY₂; cases hf₁; cases hf₂
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ latticeDifferential_mapLinearEquiv e P k x)

/-- Isomorphism of `latticeShortComplex` induced by a same-universe vertex bijection `e`. -/
noncomputable def latticeShortComplexMapIso (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) :
    P.latticeShortComplex k ≅
      (P.map e).latticeShortComplex (P.characteristicVectorsMapEquiv e k) := by
  let k' := P.characteristicVectorsMapEquiv e k
  let eChain : ModuleCat.of PlumbingCoefficient (PlumbingChain V₁) ≅
      ModuleCat.of PlumbingCoefficient (PlumbingChain V₂) :=
    (PlumbingChain.mapLinearEquiv e).toModuleIso
  exact ShortComplex.isoMk
    (eqToIso (P.latticeShortComplex_X₁ k) ≪≫ eChain ≪≫
      (eqToIso ((P.map e).latticeShortComplex_X₁ k')).symm)
    (eqToIso (P.latticeShortComplex_X₂ k) ≪≫ eChain ≪≫
      (eqToIso ((P.map e).latticeShortComplex_X₂ k')).symm)
    (eqToIso (P.latticeShortComplex_X₃ k) ≪≫ eChain ≪≫
      (eqToIso ((P.map e).latticeShortComplex_X₃ k')).symm)
    (shortComplex_hom_comm e P k (P.latticeShortComplex_X₁ k) (P.latticeShortComplex_X₂ k)
      ((P.map e).latticeShortComplex_X₁ k') ((P.map e).latticeShortComplex_X₂ k') _ _
      (P.latticeShortComplex_f k) ((P.map e).latticeShortComplex_f k'))
    (shortComplex_hom_comm e P k (P.latticeShortComplex_X₂ k) (P.latticeShortComplex_X₃ k)
      ((P.map e).latticeShortComplex_X₂ k') ((P.map e).latticeShortComplex_X₃ k') _ _
      (P.latticeShortComplex_g k) ((P.map e).latticeShortComplex_g k'))

/-- Isomorphism of `latticeHomology` in `ModuleCat PlumbingCoefficient` induced by `e`. -/
noncomputable def latticeHomologyMapIso (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) :
    P.latticeHomology k ≅
      (P.map e).latticeHomology (P.characteristicVectorsMapEquiv e k) :=
  eqToIso (P.latticeHomology_def k) ≪≫
    ShortComplex.homologyMapIso (P.latticeShortComplexMapIso e k) ≪≫
    (eqToIso ((P.map e).latticeHomology_def (P.characteristicVectorsMapEquiv e k))).symm

private lemma chainComplex_d_comm (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) (j : ℕ)
    {X₁ X₂ Y₁ Y₂ : ModuleCat PlumbingCoefficient}
    (hX₁ : X₁ = ModuleCat.of PlumbingCoefficient (PlumbingChain.degreePart V₁ (j + 1)))
    (hX₂ : X₂ = ModuleCat.of PlumbingCoefficient (PlumbingChain.degreePart V₁ j))
    (hY₁ : Y₁ = ModuleCat.of PlumbingCoefficient (PlumbingChain.degreePart V₂ (j + 1)))
    (hY₂ : Y₂ = ModuleCat.of PlumbingCoefficient (PlumbingChain.degreePart V₂ j))
    (d₁ : X₁ ⟶ X₂) (d₂ : Y₁ ⟶ Y₂)
    (hd₁ : d₁ = eqToHom hX₁ ≫ ModuleCat.ofHom (P.latticeDifferentialDegree k j) ≫ eqToHom hX₂.symm)
    (hd₂ : d₂ = eqToHom hY₁ ≫ ModuleCat.ofHom
      ((P.map e).latticeDifferentialDegree (P.characteristicVectorsMapEquiv e k) j) ≫
      eqToHom hY₂.symm) :
    (eqToIso hX₁ ≪≫ (PlumbingChain.degreePartMapLinearEquiv e (j + 1)).toModuleIso ≪≫
        (eqToIso hY₁).symm).hom ≫ d₂ =
      d₁ ≫ (eqToIso hX₂ ≪≫ (PlumbingChain.degreePartMapLinearEquiv e j).toModuleIso ≪≫
        (eqToIso hY₂).symm).hom := by
  subst hX₁; subst hX₂; subst hY₁; subst hY₂; subst hd₁; subst hd₂
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  simpa using latticeDifferentialDegree_map e P k j x

/-- Isomorphism of `latticeChainComplex` induced by a same-universe vertex bijection `e`. -/
noncomputable def latticeChainComplexMapIso (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) :
    P.latticeChainComplex k ≅
      (P.map e).latticeChainComplex (P.characteristicVectorsMapEquiv e k) :=
  let k' := P.characteristicVectorsMapEquiv e k
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ eqToIso (P.latticeChainComplex_X k q) ≪≫
      (PlumbingChain.degreePartMapLinearEquiv e q).toModuleIso ≪≫
      (eqToIso ((P.map e).latticeChainComplex_X k' q)).symm)
    fun i j hij ↦ by
      have hij' : j + 1 = i := hij
      subst hij'
      exact chainComplex_d_comm e P k j
        (P.latticeChainComplex_X k (j + 1)) (P.latticeChainComplex_X k j)
        ((P.map e).latticeChainComplex_X k' (j + 1)) ((P.map e).latticeChainComplex_X k' j)
        _ _ (P.latticeChainComplex_d k j) ((P.map e).latticeChainComplex_d k' j)

/-- Isomorphism of `latticeChainHomology` in degree `q` induced by `e`. -/
noncomputable def latticeChainHomologyMapIso (e : V₁ ≃ V₂) (P : PlumbingGraph V₁)
    (k : P.characteristicVectors) (q : ℕ) :
    P.latticeChainHomology k q ≅
      (P.map e).latticeChainHomology (P.characteristicVectorsMapEquiv e k) q :=
  eqToIso (P.latticeChainHomology_def k q) ≪≫
    HomologicalComplex.homologyMapIso (P.latticeChainComplexMapIso e k) q ≪≫
    (eqToIso ((P.map e).latticeChainHomology_def (P.characteristicVectorsMapEquiv e k) q)).symm

end MapIsoSameUniverse

end PlumbingGraph

/-- Swapping the two vertices of `a2Plumbing` fixes `a2Plumbing` and preserves
negative-definiteness, whereas relabeling a positive-framed plumbing on `Fin 2` remains
non-negative-definite. -/
theorem a2Plumbing_map_swap_and_non_definite_witness :
    a2Plumbing.map (Equiv.swap (0 : Fin 2) 1) = a2Plumbing ∧
      (a2Plumbing.map (Equiv.swap (0 : Fin 2) 1)).IsNegativeDefinite ∧
      ∃ P : PlumbingGraph (Fin 2), ¬ (P.map (Equiv.swap (0 : Fin 2) 1)).IsNegativeDefinite := by
  have hadj : ∀ i j : Fin 2, a2Plumbing.toSimpleGraph.Adj i j ↔ i ≠ j := fun i j ↦ by
    by_cases h : i = j
    · subst h; simp
    · have hm := a2Plumbing.intersectionMatrix_apply_of_ne h
      rw [a2Plumbing_intersectionMatrix] at hm
      fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨PlumbingGraph.ext ?_ (funext fun i ↦ by
      rw [PlumbingGraph.map_weight, a2Plumbing_weight, a2Plumbing_weight]),
    (PlumbingGraph.isNegativeDefinite_map_iff _ _).mpr a2Plumbing_isNegativeDefinite,
    ⟨⟨⊥, inferInstance, fun _ ↦ 2⟩, ?_⟩⟩
  · ext i j; simp [hadj]
  · rw [PlumbingGraph.isNegativeDefinite_map_iff]
    intro h
    have hneg := PlumbingGraph.IsNegativeDefinite.weight_neg _ h (0 : Fin 2)
    norm_num at hneg

end TauCeti
