/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal
public import TauCeti.RepresentationTheory.ExteriorPower

/-!
# Irreducibility and Inequivalence of Exterior Powers of the Orthogonal Group

Over any commutative ring `R` and any field `K` of characteristic different from `2` equipped
with an `R`-algebra structure, all exterior powers `⋀[K]^k (Fin m → K)` (`0 ≤ k ≤ m`) of the
standard representation of the orthogonal group `Matrix.orthogonalGroup (Fin m) R` are
irreducible and pairwise non-isomorphic.

Unlike the restriction to the special orthogonal group `Matrix.specialOrthogonalGroup (Fin m) R`,
where Hodge duality identifies degree `k` with degree `m - k` (and splits the middle exterior
power when `m` is even), the full orthogonal group contains the diagonal coordinate reflections
`TauCeti.orthogonalDiagonalReflection R i` alongside the permutation matrices
`Equiv.Perm.permMatrix`. In the exterior-power basis `(Pi.basisFun K (Fin m)).exteriorPower k`
indexed by `Set.powersetCard (Fin m) k`, the coordinate reflections separate every `k`-element
subset by its `±1`-eigencharacter whenever `(2 : K) ≠ 0`, while the permutation matrices act
transitively up to sign on all `k`-element subsets.

## Main definitions

* `Representation.orthogonalAlgebraStd`: the standard representation of
  `Matrix.orthogonalGroup (Fin m) R` on `Fin m → K` via `algebraMap R K`.
* `Representation.exteriorPowerOrthogonal`: the `k`-th exterior-power representation of
  `Matrix.orthogonalGroup (Fin m) R` on `⋀[K]^k (Fin m → K)`.
* `Representation.exteriorPowerOrthogonalZeroEquiv` and
  `Representation.exteriorPowerOrthogonalOneEquiv`: equivariant identifications in
  degrees `0` and `1`.
* `Representation.exteriorPowerSpecialOrthogonal`: restriction of
  `Representation.exteriorPowerOrthogonal` to `Matrix.specialOrthogonalGroup (Fin m) R`.
* `Representation.permOrthogonal`: group embedding of `Equiv.Perm (Fin m)` into
  `Matrix.orthogonalGroup (Fin m) R`.
* `Representation.exteriorPowerSpecialOrthogonalTopEquiv`: equivariant trivialization of
  the top exterior power `⋀[K]^m (Fin m → K)` over `Matrix.specialOrthogonalGroup (Fin m) R`.

## Main results

* `Representation.orthogonalAlgebraStd_self` and
  `Representation.orthogonalAlgebraStd_dotProduct`: coincidence with
  `TauCeti.stdOrthogonalRep` when `R = K` and invariance of the standard dot product.
* `Representation.exteriorPowerOrthogonal_diagonal_sign_basis`,
  `Representation.exteriorPowerOrthogonal_orthogonalDiagonalReflection_basis`, and
  `Representation.exteriorPowerOrthogonal_permMatrix_basis`: explicit action of diagonal
  sign matrices, coordinate reflections, and permutation matrices on the standard exterior basis.
* `Representation.isIrreducible_exteriorPowerOrthogonal`,
  `Representation.intertwiningMap_exteriorPowerOrthogonal_eq_zero`,
  `Representation.subsingleton_intertwiningMap_exteriorPowerOrthogonal`, and
  `Representation.isEmpty_equiv_exteriorPowerOrthogonal`: irreducibility for `k ≤ m` and
  vanishing of intertwining maps / mutual inequivalence for `k₁ ≠ k₂` when `(2 : K) ≠ 0`.
* `Representation.not_isIrreducible_exteriorPowerOrthogonal_of_lt`,
  `Representation.isIrreducible_exteriorPowerOrthogonal_iff`,
  `Representation.nonempty_equiv_exteriorPowerOrthogonal_of_lt`,
  `Representation.not_isIrreducible_exteriorPowerOrthogonal_zmod_two`,
  `Representation.nonempty_equiv_exteriorPowerSpecialOrthogonal_zero_top`,
  `Representation.isIrreducible_exteriorPowerOrthogonal_real_complex`, and
  `Representation.not_isIrreducible_exteriorPowerSpecialOrthogonal_real_complex`: sharpness
  of the degree bound `k ≤ m`, of `char K ≠ 2`, and of using `O(m)` rather than `SO(m)`.

## References

* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Graduate Texts in
  Mathematics, vol. 255, Springer, 2009, Corollary 5.5.6, doi:10.1007/978-0-387-79852-3.
* H. Weyl, *The Classical Groups: Their Invariants and Representations*, Princeton University
  Press, 1947 (orig. 1939), doi:10.1515/9781400883905.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer, 2004 (orig. 1991),
  doi:10.1007/978-1-4612-0979-9, MR1153249.
-/

public section

open Matrix

namespace Representation

/-! ### 1. Standard and Exterior-Power Representations of `O(m, R)` over an `R`-Algebra -/

section Definitions

/-- The standard representation of the orthogonal group `Matrix.orthogonalGroup (Fin m) R` on
`Fin m → K` over any commutative `R`-algebra `K`, acting by matrix-vector multiplication after
mapping entries along `algebraMap R K`. -/
def orthogonalAlgebraStd (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] (m : ℕ) :
    Representation K (Matrix.orthogonalGroup (Fin m) R) (Fin m → K) where
  toFun g := Matrix.mulVecLin ((g : Matrix (Fin m) (Fin m) R).map (algebraMap R K))
  map_one' := by
    have h1 : ((1 : Matrix.orthogonalGroup (Fin m) R) : Matrix (Fin m) (Fin m) R).map
        (algebraMap R K) = 1 :=
      Matrix.map_one (algebraMap R K) (map_zero _) (map_one _)
    apply LinearMap.ext
    intro v
    rw [h1]
    simp
  map_mul' g h := by
    have hmul : (((g * h : Matrix.orthogonalGroup (Fin m) R) : Matrix (Fin m) (Fin m) R)).map
        (algebraMap R K) =
        ((g : Matrix (Fin m) (Fin m) R).map (algebraMap R K)) *
          ((h : Matrix (Fin m) (Fin m) R).map (algebraMap R K)) :=
      Matrix.ext fun i j ↦ (algebraMap R K).map_matrix_mul g.1 h.1 i j
    apply LinearMap.ext
    intro v
    rw [Module.End.mul_eq_comp, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hmul, Matrix.mulVec_mulVec]

/-- `Representation.orthogonalAlgebraStd` acts by `Matrix.mulVecLin` of the
scalar-extended orthogonal matrix. -/
@[simp]
theorem orthogonalAlgebraStd_apply (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] (m : ℕ)
    (g : Matrix.orthogonalGroup (Fin m) R) :
    orthogonalAlgebraStd R K m g =
      Matrix.mulVecLin ((g : Matrix (Fin m) (Fin m) R).map (algebraMap R K)) :=
  (rfl)

/-- Alias of `Representation.orthogonalAlgebraStd_apply`. -/
theorem orthogonalAlgebraStd_def (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] (m : ℕ)
    (g : Matrix.orthogonalGroup (Fin m) R) :
    orthogonalAlgebraStd R K m g =
      Matrix.mulVecLin ((g : Matrix (Fin m) (Fin m) R).map (algebraMap R K)) :=
  orthogonalAlgebraStd_apply R K m g

/-- Pointwise evaluation of `Representation.orthogonalAlgebraStd` as matrix-vector
multiplication. -/
theorem orthogonalAlgebraStd_apply_apply (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    (m : ℕ) (g : Matrix.orthogonalGroup (Fin m) R) (v : Fin m → K) :
    orthogonalAlgebraStd R K m g v =
      ((g : Matrix (Fin m) (Fin m) R).map (algebraMap R K)) *ᵥ v :=
  (rfl)

/-- Over `R = K`, `Representation.orthogonalAlgebraStd` coincides with
`TauCeti.stdOrthogonalRep`. -/
theorem orthogonalAlgebraStd_self (K : Type*) [CommRing K] (m : ℕ) :
    orthogonalAlgebraStd K K m = TauCeti.stdOrthogonalRep K m := by
  ext g v i
  simp [TauCeti.stdOrthogonalRep_apply]

private theorem map_algebraMap_mem_orthogonalGroup {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {m : ℕ} (g : Matrix.orthogonalGroup (Fin m) R) :
    (g : Matrix (Fin m) (Fin m) R).map (algebraMap R K) ∈ Matrix.orthogonalGroup (Fin m) K := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hg : (g : Matrix (Fin m) (Fin m) R) * (g : Matrix (Fin m) (Fin m) R)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin m) R).mp g.2
  have htr : ((g : Matrix (Fin m) (Fin m) R).map (algebraMap R K))ᵀ =
      ((g : Matrix (Fin m) (Fin m) R)ᵀ).map (algebraMap R K) :=
    rfl
  have hmul : (g : Matrix (Fin m) (Fin m) R).map (algebraMap R K) *
      ((g : Matrix (Fin m) (Fin m) R)ᵀ).map (algebraMap R K) =
      ((g : Matrix (Fin m) (Fin m) R) * (g : Matrix (Fin m) (Fin m) R)ᵀ).map (algebraMap R K) :=
    (Matrix.ext fun i j ↦ (algebraMap R K).map_matrix_mul g.1 g.1ᵀ i j).symm
  rw [htr, hmul, hg]
  exact Matrix.map_one (algebraMap R K) (map_zero _) (map_one _)

/-- `Representation.orthogonalAlgebraStd` preserves the standard symmetric bilinear dot
product on `Fin m → K`. -/
theorem orthogonalAlgebraStd_dotProduct (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    (m : ℕ) (g : Matrix.orthogonalGroup (Fin m) R) (v w : Fin m → K) :
    (orthogonalAlgebraStd R K m g v) ⬝ᵥ (orthogonalAlgebraStd R K m g w) = v ⬝ᵥ w := by
  rw [orthogonalAlgebraStd_apply_apply, orthogonalAlgebraStd_apply_apply]
  exact Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp
    (map_algebraMap_mem_orthogonalGroup g) v w

/-- The `k`-th exterior-power representation of `Matrix.orthogonalGroup (Fin m) R` on
`⋀[K]^k (Fin m → K)` over a commutative `R`-algebra `K`. -/
noncomputable def exteriorPowerOrthogonal (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    (m k : ℕ) :
    Representation K (Matrix.orthogonalGroup (Fin m) R) (⋀[K]^k (Fin m → K)) :=
  (orthogonalAlgebraStd R K m).exteriorPower k

/-- Definitional unfolding of `Representation.exteriorPowerOrthogonal`. -/
theorem exteriorPowerOrthogonal_def (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    (m k : ℕ) :
    exteriorPowerOrthogonal R K m k = (orthogonalAlgebraStd R K m).exteriorPower k :=
  (rfl)

/-- `Representation.exteriorPowerOrthogonal` acts by functoriality of
`_root_.exteriorPower.map` on `Matrix.mulVecLin` of the scalar-extended orthogonal matrix. -/
@[simp]
theorem exteriorPowerOrthogonal_apply (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    (m k : ℕ) (g : Matrix.orthogonalGroup (Fin m) R) :
    exteriorPowerOrthogonal R K m k g =
      _root_.exteriorPower.map k
        (Matrix.mulVecLin ((g : Matrix (Fin m) (Fin m) R).map (algebraMap R K))) := by
  rw [exteriorPowerOrthogonal_def, Representation.exteriorPower_apply, orthogonalAlgebraStd_apply]

/-- `Representation.exteriorPowerOrthogonal` sends a pure wedge product
`v₀ ∧ ⋯ ∧ v_{k-1}` to the wedge product of the transformed vectors. -/
theorem exteriorPowerOrthogonal_apply_ιMulti (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    (m k : ℕ) (g : Matrix.orthogonalGroup (Fin m) R) (v : Fin k → (Fin m → K)) :
    exteriorPowerOrthogonal R K m k g (_root_.exteriorPower.ιMulti K k v) =
      _root_.exteriorPower.ιMulti K k (orthogonalAlgebraStd R K m g ∘ v) := by
  rw [exteriorPowerOrthogonal_def, Representation.exteriorPower_apply_ιMulti]

/-- Over `R = K`, `Representation.exteriorPowerOrthogonal` coincides with the `k`-th
exterior power of `TauCeti.stdOrthogonalRep`. -/
theorem exteriorPowerOrthogonal_self (K : Type*) [CommRing K] (m k : ℕ) :
    exteriorPowerOrthogonal K K m k = (TauCeti.stdOrthogonalRep K m).exteriorPower k := by
  rw [exteriorPowerOrthogonal_def, orthogonalAlgebraStd_self]

/-- The degree-`0` exterior power `exteriorPowerOrthogonal R K m 0` is equivariantly isomorphic to
the trivial representation on `K`. -/
noncomputable def exteriorPowerOrthogonalZeroEquiv (R K : Type*) [CommRing R] [CommRing K]
    [Algebra R K] (m : ℕ) :
    (exteriorPowerOrthogonal R K m 0).Equiv
      (Representation.trivial K (Matrix.orthogonalGroup (Fin m) R) K) :=
  (orthogonalAlgebraStd R K m).exteriorPowerZeroEquiv

/-- The underlying linear equivalence of `Representation.exteriorPowerOrthogonalZeroEquiv`
is `_root_.exteriorPower.zeroEquiv`. -/
@[simp]
theorem exteriorPowerOrthogonalZeroEquiv_toLinearEquiv (R K : Type*) [CommRing R] [CommRing K]
    [Algebra R K] (m : ℕ) :
    (exteriorPowerOrthogonalZeroEquiv R K m).toLinearEquiv =
      _root_.exteriorPower.zeroEquiv K (Fin m → K) := by
  rw [exteriorPowerOrthogonalZeroEquiv, Representation.exteriorPowerZeroEquiv_toLinearEquiv]

/-- The degree-`1` exterior power `exteriorPowerOrthogonal R K m 1` is equivariantly isomorphic to
the standard representation `orthogonalAlgebraStd R K m`. -/
noncomputable def exteriorPowerOrthogonalOneEquiv (R K : Type*) [CommRing R] [CommRing K]
    [Algebra R K] (m : ℕ) :
    (exteriorPowerOrthogonal R K m 1).Equiv (orthogonalAlgebraStd R K m) :=
  (orthogonalAlgebraStd R K m).exteriorPowerOneEquiv

/-- The underlying linear equivalence of `Representation.exteriorPowerOrthogonalOneEquiv`
is `_root_.exteriorPower.oneEquiv`. -/
@[simp]
theorem exteriorPowerOrthogonalOneEquiv_toLinearEquiv (R K : Type*) [CommRing R] [CommRing K]
    [Algebra R K] (m : ℕ) :
    (exteriorPowerOrthogonalOneEquiv R K m).toLinearEquiv =
      _root_.exteriorPower.oneEquiv K (Fin m → K) := by
  rw [exteriorPowerOrthogonalOneEquiv, Representation.exteriorPowerOneEquiv_toLinearEquiv]

/-- The restriction of `Representation.exteriorPowerOrthogonal` along the inclusion of
`Matrix.specialOrthogonalGroup (Fin m) R` into `Matrix.orthogonalGroup (Fin m) R`. -/
noncomputable def exteriorPowerSpecialOrthogonal (R K : Type*) [CommRing R] [CommRing K]
    [Algebra R K] (m k : ℕ) :
    Representation K (Matrix.specialOrthogonalGroup (Fin m) R) (⋀[K]^k (Fin m → K)) :=
  (exteriorPowerOrthogonal R K m k).comp
    (Submonoid.inclusion fun _ h ↦ (Matrix.mem_specialOrthogonalGroup_iff.mp h).1)

/-- Definitional unfolding of `Representation.exteriorPowerSpecialOrthogonal`. -/
theorem exteriorPowerSpecialOrthogonal_def (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    (m k : ℕ) :
    exteriorPowerSpecialOrthogonal R K m k =
      (exteriorPowerOrthogonal R K m k).comp
        (Submonoid.inclusion fun _ h ↦ (Matrix.mem_specialOrthogonalGroup_iff.mp h).1) :=
  (rfl)

/-- `Representation.exteriorPowerSpecialOrthogonal` acts by `_root_.exteriorPower.map` of
the scalar-extended special orthogonal matrix. -/
@[simp]
theorem exteriorPowerSpecialOrthogonal_apply (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    (m k : ℕ) (g : Matrix.specialOrthogonalGroup (Fin m) R) :
    exteriorPowerSpecialOrthogonal R K m k g =
      _root_.exteriorPower.map k
        (Matrix.mulVecLin ((g : Matrix (Fin m) (Fin m) R).map (algebraMap R K))) := by
  rw [exteriorPowerSpecialOrthogonal_def, MonoidHom.comp_apply, exteriorPowerOrthogonal_apply]
  rfl

end Definitions

/-! ### 2. Action of Diagonal Reflections and Permutations on the Standard Exterior Basis -/

section BasisActions

private theorem mulVec_map_diagonal_basisFun {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {m : ℕ} (d : Fin m → R) (j : Fin m) :
    Matrix.mulVecLin ((Matrix.diagonal d).map (algebraMap R K)) (Pi.basisFun K (Fin m) j) =
      algebraMap R K (d j) • Pi.basisFun K (Fin m) j := by
  ext a
  rw [Matrix.mulVecLin_apply, Pi.basisFun_apply, Matrix.diagonal_map (map_zero _),
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases haj : a = j
  · subst haj
    simp
  · simp [Pi.single_eq_of_ne haj]

/-- Under a diagonal sign orthogonal matrix negating the coordinates in `T : Finset (Fin m)` and
fixing those outside `T`, each standard exterior-power basis vector indexed by
`s : Set.powersetCard (Fin m) k` is an eigenvector with eigenvalue `(-1) ^ (s ∩ T).card`. -/
theorem exteriorPowerOrthogonal_diagonal_sign_basis {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {m k : ℕ} (T : Finset (Fin m)) (g : Matrix.orthogonalGroup (Fin m) R)
    (hg : (g : Matrix (Fin m) (Fin m) R) =
      Matrix.diagonal (fun i : Fin m ↦ if i ∈ T then (-1 : R) else 1))
    (s : Set.powersetCard (Fin m) k) :
    exteriorPowerOrthogonal R K m k g ((Pi.basisFun K (Fin m)).exteriorPower k s) =
      ((-1 : K) ^ (s.val ∩ T).card) • (Pi.basisFun K (Fin m)).exteriorPower k s := by
  rw [exteriorPowerOrthogonal_apply, hg]
  let d : Fin m → R := fun i ↦ if i ∈ T then -1 else 1
  have hd : ∀ j : Fin m,
      Matrix.mulVecLin ((Matrix.diagonal d).map (algebraMap R K)) (Pi.basisFun K (Fin m) j) =
        (if j ∈ T then (-1 : K) else 1) • Pi.basisFun K (Fin m) j := by
    intro j
    rw [mulVec_map_diagonal_basisFun]
    by_cases hj : j ∈ T <;> simp [d, hj]
  rw [(Pi.basisFun K (Fin m)).map_exteriorPower_of_apply _ _ hd k s]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter]

/-- The diagonal coordinate reflection `TauCeti.orthogonalDiagonalReflection R i` acts on each
standard exterior-power basis vector indexed by `s : Set.powersetCard (Fin m) k` with eigenvalue
`-1` when `i ∈ s.val` and `1` when `i ∉ s.val`. -/
theorem exteriorPowerOrthogonal_orthogonalDiagonalReflection_basis {R K : Type*} [CommRing R]
    [CommRing K] [Algebra R K] {m k : ℕ} (i : Fin m) (s : Set.powersetCard (Fin m) k) :
    exteriorPowerOrthogonal R K m k (TauCeti.orthogonalDiagonalReflection R i)
        ((Pi.basisFun K (Fin m)).exteriorPower k s) =
      (if i ∈ s.val then (-1 : K) else 1) • (Pi.basisFun K (Fin m)).exteriorPower k s := by
  have hmat : (TauCeti.orthogonalDiagonalReflection R i : Matrix (Fin m) (Fin m) R) =
      Matrix.diagonal (fun j : Fin m ↦ if j ∈ ({i} : Finset (Fin m)) then (-1 : R) else 1) := by
    rw [TauCeti.coe_orthogonalDiagonalReflection]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [Function.update, hj]
  rw [exteriorPowerOrthogonal_diagonal_sign_basis {i}
    (TauCeti.orthogonalDiagonalReflection R i) hmat s]
  congr 1
  by_cases hi : i ∈ s.val
  · have hinter : s.val ∩ ({i} : Finset (Fin m)) = {i} := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hi, h⟩⟩
    simp only [hi, ↓reduceIte]
    rw [hinter, Finset.card_singleton, pow_one]
  · have hinter : s.val ∩ ({i} : Finset (Fin m)) = ∅ := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hj, rfl⟩
      exact hi hj
    simp only [hi, ↓reduceIte]
    rw [hinter, Finset.card_empty, pow_zero]

/-- The group homomorphism embedding coordinate permutations `Equiv.Perm (Fin m)` into
`Matrix.orthogonalGroup (Fin m) R` via `σ ↦ σ⁻¹.permMatrix R`, so that `σ` sends the `j`-th
standard basis vector to the `(σ j)`-th standard basis vector. -/
def permOrthogonal (R : Type*) [CommRing R] {m : ℕ} :
    Equiv.Perm (Fin m) →* Matrix.orthogonalGroup (Fin m) R where
  toFun σ := ⟨σ⁻¹.permMatrix R, Matrix.permMatrix_mem_orthogonalGroup R σ⁻¹⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' σ τ := by
    apply Subtype.ext
    change (σ * τ)⁻¹.permMatrix R = σ⁻¹.permMatrix R * τ⁻¹.permMatrix R
    rw [_root_.mul_inv_rev, Matrix.permMatrix_mul]

/-- The matrix underlying `Representation.permOrthogonal R σ` is `σ⁻¹.permMatrix R`. -/
@[simp]
theorem coe_permOrthogonal (R : Type*) [CommRing R] {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (permOrthogonal R σ : Matrix (Fin m) (Fin m) R) = σ⁻¹.permMatrix R :=
  (rfl)

private theorem map_permMatrix {R K : Type*} [CommRing R] [CommRing K] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (φ : R →+* K) :
    (σ.permMatrix R).map φ = σ.permMatrix K := by
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private theorem orthogonalAlgebraStd_permOrthogonal_basisFun {R K : Type*} [CommRing R]
    [CommRing K] [Algebra R K] {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    orthogonalAlgebraStd R K m (permOrthogonal R σ) (Pi.basisFun K (Fin m) j) =
      Pi.basisFun K (Fin m) (σ j) := by
  ext a
  rw [orthogonalAlgebraStd_apply_apply, coe_permOrthogonal, map_permMatrix,
    Matrix.permMatrix_mulVec, Function.comp_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  change (Pi.single j (1 : K) : Fin m → K) (σ.symm a) =
    (Pi.single (σ j) (1 : K) : Fin m → K) a
  by_cases ha : a = σ j
  · subst ha
    rw [σ.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
  · have hne : σ.symm a ≠ j := fun h ↦ ha (by rw [← h, σ.apply_symm_apply])
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne ha]

/-- Under the orthogonal permutation matrix `Representation.permOrthogonal R σ`, each
standard exterior-power basis vector indexed by `s : Set.powersetCard (Fin m) k` is sent up to a
sign `ε : ℤˣ` to the basis vector indexed by `Set.powersetCard.map k σ.toEmbedding s`. -/
theorem exteriorPowerOrthogonal_permMatrix_basis {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {m k : ℕ} (σ : Equiv.Perm (Fin m)) (s : Set.powersetCard (Fin m) k) :
    ∃ ε : ℤˣ,
      exteriorPowerOrthogonal R K m k (permOrthogonal R σ)
          ((Pi.basisFun K (Fin m)).exteriorPower k s) =
        ε • (Pi.basisFun K (Fin m)).exteriorPower k (Set.powersetCard.map k σ.toEmbedding s) := by
  let b := Pi.basisFun K (Fin m)
  let s' : Set.powersetCard (Fin m) k := Set.powersetCard.map k σ.toEmbedding s
  let u₁ : Fin k ≃ s'.val :=
    { toFun := fun a ↦
        ⟨σ (Set.powersetCard.orderIsoOfFin s a).1, by
          rw [Set.powersetCard.val_map, Finset.mem_map]
          exact ⟨(Set.powersetCard.orderIsoOfFin s a).1,
            (Set.powersetCard.orderIsoOfFin s a).2, rfl⟩⟩
      invFun := fun y ↦
        (Set.powersetCard.orderIsoOfFin s).symm
          ⟨σ⁻¹ y.1, by
            have hy : y.1 ∈ s.val.map σ.toEmbedding := y.2
            rcases Finset.mem_map.mp hy with ⟨x, hx, hxy⟩
            have hxeq : σ⁻¹ y.1 = x := by
              rw [← hxy]
              exact σ.symm_apply_apply x
            exact hxeq ▸ hx⟩
      left_inv := fun a ↦ by
        apply (Set.powersetCard.orderIsoOfFin s).injective
        apply Subtype.ext
        simp
      right_inv := fun y ↦ by
        apply Subtype.ext
        simp }
  let u₂ : Fin k ≃ s'.val := (Set.powersetCard.orderIsoOfFin s').toEquiv
  let τ : Equiv.Perm (Fin k) := u₁.trans u₂.symm
  refine ⟨Equiv.Perm.sign τ, ?_⟩
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, exteriorPowerOrthogonal_apply_ιMulti]
  have hcomp :
      (orthogonalAlgebraStd R K m (permOrthogonal R σ) ∘ ⇑b) ∘
          ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) =
        (⇑b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s')) ∘ τ := by
    funext a
    dsimp only [Function.comp_apply]
    rw [orthogonalAlgebraStd_permOrthogonal_basisFun]
    congr 1
    have hτ : u₂ (τ a) = u₁ a := u₂.apply_symm_apply (u₁ a)
    have hval : (Set.powersetCard.orderIsoOfFin s' (τ a)).1 =
        σ (Set.powersetCard.orderIsoOfFin s a).1 :=
      congrArg Subtype.val hτ
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact (congrArg σ (Finset.coe_orderIsoOfFin_apply s.1 s.2 a).symm).trans
      (hval.symm.trans (Finset.coe_orderIsoOfFin_apply s'.1 s'.2 (τ a)))
  rw [← Function.comp_assoc, hcomp, (_root_.exteriorPower.ιMulti K k).map_perm]

end BasisActions

/-! ### 3. Irreducibility and Mutual Inequivalence Away from Characteristic `2` -/

section IrreducibilityAndInequivalence

private theorem repr_exteriorPowerOrthogonal_orthogonalDiagonalReflection {R K : Type*}
    [CommRing R] [CommRing K] [Algebra R K] {m k : ℕ} (i : Fin m)
    (w : ⋀[K]^k (Fin m → K)) (s : Set.powersetCard (Fin m) k) :
    ((Pi.basisFun K (Fin m)).exteriorPower k).repr
        (exteriorPowerOrthogonal R K m k (TauCeti.orthogonalDiagonalReflection R i) w) s =
      (if i ∈ s.val then (-1 : K) else 1) *
        ((Pi.basisFun K (Fin m)).exteriorPower k).repr w s := by
  set b := (Pi.basisFun K (Fin m)).exteriorPower k
  change b.coord s
      (exteriorPowerOrthogonal R K m k (TauCeti.orthogonalDiagonalReflection R i) w) =
    (if i ∈ s.val then (-1 : K) else 1) * b.repr w s
  conv_lhs => rw [← b.sum_repr w]
  rw [map_sum, map_sum, Finset.sum_eq_single s]
  · rw [map_smul, exteriorPowerOrthogonal_orthogonalDiagonalReflection_basis, map_smul, map_smul,
      Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul,
      mul_one, mul_comm]
  · intro u _ hus
    rw [map_smul, exteriorPowerOrthogonal_orthogonalDiagonalReflection_basis, map_smul, map_smul,
      Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hus), smul_zero,
      smul_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

private theorem smul_basis_mem_of_support_subset {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] {m k : ℕ} (hchar : (2 : K) ≠ 0)
    (W : Subrepresentation (exteriorPowerOrthogonal R K m k))
    (s₀ : Set.powersetCard (Fin m) k) :
    ∀ (S : Finset (Set.powersetCard (Fin m) k)), s₀ ∉ S →
      ∀ w ∈ W.toSubmodule,
        (∀ s, s ≠ s₀ → s ∉ S → ((Pi.basisFun K (Fin m)).exteriorPower k).repr w s = 0) →
        ((Pi.basisFun K (Fin m)).exteriorPower k).repr w s₀ •
          (Pi.basisFun K (Fin m)).exteriorPower k s₀ ∈ W.toSubmodule := by
  classical
  let b := (Pi.basisFun K (Fin m)).exteriorPower k
  intro S
  induction S using Finset.induction with
  | empty =>
      intro _ w hw hsupp
      have hw_eq : w = b.repr w s₀ • b s₀ := by
        conv_lhs => rw [← b.sum_repr w]
        rw [Finset.sum_eq_single s₀]
        · intro s _ hs
          rw [hsupp s hs (Finset.notMem_empty s), zero_smul]
        · intro hs₀
          exact absurd (Finset.mem_univ s₀) hs₀
      exact hw_eq ▸ hw
  | @insert t S htS ih =>
      intro hs₀_ins w hw hsupp
      have hts₀ : t ≠ s₀ := fun h ↦ hs₀_ins (h ▸ Finset.mem_insert_self t S)
      have hs₀S : s₀ ∉ S := fun h ↦ hs₀_ins (Finset.mem_insert_of_mem h)
      obtain ⟨i, hit, his₀⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne t s₀).mp hts₀
      let r := TauCeti.orthogonalDiagonalReflection R i
      let w' := w + exteriorPowerOrthogonal R K m k r w
      have hw'_mem : w' ∈ W.toSubmodule :=
        W.toSubmodule.add_mem hw (W.apply_mem_toSubmodule r hw)
      have hw'_supp : ∀ s, s ≠ s₀ → s ∉ S → b.repr w' s = 0 := by
        intro s hss₀ hsS
        change b.repr (w + exteriorPowerOrthogonal R K m k r w) s = 0
        rw [map_add, Finsupp.add_apply, repr_exteriorPowerOrthogonal_orthogonalDiagonalReflection]
        by_cases hst : s = t
        · subst hst
          have hit' : i ∈ s.val := hit
          simp only [hit', ↓reduceIte, neg_one_mul]
          exact add_neg_cancel (b.repr w s)
        · have hs_ins : s ∉ insert t S := by
            simp [Finset.mem_insert, hst, hsS]
          have h0 : b.repr w s = 0 := hsupp s hss₀ hs_ins
          change b.repr w s + (if i ∈ s.val then (-1 : K) else 1) * b.repr w s = 0
          rw [h0, mul_zero, add_zero]
      have hw'_s₀ : b.repr w' s₀ = 2 * b.repr w s₀ := by
        have his₀' : i ∉ s₀.val := his₀
        change b.repr (w + exteriorPowerOrthogonal R K m k r w) s₀ = 2 * b.repr w s₀
        rw [map_add, Finsupp.add_apply, repr_exteriorPowerOrthogonal_orthogonalDiagonalReflection]
        simp only [his₀', ↓reduceIte, one_mul]
        exact (two_mul (b.repr w s₀)).symm
      have hmem2 : (2 * b.repr w s₀) • b s₀ ∈ W.toSubmodule :=
        hw'_s₀ ▸ ih hs₀S w' hw'_mem hw'_supp
      have hscale := W.toSubmodule.smul_mem (2 : K)⁻¹ hmem2
      rwa [smul_smul, inv_mul_cancel_left₀ hchar] at hscale

private theorem exteriorPowerOrthogonal_permOrthogonal_eq_basis {R K : Type*} [CommRing R]
    [CommRing K] [Algebra R K] {m k : ℕ} (s₀ s₁ : Set.powersetCard (Fin m) k) :
    ∃ σ : Equiv.Perm (Fin m),
      exteriorPowerOrthogonal R K m k (permOrthogonal R σ)
          ((Pi.basisFun K (Fin m)).exteriorPower k s₀) =
        (Pi.basisFun K (Fin m)).exteriorPower k s₁ := by
  let f₀ := Set.powersetCard.ofFinEmbEquiv.symm s₀
  let f₁ := Set.powersetCard.ofFinEmbEquiv.symm s₁
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f₀ f₁ f₀.injective f₁.injective
  refine ⟨σ, ?_⟩
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, exteriorPowerOrthogonal_apply_ιMulti]
  congr 1
  funext a
  dsimp only [Function.comp_apply]
  rw [orthogonalAlgebraStd_permOrthogonal_basisFun]
  exact congrArg (Pi.basisFun K (Fin m)) (hσ a)

/-- Over a field `K` of characteristic different from `2` that is an `R`-algebra, the `k`-th
exterior-power representation `Representation.exteriorPowerOrthogonal R K m k` of
`Matrix.orthogonalGroup (Fin m) R` is irreducible for every `k ≤ m`
(Goodman--Wallach, Corollary 5.5.6). -/
theorem isIrreducible_exteriorPowerOrthogonal {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {m k : ℕ} (hk : k ≤ m) (hchar : (2 : K) ≠ 0) :
    IsIrreducible (exteriorPowerOrthogonal R K m k) := by
  classical
  let b := (Pi.basisFun K (Fin m)).exteriorPower k
  have hne : Nonempty (Set.powersetCard (Fin m) k) :=
    (Set.powersetCard.nonempty_iff (α := Fin m) (n := k)).mpr (by simpa using hk)
  have : Nontrivial (Subrepresentation (exteriorPowerOrthogonal R K m k)) := by
    obtain ⟨s₀⟩ := hne
    refine ⟨⟨⊥, ⊤, fun hbt ↦ ?_⟩⟩
    have hmem : b s₀ ∈ (⊤ : Subrepresentation (exteriorPowerOrthogonal R K m k)).toSubmodule :=
      Submodule.mem_top
    rw [← hbt] at hmem
    change b s₀ ∈ (⊥ : Submodule K (⋀[K]^k (Fin m → K))) at hmem
    rw [Submodule.mem_bot] at hmem
    exact b.ne_zero s₀ hmem
  refine ⟨fun W ↦ Classical.or_iff_not_imp_left.mpr fun hWbot ↦ ?_⟩
  have hWsub : W.toSubmodule ≠ ⊥ := fun h ↦
    hWbot (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W.toSubmodule).mp hWsub
  have hrepr : b.repr v ≠ 0 := fun h ↦ hv0 (b.repr.injective (by simp [h]))
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, b.repr v s₀ ≠ 0 := by
    by_contra! hall
    exact hrepr (Finsupp.ext hall)
  have hsmul_mem : b.repr v s₀ • b s₀ ∈ W.toSubmodule :=
    smul_basis_mem_of_support_subset hchar W s₀ (Finset.univ.erase s₀)
      (Finset.notMem_erase s₀ Finset.univ) v hvW fun s hss₀ hs_er ↦
        False.elim (hs_er (Finset.mem_erase.mpr ⟨hss₀, Finset.mem_univ s⟩))
  have hbs₀ : b s₀ ∈ W.toSubmodule := by
    have h := W.toSubmodule.smul_mem (b.repr v s₀)⁻¹ hsmul_mem
    rwa [inv_smul_smul₀ hs₀] at h
  have hall_basis : Set.range b ⊆ W.toSubmodule := by
    rintro _ ⟨s₁, rfl⟩
    obtain ⟨σ, hσ⟩ := exteriorPowerOrthogonal_permOrthogonal_eq_basis (R := R) (K := K) s₀ s₁
    rw [← hσ]
    exact W.apply_mem_toSubmodule (permOrthogonal R σ) hbs₀
  apply Subrepresentation.toSubmodule_injective
  change W.toSubmodule = ⊤
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  exact hall_basis

/-- Over a field `K` with `(2 : K) ≠ 0`, every `O(m, R)`-intertwining map between distinct
exterior powers `⋀[K]^k₁ (Fin m → K)` and `⋀[K]^k₂ (Fin m → K)` (`k₁ ≠ k₂`) is zero. -/
theorem intertwiningMap_exteriorPowerOrthogonal_eq_zero {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] {m k₁ k₂ : ℕ} (hchar : (2 : K) ≠ 0) (hk : k₁ ≠ k₂)
    (f : IntertwiningMap (exteriorPowerOrthogonal R K m k₁)
      (exteriorPowerOrthogonal R K m k₂)) :
    f = 0 := by
  let b₁ := (Pi.basisFun K (Fin m)).exteriorPower k₁
  let b₂ := (Pi.basisFun K (Fin m)).exteriorPower k₂
  apply IntertwiningMap.ext
  refine b₁.ext fun s₁ ↦ ?_
  rw [IntertwiningMap.zero_toLinearMap, LinearMap.zero_apply]
  apply b₂.repr.injective
  rw [map_zero]
  ext s₂
  rw [Finsupp.zero_apply, IntertwiningMap.toLinearMap_apply]
  have hval_ne : s₁.val ≠ s₂.val := fun h ↦ hk (by rw [← s₁.prop, h, s₂.prop])
  obtain ⟨i, hi⟩ : ∃ i : Fin m, ¬(i ∈ s₁.val ↔ i ∈ s₂.val) := by
    by_contra! hall
    exact hval_ne (Finset.ext hall)
  let r := TauCeti.orthogonalDiagonalReflection R i
  have hinter : f (exteriorPowerOrthogonal R K m k₁ r (b₁ s₁)) =
      exteriorPowerOrthogonal R K m k₂ r (f (b₁ s₁)) :=
    congr($(f.isIntertwining' r) (b₁ s₁))
  have heq := congrArg (fun x ↦ b₂.repr x s₂) hinter
  rw [exteriorPowerOrthogonal_orthogonalDiagonalReflection_basis, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul,
    repr_exteriorPowerOrthogonal_orthogonalDiagonalReflection] at heq
  set c : K := b₂.repr (f (b₁ s₁)) s₂
  change (if i ∈ s₁.val then (-1 : K) else 1) * c =
    (if i ∈ s₂.val then (-1 : K) else 1) * c at heq
  by_cases h1 : i ∈ s₁.val <;> by_cases h2 : i ∈ s₂.val
  · exact False.elim (hi (iff_of_true h1 h2))
  · simp only [h1, h2, ↓reduceIte, one_mul, neg_one_mul] at heq
    have h2c : (2 : K) * c = 0 :=
      (two_mul c).trans ((congrArg (· + c) heq.symm).trans (neg_add_cancel c))
    exact (mul_eq_zero.mp h2c).resolve_left hchar
  · simp only [h1, h2, ↓reduceIte, one_mul, neg_one_mul] at heq
    have h2c : (2 : K) * c = 0 :=
      (two_mul c).trans ((congrArg (· + c) heq).trans (neg_add_cancel c))
    exact (mul_eq_zero.mp h2c).resolve_left hchar
  · exact False.elim (hi (iff_of_false h1 h2))

/-- Over a field `K` with `(2 : K) ≠ 0`, the space of `O(m, R)`-intertwining maps between distinct
exterior powers `k₁ ≠ k₂` is a subsingleton. -/
theorem subsingleton_intertwiningMap_exteriorPowerOrthogonal {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] {m k₁ k₂ : ℕ} (hchar : (2 : K) ≠ 0) (hk : k₁ ≠ k₂) :
    Subsingleton (IntertwiningMap (exteriorPowerOrthogonal R K m k₁)
      (exteriorPowerOrthogonal R K m k₂)) :=
  ⟨fun f g ↦ by
    rw [intertwiningMap_exteriorPowerOrthogonal_eq_zero hchar hk f,
      intertwiningMap_exteriorPowerOrthogonal_eq_zero hchar hk g]⟩

/-- Over a field `K` with `(2 : K) ≠ 0`, distinct exterior powers `k₁ ≠ k₂` of `O(m, R)` are
non-isomorphic whenever at least one of `k₁` or `k₂` is at most `m`
(Goodman--Wallach, Corollary 5.5.6). -/
theorem isEmpty_equiv_exteriorPowerOrthogonal {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {m k₁ k₂ : ℕ} (hchar : (2 : K) ≠ 0) (hk : k₁ ≠ k₂) (hm : k₁ ≤ m ∨ k₂ ≤ m) :
    IsEmpty ((exteriorPowerOrthogonal R K m k₁).Equiv (exteriorPowerOrthogonal R K m k₂)) := by
  refine ⟨fun e ↦ ?_⟩
  rcases hm with hm₁ | hm₂
  · obtain ⟨s₁⟩ : Nonempty (Set.powersetCard (Fin m) k₁) :=
      (Set.powersetCard.nonempty_iff (α := Fin m) (n := k₁)).mpr (by simpa using hm₁)
    let b₁ := (Pi.basisFun K (Fin m)).exteriorPower k₁
    have hzero := intertwiningMap_exteriorPowerOrthogonal_eq_zero hchar hk e.toIntertwiningMap
    have heval : e (b₁ s₁) = 0 := by
      rw [← Equiv.coe_toIntertwiningMap, hzero, IntertwiningMap.coe_zero, Pi.zero_apply]
    exact b₁.ne_zero s₁ (e.injective (heval.trans (map_zero e).symm))
  · obtain ⟨s₂⟩ : Nonempty (Set.powersetCard (Fin m) k₂) :=
      (Set.powersetCard.nonempty_iff (α := Fin m) (n := k₂)).mpr (by simpa using hm₂)
    let b₂ := (Pi.basisFun K (Fin m)).exteriorPower k₂
    have hzero :=
      intertwiningMap_exteriorPowerOrthogonal_eq_zero hchar hk.symm e.symm.toIntertwiningMap
    have heval : e.symm (b₂ s₂) = 0 := by
      rw [← Equiv.coe_toIntertwiningMap, hzero, IntertwiningMap.coe_zero, Pi.zero_apply]
    exact b₂.ne_zero s₂ (e.symm.injective (heval.trans (map_zero e.symm).symm))

end IrreducibilityAndInequivalence

/-! ### 4. Sharpness of Degree Bounds, Characteristic, and Full Orthogonal Group -/

section Sharpness

private theorem subsingleton_exteriorPower_of_lt (K : Type*) [CommRing K] {m k : ℕ} (h : m < k) :
    Subsingleton (⋀[K]^k (Fin m → K)) := by
  let b := (Pi.basisFun K (Fin m)).exteriorPower k
  have hempty : IsEmpty (Set.powersetCard (Fin m) k) :=
    ⟨fun s ↦ Nat.not_le_of_gt h (by simpa [s.prop] using Finset.card_le_univ s.val)⟩
  refine ⟨fun x y ↦ ?_⟩
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp

/-- For `m < k`, the exterior power `⋀[K]^k (Fin m → K)` is the zero module and hence
`Representation.exteriorPowerOrthogonal R K m k` is not irreducible. -/
theorem not_isIrreducible_exteriorPowerOrthogonal_of_lt {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] {m k : ℕ} (h : m < k) :
    ¬ IsIrreducible (exteriorPowerOrthogonal R K m k) := by
  intro hirr
  have hsub : Subsingleton (⋀[K]^k (Fin m → K)) := subsingleton_exteriorPower_of_lt K h
  apply hirr.bot_ne_top
  apply Subrepresentation.toSubmodule_injective
  ext x
  simp [Subsingleton.elim x 0]

/-- Over a field `K` with `(2 : K) ≠ 0`, `Representation.exteriorPowerOrthogonal R K m k`
is irreducible if and only if `k ≤ m`. -/
theorem isIrreducible_exteriorPowerOrthogonal_iff {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] {m k : ℕ} (hchar : (2 : K) ≠ 0) :
    IsIrreducible (exteriorPowerOrthogonal R K m k) ↔ k ≤ m :=
  ⟨fun hirr ↦ le_of_not_gt fun hlt ↦ not_isIrreducible_exteriorPowerOrthogonal_of_lt hlt hirr,
    fun hle ↦ isIrreducible_exteriorPowerOrthogonal hle hchar⟩

/-- For `m < k₁` and `m < k₂`, both exterior powers vanish, so
`Representation.exteriorPowerOrthogonal R K m k₁` and
`Representation.exteriorPowerOrthogonal R K m k₂` are equivariantly isomorphic (showing the
necessity of `k₁ ≤ m ∨ k₂ ≤ m` in
`Representation.isEmpty_equiv_exteriorPowerOrthogonal`). -/
theorem nonempty_equiv_exteriorPowerOrthogonal_of_lt {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {m k₁ k₂ : ℕ} (h₁ : m < k₁) (h₂ : m < k₂) :
    Nonempty ((exteriorPowerOrthogonal R K m k₁).Equiv
      (exteriorPowerOrthogonal R K m k₂)) := by
  have : Subsingleton (⋀[K]^k₁ (Fin m → K)) := subsingleton_exteriorPower_of_lt K h₁
  have : Subsingleton (⋀[K]^k₂ (Fin m → K)) := subsingleton_exteriorPower_of_lt K h₂
  refine ⟨Equiv.mk
    { toFun := 0
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _
      invFun := 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
    fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩

private theorem zmod_two_mul_self : ∀ x : ZMod 2, x * x = x := by
  decide

private theorem not_isIrreducible_of_invariant_line {K G V : Type*} [Field K] [Monoid G]
    [AddCommGroup V] [Module K V] {ρ : Representation K G V} {v₀ w₁ : V} (hv₀ : v₀ ≠ 0)
    (hw₁ : w₁ ∉ Submodule.span K ({v₀} : Set V))
    (heig : ∀ g : G, ∃ μ : K, ρ g v₀ = μ • v₀) :
    ¬ IsIrreducible ρ := by
  intro hirr
  let W : Subrepresentation ρ :=
    { toSubmodule := Submodule.span K {v₀}
      apply_mem_toSubmodule := fun g x hx ↦ by
        rw [Submodule.mem_span_singleton] at hx ⊢
        rcases hx with ⟨c, rfl⟩
        obtain ⟨μ, hμ⟩ := heig g
        exact ⟨c * μ, by rw [map_smul, hμ, smul_smul]⟩ }
  rcases hirr.eq_bot_or_eq_top W with hbot | htop
  · have hv₀_mem : v₀ ∈ W.toSubmodule := Submodule.subset_span (Set.mem_singleton v₀)
    rw [hbot] at hv₀_mem
    change v₀ ∈ (⊥ : Submodule K V) at hv₀_mem
    exact hv₀ ((Submodule.mem_bot K).mp hv₀_mem)
  · have hw₁_mem : w₁ ∈ W.toSubmodule := by
      rw [htop]
      exact Submodule.mem_top
    exact hw₁ hw₁_mem

/-- Sharpness of `(2 : K) ≠ 0`: in characteristic `2`, the degree-`1` exterior power
`Representation.exteriorPowerOrthogonal (ZMod 2) (ZMod 2) 2 1` is not irreducible because
the all-ones vector `(1, 1)` spans a proper nonzero `O(2, ZMod 2)`-invariant line. -/
theorem not_isIrreducible_exteriorPowerOrthogonal_zmod_two :
    ¬ IsIrreducible (exteriorPowerOrthogonal (ZMod 2) (ZMod 2) 2 1) := by
  let e₀ : ⋀[ZMod 2]^1 (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    _root_.exteriorPower.oneEquiv (ZMod 2) (Fin 2 → ZMod 2)
  let v₀ : Fin 2 → ZMod 2 := fun _ ↦ 1
  let w₀ : ⋀[ZMod 2]^1 (Fin 2 → ZMod 2) := e₀.symm v₀
  have hv₀_ne : w₀ ≠ 0 := by
    intro hw₀
    have hv₀_zero : v₀ = 0 := by
      calc
        v₀ = e₀ w₀ := (e₀.apply_symm_apply v₀).symm
        _ = e₀ 0 := by rw [hw₀]
        _ = 0 := map_zero e₀
    exact one_ne_zero (congrFun hv₀_zero 0)
  have hw₁_not_mem : e₀.symm (Pi.single 0 1) ∉ Submodule.span (ZMod 2) ({w₀} : Set _) := by
    intro hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc' : c • v₀ = Pi.single 0 1 := by
      have h := congrArg e₀ hc
      simpa [w₀, map_smul] using h
    have hc0 : c = 1 := by simpa [v₀] using congrFun hc' 0
    have hc1 : c = 0 := by simpa [v₀] using congrFun hc' 1
    exact one_ne_zero (hc0.symm.trans hc1)
  have hfix_v₀ : ∀ g : Matrix.orthogonalGroup (Fin 2) (ZMod 2),
      orthogonalAlgebraStd (ZMod 2) (ZMod 2) 2 g v₀ = v₀ := by
    intro g
    have horth : (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *
        (g : Matrix (Fin 2) (Fin 2) (ZMod 2))ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin 2) (ZMod 2)).mp g.2
    ext i
    have hii := congrFun (congrFun horth i) i
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply,
      zmod_two_mul_self, zmod_two_mul_self, Matrix.one_apply_eq] at hii
    rw [orthogonalAlgebraStd_apply_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simpa [v₀] using hii
  refine not_isIrreducible_of_invariant_line hv₀_ne hw₁_not_mem fun g ↦ ⟨1, ?_⟩
  rw [one_smul]
  apply e₀.injective
  have hnat := congrArg (fun f ↦ f w₀) (_root_.exteriorPower.oneEquiv_naturality
    (Matrix.mulVecLin ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)).map
      (algebraMap (ZMod 2) (ZMod 2)))))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e₀, w₀,
    LinearEquiv.apply_symm_apply] at hnat
  rw [exteriorPowerOrthogonal_apply, hnat, ← orthogonalAlgebraStd_apply, hfix_v₀ g]
  exact (e₀.apply_symm_apply v₀).symm

/-- Restricted to `Matrix.specialOrthogonalGroup (Fin m) R`, the top exterior power
`Representation.exteriorPowerSpecialOrthogonal R K m m` is equivariantly isomorphic to the
trivial representation on `K`, because every `g ∈ SO(m, R)` acts on `⋀[K]^m (Fin m → K)` by
`det g = 1`. -/
noncomputable def exteriorPowerSpecialOrthogonalTopEquiv (R K : Type*) [CommRing R] [CommRing K]
    [Algebra R K] (m : ℕ) :
    (exteriorPowerSpecialOrthogonal R K m m).Equiv
      (Representation.trivial K (Matrix.specialOrthogonalGroup (Fin m) R) K) :=
  Equiv.mk (Pi.basisFun K (Fin m)).exteriorPowerTopEquiv fun g ↦ by
    have hdetR : (g : Matrix (Fin m) (Fin m) R).det = 1 :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2
    have hdetK : ((g : Matrix (Fin m) (Fin m) R).map (algebraMap R K)).det = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdetR, map_one]
    have hlin : LinearMap.det
        (Matrix.mulVecLin ((g : Matrix (Fin m) (Fin m) R).map (algebraMap R K))) = 1 := by
      rw [← Matrix.toLin'_apply', LinearMap.det_toLin', hdetK]
    rw [exteriorPowerSpecialOrthogonal_apply,
      (Pi.basisFun K (Fin m)).map_exteriorPower_top_eq_det_smul, hlin, one_smul]
    ext x
    simp

/-- The underlying linear equivalence of
`Representation.exteriorPowerSpecialOrthogonalTopEquiv` is
`(Pi.basisFun K (Fin m)).exteriorPowerTopEquiv`. -/
@[simp]
theorem exteriorPowerSpecialOrthogonalTopEquiv_toLinearEquiv (R K : Type*) [CommRing R]
    [CommRing K] [Algebra R K] (m : ℕ) :
    (exteriorPowerSpecialOrthogonalTopEquiv R K m).toLinearEquiv =
      (Pi.basisFun K (Fin m)).exteriorPowerTopEquiv :=
  (rfl)

/-- Restricted to `SO(m, R)`, the degree-`0` and degree-`m` exterior powers are always
equivariantly isomorphic (contrasting with
`Representation.isEmpty_equiv_exteriorPowerOrthogonal` on `O(m, R)` for `m ≥ 1`). -/
theorem nonempty_equiv_exteriorPowerSpecialOrthogonal_zero_top (R K : Type*) [CommRing R]
    [CommRing K] [Algebra R K] (m : ℕ) :
    Nonempty ((exteriorPowerSpecialOrthogonal R K m 0).Equiv
      (exteriorPowerSpecialOrthogonal R K m m)) := by
  let e₀ : (exteriorPowerSpecialOrthogonal R K m 0).Equiv
      (Representation.trivial K (Matrix.specialOrthogonalGroup (Fin m) R) K) :=
    Equiv.mk (_root_.exteriorPower.zeroEquiv K (Fin m → K)) fun g ↦ by
      ext
      simp
  exact ⟨e₀.trans (exteriorPowerSpecialOrthogonalTopEquiv R K m).symm⟩

/-- Over `R = ℝ` and `K = ℂ`, all exterior powers `⋀[ℂ]^k (Fin m → ℂ)` (`k ≤ m`) of the real
orthogonal group `O(m, ℝ)` are irreducible. -/
theorem isIrreducible_exteriorPowerOrthogonal_real_complex {m k : ℕ} (hk : k ≤ m) :
    IsIrreducible (exteriorPowerOrthogonal ℝ ℂ m k) :=
  isIrreducible_exteriorPowerOrthogonal hk two_ne_zero

/-- Sharpness of restricting from `O(m, ℝ)` to `SO(m, ℝ)`: for `m = 2` and `k = 1`, the
representation `Representation.exteriorPowerSpecialOrthogonal ℝ ℂ 2 1` of `SO(2, ℝ)` on
`⋀[ℂ]^1 (Fin 2 → ℂ)` is not irreducible, because `(1, i)` spans a proper nonzero
`SO(2, ℝ)`-invariant complex line. -/
theorem not_isIrreducible_exteriorPowerSpecialOrthogonal_real_complex :
    ¬ IsIrreducible (exteriorPowerSpecialOrthogonal ℝ ℂ 2 1) := by
  let e₀ : ⋀[ℂ]^1 (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    _root_.exteriorPower.oneEquiv ℂ (Fin 2 → ℂ)
  let v₀ : Fin 2 → ℂ := ![1, Complex.I]
  let w₀ : ⋀[ℂ]^1 (Fin 2 → ℂ) := e₀.symm v₀
  have hw₀_ne : w₀ ≠ 0 := by
    intro hw₀
    have hv₀_zero : v₀ = 0 := by
      calc
        v₀ = e₀ w₀ := (e₀.apply_symm_apply v₀).symm
        _ = e₀ 0 := by rw [hw₀]
        _ = 0 := map_zero e₀
    have h10 : (1 : ℂ) = 0 := by simpa [v₀] using congrFun hv₀_zero 0
    exact one_ne_zero h10
  have hw₁_not_mem : e₀.symm ![1, 0] ∉ Submodule.span ℂ ({w₀} : Set _) := by
    intro hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc' : c • v₀ = ![1, 0] := by
      have h := congrArg e₀ hc
      simpa [w₀, map_smul] using h
    have hc0 : c = 1 := by simpa [v₀] using congrFun hc' 0
    have hc1 : c * Complex.I = 0 := by simpa [v₀] using congrFun hc' 1
    rw [hc0, one_mul] at hc1
    exact Complex.I_ne_zero hc1
  refine not_isIrreducible_of_invariant_line hw₀_ne hw₁_not_mem fun g ↦ ?_
  let A : Matrix (Fin 2) (Fin 2) ℝ := g.1
  obtain ⟨horth, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp g.2
  have hAA : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp horth
  have h00 : A 0 0 * A 0 0 + A 0 1 * A 0 1 = 1 := by
    have h := congrFun (congrFun hAA 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h11 : A 1 0 * A 1 0 + A 1 1 * A 1 1 = 1 := by
    have h := congrFun (congrFun hAA 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hdet2 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rwa [Matrix.det_fin_two] at hdet
  have hsum_sq : (A 1 0 + A 0 1) ^ 2 + (A 1 1 - A 0 0) ^ 2 = 0 := by
    nlinarith
  have hc : A 1 0 = -A 0 1 := by
    nlinarith [hsum_sq, sq_nonneg (A 1 0 + A 0 1), sq_nonneg (A 1 1 - A 0 0)]
  have hd : A 1 1 = A 0 0 := by
    nlinarith [hsum_sq, sq_nonneg (A 1 0 + A 0 1), sq_nonneg (A 1 1 - A 0 0)]
  refine ⟨algebraMap ℝ ℂ (A 0 0) + algebraMap ℝ ℂ (A 0 1) * Complex.I, ?_⟩
  apply e₀.injective
  have hnat := congrArg (fun f ↦ f w₀) (_root_.exteriorPower.oneEquiv_naturality
    (Matrix.mulVecLin (A.map (algebraMap ℝ ℂ))))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e₀, w₀,
    LinearEquiv.apply_symm_apply] at hnat
  rw [exteriorPowerSpecialOrthogonal_apply, hnat, map_smul, e₀.apply_symm_apply]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v₀, A]
  · simp only [Fin.mk_one, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      smul_eq_mul, hc, hd]
    calc
      algebraMap ℝ ℂ (-A 0 1) * 1 + algebraMap ℝ ℂ (A 0 0) * Complex.I =
          algebraMap ℝ ℂ (A 0 0) * Complex.I +
            algebraMap ℝ ℂ (A 0 1) * (Complex.I * Complex.I) := by
        rw [map_neg, Complex.I_mul_I]
        ring
      _ = (algebraMap ℝ ℂ (A 0 0) + algebraMap ℝ ℂ (A 0 1) * Complex.I) * Complex.I := by
        ring

end Sharpness

end Representation
