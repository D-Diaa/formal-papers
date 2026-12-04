module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Basis.LatticeOfMatrix
public import TauCeti.LinearAlgebra.Basis.Semilinear

import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Matrix Column Lattices, Semilinear Basis Transport, and Coordinate-Sum Hyperplane Splittings

This module develops the algebraic and determinantal calculus of column submodules cut out by
matrices in a finite basis (`Module.Basis.latticeOfMatrix`), functorial and invertible
coordinate-wise semilinear transport across ring homomorphisms (`Module.Basis.semilinearMap` and
`Module.Basis.semilinearEquiv`), and the explicit difference basis and direct-sum complement of the
coordinate-sum hyperplane `LinearMap.ker b.sumCoords` of a basis.

## Main declarations

* `Module.Basis.semilinearEquiv`: the coordinate-wise `σ`-semilinear isomorphism `M ≃ₛₗ[σ] M'`
  carrying a basis `b : Basis ι R M` onto `b' : Basis ι S M'` along mutually inverse ring
  homomorphisms `σ : R →+* S` and `σ' : S →+* R`.
* `Module.Basis.semilinearEquiv_def`, `Module.Basis.coe_semilinearEquiv`,
  `Module.Basis.semilinearEquiv_apply`, `Module.Basis.semilinearEquiv_symm`,
  `Module.Basis.semilinearEquiv_apply_self`, `Module.Basis.repr_semilinearEquiv_apply`,
  `Module.Basis.mapₛₗ_semilinearEquiv`: definitional, evaluation, symmetry, coordinate, and
  basis-image properties of `Module.Basis.semilinearEquiv`.
* `Module.Basis.kerSumCoordsBasis`: the `{i : ι // i ≠ i₀}`-indexed `R`-basis
  `j ↦ b j.1 - b i₀` of `LinearMap.ker b.sumCoords` over any ring `R`.
* `Module.Basis.kerSumCoordsBasis_def`, `Module.Basis.coe_kerSumCoordsBasis_apply`,
  `Module.Basis.kerSumCoordsBasis_repr_apply`,
  `Module.Basis.isCompl_ker_sumCoords_span_singleton`: explicit basis vectors, coordinate formula,
  and complementary direct-sum splitting `LinearMap.ker b.sumCoords ⊕ (R ∙ b i₀) = ⊤`.
* `Module.Basis.latticeOfMatrix_zero`, `Module.Basis.latticeOfMatrix_mul_le`,
  `Module.Basis.latticeOfMatrix_eq_top_iff`: zero-matrix vanishing, right-multiplication
  containment, and surjectivity characterization of full column lattices.
* `Module.Basis.latticeOfMatrix_fromCols`, `Module.Basis.latticeOfMatrix_diagonal`,
  `Module.Basis.latticeOfMatrix_scalar`, `Module.Basis.latticeOfMatrix_toMatrix`,
  `Module.Basis.latticeOfMatrix_toMatrix_mul`: horizontal block-column joins, diagonal and scalar
  column lattices, family coordinate spans, and change-of-basis invariance.
* `Module.Basis.latticeOfMatrix_mul_of_isUnit_det`,
  `Module.Basis.latticeOfMatrix_mul_coe_units`,
  `Module.Basis.latticeOfMatrix_eq_top_iff_isUnit_det`,
  `Module.Basis.latticeOfMatrix_unimodular_fin_two_int_eq_top`,
  `Module.Basis.latticeOfMatrix_diag_two_one_fin_two_int_ne_top`: unimodular right-multiplication
  invariance, determinantal criterion for full column lattices over commutative rings, and concrete
  `2 × 2` integer examples on `ℤ²`.
* `Module.Basis.semilinearMap_id`, `Module.Basis.semilinearMap_comp`,
  `Module.Basis.semilinearMap_apply_semilinearMap`,
  `Module.Basis.span_semilinearMap_image_latticeOfMatrix`,
  `Module.Basis.map_semilinearMap_latticeOfMatrix`,
  `Module.Basis.map_semilinearMap_latticeOfMatrix_of_surjective`: identity and composition laws for
  `Module.Basis.semilinearMap` and semilinear transport of matrix column lattices.
-/

@[expose] public section

open Matrix
open scoped Pointwise

namespace Module.Basis

/-! ### Functoriality of coordinate-wise semilinear maps and equivalences -/

section SemilinearMap

variable {ι R S T M M' M'' : Type*} [Semiring R] [Semiring S] [Semiring T]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M'] [AddCommMonoid M''] [Module T M'']

/-- Coordinate-wise transport along the identity ring homomorphism from a basis `b` to itself is
the identity linear map on `M`. -/
@[simp, grind =]
theorem semilinearMap_id (b : Basis ι R M) :
    b.semilinearMap (RingHom.id R) b = LinearMap.id :=
  b.ext fun i ↦ by simp

/-- Bundled composition of coordinate-wise semilinear maps across a composition triple
`[RingHomCompTriple σ τ ρ]` of ring homomorphisms. -/
@[simp, grind =]
theorem semilinearMap_comp {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ]
    (b : Basis ι R M) (b' : Basis ι S M') (b'' : Basis ι T M'') :
    (b'.semilinearMap τ b'').comp (b.semilinearMap σ b') = b.semilinearMap ρ b'' :=
  b.ext fun i ↦ by simp

/-- Pointwise functoriality of coordinate-wise semilinear maps across arbitrary composable ring
homomorphisms `σ : R →+* S` and `τ : S →+* T`, without requiring a `RingHomCompTriple` instance. -/
@[simp, grind =]
theorem semilinearMap_apply_semilinearMap (σ : R →+* S) (τ : S →+* T)
    (b : Basis ι R M) (b' : Basis ι S M') (b'' : Basis ι T M'') (x : M) :
    b'.semilinearMap τ b'' (b.semilinearMap σ b' x) = b.semilinearMap (τ.comp σ) b'' x := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  exact LinearMap.congr_fun (b.semilinearMap_comp b' b'') x

end SemilinearMap

section SemilinearEquiv

variable {ι R S M M' : Type*} [Semiring R] [Semiring S]
  (σ : R →+* S) {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']
  (b : Basis ι R M) (b' : Basis ι S M')

/-- The coordinate-wise `σ`-semilinear isomorphism `M ≃ₛₗ[σ] M'` sending each basis vector `b i`
to `b' i` when `σ : R →+* S` and `σ' : S →+* R` are mutually inverse ring homomorphisms. -/
noncomputable def semilinearEquiv : M ≃ₛₗ[σ] M' :=
  LinearEquiv.ofLinearMap (b.semilinearMap σ b') (b'.semilinearMap σ' b)
    (b'.ext fun i ↦ by simp) (b.ext fun i ↦ by simp)

/-- Definitional equation for `Module.Basis.semilinearEquiv` in terms of mutually inverse
`Module.Basis.semilinearMap`s. -/
theorem semilinearEquiv_def :
    b.semilinearEquiv σ b' =
      LinearEquiv.ofLinearMap (b.semilinearMap σ b') (b'.semilinearMap σ' b)
        (b'.ext fun i ↦ by simp) (b.ext fun i ↦ by simp) :=
  rfl

/-- Coercing `b.semilinearEquiv σ b'` to a `σ`-semilinear map recovers `b.semilinearMap σ b'`. -/
@[simp, grind =]
theorem coe_semilinearEquiv :
    (b.semilinearEquiv σ b' : M →ₛₗ[σ] M') = b.semilinearMap σ b' :=
  rfl

/-- Evaluating `b.semilinearEquiv σ b'` at `x` agrees with `b.semilinearMap σ b' x`. -/
theorem semilinearEquiv_apply (x : M) :
    b.semilinearEquiv σ b' x = b.semilinearMap σ b' x :=
  rfl

/-- The inverse of `b.semilinearEquiv σ b'` is `b'.semilinearEquiv σ' b`. -/
@[simp, grind =]
theorem semilinearEquiv_symm :
    (b.semilinearEquiv σ b').symm = b'.semilinearEquiv σ' b :=
  rfl

/-- `b.semilinearEquiv σ b'` sends the `i`-th basis vector `b i` to `b' i`. -/
@[simp, grind =]
theorem semilinearEquiv_apply_self (i : ι) :
    b.semilinearEquiv σ b' (b i) = b' i :=
  b.semilinearMap_apply_self σ b' i

/-- The `b'`-coordinates of `b.semilinearEquiv σ b' x` are obtained by applying `σ` to the
`b`-coordinates of `x`. -/
@[simp, grind =]
theorem repr_semilinearEquiv_apply (x : M) (i : ι) :
    b'.repr (b.semilinearEquiv σ b' x) i = σ (b.repr x i) :=
  b.repr_semilinearMap_apply σ b' x i

/-- Pushing `b` forward along `b.semilinearEquiv σ b'` via `Module.Basis.mapₛₗ` yields `b'`. -/
@[simp, grind =]
theorem mapₛₗ_semilinearEquiv :
    b.mapₛₗ (b.semilinearEquiv σ b') = b' := by
  ext i
  simp

end SemilinearEquiv

/-! ### Algebraic and determinantal calculus of matrix column lattices -/

section LatticeOfMatrixSemiring

variable {A M ι κ κ₁ κ₂ μ : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]
  [Fintype ι] [Fintype κ] [Fintype κ₁] [Fintype κ₂] [Fintype μ]
  (ω ω' : Basis ι A M)

/-- The column lattice of the zero matrix in the basis `ω` is the trivial submodule `⊥`. -/
@[simp, grind =]
theorem latticeOfMatrix_zero : ω.latticeOfMatrix (0 : Matrix ι κ A) = ⊥ :=
  ω.latticeOfMatrix_eq_bot_iff.mpr rfl

/-- Right-multiplying a matrix `H` by any matrix `P` produces a sublattice of
`ω.latticeOfMatrix H`. -/
theorem latticeOfMatrix_mul_le (H : Matrix ι κ A) (P : Matrix κ μ A) :
    ω.latticeOfMatrix (H * P) ≤ ω.latticeOfMatrix H := by
  intro x hx
  rw [mem_latticeOfMatrix] at hx ⊢
  obtain ⟨c, hc⟩ := hx
  exact ⟨P *ᵥ c, by rwa [mulVec_mulVec]⟩

/-- The column lattice of `H` in the basis `ω` equals the whole module `⊤` if and only if the
column-multiplication linear map `H.mulVecLin : (κ → A) →ₗ[A] (ι → A)` is surjective. -/
theorem latticeOfMatrix_eq_top_iff (H : Matrix ι κ A) :
    ω.latticeOfMatrix H = ⊤ ↔ Function.Surjective H.mulVecLin := by
  rw [latticeOfMatrix_eq_iff, Submodule.map_top, LinearEquiv.range, LinearMap.range_eq_top]

/-- The column lattice of the horizontal block concatenation `Matrix.fromCols H₁ H₂` is the
supremum of the column lattices of `H₁` and `H₂`. -/
@[simp, grind =]
theorem latticeOfMatrix_fromCols (H₁ : Matrix ι κ₁ A) (H₂ : Matrix ι κ₂ A) :
    ω.latticeOfMatrix (Matrix.fromCols H₁ H₂) =
      ω.latticeOfMatrix H₁ ⊔ ω.latticeOfMatrix H₂ := by
  rw [latticeOfMatrix_eq_span, latticeOfMatrix_eq_span, latticeOfMatrix_eq_span,
    ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_union, Sum.exists, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr]

/-- The column lattice of a diagonal matrix `Matrix.diagonal d` in `ω` is the supremum of the
cyclic submodules generated by the scaled basis vectors `d i • ω i`. -/
theorem latticeOfMatrix_diagonal [DecidableEq ι] (d : ι → A) :
    ω.latticeOfMatrix (Matrix.diagonal d) = ⨆ i, Submodule.span A {d i • ω i} := by
  rw [latticeOfMatrix_eq_span, Submodule.span_range_eq_iSup]
  refine iSup_congr fun j ↦ ?_
  congr 2
  simp [Matrix.diagonal_apply]

/-- The column lattice of the scalar matrix `Matrix.scalar ι a` (`a • 1`) in `ω` is the pointwise
scaled module `a • (⊤ : Submodule A M)`. -/
theorem latticeOfMatrix_scalar [DecidableEq ι] (a : A) :
    ω.latticeOfMatrix (Matrix.scalar ι a) = a • (⊤ : Submodule A M) := by
  change ω.latticeOfMatrix (Matrix.diagonal fun _ ↦ a) = a • (⊤ : Submodule A M)
  rw [latticeOfMatrix_diagonal]
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hx
    refine Submodule.iSup_induction (fun i ↦ Submodule.span A {a • ω i})
      (motive := fun y ↦ ∃ b ∈ (⊤ : Submodule A M), a • b = y) hx
      (fun i y hy ↦ ?_) ⟨0, Submodule.mem_top, smul_zero a⟩ ?_
    · rw [Submodule.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      exact ⟨r • ω i, Submodule.mem_top, by rw [smul_comm]⟩
    · rintro y₁ y₂ ⟨b₁, -, rfl⟩ ⟨b₂, -, rfl⟩
      exact ⟨b₁ + b₂, Submodule.mem_top, smul_add a b₁ b₂⟩
  · rintro ⟨y, -, rfl⟩
    rw [← ω.sum_equivFun y, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_comm]
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_span_singleton.mpr ⟨ω.equivFun y i, rfl⟩)

/-- For any finite family `v : κ → M`, the column lattice of its coordinate matrix `ω.toMatrix v`
in `ω` is the `A`-submodule spanned by `Set.range v`. -/
@[simp, grind =]
theorem latticeOfMatrix_toMatrix (v : κ → M) :
    ω.latticeOfMatrix (ω.toMatrix v) = Submodule.span A (Set.range v) := by
  rw [latticeOfMatrix_eq_span]
  congr 2
  ext j
  simp [toMatrix_apply, sum_repr]

/-- Changing the reference basis from `ω` to `ω'` transforms the coordinate matrix by left
multiplication with the change-of-basis matrix `ω'.toMatrix ω`:
`ω'.latticeOfMatrix (ω'.toMatrix ω * H) = ω.latticeOfMatrix H`. -/
theorem latticeOfMatrix_toMatrix_mul (H : Matrix ι κ A) :
    ω'.latticeOfMatrix (ω'.toMatrix ω * H) = ω.latticeOfMatrix H := by
  rw [latticeOfMatrix_eq_span, latticeOfMatrix_eq_span]
  congr 2
  ext j
  calc
    ∑ i, (ω'.toMatrix ω * H) i j • ω' i
      = ∑ i, (∑ k, ω'.repr (ω k) i * H k j) • ω' i := by
          simp [Matrix.mul_apply, toMatrix_apply]
    _ = ∑ i, ∑ k, (H k j * ω'.repr (ω k) i) • ω' i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
    _ = ∑ k, H k j • ∑ i, ω'.repr (ω k) i • ω' i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
    _ = ∑ k, H k j • ω k := by
          simp [sum_repr]

end LatticeOfMatrixSemiring

section LatticeOfMatrixCommRing

variable {A M ι κ : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Fintype ι] [Fintype κ] (ω : Basis ι A M)

/-- Over a commutative ring `A`, right-multiplying `H` by a square matrix `P` with unit determinant
leaves `ω.latticeOfMatrix H` unchanged. -/
theorem latticeOfMatrix_mul_of_isUnit_det [DecidableEq κ] (H : Matrix ι κ A)
    {P : Matrix κ κ A} (hP : IsUnit P.det) :
    ω.latticeOfMatrix (H * P) = ω.latticeOfMatrix H := by
  refine le_antisymm (ω.latticeOfMatrix_mul_le H P) ?_
  calc
    ω.latticeOfMatrix H = ω.latticeOfMatrix (H * P * P⁻¹) := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
    _ ≤ ω.latticeOfMatrix (H * P) := ω.latticeOfMatrix_mul_le (H * P) P⁻¹

/-- Right-multiplying `H` by any invertible matrix `U : Matrix.GeneralLinearGroup κ A` leaves
`ω.latticeOfMatrix H` unchanged. -/
@[simp, grind =]
theorem latticeOfMatrix_mul_coe_units [DecidableEq κ] (H : Matrix ι κ A)
    (U : Matrix.GeneralLinearGroup κ A) :
    ω.latticeOfMatrix (H * U.1) = ω.latticeOfMatrix H :=
  ω.latticeOfMatrix_mul_of_isUnit_det H (Matrix.isUnit_iff_isUnit_det U.1 |>.mp U.isUnit)

/-- Over a commutative ring `A`, the column lattice of a square matrix `H : Matrix ι ι A` in `ω`
equals the whole module `⊤` if and only if `H.det` is a unit in `A`. -/
theorem latticeOfMatrix_eq_top_iff_isUnit_det [DecidableEq ι] (H : Matrix ι ι A) :
    ω.latticeOfMatrix H = ⊤ ↔ IsUnit H.det := by
  rw [ω.latticeOfMatrix_eq_top_iff H]
  constructor
  · intro hsurj
    have hcol : ∀ j : ι, (1 : Matrix ι ι A).col j ∈ LinearMap.range H.mulVecLin := fun j ↦ by
      rw [LinearMap.range_eq_top.mpr hsurj]
      trivial
    obtain ⟨B, hB⟩ := Matrix.exists_mul_eq_of_range_le hcol
    exact Matrix.isUnit_det_of_right_inverse hB
  · intro hdet y
    exact ⟨H⁻¹ *ᵥ y, by
      rw [Matrix.mulVecLin_apply, mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, one_mulVec]⟩

/-- The unimodular `2 × 2` integer matrix `[[2, 3], [3, 5]]` (of determinant `1`) spans the full
rank-`2` lattice `ℤ²` in the standard basis `Pi.basisFun ℤ (Fin 2)`. -/
theorem latticeOfMatrix_unimodular_fin_two_int_eq_top :
    (Pi.basisFun ℤ (Fin 2)).latticeOfMatrix
      (Matrix.of (fun
        | 0, 0 => 2
        | 0, 1 => 3
        | 1, 0 => 3
        | 1, 1 => 5 : Fin 2 → Fin 2 → ℤ)) = ⊤ := by
  rw [latticeOfMatrix_eq_top_iff_isUnit_det, Matrix.det_fin_two]
  decide

/-- The `2 × 2` diagonal integer matrix `[[2, 0], [0, 1]]` (of determinant `2`) cuts out a proper
sublattice of `ℤ²` in the standard basis `Pi.basisFun ℤ (Fin 2)`. -/
theorem latticeOfMatrix_diag_two_one_fin_two_int_ne_top :
    (Pi.basisFun ℤ (Fin 2)).latticeOfMatrix
      (Matrix.of (fun
        | 0, 0 => 2
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => 1 : Fin 2 → Fin 2 → ℤ)) ≠ ⊤ := by
  rw [Ne, latticeOfMatrix_eq_top_iff_isUnit_det, Matrix.det_fin_two, Int.isUnit_iff]
  decide

end LatticeOfMatrixCommRing

/-! ### Semilinear transport of matrix column lattices -/

section SemilinearLattice

variable {A B M M' ι κ : Type*} [CommSemiring A] [CommSemiring B]
  (σ : A →+* B) [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module B M']
  [Fintype ι] [Fintype κ] (ω : Basis ι A M) (ω' : Basis ι B M') (H : Matrix ι κ A)

/-- For any ring homomorphism `σ : A →+* B` between commutative semirings, the `B`-span of the
image of `ω.latticeOfMatrix H` under `ω.semilinearMap σ ω'` equals the column lattice
`ω'.latticeOfMatrix (H.map σ)` of the entrywise image matrix. -/
theorem span_semilinearMap_image_latticeOfMatrix :
    Submodule.span B (ω.semilinearMap σ ω' '' (ω.latticeOfMatrix H : Set M)) =
      ω'.latticeOfMatrix (H.map σ) := by
  rw [ω.latticeOfMatrix_eq_span H, ω'.latticeOfMatrix_eq_span (H.map σ)]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    refine (Submodule.image_span_subset_span (ω.semilinearMap σ ω')
      (Set.range fun j ↦ ∑ i, H i j • ω i)).trans ?_
    rw [← Set.range_comp]
    have hgen : ((ω.semilinearMap σ ω') ∘ fun j ↦ ∑ i, H i j • ω i) =
        fun j ↦ ∑ i, (H.map σ) i j • ω' i := by
      ext j
      simp [map_sum, map_smulₛₗ]
    rw [hgen]
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro j
    apply Submodule.subset_span
    refine ⟨∑ i, H i j • ω i, Submodule.subset_span ⟨j, rfl⟩, ?_⟩
    simp [map_sum, map_smulₛₗ]

/-- When `σ : A →+* B` satisfies `[RingHomSurjective σ]`, the submodule pushforward of
`ω.latticeOfMatrix H` along `ω.semilinearMap σ ω'` equals `ω'.latticeOfMatrix (H.map σ)`. -/
@[simp, grind =]
theorem map_semilinearMap_latticeOfMatrix [RingHomSurjective σ] :
    (ω.latticeOfMatrix H).map (ω.semilinearMap σ ω') = ω'.latticeOfMatrix (H.map σ) := by
  rw [ω.latticeOfMatrix_eq_span H, Submodule.map_span,
    ω'.latticeOfMatrix_eq_span (H.map σ), ← Set.range_comp]
  congr 2
  ext j
  simp [map_sum, map_smulₛₗ]

/-- When `σ : A →+* B` is surjective, the set-theoretic image of `ω.latticeOfMatrix H` under
`ω.semilinearMap σ ω'` already coincides with `ω'.latticeOfMatrix (H.map σ)`. -/
theorem map_semilinearMap_latticeOfMatrix_of_surjective (hσ : Function.Surjective σ) :
    ω.semilinearMap σ ω' '' (ω.latticeOfMatrix H : Set M) =
      (ω'.latticeOfMatrix (H.map σ) : Set M') := by
  have : RingHomSurjective σ := ⟨hσ⟩
  rw [← Submodule.map_coe (ω.semilinearMap σ ω') (ω.latticeOfMatrix H),
    ω.map_semilinearMap_latticeOfMatrix σ ω' H]

end SemilinearLattice

/-! ### Difference basis and direct-sum complement of the coordinate-sum kernel -/

section SumCoords

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (b : Basis ι R M) (i₀ : ι)

/-- Over any ring `R`, fixing a reference index `i₀ : ι`, the differences `b j.1 - b i₀`
(`j : {i : ι // i ≠ i₀}`) form an `R`-basis of the coordinate-sum hyperplane
`LinearMap.ker b.sumCoords`. -/
noncomputable def kerSumCoordsBasis : Basis {i : ι // i ≠ i₀} R (LinearMap.ker b.sumCoords) :=
  Basis.ofRepr
    { toFun := fun v ↦ (b.repr v.1).comapDomain Subtype.val Subtype.val_injective.injOn
      map_add' := fun u v ↦ by ext; simp
      map_smul' := fun r v ↦ by ext; simp
      invFun := fun c ↦ ⟨c.sum fun j a ↦ a • (b j.1 - b i₀), by
        rw [LinearMap.mem_ker, map_finsuppSum]
        simp [-coe_sumCoords, sumCoords_self_apply]⟩
      left_inv := fun v ↦ by
        classical
        ext
        dsimp only
        let f : {i : ι // i ≠ i₀} → ι := Subtype.val
        let l : ι →₀ R := (b.repr v.1).erase i₀
        have hbij : Set.BijOn f (f ⁻¹' (l.support : Set ι)) l.support := by
          refine ⟨fun j hj ↦ hj, Subtype.val_injective.injOn, fun i hi ↦ ?_⟩
          have hi' : i ∈ (b.repr v.1).support.erase i₀ := by
            rwa [← Finsupp.support_erase]
          exact ⟨⟨i, Finset.ne_of_mem_erase hi'⟩, hi, rfl⟩
        have hcomap : (b.repr v.1).comapDomain f Subtype.val_injective.injOn =
            l.comapDomain f hbij.injOn := by
          ext j
          simp [f, l, j.2]
        rw [hcomap]
        have hsum1 := Finsupp.sum_comapDomain f l (fun i a ↦ a • (b i - b i₀)) hbij
        dsimp only [Function.comp_def, f] at hsum1
        rw [hsum1]
        have herase : l.sum (fun i a ↦ a • (b i - b i₀)) =
            (b.repr v.1).sum (fun i a ↦ a • (b i - b i₀)) := by
          simpa [l] using
            Finsupp.add_sum_erase' (b.repr v.1) i₀ (fun i a ↦ a • (b i - b i₀)) (by simp)
        rw [herase]
        have hv := LinearMap.mem_ker.mp v.2
        rw [coe_sumCoords] at hv
        have hrepr := b.linearCombination_repr v.1
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, id_eq] at hv hrepr ⊢
        simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hv, hrepr]
      right_inv := fun c ↦ by
        classical
        ext j
        dsimp only [Finsupp.comapDomain_apply]
        rw [map_finsuppSum, Finsupp.sum_apply]
        simp only [map_smul, map_sub, Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply,
          Pi.sub_apply, repr_self, Finsupp.single_apply, smul_eq_mul]
        have hi₀ : i₀ ≠ j.1 := j.2.symm
        simp only [Finsupp.sum, hi₀, ↓reduceIte, sub_zero, Subtype.coe_inj, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq]
        by_cases hcj : c j = 0 <;> simp [hcj] }

/-- Characterization of the coordinate representation of `Module.Basis.kerSumCoordsBasis` as
`Finsupp.comapDomain` of `b.repr` along `Subtype.val`. -/
theorem kerSumCoordsBasis_def (v : LinearMap.ker b.sumCoords) :
    (b.kerSumCoordsBasis i₀).repr v =
      (b.repr v.1).comapDomain Subtype.val Subtype.val_injective.injOn :=
  rfl

/-- Evaluating `b.kerSumCoordsBasis i₀` at `j : {i : ι // i ≠ i₀}` yields the difference vector
`b j.1 - b i₀` in `M`. -/
@[simp, grind =]
theorem coe_kerSumCoordsBasis_apply (j : {i : ι // i ≠ i₀}) :
    ((b.kerSumCoordsBasis i₀ j : LinearMap.ker b.sumCoords) : M) = b j.1 - b i₀ := by
  simp [kerSumCoordsBasis]

/-- For every `v ∈ LinearMap.ker b.sumCoords` and `j : {i : ι // i ≠ i₀}`, the `j`-th coordinate
of `v` in `b.kerSumCoordsBasis i₀` equals the `j.1`-th coordinate `b.repr v.1 j.1` of `v` in `b`. -/
@[simp, grind =]
theorem kerSumCoordsBasis_repr_apply (v : LinearMap.ker b.sumCoords) (j : {i : ι // i ≠ i₀}) :
    (b.kerSumCoordsBasis i₀).repr v j = b.repr v.1 j.1 :=
  rfl

/-- Over any ring `R`, the coordinate-sum kernel `LinearMap.ker b.sumCoords` and the cyclic basis
line `R ∙ b i₀` are complementary submodules of `M`. -/
theorem isCompl_ker_sumCoords_span_singleton :
    IsCompl (LinearMap.ker b.sumCoords) (R ∙ b i₀) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxker, hxspan⟩
    rw [Submodule.mem_span_singleton] at hxspan
    obtain ⟨r, rfl⟩ := hxspan
    have hr : r = 0 := by
      simpa [-coe_sumCoords, sumCoords_self_apply] using LinearMap.mem_ker.mp hxker
    simp [hr]
  · rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨x - b.sumCoords x • b i₀, ?_, b.sumCoords x • b i₀,
      Submodule.mem_span_singleton.mpr ⟨b.sumCoords x, rfl⟩, sub_add_cancel _ _⟩
    simp [-coe_sumCoords, sumCoords_self_apply]

end SumCoords

end Module.Basis
