module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Sesquilinear Tuple Gram Matrices, Hermitian Congruence, and Unitary Siegel Parabolic Generators

This module develops the algebraic calculus of sesquilinear tuple Gram matrices, right linear frame
transformations, Hermitian congruence automorphisms on `selfAdjoint (Matrix m m R)`, split
skew-unitary block matrices over `m ⊕ m`, and the Siegel Levi, unipotent, trace-pairing
adjointness, and Bruhat inversion relations over commutative rings with involution.

Note on the sign convention for the split skew-Hermitian form: Mathlib defines
`Matrix.J m R := Matrix.fromBlocks 0 (-1) 1 0`, which is the negative of the block matrix
$\begin{psmallmatrix} 0 & I_m \\ -I_m & 0 \end{psmallmatrix}$ (`Matrix.fromBlocks 0 1 (-1) 0`). The
defining relation `gᴴ * Matrix.J m R * g = Matrix.J m R` of `PaperLib.Matrix.IsSplitSkewUnitary` is
equivalent to `gᴴ * (-Matrix.J m R) * g = -Matrix.J m R`
(`PaperLib.Matrix.isSplitSkewUnitary_iff_neg_J`), and both unipotent Bruhat factorizations
(`PaperLib.Matrix.siegelUnipotent_bruhat_J` for `Matrix.J m R` and
`PaperLib.Matrix.siegelUnipotent_bruhat_neg_J` /
`PaperLib.Matrix.siegelUnipotent_bruhat_fromBlocks` for `-Matrix.J m R`) are established.

## Main definitions

* `PaperLib.LinearMap.tupleGram`: entrywise tuple Gram matrix
  `Matrix.of fun i j ↦ B (x i) (x j)` of an `m`-tuple `x : m → M` under a
  `(σ₁, σ₂)`-sesquilinear map `B`.
* `PaperLib.Matrix.tupleAction`: right linear frame transformation `fun j ↦ ∑ i, A i j • x i` of
  module tuples by rectangular matrices.
* `PaperLib.Matrix.hermitianCongrAddEquiv`: the additive group automorphism `T ↦ gᴴ * T * g` of
  `selfAdjoint (Matrix m m R)` for `g : GL m R`.
* `PaperLib.Matrix.IsSplitSkewUnitary`, `PaperLib.Matrix.siegelLevi`,
  `PaperLib.Matrix.siegelLeviGL`, `PaperLib.Matrix.siegelUnipotent`: split skew-unitary matrices
  and Siegel Levi and unipotent parabolic generators.

## Main results

* `PaperLib.LinearMap.tupleGram_tupleAction_sesquilinear`,
  `PaperLib.LinearMap.tupleGram_tupleAction`, `PaperLib.LinearMap.isHermitian_tupleGram`,
  `PaperLib.LinearMap.isHermitian_tupleGram_tupleAction`,
  `PaperLib.LinearMap.det_tupleGram_tupleAction`, `PaperLib.Matrix.det_conjTranspose_mul_mul`,
  `PaperLib.Matrix.mem_selfAdjoint_iff_isHermitian`: sesquilinear and Hermitian congruence
  transformation of tuple Gram matrices and determinant scaling under Hermitian congruence.
* `PaperLib.Matrix.isSplitSkewUnitary_iff_transpose_mem_symplecticGroup`,
  `PaperLib.Matrix.isSplitSkewUnitary_siegelLevi`, `PaperLib.Matrix.det_siegelLevi`,
  `PaperLib.Matrix.isSplitSkewUnitary_siegelUnipotent_iff`,
  `PaperLib.Matrix.siegelLevi_mul_siegelUnipotent_mul_inv`,
  `PaperLib.Matrix.trace_mul_conjTranspose_mul_mul`,
  `PaperLib.Matrix.siegelUnipotent_bruhat_J`, `PaperLib.Matrix.siegelUnipotent_bruhat_neg_J`:
  symplectic specialization, Siegel Levi and unipotent structure, the Hermitian unipotent
  criterion, parabolic conjugation, trace-pairing adjointness, and Bruhat Weyl inversion.

## References

* David Mumford, *Tata Lectures on Theta I*, Birkhäuser, 2007,
  doi:10.1007/978-0-8176-4577-9.
* Jan Hendrik Bruinier, Gerard van der Geer, Günter Harder, and Don Zagier,
  *The 1-2-3 of Modular Forms*, Springer, 2008, doi:10.1007/978-3-540-74119-0.
* André Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Mathematica (1964),
  doi:10.1007/bf02391012.
-/

public section

open scoped Matrix

/-! ### Sesquilinear tuple Gram matrices -/

namespace PaperLib.LinearMap

open _root_.LinearMap

section TupleGramBasic

variable {R₀ R M m n : Type*} [Semiring R₀] [CommSemiring R] [AddCommMonoid M] [Module R₀ M]
  {σ₁ σ₂ : R₀ →+* R}

/-- The entrywise `m × m` Gram matrix `Matrix.of fun i j ↦ B (x i) (x j)` associated to an
`m`-tuple `x : m → M` under a `(σ₁, σ₂)`-sesquilinear map `B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R`. -/
@[expose]
def tupleGram (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) (x : m → M) : Matrix m m R :=
  Matrix.of fun i j ↦ B (x i) (x j)

/-- Explicit matrix constructor presentation of `PaperLib.LinearMap.tupleGram`. -/
theorem tupleGram_def (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) (x : m → M) :
    tupleGram B x = Matrix.of fun i j ↦ B (x i) (x j) := rfl

/-- The `(i, j)`-entry of `tupleGram B x` is `B (x i) (x j)`. -/
@[simp, grind =]
theorem tupleGram_apply (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) (x : m → M) (i j : m) :
    tupleGram B x i j = B (x i) (x j) := rfl

/-- The tuple Gram matrix of the zero sesquilinear map is zero. -/
@[simp]
theorem zero_tupleGram (x : m → M) :
    tupleGram (0 : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) x = 0 := by
  ext _ _
  simp

/-- The tuple Gram matrix of the zero tuple is zero. -/
@[simp]
theorem tupleGram_zero (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) :
    tupleGram B (0 : m → M) = 0 := by
  ext i j
  simp

/-- Addition of sesquilinear maps distributes entrywise over `PaperLib.LinearMap.tupleGram`. -/
theorem add_tupleGram (B₁ B₂ : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) (x : m → M) :
    tupleGram (B₁ + B₂) x = tupleGram B₁ x + tupleGram B₂ x := by
  ext i j
  simp

/-- Precomposing the tuple `x` with an index map `f : n → m` pulls `tupleGram B x` back via
`Matrix.submatrix f f`. -/
theorem tupleGram_comp (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) (x : m → M) (f : n → m) :
    tupleGram B (x ∘ f) = (tupleGram B x).submatrix f f := rfl

/-- Pulling `tupleGram B x` back along `f : n → m` via `Matrix.submatrix f f` equals
`tupleGram B (x ∘ f)`. -/
@[simp, grind =]
theorem submatrix_tupleGram (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) (x : m → M) (f : n → m) :
    (tupleGram B x).submatrix f f = tupleGram B (x ∘ f) := rfl

/-- Precomposing the tuple `x` with an index equivalence `e : n ≃ m` reindexes `tupleGram B x`
along `e.symm`. -/
theorem tupleGram_comp_equiv (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) (x : m → M) (e : n ≃ m) :
    tupleGram B (x ∘ e) = (tupleGram B x).reindex e.symm e.symm := by
  ext i j
  simp

/-- Reindexing `tupleGram B x` along `e : m ≃ n` agrees with `tupleGram B (x ∘ e.symm)`. -/
theorem reindex_tupleGram (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) (x : m → M) (e : m ≃ n) :
    (tupleGram B x).reindex e e = tupleGram B (x ∘ e.symm) := by
  ext i j
  simp

/-- If `B` is symmetric on all pairs, then every tuple Gram matrix `tupleGram B x` is symmetric. -/
theorem isSymm_tupleGram (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) (hB : ∀ u v, B u v = B v u) (x : m → M) :
    (tupleGram B x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ hB (x j) (x i)

/-- If `B` is Hermitian in the sense that `star (B u v) = B v u` for all `u, v : M`, then every
tuple Gram matrix `tupleGram B x` is Hermitian. -/
theorem isHermitian_tupleGram [Star R] (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R)
    (hB : ∀ u v, star (B u v) = B v u) (x : m → M) :
    (tupleGram B x).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ hB (x j) (x i)

end TupleGramBasic

end PaperLib.LinearMap

/-! ### Right linear frame transformations of module tuples -/

namespace PaperLib.Matrix

open _root_.Matrix

section TupleActionSemiring

variable {R₀ M m n : Type*} [Semiring R₀] [AddCommMonoid M] [Module R₀ M]

/-- The right linear frame transformation sending an `m`-tuple `x : m → M` and a matrix
`A : Matrix m n R₀` to the `n`-tuple `fun j ↦ ∑ i, A i j • x i`. -/
@[expose]
def tupleAction [Fintype m] (x : m → M) (A : Matrix m n R₀) : n → M :=
  fun j ↦ ∑ i, A i j • x i

/-- Explicit coordinate sum presentation of `PaperLib.Matrix.tupleAction`. -/
theorem tupleAction_def [Fintype m] (x : m → M) (A : Matrix m n R₀) :
    tupleAction x A = fun j ↦ ∑ i, A i j • x i := rfl

/-- Coordinate `j` of `tupleAction x A` is `∑ i, A i j • x i`. -/
theorem tupleAction_apply [Fintype m] (x : m → M) (A : Matrix m n R₀) (j : n) :
    tupleAction x A j = ∑ i, A i j • x i := rfl

/-- Right frame transformation of the zero tuple is zero. -/
@[simp]
theorem zero_tupleAction [Fintype m] (A : Matrix m n R₀) :
    tupleAction (0 : m → M) A = 0 := by
  ext j
  simp [tupleAction_apply]

/-- Right frame transformation by the zero matrix is zero. -/
@[simp]
theorem tupleAction_zero [Fintype m] (x : m → M) :
    tupleAction x (0 : Matrix m n R₀) = 0 := by
  ext j
  simp [tupleAction_apply]

/-- Right frame transformation is additive in the module tuple `x`. -/
theorem add_tupleAction [Fintype m] (x y : m → M) (A : Matrix m n R₀) :
    tupleAction (x + y) A = tupleAction x A + tupleAction y A := by
  ext j
  simp [tupleAction_apply, smul_add, Finset.sum_add_distrib]

/-- Right frame transformation is additive in the matrix `A`. -/
theorem tupleAction_add [Fintype m] (x : m → M) (A A' : Matrix m n R₀) :
    tupleAction x (A + A') = tupleAction x A + tupleAction x A' := by
  ext j
  simp [tupleAction_apply, add_smul, Finset.sum_add_distrib]

/-- Right frame transformation by the identity matrix fixes every tuple `x`. -/
@[simp]
theorem tupleAction_one [Fintype m] [DecidableEq m] (x : m → M) :
    tupleAction x (1 : Matrix m m R₀) = x := by
  ext j
  simp [tupleAction_apply, Matrix.one_apply, ite_smul]

/-- Action of a matrix on a single-coordinate tuple `Pi.single p a`. -/
@[grind =]
theorem single_tupleAction [Fintype m] [DecidableEq m] (p : m) (a : M)
    (A : Matrix m n R₀) (j : n) :
    tupleAction (Pi.single p a) A j = A p j • a := by
  rw [tupleAction_apply, Finset.sum_eq_single p]
  · rw [Pi.single_eq_same]
  · intro i _ hip; rw [Pi.single_eq_of_ne hip, smul_zero]
  · simp

end TupleActionSemiring

section TupleActionCommSemiring

variable {R₀ M m n p : Type*} [CommSemiring R₀] [AddCommMonoid M] [Module R₀ M]

/-- Associative right matrix action law `(x · A) · C = x · (A * C)` for module tuples over a
commutative semiring `R₀`. -/
theorem tupleAction_mul [Fintype m] [Fintype n] (x : m → M) (A : Matrix m n R₀)
    (C : Matrix n p R₀) :
    tupleAction (tupleAction x A) C = tupleAction x (A * C) := by
  ext k
  simp only [tupleAction_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

end TupleActionCommSemiring

end PaperLib.Matrix

/-! ### Sesquilinear and Hermitian congruence of tuple Gram matrices -/

namespace PaperLib.LinearMap

open _root_.LinearMap
open PaperLib.Matrix

section SesquilinearCongruence

variable {R₀ R M m n : Type*} [CommSemiring R₀] [CommSemiring R] [AddCommMonoid M] [Module R₀ M]
  [Fintype m] {σ₁ σ₂ : R₀ →+* R}

/-- General `(σ₁, σ₂)`-sesquilinear congruence law: transforming an `m`-tuple `x` on the right by
`A : Matrix m n R₀` transforms `tupleGram B x` to `(A.map σ₁)ᵀ * tupleGram B x * A.map σ₂`. -/
theorem tupleGram_tupleAction_sesquilinear (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] R) (x : m → M)
    (A : Matrix m n R₀) :
    tupleGram B (tupleAction x A) = (A.map σ₁)ᵀ * tupleGram B x * A.map σ₂ := by
  ext p q
  rw [tupleGram_apply, tupleAction_apply, tupleAction_apply, _root_.LinearMap.map_sum₂]
  simp only [_root_.LinearMap.smul_apply, map_sum, map_smulₛₗ, smul_eq_mul, tupleGram_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

end SesquilinearCongruence

section HermitianCongruence

variable {R M m n : Type*} [CommSemiring R] [StarRing R] [AddCommMonoid M] [Module R M]
  [Fintype m]

/-- Hermitian congruence law for `(starRingEnd R, id)`-sesquilinear forms: transforming `x` on the
right by `A : Matrix m n R` transforms `tupleGram B x` to `Aᴴ * tupleGram B x * A`. -/
theorem tupleGram_tupleAction (B : M →ₛₗ[starRingEnd R] M →ₗ[R] R) (x : m → M)
    (A : Matrix m n R) :
    tupleGram B (tupleAction x A) = Aᴴ * tupleGram B x * A := by
  have h := tupleGram_tupleAction_sesquilinear B x A
  have h₁ : (A.map (starRingEnd R))ᵀ = Aᴴ := rfl
  have h₂ : A.map (RingHom.id R) = A := Matrix.map_id A
  rwa [h₁, h₂] at h

/-- If `B` is Hermitian (`∀ u v, star (B u v) = B v u`), then
`tupleGram B (tupleAction x A)` is Hermitian for every rectangular frame transformation
`A : Matrix m n R`. -/
theorem isHermitian_tupleGram_tupleAction (B : M →ₛₗ[starRingEnd R] M →ₗ[R] R)
    (hB : ∀ u v, star (B u v) = B v u) (x : m → M) (A : Matrix m n R) :
    (tupleGram B (tupleAction x A)).IsHermitian := by
  rw [tupleGram_tupleAction B x A]
  exact Matrix.isHermitian_conjTranspose_mul_mul A (isHermitian_tupleGram B hB x)

end HermitianCongruence

end PaperLib.LinearMap

/-! ### Hermitian congruence determinant and additive group automorphisms -/

namespace PaperLib.Matrix

open _root_.Matrix

section SelfAdjointBridge

variable {R m : Type*} [AddGroup R] [StarAddMonoid R]

/-- Membership in the additive subgroup `selfAdjoint (Matrix m m R)` is equivalent to
`Matrix.IsHermitian`. -/
theorem mem_selfAdjoint_iff_isHermitian {T : Matrix m m R} :
    T ∈ selfAdjoint (Matrix m m R) ↔ T.IsHermitian := by
  rw [selfAdjoint.mem_iff, star_eq_conjTranspose, IsHermitian]

end SelfAdjointBridge

section HermitianCongrRing

variable {R m : Type*} [Fintype m] [DecidableEq m] [Ring R] [StarRing R]

/-- Hermitian congruence by `g⁻¹ : GL m R` cancels Hermitian congruence by `g : GL m R`. -/
theorem inv_conjTranspose_mul_conjTranspose_mul_mul_inv (g : GL m R) (T : Matrix m m R) :
    (g⁻¹.val)ᴴ * (g.valᴴ * T * g.val) * g⁻¹.val = T := by
  calc
    (g⁻¹.val)ᴴ * (g.valᴴ * T * g.val) * g⁻¹.val
      = ((g.val * g⁻¹.val)ᴴ * T) * (g.val * g⁻¹.val) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = T := by
          rw [Units.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Conjugating a square matrix `T` by `g : GL m R` via `g.valᴴ * T * g.val` preserves and reflects
`Matrix.IsHermitian`. -/
theorem isHermitian_conjTranspose_mul_mul_unit_iff (g : GL m R) (T : Matrix m m R) :
    (g.valᴴ * T * g.val).IsHermitian ↔ T.IsHermitian := by
  refine ⟨fun h ↦ ?_, isHermitian_conjTranspose_mul_mul g.val⟩
  have h' := isHermitian_conjTranspose_mul_mul g⁻¹.val h
  rwa [inv_conjTranspose_mul_conjTranspose_mul_mul_inv] at h'

/-- Hermitian congruence `T ↦ g.valᴴ * T * g.val` by `g : GL m R` as an additive group
automorphism of `selfAdjoint (Matrix m m R)`, with explicit inverse
`T ↦ (g⁻¹.val)ᴴ * T * g⁻¹.val`. -/
@[expose]
def hermitianCongrAddEquiv (g : GL m R) :
    selfAdjoint (Matrix m m R) ≃+ selfAdjoint (Matrix m m R) where
  toFun T :=
    ⟨g.valᴴ * T.1 * g.val,
      mem_selfAdjoint_iff_isHermitian.mpr
        (isHermitian_conjTranspose_mul_mul g.val (mem_selfAdjoint_iff_isHermitian.mp T.2))⟩
  invFun T :=
    ⟨(g⁻¹.val)ᴴ * T.1 * g⁻¹.val,
      mem_selfAdjoint_iff_isHermitian.mpr
        (isHermitian_conjTranspose_mul_mul g⁻¹.val (mem_selfAdjoint_iff_isHermitian.mp T.2))⟩
  left_inv T := Subtype.ext (inv_conjTranspose_mul_conjTranspose_mul_mul_inv g T.1)
  right_inv T := Subtype.ext <| by
    simpa only [inv_inv] using inv_conjTranspose_mul_conjTranspose_mul_mul_inv g⁻¹ T.1
  map_add' T₁ T₂ := Subtype.ext <| by
    simp only [AddSubgroup.coe_add, Matrix.mul_add, Matrix.add_mul]

/-- Explicit subtype constructor formula for `PaperLib.Matrix.hermitianCongrAddEquiv`. -/
theorem hermitianCongrAddEquiv_def (g : GL m R) (T : selfAdjoint (Matrix m m R)) :
    hermitianCongrAddEquiv g T =
      ⟨g.valᴴ * T.1 * g.val,
        mem_selfAdjoint_iff_isHermitian.mpr
          (isHermitian_conjTranspose_mul_mul g.val (mem_selfAdjoint_iff_isHermitian.mp T.2))⟩ := rfl

/-- Underlying matrix formula for `hermitianCongrAddEquiv g T`. -/
@[simp, grind =]
theorem hermitianCongrAddEquiv_apply (g : GL m R) (T : selfAdjoint (Matrix m m R)) :
    (hermitianCongrAddEquiv g T : Matrix m m R) = g.valᴴ * (T : Matrix m m R) * g.val := rfl

/-- Underlying matrix formula for `(hermitianCongrAddEquiv g).symm T`. -/
@[simp, grind =]
theorem hermitianCongrAddEquiv_symm_apply (g : GL m R) (T : selfAdjoint (Matrix m m R)) :
    ((hermitianCongrAddEquiv g).symm T : Matrix m m R) =
      (g⁻¹.val)ᴴ * (T : Matrix m m R) * g⁻¹.val := rfl

/-- Inverting `g : GL m R` yields the inverse additive equivalence
`(hermitianCongrAddEquiv g).symm`. -/
theorem hermitianCongrAddEquiv_symm (g : GL m R) :
    (hermitianCongrAddEquiv g).symm = hermitianCongrAddEquiv g⁻¹ := rfl

/-- Hermitian congruence by the identity `1 : GL m R` is the identity equivalence. -/
@[simp]
theorem hermitianCongrAddEquiv_one :
    hermitianCongrAddEquiv (1 : GL m R) = AddEquiv.refl (selfAdjoint (Matrix m m R)) := by
  ext T i j
  simp

/-- Hermitian congruence by a product `g₁ * g₂` composes `hermitianCongrAddEquiv g₁` followed by
`hermitianCongrAddEquiv g₂`. -/
@[simp]
theorem hermitianCongrAddEquiv_mul (g₁ g₂ : GL m R) :
    hermitianCongrAddEquiv (g₁ * g₂) =
      (hermitianCongrAddEquiv g₁).trans (hermitianCongrAddEquiv g₂) := by
  ext T i j
  simp [conjTranspose_mul, Matrix.mul_assoc]

end HermitianCongrRing

section HermitianCongrDet

variable {R m : Type*} [Fintype m] [DecidableEq m] [CommRing R] [StarRing R]

/-- Over a commutative `⋆`-ring `R`, the determinant of `Aᴴ * T * A` equals
`star A.det * A.det * T.det`. -/
theorem det_conjTranspose_mul_mul (A T : Matrix m m R) :
    (Aᴴ * T * A).det = star A.det * A.det * T.det := by
  rw [det_mul, det_mul, det_conjTranspose, mul_right_comm]

end HermitianCongrDet

end PaperLib.Matrix

namespace PaperLib.LinearMap

open PaperLib.Matrix

/-- Determinant scaling of a sesquilinear tuple Gram matrix under a square frame transformation
`A : Matrix m m R` over a commutative `⋆`-ring `R`. -/
theorem det_tupleGram_tupleAction {R M m : Type*} [CommRing R] [StarRing R] [AddCommMonoid M]
    [Module R M] [Fintype m] [DecidableEq m] (B : M →ₛₗ[starRingEnd R] M →ₗ[R] R)
    (x : m → M) (A : Matrix m m R) :
    (tupleGram B (tupleAction x A)).det = star A.det * A.det * (tupleGram B x).det := by
  rw [tupleGram_tupleAction B x A, det_conjTranspose_mul_mul]

end PaperLib.LinearMap

/-! ### Split skew-unitary matrices and the Siegel parabolic group -/

namespace PaperLib.Matrix

open _root_.Matrix

section SplitSkewUnitary

variable {m R : Type*} [DecidableEq m] [CommRing R]

private theorem neg_J_eq_fromBlocks :
    -Matrix.J m R = Matrix.fromBlocks (0 : Matrix m m R) 1 (-1) 0 := by
  rw [Matrix.J, fromBlocks_neg]
  simp

/-- Over any commutative `⋆`-ring `R`, `Matrix.J m R` is skew-Hermitian:
`(Matrix.J m R)ᴴ = -Matrix.J m R`. -/
theorem J_conjTranspose [StarRing R] : (Matrix.J m R)ᴴ = -Matrix.J m R := by
  rw [Matrix.J, fromBlocks_conjTranspose, fromBlocks_neg]
  simp

variable [Fintype m]

/-- A `(m ⊕ m) × (m ⊕ m)` block matrix `g` is *split skew-unitary* if it preserves the canonical
split skew-Hermitian form `Matrix.J m R` under Hermitian congruence:
`gᴴ * Matrix.J m R * g = Matrix.J m R`. -/
@[expose]
def IsSplitSkewUnitary [Star R] (g : Matrix (m ⊕ m) (m ⊕ m) R) : Prop :=
  gᴴ * Matrix.J m R * g = Matrix.J m R

/-- Definitional equation for `PaperLib.Matrix.IsSplitSkewUnitary`. -/
theorem isSplitSkewUnitary_iff [Star R] {g : Matrix (m ⊕ m) (m ⊕ m) R} :
    IsSplitSkewUnitary g ↔ gᴴ * Matrix.J m R * g = Matrix.J m R := Iff.rfl

/-- Preserving `Matrix.J m R` under Hermitian congruence is equivalent to preserving
`-Matrix.J m R` (`Matrix.fromBlocks 0 1 (-1) 0`). -/
theorem isSplitSkewUnitary_iff_neg_J [Star R] {g : Matrix (m ⊕ m) (m ⊕ m) R} :
    IsSplitSkewUnitary g ↔ gᴴ * (-Matrix.J m R) * g = -Matrix.J m R := by
  rw [isSplitSkewUnitary_iff, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

section StarRing

variable [StarRing R]

/-- The identity `(m ⊕ m) × (m ⊕ m)` matrix is split skew-unitary. -/
theorem IsSplitSkewUnitary.one : IsSplitSkewUnitary (1 : Matrix (m ⊕ m) (m ⊕ m) R) := by
  rw [isSplitSkewUnitary_iff]
  simp

/-- The Weyl inversion matrix `Matrix.J m R` is split skew-unitary. -/
theorem IsSplitSkewUnitary.J : IsSplitSkewUnitary (Matrix.J m R) := by
  rw [isSplitSkewUnitary_iff, J_conjTranspose, Matrix.neg_mul, J_squared, neg_neg, Matrix.one_mul]

/-- If `g` is split skew-unitary, then `-g` is split skew-unitary. -/
theorem IsSplitSkewUnitary.neg {g : Matrix (m ⊕ m) (m ⊕ m) R} (hg : IsSplitSkewUnitary g) :
    IsSplitSkewUnitary (-g) := by
  rw [isSplitSkewUnitary_iff] at hg ⊢
  simpa using hg

/-- The opposite-sign Weyl inversion matrix `-Matrix.J m R` (`Matrix.fromBlocks 0 1 (-1) 0`) is
split skew-unitary. -/
theorem IsSplitSkewUnitary.neg_J : IsSplitSkewUnitary (-Matrix.J m R) :=
  IsSplitSkewUnitary.J.neg

/-- Split skew-unitary matrices are closed under matrix multiplication. -/
theorem IsSplitSkewUnitary.mul {g₁ g₂ : Matrix (m ⊕ m) (m ⊕ m) R}
    (hg₁ : IsSplitSkewUnitary g₁) (hg₂ : IsSplitSkewUnitary g₂) :
    IsSplitSkewUnitary (g₁ * g₂) := by
  rw [isSplitSkewUnitary_iff] at hg₁ hg₂ ⊢
  calc
    (g₁ * g₂)ᴴ * Matrix.J m R * (g₁ * g₂)
      = g₂ᴴ * (g₁ᴴ * Matrix.J m R * g₁) * g₂ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = g₂ᴴ * Matrix.J m R * g₂ := by rw [hg₁]
    _ = Matrix.J m R := hg₂

/-- Every split skew-unitary matrix over a commutative `⋆`-ring has unit determinant, with
`star g.det * g.det = 1`. -/
theorem IsSplitSkewUnitary.star_det_mul_det {g : Matrix (m ⊕ m) (m ⊕ m) R}
    (hg : IsSplitSkewUnitary g) :
    star g.det * g.det = 1 := by
  refine (isUnit_det_J m R).mul_left_cancel ?_
  have hdet := congr_arg det (isSplitSkewUnitary_iff.mp hg)
  rw [det_mul, det_mul, det_conjTranspose] at hdet
  calc
    (Matrix.J m R).det * (star g.det * g.det)
      = star g.det * (Matrix.J m R).det * g.det := by ring
    _ = (Matrix.J m R).det * 1 := by rw [hdet, mul_one]

/-- Every split skew-unitary matrix over a commutative `⋆`-ring has invertible determinant. -/
theorem IsSplitSkewUnitary.isUnit_det {g : Matrix (m ⊕ m) (m ⊕ m) R}
    (hg : IsSplitSkewUnitary g) :
    IsUnit g.det :=
  isUnit_iff_exists_inv'.mpr ⟨star g.det, hg.star_det_mul_det⟩

/-- Block equation characterization of `PaperLib.Matrix.IsSplitSkewUnitary` for `2 × 2` block
matrices `Matrix.fromBlocks A B C D`. -/
theorem isSplitSkewUnitary_fromBlocks_iff {A B C D : Matrix m m R} :
    IsSplitSkewUnitary (Matrix.fromBlocks A B C D) ↔
      Cᴴ * A = Aᴴ * C ∧ Dᴴ * B = Bᴴ * D ∧ Aᴴ * D - Cᴴ * B = 1 := by
  rw [isSplitSkewUnitary_iff, fromBlocks_conjTranspose, Matrix.J, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero, Matrix.neg_mul,
    ← sub_eq_add_neg, fromBlocks_inj]
  refine ⟨fun ⟨h₁, h₂, _, h₄⟩ ↦ ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₄, ?_⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨sub_eq_zero.mpr h₁, ?_, ?_, sub_eq_zero.mpr h₂⟩⟩
  · calc
      Aᴴ * D - Cᴴ * B = -(Cᴴ * B - Aᴴ * D) := (neg_sub _ _).symm
      _ = -(-1) := by rw [h₂]
      _ = 1 := neg_neg 1
  · rw [← neg_sub, h₃]
  · have h₃' := congr_arg conjTranspose h₃
    simpa [conjTranspose_sub, conjTranspose_mul, sub_eq_add_neg] using h₃'

/-- When the `⋆`-involution on `R` is trivial, `g` is split skew-unitary if and only if `gᵀ`
belongs to `Matrix.symplecticGroup m R`. -/
theorem isSplitSkewUnitary_iff_transpose_mem_symplecticGroup [TrivialStar R]
    {g : Matrix (m ⊕ m) (m ⊕ m) R} :
    IsSplitSkewUnitary g ↔ gᵀ ∈ Matrix.symplecticGroup m R := by
  rw [isSplitSkewUnitary_iff, conjTranspose_eq_transpose_of_trivial, SymplecticGroup.mem_iff,
    transpose_transpose]

/-- Since `Matrix.symplecticGroup m R` is closed under transposition, under `[TrivialStar R]` a
matrix `g` is split skew-unitary if and only if `g ∈ Matrix.symplecticGroup m R`. -/
theorem isSplitSkewUnitary_iff_mem_symplecticGroup [TrivialStar R]
    {g : Matrix (m ⊕ m) (m ⊕ m) R} :
    IsSplitSkewUnitary g ↔ g ∈ Matrix.symplecticGroup m R := by
  rw [isSplitSkewUnitary_iff_transpose_mem_symplecticGroup, SymplecticGroup.transpose_mem_iff]

end StarRing

end SplitSkewUnitary

/-! ### Siegel Levi and unipotent parabolic generators, conjugation, and Bruhat inversion -/

section SiegelLeviSemiring

variable {m R : Type*} [Fintype m] [DecidableEq m] [Semiring R] [StarRing R]

/-- The Siegel Levi block-diagonal matrix `Matrix.fromBlocks a.val 0 0 (a⁻¹.val)ᴴ` associated to
`a : GL m R`. -/
@[expose]
def siegelLevi (a : GL m R) : Matrix (m ⊕ m) (m ⊕ m) R :=
  Matrix.fromBlocks a.val 0 0 (a⁻¹.val)ᴴ

/-- Explicit block-matrix presentation of `PaperLib.Matrix.siegelLevi`. -/
theorem siegelLevi_def (a : GL m R) :
    siegelLevi a = Matrix.fromBlocks a.val 0 0 (a⁻¹.val)ᴴ := rfl

/-- The Siegel Levi matrix of `1 : GL m R` is the identity matrix. -/
@[simp]
theorem siegelLevi_one : siegelLevi (1 : GL m R) = 1 := by
  simp [siegelLevi_def, fromBlocks_one]

/-- Covariant multiplicativity `siegelLevi (a₁ * a₂) = siegelLevi a₁ * siegelLevi a₂` of the
Siegel Levi embedding. -/
theorem siegelLevi_mul (a₁ a₂ : GL m R) :
    siegelLevi (a₁ * a₂) = siegelLevi a₁ * siegelLevi a₂ := by
  simp [siegelLevi_def, conjTranspose_mul, fromBlocks_multiply]

/-- Right inverse identity `siegelLevi a * siegelLevi a⁻¹ = 1`. -/
@[simp]
theorem siegelLevi_mul_inv (a : GL m R) :
    siegelLevi a * siegelLevi a⁻¹ = 1 := by
  rw [← siegelLevi_mul, mul_inv_cancel, siegelLevi_one]

/-- Left inverse identity `siegelLevi a⁻¹ * siegelLevi a = 1`. -/
@[simp]
theorem siegelLevi_inv_mul (a : GL m R) :
    siegelLevi a⁻¹ * siegelLevi a = 1 := by
  rw [← siegelLevi_mul, inv_mul_cancel, siegelLevi_one]

/-- The Siegel Levi embedding `GL m R →* GL (m ⊕ m) R` packaged as a group homomorphism. -/
@[expose]
def siegelLeviGL : GL m R →* GL (m ⊕ m) R where
  toFun a :=
    { val := siegelLevi a
      inv := siegelLevi a⁻¹
      val_inv := siegelLevi_mul_inv a
      inv_val := siegelLevi_inv_mul a }
  map_one' := Units.ext siegelLevi_one
  map_mul' a₁ a₂ := Units.ext (siegelLevi_mul a₁ a₂)

/-- Coercion of `siegelLeviGL a` to a block matrix is `siegelLevi a`. -/
@[simp, grind =]
theorem coe_siegelLeviGL (a : GL m R) :
    (siegelLeviGL a : Matrix (m ⊕ m) (m ⊕ m) R) = siegelLevi a := rfl

/-- Coercion of `(siegelLeviGL a)⁻¹` to a block matrix is `siegelLevi a⁻¹`. -/
@[simp, grind =]
theorem coe_inv_siegelLeviGL (a : GL m R) :
    (↑(siegelLeviGL a)⁻¹ : Matrix (m ⊕ m) (m ⊕ m) R) = siegelLevi a⁻¹ := rfl

/-- `PaperLib.Matrix.siegelLevi` is injective on `GL m R`. -/
theorem siegelLevi_injective :
    Function.Injective (siegelLevi : GL m R → Matrix (m ⊕ m) (m ⊕ m) R) := by
  intro a₁ a₂ h
  ext i j
  exact congr_fun (congr_fun (fromBlocks_inj.mp h).1 i) j

end SiegelLeviSemiring

section SiegelUnipotentSemiring

variable {m R : Type*} [DecidableEq m] [Semiring R]

/-- The Siegel upper-triangular unipotent block matrix `Matrix.fromBlocks 1 b 0 1` associated to
`b : Matrix m m R`. -/
@[expose]
def siegelUnipotent (b : Matrix m m R) : Matrix (m ⊕ m) (m ⊕ m) R :=
  Matrix.fromBlocks 1 b 0 1

/-- Explicit block-matrix presentation of `PaperLib.Matrix.siegelUnipotent`. -/
theorem siegelUnipotent_def (b : Matrix m m R) :
    siegelUnipotent b = Matrix.fromBlocks 1 b 0 1 := rfl

/-- The Siegel unipotent matrix of `0 : Matrix m m R` is the identity matrix. -/
@[simp]
theorem siegelUnipotent_zero : siegelUnipotent (0 : Matrix m m R) = 1 := by
  simp [siegelUnipotent_def, fromBlocks_one]

/-- `PaperLib.Matrix.siegelUnipotent` is injective on `Matrix m m R`. -/
theorem siegelUnipotent_injective :
    Function.Injective (siegelUnipotent : Matrix m m R → Matrix (m ⊕ m) (m ⊕ m) R) := by
  intro b₁ b₂ h
  exact (fromBlocks_inj.mp h).2.1

/-- Upper-triangular block addition-to-multiplication homomorphism law
`siegelUnipotent (b₁ + b₂) = siegelUnipotent b₁ * siegelUnipotent b₂`. -/
theorem siegelUnipotent_add [Fintype m] (b₁ b₂ : Matrix m m R) :
    siegelUnipotent (b₁ + b₂) = siegelUnipotent b₁ * siegelUnipotent b₂ := by
  simp [siegelUnipotent_def, fromBlocks_multiply, add_comm]

/-- Parabolic conjugation identity: conjugating `siegelUnipotent b` by `siegelLevi a` yields
`siegelUnipotent (a.val * b * a.valᴴ)`. -/
theorem siegelLevi_mul_siegelUnipotent_mul_inv [Fintype m] [StarRing R]
    (a : GL m R) (b : Matrix m m R) :
    siegelLevi a * siegelUnipotent b * siegelLevi a⁻¹ =
      siegelUnipotent (a.val * b * a.valᴴ) := by
  have h₂₂ : (a⁻¹.val)ᴴ * a.valᴴ = 1 := by
    rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  simp [siegelLevi_def, siegelUnipotent_def, fromBlocks_multiply, Units.mul_inv, h₂₂]

end SiegelUnipotentSemiring

section TraceAdjointness

variable {m n R : Type*} [Fintype m] [Fintype n] [NonUnitalCommSemiring R] [Star R]

/-- Trace-pairing adjointness between right Hermitian congruence `T ↦ aᴴ * T * a` and left
parabolic conjugation `b ↦ a * b * aᴴ`. -/
theorem trace_mul_conjTranspose_mul_mul (a : Matrix m n R) (b : Matrix n n R)
    (T : Matrix m m R) :
    (b * (aᴴ * T * a)).trace = ((a * b * aᴴ) * T).trace := by
  calc
    (b * (aᴴ * T * a)).trace
      = ((b * aᴴ * T) * a).trace := by simp only [Matrix.mul_assoc]
    _ = (a * (b * aᴴ * T)).trace := trace_mul_comm _ _
    _ = ((a * b * aᴴ) * T).trace := by simp only [Matrix.mul_assoc]

end TraceAdjointness

section SiegelCommRing

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- Every Siegel unipotent matrix `siegelUnipotent b` has determinant `1`. -/
@[simp]
theorem det_siegelUnipotent (b : Matrix m m R) :
    (siegelUnipotent b).det = 1 := by
  rw [siegelUnipotent_def, det_fromBlocks_zero₂₁, det_one, one_mul]

variable [StarRing R]

/-- Every Siegel Levi matrix `siegelLevi a` (`a : GL m R`) is split skew-unitary. -/
theorem isSplitSkewUnitary_siegelLevi (a : GL m R) :
    IsSplitSkewUnitary (siegelLevi a) := by
  rw [siegelLevi_def, isSplitSkewUnitary_fromBlocks_iff]
  refine ⟨by simp, by simp, ?_⟩
  rw [conjTranspose_zero, Matrix.zero_mul, sub_zero, ← conjTranspose_mul, Units.inv_mul,
    conjTranspose_one]

/-- Determinant formula `(siegelLevi a).det = a.val.det * star (a⁻¹.val).det` for Siegel Levi
matrices. -/
theorem det_siegelLevi (a : GL m R) :
    (siegelLevi a).det = a.val.det * star (a⁻¹.val).det := by
  rw [siegelLevi_def, det_fromBlocks_zero₂₁, det_conjTranspose]

/-- Sharp Hermitian unipotent criterion: `siegelUnipotent b` is split skew-unitary if and only if
`b` is Hermitian (`bᴴ = b`). -/
theorem isSplitSkewUnitary_siegelUnipotent_iff {b : Matrix m m R} :
    IsSplitSkewUnitary (siegelUnipotent b) ↔ b.IsHermitian := by
  rw [siegelUnipotent_def, isSplitSkewUnitary_fromBlocks_iff]
  simp [IsHermitian, eq_comm]

/-- Unipotent Bruhat factorization of the block Weyl inversion matrix
`Matrix.fromBlocks 0 1 (-1) 0 = -Matrix.J m R`. -/
theorem siegelUnipotent_bruhat_fromBlocks :
    siegelUnipotent (1 : Matrix m m R) * (siegelUnipotent (-1 : Matrix m m R))ᴴ *
      siegelUnipotent (1 : Matrix m m R) =
      Matrix.fromBlocks (0 : Matrix m m R) 1 (-1) 0 := by
  simp [siegelUnipotent_def, fromBlocks_conjTranspose, fromBlocks_multiply]

/-- Unipotent Bruhat factorization of `-Matrix.J m R`:
`siegelUnipotent 1 * (siegelUnipotent (-1))ᴴ * siegelUnipotent 1 = -Matrix.J m R`. -/
theorem siegelUnipotent_bruhat_neg_J :
    siegelUnipotent (1 : Matrix m m R) * (siegelUnipotent (-1 : Matrix m m R))ᴴ *
      siegelUnipotent (1 : Matrix m m R) = -Matrix.J m R := by
  rw [siegelUnipotent_bruhat_fromBlocks, neg_J_eq_fromBlocks]

/-- Unipotent Bruhat factorization of Mathlib's `Matrix.J m R = Matrix.fromBlocks 0 (-1) 1 0`:
`siegelUnipotent (-1) * (siegelUnipotent 1)ᴴ * siegelUnipotent (-1) = Matrix.J m R`. -/
theorem siegelUnipotent_bruhat_J :
    siegelUnipotent (-1 : Matrix m m R) * (siegelUnipotent (1 : Matrix m m R))ᴴ *
      siegelUnipotent (-1 : Matrix m m R) = Matrix.J m R := by
  simp [siegelUnipotent_def, Matrix.J, fromBlocks_conjTranspose, fromBlocks_multiply]

end SiegelCommRing

/-! ### Explicit Gaussian-integer positive and negative split skew-unitary witnesses -/

section GaussianWitnesses

/-- The explicit `2 × 2` Hermitian, non-symmetric matrix
$\begin{psmallmatrix} 1 & i \\ -i & 2 \end{psmallmatrix}$ over `GaussianInt`. -/
private def gaussianHermitianWitness : Matrix (Fin 2) (Fin 2) GaussianInt :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 else Zsqrtd.sqrtd
    else
      if j = 0 then -Zsqrtd.sqrtd else 2

/-- Entrywise conditional definition of `gaussianHermitianWitness`. -/
private theorem gaussianHermitianWitness_def :
    gaussianHermitianWitness =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then 1 else Zsqrtd.sqrtd
        else
          if j = 0 then -Zsqrtd.sqrtd else 2 := rfl

/-- The `(0, 0)`-entry of `gaussianHermitianWitness` is `1`. -/
private theorem gaussianHermitianWitness_zero_zero : gaussianHermitianWitness 0 0 = 1 := rfl

/-- The `(0, 1)`-entry of `gaussianHermitianWitness` is `i` (`Zsqrtd.sqrtd`). -/
private theorem gaussianHermitianWitness_zero_one :
    gaussianHermitianWitness 0 1 = Zsqrtd.sqrtd := rfl

/-- The `(1, 0)`-entry of `gaussianHermitianWitness` is `-i` (`-Zsqrtd.sqrtd`). -/
private theorem gaussianHermitianWitness_one_zero :
    gaussianHermitianWitness 1 0 = -Zsqrtd.sqrtd := rfl

/-- The `(1, 1)`-entry of `gaussianHermitianWitness` is `2`. -/
private theorem gaussianHermitianWitness_one_one : gaussianHermitianWitness 1 1 = 2 := rfl

/-- The explicit `2 × 2` symmetric, non-Hermitian matrix
$\begin{psmallmatrix} 1 & i \\ i & 2 \end{psmallmatrix}$ over `GaussianInt`. -/
private def gaussianNonHermitianWitness : Matrix (Fin 2) (Fin 2) GaussianInt :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 else Zsqrtd.sqrtd
    else
      if j = 0 then Zsqrtd.sqrtd else 2

/-- Entrywise conditional definition of `gaussianNonHermitianWitness`. -/
private theorem gaussianNonHermitianWitness_def :
    gaussianNonHermitianWitness =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then 1 else Zsqrtd.sqrtd
        else
          if j = 0 then Zsqrtd.sqrtd else 2 := rfl

/-- The `(0, 0)`-entry of `gaussianNonHermitianWitness` is `1`. -/
private theorem gaussianNonHermitianWitness_zero_zero :
    gaussianNonHermitianWitness 0 0 = 1 := rfl

/-- The `(0, 1)`-entry of `gaussianNonHermitianWitness` is `i` (`Zsqrtd.sqrtd`). -/
private theorem gaussianNonHermitianWitness_zero_one :
    gaussianNonHermitianWitness 0 1 = Zsqrtd.sqrtd := rfl

/-- The `(1, 0)`-entry of `gaussianNonHermitianWitness` is `i` (`Zsqrtd.sqrtd`). -/
private theorem gaussianNonHermitianWitness_one_zero :
    gaussianNonHermitianWitness 1 0 = Zsqrtd.sqrtd := rfl

/-- The `(1, 1)`-entry of `gaussianNonHermitianWitness` is `2`. -/
private theorem gaussianNonHermitianWitness_one_one :
    gaussianNonHermitianWitness 1 1 = 2 := rfl

/-- `gaussianHermitianWitness` is Hermitian over `GaussianInt`. -/
private theorem isHermitian_gaussianHermitianWitness : gaussianHermitianWitness.IsHermitian := by
  rw [IsHermitian.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, gaussianHermitianWitness_zero_zero,
    gaussianHermitianWitness_zero_one, gaussianHermitianWitness_one_zero,
    gaussianHermitianWitness_one_one, star_one, star_neg, star_ofNat]
  refine ⟨⟨trivial, ?_⟩, ?_, trivial⟩ <;> ext <;> simp

/-- `gaussianHermitianWitness` is not symmetric (`b_+ᵀ ≠ b_+`), witnessing that complex
conjugation on `GaussianInt` is genuinely nontrivial. -/
private theorem not_isSymm_gaussianHermitianWitness : ¬ gaussianHermitianWitness.IsSymm := by
  intro h
  have h01 : gaussianHermitianWitness 1 0 = gaussianHermitianWitness 0 1 := h.apply 0 1
  have him := congr_arg Zsqrtd.im h01
  simp [gaussianHermitianWitness_one_zero, gaussianHermitianWitness_zero_one] at him

/-- The Siegel unipotent matrix `siegelUnipotent gaussianHermitianWitness` is split
skew-unitary. -/
private theorem isSplitSkewUnitary_siegelUnipotent_gaussianHermitianWitness :
    IsSplitSkewUnitary (siegelUnipotent gaussianHermitianWitness) :=
  isSplitSkewUnitary_siegelUnipotent_iff.mpr isHermitian_gaussianHermitianWitness

/-- `gaussianNonHermitianWitness` is symmetric (`b_-ᵀ = b_-`). -/
private theorem isSymm_gaussianNonHermitianWitness : gaussianNonHermitianWitness.IsSymm := by
  rw [IsSymm.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two, gaussianNonHermitianWitness_zero_zero,
    gaussianNonHermitianWitness_zero_one, gaussianNonHermitianWitness_one_zero,
    gaussianNonHermitianWitness_one_one]

/-- `gaussianNonHermitianWitness` is not Hermitian over `GaussianInt`. -/
private theorem not_isHermitian_gaussianNonHermitianWitness :
    ¬ gaussianNonHermitianWitness.IsHermitian := by
  intro h
  have h01 : star (gaussianNonHermitianWitness 1 0) = gaussianNonHermitianWitness 0 1 :=
    h.apply 0 1
  have him := congr_arg Zsqrtd.im h01
  simp [gaussianNonHermitianWitness_one_zero, gaussianNonHermitianWitness_zero_one] at him

/-- The Siegel unipotent matrix `siegelUnipotent gaussianNonHermitianWitness` is not split
skew-unitary. -/
private theorem not_isSplitSkewUnitary_siegelUnipotent_gaussianNonHermitianWitness :
    ¬ IsSplitSkewUnitary (siegelUnipotent gaussianNonHermitianWitness) :=
  mt isSplitSkewUnitary_siegelUnipotent_iff.mp not_isHermitian_gaussianNonHermitianWitness

/-- Positive `2 × 2` Gaussian-integer unipotent witness for
`PaperLib.Matrix.IsSplitSkewUnitary`. -/
private theorem exists_isSplitSkewUnitary_siegelUnipotent :
    ∃ b : Matrix (Fin 2) (Fin 2) GaussianInt, IsSplitSkewUnitary (siegelUnipotent b) :=
  ⟨gaussianHermitianWitness, isSplitSkewUnitary_siegelUnipotent_gaussianHermitianWitness⟩

/-- Negative `2 × 2` Gaussian-integer unipotent witness refuting
`PaperLib.Matrix.IsSplitSkewUnitary`. -/
private theorem exists_not_isSplitSkewUnitary_siegelUnipotent :
    ∃ b : Matrix (Fin 2) (Fin 2) GaussianInt, ¬ IsSplitSkewUnitary (siegelUnipotent b) :=
  ⟨gaussianNonHermitianWitness,
    not_isSplitSkewUnitary_siegelUnipotent_gaussianNonHermitianWitness⟩

/-- Positive nontrivial witness for `PaperLib.Matrix.IsSplitSkewUnitary` on `Fin 2 ⊕ Fin 2` over
`GaussianInt`. -/
private theorem exists_isSplitSkewUnitary :
    ∃ g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) GaussianInt, IsSplitSkewUnitary g :=
  ⟨siegelUnipotent gaussianHermitianWitness,
    isSplitSkewUnitary_siegelUnipotent_gaussianHermitianWitness⟩

/-- Negative nontrivial witness for `PaperLib.Matrix.IsSplitSkewUnitary` on `Fin 2 ⊕ Fin 2` over
`GaussianInt`. -/
private theorem exists_not_isSplitSkewUnitary :
    ∃ g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) GaussianInt, ¬ IsSplitSkewUnitary g :=
  ⟨siegelUnipotent gaussianNonHermitianWitness,
    not_isSplitSkewUnitary_siegelUnipotent_gaussianNonHermitianWitness⟩

end GaussianWitnesses

end PaperLib.Matrix
