module

public import PaperLib.LinearAlgebra.Charpoly.Algebraic
public import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Kronecker-Sum Spectra, Zero-Row-Sum Quotients, and Transverse Hurwitz Stability

This module develops spectral decompositions and transverse stability criteria for Kronecker sums
`Matrix.kroneckerSum A B = A ⊗ₖ 1 + 1 ⊗ₖ B` over integral domains, fields, and `ℝ`/`ℂ`, extending
`PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits` and
`PaperLib.LinearAlgebra.Charpoly.Algebraic`:

1. **Reindexing, negation, constant vectors, and tensor eigenvectors**: reindexing invariance
   `Matrix.kroneckerSum_reindex`, negation compatibility `Matrix.neg_kroneckerSum`, action on the
   all-ones vector `Matrix.kroneckerSum_mulVec_one`, and direct eigenvector containment
   `Matrix.add_mem_spectrum_kroneckerSum` over arbitrary fields without splitting assumptions.
2. **Split root multisets, multiplicities, and set spectra**: exact root multiset
   `Matrix.roots_charpoly_kroneckerSum_of_splits`, splitting preservation, root multiplicity
   formulas, set-spectrum equality `Matrix.spectrum_kroneckerSum_of_splits`, and specializations to
   algebraically closed fields, Hermitian/`IsSymm` matrices, and complexified real matrices.
3. **Zero-row-sum quotients and transverse Hurwitz stability**: the real transverse stability
   predicate `Matrix.IsTransverseHurwitz` (requiring simple eigenvalue `0` and `z.re < 0` on all
   nonzero complex eigenvalues), equivalence with `(-M).PosSemidef ∧ M.charpoly.roots.count 0 = 1`
   for real symmetric matrices, quotient characteristic-polynomial factorization
   `M.charpoly = X * mapQ.charpoly` when `M *ᵥ 1 = 0`, and the bidirectional factorization theorem
   `Matrix.isTransverseHurwitz_kroneckerSum_iff` assuming `0 ∈ spectrum ℝ A` and
   `0 ∈ spectrum ℝ B`.
4. **Positive and sharpness witnesses**: concrete `Fin 2` Laplacian stability witness together with
   real-spectrum non-splitting, shifted-spectrum converse failure, and multiplicity-two sharpness
   counterexamples.

## Main declarations

* `Matrix.kroneckerSum_reindex`, `Matrix.neg_kroneckerSum`, `Matrix.kroneckerSum_mulVec_one`,
  `Matrix.kroneckerSum_mulVec_one_eq_zero`, `Matrix.add_mem_spectrum_kroneckerSum`:
  reindexing, constant-vector action, and tensor eigenvector spectrum containment.
* `Matrix.splits_charpoly_kroneckerSum`, `Matrix.roots_charpoly_kroneckerSum_of_splits`,
  `Matrix.mem_roots_charpoly_kroneckerSum_iff`,
  `Matrix.count_roots_charpoly_kroneckerSum_of_splits`,
  `Matrix.mul_count_le_count_roots_charpoly_kroneckerSum_of_splits`,
  `Matrix.spectrum_kroneckerSum_of_splits`, `Matrix.spectrum_kroneckerSum_of_isAlgClosed`,
  `Matrix.spectrum_kroneckerSum_map_complex`, `Matrix.spectrum_kroneckerSum_of_isHermitian`,
  `Matrix.spectrum_kroneckerSum_real_of_isSymm`: split root-multiset and spectrum-sum formulas.
* `Matrix.PosSemidef.kroneckerSum`, `Matrix.posSemidef_neg_kroneckerSum`,
  `Matrix.IsSymm.posSemidef_neg_iff_forall_mem_roots`: positive semidefiniteness of Kronecker sums
  and symmetric root-sign characterization.
* `Matrix.IsTransverseHurwitz`, `Matrix.isTransverseHurwitz_def`, `Matrix.isTransverseHurwitz_iff`,
  `Matrix.IsTransverseHurwitz.zero_mem_spectrum`, `Matrix.IsTransverseHurwitz.nonempty`,
  `Matrix.isTransverseHurwitz_reindex_iff`, `Matrix.IsSymm.isTransverseHurwitz_iff`,
  `Matrix.constSubmodule`, `Matrix.constSubmodule_def`, `Matrix.instIsClosedConstSubmodule`,
  `Matrix.comap_constSubmodule_of_mulVec_one`,
  `Matrix.charpoly_eq_X_mul_charpoly_mapQ_of_mulVec_one`,
  `Matrix.isTransverseHurwitz_iff_forall_mapQ`, `Matrix.IsTransverseHurwitz.kroneckerSum`,
  `Matrix.isTransverseHurwitz_kroneckerSum_iff`,
  `Matrix.isTransverseHurwitz_kroneckerSum_iff_of_mulVec_one`,
  `Matrix.posSemidef_neg_kroneckerSum_and_count_zero_iff`: transverse Hurwitz stability theory.
* `Matrix.exists_isTransverseHurwitz_kroneckerSum_fin_two_witness`,
  `Matrix.exists_spectrum_real_kroneckerSum_ne_add_non_splits`,
  `Matrix.exists_isTransverseHurwitz_kroneckerSum_not_factors`,
  `Matrix.exists_mulVec_one_not_isTransverseHurwitz_fin_two`: concrete positive and sharpness
  witnesses.
-/

@[expose] public section

namespace Matrix

open Polynomial
open scoped Kronecker

/-! ### 1. Reindexing, constant vectors, and tensor eigenvectors -/

section BasicOperations

/-- Reindexing both factors of a Kronecker sum along equivalences `e₁` and `e₂` coincides with
reindexing `A.kroneckerSum B` along `e₁.prodCongr e₂`. -/
theorem kroneckerSum_reindex {m m' n n' R : Type*} [Semiring R]
    [DecidableEq m] [DecidableEq m'] [DecidableEq n] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m m R) (B : Matrix n n R) :
    (A.reindex e₁ e₁).kroneckerSum (B.reindex e₂ e₂) =
      (A.kroneckerSum B).reindex (e₁.prodCongr e₂) (e₁.prodCongr e₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [kroneckerSum_apply]

/-- Negating a Kronecker sum negates both summand matrices. -/
@[simp, grind =]
theorem neg_kroneckerSum {m n R : Type*} [Ring R] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    -(A.kroneckerSum B) = (-A).kroneckerSum (-B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases hi : i₁ = j₁ <;> by_cases hj : i₂ = j₂ <;>
    simp [kroneckerSum_apply, hi, hj, add_comm]

/-- Acting by `A.kroneckerSum B` on the all-ones vector `1` adds the row sums of `A` and `B`. -/
theorem kroneckerSum_mulVec_one {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (ij : m × n) :
    (A.kroneckerSum B *ᵥ 1) ij = (A *ᵥ 1) ij.1 + (B *ᵥ 1) ij.2 := by
  have hone : (1 : m × n → R) = fun p ↦ (1 : m → R) p.1 * (1 : n → R) p.2 := by
    ext p
    simp
  rw [hone, kroneckerSum_mulVec_mul]
  simp

/-- If both `A` and `B` annihilate the all-ones vector `1`, so does `A.kroneckerSum B`. -/
theorem kroneckerSum_mulVec_one_eq_zero {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m R} {B : Matrix n n R} (hA : A *ᵥ 1 = 0) (hB : B *ᵥ 1 = 0) :
    A.kroneckerSum B *ᵥ 1 = 0 := by
  ext ij
  simp [kroneckerSum_mulVec_one, hA, hB]

private lemma prod_mul_ne_zero_of_ne_zero {m n R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    {u : m → R} {v : n → R} (hu : u ≠ 0) (hv : v ≠ 0) :
    (fun ij : m × n ↦ u ij.1 * v ij.2) ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  exact Function.ne_iff.mpr ⟨(i₀, j₀), mul_ne_zero hi₀ hj₀⟩

/-- Over any field `K` (without splitting hypotheses), if `α ∈ spectrum K A` and
`β ∈ spectrum K B`, then `α + β ∈ spectrum K (A.kroneckerSum B)`. -/
theorem add_mem_spectrum_kroneckerSum {m n K : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix m m K} {B : Matrix n n K} {α β : K}
    (hα : α ∈ spectrum K A) (hβ : β ∈ spectrum K B) :
    α + β ∈ spectrum K (A.kroneckerSum B) := by
  rw [mem_spectrum_iff_exists_mulVec_eq_smul] at hα hβ ⊢
  obtain ⟨u, hu, hAu⟩ := hα
  obtain ⟨v, hv, hBv⟩ := hβ
  exact ⟨fun ij ↦ u ij.1 * v ij.2, prod_mul_ne_zero_of_ne_zero hu hv,
    kroneckerSum_mulVec_mul_of_mulVec_eq_smul hAu hBv⟩

end BasicOperations

/-! ### 2. Split root multisets, multiplicities, and set spectra -/

section SplitSpectrum

private lemma map_kroneckerSum_ringHom {m n R S : Type*} [Semiring R] [Semiring S]
    [DecidableEq m] [DecidableEq n] (φ : R →+* S) (A : Matrix m m R) (B : Matrix n n R) :
    (A.kroneckerSum B).map φ = (A.map φ).kroneckerSum (B.map φ) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp [kroneckerSum_apply, apply_ite φ]

variable {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

section Domain
variable [CommRing K] [IsDomain K]

/-- Over an integral domain `K`, if `A.charpoly` and `B.charpoly` split, then
`(A.kroneckerSum B).charpoly` also splits over `K`. -/
theorem splits_charpoly_kroneckerSum {A : Matrix m m K} {B : Matrix n n K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) :
    (A.kroneckerSum B).charpoly.Splits := by
  rw [charpoly_kroneckerSum_of_splits hA hB]
  refine Splits.multisetProd fun p hp ↦ ?_
  obtain ⟨_, -, rfl⟩ := Multiset.mem_map.mp hp
  exact Splits.X_sub_C _

/-- Over an integral domain `K`, if `A.charpoly` and `B.charpoly` split, then the root multiset of
`(A.kroneckerSum B).charpoly` equals
`(A.charpoly.roots ×ˢ B.charpoly.roots).map (fun pq ↦ pq.1 + pq.2)`. -/
theorem roots_charpoly_kroneckerSum_of_splits {A : Matrix m m K} {B : Matrix n n K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) :
    (A.kroneckerSum B).charpoly.roots =
      (A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq ↦ pq.1 + pq.2 := by
  rw [charpoly_kroneckerSum_of_splits hA hB]
  have hprod :
      ((A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq ↦ X - C (pq.1 + pq.2)) =
        ((A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq ↦ pq.1 + pq.2).map
          fun μ ↦ X - C μ := by
    rw [Multiset.map_map]
    rfl
  rw [hprod, roots_multiset_prod_X_sub_C]

/-- Characterization of roots of `(A.kroneckerSum B).charpoly` when both factors split over an
integral domain `K`. -/
theorem mem_roots_charpoly_kroneckerSum_iff {A : Matrix m m K} {B : Matrix n n K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) {μ : K} :
    μ ∈ (A.kroneckerSum B).charpoly.roots ↔
      ∃ α ∈ A.charpoly.roots, ∃ β ∈ B.charpoly.roots, α + β = μ := by
  rw [roots_charpoly_kroneckerSum_of_splits hA hB, Multiset.mem_map]
  simp only [Multiset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩

/-- Exact algebraic multiplicity formula for `μ` as a root of `(A.kroneckerSum B).charpoly` over
an integral domain `K` when `A.charpoly` and `B.charpoly` split. -/
theorem count_roots_charpoly_kroneckerSum_of_splits [DecidableEq K]
    {A : Matrix m m K} {B : Matrix n n K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) (μ : K) :
    (A.kroneckerSum B).charpoly.roots.count μ =
      (A.charpoly.roots.map fun α ↦ B.charpoly.roots.count (μ - α)).sum := by
  rw [roots_charpoly_kroneckerSum_of_splits hA hB]
  induction A.charpoly.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.count_add, ih, Multiset.map_cons,
      Multiset.sum_cons, Multiset.map_map]
    congr 1
    have hsingle : ∀ m : Multiset K,
        (m.map (fun b ↦ (fun pq : K × K ↦ pq.1 + pq.2) (a, b))).count μ = m.count (μ - a) := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons b t iht =>
        simp only [Multiset.map_cons, Multiset.count_cons, iht]
        simp [eq_sub_iff_add_eq', eq_comm]
    exact hsingle B.charpoly.roots

/-- Lower bound on the root multiplicity of `α + β` in `(A.kroneckerSum B).charpoly` via the
product of the multiplicities of `α` in `A.charpoly` and `β` in `B.charpoly`. -/
theorem mul_count_le_count_roots_charpoly_kroneckerSum_of_splits [DecidableEq K]
    {A : Matrix m m K} {B : Matrix n n K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) (α β : K) :
    A.charpoly.roots.count α * B.charpoly.roots.count β ≤
      (A.kroneckerSum B).charpoly.roots.count (α + β) := by
  rw [count_roots_charpoly_kroneckerSum_of_splits hA hB]
  have hle : Multiset.replicate (A.charpoly.roots.count α) α ≤ A.charpoly.roots :=
    Multiset.le_iff_count.mpr fun x ↦ by
      rw [Multiset.count_replicate]
      split_ifs with hx
      · subst hx; exact le_rfl
      · exact Nat.zero_le _
  obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp hle
  conv_rhs => rw [hs]
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    smul_eq_mul, add_sub_cancel_left]
  exact Nat.le_add_right _ _

end Domain

section FieldSpectrum
variable [Field K]

/-- Over a field `K`, if `A.charpoly` and `B.charpoly` split, then the spectrum of
`A.kroneckerSum B` equals the pointwise sum `spectrum K A + spectrum K B`. -/
theorem spectrum_kroneckerSum_of_splits {A : Matrix m m K} {B : Matrix n n K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) :
    spectrum K (A.kroneckerSum B) =
      {z : K | ∃ α ∈ spectrum K A, ∃ β ∈ spectrum K B, α + β = z} := by
  ext z
  constructor
  · intro hz
    rw [mem_spectrum_iff_isRoot_charpoly] at hz
    have hz_mem : z ∈ (A.kroneckerSum B).charpoly.roots :=
      mem_roots'.mpr ⟨(charpoly_monic _).ne_zero, hz⟩
    obtain ⟨α, hα, β, hβ, rfl⟩ := (mem_roots_charpoly_kroneckerSum_iff hA hB).mp hz_mem
    exact ⟨α, mem_spectrum_iff_isRoot_charpoly.mpr (isRoot_of_mem_roots hα),
      β, mem_spectrum_iff_isRoot_charpoly.mpr (isRoot_of_mem_roots hβ), rfl⟩
  · rintro ⟨α, hα, β, hβ, rfl⟩
    exact add_mem_spectrum_kroneckerSum hα hβ

/-- Over an algebraically closed field `K`, the spectrum of `A.kroneckerSum B` equals the
pointwise sum `spectrum K A + spectrum K B`. -/
theorem spectrum_kroneckerSum_of_isAlgClosed [IsAlgClosed K]
    (A : Matrix m m K) (B : Matrix n n K) :
    spectrum K (A.kroneckerSum B) =
      {z : K | ∃ α ∈ spectrum K A, ∃ β ∈ spectrum K B, α + β = z} :=
  spectrum_kroneckerSum_of_splits (IsAlgClosed.splits _) (IsAlgClosed.splits _)

end FieldSpectrum

/-- For arbitrary real square matrices `A` and `B` (without symmetry assumptions), the complex
spectrum of `(A.kroneckerSum B).map (algebraMap ℝ ℂ)` equals the pointwise sum of the complex
spectra of `A` and `B`. -/
theorem spectrum_kroneckerSum_map_complex (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    spectrum ℂ ((A.kroneckerSum B).map (algebraMap ℝ ℂ)) =
      {z : ℂ | ∃ α ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)),
        ∃ β ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)), α + β = z} := by
  rw [map_kroneckerSum_ringHom]
  exact spectrum_kroneckerSum_of_isAlgClosed _ _

/-- Over `ℝ` or `ℂ`, the spectrum of the Kronecker sum of two Hermitian matrices equals the
pointwise sum of their spectra. -/
theorem spectrum_kroneckerSum_of_isHermitian {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectrum 𝕜 (A.kroneckerSum B) =
      {z : 𝕜 | ∃ α ∈ spectrum 𝕜 A, ∃ β ∈ spectrum 𝕜 B, α + β = z} :=
  spectrum_kroneckerSum_of_splits hA.splits_charpoly hB.splits_charpoly

/-- Over `ℝ`, the real spectrum of the Kronecker sum of two symmetric matrices equals the
pointwise sum of their real spectra. -/
theorem spectrum_kroneckerSum_real_of_isSymm {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    spectrum ℝ (A.kroneckerSum B) =
      {x : ℝ | ∃ α ∈ spectrum ℝ A, ∃ β ∈ spectrum ℝ B, α + β = x} :=
  spectrum_kroneckerSum_of_isHermitian
    (isHermitian_iff_isSymm.mpr hA) (isHermitian_iff_isSymm.mpr hB)

end SplitSpectrum

/-! ### 3. Zero-row-sum quotients and transverse Hurwitz stability -/

section TransverseStability

section PosSemidefSection

section RCLikePosSemidef
open scoped ComplexOrder

/-- Over `ℝ` or `ℂ`, the Kronecker sum of two positive-semidefinite matrices is positive
semidefinite. -/
theorem PosSemidef.kroneckerSum {m n 𝕜 : Type*} [Finite m] [DecidableEq m]
    [Finite n] [DecidableEq n] [RCLike 𝕜] {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A.kroneckerSum B).PosSemidef := by
  have _instm : Fintype m := Fintype.ofFinite m
  have _instn : Fintype n := Fintype.ofFinite n
  have hH : (A.kroneckerSum B).IsHermitian := hA.isHermitian.kroneckerSum hB.isHermitian
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro k
  have hk_root : RCLike.ofReal (hH.eigenvalues k) ∈ (A.kroneckerSum B).charpoly.roots := by
    rw [hH.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
  obtain ⟨α, hα, β, hβ, hsum⟩ :=
    (mem_roots_charpoly_kroneckerSum_iff hA.isHermitian.splits_charpoly
      hB.isHermitian.splits_charpoly).mp hk_root
  rw [hA.isHermitian.roots_charpoly_eq_eigenvalues] at hα
  rw [hB.isHermitian.roots_charpoly_eq_eigenvalues] at hβ
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hα
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hβ
  simp only [Function.comp_apply, ← map_add] at hsum
  rw [← RCLike.ofReal_injective hsum]
  exact add_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)

/-- Over `ℝ` or `ℂ`, if `-A` and `-B` are positive semidefinite, then `-(A.kroneckerSum B)` is
positive semidefinite. -/
theorem posSemidef_neg_kroneckerSum {m n 𝕜 : Type*} [Finite m] [DecidableEq m]
    [Finite n] [DecidableEq n] [RCLike 𝕜] {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : (-A).PosSemidef) (hB : (-B).PosSemidef) : (-(A.kroneckerSum B)).PosSemidef := by
  rw [neg_kroneckerSum]
  exact hA.kroneckerSum hB

end RCLikePosSemidef

/-- A real symmetric matrix `M` has `(-M).PosSemidef` if and only if every root of `M.charpoly` is
nonpositive (`≤ 0`). -/
theorem IsSymm.posSemidef_neg_iff_forall_mem_roots {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.IsSymm) :
    (-M).PosSemidef ↔ ∀ r ∈ M.charpoly.roots, r ≤ 0 := by
  have hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  have hHneg : (-M).IsHermitian := hH.neg
  constructor
  · intro hneg r hr
    rw [hH.roots_charpoly_eq_eigenvalues] at hr
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hr
    have hquad : 0 ≤ star ⇑(hH.eigenvectorBasis i) ⬝ᵥ ((-M) *ᵥ ⇑(hH.eigenvectorBasis i)) :=
      hneg.dotProduct_mulVec_nonneg ⇑(hH.eigenvectorBasis i)
    have heig : (-M) *ᵥ ⇑(hH.eigenvectorBasis i) = (-hH.eigenvalues i) • ⇑(hH.eigenvectorBasis i) :=
      by rw [neg_mulVec, hH.mulVec_eigenvectorBasis, neg_smul]
    have hnorm : (⇑(hH.eigenvectorBasis i) ⬝ᵥ ⇑(hH.eigenvectorBasis i)) = 1 := by
      have hi := (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) i i
      simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
      exact hi
    rw [heig, star_trivial, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hquad
    exact neg_nonneg.mp hquad
  · intro hle
    rw [hHneg.posSemidef_iff_eigenvalues_nonneg]
    intro i
    have hspec : hHneg.eigenvalues i ∈ spectrum ℝ (-M) := by
      rw [hHneg.spectrum_real_eq_range_eigenvalues]
      exact ⟨i, rfl⟩
    obtain ⟨v, hv, hv_eq⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hspec
    have hMv : M *ᵥ v = (-hHneg.eigenvalues i) • v := by
      have := congrArg Neg.neg hv_eq
      simpa [neg_mulVec, neg_smul] using this
    have hspecM : -hHneg.eigenvalues i ∈ spectrum ℝ M :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hMv⟩
    have hroot : -hHneg.eigenvalues i ∈ M.charpoly.roots :=
      mem_roots'.mpr ⟨(charpoly_monic M).ne_zero, mem_spectrum_iff_isRoot_charpoly.mp hspecM⟩
    exact neg_nonpos.mp (hle _ hroot)

end PosSemidefSection

section TransverseHurwitzDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `M : Matrix ι ι ℝ` is **transversely Hurwitz stable** if `0` is a simple
root of `M.charpoly` and every nonzero complex root `z : ℂ` of `M.charpoly` satisfies `z.re < 0`.
-/
def IsTransverseHurwitz (M : Matrix ι ι ℝ) : Prop :=
  M.charpoly.rootMultiplicity 0 = 1 ∧
    ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → z ≠ 0 → z.re < 0

/-- Definitional unfolding of `Matrix.IsTransverseHurwitz`. -/
theorem isTransverseHurwitz_def (M : Matrix ι ι ℝ) :
    M.IsTransverseHurwitz =
      (M.charpoly.rootMultiplicity 0 = 1 ∧
        ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → z ≠ 0 → z.re < 0) :=
  rfl

/-- Characterization of `Matrix.IsTransverseHurwitz`. -/
@[grind =]
theorem isTransverseHurwitz_iff {M : Matrix ι ι ℝ} :
    M.IsTransverseHurwitz ↔
      M.charpoly.rootMultiplicity 0 = 1 ∧
        ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → z ≠ 0 → z.re < 0 :=
  Iff.rfl

/-- If `M` is transversely Hurwitz stable, then `0 ∈ spectrum ℝ M`. -/
theorem IsTransverseHurwitz.zero_mem_spectrum {M : Matrix ι ι ℝ} (hM : M.IsTransverseHurwitz) :
    (0 : ℝ) ∈ spectrum ℝ M := by
  rw [mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.rootMultiplicity_pos (charpoly_monic M).ne_zero, hM.1]
  exact Nat.one_pos

/-- Any transversely Hurwitz stable matrix acts on a nonempty index type `ι`. -/
theorem IsTransverseHurwitz.nonempty {M : Matrix ι ι ℝ} (hM : M.IsTransverseHurwitz) :
    Nonempty ι := by
  have hpos : 0 < M.charpoly.natDegree := by
    by_contra h0
    have hdeg : M.charpoly.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have h1 : M.charpoly = 1 := Polynomial.eq_one_of_monic_natDegree_zero (charpoly_monic M) hdeg
    have hmult := hM.1
    rw [h1, ← Polynomial.C_1, Polynomial.rootMultiplicity_C] at hmult
    exact one_ne_zero hmult.symm
  rw [charpoly_natDegree_eq_dim] at hpos
  exact Fintype.card_pos_iff.mp hpos

/-- Reindexing along an equivalence `e : ι ≃ κ` preserves and reflects `Matrix.IsTransverseHurwitz`.
-/
theorem isTransverseHurwitz_reindex_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    (M.reindex e e).IsTransverseHurwitz ↔ M.IsTransverseHurwitz := by
  simp only [isTransverseHurwitz_iff, charpoly_reindex]

/-- A real symmetric matrix `M` is transversely Hurwitz stable if and only if `-M` is positive
semidefinite and `0` is a simple root of `M.charpoly`. -/
theorem IsSymm.isTransverseHurwitz_iff {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.IsTransverseHurwitz ↔ (-M).PosSemidef ∧ M.charpoly.roots.count 0 = 1 := by
  have hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  have hspl : M.charpoly.Splits := hH.splits_charpoly
  have hiff := IsSymm.posSemidef_neg_iff_forall_mem_roots hM
  rw [isTransverseHurwitz_def, hiff, Polynomial.count_roots]
  constructor
  · rintro ⟨hm, hlt⟩
    refine ⟨fun r hr ↦ ?_, hm⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · exact le_rfl
    · have hza : Polynomial.aeval (r : ℂ) M.charpoly = 0 := by
        change Polynomial.aeval (algebraMap ℝ ℂ r) M.charpoly = 0
        rw [Polynomial.aeval_algebraMap_apply]
        change algebraMap ℝ ℂ (M.charpoly.eval r) = 0
        rw [isRoot_of_mem_roots hr, map_zero]
      have hre : ((r : ℂ)).re < 0 := hlt (r : ℂ) hza (Complex.ofReal_ne_zero.mpr hr0)
      simpa using hre.le
  · rintro ⟨hle, hm⟩
    refine ⟨hm, fun z hz hz0 ↦ ?_⟩
    have hmap_root : (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z := by
      simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hz
    have hz_mem : z ∈ (M.charpoly.map (algebraMap ℝ ℂ)).roots :=
      mem_roots'.mpr ⟨(Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr
        (charpoly_monic M).ne_zero, hmap_root⟩
    rw [hspl.roots_map_of_injective (algebraMap ℝ ℂ).injective, Multiset.mem_map] at hz_mem
    obtain ⟨r, hr, rfl⟩ := hz_mem
    have hr0 : r ≠ 0 := fun hr0 ↦ hz0 (by simp [hr0])
    simpa using lt_of_le_of_ne (hle r hr) hr0

end TransverseHurwitzDefs

section QuotientFactorization

/-- The 1-dimensional subspace `K ∙ (1 : ι → K)` of constant vectors. -/
def constSubmodule (K ι : Type*) [CommRing K] : Submodule K (ι → K) :=
  Submodule.span K {(1 : ι → K)}

/-- Definitional unfolding of `Matrix.constSubmodule`. -/
theorem constSubmodule_def (K ι : Type*) [CommRing K] :
    constSubmodule K ι = Submodule.span K {(1 : ι → K)} :=
  rfl

/-- The 1-dimensional constant-vector subspace `Matrix.constSubmodule K ι` is closed in `ι → K`
over any complete nontrivially normed field `K`. -/
instance instIsClosedConstSubmodule {K ι : Type*}
    [NontriviallyNormedField K] [CompleteSpace K] :
    IsClosed (constSubmodule K ι : Set (ι → K)) := by
  have _ : FiniteDimensional K (constSubmodule K ι) :=
    Module.Finite.of_fg ⟨{(1 : ι → K)}, by simp [constSubmodule_def]⟩
  exact Submodule.isClosed_of_finiteDimensional _

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- When `M *ᵥ 1 = 0`, the constant subspace `constSubmodule K ι` is `M.mulVecLin`-invariant. -/
theorem comap_constSubmodule_of_mulVec_one {M : Matrix ι ι K} (h1 : M *ᵥ 1 = 0) :
    constSubmodule K ι ≤ (constSubmodule K ι).comap M.mulVecLin := by
  rw [constSubmodule, Submodule.span_le]
  rintro _ rfl
  simp [h1]

/-- For a matrix `M : Matrix ι ι K` on a nonempty finite index type satisfying `M *ᵥ 1 = 0`, the
characteristic polynomial factors as `X * Q.charpoly`, where `Q` is the induced endomorphism on the
quotient `(ι → K) ⧸ constSubmodule K ι`. -/
theorem charpoly_eq_X_mul_charpoly_mapQ_of_mulVec_one [Nonempty ι] {M : Matrix ι ι K}
    (h1 : M *ᵥ 1 = 0) :
    M.charpoly = Polynomial.X *
      ((constSubmodule K ι).mapQ (constSubmodule K ι) M.mulVecLin
        (comap_constSubmodule_of_mulVec_one h1)).charpoly := by
  let S := constSubmodule K ι
  have hinv := comap_constSubmodule_of_mulVec_one h1
  let fS : Module.End K S := M.mulVecLin.restrict hinv
  let fQ : Module.End K ((ι → K) ⧸ S) := S.mapQ S M.mulVecLin hinv
  have hfS_zero : fS = 0 := by
    ext ⟨x, hx⟩ i
    have hx' : x ∈ Submodule.span K {(1 : ι → K)} := hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx'
    change (M *ᵥ (c • (1 : ι → K))) i = 0
    rw [mulVec_smul, h1, smul_zero]
    rfl
  have h1ne : (1 : ι → K) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Function.ne_iff.mpr ⟨i₀, one_ne_zero⟩
  have hfin : Module.finrank K S = 1 := finrank_span_singleton h1ne
  have hfS_char : fS.charpoly = Polynomial.X := by
    rw [hfS_zero, LinearMap.charpoly_zero, hfin, pow_one]
  have hN : M.mulVecLin ∘ₗ S.subtype = S.subtype ∘ₗ fS := by
    ext x
    rfl
  have hQ : S.mkQ ∘ₗ M.mulVecLin = fQ ∘ₗ S.mkQ := by
    ext x
    rfl
  have hex := LinearMap.charpoly_eq_mul_of_exact S.injective_subtype
    (Submodule.Quotient.mk_surjective S) (LinearMap.exact_subtype_mkQ S) hN hQ
  rw [← hfS_char, ← charpoly_mulVecLin]
  exact hex

/-- When `M *ᵥ 1 = 0` on a nonempty finite index type, `M` is transversely Hurwitz stable if and
only if every complex root of the induced quotient operator on `(ι → ℝ) ⧸ constSubmodule ℝ ι` has
strictly negative real part. -/
theorem isTransverseHurwitz_iff_forall_mapQ [Nonempty ι] {M : Matrix ι ι ℝ} (h1 : M *ᵥ 1 = 0) :
    M.IsTransverseHurwitz ↔
      ∀ z : ℂ, Polynomial.aeval z
        ((constSubmodule ℝ ι).mapQ (constSubmodule ℝ ι) M.mulVecLin
          (comap_constSubmodule_of_mulVec_one h1)).charpoly = 0 → z.re < 0 := by
  set Q := (constSubmodule ℝ ι).mapQ (constSubmodule ℝ ι) M.mulVecLin
    (comap_constSubmodule_of_mulVec_one h1)
  have hfac := charpoly_eq_X_mul_charpoly_mapQ_of_mulVec_one h1
  change M.charpoly = Polynomial.X * Q.charpoly at hfac
  have hQ_ne : Q.charpoly ≠ 0 := Q.charpoly_monic.ne_zero
  have hX_rm : (Polynomial.X : ℝ[X]).rootMultiplicity 0 = 1 := by
    rw [← sub_zero (Polynomial.X : ℝ[X]), ← Polynomial.C_0,
      Polynomial.rootMultiplicity_X_sub_C_self]
  constructor
  · intro ⟨hm0, hlt⟩ z hz
    have hzM : Polynomial.aeval z M.charpoly = 0 := by
      rw [hfac, map_mul, hz, mul_zero]
    have hrm : M.charpoly.rootMultiplicity 0 = 1 + Q.charpoly.rootMultiplicity 0 := by
      rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hQ_ne), hX_rm]
    have hQ0 : Q.charpoly.rootMultiplicity 0 = 0 := by omega
    have hQ_not_root : Q.charpoly.eval 0 ≠ 0 := by
      rw [Polynomial.rootMultiplicity_eq_zero_iff] at hQ0
      intro hroot
      exact hQ_ne (hQ0 hroot)
    have hz0 : z ≠ 0 := by
      intro hz0
      subst hz0
      have h0 : Q.charpoly.eval 0 = 0 := by
        have hz' : algebraMap ℝ ℂ (Q.charpoly.eval 0) = 0 := by
          change algebraMap ℝ ℂ (Polynomial.aeval (0 : ℝ) Q.charpoly) = 0
          rw [← Polynomial.aeval_algebraMap_apply, map_zero]
          exact hz
        exact Complex.ofReal_eq_zero.mp hz'
      exact hQ_not_root h0
    exact hlt z hzM hz0
  · intro hlt
    have hQ_not_root : ¬ Q.charpoly.IsRoot 0 := by
      intro h0
      have hzc : Polynomial.aeval (0 : ℂ) Q.charpoly = 0 := by
        rw [← map_zero (algebraMap ℝ ℂ), Polynomial.aeval_algebraMap_apply]
        change algebraMap ℝ ℂ (Q.charpoly.eval 0) = 0
        rw [show Q.charpoly.eval 0 = 0 from h0, map_zero]
      have hlt0 := hlt 0 hzc
      norm_num at hlt0
    have hrm0 : Q.charpoly.rootMultiplicity 0 = 0 :=
      Polynomial.rootMultiplicity_eq_zero hQ_not_root
    have hm : M.charpoly.rootMultiplicity 0 = 1 := by
      rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hQ_ne),
        hX_rm, hrm0]
    refine ⟨hm, fun z hz hz0 ↦ ?_⟩
    rw [hfac, map_mul, Polynomial.aeval_X, mul_eq_zero] at hz
    exact hlt z (hz.resolve_left hz0)

end QuotientFactorization

section KroneckerTransverseEquivalence

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma rootMultiplicity_map_ofReal (p : ℝ[X]) (r : ℝ) :
    (p.map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) = p.rootMultiplicity r :=
  (Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective r).symm

private lemma count_roots_map_ofReal (p : ℝ[X]) (r : ℝ) :
    (p.map (algebraMap ℝ ℂ)).roots.count (r : ℂ) = p.rootMultiplicity r := by
  rw [Polynomial.count_roots, rootMultiplicity_map_ofReal]

private lemma aeval_complex_eq_zero_iff_mem_roots {p : ℝ[X]} (hp : p ≠ 0) (z : ℂ) :
    Polynomial.aeval z p = 0 ↔ z ∈ (p.map (algebraMap ℝ ℂ)).roots := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact ⟨fun hz ↦ mem_roots'.mpr ⟨(Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hp,
      hz⟩,
    fun hz ↦ isRoot_of_mem_roots hz⟩

/-- Forward transverse Hurwitz stability: if `A` and `B` are transversely Hurwitz stable, then
`A.kroneckerSum B` is transversely Hurwitz stable. -/
theorem IsTransverseHurwitz.kroneckerSum {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsTransverseHurwitz) (hB : B.IsTransverseHurwitz) :
    (A.kroneckerSum B).IsTransverseHurwitz := by
  let φ := algebraMap ℝ ℂ
  let Aℂ := A.map φ
  let Bℂ := B.map φ
  have hABℂ : (A.kroneckerSum B).map φ = Aℂ.kroneckerSum Bℂ :=
    map_kroneckerSum_ringHom φ A B
  have hA_spl : Aℂ.charpoly.Splits := IsAlgClosed.splits _
  have hB_spl : Bℂ.charpoly.Splits := IsAlgClosed.splits _
  have hA_ne : A.charpoly ≠ 0 := (charpoly_monic A).ne_zero
  have hB_ne : B.charpoly ≠ 0 := (charpoly_monic B).ne_zero
  have hAB_ne : (A.kroneckerSum B).charpoly ≠ 0 := (charpoly_monic _).ne_zero
  have hA_re : ∀ α ∈ Aℂ.charpoly.roots, α.re ≤ 0 ∧ (α ≠ 0 → α.re < 0) := by
    intro α hα
    have hza : Polynomial.aeval α A.charpoly = 0 := by
      refine (aeval_complex_eq_zero_iff_mem_roots hA_ne α).mpr ?_
      rw [← Matrix.charpoly_map]
      exact hα
    rcases eq_or_ne α 0 with rfl | hα0
    · exact ⟨le_rfl, fun h ↦ (h rfl).elim⟩
    · have hlt := hA.2 α hza hα0
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  have hB_re : ∀ β ∈ Bℂ.charpoly.roots, β.re ≤ 0 ∧ (β ≠ 0 → β.re < 0) := by
    intro β hβ
    have hzb : Polynomial.aeval β B.charpoly = 0 := by
      refine (aeval_complex_eq_zero_iff_mem_roots hB_ne β).mpr ?_
      rw [← Matrix.charpoly_map]
      exact hβ
    rcases eq_or_ne β 0 with rfl | hβ0
    · exact ⟨le_rfl, fun h ↦ (h rfl).elim⟩
    · have hlt := hB.2 β hzb hβ0
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  have hcount0 : (A.kroneckerSum B).charpoly.rootMultiplicity 0 = 1 := by
    rw [← count_roots_map_ofReal _ 0, Complex.ofReal_zero, ← Matrix.charpoly_map, hABℂ,
      count_roots_charpoly_kroneckerSum_of_splits hA_spl hB_spl]
    have hmap_eq : (Aℂ.charpoly.roots.map fun α : ℂ ↦ Bℂ.charpoly.roots.count (0 - α)) =
        Aℂ.charpoly.roots.map fun α : ℂ ↦
          if α = 0 then B.charpoly.rootMultiplicity 0 else 0 := by
      refine Multiset.map_congr rfl fun α hα ↦ ?_
      rcases eq_or_ne α 0 with rfl | hα0
      · simp only [↓reduceIte, sub_zero]
        rw [← Complex.ofReal_zero, ← count_roots_map_ofReal B.charpoly 0, ← Matrix.charpoly_map]
      · simp only [hα0, ↓reduceIte, Multiset.count_eq_zero]
        intro hmem
        have h1 := (hA_re α hα).2 hα0
        have h2 := (hB_re (0 - α) hmem).1
        rw [zero_sub, Complex.neg_re] at h2
        linarith
    rw [hmap_eq]
    have hsum_ite : (Aℂ.charpoly.roots.map fun α : ℂ ↦
        if α = 0 then B.charpoly.rootMultiplicity 0 else 0).sum =
        Aℂ.charpoly.roots.count 0 * B.charpoly.rootMultiplicity 0 := by
      induction Aℂ.charpoly.roots using Multiset.induction_on with
      | empty => simp
      | cons x xs ih =>
        rcases eq_or_ne x 0 with rfl | hx
        · simp only [Multiset.map_cons, Multiset.sum_cons, ↓reduceIte, Multiset.count_cons_self,
            ih, add_mul, one_mul, add_comm]
        · simp only [Multiset.map_cons, Multiset.sum_cons, hx, ↓reduceIte, zero_add,
            Multiset.count_cons_of_ne (Ne.symm hx), ih]
    have hA_cnt : Aℂ.charpoly.roots.count 0 = A.charpoly.rootMultiplicity 0 := by
      rw [show Aℂ = A.map φ from rfl, Matrix.charpoly_map, ← Complex.ofReal_zero]
      exact count_roots_map_ofReal A.charpoly 0
    rw [hsum_ite, hA_cnt, hA.1, hB.1, one_mul]
  refine ⟨hcount0, fun z hz hz0 ↦ ?_⟩
  have hz_mem : z ∈ (Aℂ.kroneckerSum Bℂ).charpoly.roots := by
    rw [← hABℂ, Matrix.charpoly_map]
    exact (aeval_complex_eq_zero_iff_mem_roots hAB_ne z).mp hz
  obtain ⟨α, hα, β, hβ, rfl⟩ := (mem_roots_charpoly_kroneckerSum_iff hA_spl hB_spl).mp hz_mem
  have hsum_ne : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hz0 (by simp [hboth.1, hboth.2])
  rw [Complex.add_re]
  rcases hsum_ne with hα0 | hβ0
  · linarith [(hA_re α hα).2 hα0, (hB_re β hβ).1]
  · linarith [(hA_re α hα).1, (hB_re β hβ).2 hβ0]

/-- **Bidirectional transverse Hurwitz factorization**: assuming `0 ∈ spectrum ℝ A` and
`0 ∈ spectrum ℝ B`, the Kronecker sum `A.kroneckerSum B` is transversely Hurwitz stable if and
only if both `A` and `B` are transversely Hurwitz stable. -/
theorem isTransverseHurwitz_kroneckerSum_iff {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (h0A : (0 : ℝ) ∈ spectrum ℝ A) (h0B : (0 : ℝ) ∈ spectrum ℝ B) :
    (A.kroneckerSum B).IsTransverseHurwitz ↔
      A.IsTransverseHurwitz ∧ B.IsTransverseHurwitz := by
  refine ⟨fun hAB ↦ ?_, fun ⟨hA, hB⟩ ↦ hA.kroneckerSum hB⟩
  let φ := algebraMap ℝ ℂ
  let Aℂ := A.map φ
  let Bℂ := B.map φ
  have hABℂ : (A.kroneckerSum B).map φ = Aℂ.kroneckerSum Bℂ :=
    map_kroneckerSum_ringHom φ A B
  have hA_spl : Aℂ.charpoly.Splits := IsAlgClosed.splits _
  have hB_spl : Bℂ.charpoly.Splits := IsAlgClosed.splits _
  have hA_ne : A.charpoly ≠ 0 := (charpoly_monic A).ne_zero
  have hB_ne : B.charpoly ≠ 0 := (charpoly_monic B).ne_zero
  have hAB_ne : (A.kroneckerSum B).charpoly ≠ 0 := (charpoly_monic _).ne_zero
  have h0_posA : 1 ≤ A.charpoly.rootMultiplicity 0 :=
    (Polynomial.rootMultiplicity_pos hA_ne).mpr (mem_spectrum_iff_isRoot_charpoly.mp h0A)
  have h0_posB : 1 ≤ B.charpoly.rootMultiplicity 0 :=
    (Polynomial.rootMultiplicity_pos hB_ne).mpr (mem_spectrum_iff_isRoot_charpoly.mp h0B)
  have hmul_le : A.charpoly.rootMultiplicity 0 * B.charpoly.rootMultiplicity 0 ≤
      (A.kroneckerSum B).charpoly.rootMultiplicity 0 := by
    have h1 := mul_count_le_count_roots_charpoly_kroneckerSum_of_splits hA_spl hB_spl (0 : ℂ) 0
    have hA_cnt : Aℂ.charpoly.roots.count 0 = A.charpoly.rootMultiplicity 0 := by
      rw [show Aℂ = A.map φ from rfl, Matrix.charpoly_map, ← Complex.ofReal_zero]
      exact count_roots_map_ofReal A.charpoly 0
    have hB_cnt : Bℂ.charpoly.roots.count 0 = B.charpoly.rootMultiplicity 0 := by
      rw [show Bℂ = B.map φ from rfl, Matrix.charpoly_map, ← Complex.ofReal_zero]
      exact count_roots_map_ofReal B.charpoly 0
    have hAB_cnt : (Aℂ.kroneckerSum Bℂ).charpoly.roots.count (0 + 0) =
        (A.kroneckerSum B).charpoly.rootMultiplicity 0 := by
      rw [add_zero, ← hABℂ, Matrix.charpoly_map, ← Complex.ofReal_zero]
      exact count_roots_map_ofReal (A.kroneckerSum B).charpoly 0
    rw [hA_cnt, hB_cnt, hAB_cnt] at h1
    exact h1
  rw [hAB.1] at hmul_le
  have hmA : A.charpoly.rootMultiplicity 0 = 1 := by nlinarith
  have hmB : B.charpoly.rootMultiplicity 0 = 1 := by nlinarith
  have h0Aℂ : (0 : ℂ) ∈ Aℂ.charpoly.roots := by
    rw [← Multiset.count_pos, show Aℂ.charpoly.roots.count 0 = A.charpoly.rootMultiplicity 0 by
      rw [show Aℂ = A.map φ from rfl, Matrix.charpoly_map, ← Complex.ofReal_zero]
      exact count_roots_map_ofReal A.charpoly 0, hmA]
    exact Nat.one_pos
  have h0Bℂ : (0 : ℂ) ∈ Bℂ.charpoly.roots := by
    rw [← Multiset.count_pos, show Bℂ.charpoly.roots.count 0 = B.charpoly.rootMultiplicity 0 by
      rw [show Bℂ = B.map φ from rfl, Matrix.charpoly_map, ← Complex.ofReal_zero]
      exact count_roots_map_ofReal B.charpoly 0, hmB]
    exact Nat.one_pos
  have hroot_iff_AB : ∀ z : ℂ, Polynomial.aeval z (A.kroneckerSum B).charpoly = 0 ↔
      z ∈ (Aℂ.kroneckerSum Bℂ).charpoly.roots := fun z ↦ by
    rw [← hABℂ, Matrix.charpoly_map]
    exact aeval_complex_eq_zero_iff_mem_roots hAB_ne z
  refine ⟨⟨hmA, fun z hz hz0 ↦ hAB.2 z ((hroot_iff_AB z).mpr ?_) hz0⟩,
    ⟨hmB, fun z hz hz0 ↦ hAB.2 z ((hroot_iff_AB z).mpr ?_) hz0⟩⟩
  · have hz_mem : z ∈ Aℂ.charpoly.roots := by
      rw [show Aℂ = A.map φ from rfl, Matrix.charpoly_map]
      exact (aeval_complex_eq_zero_iff_mem_roots hA_ne z).mp hz
    exact (mem_roots_charpoly_kroneckerSum_iff hA_spl hB_spl).mpr ⟨z, hz_mem, 0, h0Bℂ, add_zero z⟩
  · have hz_mem : z ∈ Bℂ.charpoly.roots := by
      rw [show Bℂ = B.map φ from rfl, Matrix.charpoly_map]
      exact (aeval_complex_eq_zero_iff_mem_roots hB_ne z).mp hz
    exact (mem_roots_charpoly_kroneckerSum_iff hA_spl hB_spl).mpr ⟨0, h0Aℂ, z, hz_mem, zero_add z⟩

/-- Bidirectional transverse Hurwitz equivalence for zero-row-sum real matrices on nonempty finite
index types. -/
theorem isTransverseHurwitz_kroneckerSum_iff_of_mulVec_one [Nonempty m] [Nonempty n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A *ᵥ 1 = 0) (hB : B *ᵥ 1 = 0) :
    (A.kroneckerSum B).IsTransverseHurwitz ↔
      A.IsTransverseHurwitz ∧ B.IsTransverseHurwitz :=
  isTransverseHurwitz_kroneckerSum_iff
    (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨1, one_ne_zero, by simpa using hA⟩)
    (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨1, one_ne_zero, by simpa using hB⟩)

/-- Symmetric specialization: for real symmetric matrices `A`, `B` with `0` in their spectra,
`-(A.kroneckerSum B)` is positive semidefinite with simple eigenvalue `0` if and only if the same
holds for both `A` and `B`. -/
theorem posSemidef_neg_kroneckerSum_and_count_zero_iff
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h0A : (0 : ℝ) ∈ spectrum ℝ A) (h0B : (0 : ℝ) ∈ spectrum ℝ B) :
    ((-(A.kroneckerSum B)).PosSemidef ∧ (A.kroneckerSum B).charpoly.roots.count 0 = 1) ↔
      (((-A).PosSemidef ∧ A.charpoly.roots.count 0 = 1) ∧
        ((-B).PosSemidef ∧ B.charpoly.roots.count 0 = 1)) := by
  rw [← (hA.kroneckerSum hB).isTransverseHurwitz_iff,
    ← hA.isTransverseHurwitz_iff, ← hB.isTransverseHurwitz_iff]
  exact isTransverseHurwitz_kroneckerSum_iff h0A h0B

end KroneckerTransverseEquivalence

end TransverseStability

/-! ### 4. Concrete positive and sharpness witnesses -/

section Witnesses

/-- Concrete nontrivial positive witness on `Fin 2 × Fin 2`: the symmetric negative-Laplacian
`A = !![-1, 1; 1, -1]` satisfies `A *ᵥ 1 = 0`, `IsTransverseHurwitz A`,
`IsTransverseHurwitz (A.kroneckerSum A)`, and `(-(A.kroneckerSum A)).PosSemidef`. -/
theorem exists_isTransverseHurwitz_kroneckerSum_fin_two_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ A *ᵥ 1 = 0 ∧ (-A).PosSemidef ∧ A.charpoly.roots.count 0 = 1 ∧
        A.IsTransverseHurwitz ∧ (A.kroneckerSum A).IsTransverseHurwitz ∧
        (-(A.kroneckerSum A)).PosSemidef ∧ (A.kroneckerSum A).charpoly.roots.count 0 = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 1
  have hsymm : A.IsSymm := by
    ext i j
    simp [A, eq_comm]
  have h1 : A *ᵥ 1 = 0 := by
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct]
  have hchar : A.charpoly = Polynomial.X * (Polynomial.X + 2) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [A]
    ring
  have hX_rm : (Polynomial.X : ℝ[X]).rootMultiplicity 0 = 1 := by
    rw [← sub_zero (Polynomial.X : ℝ[X]), ← Polynomial.C_0,
      Polynomial.rootMultiplicity_X_sub_C_self]
  have hcnt : A.charpoly.roots.count 0 = 1 := by
    rw [hchar, Polynomial.count_roots,
      Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero (by
        intro h0
        have he := congr_arg (Polynomial.eval 0) h0
        simp at he)),
      hX_rm, Polynomial.rootMultiplicity_eq_zero (by simp), add_zero]
  have htrans : A.IsTransverseHurwitz := by
    refine ⟨by simpa [Polynomial.count_roots] using hcnt, fun z hz hz0 ↦ ?_⟩
    rw [hchar, map_mul, Polynomial.aeval_X, map_add, Polynomial.aeval_X, map_ofNat,
      mul_eq_zero] at hz
    have hz2 : z = -2 := eq_neg_of_add_eq_zero_left (hz.resolve_left hz0)
    rw [hz2]
    norm_num
  have hpsdA : (-A).PosSemidef := (hsymm.isTransverseHurwitz_iff.mp htrans).1
  have hAB : (A.kroneckerSum A).IsTransverseHurwitz := htrans.kroneckerSum htrans
  have hpsdAB := ((hsymm.kroneckerSum hsymm).isTransverseHurwitz_iff.mp hAB)
  exact ⟨A, hsymm, h1, hpsdA, hcnt, htrans, hAB, hpsdAB.1, hpsdAB.2⟩

/-- Sharpness counterexample showing the splitting assumption cannot be omitted from
`Matrix.spectrum_kroneckerSum_of_splits`: the `2 × 2` real rotation generator `A = !![0, -1; 1, 0]`
has empty real spectrum, yet `0 ∈ spectrum ℝ (A.kroneckerSum A)`. -/
theorem exists_spectrum_real_kroneckerSum_ne_add_non_splits :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      spectrum ℝ A = ∅ ∧ (0 : ℝ) ∈ spectrum ℝ (A.kroneckerSum A) ∧
        spectrum ℝ (A.kroneckerSum A) ≠
          {x : ℝ | ∃ α ∈ spectrum ℝ A, ∃ β ∈ spectrum ℝ A, α + β = x} := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)
  have hchar : A.charpoly = Polynomial.X ^ 2 + 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [A]
    ring
  have hspec_empty : spectrum ℝ A = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_spectrum_iff_isRoot_charpoly,
      Polynomial.IsRoot.def, hchar, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    nlinarith [sq_nonneg x]
  let w : Fin 2 × Fin 2 → ℝ := fun ij ↦ if ij.1 = ij.2 then 1 else 0
  have hw_ne : w ≠ 0 := by
    intro h0
    have h := congr_fun h0 (0, 0)
    simp [w] at h
  have hw_ker : A.kroneckerSum A *ᵥ w = (0 : ℝ) • w := by
    rw [zero_smul]
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [kroneckerSum_apply, A, w, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0_mem : (0 : ℝ) ∈ spectrum ℝ (A.kroneckerSum A) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw_ne, hw_ker⟩
  refine ⟨A, hspec_empty, h0_mem, fun heq ↦ ?_⟩
  rw [hspec_empty] at heq
  have := heq ▸ h0_mem
  simp at this

/-- Sharpness counterexample showing the hypotheses `0 ∈ spectrum ℝ A` and `0 ∈ spectrum ℝ B`
cannot be omitted from the converse of `Matrix.isTransverseHurwitz_kroneckerSum_iff`: for
`1 × 1` matrices `A = (1)` and `B = (-1)`, `A.kroneckerSum B = 0` is transversely Hurwitz stable,
whereas `A` is not. -/
theorem exists_isTransverseHurwitz_kroneckerSum_not_factors :
    ∃ A B : Matrix (Fin 1) (Fin 1) ℝ,
      (A.kroneckerSum B).IsTransverseHurwitz ∧ ¬ A.IsTransverseHurwitz := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := -1
  have hAB0 : A.kroneckerSum B = 0 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁; fin_cases j₂
    simp [A, B, kroneckerSum_apply]
  have hAB : (A.kroneckerSum B).IsTransverseHurwitz := by
    have hchar : (A.kroneckerSum B).charpoly = Polynomial.X := by
      rw [hAB0, Matrix.charpoly_zero, Fintype.card_prod, Fintype.card_fin, mul_one, pow_one]
    refine ⟨?_, fun z hz hz0 ↦ ?_⟩
    · rw [hchar, ← sub_zero (Polynomial.X : ℝ[X]), ← Polynomial.C_0,
        Polynomial.rootMultiplicity_X_sub_C_self]
    · rw [hchar, Polynomial.aeval_X] at hz
      exact (hz0 hz).elim
  have hnotA : ¬ A.IsTransverseHurwitz := by
    intro h
    have hlt := h.2 (1 : ℂ) (by simp [A, Matrix.charpoly_one]) one_ne_zero
    norm_num at hlt
  exact ⟨A, B, hAB, hnotA⟩

/-- Sharpness witness for multiplicity-two `0`: the `2 × 2` zero matrix satisfies `M *ᵥ 1 = 0`
and `(-M).PosSemidef`, yet fails `IsTransverseHurwitz` because `0` has multiplicity `2`. -/
theorem exists_mulVec_one_not_isTransverseHurwitz_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsSymm ∧ M *ᵥ 1 = 0 ∧ (-M).PosSemidef ∧ ¬ M.IsTransverseHurwitz := by
  have hsymm : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
    ext i j
    simp
  have hpsd : (-(0 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [neg_zero]
    exact ⟨isHermitian_zero, fun x ↦ by simp⟩
  refine ⟨0, hsymm, by simp, hpsd, fun h ↦ ?_⟩
  have hm := h.1
  rw [Matrix.charpoly_zero, Fintype.card_fin, ← sub_zero (Polynomial.X : ℝ[X]), ← Polynomial.C_0,
    Polynomial.rootMultiplicity_X_sub_C_pow] at hm
  norm_num at hm

end Witnesses

end Matrix
