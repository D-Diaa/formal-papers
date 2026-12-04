module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SpectralSet
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Normal

/-!
# Kippenhahn Sharp Points, Supporting Lines, and Block-Diagonal Numerical Ranges

This module develops structural and geometric theory for the complex numerical range
`Matrix.numericalRange` and normal matrices on top of
`PaperLib.Analysis.Matrix.HermitianInverse`, `PaperLib.Analysis.Matrix.NumericalRange`,
`PaperLib.Analysis.Matrix.SchurTriangular`, `PaperLib.Analysis.Matrix.SpectralSet`, and
`PaperLib.Analysis.PolyhedralBanach.Polytope` under standard Lean axioms:

1. **Diagonal, normal, and block-diagonal numerical ranges**:
   - `Matrix.numericalRange_diagonal`: `W(diagonal d) = convexHull ℝ (Set.range d)`.
   - `Matrix.numericalRange_eq_convexHull_spectrum_of_isStarNormal`: for `[IsStarNormal A]`,
     `W(A) = convexHull ℝ (spectrum ℂ A)` (and via `A.charpoly.roots.toFinset`).
   - `Matrix.numericalRange_fromBlocks_zero`:
     `W(fromBlocks A 0 0 B) = convexHull ℝ (A.numericalRange ∪ B.numericalRange)`.
2. **Block-triangular normal rigidity (Horn–Johnson Lemma 2.5.2)**:
   - `Matrix.isStarNormal_fromBlocks_zero₁₂_iff` and
     `Matrix.isStarNormal_fromBlocks_zero₂₁_iff`.
3. **Hermitian extremal Rayleigh quotients and Kippenhahn's sharp-point theorem**:
   - Rayleigh bounds for `Matrix.IsHermitian.maxEigenvalue` and `Matrix.IsHermitian.minEigenvalue`,
     eigenvector attainment at the maximum
     (`Matrix.IsHermitian.mulVec_eq_smul_of_re_inner_eq_maxEigenvalue`), and
     `Matrix.IsHermitian.sSup_re_numericalRange_eq_maxEigenvalue`.
   - `Matrix.hasEigenvector_of_sharpPoint_numericalRange` and
     `Matrix.hasEigenvector_of_mem_extremePoints_polytope_numericalRange`: every sharp point or
     extreme point of a convex polytope numerical range has a normal eigenvector (`A x = z x` and
     `Aᴴ x = star z x`), hence lies in `spectrum ℂ A`.
4. **Supporting-line polygonal criteria and `Fin 2` witnesses**:
   - `Matrix.numericalRange_eq_convexHull_spectrum_of_isPolytope`,
     `Matrix.numericalRange_eq_convexHull_iff_forall_angle`,
     `Matrix.isStarNormal_of_card_extremePoints_eq`, and `Fin 2` witnesses.

## Main declarations

- `Matrix.numericalRange_diagonal`, `Matrix.numericalRange_eq_convexHull_spectrum_of_isStarNormal`,
  `Matrix.numericalRange_eq_convexHull_roots_of_isStarNormal`,
  `Matrix.numericalRange_fromBlocks_zero`
- `Matrix.isStarNormal_fromBlocks_zero₁₂_iff`, `Matrix.isStarNormal_fromBlocks_zero₂₁_iff`
- `Matrix.IsHermitian.re_inner_le_maxEigenvalue`, `Matrix.IsHermitian.minEigenvalue_le_re_inner`,
  `Matrix.IsHermitian.exists_unit_re_inner_eq_maxEigenvalue`,
  `Matrix.IsHermitian.exists_unit_re_inner_eq_minEigenvalue`,
  `Matrix.IsHermitian.sSup_re_numericalRange_eq_maxEigenvalue`,
  `Matrix.IsHermitian.sInf_re_numericalRange_eq_minEigenvalue`,
  `Matrix.IsHermitian.mulVec_eq_smul_of_re_inner_eq_maxEigenvalue`
- `Matrix.hasEigenvector_of_sharpPoint_numericalRange`,
  `Matrix.hasEigenvector_of_mem_extremePoints_polytope_numericalRange`,
  `Matrix.mem_spectrum_of_mem_extremePoints_polytope_numericalRange`
- `Matrix.numericalRange_eq_convexHull_spectrum_of_isPolytope`,
  `Matrix.numericalRange_eq_convexHull_iff_forall_angle`,
  `Matrix.isStarNormal_of_card_extremePoints_eq`
- `Matrix.diagOneI_polytopal_witness`, `Matrix.nilpotentShift_supportingLine_counterexample`
-/

public section

noncomputable section

open Set Finset
open scoped InnerProductSpace ComplexOrder Pointwise

namespace Matrix

/-! ### Private Helpers -/

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E} (h : ‖x‖ ^ 2 = 1) :
    ‖x‖ = 1 := by nlinarith [norm_nonneg x]

private lemma inner_toEuclideanLin_eq_dotProduct {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 m) (y : EuclideanSpace 𝕜 n) :
    ⟪x, A.toEuclideanLin y⟫_𝕜 = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_hermitian_mulVec_of_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1)
    {r : ℝ} (hbound : ∀ y : EuclideanSpace 𝕜 n, ‖y‖ = 1 → RCLike.re ⟪y, H.toEuclideanLin y⟫_𝕜 ≤ r)
    (heq : RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 = r) :
    H *ᵥ x.ofLp = (r : 𝕜) • x.ofLp := by
  let b := hH.eigenvectorBasis
  have hHe : ∀ i : n, H.toEuclideanLin (b i) = (hH.eigenvalues i : 𝕜) • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    change H *ᵥ (b i).ofLp = (hH.eigenvalues i : 𝕜) • (b i).ofLp
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hH.mulVec_eigenvectorBasis i
  have hle_eig : ∀ i : n, hH.eigenvalues i ≤ r := fun i ↦ by
    have hbi := hbound (b i) (b.norm_eq_one i)
    have hval : ⟪b i, H.toEuclideanLin (b i)⟫_𝕜 = (hH.eigenvalues i : 𝕜) := by
      rw [hHe i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one i, RCLike.ofReal_one,
        one_pow, mul_one]
    rwa [hval, RCLike.ofReal_re] at hbi
  have hx_expand : x = ∑ i : n, ⟪b i, x⟫_𝕜 • b i := (b.sum_repr' x).symm
  have hHx : H.toEuclideanLin x = ∑ i : n, ((hH.eigenvalues i : 𝕜) * ⟪b i, x⟫_𝕜) • b i := by
    conv_lhs => rw [hx_expand]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hHe i, smul_smul, mul_comm]
  have hinner : ⟪x, H.toEuclideanLin x⟫_𝕜 =
      ∑ i : n, ((hH.eigenvalues i * ‖⟪b i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hHx, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, mul_assoc, ← inner_conj_symm x (b i), RCLike.mul_conj,
      RCLike.ofReal_mul, RCLike.ofReal_pow]
  have hsum_w : ∑ i : n, ‖⟪b i, x⟫_𝕜‖ ^ 2 = 1 := by
    have hp := b.sum_sq_norm_inner_right x
    rwa [hx, one_pow] at hp
  have hre : RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 =
      ∑ i : n, hH.eigenvalues i * ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
    rw [hinner, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _
  have hdiff_zero : ∑ i : n, (r - hH.eigenvalues i) * ‖⟪b i, x⟫_𝕜‖ ^ 2 = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_w, mul_one]
    linarith [hre, heq]
  have hterm_zero : ∀ i : n, (r - hH.eigenvalues i) * ‖⟪b i, x⟫_𝕜‖ ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hle_eig j)) (sq_nonneg _)).mp hdiff_zero i (Finset.mem_univ i)
  have hcoeff : ∀ i : n, (hH.eigenvalues i : 𝕜) * ⟪b i, x⟫_𝕜 = (r : 𝕜) * ⟪b i, x⟫_𝕜 := fun i ↦ by
    rcases mul_eq_zero.mp (hterm_zero i) with hri | hxi
    · rw [sub_eq_zero.mp hri]
    · have hc0 : ⟪b i, x⟫_𝕜 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hxi)
      simp [hc0]
  have hlin : H.toEuclideanLin x = (r : 𝕜) • x := by
    rw [hHx]
    calc ∑ i : n, ((hH.eigenvalues i : 𝕜) * ⟪b i, x⟫_𝕜) • b i
        = ∑ i : n, ((r : 𝕜) * ⟪b i, x⟫_𝕜) • b i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]
      _ = (r : 𝕜) • ∑ i : n, ⟪b i, x⟫_𝕜 • b i := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm
      _ = (r : 𝕜) • x := by rw [← hx_expand]
  exact congrArg WithLp.ofLp hlin

/-! ### 1. Diagonal, Normal, and Block-Diagonal Numerical Ranges -/

section NormalAndBlockDiag

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The numerical range of a complex diagonal matrix `diagonal d` equals the real convex hull of
its diagonal entries `Set.range d`. -/
theorem numericalRange_diagonal (d : n → ℂ) :
    (diagonal d).numericalRange = convexHull ℝ (Set.range d) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_numericalRange _))
  · rintro z hz
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    have hinner : ⟪x, (diagonal d).toEuclideanLin x⟫_ℂ = ∑ i : n, (‖x i‖ ^ 2 : ℝ) • d i := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.real_smul, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm (d i) (x i), ← mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ (x i)),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hsum : ∑ i : n, ‖x i‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      rw [hx, one_pow] at h
      exact h.symm
    rw [hinner]
    exact (convex_convexHull ℝ (Set.range d)).sum_mem (fun _ _ ↦ sq_nonneg _) hsum
      fun i _ ↦ subset_convexHull ℝ (Set.range d) ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    simpa using (diagonal d).diag_mem_numericalRange i

/-- For any complex normal matrix `A` (`[IsStarNormal A]`), `A.numericalRange` equals
`convexHull ℝ (spectrum ℂ A)`. -/
theorem numericalRange_eq_convexHull_spectrum_of_isStarNormal (A : Matrix n n ℂ) [IsStarNormal A] :
    A.numericalRange = convexHull ℝ (spectrum ℂ A) := by
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  rw [star_eq_conjTranspose] at hd
  have hspec : spectrum ℂ A = Set.range d := by
    let u : unitary (Matrix n n ℂ) := ⟨U, hU⟩
    have hconj : A = u.val * diagonal d * star u.val := by
      calc A = (U * Uᴴ) * A * (U * Uᴴ) := by
              have h1 : U * Uᴴ = 1 := by
                simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
              rw [h1, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * A * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = u.val * diagonal d * star u.val := by rw [hd]; rfl
    have heq : spectrum ℂ A = spectrum ℂ (diagonal d) := by
      rw [hconj, show u.val * diagonal d * star u.val =
        (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) (diagonal d) from rfl,
        AlgEquiv.spectrum_eq]
    rw [heq, spectrum_diagonal]
  rw [← numericalRange_conjTranspose_mul_mul_unitary hU A, hd, numericalRange_diagonal, hspec]

/-- For any complex normal matrix `A` (`[IsStarNormal A]`), `A.numericalRange` equals the convex
hull of the roots of `A.charpoly`. -/
theorem numericalRange_eq_convexHull_roots_of_isStarNormal (A : Matrix n n ℂ) [IsStarNormal A] :
    A.numericalRange = convexHull ℝ (A.charpoly.roots.toFinset : Set ℂ) := by
  rw [numericalRange_eq_convexHull_spectrum_of_isStarNormal A]
  congr 1
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots A.charpoly_monic.ne_zero, ← Multiset.mem_toFinset, ← Finset.mem_coe]

/-- Block-diagonal numerical range identity:
`W(fromBlocks A 0 0 B) = convexHull ℝ (A.numericalRange ∪ B.numericalRange)`. -/
theorem numericalRange_fromBlocks_zero (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (fromBlocks A 0 0 B).numericalRange = convexHull ℝ (A.numericalRange ∪ B.numericalRange) := by
  refine Subset.antisymm ?_ (convexHull_min (Set.union_subset ?_ ?_) (convex_numericalRange _))
  · rintro z hz
    obtain ⟨v, hv, rfl⟩ := mem_numericalRange_iff.mp hz
    let x : EuclideanSpace ℂ m := WithLp.toLp 2 (fun i ↦ v (.inl i))
    let y : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ v (.inr j))
    have hnorm_sq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [hv, one_pow, Fintype.sum_sum_type] at h
      simpa [x, y, EuclideanSpace.norm_sq_eq] using h.symm
    have hinner : ⟪v, (fromBlocks A 0 0 B).toEuclideanLin v⟫_ℂ =
        ⟪x, A.toEuclideanLin x⟫_ℂ + ⟪y, B.toEuclideanLin y⟫_ℂ := by
      rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
        inner_toEuclideanLin_eq_dotProduct]
      simp [dotProduct, mulVec, Fintype.sum_sum_type, x, y]
    rw [hinner]
    by_cases hx : x = 0
    · have hy : ‖y‖ = 1 := norm_eq_one_of_sq (by
        have hx0 : ‖x‖ = 0 := by simp [hx]
        rwa [hx0, zero_pow two_ne_zero, zero_add] at hnorm_sq)
      have hx0 : ⟪x, A.toEuclideanLin x⟫_ℂ = 0 := by simp [hx]
      rw [hx0, zero_add]
      exact subset_convexHull ℝ _ (Or.inr (mem_numericalRange_iff.mpr ⟨y, hy, rfl⟩))
    · by_cases hy : y = 0
      · have hx1 : ‖x‖ = 1 := norm_eq_one_of_sq (by
          have hy0 : ‖y‖ = 0 := by simp [hy]
          rwa [hy0, zero_pow two_ne_zero, add_zero] at hnorm_sq)
        have hy0 : ⟪y, B.toEuclideanLin y⟫_ℂ = 0 := by simp [hy]
        rw [hy0, add_zero]
        exact subset_convexHull ℝ _ (Or.inl (mem_numericalRange_iff.mpr ⟨x, hx1, rfl⟩))
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
        let ux : EuclideanSpace ℂ m := (‖x‖ : ℂ)⁻¹ • x
        let uy : EuclideanSpace ℂ n := (‖y‖ : ℂ)⁻¹ • y
        have hux : ‖ux‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            inv_mul_cancel₀ hxn.ne']
        have huy : ‖uy‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            inv_mul_cancel₀ hyn.ne']
        have hscale_x : ⟪x, A.toEuclideanLin x⟫_ℂ =
            (‖x‖ ^ 2 : ℝ) • ⟪ux, A.toEuclideanLin ux⟫_ℂ := by
          have hx_eq : x = (‖x‖ : ℂ) • ux :=
            (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hxn.ne') x).symm
          conv_lhs => rw [hx_eq]
          rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
            ← Complex.ofReal_mul, ← sq, Complex.real_smul]
        have hscale_y : ⟪y, B.toEuclideanLin y⟫_ℂ =
            (‖y‖ ^ 2 : ℝ) • ⟪uy, B.toEuclideanLin uy⟫_ℂ := by
          have hy_eq : y = (‖y‖ : ℂ) • uy :=
            (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hyn.ne') y).symm
          conv_lhs => rw [hy_eq]
          rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
            ← Complex.ofReal_mul, ← sq, Complex.real_smul]
        rw [hscale_x, hscale_y]
        exact (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (Or.inl (mem_numericalRange_iff.mpr ⟨ux, hux, rfl⟩)))
          (subset_convexHull ℝ _ (Or.inr (mem_numericalRange_iff.mpr ⟨uy, huy, rfl⟩)))
          (sq_nonneg _) (sq_nonneg _) hnorm_sq
  · have hsub := numericalRange_submatrix_subset (fromBlocks A 0 0 B)
      (⟨Sum.inl, Sum.inl_injective⟩ : m ↪ m ⊕ n)
    have hA : (fromBlocks A (0 : Matrix m n ℂ) 0 B).submatrix
        (⟨Sum.inl, Sum.inl_injective⟩ : m ↪ m ⊕ n)
        (⟨Sum.inl, Sum.inl_injective⟩ : m ↪ m ⊕ n) = A := by ext i j; rfl
    rwa [hA] at hsub
  · have hsub := numericalRange_submatrix_subset (fromBlocks A 0 0 B)
      (⟨Sum.inr, Sum.inr_injective⟩ : n ↪ m ⊕ n)
    have hB : (fromBlocks A (0 : Matrix m n ℂ) 0 B).submatrix
        (⟨Sum.inr, Sum.inr_injective⟩ : n ↪ m ⊕ n)
        (⟨Sum.inr, Sum.inr_injective⟩ : n ↪ m ⊕ n) = B := by ext i j; rfl
    rwa [hB] at hsub

end NormalAndBlockDiag

/-! ### 2. Block-Triangular Normal Matrix Rigidity (Horn–Johnson Lemma 2.5.2) -/

section BlockTriangularNormal

private lemma isStarNormal_conjTranspose_iff_self {𝕜 α : Type*} [Fintype α] [Ring 𝕜] [StarRing 𝕜]
    (M : Matrix α α 𝕜) : IsStarNormal Mᴴ ↔ IsStarNormal M := by
  rw [isStarNormal_iff, isStarNormal_iff, commute_iff_eq, commute_iff_eq,
    ← star_eq_conjTranspose, star_star]
  exact eq_comm

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- **Horn–Johnson Lemma 2.5.2 (lower-triangular form)**: a block lower-triangular matrix
`fromBlocks A 0 C B` over `ℝ` or `ℂ` is normal if and only if `A` is normal, `B` is normal, and
`C = 0`. -/
theorem isStarNormal_fromBlocks_zero₁₂_iff (A : Matrix m m 𝕜) (C : Matrix n m 𝕜)
    (B : Matrix n n 𝕜) :
    IsStarNormal (fromBlocks A 0 C B) ↔ IsStarNormal A ∧ IsStarNormal B ∧ C = 0 := by
  classical
  constructor
  · intro hM
    have hcomm : (fromBlocks A 0 C B)ᴴ * fromBlocks A 0 C B =
        fromBlocks A 0 C B * (fromBlocks A 0 C B)ᴴ := by
      simpa [star_eq_conjTranspose, commute_iff_eq] using hM.star_comm_self
    have hmul1 : (fromBlocks A 0 C B)ᴴ * fromBlocks A 0 C B =
        fromBlocks (Aᴴ * A + Cᴴ * C) (Cᴴ * B) (Bᴴ * C) (Bᴴ * B) := by
      rw [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply]
      simp
    have hmul2 : fromBlocks A 0 C B * (fromBlocks A 0 C B)ᴴ =
        fromBlocks (A * Aᴴ) (A * Cᴴ) (C * Aᴴ) (C * Cᴴ + B * Bᴴ) := by
      rw [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply]
      simp
    rw [hmul1, hmul2] at hcomm
    have h11 : Aᴴ * A + Cᴴ * C = A * Aᴴ := by
      ext i j; simpa using congrFun (congrFun hcomm (.inl i)) (.inl j)
    have htr : (Cᴴ * C).trace = 0 := by
      have h := congrArg Matrix.trace h11
      rw [trace_add, trace_mul_comm Aᴴ A] at h
      exact add_eq_left.mp h
    have hsum_zero : ∑ j : n, ∑ i : m, ‖C j i‖ ^ 2 = 0 := by
      have hre : RCLike.re (∑ i : m, ∑ j : n, star (C j i) * C j i) = 0 := by
        simpa [Matrix.trace, Matrix.mul_apply, conjTranspose_apply] using
          congrArg RCLike.re htr
      rw [map_sum] at hre
      simp_rw [map_sum, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
        RCLike.ofReal_re] at hre
      rwa [Finset.sum_comm]
    have hC : C = 0 := by
      ext j i
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hsum_zero j (Finset.mem_univ j)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp hj i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    subst hC
    simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hcomm
    have hA : Aᴴ * A = A * Aᴴ := by
      ext i j; simpa using congrFun (congrFun hcomm (.inl i)) (.inl j)
    have hB : Bᴴ * B = B * Bᴴ := by
      ext i j; simpa using congrFun (congrFun hcomm (.inr i)) (.inr j)
    exact ⟨⟨by simpa [star_eq_conjTranspose, commute_iff_eq] using hA⟩,
      ⟨by simpa [star_eq_conjTranspose, commute_iff_eq] using hB⟩, rfl⟩
  · rintro ⟨hA, hB, rfl⟩
    rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_zero, fromBlocks_multiply, fromBlocks_multiply]
    have hA' : Aᴴ * A = A * Aᴴ := by
      simpa [star_eq_conjTranspose, commute_iff_eq] using hA.star_comm_self
    have hB' : Bᴴ * B = B * Bᴴ := by
      simpa [star_eq_conjTranspose, commute_iff_eq] using hB.star_comm_self
    simp [hA', hB']

/-- **Horn–Johnson Lemma 2.5.2 (upper-triangular form)**: a block upper-triangular matrix
`fromBlocks A C 0 B` over `ℝ` or `ℂ` is normal if and only if `A` is normal, `B` is normal, and
`C = 0`. -/
theorem isStarNormal_fromBlocks_zero₂₁_iff (A : Matrix m m 𝕜) (C : Matrix m n 𝕜)
    (B : Matrix n n 𝕜) :
    IsStarNormal (fromBlocks A C 0 B) ↔ IsStarNormal A ∧ IsStarNormal B ∧ C = 0 := by
  classical
  rw [← isStarNormal_conjTranspose_iff_self (fromBlocks A C 0 B), fromBlocks_conjTranspose,
    conjTranspose_zero, isStarNormal_fromBlocks_zero₁₂_iff,
    isStarNormal_conjTranspose_iff_self A, isStarNormal_conjTranspose_iff_self B,
    conjTranspose_eq_zero]

end BlockTriangularNormal

/-! ### 3. Hermitian Extremal Rayleigh Quotients and Kippenhahn's Sharp-Point Theorem -/

section HermitianExtremal

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

namespace IsHermitian

private lemma eigenvalues_mem_Icc [Nonempty n] {H : Matrix n n 𝕜} (hH : H.IsHermitian) (i : n) :
    hH.eigenvalues i ∈ Set.Icc hH.minEigenvalue hH.maxEigenvalue :=
  ⟨hH.minEigenvalue_le_eigenvalues i, hH.eigenvalues_le_maxEigenvalue i⟩

/-- Upper Rayleigh bound: for every unit vector `x`, `RCLike.re ⟪x, H x⟫_𝕜 ≤ hH.maxEigenvalue`. -/
theorem re_inner_le_maxEigenvalue [Nonempty n] {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 ≤ hH.maxEigenvalue :=
  (hH.re_mem_Icc_of_eigenvalues_mem_Icc (eigenvalues_mem_Icc hH)
    (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)).2

/-- Lower Rayleigh bound: for every unit vector `x`, `hH.minEigenvalue ≤ RCLike.re ⟪x, H x⟫_𝕜`. -/
theorem minEigenvalue_le_re_inner [Nonempty n] {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    hH.minEigenvalue ≤ RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 :=
  (hH.re_mem_Icc_of_eigenvalues_mem_Icc (eigenvalues_mem_Icc hH)
    (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)).1

/-- Attainment of `hH.maxEigenvalue` on a unit eigenvector. -/
theorem exists_unit_re_inner_eq_maxEigenvalue [Nonempty n] {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧ RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 = hH.maxEigenvalue := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let i₀ : n := e ⟨0, Fintype.card_pos⟩
  refine ⟨hH.eigenvectorBasis i₀, hH.eigenvectorBasis.norm_eq_one i₀, ?_⟩
  have hHe : H.toEuclideanLin (hH.eigenvectorBasis i₀) =
      (hH.eigenvalues i₀ : 𝕜) • hH.eigenvectorBasis i₀ := by
    apply WithLp.ofLp_injective 2
    change H *ᵥ (hH.eigenvectorBasis i₀).ofLp =
      (hH.eigenvalues i₀ : 𝕜) • (hH.eigenvectorBasis i₀).ofLp
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hH.mulVec_eigenvectorBasis i₀
  rw [hHe, inner_smul_right, inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.norm_eq_one i₀,
    RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re, maxEigenvalue_def]
  simp [i₀, e, IsHermitian.eigenvalues]

/-- Attainment of `hH.minEigenvalue` on a unit eigenvector. -/
theorem exists_unit_re_inner_eq_minEigenvalue [Nonempty n] {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧ RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 = hH.minEigenvalue := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let i₁ : n := e ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  refine ⟨hH.eigenvectorBasis i₁, hH.eigenvectorBasis.norm_eq_one i₁, ?_⟩
  have hHe : H.toEuclideanLin (hH.eigenvectorBasis i₁) =
      (hH.eigenvalues i₁ : 𝕜) • hH.eigenvectorBasis i₁ := by
    apply WithLp.ofLp_injective 2
    change H *ᵥ (hH.eigenvectorBasis i₁).ofLp =
      (hH.eigenvalues i₁ : 𝕜) • (hH.eigenvectorBasis i₁).ofLp
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hH.mulVec_eigenvectorBasis i₁
  rw [hHe, inner_smul_right, inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.norm_eq_one i₁,
    RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re, minEigenvalue_eq_eigenvalues₀_last]
  simp [i₁, e, IsHermitian.eigenvalues]

/-- `sSup (RCLike.re '' H.numericalRange) = hH.maxEigenvalue`. -/
theorem sSup_re_numericalRange_eq_maxEigenvalue [Nonempty n] {H : Matrix n n 𝕜}
    (hH : H.IsHermitian) : sSup (RCLike.re '' H.numericalRange) = hH.maxEigenvalue := by
  obtain ⟨x, hx, hmax⟩ := hH.exists_unit_re_inner_eq_maxEigenvalue
  refine le_antisymm (csSup_le ((numericalRange_nonempty_iff.mpr inferInstance).image _) ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_numericalRange_iff.mp hw
    exact hH.re_inner_le_maxEigenvalue hy
  · exact le_csSup (H.isCompact_numericalRange.image RCLike.continuous_re).isBounded.bddAbove
      ⟨⟪x, H.toEuclideanLin x⟫_𝕜, mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩, hmax⟩

/-- `sInf (RCLike.re '' H.numericalRange) = hH.minEigenvalue`. -/
theorem sInf_re_numericalRange_eq_minEigenvalue [Nonempty n] {H : Matrix n n 𝕜}
    (hH : H.IsHermitian) : sInf (RCLike.re '' H.numericalRange) = hH.minEigenvalue := by
  obtain ⟨x, hx, hmin⟩ := hH.exists_unit_re_inner_eq_minEigenvalue
  refine le_antisymm ?_ (le_csInf ((numericalRange_nonempty_iff.mpr inferInstance).image _) ?_)
  · exact csInf_le (H.isCompact_numericalRange.image RCLike.continuous_re).isBounded.bddBelow
      ⟨⟪x, H.toEuclideanLin x⟫_𝕜, mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩, hmin⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_numericalRange_iff.mp hw
    exact hH.minEigenvalue_le_re_inner hy

/-- Any unit vector attaining `hH.maxEigenvalue` in the Rayleigh quotient is an eigenvector
of `H`. -/
theorem mulVec_eq_smul_of_re_inner_eq_maxEigenvalue [Nonempty n] {H : Matrix n n 𝕜}
    (hH : H.IsHermitian) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1)
    (heq : RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 = hH.maxEigenvalue) :
    H *ᵥ x.ofLp = (hH.maxEigenvalue : 𝕜) • x.ofLp :=
  inner_hermitian_mulVec_of_eq hH hx (fun _ hy ↦ hH.re_inner_le_maxEigenvalue hy) heq

end IsHermitian

end HermitianExtremal

section KippenhahnSharpPoint

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exp_sub_exp_neg_ne_zero {θ₁ θ₂ : ℝ} (hsin : Real.sin (θ₁ - θ₂) ≠ 0) :
    Complex.exp (Complex.I * (θ₁ - θ₂)) - Complex.exp (-(Complex.I * (θ₁ - θ₂))) ≠ 0 := by
  have heq : Complex.exp (Complex.I * ↑(θ₁ - θ₂)) - Complex.exp (-(Complex.I * ↑(θ₁ - θ₂))) =
      2 * Complex.I * (Real.sin (θ₁ - θ₂) : ℂ) := by
    rw [show -(Complex.I * ↑(θ₁ - θ₂)) = ↑(-(θ₁ - θ₂)) * Complex.I from by push_cast; ring,
      show Complex.I * ↑(θ₁ - θ₂) = ↑(θ₁ - θ₂) * Complex.I from mul_comm _ _,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [Complex.ofReal_sub] at heq
  rw [heq]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hsin)

/-- **Kippenhahn's sharp-point eigenvector theorem**: if `x` is a unit vector with
`z = ⟪x, A x⟫_ℂ` maximizing `w ↦ (e^{iθₖ} w).re` over `A.numericalRange` at two angles
`θ₁, θ₂` with `sin (θ₁ - θ₂) ≠ 0`, then `x` is a simultaneous eigenvector of `A` and `Aᴴ` for
eigenvalues `z` and `star z` respectively. -/
theorem hasEigenvector_of_sharpPoint_numericalRange (A : Matrix n n ℂ)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) {θ₁ θ₂ : ℝ} (hsin : Real.sin (θ₁ - θ₂) ≠ 0)
    (hmax₁ : ∀ w ∈ A.numericalRange,
      (Complex.exp (Complex.I * θ₁) * w).re ≤
        (Complex.exp (Complex.I * θ₁) * ⟪x, A.toEuclideanLin x⟫_ℂ).re)
    (hmax₂ : ∀ w ∈ A.numericalRange,
      (Complex.exp (Complex.I * θ₂) * w).re ≤
        (Complex.exp (Complex.I * θ₂) * ⟪x, A.toEuclideanLin x⟫_ℂ).re) :
    A *ᵥ x.ofLp = ⟪x, A.toEuclideanLin x⟫_ℂ • x.ofLp ∧
      Aᴴ *ᵥ x.ofLp = star ⟪x, A.toEuclideanLin x⟫_ℂ • x.ofLp := by
  have hn : Nonempty n := by
    by_contra h
    have : IsEmpty n := not_nonempty_iff.mp h
    simp [Subsingleton.elim x 0] at hx
  let u₁ : ℂ := Complex.exp (Complex.I * θ₁)
  let u₂ : ℂ := Complex.exp (Complex.I * θ₂)
  let z : ℂ := ⟪x, A.toEuclideanLin x⟫_ℂ
  have hherm (θ : ℝ) (hmax : ∀ w ∈ A.numericalRange,
      (Complex.exp (Complex.I * θ) * w).re ≤ (Complex.exp (Complex.I * θ) * z).re) :
      Complex.exp (Complex.I * θ) • (A *ᵥ x.ofLp) +
          Complex.exp (-(Complex.I * θ)) • (Aᴴ *ᵥ x.ofLp) =
        (2 * (Complex.exp (Complex.I * θ) * z).re : ℂ) • x.ofLp := by
    let u : ℂ := Complex.exp (Complex.I * θ)
    let H := (u • A).hermitianPart
    have hH := (u • A).isHermitian_hermitianPart
    have hu_star : star u = Complex.exp (-(Complex.I * θ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_I]
    have hbound : ∀ y : EuclideanSpace ℂ n, ‖y‖ = 1 →
        RCLike.re ⟪y, H.toEuclideanLin y⟫_ℂ ≤ (u * z).re := fun y hy ↦ by
      have hre : RCLike.re ⟪y, H.toEuclideanLin y⟫_ℂ = (u * ⟪y, A.toEuclideanLin y⟫_ℂ).re := by
        have h1 := (u • A).inner_hermitianPart_eq_re y
        have h2 := congrArg Complex.re h1
        simp only [Complex.ofReal_re] at h2
        simpa [RCLike.re_to_complex, u, map_smul, inner_smul_right] using h2
      rw [hre]
      exact hmax _ (mem_numericalRange_iff.mpr ⟨y, hy, rfl⟩)
    have heq : RCLike.re ⟪x, H.toEuclideanLin x⟫_ℂ = (u * z).re := by
      have h1 := (u • A).inner_hermitianPart_eq_re x
      have h2 := congrArg Complex.re h1
      simp only [Complex.ofReal_re] at h2
      simpa [RCLike.re_to_complex, u, z, map_smul, inner_smul_right] using h2
    have hHx := inner_hermitian_mulVec_of_eq hH hx hbound heq
    have h2 : (2 : ℂ) • (H *ᵥ x.ofLp) = (2 : ℂ) • (((u * z).re : ℂ) • x.ofLp) :=
      congrArg ((2 : ℂ) • ·) hHx
    have hH2 : (2 : ℂ) • H = u • A + star u • Aᴴ := by
      rw [show H = (1 / 2 : ℂ) • (u • A + star u • Aᴴ) from by
        simp [H, hermitianPart_def, conjTranspose_smul]]
      rw [smul_smul]; norm_num
    rw [← smul_mulVec, hH2, add_mulVec, smul_mulVec, smul_mulVec, hu_star, smul_smul] at h2
    simpa [u, mul_comm (2 : ℂ) _] using h2
  have heq1 := hherm θ₁ hmax₁
  have heq2 := hherm θ₂ hmax₂
  let d := Complex.exp (Complex.I * (θ₁ - θ₂)) - Complex.exp (-(Complex.I * (θ₁ - θ₂)))
  have hd : d ≠ 0 := exp_sub_exp_neg_ne_zero hsin
  have hscaled : d • (A *ᵥ x.ofLp) =
      (Complex.exp (-(Complex.I * θ₂)) * (2 * (u₁ * z).re : ℂ) -
        Complex.exp (-(Complex.I * θ₁)) * (2 * (u₂ * z).re : ℂ)) • x.ofLp := by
    have hcomb1 := congrArg (Complex.exp (-(Complex.I * θ₂)) • ·) heq1
    have hcomb2 := congrArg (Complex.exp (-(Complex.I * θ₁)) • ·) heq2
    simp only [smul_add, smul_smul] at hcomb1 hcomb2
    have he1 : Complex.exp (-(Complex.I * ↑θ₂)) * Complex.exp (Complex.I * ↑θ₁) -
        Complex.exp (-(Complex.I * ↑θ₁)) * Complex.exp (Complex.I * ↑θ₂) = d := by
      simp only [d, ← Complex.exp_add]; congr 2 <;> ring
    have he2 : Complex.exp (-(Complex.I * ↑θ₂)) * Complex.exp (-(Complex.I * ↑θ₁)) -
        Complex.exp (-(Complex.I * ↑θ₁)) * Complex.exp (-(Complex.I * ↑θ₂)) = 0 := by ring
    calc d • (A *ᵥ x.ofLp)
        = (Complex.exp (-(Complex.I * ↑θ₂)) * Complex.exp (Complex.I * ↑θ₁) -
            Complex.exp (-(Complex.I * ↑θ₁)) * Complex.exp (Complex.I * ↑θ₂)) • (A *ᵥ x.ofLp) +
          (Complex.exp (-(Complex.I * ↑θ₂)) * Complex.exp (-(Complex.I * ↑θ₁)) -
            Complex.exp (-(Complex.I * ↑θ₁)) * Complex.exp (-(Complex.I * ↑θ₂))) •
            (Aᴴ *ᵥ x.ofLp) := by rw [he1, he2, zero_smul, add_zero]
      _ = ((Complex.exp (-(Complex.I * ↑θ₂)) * Complex.exp (Complex.I * ↑θ₁)) • (A *ᵥ x.ofLp) +
            (Complex.exp (-(Complex.I * ↑θ₂)) * Complex.exp (-(Complex.I * ↑θ₁))) •
              (Aᴴ *ᵥ x.ofLp)) -
            ((Complex.exp (-(Complex.I * ↑θ₁)) * Complex.exp (Complex.I * ↑θ₂)) • (A *ᵥ x.ofLp) +
              (Complex.exp (-(Complex.I * ↑θ₁)) * Complex.exp (-(Complex.I * ↑θ₂))) •
                (Aᴴ *ᵥ x.ofLp)) := by
          simp only [sub_smul]; abel
      _ = _ := by
          rw [hcomb1, hcomb2, ← sub_smul]
  have hAx_scalar : ∃ μ : ℂ, A *ᵥ x.ofLp = μ • x.ofLp := by
    refine ⟨d⁻¹ * (Complex.exp (-(Complex.I * θ₂)) * (2 * (u₁ * z).re : ℂ) -
        Complex.exp (-(Complex.I * θ₁)) * (2 * (u₂ * z).re : ℂ)), ?_⟩
    rw [← smul_smul, ← hscaled, smul_smul, inv_mul_cancel₀ hd, one_smul]
  obtain ⟨μ, hμ⟩ := hAx_scalar
  have hμ_eq : μ = z := by
    have hAx_eucl : A.toEuclideanLin x = μ • x := WithLp.ofLp_injective 2 (by simpa using hμ)
    have huu : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
    have hz_eq : z = μ := by
      dsimp only [z]
      rw [hAx_eucl, inner_smul_right, huu, mul_one]
    exact hz_eq.symm
  rw [hμ_eq] at hμ
  refine ⟨hμ, ?_⟩
  have h2 : Complex.exp (-(Complex.I * θ₁)) • (Aᴴ *ᵥ x.ofLp) =
      ((2 * (u₁ * z).re : ℂ) - u₁ * z) • x.ofLp := by
    have := heq1
    rw [hμ, smul_smul] at this
    calc Complex.exp (-(Complex.I * ↑θ₁)) • (Aᴴ *ᵥ x.ofLp)
        = (2 * ((u₁ * z).re : ℂ)) • x.ofLp - (u₁ * z) • x.ofLp := by
            rw [← this]; simp [u₁]
      _ = ((2 * (u₁ * z).re : ℂ) - u₁ * z) • x.ofLp := by rw [← sub_smul]
  have hcoeff : Complex.exp (Complex.I * θ₁) * ((2 * (u₁ * z).re : ℂ) - u₁ * z) = star z := by
    have hu_norm : star u₁ * u₁ = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [u₁, Complex.conj_I, ← Complex.exp_add]
    have hconj : star (u₁ * z) = star u₁ * star z := (star_mul u₁ z).trans (mul_comm _ _)
    have h2re : (2 * ((u₁ * z).re : ℂ) : ℂ) = u₁ * z + star (u₁ * z) := by
      apply Complex.ext <;> simp <;> ring
    change u₁ * ((2 * ((u₁ * z).re : ℂ) : ℂ) - u₁ * z) = star z
    rw [h2re, add_sub_cancel_left, hconj, ← mul_assoc, mul_comm u₁ (star u₁), hu_norm, one_mul]
  have h3 := congrArg (Complex.exp (Complex.I * θ₁) • ·) h2
  rw [smul_smul, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul,
    hcoeff] at h3
  exact h3

private lemma dual_ℂ_eq_re_mul (f : StrongDual ℝ ℂ) :
    ∃ c : ℂ, (c ≠ 0 ↔ f ≠ 0) ∧ ∀ w : ℂ, f w = (c * w).re := by
  refine ⟨⟨f 1, -f Complex.I⟩, ?_, fun w ↦ ?_⟩
  · constructor
    · intro hc hf; apply hc; apply Complex.ext <;> simp [hf]
    · intro hf hc; apply hf; ext w
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
      rw [hw, map_add, map_smul, map_smul]
      have hre : f 1 = 0 := congrArg Complex.re hc
      have him : f Complex.I = 0 := neg_eq_zero.mp (congrArg Complex.im hc)
      simp [hre, him]
  · have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hw, map_add, map_smul, map_smul]
    simp [smul_eq_mul]; ring

private lemma convexHull_erase_notMem_of_mem_extremePoints {S : Finset ℂ} {z : ℂ}
    (hz : z ∈ (convexHull ℝ (S : Set ℂ)).extremePoints ℝ) :
    z ∉ convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ) := by
  have hconv : Convex ℝ (convexHull ℝ (S : Set ℂ) \ {z}) :=
    (isExtreme_singleton.mpr hz).convex_sdiff (convex_convexHull ℝ _)
  have hsub : ((S.erase z : Finset ℂ) : Set ℂ) ⊆ convexHull ℝ (S : Set ℂ) \ {z} := by
    intro y hy
    simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hy ⊢
    exact ⟨subset_convexHull ℝ (S : Set ℂ) hy.1, hy.2⟩
  intro hmem
  exact (convexHull_min hsub hconv hmem).2 rfl

private lemma exists_two_max_angles_of_mem_extremePoints_polytope {S : Finset ℂ} {z : ℂ}
    (hz : z ∈ (convexHull ℝ (S : Set ℂ)).extremePoints ℝ)
    (hne : (S.erase z).Nonempty) :
    ∃ θ₁ θ₂ : ℝ, Real.sin (θ₁ - θ₂) ≠ 0 ∧
      (∀ w ∈ convexHull ℝ (S : Set ℂ),
        (Complex.exp (Complex.I * θ₁) * w).re ≤ (Complex.exp (Complex.I * θ₁) * z).re) ∧
      (∀ w ∈ convexHull ℝ (S : Set ℂ),
        (Complex.exp (Complex.I * θ₂) * w).re ≤ (Complex.exp (Complex.I * θ₂) * z).re) := by
  let S' : Finset ℂ := S.erase z
  let K' : Set ℂ := convexHull ℝ (S' : Set ℂ)
  have hK'_conv : Convex ℝ K' := convex_convexHull ℝ _
  have hK'_comp : IsCompact K' := S'.finite_toSet.isCompact_convexHull ℝ
  have hz_not : z ∉ K' := convexHull_erase_notMem_of_mem_extremePoints hz
  obtain ⟨f, u, v, hlt, huv, hgt⟩ := _root_.geometric_hahn_banach_compact_closed hK'_conv hK'_comp
    (convex_singleton z) isClosed_singleton (Set.disjoint_singleton_right.mpr hz_not)
  have hf_lt : ∀ y ∈ S', f y < f z := fun y hy ↦
    (hlt y (subset_convexHull ℝ _ (Finset.mem_coe.mpr hy))).trans (huv.trans (hgt z rfl))
  obtain ⟨c, -, hfc⟩ := dual_ℂ_eq_re_mul f
  have hc_ne : c ≠ 0 := by
    rintro rfl
    obtain ⟨y₀, hy₀⟩ := hne
    have h0 := hf_lt y₀ hy₀
    simp [hfc] at h0
  let M := S'.sup' hne fun y ↦ (c * (y - z)).re
  have hM_neg : M < 0 := by
    obtain ⟨y₀, hy₀, hy₀eq⟩ := S'.exists_mem_eq_sup' hne fun y ↦ (c * (y - z)).re
    dsimp only [M]
    rw [hy₀eq]
    have h1 := hf_lt y₀ hy₀
    rw [hfc, hfc] at h1
    rw [mul_sub, Complex.sub_re]
    linarith
  let R := S'.sup' hne fun y ↦ |(Complex.I * c * (y - z)).re|
  have hR_nn : 0 ≤ R := by
    obtain ⟨y₀, _, hy₀eq⟩ := S'.exists_mem_eq_sup' hne fun y ↦ |(Complex.I * c * (y - z)).re|
    dsimp only [R]
    rw [hy₀eq]; exact abs_nonneg _
  let ε : ℝ := (-M) / (2 * (R + 1))
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hM_neg) (by positivity)
  let c' : ℂ := c + ε • (Complex.I * c)
  have hc'_ne : c' ≠ 0 := by
    intro h0
    have him : (star c * c').im = ‖c‖ ^ 2 * ε := by
      simp [c', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_im]
      ring
    rw [h0, mul_zero, Complex.zero_im] at him
    have hcn : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc_ne)
    nlinarith
  have hmax_c : ∀ w ∈ convexHull ℝ (S : Set ℂ), (c * w).re ≤ (c * z).re := by
    intro w hw
    let lc : ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ (c * u).re
        map_add' := fun _ _ ↦ by simp [mul_add]
        map_smul' := fun _ _ ↦ by simp [Complex.real_smul]; ring }
    refine convexHull_min (fun y hy ↦ ?_) ((convex_Iic (c * z).re).linear_preimage lc) hw
    change (c * y).re ≤ (c * z).re
    rcases eq_or_ne y z with rfl | hyz
    · exact le_rfl
    · have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨hyz, Finset.mem_coe.mp hy⟩
      have hle : (c * (y - z)).re ≤ M := Finset.le_sup' (fun u ↦ (c * (u - z)).re) hyS'
      rw [mul_sub, Complex.sub_re] at hle
      linarith [hM_neg]
  have hmax_c' : ∀ w ∈ convexHull ℝ (S : Set ℂ), (c' * w).re ≤ (c' * z).re := by
    intro w hw
    let lc' : ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ (c' * u).re
        map_add' := fun _ _ ↦ by simp [mul_add]
        map_smul' := fun _ _ ↦ by simp [Complex.real_smul]; ring }
    refine convexHull_min (fun y hy ↦ ?_) ((convex_Iic (c' * z).re).linear_preimage lc') hw
    change (c' * y).re ≤ (c' * z).re
    rcases eq_or_ne y z with rfl | hyz
    · exact le_rfl
    · have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨hyz, Finset.mem_coe.mp hy⟩
      have hle1 : (c * (y - z)).re ≤ M := Finset.le_sup' (fun u ↦ (c * (u - z)).re) hyS'
      have hle2 : |(Complex.I * c * (y - z)).re| ≤ R :=
        Finset.le_sup' (fun u ↦ |(Complex.I * c * (u - z)).re|) hyS'
      have hle2' : (Complex.I * c * (y - z)).re ≤ R := (le_abs_self _).trans hle2
      have hdiff : (c' * (y - z)).re = (c * (y - z)).re + ε * (Complex.I * c * (y - z)).re := by
        simp [c', add_mul, Complex.real_smul]; ring
      have hεR : ε * R < -M := by
        rw [show ε * R = (-M) * (R / (2 * (R + 1))) by dsimp [ε]; ring]
        have hlt1 : R / (2 * (R + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith [neg_pos.mpr hM_neg]
      have hmul_le : ε * (Complex.I * c * (y - z)).re ≤ ε * R :=
        mul_le_mul_of_nonneg_left hle2' hε_pos.le
      have hneg : (c' * (y - z)).re ≤ 0 := by linarith
      rw [mul_sub, Complex.sub_re] at hneg
      linarith
  let θ₁ := c.arg
  let θ₂ := c'.arg
  have hce1 : (‖c‖ : ℂ) * Complex.exp (Complex.I * θ₁) = c := by
    rw [mul_comm Complex.I (θ₁ : ℂ)]; exact Complex.norm_mul_exp_arg_mul_I c
  have hce2 : (‖c'‖ : ℂ) * Complex.exp (Complex.I * θ₂) = c' := by
    rw [mul_comm Complex.I (θ₂ : ℂ)]; exact Complex.norm_mul_exp_arg_mul_I c'
  have hsin : Real.sin (θ₁ - θ₂) ≠ 0 := by
    have him : ((‖c‖ * ‖c'‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(θ₁ - θ₂)) = c * star c' := by
      have hstar : star c' = (‖c'‖ : ℂ) * Complex.exp (-(Complex.I * ↑θ₂)) := by
        calc star c' = star ((‖c'‖ : ℂ) * Complex.exp (Complex.I * ↑θ₂)) := by rw [hce2]
          _ = star (Complex.exp (Complex.I * ↑θ₂)) * star (‖c'‖ : ℂ) := star_mul _ _
          _ = Complex.exp (-(Complex.I * ↑θ₂)) * (‖c'‖ : ℂ) := by
              rw [Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]; simp [Complex.conj_I]
          _ = (‖c'‖ : ℂ) * Complex.exp (-(Complex.I * ↑θ₂)) := mul_comm _ _
      calc ((‖c‖ * ‖c'‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(θ₁ - θ₂))
          = ((‖c‖ : ℂ) * Complex.exp (Complex.I * ↑θ₁)) *
              ((‖c'‖ : ℂ) * Complex.exp (-(Complex.I * ↑θ₂))) := by
              rw [Complex.ofReal_mul, Complex.ofReal_sub, mul_sub, Complex.exp_sub,
                Complex.exp_neg]
              ring
        _ = c * star c' := by rw [hce1, ← hstar]
    have hprod_im : (c * star c').im = -ε * ‖c‖ ^ 2 := by
      simp [c', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_im]
      ring
    have him_sin : (‖c‖ * ‖c'‖) * Real.sin (θ₁ - θ₂) = (c * star c').im := by
      have h1 := congrArg Complex.im him
      rw [← h1, mul_comm Complex.I ↑(θ₁ - θ₂), Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      simp
    intro h0
    rw [h0, mul_zero, hprod_im] at him_sin
    have hcn : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc_ne)
    nlinarith
  refine ⟨θ₁, θ₂, hsin, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    have hle := hmax_c w hw
    rw [← hce1, mul_assoc, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hle
    exact (mul_le_mul_iff_right₀ hpos).mp hle
  · have hpos : 0 < ‖c'‖ := norm_pos_iff.mpr hc'_ne
    have hle := hmax_c' w hw
    rw [← hce2, mul_assoc, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hle
    exact (mul_le_mul_iff_right₀ hpos).mp hle

/-- Every extreme point of a polytope numerical range `W(A)` has a simultaneous unit eigenvector for
`A` and `Aᴴ`, and therefore lies in `spectrum ℂ A`. -/
theorem hasEigenvector_of_mem_extremePoints_polytope_numericalRange (A : Matrix n n ℂ)
    (hpoly : Convex.IsPolytope A.numericalRange) {z : ℂ}
    (hz : z ∈ A.numericalRange.extremePoints ℝ) {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1)
    (hxz : ⟪x, A.toEuclideanLin x⟫_ℂ = z) :
    A *ᵥ x.ofLp = z • x.ofLp ∧ Aᴴ *ᵥ x.ofLp = star z • x.ofLp := by
  obtain ⟨S, hS⟩ := hpoly
  rw [← hS] at hz
  by_cases hne : (S.erase z).Nonempty
  · obtain ⟨θ₁, θ₂, hsin, h1, h2⟩ := exists_two_max_angles_of_mem_extremePoints_polytope hz hne
    rw [hS] at h1 h2
    rw [← hxz]
    exact hasEigenvector_of_sharpPoint_numericalRange A hx hsin
      (fun w hw ↦ by simpa [hxz] using h1 w hw) (fun w hw ↦ by simpa [hxz] using h2 w hw)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzS : z ∈ S := by
      have := extremePoints_convexHull_subset hz
      exact Finset.mem_coe.mp this
    have hSeq : S = {z} := by
      ext y; simp only [Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hyz
        have : y ∈ S.erase z := Finset.mem_erase.mpr ⟨hyz, hy⟩
        rw [hne] at this; exact Finset.notMem_empty _ this
      · rintro rfl; exact hzS
    have hW_sing : A.numericalRange = {z} := by
      rw [← hS, hSeq, Finset.coe_singleton, convexHull_singleton]
    have hsub : A - z • (1 : Matrix n n ℂ) = 0 := by
      rw [← numericalRadius_eq_zero_iff]
      refine le_antisymm ((numericalRadius_le_iff le_rfl).mpr fun w hw ↦ ?_)
        (numericalRadius_nonneg _)
      obtain ⟨y, hy, rfl⟩ := mem_numericalRange_iff.mp hw
      have hyz : ⟪y, A.toEuclideanLin y⟫_ℂ = z := by
        have hmem : ⟪y, A.toEuclideanLin y⟫_ℂ ∈ A.numericalRange :=
          mem_numericalRange_iff.mpr ⟨y, hy, rfl⟩
        rwa [hW_sing, Set.mem_singleton_iff] at hmem
      have hyy : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow]
      have h0 : ⟪y, (A - z • (1 : Matrix n n ℂ)).toEuclideanLin y⟫_ℂ = 0 := by
        rw [map_sub, map_smul, toEuclideanLin, toLpLin_one, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right, hyy,
          mul_one, hyz, sub_self]
      rw [h0, norm_zero]
    have hA_eq : A = z • (1 : Matrix n n ℂ) := sub_eq_zero.mp hsub
    rw [hA_eq, smul_mulVec, one_mulVec, conjTranspose_smul, conjTranspose_one, smul_mulVec,
      one_mulVec]
    exact ⟨rfl, rfl⟩

/-- Every extreme point of a polytope numerical range `W(A)` lies in `spectrum ℂ A`. -/
theorem mem_spectrum_of_mem_extremePoints_polytope_numericalRange (A : Matrix n n ℂ)
    (hpoly : Convex.IsPolytope A.numericalRange) {z : ℂ}
    (hz : z ∈ A.numericalRange.extremePoints ℝ) : z ∈ spectrum ℂ A := by
  obtain ⟨x, hx, hxz⟩ := mem_numericalRange_iff.mp hz.1
  have ⟨hAx, _⟩ := hasEigenvector_of_mem_extremePoints_polytope_numericalRange A hpoly hz hx hxz
  have hx0 : x.ofLp ≠ 0 := fun h0 ↦ by
    have : x = 0 := WithLp.ofLp_injective 2 h0
    simp [this] at hx
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hu
  have hmul : (z • (1 : Matrix n n ℂ) - A) *ᵥ x.ofLp = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hAx, sub_self]
  exact hx0 (eq_zero_of_mulVec_eq_zero ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hmul)

end KippenhahnSharpPoint

/-! ### 4. Supporting-Line Criteria and `Fin 2` Witnesses -/

section SupportingLines

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `W(A)` is a convex polytope, then `W(A) = convexHull ℝ (spectrum ℂ A)`. -/
theorem numericalRange_eq_convexHull_spectrum_of_isPolytope (A : Matrix n n ℂ)
    (hpoly : Convex.IsPolytope A.numericalRange) :
    A.numericalRange = convexHull ℝ (spectrum ℂ A) := by
  refine Subset.antisymm ?_
    (convexHull_min A.spectrum_subset_numericalRange (convex_numericalRange A))
  rw [hpoly.convexHull_extremePoints]
  exact convexHull_mono fun z hz ↦
    mem_spectrum_of_mem_extremePoints_polytope_numericalRange A hpoly hz

/-- If `W(A)` is a convex polytope, then
`W(A) = convexHull ℝ (A.charpoly.roots.toFinset : Set ℂ)`. -/
theorem numericalRange_eq_convexHull_roots_of_isPolytope (A : Matrix n n ℂ)
    (hpoly : Convex.IsPolytope A.numericalRange) :
    A.numericalRange = convexHull ℝ (A.charpoly.roots.toFinset : Set ℂ) := by
  rw [numericalRange_eq_convexHull_spectrum_of_isPolytope A hpoly]
  congr 1
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots A.charpoly_monic.ne_zero, ← Multiset.mem_toFinset, ← Finset.mem_coe]

/-- **Supporting-line characterization**: on a nonempty finite index type `n`, given any finite
subset `S : Finset ℂ` with `(S : Set ℂ) ⊆ A.numericalRange`, we have
`A.numericalRange = convexHull ℝ (S : Set ℂ)` iff for every rotation angle `θ : ℝ`,
`((Complex.exp (Complex.I * θ) • A).isHermitian_hermitianPart.maxEigenvalue : ℝ) ≤ ...` (every
supporting halfspace determined by `θ` contains `A.numericalRange`). -/
theorem numericalRange_eq_convexHull_iff_forall_angle [Nonempty n] (A : Matrix n n ℂ)
    {S : Finset ℂ} (hSne : S.Nonempty) (hSsub : (S : Set ℂ) ⊆ A.numericalRange) :
    A.numericalRange = convexHull ℝ (S : Set ℂ) ↔
      ∀ θ : ℝ, (Complex.exp (Complex.I * θ) • A).isHermitian_hermitianPart.maxEigenvalue ≤
        S.sup' hSne fun v ↦ (Complex.exp (Complex.I * θ) * v).re := by
  constructor
  · intro hW θ
    have hH := (Complex.exp (Complex.I * θ) • A).isHermitian_hermitianPart
    obtain ⟨v, hv, hmax⟩ := hH.exists_unit_re_inner_eq_maxEigenvalue
    have hre : (Complex.exp (Complex.I * θ) * ⟪v, A.toEuclideanLin v⟫_ℂ).re =
        hH.maxEigenvalue := by
      have h1 := (Complex.exp (Complex.I * θ) • A).inner_hermitianPart_eq_re v
      have h2 := congrArg Complex.re h1
      simp only [Complex.ofReal_re] at h2
      rw [← hmax]
      simpa [RCLike.re_to_complex, map_smul, inner_smul_right] using h2.symm
    rw [← hre]
    have hw_mem : ⟪v, A.toEuclideanLin v⟫_ℂ ∈ convexHull ℝ (S : Set ℂ) :=
      hW ▸ mem_numericalRange_iff.mpr ⟨v, hv, rfl⟩
    let M := S.sup' hSne fun u ↦ (Complex.exp (Complex.I * θ) * u).re
    let lθ : ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ (Complex.exp (Complex.I * θ) * u).re
        map_add' := fun _ _ ↦ by simp [mul_add]
        map_smul' := fun _ _ ↦ by simp [Complex.real_smul]; ring }
    have hconv : convexHull ℝ (S : Set ℂ) ⊆ {w : ℂ | (Complex.exp (Complex.I * θ) * w).re ≤ M} :=
      convexHull_min (fun u hu ↦ Finset.le_sup' (fun x ↦ (Complex.exp (Complex.I * θ) * x).re)
        (Finset.mem_coe.mp hu)) ((convex_Iic M).linear_preimage lθ)
    exact hconv hw_mem
  · intro hangle
    refine Subset.antisymm ?_ (convexHull_min hSsub (convex_numericalRange A))
    intro z hz
    by_contra hznot
    have hK_conv : Convex ℝ (convexHull ℝ (S : Set ℂ)) := convex_convexHull ℝ _
    have hK_comp : IsCompact (convexHull ℝ (S : Set ℂ)) := S.finite_toSet.isCompact_convexHull ℝ
    obtain ⟨f, u, v, hlt, huv, hgt⟩ := _root_.geometric_hahn_banach_compact_closed hK_conv hK_comp
      (convex_singleton z) isClosed_singleton (Set.disjoint_singleton_right.mpr hznot)
    obtain ⟨c, -, hfc⟩ := dual_ℂ_eq_re_mul f
    have hc_ne : c ≠ 0 := by
      rintro rfl
      obtain ⟨y₀, hy₀⟩ := hSne
      have h1 := (hlt y₀ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hy₀))).trans
        (huv.trans (hgt z rfl))
      simp [hfc] at h1
    let θ := c.arg
    have hce : (‖c‖ : ℂ) * Complex.exp (Complex.I * θ) = c := by
      rw [mul_comm Complex.I (θ : ℂ)]; exact Complex.norm_mul_exp_arg_mul_I c
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    have hfz : (Complex.exp (Complex.I * θ) * z).re >
        S.sup' hSne fun v ↦ (Complex.exp (Complex.I * θ) * v).re := by
      obtain ⟨v₀, hv₀, hv₀_eq⟩ := S.exists_mem_eq_sup' hSne
        fun v ↦ (Complex.exp (Complex.I * θ) * v).re
      rw [hv₀_eq]
      have h1 := (hlt v₀ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₀))).trans
        (huv.trans (hgt z rfl))
      rw [hfc, hfc, ← hce, mul_assoc, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h1
      exact (mul_lt_mul_iff_right₀ hc_pos).mp h1
    have hH := (Complex.exp (Complex.I * θ) • A).isHermitian_hermitianPart
    have hupper : (Complex.exp (Complex.I * θ) * z).re ≤ hH.maxEigenvalue := by
      obtain ⟨v, hv, rfl⟩ := mem_numericalRange_iff.mp hz
      have hre : (Complex.exp (Complex.I * θ) * ⟪v, A.toEuclideanLin v⟫_ℂ).re =
          RCLike.re ⟪v, (Complex.exp (Complex.I * θ) • A).hermitianPart.toEuclideanLin v⟫_ℂ := by
        have h1 := (Complex.exp (Complex.I * θ) • A).inner_hermitianPart_eq_re v
        have h2 := congrArg Complex.re h1
        simp only [Complex.ofReal_re] at h2
        simpa [RCLike.re_to_complex, map_smul, inner_smul_right] using h2.symm
      rw [hre]
      exact hH.re_inner_le_maxEigenvalue hv
    linarith [hangle θ]

/-- If `W(A)` is a convex polytope and has `Fintype.card n` distinct extreme points (or `m`
injective extreme points with `m = Fintype.card n`), then `A` is normal. -/
theorem isStarNormal_of_card_extremePoints_eq (A : Matrix n n ℂ)
    (hpoly : Convex.IsPolytope A.numericalRange)
    {p : Fin (Fintype.card n) → ℂ} (hp_inj : Function.Injective p)
    (hp_ext : ∀ i, p i ∈ A.numericalRange.extremePoints ℝ) :
    IsStarNormal A := by
  have heig : ∀ i, ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      A *ᵥ x.ofLp = p i • x.ofLp ∧ Aᴴ *ᵥ x.ofLp = star (p i) • x.ofLp := fun i ↦ by
    obtain ⟨x, hx, hxz⟩ := mem_numericalRange_iff.mp (hp_ext i).1
    exact ⟨x, hx, hasEigenvector_of_mem_extremePoints_polytope_numericalRange A hpoly (hp_ext i)
      hx hxz⟩
  choose u hu_norm huA huAh using heig
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, hu_norm i, RCLike.ofReal_one, one_pow]
    · simp only [hij, ↓reduceIte]
      have h1 : ⟪u i, A.toEuclideanLin (u j)⟫_ℂ = p j * ⟪u i, u j⟫_ℂ := by
        have hAj : A.toEuclideanLin (u j) = p j • u j :=
          WithLp.ofLp_injective 2 (by simpa using huA j)
        rw [hAj, inner_smul_right]
      have h2 : ⟪u i, A.toEuclideanLin (u j)⟫_ℂ = p i * ⟪u i, u j⟫_ℂ := by
        have hAi : Aᴴ.toEuclideanLin (u i) = star (p i) • u i :=
          WithLp.ofLp_injective 2 (by simpa using huAh i)
        rw [← LinearMap.adjoint_inner_left A.toEuclideanLin,
          ← toEuclideanLin_conjTranspose_eq_adjoint, hAi, inner_smul_left, RCLike.star_def,
          starRingEnd_self_apply]
      have hsub : (p j - p i) * ⟪u i, u j⟫_ℂ = 0 := by linear_combination h1.symm - h2.symm
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hp_inj.ne hij).symm)
  let b : OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n) :=
    OrthonormalBasis.mk hu_orth
      (hu_orth.linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_fin, finrank_euclideanSpace])).ge
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let b' := b.reindex e.symm
  let U : Matrix n n ℂ :=
    (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b'.toBasis
  have hU : U ∈ unitaryGroup n ℂ :=
    (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b'
  rw [isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star]
  refine ⟨U, hU, p ∘ e, ?_⟩
  have hb'_eq : ∀ i : n, A.toEuclideanLin (b' i) = (p (e i)) • b' i := fun i ↦ by
    have hbi : b' i = u (e i) := by
      simp [b', b, OrthonormalBasis.coe_mk]
    rw [hbi]
    exact WithLp.ofLp_injective 2 (by simpa using huA (e i))
  have hAU : A * U = U * diagonal (p ∘ e) := by
    apply Matrix.toEuclideanLin.injective
    apply (EuclideanSpace.basisFun n ℂ).toBasis.ext
    intro i
    simp only [toLpLin_apply, ← mulVec_mulVec, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
    have hcol : U *ᵥ Pi.single i (1 : ℂ) = (b' i).ofLp := by
      ext j
      simp [U, mulVec_single, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    rw [hcol, diagonal_mulVec_single, mul_one,
      show Pi.single i ((p ∘ e) i) = ((p ∘ e) i) • Pi.single i (1 : ℂ) from by
        ext j; simp [Pi.single_apply, smul_eq_mul],
      mulVec_smul, hcol]
    simpa [toLpLin_apply, Function.comp_apply] using hb'_eq i
  calc A = (A * U) * star U := by
          rw [Matrix.mul_assoc, mem_unitaryGroup_iff.mp hU, Matrix.mul_one]
    _ = U * diagonal (p ∘ e) * star U := by rw [hAU]

end SupportingLines

/-! ### 5. Concrete `Fin 2` Polygonal and Non-Polygonal Witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: `diagonal ![1, Complex.I]` is normal, its numerical range is
`convexHull ℝ {1, Complex.I}`, and both extreme points `1` and `Complex.I` lie in its spectrum. -/
theorem diagOneI_polytopal_witness :
    let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, Complex.I]
    IsStarNormal D ∧ D.numericalRange = convexHull ℝ {1, Complex.I} ∧
      (1 : ℂ) ∈ spectrum ℂ D ∧ Complex.I ∈ spectrum ℂ D := by
  intro D
  have hnorm : IsStarNormal D := by
    rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp [mul_comm]
  have hW : D.numericalRange = convexHull ℝ {1, Complex.I} := by
    rw [numericalRange_diagonal]
    congr 1; ext z; simp [or_comm]
  have hspec1 : (1 : ℂ) ∈ spectrum ℂ D := by rw [spectrum_diagonal]; exact ⟨0, rfl⟩
  have hspecI : Complex.I ∈ spectrum ℂ D := by rw [spectrum_diagonal]; exact ⟨1, rfl⟩
  exact ⟨hnorm, hW, hspec1, hspecI⟩

/-- Negative supporting-line witness on `Fin 2`: the nilpotent shift `N = Matrix.single 0 1 1`
has `spectrum ℂ N = {0}`, `W(N) = closedBall 0 (1 / 2)`, and fails the `θ = 0` supporting-line
inequality because `maxEigenvalue (H(N)) = 1 / 2 > 0`. -/
theorem nilpotentShift_supportingLine_counterexample :
    let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    spectrum ℂ N = {0} ∧
      (0 : ℝ) < N.isHermitian_hermitianPart.maxEigenvalue ∧
      ¬ Convex.IsPolytope N.numericalRange := by
  intro N
  have hspec : spectrum ℂ N = {0} := by
    ext z
    simp only [Set.mem_singleton_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - N).det = z ^ 2 := by
      rw [det_fin_two]
      simp [N]
      ring
    rw [hdet, sq_eq_zero_iff]
  have hpos : (0 : ℝ) < N.isHermitian_hermitianPart.maxEigenvalue := by
    have h1 : ((1 / 2 : ℝ) : ℂ) ∈ N.numericalRange := by
      rw [numericalRange_single_zero_one_fin_two, Metric.mem_closedBall, dist_zero_right]
      norm_num
    obtain ⟨x, hx, hxz⟩ := mem_numericalRange_iff.mp h1
    have hre : RCLike.re ⟪x, N.hermitianPart.toEuclideanLin x⟫_ℂ = 1 / 2 := by
      have h0 := N.inner_hermitianPart_eq_re x
      rw [hxz] at h0
      exact_mod_cast congrArg Complex.re h0
    have hle := N.isHermitian_hermitianPart.re_inner_le_maxEigenvalue hx
    linarith
  refine ⟨hspec, hpos, fun hpoly ↦ ?_⟩
  have heq := numericalRange_eq_convexHull_spectrum_of_isPolytope N hpoly
  rw [hspec, convexHull_singleton, numericalRange_single_zero_one_fin_two] at heq
  have hmem : ((1 / 2 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [heq, Set.mem_singleton_iff] at hmem
  have hre := congrArg Complex.re hmem
  norm_num at hre

end Witnesses

end Matrix
