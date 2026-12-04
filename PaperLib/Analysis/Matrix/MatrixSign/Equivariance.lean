module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor

/-!
# Equivariance, Outer-Product Sums, and Trace Identities for Matrix Polar Factors

This module establishes left and right isometric equivariance, two-sided unitary and real
orthogonal equivariance, positive-definite collapse and sandwich cancellation, orthonormal-column
rank-one outer-product sums, square-root Gram factorization equivariance, and Frobenius trace
duality pairings with `Matrix.nuclearNorm` for the canonical rectangular polar factor
`PaperLib.Matrix.polarFactor`.

## Main results

* `PaperLib.Matrix.polarFactor_isometry_mul`, `PaperLib.Matrix.polarFactor_isometry_mul_real`,
  `PaperLib.Matrix.polarFactor_mul_conjTranspose_isometry`,
  `PaperLib.Matrix.polarFactor_mul_transpose_isometry`,
  `PaperLib.Matrix.polarFactor_unitary_mul_mul_unitary`,
  `PaperLib.Matrix.polarFactor_orthogonal_mul_mul_orthogonal`: one-sided isometric and two-sided
  unitary/orthogonal equivariance of `PaperLib.Matrix.polarFactor`.
* `PaperLib.Matrix.PosDef.polarFactor_eq_one`,
  `PaperLib.Matrix.polarFactor_isometry_mul_posDef_mul_conjTranspose_isometry`,
  `PaperLib.Matrix.polarFactor_isometry_mul_posDef_mul_transpose_isometry`: positive-definite
  identity collapse and isometric sandwich cancellation.
* `PaperLib.Matrix.polarFactor_sum_vecMulVec_orthonormal`: closed-form polar factor for a finite
  sum of rank-one outer products `u i ⊗ v i` with orthonormal left family and orthogonal right
  family.
* `PaperLib.Matrix.sqrt_mul_conjTranspose_mul_polarFactor_sqrt_mul`,
  `PaperLib.Matrix.sqrt_mul_transpose_mul_polarFactor_sqrt_mul`: Gram square-root factorization
  identity
  `(M * Mᴴ)^{1/2} * polarFactor ((M * Mᴴ)^{1/2} * A) = M * polarFactor (Mᴴ * A)`.
* `PaperLib.Matrix.trace_polarFactor_transpose_mul`,
  `PaperLib.Matrix.trace_transpose_mul_polarFactor`: trace pairing
  `((polarFactor A)ᵀ * A).trace = Matrix.nuclearNorm A` and its transposed counterpart.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  DOI `10.1137/1.9780898717778`.
* N. J. Higham, *Computing the Polar Decomposition—with Applications*, SIAM J. Sci. Statist.
  Comput. 7 (1986), no. 4, 1160–1174, DOI `10.1137/0907079`.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002,
  DOI `10.1137/1.9780898718027`.
-/

public section

open scoped ComplexOrder MatrixOrder

namespace PaperLib.Matrix

open _root_.Matrix
open scoped PaperLib.Matrix

/-! ### 1. Isometric, Unitary, and Orthogonal Equivariance -/

section IsometryEquivariance

/-- Left multiplication by an isometric matrix (`Uᴴ * U = 1`) is equivariant for
`PaperLib.Matrix.polarFactor`: `polarFactor (U * A) = U * polarFactor A`. -/
theorem polarFactor_isometry_mul {𝕜 m n r : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {U : Matrix m r 𝕜} (hU : Uᴴ * U = 1) (A : Matrix r n 𝕜) :
    polarFactor (U * A) = U * polarFactor A := by
  have hgram : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    calc
      (U * A)ᴴ * (U * A) = Aᴴ * (Uᴴ * U) * A := by
        simp only [conjTranspose_mul, _root_.Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hU, _root_.Matrix.mul_one]
  have hkerA : ∀ x : n → 𝕜, A *ᵥ x = 0 → polarFactor A *ᵥ x = 0 :=
    (eq_polarFactor_iff.mp rfl).2
  symm
  refine eq_polarFactor ?_ fun x hx ↦ ?_
  · rw [hgram, _root_.Matrix.mul_assoc, polarFactor_mul_sqrt_conjTranspose_mul_self]
  · have hAx : A *ᵥ x = 0 := by
      have hmul := congrArg (Uᴴ *ᵥ ·) hx
      rw [mulVec_zero, mulVec_mulVec, ← _root_.Matrix.mul_assoc, hU, _root_.Matrix.one_mul] at hmul
      exact hmul
    rw [← mulVec_mulVec, hkerA x hAx, mulVec_zero]

/-- Over `ℝ`, left multiplication by an isometric matrix (`Uᵀ * U = 1`) is equivariant for
`PaperLib.Matrix.polarFactor`: `polarFactor (U * A) = U * polarFactor A`. -/
theorem polarFactor_isometry_mul_real {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) (A : Matrix r n ℝ) :
    polarFactor (U * A) = U * polarFactor A := by
  have hU' : Uᴴ * U = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hU
  exact polarFactor_isometry_mul hU' A

/-- Right multiplication by the conjugate transpose of an isometric matrix (`Vᴴ * V = 1`) is
equivariant for `PaperLib.Matrix.polarFactor`: `polarFactor (A * Vᴴ) = polarFactor A * Vᴴ`. -/
theorem polarFactor_mul_conjTranspose_isometry {𝕜 m n r : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {V : Matrix n r 𝕜} (hV : Vᴴ * V = 1) (A : Matrix m r 𝕜) :
    polarFactor (A * Vᴴ) = polarFactor A * Vᴴ := by
  classical
  apply conjTranspose_injective
  rw [← polarFactor_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    polarFactor_isometry_mul hV Aᴴ, polarFactor_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]

/-- Over `ℝ`, right multiplication by the transpose of an isometric matrix (`Vᵀ * V = 1`) is
equivariant for `PaperLib.Matrix.polarFactor`: `polarFactor (A * Vᵀ) = polarFactor A * Vᵀ`. -/
theorem polarFactor_mul_transpose_isometry {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : Vᵀ * V = 1) (A : Matrix m r ℝ) :
    polarFactor (A * Vᵀ) = polarFactor A * Vᵀ := by
  have hV' : Vᴴ * V = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    polarFactor_mul_conjTranspose_isometry hV' A

/-- Two-sided unitary equivariance of `PaperLib.Matrix.polarFactor` for
`U ∈ Matrix.unitaryGroup m 𝕜` and `V ∈ Matrix.unitaryGroup n 𝕜`. -/
theorem polarFactor_unitary_mul_mul_unitary {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : _root_.Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜) (V : _root_.Matrix.unitaryGroup n 𝕜) :
    polarFactor ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)) =
      (U : Matrix m m 𝕜) * polarFactor A * (V : Matrix n n 𝕜) := by
  have hU : (U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using (_root_.Matrix.mem_unitaryGroup_iff'.mp U.2)
  have hV : ((V : Matrix n n 𝕜)ᴴ)ᴴ * (V : Matrix n n 𝕜)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    simpa only [star_eq_conjTranspose] using (_root_.Matrix.mem_unitaryGroup_iff.mp V.2)
  have hA : (U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜) =
      ((U : Matrix m m 𝕜) * A) * ((V : Matrix n n 𝕜)ᴴ)ᴴ := by
    rw [conjTranspose_conjTranspose]
  rw [hA, polarFactor_mul_conjTranspose_isometry hV ((U : Matrix m m 𝕜) * A),
    polarFactor_isometry_mul hU A, conjTranspose_conjTranspose]

/-- Two-sided real orthogonal equivariance of `PaperLib.Matrix.polarFactor` for
`U ∈ Matrix.orthogonalGroup m ℝ` and `V ∈ Matrix.orthogonalGroup n ℝ`. -/
theorem polarFactor_orthogonal_mul_mul_orthogonal {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : _root_.Matrix.orthogonalGroup m ℝ) (A : Matrix m n ℝ)
    (V : _root_.Matrix.orthogonalGroup n ℝ) :
    polarFactor ((U : Matrix m m ℝ) * A * (V : Matrix n n ℝ)) =
      (U : Matrix m m ℝ) * polarFactor A * (V : Matrix n n ℝ) := by
  have hU : (U : Matrix m m ℝ)ᵀ * (U : Matrix m m ℝ) = 1 :=
    (_root_.Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.2
  have hV : ((V : Matrix n n ℝ)ᵀ)ᵀ * (V : Matrix n n ℝ)ᵀ = 1 := by
    rw [transpose_transpose]
    exact (_root_.Matrix.mem_orthogonalGroup_iff n ℝ).mp V.2
  have hA : (U : Matrix m m ℝ) * A * (V : Matrix n n ℝ) =
      ((U : Matrix m m ℝ) * A) * ((V : Matrix n n ℝ)ᵀ)ᵀ := by
    rw [transpose_transpose]
  rw [hA, polarFactor_mul_transpose_isometry hV ((U : Matrix m m ℝ) * A),
    polarFactor_isometry_mul_real hU A, transpose_transpose]

end IsometryEquivariance

/-! ### 2. Positive Definite Collapse and Isometric Sandwich Cancellation -/

section PosDefSandwich

/-- A positive definite matrix has canonical polar factor equal to the identity:
`B.PosDef → polarFactor B = 1`. -/
theorem PosDef.polarFactor_eq_one {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.PosDef) :
    polarFactor B = 1 := by
  have hsqrt : CFC.sqrt (Bᴴ * B) = B := by
    rw [hB.isHermitian.eq]
    exact CFC.sqrt_unique rfl hB.posSemidef.nonneg
  symm
  refine eq_polarFactor ?_ fun x hx ↦ ?_
  · rw [hsqrt, _root_.Matrix.one_mul]
  · have hx0 : x = 0 := hB.mulVec_injective (by simpa only [mulVec_zero] using hx)
    rw [hx0, mulVec_zero]

/-- Isometric sandwich cancellation with a positive definite middle factor: if `Uᴴ * U = 1`,
`Vᴴ * V = 1`, and `B.PosDef`, then `polarFactor (U * B * Vᴴ) = U * Vᴴ`. -/
theorem polarFactor_isometry_mul_posDef_mul_conjTranspose_isometry {𝕜 m n r : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {U : Matrix m r 𝕜} {V : Matrix n r 𝕜} {B : Matrix r r 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hB : B.PosDef) :
    polarFactor (U * B * Vᴴ) = U * Vᴴ := by
  rw [polarFactor_mul_conjTranspose_isometry hV (U * B), polarFactor_isometry_mul hU B,
    PosDef.polarFactor_eq_one hB, _root_.Matrix.mul_one]

/-- Over `ℝ`, isometric sandwich cancellation with a positive definite middle factor: if
`Uᵀ * U = 1`, `Vᵀ * V = 1`, and `B.PosDef`, then `polarFactor (U * B * Vᵀ) = U * Vᵀ`. -/
theorem polarFactor_isometry_mul_posDef_mul_transpose_isometry {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {B : Matrix r r ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hB : B.PosDef) :
    polarFactor (U * B * Vᵀ) = U * Vᵀ := by
  rw [polarFactor_mul_transpose_isometry hV (U * B), polarFactor_isometry_mul_real hU B,
    PosDef.polarFactor_eq_one hB, _root_.Matrix.mul_one]

end PosDefSandwich

/-! ### 3. Rank-One Outer-Product Sums with Orthonormal Left Family -/

section OuterProductSum

private lemma dotProduct_self_nonneg_real {n : Type*} [Fintype n] (w : n → ℝ) :
    0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {w : n → ℝ}
    (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  have hnonneg : 0 ≤ w ⬝ᵥ w := dotProduct_self_nonneg_real w
  have hne : w ⬝ᵥ w ≠ 0 := by
    intro hzero
    exact hw (dotProduct_self_eq_zero.mp hzero)
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- Polar factor of a finite sum of rank-one outer products `∑ i, vecMulVec (u i) (v i)` when
`u` is an orthonormal family and the vectors `v i` are pairwise orthogonal (allowing some `v i` to
vanish). -/
theorem polarFactor_sum_vecMulVec_orthonormal {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {u : r → m → ℝ} {v : r → n → ℝ}
    (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hv : ∀ i j, i ≠ j → v i ⬝ᵥ v j = 0) :
    polarFactor (∑ i : r, _root_.Matrix.vecMulVec (u i) (v i)) =
      ∑ i : r, if v i = 0 then 0
        else (Real.sqrt (v i ⬝ᵥ v i))⁻¹ • _root_.Matrix.vecMulVec (u i) (v i) := by
  classical
  let rpos := {i : r // v i ≠ 0}
  let σ : r → ℝ := fun i ↦ Real.sqrt (v i ⬝ᵥ v i)
  have hσ_pos : ∀ k : rpos, 0 < σ k.1 := fun k ↦
    Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero k.2)
  let U : Matrix m rpos ℝ := _root_.Matrix.of fun a k ↦ u k.1 a
  let V : Matrix n rpos ℝ := _root_.Matrix.of fun b k ↦ (σ k.1)⁻¹ * v k.1 b
  have hU : Uᵀ * U = 1 := by
    ext k₁ k₂
    simp only [_root_.Matrix.mul_apply, _root_.Matrix.transpose_apply, U, _root_.Matrix.of_apply,
      _root_.Matrix.one_apply]
    have hdot : u k₁.1 ⬝ᵥ u k₂.1 = if k₁.1 = k₂.1 then 1 else 0 := hu k₁.1 k₂.1
    simpa only [dotProduct, Subtype.coe_inj] using hdot
  have hV : Vᵀ * V = 1 := by
    ext k₁ k₂
    simp only [_root_.Matrix.mul_apply, _root_.Matrix.transpose_apply, V, _root_.Matrix.of_apply,
      _root_.Matrix.one_apply]
    have hfactor :
        ∑ b : n, ((σ k₁.1)⁻¹ * v k₁.1 b) * ((σ k₂.1)⁻¹ * v k₂.1 b) =
          (σ k₁.1)⁻¹ * (σ k₂.1)⁻¹ * (v k₁.1 ⬝ᵥ v k₂.1) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor]
    by_cases hk : k₁ = k₂
    · subst hk
      have hne : σ k₁.1 ≠ 0 := (hσ_pos k₁).ne'
      have hsq : v k₁.1 ⬝ᵥ v k₁.1 = σ k₁.1 * σ k₁.1 :=
        (Real.mul_self_sqrt (dotProduct_self_nonneg_real (v k₁.1))).symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsq]
      field_simp [hne]
    · have hne : k₁.1 ≠ k₂.1 := fun h ↦ hk (Subtype.ext h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), hv k₁.1 k₂.1 hne, mul_zero]
  have hA : ∑ i : r, _root_.Matrix.vecMulVec (u i) (v i) =
      U * _root_.Matrix.diagonal (fun k : rpos ↦ σ k.1) * Vᵀ := by
    ext a b
    rw [_root_.Matrix.sum_apply, _root_.Matrix.mul_apply]
    have hrhs :
        ∑ k : rpos, (U * _root_.Matrix.diagonal (fun k : rpos ↦ σ k.1)) a k * Vᵀ k b =
          ∑ k : rpos, u k.1 a * v k.1 b := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne : σ k.1 ≠ 0 := (hσ_pos k).ne'
      simp only [_root_.Matrix.mul_diagonal, _root_.Matrix.transpose_apply, U, V,
        _root_.Matrix.of_apply]
      field_simp [hne]
    rw [hrhs]
    have hfilt :
        (∑ i : r, _root_.Matrix.vecMulVec (u i) (v i) a b) =
          ∑ i ∈ Finset.univ.filter (fun i : r ↦ v i ≠ 0), u i a * v i b := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : r ↦ v i ≠ 0)]
      have hzero :
          ∑ i ∈ Finset.univ.filter (fun i : r ↦ ¬ v i ≠ 0),
            _root_.Matrix.vecMulVec (u i) (v i) a b = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hvi : v i = 0 := by simpa using (Finset.mem_filter.mp hi).2
        simp [_root_.Matrix.vecMulVec_apply, hvi]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ _root_.Matrix.vecMulVec_apply (u i) (v i) a b
    rw [hfilt]
    exact Finset.sum_subtype (Finset.univ.filter (fun i : r ↦ v i ≠ 0))
      (fun i ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun i ↦ u i a * v i b)
  rw [polarFactor_eq_mul_transpose_of_real_svd_pos hU hV hσ_pos hA]
  ext a b
  rw [_root_.Matrix.sum_apply, _root_.Matrix.mul_apply]
  have hrhs :
      (∑ i : r, (if v i = 0 then (0 : Matrix m n ℝ)
        else (σ i)⁻¹ • _root_.Matrix.vecMulVec (u i) (v i)) a b) =
        ∑ i ∈ Finset.univ.filter (fun i : r ↦ v i ≠ 0),
          u i a * ((σ i)⁻¹ * v i b) := by
    have hsplit :
        (∑ i : r, (if v i = 0 then (0 : Matrix m n ℝ)
          else (σ i)⁻¹ • _root_.Matrix.vecMulVec (u i) (v i)) a b) =
          ∑ i ∈ Finset.univ.filter (fun i : r ↦ v i ≠ 0),
            ((if v i = 0 then (0 : Matrix m n ℝ)
              else (σ i)⁻¹ • _root_.Matrix.vecMulVec (u i) (v i)) a b) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : r ↦ v i ≠ 0)]
      have hzero :
          ∑ i ∈ Finset.univ.filter (fun i : r ↦ ¬ v i ≠ 0),
            (if v i = 0 then (0 : Matrix m n ℝ)
              else (σ i)⁻¹ • _root_.Matrix.vecMulVec (u i) (v i)) a b = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hvi : v i = 0 := by simpa using (Finset.mem_filter.mp hi).2
        simp [hvi]
      rw [hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hvi : v i ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvi)]
    simp only [_root_.Matrix.smul_apply, _root_.Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  rw [hrhs]
  have hsub :
      ∑ k : rpos, U a k * Vᵀ k b =
        ∑ k : rpos, u k.1 a * ((σ k.1)⁻¹ * v k.1 b) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [U, V, _root_.Matrix.transpose_apply]
  rw [hsub]
  exact (Finset.sum_subtype (Finset.univ.filter (fun i : r ↦ v i ≠ 0))
    (fun i ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun i ↦ u i a * ((σ i)⁻¹ * v i b))).symm

end OuterProductSum

/-! ### 4. Gram Square-Root Factorization Identity -/

section SqrtFactorization

/-- Factorized polar identity over `[RCLike 𝕜]`:
`CFC.sqrt (M * Mᴴ) * polarFactor (CFC.sqrt (M * Mᴴ) * A) = M * polarFactor (Mᴴ * A)`. -/
theorem sqrt_mul_conjTranspose_mul_polarFactor_sqrt_mul {𝕜 m n r : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n]
    (M : Matrix m r 𝕜) (A : Matrix m n 𝕜) :
    CFC.sqrt (M * Mᴴ) * polarFactor (CFC.sqrt (M * Mᴴ) * A) = M * polarFactor (Mᴴ * A) := by
  classical
  let S : Matrix m m 𝕜 := CFC.sqrt (M * Mᴴ)
  have hS_psd : S.PosSemidef := _root_.Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M * Mᴴ))
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hS_sq : S * S = M * Mᴴ :=
    CFC.sqrt_mul_sqrt_self (M * Mᴴ) (posSemidef_self_mul_conjTranspose M).nonneg
  have hgram : (Mᴴ * A)ᴴ * (Mᴴ * A) = (S * A)ᴴ * (S * A) := by
    calc
      (Mᴴ * A)ᴴ * (Mᴴ * A) = Aᴴ * (M * Mᴴ) * A := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, _root_.Matrix.mul_assoc]
      _ = Aᴴ * (S * S) * A := by rw [hS_sq]
      _ = (S * A)ᴴ * (S * A) := by
        simp only [conjTranspose_mul, hS_herm, _root_.Matrix.mul_assoc]
  have hSM : (polarFactor M)ᴴ * S = Mᴴ := by
    have hM : S * polarFactor M = M := sqrt_mul_conjTranspose_self_mul_polarFactor M
    have hMt := congrArg _root_.Matrix.conjTranspose hM
    rwa [conjTranspose_mul, hS_herm] at hMt
  have hkerSA : ∀ x : n → 𝕜, (S * A) *ᵥ x = 0 → polarFactor (S * A) *ᵥ x = 0 :=
    (eq_polarFactor_iff.mp rfl).2
  have hPF : (polarFactor M)ᴴ * polarFactor (S * A) = polarFactor (Mᴴ * A) := by
    refine eq_polarFactor ?_ fun x hx ↦ ?_
    · rw [hgram, _root_.Matrix.mul_assoc, polarFactor_mul_sqrt_conjTranspose_mul_self,
        ← _root_.Matrix.mul_assoc, hSM]
    · have hdot : star ((S * A) *ᵥ x) ⬝ᵥ ((S * A) *ᵥ x) = 0 := by
        calc
          star ((S * A) *ᵥ x) ⬝ᵥ ((S * A) *ᵥ x)
              = star x ᵥ* ((S * A)ᴴ * (S * A)) ⬝ᵥ x := by
                rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
          _ = star x ᵥ* ((Mᴴ * A)ᴴ * (Mᴴ * A)) ⬝ᵥ x := by rw [hgram]
          _ = star ((Mᴴ * A) *ᵥ x) ⬝ᵥ ((Mᴴ * A) *ᵥ x) := by
                rw [← vecMul_vecMul, ← dotProduct_mulVec, ← star_mulVec]
          _ = 0 := by rw [hx, star_zero, zero_dotProduct]
      have hSAx : (S * A) *ᵥ x = 0 := dotProduct_star_self_eq_zero.mp hdot
      rw [← mulVec_mulVec, hkerSA x hSAx, mulVec_zero]
  calc
    S * polarFactor (S * A)
        = (M * (polarFactor M)ᴴ) * polarFactor (S * A) := by
          rw [mul_conjTranspose_polarFactor_eq_sqrt]
    _ = M * ((polarFactor M)ᴴ * polarFactor (S * A)) := by rw [_root_.Matrix.mul_assoc]
    _ = M * polarFactor (Mᴴ * A) := by rw [hPF]

/-- Over `ℝ`, factorized polar identity:
`CFC.sqrt (M * Mᵀ) * polarFactor (CFC.sqrt (M * Mᵀ) * A) = M * polarFactor (Mᵀ * A)`. -/
theorem sqrt_mul_transpose_mul_polarFactor_sqrt_mul {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n]
    (M : Matrix m r ℝ) (A : Matrix m n ℝ) :
    CFC.sqrt (M * Mᵀ) * polarFactor (CFC.sqrt (M * Mᵀ) * A) = M * polarFactor (Mᵀ * A) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    sqrt_mul_conjTranspose_mul_polarFactor_sqrt_mul M A

end SqrtFactorization

/-! ### 5. Trace Pairing with the Nuclear Norm -/

section TraceNuclearNorm

/-- Pairing `polarFactor A` on the left against `A` attains the nuclear norm:
`((polarFactor A)ᵀ * A).trace = Matrix.nuclearNorm A`. -/
theorem trace_polarFactor_transpose_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ((polarFactor A)ᵀ * A).trace = _root_.Matrix.nuclearNorm A := by
  obtain ⟨U, V, σ, hU, hV, hσ, hA⟩ := exists_compactSVD_pos A
  rw [polarFactor_eq_mul_transpose_of_real_svd_pos hU hV hσ hA]
  exact trace_transpose_mul_of_svd hU hV (fun i ↦ (hσ i).le) hA

/-- Pairing `Aᵀ` with `polarFactor A` attains the nuclear norm:
`(Aᵀ * polarFactor A).trace = Matrix.nuclearNorm A`. -/
theorem trace_transpose_mul_polarFactor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    (Aᵀ * polarFactor A).trace = _root_.Matrix.nuclearNorm A := by
  have htr : (Aᵀ * polarFactor A).trace = ((polarFactor A)ᵀ * A).trace := by
    rw [← _root_.Matrix.trace_transpose (Aᵀ * polarFactor A), _root_.Matrix.transpose_mul,
      _root_.Matrix.transpose_transpose]
  exact htr.trans (trace_polarFactor_transpose_mul A)

end TraceNuclearNorm

end PaperLib.Matrix
