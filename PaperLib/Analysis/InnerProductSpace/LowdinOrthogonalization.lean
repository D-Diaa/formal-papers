module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Löwdin Symmetric and Canonical Orthogonalization

This file develops Löwdin's symmetric and canonical orthogonalization procedures for finite
families of vectors `c : ι → E` in an inner product space over `𝕜` (`[RCLike 𝕜]`), together with
the Carlson–Keller minimal Frobenius distortion theorem.

## Main declarations

* `InnerProductSpace.lowdinSqrt`, `InnerProductSpace.lowdinInvSqrt`: the positive semidefinite
  square root `(gram 𝕜 c)^{1/2}` and its matrix inverse `(gram 𝕜 c)^{-1/2}`, with `_def`,
  Hermitianity, positive (semi)definiteness, algebraic inversion laws, spectral representation,
  and characterization on orthonormal families.
* `InnerProductSpace.lowdinSymm`, `InnerProductSpace.lowdinSymmOrthonormalBasis`: Löwdin's
  symmetric orthogonalization `∑ k, (gram 𝕜 c)^{-1/2}_{k i} • c k` and its bundled
  `OrthonormalBasis ι 𝕜 E`, with orthonormality, span equality, reconstruction
  `c i = ∑ k, lowdinSqrt 𝕜 c k i • lowdinSymm 𝕜 c k`, and the cross-Gram identity
  `⟪lowdinSymm 𝕜 c i, c j⟫_𝕜 = lowdinSqrt 𝕜 c i j`.
* Symmetry and equivariance: `InnerProductSpace.lowdinGram_map_linearIsometry`,
  `InnerProductSpace.lowdinSqrt_map_linearIsometry`,
  `InnerProductSpace.lowdinInvSqrt_map_linearIsometry`, `InnerProductSpace.map_lowdinSymm`,
  `InnerProductSpace.lowdinSqrt_comp_equiv`, `InnerProductSpace.lowdinInvSqrt_comp_equiv`,
  and `InnerProductSpace.lowdinSymm_comp_equiv`.
* Carlson–Keller / Löwdin minimal Frobenius distortion theorem:
  `InnerProductSpace.sum_norm_sq_sub_eq_sum_norm_sq_add_spectral`,
  `InnerProductSpace.sum_norm_sq_sub_lowdinSymm_le`,
  `InnerProductSpace.sum_norm_sq_sub_lowdinSymm_eq_iff`, and
  `InnerProductSpace.sum_norm_sq_sub_lowdinSymm_lt_of_ne`.
* `InnerProductSpace.lowdinCan`: Löwdin's canonical orthogonalization via the eigenvectors and
  eigenvalues of `Matrix.gram 𝕜 c`, with `orthonormal_lowdinCan`, `span_lowdinCan`, and the
  unitary transformation relating `lowdinSymm` and `lowdinCan`.
* Concrete non-vacuity and sharpness witness on `EuclideanSpace ℝ (Fin 2)`:
  `InnerProductSpace.lowdinWitnessFamily`, proving linear independence, non-orthogonality,
  orthonormality of `lowdinSymm`, equality of Gram–Schmidt with the standard basis, and strict
  Frobenius optimality of `lowdinSymm` over Gram–Schmidt.
-/

public section

open scoped ComplexOrder MatrixOrder InnerProductSpace ComplexConjugate

namespace InnerProductSpace

section Sqrt

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype ι] [DecidableEq ι]

variable (𝕜) in
/-- The positive semidefinite square root `S^{1/2}` of the Gram matrix `S = Matrix.gram 𝕜 c`
of a finite family `c : ι → E`. -/
noncomputable def lowdinSqrt (c : ι → E) : Matrix ι ι 𝕜 :=
  CFC.sqrt (Matrix.gram 𝕜 c)

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.lowdinSqrt`. -/
theorem lowdinSqrt_def (c : ι → E) : lowdinSqrt 𝕜 c = CFC.sqrt (Matrix.gram 𝕜 c) := by
  rfl

variable (𝕜) in
/-- The inverse square root `S^{-1/2} = (S^{1/2})⁻¹` of the Gram matrix `S = Matrix.gram 𝕜 c`
of a finite family `c : ι → E`. -/
noncomputable def lowdinInvSqrt (c : ι → E) : Matrix ι ι 𝕜 :=
  (lowdinSqrt 𝕜 c)⁻¹

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.lowdinInvSqrt`. -/
theorem lowdinInvSqrt_def (c : ι → E) : lowdinInvSqrt 𝕜 c = (lowdinSqrt 𝕜 c)⁻¹ := by
  rfl

/-- The Löwdin square root `lowdinSqrt 𝕜 c` is positive semidefinite. -/
theorem posSemidef_lowdinSqrt (c : ι → E) : (lowdinSqrt 𝕜 c).PosSemidef := by
  rw [lowdinSqrt_def]
  exact Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)

/-- The Löwdin square root `lowdinSqrt 𝕜 c` is Hermitian. -/
theorem isHermitian_lowdinSqrt (c : ι → E) : (lowdinSqrt 𝕜 c).IsHermitian :=
  (posSemidef_lowdinSqrt c).isHermitian

/-- Squaring `lowdinSqrt 𝕜 c` recovers the Gram matrix `Matrix.gram 𝕜 c`. -/
theorem lowdinSqrt_mul_self (c : ι → E) :
    lowdinSqrt 𝕜 c * lowdinSqrt 𝕜 c = Matrix.gram 𝕜 c := by
  rw [lowdinSqrt_def]
  exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_gram 𝕜 c).nonneg

private theorem isUnit_lowdinSqrt_of_linearIndependent {c : ι → E}
    (hli : LinearIndependent 𝕜 c) : IsUnit (lowdinSqrt 𝕜 c) := by
  have hgram : IsUnit (Matrix.gram 𝕜 c) :=
    (Matrix.posDef_gram_of_linearIndependent hli).isUnit
  rw [← lowdinSqrt_mul_self c] at hgram
  exact isUnit_of_mul_isUnit_left hgram

/-- For a linearly independent family `c`, `lowdinSqrt 𝕜 c` is positive definite. -/
theorem posDef_lowdinSqrt {c : ι → E} (hli : LinearIndependent 𝕜 c) :
    (lowdinSqrt 𝕜 c).PosDef :=
  (posSemidef_lowdinSqrt c).posDef_iff_isUnit.mpr (isUnit_lowdinSqrt_of_linearIndependent hli)

/-- `lowdinSqrt 𝕜 c` is positive definite if and only if `c` is linearly independent. -/
theorem posDef_lowdinSqrt_iff {c : ι → E} :
    (lowdinSqrt 𝕜 c).PosDef ↔ LinearIndependent 𝕜 c := by
  refine ⟨fun h ↦ ?_, posDef_lowdinSqrt⟩
  rw [← Matrix.posDef_gram_iff_linearIndependent]
  refine (Matrix.posSemidef_gram 𝕜 c).posDef_iff_isUnit.mpr ?_
  rw [← lowdinSqrt_mul_self c]
  exact h.isUnit.mul h.isUnit

/-- The Löwdin inverse square root `lowdinInvSqrt 𝕜 c` is positive semidefinite. -/
theorem posSemidef_lowdinInvSqrt (c : ι → E) : (lowdinInvSqrt 𝕜 c).PosSemidef := by
  rw [lowdinInvSqrt_def]
  exact (posSemidef_lowdinSqrt c).inv

/-- The Löwdin inverse square root `lowdinInvSqrt 𝕜 c` is Hermitian. -/
theorem isHermitian_lowdinInvSqrt (c : ι → E) : (lowdinInvSqrt 𝕜 c).IsHermitian :=
  (posSemidef_lowdinInvSqrt c).isHermitian

/-- For a linearly independent family `c`, `lowdinInvSqrt 𝕜 c` is positive definite. -/
theorem posDef_lowdinInvSqrt {c : ι → E} (hli : LinearIndependent 𝕜 c) :
    (lowdinInvSqrt 𝕜 c).PosDef := by
  rw [lowdinInvSqrt_def]
  exact (posDef_lowdinSqrt hli).inv

/-- `lowdinInvSqrt 𝕜 c` is positive definite if and only if `c` is linearly independent. -/
theorem posDef_lowdinInvSqrt_iff {c : ι → E} :
    (lowdinInvSqrt 𝕜 c).PosDef ↔ LinearIndependent 𝕜 c := by
  refine ⟨fun h ↦ ?_, posDef_lowdinInvSqrt⟩
  by_cases hne : Nonempty ι
  · have hunit : IsUnit (lowdinSqrt 𝕜 c) := by
      by_contra hnot
      have hzero : lowdinInvSqrt 𝕜 c = 0 := by
        rw [lowdinInvSqrt_def]
        exact Matrix.nonsing_inv_apply_not_isUnit _
          (mt (Matrix.isUnit_iff_isUnit_det _).mpr hnot)
      have hpos : (0 : 𝕜) < (lowdinInvSqrt 𝕜 c) hne.some hne.some := h.diag_pos
      rw [hzero, Matrix.zero_apply] at hpos
      exact lt_irrefl 0 hpos
    exact posDef_lowdinSqrt_iff.mp ((posSemidef_lowdinSqrt c).posDef_iff_isUnit.mpr hunit)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact linearIndependent_empty_type

/-- For linearly independent `c`, `lowdinSqrt 𝕜 c * lowdinInvSqrt 𝕜 c = 1`. -/
theorem lowdinSqrt_mul_lowdinInvSqrt {c : ι → E} (hli : LinearIndependent 𝕜 c) :
    lowdinSqrt 𝕜 c * lowdinInvSqrt 𝕜 c = 1 := by
  rw [lowdinInvSqrt_def]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lowdinSqrt_of_linearIndependent hli))

/-- For linearly independent `c`, `lowdinInvSqrt 𝕜 c * lowdinSqrt 𝕜 c = 1`. -/
theorem lowdinInvSqrt_mul_lowdinSqrt {c : ι → E} (hli : LinearIndependent 𝕜 c) :
    lowdinInvSqrt 𝕜 c * lowdinSqrt 𝕜 c = 1 := by
  rw [lowdinInvSqrt_def]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lowdinSqrt_of_linearIndependent hli))

/-- For linearly independent `c`, squaring `lowdinInvSqrt 𝕜 c` yields `(Matrix.gram 𝕜 c)⁻¹`. -/
theorem lowdinInvSqrt_mul_self {c : ι → E} (hli : LinearIndependent 𝕜 c) :
    lowdinInvSqrt 𝕜 c * lowdinInvSqrt 𝕜 c = (Matrix.gram 𝕜 c)⁻¹ := by
  have hdet : IsUnit (Matrix.gram 𝕜 c).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.posDef_gram_of_linearIndependent hli).isUnit
  have hleft :
      (lowdinInvSqrt 𝕜 c * lowdinInvSqrt 𝕜 c) * Matrix.gram 𝕜 c = 1 := by
    calc
      (lowdinInvSqrt 𝕜 c * lowdinInvSqrt 𝕜 c) * Matrix.gram 𝕜 c
          = (lowdinInvSqrt 𝕜 c * lowdinInvSqrt 𝕜 c) * (lowdinSqrt 𝕜 c * lowdinSqrt 𝕜 c) := by
            rw [lowdinSqrt_mul_self]
      _ = lowdinInvSqrt 𝕜 c * (lowdinInvSqrt 𝕜 c * lowdinSqrt 𝕜 c) * lowdinSqrt 𝕜 c := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [lowdinInvSqrt_mul_lowdinSqrt hli, Matrix.mul_one, lowdinInvSqrt_mul_lowdinSqrt hli]
  calc
    lowdinInvSqrt 𝕜 c * lowdinInvSqrt 𝕜 c
        = (lowdinInvSqrt 𝕜 c * lowdinInvSqrt 𝕜 c) * (Matrix.gram 𝕜 c * (Matrix.gram 𝕜 c)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = ((lowdinInvSqrt 𝕜 c * lowdinInvSqrt 𝕜 c) * Matrix.gram 𝕜 c) * (Matrix.gram 𝕜 c)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (Matrix.gram 𝕜 c)⁻¹ := by
          rw [hleft, Matrix.one_mul]

/-- If `c` is orthonormal, then `lowdinSqrt 𝕜 c = 1`. -/
theorem lowdinSqrt_eq_one_of_orthonormal {c : ι → E} (hc : Orthonormal 𝕜 c) :
    lowdinSqrt 𝕜 c = 1 := by
  rw [lowdinSqrt_def, Matrix.gram_eq_one_iff_orthonormal.mpr hc, CFC.sqrt_one]

/-- `lowdinSqrt 𝕜 c = 1` if and only if `c` is orthonormal. -/
theorem lowdinSqrt_eq_one_iff {c : ι → E} : lowdinSqrt 𝕜 c = 1 ↔ Orthonormal 𝕜 c := by
  refine ⟨fun h ↦ ?_, lowdinSqrt_eq_one_of_orthonormal⟩
  rw [← Matrix.gram_eq_one_iff_orthonormal, ← lowdinSqrt_mul_self c, h, Matrix.mul_one]

/-- If `c` is orthonormal, then `lowdinInvSqrt 𝕜 c = 1`. -/
theorem lowdinInvSqrt_eq_one_of_orthonormal {c : ι → E} (hc : Orthonormal 𝕜 c) :
    lowdinInvSqrt 𝕜 c = 1 := by
  rw [lowdinInvSqrt_def, lowdinSqrt_eq_one_of_orthonormal hc, inv_one]

/-- `lowdinInvSqrt 𝕜 c = 1` if and only if `c` is orthonormal. -/
theorem lowdinInvSqrt_eq_one_iff {c : ι → E} :
    lowdinInvSqrt 𝕜 c = 1 ↔ Orthonormal 𝕜 c := by
  refine ⟨fun h ↦ ?_, lowdinInvSqrt_eq_one_of_orthonormal⟩
  by_cases hne : Nonempty ι
  · have hunit : IsUnit (lowdinSqrt 𝕜 c).det := by
      by_contra hnot
      have hzero : lowdinInvSqrt 𝕜 c = 0 := by
        rw [lowdinInvSqrt_def]
        exact Matrix.nonsing_inv_apply_not_isUnit _ hnot
      rw [hzero] at h
      exact zero_ne_one (congrArg (fun M : Matrix ι ι 𝕜 ↦ M hne.some hne.some) h |>.trans
        (Matrix.one_apply_eq hne.some))
    have hsqrt : lowdinSqrt 𝕜 c = 1 := by
      calc
        lowdinSqrt 𝕜 c = (lowdinSqrt 𝕜 c)⁻¹⁻¹ := (Matrix.nonsing_inv_nonsing_inv _ hunit).symm
        _ = (1 : Matrix ι ι 𝕜)⁻¹ := by rw [← lowdinInvSqrt_def, h]
        _ = 1 := inv_one
    exact lowdinSqrt_eq_one_iff.mp hsqrt
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact Orthonormal.of_isEmpty c

/-- Spectral diagonalization of `lowdinSqrt 𝕜 c` in the eigenvector unitary basis of
`Matrix.gram 𝕜 c`. -/
theorem lowdinSqrt_eq_conjStarAlgAut (c : ι → E) :
    lowdinSqrt 𝕜 c =
      Unitary.conjStarAlgAut 𝕜 _ (Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary
        (Matrix.diagonal fun r ↦
          (Real.sqrt ((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) : 𝕜)) := by
  let hG := Matrix.isHermitian_gram 𝕜 c
  let D : Matrix ι ι 𝕜 := Matrix.diagonal fun r ↦ (Real.sqrt (hG.eigenvalues r) : 𝕜)
  let M : Matrix ι ι 𝕜 := Unitary.conjStarAlgAut 𝕜 _ hG.eigenvectorUnitary D
  have hD_nonneg : ∀ r, (0 : 𝕜) ≤ (Real.sqrt (hG.eigenvalues r) : 𝕜) := fun r ↦
    RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _)
  have hM_psd : M.PosSemidef := by
    dsimp only [M]
    rw [Unitary.conjStarAlgAut_apply]
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      (Matrix.posSemidef_diagonal_iff.mpr hD_nonneg).mul_mul_conjTranspose_same
        (hG.eigenvectorUnitary : Matrix ι ι 𝕜)
  have hM_sq : M * M = Matrix.gram 𝕜 c := by
    have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) := by
      ext i j
      simp only [D, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply, ← RCLike.ofReal_mul]
        congr 1
        exact Real.mul_self_sqrt ((Matrix.posSemidef_gram 𝕜 c).eigenvalues_nonneg i)
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [show M * M = Unitary.conjStarAlgAut 𝕜 _ hG.eigenvectorUnitary (D * D) from
      (map_mul _ D D).symm, hDD, ← hG.spectral_theorem]
  rw [lowdinSqrt_def]
  exact CFC.sqrt_unique hM_sq hM_psd.nonneg

end Sqrt

section Symmetric

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype ι] [DecidableEq ι]

variable (𝕜) in
/-- Löwdin's symmetric orthogonalization of a finite family `c : ι → E`, defined by
`lowdinSymm 𝕜 c i = ∑ k, lowdinInvSqrt 𝕜 c k i • c k`. -/
noncomputable def lowdinSymm (c : ι → E) (i : ι) : E :=
  ∑ k, lowdinInvSqrt 𝕜 c k i • c k

variable (𝕜) in
/-- Functional definitional equation for `InnerProductSpace.lowdinSymm`. -/
theorem lowdinSymm_def (c : ι → E) :
    lowdinSymm 𝕜 c = fun i ↦ ∑ k, lowdinInvSqrt 𝕜 c k i • c k := by
  rfl

variable (𝕜) in
/-- Pointwise evaluation formula for `InnerProductSpace.lowdinSymm`. -/
theorem lowdinSymm_apply (c : ι → E) (i : ι) :
    lowdinSymm 𝕜 c i = ∑ k, lowdinInvSqrt 𝕜 c k i • c k := by
  rfl

private theorem inner_lowdinSymm_aux {c : ι → E} (i j : ι) :
    ⟪lowdinSymm 𝕜 c i, lowdinSymm 𝕜 c j⟫_𝕜 =
      (lowdinInvSqrt 𝕜 c * Matrix.gram 𝕜 c * lowdinInvSqrt 𝕜 c) i j := by
  have hH := isHermitian_lowdinInvSqrt (𝕜 := 𝕜) c
  simp_rw [lowdinSymm_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    ← RCLike.star_def, hH.apply, Matrix.mul_apply, Matrix.gram_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For a linearly independent finite family `c : ι → E`, `lowdinSymm 𝕜 c` is orthonormal. -/
theorem orthonormal_lowdinSymm {c : ι → E} (hli : LinearIndependent 𝕜 c) :
    Orthonormal 𝕜 (lowdinSymm 𝕜 c) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_lowdinSymm_aux, ← lowdinSqrt_mul_self c, ← Matrix.mul_assoc,
    lowdinInvSqrt_mul_lowdinSqrt hli, Matrix.one_mul,
    lowdinSqrt_mul_lowdinInvSqrt hli, Matrix.one_apply]

/-- For linearly independent `c`, `lowdinSymm 𝕜 c` is linearly independent. -/
theorem linearIndependent_lowdinSymm {c : ι → E} (hli : LinearIndependent 𝕜 c) :
    LinearIndependent 𝕜 (lowdinSymm 𝕜 c) :=
  (orthonormal_lowdinSymm hli).linearIndependent

/-- Every vector `lowdinSymm 𝕜 c i` lies in the `𝕜`-linear span of `c`. -/
theorem lowdinSymm_mem_span (c : ι → E) (i : ι) :
    lowdinSymm 𝕜 c i ∈ Submodule.span 𝕜 (Set.range c) := by
  rw [lowdinSymm_apply]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- Reconstruction formula expressing each `c i` as a `lowdinSqrt 𝕜 c`-linear combination of
`lowdinSymm 𝕜 c`: `c i = ∑ k, lowdinSqrt 𝕜 c k i • lowdinSymm 𝕜 c k`. -/
theorem apply_eq_sum_lowdinSqrt_smul_lowdinSymm {c : ι → E} (hli : LinearIndependent 𝕜 c)
    (i : ι) : c i = ∑ k, lowdinSqrt 𝕜 c k i • lowdinSymm 𝕜 c k := by
  simp_rw [lowdinSymm_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hmul :
      ∀ l : ι,
        (∑ k, lowdinSqrt 𝕜 c k i * lowdinInvSqrt 𝕜 c l k) = (1 : Matrix ι ι 𝕜) l i := by
    intro l
    calc
      (∑ k, lowdinSqrt 𝕜 c k i * lowdinInvSqrt 𝕜 c l k)
          = ∑ k, lowdinInvSqrt 𝕜 c l k * lowdinSqrt 𝕜 c k i := by
            refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = (lowdinInvSqrt 𝕜 c * lowdinSqrt 𝕜 c) l i := Matrix.mul_apply.symm
      _ = (1 : Matrix ι ι 𝕜) l i := by rw [lowdinInvSqrt_mul_lowdinSqrt hli]
  simp_rw [← Finset.sum_smul, hmul, Matrix.one_apply]
  simp

/-- For linearly independent `c`, `lowdinSymm 𝕜 c` spans the same subspace as `c`. -/
theorem span_lowdinSymm {c : ι → E} (hli : LinearIndependent 𝕜 c) :
    Submodule.span 𝕜 (Set.range (lowdinSymm 𝕜 c)) = Submodule.span 𝕜 (Set.range c) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact lowdinSymm_mem_span c i
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [apply_eq_sum_lowdinSqrt_smul_lowdinSymm hli i]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- If `c` is already orthonormal, Löwdin symmetric orthogonalization leaves `c` unchanged. -/
theorem lowdinSymm_eq_self_of_orthonormal {c : ι → E} (hc : Orthonormal 𝕜 c) :
    lowdinSymm 𝕜 c = c := by
  ext i
  rw [lowdinSymm_apply]
  simp [lowdinInvSqrt_eq_one_of_orthonormal hc, Matrix.one_apply]

/-- Cross-Gram identity: `⟪lowdinSymm 𝕜 c i, c j⟫_𝕜 = lowdinSqrt 𝕜 c i j` for linearly
independent `c`. -/
theorem inner_lowdinSymm_eq_lowdinSqrt {c : ι → E} (hli : LinearIndependent 𝕜 c) (i j : ι) :
    ⟪lowdinSymm 𝕜 c i, c j⟫_𝕜 = lowdinSqrt 𝕜 c i j := by
  conv_lhs => rw [apply_eq_sum_lowdinSqrt_smul_lowdinSymm hli j]
  rw [inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp (orthonormal_lowdinSymm hli)]
  simp

/-- Symmetric cross-Gram identity: `⟪c i, lowdinSymm 𝕜 c j⟫_𝕜 = lowdinSqrt 𝕜 c i j` for linearly
independent `c`. -/
theorem inner_eq_lowdinSqrt_lowdinSymm {c : ι → E} (hli : LinearIndependent 𝕜 c) (i j : ι) :
    ⟪c i, lowdinSymm 𝕜 c j⟫_𝕜 = lowdinSqrt 𝕜 c i j := by
  rw [← inner_conj_symm, inner_lowdinSymm_eq_lowdinSqrt hli j i, ← RCLike.star_def,
    (isHermitian_lowdinSqrt c).apply i j]

variable (𝕜) in
/-- Bundled `OrthonormalBasis` formed by Löwdin symmetric orthogonalization of a linearly
independent spanning family `c : ι → E`. -/
noncomputable def lowdinSymmOrthonormalBasis
    {c : ι → E} (hli : LinearIndependent 𝕜 c) (hspan : Submodule.span 𝕜 (Set.range c) = ⊤) :
    OrthonormalBasis ι 𝕜 E :=
  (Module.Basis.mk (linearIndependent_lowdinSymm hli)
    (by rw [span_lowdinSymm hli, hspan])).toOrthonormalBasis
      (by simpa [Module.Basis.coe_mk] using orthonormal_lowdinSymm hli)

/-- Evaluation of `lowdinSymmOrthonormalBasis` at index `i` gives `lowdinSymm 𝕜 c i`. -/
@[simp]
theorem lowdinSymmOrthonormalBasis_apply {c : ι → E} (hli : LinearIndependent 𝕜 c)
    (hspan : Submodule.span 𝕜 (Set.range c) = ⊤) (i : ι) :
    lowdinSymmOrthonormalBasis 𝕜 hli hspan i = lowdinSymm 𝕜 c i := by
  simp [lowdinSymmOrthonormalBasis]

end Symmetric

section Symmetry

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Any `𝕜`-linear isometry preserves Gram matrices. -/
theorem lowdinGram_map_linearIsometry (U : E →ₗᵢ[𝕜] F) (c : ι → E) :
    Matrix.gram 𝕜 (U ∘ c) = Matrix.gram 𝕜 c := by
  ext i j
  simp [Matrix.gram_apply, U.inner_map_map]

variable [Fintype ι] [DecidableEq ι]

/-- Any `𝕜`-linear isometry preserves `lowdinSqrt`. -/
theorem lowdinSqrt_map_linearIsometry (U : E →ₗᵢ[𝕜] F) (c : ι → E) :
    lowdinSqrt 𝕜 (U ∘ c) = lowdinSqrt 𝕜 c := by
  simp only [lowdinSqrt_def, lowdinGram_map_linearIsometry]

/-- Any `𝕜`-linear isometry preserves `lowdinInvSqrt`. -/
theorem lowdinInvSqrt_map_linearIsometry (U : E →ₗᵢ[𝕜] F) (c : ι → E) :
    lowdinInvSqrt 𝕜 (U ∘ c) = lowdinInvSqrt 𝕜 c := by
  simp only [lowdinInvSqrt_def, lowdinSqrt_map_linearIsometry]

/-- Unitary equivariance of Löwdin symmetric orthogonalization:
`U (lowdinSymm 𝕜 c i) = lowdinSymm 𝕜 (U ∘ c) i` for every `U : E →ₗᵢ[𝕜] F`. -/
theorem map_lowdinSymm (U : E →ₗᵢ[𝕜] F) (c : ι → E) (i : ι) :
    U (lowdinSymm 𝕜 c i) = lowdinSymm 𝕜 (U ∘ c) i := by
  simp only [lowdinSymm_apply, map_sum, map_smul, lowdinInvSqrt_map_linearIsometry,
    Function.comp_apply]

/-- Reparametrizing `c` along an equivalence `σ : ι' ≃ ι` conjugates `lowdinSqrt` by `σ`. -/
theorem lowdinSqrt_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (c : ι → E) (σ : ι' ≃ ι) :
    lowdinSqrt 𝕜 (c ∘ σ) = (lowdinSqrt 𝕜 c).submatrix σ σ := by
  rw [lowdinSqrt_def, lowdinSqrt_def]
  have hgram : Matrix.gram 𝕜 (c ∘ σ) = (Matrix.gram 𝕜 c).submatrix σ σ := rfl
  rw [hgram]
  refine CFC.sqrt_unique ?_
    ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Matrix.gram 𝕜 c))).submatrix σ).nonneg
  rw [Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_gram 𝕜 c).nonneg]

/-- Reparametrizing `c` along an equivalence `σ : ι' ≃ ι` conjugates `lowdinInvSqrt` by `σ`. -/
theorem lowdinInvSqrt_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (c : ι → E) (σ : ι' ≃ ι) :
    lowdinInvSqrt 𝕜 (c ∘ σ) = (lowdinInvSqrt 𝕜 c).submatrix σ σ := by
  rw [lowdinInvSqrt_def, lowdinInvSqrt_def, lowdinSqrt_comp_equiv, Matrix.inv_submatrix_equiv]

/-- Basis democracy (permutation equivariance) of Löwdin symmetric orthogonalization:
`lowdinSymm 𝕜 (c ∘ σ) j = lowdinSymm 𝕜 c (σ j)` for every equivalence `σ : ι' ≃ ι`. -/
theorem lowdinSymm_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (c : ι → E) (σ : ι' ≃ ι) (j : ι') :
    lowdinSymm 𝕜 (c ∘ σ) j = lowdinSymm 𝕜 c (σ j) := by
  simp only [lowdinSymm_apply, lowdinInvSqrt_comp_equiv, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Equiv.sum_comp σ fun k ↦ lowdinInvSqrt 𝕜 c k (σ j) • c k

end Symmetry

section Optimality

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype ι] [DecidableEq ι]

private theorem lowdinSqrt_apply_eq_sum_eigenvectorUnitary (c : ι → E) (j i : ι) :
    lowdinSqrt 𝕜 c j i =
      ∑ r,
        ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) j r *
          (Real.sqrt ((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) : 𝕜) *
          star (((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) i r) := by
  rw [lowdinSqrt_eq_conjStarAlgAut c, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.star_apply, RCLike.star_def]

private theorem spectral_weighted_norm_sq_eq (c f : ι → E) (hli : LinearIndependent 𝕜 c)
    (hf : Orthonormal 𝕜 f) :
    ∑ r,
        (Real.sqrt ((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) : 𝕜) *
          (‖∑ i, ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) i r •
            (f i - lowdinSymm 𝕜 c i)‖ ^ 2 : 𝕜) =
      ∑ i, ⟪lowdinSymm 𝕜 c i, c i⟫_𝕜 + ∑ i, ⟪c i, lowdinSymm 𝕜 c i⟫_𝕜 -
        ∑ i, ⟪f i, c i⟫_𝕜 - ∑ i, ⟪c i, f i⟫_𝕜 := by
  let hG := Matrix.isHermitian_gram 𝕜 c
  let U : Matrix ι ι 𝕜 := hG.eigenvectorUnitary
  let φ := lowdinSymm 𝕜 c
  let x : ι → E := fun i ↦ f i - φ i
  have hφ : Orthonormal 𝕜 φ := orthonormal_lowdinSymm hli
  have hexp :
      ∀ r,
        (Real.sqrt (hG.eigenvalues r) : 𝕜) * (‖∑ i, U i r • x i‖ ^ 2 : 𝕜) =
          ∑ i, ∑ j,
            (U j r * (Real.sqrt (hG.eigenvalues r) : 𝕜) * star (U i r)) * ⟪x i, x j⟫_𝕜 := by
    intro r
    rw [← inner_self_eq_norm_sq_to_K, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcoeff :
      ∀ i j,
        (∑ r, (U j r * (Real.sqrt (hG.eigenvalues r) : 𝕜) * star (U i r)) * ⟪x i, x j⟫_𝕜) =
          lowdinSqrt 𝕜 c j i * ⟪x i, x j⟫_𝕜 := by
    intro i j
    rw [← Finset.sum_mul, lowdinSqrt_apply_eq_sum_eigenvectorUnitary]
  have hswap :
      (∑ r, ∑ i, ∑ j,
          (U j r * (Real.sqrt (hG.eigenvalues r) : 𝕜) * star (U i r)) * ⟪x i, x j⟫_𝕜) =
        ∑ i, ∑ j, lowdinSqrt 𝕜 c j i * ⟪x i, x j⟫_𝕜 := by
    calc
      (∑ r, ∑ i, ∑ j,
          (U j r * (Real.sqrt (hG.eigenvalues r) : 𝕜) * star (U i r)) * ⟪x i, x j⟫_𝕜)
          = ∑ i, ∑ r, ∑ j,
              (U j r * (Real.sqrt (hG.eigenvalues r) : 𝕜) * star (U i r)) * ⟪x i, x j⟫_𝕜 :=
            Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ r,
            (U j r * (Real.sqrt (hG.eigenvalues r) : 𝕜) * star (U i r)) * ⟪x i, x j⟫_𝕜 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, lowdinSqrt 𝕜 c j i * ⟪x i, x j⟫_𝕜 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcoeff i j
  have hinner_x :
      ∀ i j,
        ⟪x i, x j⟫_𝕜 = ⟪f i, f j⟫_𝕜 + ⟪φ i, φ j⟫_𝕜 - ⟪f i, φ j⟫_𝕜 - ⟪φ i, f j⟫_𝕜 := by
    intro i j
    simp only [x, inner_sub_left, inner_sub_right]
    ring
  have hsum_ff :
      (∑ i, ∑ j, lowdinSqrt 𝕜 c j i * ⟪f i, f j⟫_𝕜) = ∑ i, ⟪φ i, c i⟫_𝕜 := by
    simp only [orthonormal_iff_ite.mp hf, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ (inner_lowdinSymm_eq_lowdinSqrt hli i i).symm
  have hsum_φφ :
      (∑ i, ∑ j, lowdinSqrt 𝕜 c j i * ⟪φ i, φ j⟫_𝕜) = ∑ i, ⟪c i, φ i⟫_𝕜 := by
    simp only [orthonormal_iff_ite.mp hφ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ (inner_eq_lowdinSqrt_lowdinSymm hli i i).symm
  have hsum_fφ :
      (∑ i, ∑ j, lowdinSqrt 𝕜 c j i * ⟪f i, φ j⟫_𝕜) = ∑ i, ⟪f i, c i⟫_𝕜 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      (∑ j, lowdinSqrt 𝕜 c j i * ⟪f i, φ j⟫_𝕜)
          = ⟪f i, ∑ j, lowdinSqrt 𝕜 c j i • φ j⟫_𝕜 := by
            simp_rw [inner_sum, inner_smul_right]
      _ = ⟪f i, c i⟫_𝕜 := by rw [← apply_eq_sum_lowdinSqrt_smul_lowdinSymm hli i]
  have hsum_φf :
      (∑ i, ∑ j, lowdinSqrt 𝕜 c j i * ⟪φ i, f j⟫_𝕜) = ∑ j, ⟪c j, f j⟫_𝕜 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (∑ i, lowdinSqrt 𝕜 c j i * ⟪φ i, f j⟫_𝕜)
          = ∑ i, starRingEnd 𝕜 (lowdinSqrt 𝕜 c i j) * ⟪lowdinSymm 𝕜 c i, f j⟫_𝕜 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← (isHermitian_lowdinSqrt c).apply j i, RCLike.star_def]
      _ = ∑ i, ⟪lowdinSqrt 𝕜 c i j • lowdinSymm 𝕜 c i, f j⟫_𝕜 := by
            refine Finset.sum_congr rfl fun i _ ↦ (inner_smul_left _ _ _).symm
      _ = ⟪∑ i, lowdinSqrt 𝕜 c i j • lowdinSymm 𝕜 c i, f j⟫_𝕜 := (sum_inner _ _ _).symm
      _ = ⟪c j, f j⟫_𝕜 := by rw [← apply_eq_sum_lowdinSqrt_smul_lowdinSymm hli j]
  calc
    (∑ r,
        (Real.sqrt ((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) : 𝕜) *
          (‖∑ i, ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) i r •
            (f i - lowdinSymm 𝕜 c i)‖ ^ 2 : 𝕜))
        = ∑ r, ∑ i, ∑ j,
            (U j r * (Real.sqrt (hG.eigenvalues r) : 𝕜) * star (U i r)) * ⟪x i, x j⟫_𝕜 :=
          Finset.sum_congr rfl fun r _ ↦ hexp r
    _ = ∑ i, ∑ j, lowdinSqrt 𝕜 c j i * ⟪x i, x j⟫_𝕜 := hswap
    _ = ∑ i, ∑ j,
          (lowdinSqrt 𝕜 c j i * ⟪f i, f j⟫_𝕜 + lowdinSqrt 𝕜 c j i * ⟪φ i, φ j⟫_𝕜 -
            lowdinSqrt 𝕜 c j i * ⟪f i, φ j⟫_𝕜 - lowdinSqrt 𝕜 c j i * ⟪φ i, f j⟫_𝕜) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hinner_x i j]
          ring
    _ = (∑ i, ∑ j, lowdinSqrt 𝕜 c j i * ⟪f i, f j⟫_𝕜) +
          (∑ i, ∑ j, lowdinSqrt 𝕜 c j i * ⟪φ i, φ j⟫_𝕜) -
          (∑ i, ∑ j, lowdinSqrt 𝕜 c j i * ⟪f i, φ j⟫_𝕜) -
          (∑ i, ∑ j, lowdinSqrt 𝕜 c j i * ⟪φ i, f j⟫_𝕜) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = ∑ i, ⟪φ i, c i⟫_𝕜 + ∑ i, ⟪c i, φ i⟫_𝕜 - ∑ i, ⟪f i, c i⟫_𝕜 - ∑ i, ⟪c i, f i⟫_𝕜 := by
          rw [hsum_ff, hsum_φφ, hsum_fφ, hsum_φf]

/-- **Carlson–Keller / Löwdin minimal Frobenius distortion identity**: for any linearly
independent family `c : ι → E` and any orthonormal family `f : ι → E`, the squared Frobenius
distortion `∑ i, ‖f i - c i‖ ^ 2` exceeds `∑ i, ‖lowdinSymm 𝕜 c i - c i‖ ^ 2` by the exact
nonnegative spectral quadratic form
`∑ r, √(λ_r) * ‖∑ i, U_{i r} • (f i - lowdinSymm 𝕜 c i)‖ ^ 2`. -/
theorem sum_norm_sq_sub_eq_sum_norm_sq_add_spectral
    {c f : ι → E} (hli : LinearIndependent 𝕜 c) (hf : Orthonormal 𝕜 f) :
    ∑ i, ‖f i - c i‖ ^ 2 =
      ∑ i, ‖lowdinSymm 𝕜 c i - c i‖ ^ 2 +
        ∑ r, √((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) *
          ‖∑ i, ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) i r •
            (f i - lowdinSymm 𝕜 c i)‖ ^ 2 := by
  have hspec := congrArg (RCLike.re (K := 𝕜)) (spectral_weighted_norm_sq_eq c f hli hf)
  have hre_lhs :
      RCLike.re (∑ r,
          (Real.sqrt ((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) : 𝕜) *
            (‖∑ i, ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) i r •
              (f i - lowdinSymm 𝕜 c i)‖ ^ 2 : 𝕜)) =
        ∑ r, √((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) *
          ‖∑ i, ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) i r •
            (f i - lowdinSymm 𝕜 c i)‖ ^ 2 := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have hre_rhs :
      RCLike.re (∑ i, ⟪lowdinSymm 𝕜 c i, c i⟫_𝕜 + ∑ i, ⟪c i, lowdinSymm 𝕜 c i⟫_𝕜 -
          ∑ i, ⟪f i, c i⟫_𝕜 - ∑ i, ⟪c i, f i⟫_𝕜) =
        ∑ i, 2 * RCLike.re ⟪lowdinSymm 𝕜 c i, c i⟫_𝕜 - ∑ i, 2 * RCLike.re ⟪f i, c i⟫_𝕜 := by
    simp only [map_sub, map_add, map_sum, ← Finset.mul_sum]
    have h1 : ∀ i, RCLike.re ⟪c i, lowdinSymm 𝕜 c i⟫_𝕜 = RCLike.re ⟪lowdinSymm 𝕜 c i, c i⟫_𝕜 :=
      fun i ↦ inner_re_symm _ _
    have h2 : ∀ i, RCLike.re ⟪c i, f i⟫_𝕜 = RCLike.re ⟪f i, c i⟫_𝕜 :=
      fun i ↦ inner_re_symm _ _
    simp_rw [h1, h2]
    ring
  rw [hre_lhs, hre_rhs] at hspec
  have hφ : Orthonormal 𝕜 (lowdinSymm 𝕜 c) := orthonormal_lowdinSymm hli
  have hf_sum :
      ∑ i, ‖f i - c i‖ ^ 2 =
        (Fintype.card ι : ℝ) + ∑ i, ‖c i‖ ^ 2 - ∑ i, 2 * RCLike.re ⟪f i, c i⟫_𝕜 := by
    simp_rw [norm_sub_sq (𝕜 := 𝕜), hf.norm_eq_one, one_pow]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hφ_sum :
      ∑ i, ‖lowdinSymm 𝕜 c i - c i‖ ^ 2 =
        (Fintype.card ι : ℝ) + ∑ i, ‖c i‖ ^ 2 -
          ∑ i, 2 * RCLike.re ⟪lowdinSymm 𝕜 c i, c i⟫_𝕜 := by
    simp_rw [norm_sub_sq (𝕜 := 𝕜), hφ.norm_eq_one, one_pow]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  linarith

/-- **Carlson–Keller / Löwdin optimality inequality**: among all orthonormal families `f : ι → E`,
Löwdin's symmetric orthogonalization `lowdinSymm 𝕜 c` minimizes `∑ i, ‖f i - c i‖ ^ 2`. -/
theorem sum_norm_sq_sub_lowdinSymm_le
    {c f : ι → E} (hli : LinearIndependent 𝕜 c) (hf : Orthonormal 𝕜 f) :
    ∑ i, ‖lowdinSymm 𝕜 c i - c i‖ ^ 2 ≤ ∑ i, ‖f i - c i‖ ^ 2 := by
  rw [sum_norm_sq_sub_eq_sum_norm_sq_add_spectral hli hf]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ by positivity)

/-- **Uniqueness of the Carlson–Keller minimizer**: for linearly independent `c` and orthonormal
`f`, `∑ i, ‖f i - c i‖ ^ 2 = ∑ i, ‖lowdinSymm 𝕜 c i - c i‖ ^ 2` holds if and only if
`f = lowdinSymm 𝕜 c`. -/
theorem sum_norm_sq_sub_lowdinSymm_eq_iff
    {c f : ι → E} (hli : LinearIndependent 𝕜 c) (hf : Orthonormal 𝕜 f) :
    ∑ i, ‖f i - c i‖ ^ 2 = ∑ i, ‖lowdinSymm 𝕜 c i - c i‖ ^ 2 ↔ f = lowdinSymm 𝕜 c := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [sum_norm_sq_sub_eq_sum_norm_sq_add_spectral hli hf] at heq
  have hsum_zero :
      ∑ r, √((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) *
        ‖∑ i, ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) i r •
          (f i - lowdinSymm 𝕜 c i)‖ ^ 2 = 0 := by linarith
  have hterm_zero :
      ∀ r ∈ Finset.univ,
        √((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) *
          ‖∑ i, ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) i r •
            (f i - lowdinSymm 𝕜 c i)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ by positivity).mp hsum_zero
  have heig_pos : ∀ r, 0 < √((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) := fun r ↦
    Real.sqrt_pos.mpr ((Matrix.posDef_gram_of_linearIndependent hli).eigenvalues_pos r)
  have hv_zero :
      ∀ r,
        ∑ i, ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) i r •
          (f i - lowdinSymm 𝕜 c i) = 0 := by
    intro r
    have hmul := hterm_zero r (Finset.mem_univ r)
    rcases mul_eq_zero.mp hmul with hsqrt | hnorm
    · exact False.elim ((heig_pos r).ne' hsqrt)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  ext j
  let U : Matrix ι ι 𝕜 := (Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary
  have hUU : U * star U = 1 :=
    Unitary.coe_mul_star_self (Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary
  have hsum_back :
      f j - lowdinSymm 𝕜 c j =
        ∑ r, star (U j r) • ∑ i, U i r • (f i - lowdinSymm 𝕜 c i) := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoeff : ∀ i, (∑ r, star (U j r) * U i r) = (1 : Matrix ι ι 𝕜) i j := fun i ↦ by
      calc
        (∑ r, star (U j r) * U i r)
            = ∑ r, U i r * (star U) r j := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [mul_comm, Matrix.star_apply]
        _ = (U * star U) i j := Matrix.mul_apply.symm
        _ = (1 : Matrix ι ι 𝕜) i j := by rw [hUU]
    simp_rw [← Finset.sum_smul, hcoeff, Matrix.one_apply]
    simp
  have hdiff : f j - lowdinSymm 𝕜 c j = 0 := by
    rw [hsum_back]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hv_zero r, smul_zero]
  exact sub_eq_zero.mp hdiff

/-- Strict Carlson–Keller inequality: any orthonormal family `f ≠ lowdinSymm 𝕜 c` incurs
strictly greater Frobenius distortion than `lowdinSymm 𝕜 c`. -/
theorem sum_norm_sq_sub_lowdinSymm_lt_of_ne
    {c f : ι → E} (hli : LinearIndependent 𝕜 c) (hf : Orthonormal 𝕜 f)
    (hne : f ≠ lowdinSymm 𝕜 c) :
    ∑ i, ‖lowdinSymm 𝕜 c i - c i‖ ^ 2 < ∑ i, ‖f i - c i‖ ^ 2 :=
  lt_of_le_of_ne (sum_norm_sq_sub_lowdinSymm_le hli hf)
    (fun h ↦ hne ((sum_norm_sq_sub_lowdinSymm_eq_iff hli hf).mp h.symm))

end Optimality

section Canonical

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype ι] [DecidableEq ι]

variable (𝕜) in
/-- Löwdin's canonical orthogonalization of a finite family `c : ι → E`, obtained by
diagonalizing the Gram matrix `Matrix.gram 𝕜 c` via `eigenvectorUnitary` and normalizing by
`√(eigenvalues r)⁻¹`. -/
noncomputable def lowdinCan (c : ι → E) (r : ι) : E :=
  (Real.sqrt ((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) : 𝕜)⁻¹ •
    ∑ k, ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) k r • c k

variable (𝕜) in
/-- Functional definitional equation for `InnerProductSpace.lowdinCan`. -/
theorem lowdinCan_def (c : ι → E) :
    lowdinCan 𝕜 c = fun r ↦
      (Real.sqrt ((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) : 𝕜)⁻¹ •
        ∑ k, ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) k r • c k := by
  rfl

variable (𝕜) in
/-- Pointwise evaluation formula for `InnerProductSpace.lowdinCan`. -/
theorem lowdinCan_apply (c : ι → E) (r : ι) :
    lowdinCan 𝕜 c r =
      (Real.sqrt ((Matrix.isHermitian_gram 𝕜 c).eigenvalues r) : 𝕜)⁻¹ •
        ∑ k, ((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) k r • c k := by
  rfl

/-- For linearly independent `c : ι → E`, Löwdin's canonical orthogonalization `lowdinCan 𝕜 c`
is orthonormal. -/
theorem orthonormal_lowdinCan {c : ι → E} (hli : LinearIndependent 𝕜 c) :
    Orthonormal 𝕜 (lowdinCan 𝕜 c) := by
  rw [orthonormal_iff_ite]
  intro r s
  let hG := Matrix.isHermitian_gram 𝕜 c
  let U : Matrix ι ι 𝕜 := hG.eigenvectorUnitary
  have hdiag :
      (star U * Matrix.gram 𝕜 c * U) r s =
        if r = s then (hG.eigenvalues r : 𝕜) else 0 := by
    have hconj := hG.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hconj
    change (star U * Matrix.gram 𝕜 c * U) r s = _
    rw [show (star U * Matrix.gram 𝕜 c * U) =
        Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) from hconj]
    simp [Matrix.diagonal_apply]
  have hinner_sum :
      ⟪∑ k, U k r • c k, ∑ l, U l s • c l⟫_𝕜 =
        (star U * Matrix.gram 𝕜 c * U) r s := by
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, ← RCLike.star_def,
      ← Matrix.star_apply, Matrix.mul_apply, Matrix.gram_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [lowdinCan_apply, lowdinCan_apply, inner_smul_left, inner_smul_right, hinner_sum, hdiag]
  have heig_pos : 0 < hG.eigenvalues r :=
    (Matrix.posDef_gram_of_linearIndependent hli).eigenvalues_pos r
  have hsqrt_ne : (Real.sqrt (hG.eigenvalues r) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr heig_pos).ne'
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte, map_inv₀, RCLike.conj_ofReal]
    have hsq :
        (Real.sqrt (hG.eigenvalues r) : 𝕜)⁻¹ * (Real.sqrt (hG.eigenvalues r) : 𝕜)⁻¹ *
          (hG.eigenvalues r : 𝕜) = 1 := by
      have hr : (Real.sqrt (hG.eigenvalues r) : 𝕜) * (Real.sqrt (hG.eigenvalues r) : 𝕜) =
          (hG.eigenvalues r : 𝕜) := by
        rw [← RCLike.ofReal_mul, Real.mul_self_sqrt heig_pos.le]
      rw [← hr]
      field_simp [hsqrt_ne]
    rw [← mul_assoc]
    exact hsq
  · simp [hrs]

/-- For linearly independent `c`, `lowdinCan 𝕜 c` is linearly independent. -/
theorem linearIndependent_lowdinCan {c : ι → E} (hli : LinearIndependent 𝕜 c) :
    LinearIndependent 𝕜 (lowdinCan 𝕜 c) :=
  (orthonormal_lowdinCan hli).linearIndependent

/-- For linearly independent `c`, `lowdinCan 𝕜 c` spans the same subspace as `c`. -/
theorem span_lowdinCan {c : ι → E} (hli : LinearIndependent 𝕜 c) :
    Submodule.span 𝕜 (Set.range (lowdinCan 𝕜 c)) = Submodule.span 𝕜 (Set.range c) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    rw [lowdinCan_apply]
    exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    let hG := Matrix.isHermitian_gram 𝕜 c
    let U : Matrix ι ι 𝕜 := hG.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
    have hrec :
        c i =
          ∑ r, (star (U i r) * (Real.sqrt (hG.eigenvalues r) : 𝕜)) • lowdinCan 𝕜 c r := by
      have hterm :
          ∀ r,
            (star (U i r) * (Real.sqrt (hG.eigenvalues r) : 𝕜)) • lowdinCan 𝕜 c r =
              star (U i r) • ∑ k, U k r • c k := fun r ↦ by
        have hsqrt_ne : (Real.sqrt (hG.eigenvalues r) : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
            ((Matrix.posDef_gram_of_linearIndependent hli).eigenvalues_pos r)).ne'
        rw [lowdinCan_apply, smul_smul, mul_assoc, mul_inv_cancel₀ hsqrt_ne, mul_one]
      simp_rw [hterm, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hcoeff : ∀ k, (∑ r, star (U i r) * U k r) = (1 : Matrix ι ι 𝕜) k i := fun k ↦ by
        calc
          (∑ r, star (U i r) * U k r)
              = ∑ r, U k r * (star U) r i := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [mul_comm, Matrix.star_apply]
          _ = (U * star U) k i := Matrix.mul_apply.symm
          _ = (1 : Matrix ι ι 𝕜) k i := by rw [hUU]
      simp_rw [← Finset.sum_smul, hcoeff, Matrix.one_apply]
      simp
    rw [hrec]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))

/-- Relationship between Löwdin symmetric and canonical orthogonalization:
`lowdinSymm 𝕜 c i = ∑ r, star (U_{i r}) • lowdinCan 𝕜 c r` where `U = eigenvectorUnitary` of
`Matrix.gram 𝕜 c`. -/
theorem lowdinSymm_eq_sum_star_eigenvectorUnitary_smul_lowdinCan
    {c : ι → E} (hli : LinearIndependent 𝕜 c) (i : ι) :
    lowdinSymm 𝕜 c i =
      ∑ r,
        star (((Matrix.isHermitian_gram 𝕜 c).eigenvectorUnitary : Matrix ι ι 𝕜) i r) •
          lowdinCan 𝕜 c r := by
  let hG := Matrix.isHermitian_gram 𝕜 c
  let U : Matrix ι ι 𝕜 := hG.eigenvectorUnitary
  let Dinv : Matrix ι ι 𝕜 := Matrix.diagonal fun r ↦ (Real.sqrt (hG.eigenvalues r) : 𝕜)⁻¹
  have hinv_eq : lowdinInvSqrt 𝕜 c = Unitary.conjStarAlgAut 𝕜 _ hG.eigenvectorUnitary Dinv := by
    let M : Matrix ι ι 𝕜 := Unitary.conjStarAlgAut 𝕜 _ hG.eigenvectorUnitary Dinv
    have hsqrt_ne : ∀ r, (Real.sqrt (hG.eigenvalues r) : 𝕜) ≠ 0 := fun r ↦
      RCLike.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr ((Matrix.posDef_gram_of_linearIndependent hli).eigenvalues_pos r)).ne'
    have hmul : lowdinSqrt 𝕜 c * M = 1 := by
      rw [lowdinSqrt_eq_conjStarAlgAut c]
      have hDD :
          (Matrix.diagonal fun r ↦ (Real.sqrt (hG.eigenvalues r) : 𝕜)) * Dinv = 1 := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp [Dinv, hsqrt_ne a]
        · simp [Dinv, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      rw [← map_mul, hDD, map_one]
    calc
      lowdinInvSqrt 𝕜 c = lowdinInvSqrt 𝕜 c * (lowdinSqrt 𝕜 c * M) := by
        rw [hmul, Matrix.mul_one]
      _ = (lowdinInvSqrt 𝕜 c * lowdinSqrt 𝕜 c) * M := by rw [Matrix.mul_assoc]
      _ = M := by rw [lowdinInvSqrt_mul_lowdinSqrt hli, Matrix.one_mul]
  have hentry :
      ∀ k,
        lowdinInvSqrt 𝕜 c k i =
          ∑ r, U k r * (Real.sqrt (hG.eigenvalues r) : 𝕜)⁻¹ * star (U i r) := fun k ↦ by
    rw [hinv_eq, Unitary.conjStarAlgAut_apply]
    simp only [U, Dinv, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.star_apply, RCLike.star_def]
  rw [lowdinSymm_apply]
  simp_rw [hentry, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [lowdinCan_apply, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

end Canonical

section Witnesses

/-- Concrete non-orthogonal pair `c 0 = (1, 0)`, `c 1 = (1, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lowdinWitnessFamily : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1, 1]

/-- Evaluation of `lowdinWitnessFamily` at `0`. -/
@[simp]
theorem lowdinWitnessFamily_apply_zero :
    lowdinWitnessFamily 0 = WithLp.toLp 2 ![1, 0] := by
  rfl

/-- Evaluation of `lowdinWitnessFamily` at `1`. -/
@[simp]
theorem lowdinWitnessFamily_apply_one :
    lowdinWitnessFamily 1 = WithLp.toLp 2 ![1, 1] := by
  rfl

/-- `lowdinWitnessFamily` is linearly independent over `ℝ`. -/
theorem linearIndependent_lowdinWitnessFamily : LinearIndependent ℝ lowdinWitnessFamily := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 + g 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    simpa [Fin.sum_univ_two] using this
  have h1 : g 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simpa [Fin.sum_univ_two] using this
  intro i
  fin_cases i
  · change g 0 = 0
    linarith
  · exact h1

/-- `lowdinWitnessFamily` is non-orthogonal: `⟪c 0, c 1⟫_ℝ = 1`. -/
theorem inner_lowdinWitnessFamily_zero_one :
    ⟪lowdinWitnessFamily 0, lowdinWitnessFamily 1⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- `lowdinSymm ℝ lowdinWitnessFamily` is orthonormal. -/
theorem orthonormal_lowdinSymm_lowdinWitnessFamily :
    Orthonormal ℝ (lowdinSymm ℝ lowdinWitnessFamily) :=
  orthonormal_lowdinSymm linearIndependent_lowdinWitnessFamily

/-- Gram–Schmidt orthonormalization of `lowdinWitnessFamily` coincides with the standard
orthonormal basis `EuclideanSpace.basisFun (Fin 2) ℝ`. -/
theorem gramSchmidtNormed_lowdinWitnessFamily_eq_basisFun :
    gramSchmidtNormed ℝ lowdinWitnessFamily = ⇑(EuclideanSpace.basisFun (Fin 2) ℝ) := by
  have hgs0 : gramSchmidt ℝ lowdinWitnessFamily 0 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    rw [show (0 : Fin 2) = ⊥ from rfl, gramSchmidt_bot]
    ext j
    fin_cases j <;> simp [show (⊥ : Fin 2) = 0 from rfl, EuclideanSpace.basisFun_apply]
  have hgs1 : gramSchmidt ℝ lowdinWitnessFamily 1 = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    have hdef := gramSchmidt_def'' ℝ lowdinWitnessFamily 1
    have hIio : (Finset.Iio (1 : Fin 2)) = {0} := by decide
    rw [hIio, Finset.sum_singleton, hgs0] at hdef
    have hinner :
        ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, lowdinWitnessFamily 1⟫_ℝ = 1 := by
      rw [EuclideanSpace.basisFun_inner]
      simp
    have hb0 : ‖EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
    rw [hinner, hb0] at hdef
    simp only [one_pow, RCLike.ofReal_one, div_one, one_smul] at hdef
    have heq :
        gramSchmidt ℝ lowdinWitnessFamily 1 =
          lowdinWitnessFamily 1 - EuclideanSpace.basisFun (Fin 2) ℝ 0 :=
      eq_sub_of_add_eq hdef.symm
    rw [heq]
    ext j
    fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
  ext i j
  fin_cases i
  · change gramSchmidtNormed ℝ lowdinWitnessFamily 0 j =
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) j
    rw [gramSchmidtNormed, hgs0,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0]
    simp
  · change gramSchmidtNormed ℝ lowdinWitnessFamily 1 j =
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) j
    rw [gramSchmidtNormed, hgs1,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 1]
    simp

/-- Löwdin symmetric orthogonalization of `lowdinWitnessFamily` achieves strictly smaller
Frobenius distortion than the standard orthonormal basis `EuclideanSpace.basisFun (Fin 2) ℝ`. -/
theorem sum_norm_sq_sub_lowdinSymm_lowdinWitnessFamily_lt_basisFun :
    ∑ i, ‖lowdinSymm ℝ lowdinWitnessFamily i - lowdinWitnessFamily i‖ ^ 2 <
      ∑ i, ‖EuclideanSpace.basisFun (Fin 2) ℝ i - lowdinWitnessFamily i‖ ^ 2 := by
  refine sum_norm_sq_sub_lowdinSymm_lt_of_ne linearIndependent_lowdinWitnessFamily
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal ?_
  intro heq
  have h01 :
      lowdinSqrt ℝ lowdinWitnessFamily 0 1 =
        ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, lowdinWitnessFamily 1⟫_ℝ := by
    rw [heq, inner_lowdinSymm_eq_lowdinSqrt linearIndependent_lowdinWitnessFamily]
  have h10 :
      lowdinSqrt ℝ lowdinWitnessFamily 1 0 =
        ⟪EuclideanSpace.basisFun (Fin 2) ℝ 1, lowdinWitnessFamily 0⟫_ℝ := by
    rw [heq, inner_lowdinSymm_eq_lowdinSqrt linearIndependent_lowdinWitnessFamily]
  have hsym : lowdinSqrt ℝ lowdinWitnessFamily 0 1 = lowdinSqrt ℝ lowdinWitnessFamily 1 0 := by
    have hH := (isHermitian_lowdinSqrt (𝕜 := ℝ) lowdinWitnessFamily).apply 1 0
    simpa [star_trivial] using hH
  have hval01 : ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, lowdinWitnessFamily 1⟫_ℝ = 1 := by
    rw [EuclideanSpace.basisFun_inner]
    simp
  have hval10 : ⟪EuclideanSpace.basisFun (Fin 2) ℝ 1, lowdinWitnessFamily 0⟫_ℝ = 0 := by
    rw [EuclideanSpace.basisFun_inner]
    simp
  linarith

/-- Löwdin symmetric orthogonalization of `lowdinWitnessFamily` achieves strictly smaller
Frobenius distortion than Gram–Schmidt orthonormalization `gramSchmidtNormed`. -/
theorem sum_norm_sq_sub_lowdinSymm_lowdinWitnessFamily_lt_gramSchmidtNormed :
    ∑ i, ‖lowdinSymm ℝ lowdinWitnessFamily i - lowdinWitnessFamily i‖ ^ 2 <
      ∑ i, ‖gramSchmidtNormed ℝ lowdinWitnessFamily i - lowdinWitnessFamily i‖ ^ 2 := by
  rw [gramSchmidtNormed_lowdinWitnessFamily_eq_basisFun]
  exact sum_norm_sq_sub_lowdinSymm_lowdinWitnessFamily_lt_basisFun

/-- The Frobenius distortion of `lowdinSymm ℝ lowdinWitnessFamily` is strictly less than `1`. -/
theorem sum_norm_sq_sub_lowdinSymm_lowdinWitnessFamily_lt_one :
    ∑ i, ‖lowdinSymm ℝ lowdinWitnessFamily i - lowdinWitnessFamily i‖ ^ 2 < 1 := by
  have hbasis :
      ∑ i, ‖EuclideanSpace.basisFun (Fin 2) ℝ i - lowdinWitnessFamily i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [EuclideanSpace.basisFun_apply]
  exact sum_norm_sq_sub_lowdinSymm_lowdinWitnessFamily_lt_basisFun.trans_eq hbasis

end Witnesses

end InnerProductSpace
