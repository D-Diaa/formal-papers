module

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Symmetric Nuclear-Norm Duality and Block Pinching

Real symmetric nuclear-norm spectral identities, Loewner interval characterization of symmetric
contractions `Set.Icc (-1) 1`, symmetric trace duality with eigenvector and modulus-equality
characterizations of maximizers, additive and subtractive nuclear-norm equality criteria, and
block-diagonal nuclear-norm and pinching inequalities.

## Main declarations

- **Symmetric nuclear-norm bridges**: `Matrix.IsHermitian.abs_eq_cfc_abs`,
  `Matrix.nuclearNorm_abs`, `Matrix.nuclearNorm_eq_trace_abs`,
  `Matrix.IsSymm.nuclearNorm_eq_sum_abs_eigenvalues`, `Matrix.abs_trace_le_nuclearNorm`,
  `Matrix.trace_le_nuclearNorm`, `Matrix.trace_eq_nuclearNorm_iff`.
- **Loewner interval & symmetric duality**:
  `Matrix.mem_Icc_neg_one_one_iff_isHermitian_l2_opNorm_le_one`,
  `Matrix.mem_Icc_neg_one_one_iff_isSymm_l2_opNorm_le_one`,
  `Matrix.abs_trace_mul_le_nuclearNorm_of_mem_Icc`,
  `Matrix.trace_mul_le_nuclearNorm_of_mem_Icc`,
  `Matrix.IsSymm.exists_mem_Icc_trace_mul_eq`,
  `Matrix.IsSymm.isGreatest_trace_mul_symmContractions`,
  `Matrix.IsSymm.mulVec_eq_of_mem_Icc_of_trace_mul_eq`,
  `Matrix.IsSymm.mulVec_eq_self_of_mem_Icc_of_trace_mul_eq`,
  `Matrix.IsSymm.mulVec_eq_neg_of_mem_Icc_of_trace_mul_eq`,
  `Matrix.IsSymm.mul_eq_abs_of_mem_Icc_of_trace_mul_eq`,
  `Matrix.IsSymm.posSemidef_mul_of_mem_Icc_of_trace_mul_eq`,
  `Matrix.IsSymm.commute_of_mem_Icc_of_trace_mul_eq`,
  `Matrix.IsSymm.nuclearNorm_add_eq_iff_exists_mem_Icc`,
  `Matrix.IsSymm.nuclearNorm_sub_eq_nuclearNorm_sub_iff`,
  `Matrix.IsSymm.nuclearNorm_sub_left_eq_iff_exists_mem_Icc`.
- **Block-diagonal nuclear norm & pinching**: `Matrix.nuclearNorm_fromBlocks_zero`,
  `Matrix.nuclearNorm_add_le_nuclearNorm_fromBlocks`, `Matrix.nuclearNorm_submatrix_equiv`,
  `Matrix.nuclearNorm_reindex`, `Matrix.nuclearNorm_submatrix_add_submatrix_le`,
  `Matrix.nuclearNorm_submatrix_le`, `Matrix.sum_abs_diag_le_nuclearNorm`.
- **Non-vacuity & sharpness witnesses (`Fin 2`)**:
  `Matrix.nuclearNorm_diag_two_neg_three_fin_two`,
  `Matrix.diagSign_mem_Icc_and_trace_mul_eq_fin_two`,
  `Matrix.mulVec_basis_of_mem_Icc_trace_mul_eq_fin_two`,
  `Matrix.exists_ne_mem_Icc_trace_mul_eq_rankOne_fin_two`,
  `Matrix.skewOrthogonal_not_mem_Icc_fin_two`,
  `Matrix.nuclearNorm_fromBlocks_swap_fin_one`,
  `Matrix.strict_pinching_fromBlocks_fin_one`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace Matrix

/-! ### 1. Symmetric Nuclear-Norm Bridges -/

section SymmetricBridges

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a Hermitian matrix `A`, the matrix modulus `CFC.abs A` agrees with `cfc abs A`. -/
theorem IsHermitian.abs_eq_cfc_abs {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    CFC.abs A = cfc (abs : ℝ → ℝ) A := by
  have hsq_psd : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  have hAA : Aᴴ * A = cfc (fun t : ℝ ↦ t ^ 2) A := by
    rw [hA.eq, ← sq, cfc_pow_id A 2 hA.isSelfAdjoint]
  rw [CFC.abs, star_eq_conjTranspose, CFC.sqrt_eq_real_sqrt _ hsq_psd.nonneg, cfcₙ_eq_cfc, hAA,
    ← cfc_comp Real.sqrt (fun t : ℝ ↦ t ^ 2) A]
  exact cfc_congr fun t _ ↦ Real.sqrt_sq_eq_abs t

/-- The matrix modulus has the same nuclear norm as `A`: `nuclearNorm (CFC.abs A) = nuclearNorm A`.
-/
@[simp]
theorem nuclearNorm_abs (A : Matrix n n ℝ) : nuclearNorm (CFC.abs A) = nuclearNorm A := by
  rw [nuclearNorm_eq_sum_singularValues, nuclearNorm_eq_sum_singularValues]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [singularValues_toEuclideanLin_of_posSemidef (posSemidef_abs A) k,
    ← singularValues_toEuclideanLin_eq_eigenvalues₀_abs A k]

/-- For every square real matrix `A`, `nuclearNorm A = (CFC.abs A).trace`. -/
theorem nuclearNorm_eq_trace_abs (A : Matrix n n ℝ) : nuclearNorm A = (CFC.abs A).trace := by
  rw [← nuclearNorm_abs A, nuclearNorm_of_posSemidef (posSemidef_abs A)]

/-- For a real symmetric matrix `X`, `nuclearNorm X` equals the sum of the absolute values of its
eigenvalues. -/
theorem IsSymm.nuclearNorm_eq_sum_abs_eigenvalues {X : Matrix n n ℝ} (hX : X.IsSymm) :
    nuclearNorm X = ∑ i : n, |(isHermitian_iff_isSymm.mpr hX).eigenvalues i| := by
  have hXh : X.IsHermitian := isHermitian_iff_isSymm.mpr hX
  rw [nuclearNorm_eq_trace_abs, hXh.abs_eq_cfc_abs, hXh.trace_cfc]
  rfl

/-- The nuclear norm dominates the absolute trace: `|X.trace| ≤ nuclearNorm X`. -/
theorem abs_trace_le_nuclearNorm (X : Matrix n n ℝ) : |X.trace| ≤ nuclearNorm X := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.mul_one] using
    abs_trace_mul_le_nuclearNorm_of_opNorm_le_one (C := X) (P := (1 : Matrix n n ℝ))
      l2_opNorm_one_le

/-- The nuclear norm dominates the trace: `X.trace ≤ nuclearNorm X`. -/
theorem trace_le_nuclearNorm (X : Matrix n n ℝ) : X.trace ≤ nuclearNorm X :=
  (le_abs_self X.trace).trans (abs_trace_le_nuclearNorm X)

/-- A square real matrix `X` satisfies `X.trace = nuclearNorm X` if and only if `X` is positive
semidefinite. -/
theorem trace_eq_nuclearNorm_iff (X : Matrix n n ℝ) : X.trace = nuclearNorm X ↔ X.PosSemidef := by
  refine ⟨fun htr ↦ ?_, fun hX ↦ (nuclearNorm_of_posSemidef hX).symm⟩
  open scoped Matrix.Norms.L2Operator in
  have hmem : (1 : Matrix n n ℝ) ∈ traceMaximizerSet X := by
    rw [mem_traceMaximizerSet_iff, Matrix.mul_one]
    exact ⟨l2_opNorm_one_le, htr⟩
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := exists_real_svd X
  have hact := ((mem_traceMaximizerSet_iff_of_svd hU hV hσ hX).mp hmem).1
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hcol (i : n) (hi : 0 < σ i) (k : n) : U k i = V k i := by
    have hVU : Vᵀ * U = Vᵀ * 1 * U := by rw [Matrix.mul_one]
    have hmul : (V * (Vᵀ * U)) k i = U k i := by
      rw [← Matrix.mul_assoc, hVVt, Matrix.one_mul]
    rw [← hmul, Matrix.mul_apply, Finset.sum_eq_single i]
    · have hii := hact i i (Or.inl hi)
      rw [← hVU] at hii
      simp [hii]
    · intro j _ hji
      have hji' := hact j i (Or.inr hi)
      rw [← hVU] at hji'
      simp [hji', hji]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  have hsym_eq : X = U * diagonal σ * Uᵀ := by
    rw [hX]
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_diagonal, transpose_apply]
    rcases eq_or_lt_of_le (hσ i) with hi0 | hipos
    · simp [← hi0]
    · rw [hcol i hipos c]
  rw [hsym_eq, ← conjTranspose_eq_transpose_of_trivial]
  exact (PosSemidef.diagonal hσ).mul_mul_conjTranspose_same U

end SymmetricBridges

/-! ### 2. Loewner Contraction Interval and Symmetric Trace Duality -/

section SymmetricDuality

open scoped Matrix.Norms.L2Operator

section LoewnerInterval

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A matrix `Z` lies in the Loewner interval `Set.Icc (-1) 1` if and only if `Z` is Hermitian and
is an `ℓ²` contraction (`‖Z‖ ≤ 1`). -/
theorem mem_Icc_neg_one_one_iff_isHermitian_l2_opNorm_le_one {Z : Matrix n n 𝕜} :
    Z ∈ Set.Icc (-1 : Matrix n n 𝕜) 1 ↔ Z.IsHermitian ∧ ‖Z‖ ≤ 1 := by
  have hle_iff (A B : Matrix n n 𝕜) : A ≤ B ↔ (B - A).PosSemidef := by
    rw [← sub_nonneg, nonneg_iff_posSemidef]
  rw [Set.mem_Icc, hle_iff, hle_iff, sub_neg_eq_add]
  constructor
  · rintro ⟨hZ1, h1Z⟩
    have hZh : Z.IsHermitian := by
      have heq : Z = 1 - (1 - Z) := by abel
      rw [heq]
      exact isHermitian_one.sub h1Z.isHermitian
    refine ⟨hZh, ?_⟩
    rw [hZh.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    let v : EuclideanSpace 𝕜 n := hZh.eigenvectorBasis i
    have hv1 : star v.ofLp ⬝ᵥ v.ofLp = (1 : 𝕜) := by
      have hnorm := hZh.eigenvectorBasis.norm_eq_one i
      have h := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v
      rw [hnorm, RCLike.ofReal_one, one_pow] at h
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
    have hZv : Z *ᵥ v.ofLp = (hZh.eigenvalues i : 𝕜) • v.ofLp := by
      simpa only [v, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hZh.mulVec_eigenvectorBasis i
    have hup : 0 ≤ (1 - hZh.eigenvalues i : ℝ) := by
      have hq := h1Z.dotProduct_mulVec_nonneg v.ofLp
      rw [sub_mulVec, one_mulVec, hZv, dotProduct_sub, dotProduct_smul, hv1, smul_eq_mul, mul_one,
        ← RCLike.ofReal_one, ← RCLike.ofReal_sub] at hq
      exact RCLike.ofReal_nonneg.mp hq
    have hlo : 0 ≤ (hZh.eigenvalues i + 1 : ℝ) := by
      have hq := hZ1.dotProduct_mulVec_nonneg v.ofLp
      rw [add_mulVec, one_mulVec, hZv, dotProduct_add, dotProduct_smul, hv1, smul_eq_mul, mul_one,
        ← RCLike.ofReal_one, ← RCLike.ofReal_add] at hq
      exact RCLike.ofReal_nonneg.mp hq
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hZh, hnorm⟩
    have heig : ∀ t ∈ spectrum ℝ Z, |t| ≤ 1 := by
      rw [hZh.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      rw [hZh.l2_opNorm_eq_norm_eigenvalues] at hnorm
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm hZh.eigenvalues i).trans hnorm
    have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ Z) :=
      Z.finite_real_spectrum.continuousOn f
    have hplus : Z + 1 = cfc (fun t : ℝ ↦ t + 1) Z := by
      rw [cfc_add _ _ _ (hcont _) (hcont _), cfc_id' ℝ Z hZh.isSelfAdjoint,
        cfc_const 1 Z hZh.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul]
    have hminus : 1 - Z = cfc (fun t : ℝ ↦ 1 - t) Z := by
      rw [cfc_sub _ _ _ (hcont _) (hcont _), cfc_const 1 Z hZh.isSelfAdjoint,
        cfc_id' ℝ Z hZh.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul]
    rw [hplus, hminus]
    exact ⟨posSemidef_cfc_of_nonneg fun t ht ↦ by linarith [(abs_le.mp (heig t ht)).1],
      posSemidef_cfc_of_nonneg fun t ht ↦ by linarith [(abs_le.mp (heig t ht)).2]⟩

/-- A real matrix `Z` lies in the Loewner interval `Set.Icc (-1) 1` if and only if `Z` is symmetric
and satisfies `‖Z‖ ≤ 1`. -/
theorem mem_Icc_neg_one_one_iff_isSymm_l2_opNorm_le_one {Z : Matrix n n ℝ} :
    Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1 ↔ Z.IsSymm ∧ ‖Z‖ ≤ 1 := by
  rw [mem_Icc_neg_one_one_iff_isHermitian_l2_opNorm_le_one, isHermitian_iff_isSymm]

/-- For any `Z ∈ Set.Icc (-1) 1` and any real matrix `X`, `|(Z * X).trace| ≤ nuclearNorm X`. -/
theorem abs_trace_mul_le_nuclearNorm_of_mem_Icc {X Z : Matrix n n ℝ}
    (hZ : Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1) : |(Z * X).trace| ≤ nuclearNorm X := by
  rw [trace_mul_comm]
  exact abs_trace_mul_le_nuclearNorm_of_opNorm_le_one
    (mem_Icc_neg_one_one_iff_isSymm_l2_opNorm_le_one.mp hZ).2

/-- For any `Z ∈ Set.Icc (-1) 1` and any real matrix `X`, `(Z * X).trace ≤ nuclearNorm X`. -/
theorem trace_mul_le_nuclearNorm_of_mem_Icc {X Z : Matrix n n ℝ}
    (hZ : Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1) : (Z * X).trace ≤ nuclearNorm X :=
  (le_abs_self _).trans (abs_trace_mul_le_nuclearNorm_of_mem_Icc hZ)

end LoewnerInterval

section SymmMaximizers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every real symmetric matrix `X` admits a symmetric contraction `Z ∈ Set.Icc (-1) 1` (in fact
symmetric orthogonal) attaining `(Z * X).trace = nuclearNorm X`. -/
theorem IsSymm.exists_mem_Icc_trace_mul_eq {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ∃ Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1, (Z * X).trace = nuclearNorm X := by
  have hXh : X.IsHermitian := isHermitian_iff_isSymm.mpr hX
  let s : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else -1
  let Z : Matrix n n ℝ := cfc s X
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ X) := X.finite_real_spectrum.continuousOn f
  have hZ_lo : (-1 : Matrix n n ℝ) ≤ Z := by
    rw [← sub_nonneg, sub_neg_eq_add, nonneg_iff_posSemidef]
    have hadd : Z + 1 = cfc (fun t : ℝ ↦ s t + 1) X := by
      rw [cfc_add _ _ _ (hcont _) (hcont _), cfc_const 1 X hXh.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one, one_smul]
    rw [hadd]
    exact posSemidef_cfc_of_nonneg fun t _ ↦ by dsimp only [s]; split_ifs <;> norm_num
  have hZ_hi : Z ≤ (1 : Matrix n n ℝ) := by
    rw [← sub_nonneg, nonneg_iff_posSemidef]
    have hsub : 1 - Z = cfc (fun t : ℝ ↦ 1 - s t) X := by
      rw [cfc_sub _ _ _ (hcont _) (hcont _), cfc_const 1 X hXh.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one, one_smul]
    rw [hsub]
    exact posSemidef_cfc_of_nonneg fun t _ ↦ by dsimp only [s]; split_ifs <;> norm_num
  refine ⟨Z, ⟨hZ_lo, hZ_hi⟩, ?_⟩
  have hZX : Z * X = CFC.abs X := by
    rw [hXh.cfc_mul s, hXh.abs_eq_cfc_abs]
    refine cfc_congr fun t _ ↦ ?_
    dsimp only [s]
    split_ifs with ht
    · rw [one_mul, abs_of_nonneg ht]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge ht)]
  rw [hZX, ← nuclearNorm_eq_trace_abs]

/-- **Symmetric nuclear-norm duality**: for a real symmetric matrix `X`, the maximum of
`Z ↦ (Z * X).trace` over the Loewner interval `Set.Icc (-1) 1` is `nuclearNorm X`. -/
theorem IsSymm.isGreatest_trace_mul_symmContractions {X : Matrix n n ℝ} (hX : X.IsSymm) :
    IsGreatest ((fun Z ↦ (Z * X).trace) '' Set.Icc (-1 : Matrix n n ℝ) 1) (nuclearNorm X) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Z, hZ, htr⟩ := hX.exists_mem_Icc_trace_mul_eq
    exact ⟨Z, hZ, htr⟩
  · rintro _ ⟨Z, hZ, rfl⟩
    exact trace_mul_le_nuclearNorm_of_mem_Icc hZ

private lemma isSymm_mulVec_eigenvectorBasis_of_mem_Icc_of_trace_mul_eq
    {X Z : Matrix n n ℝ} (hX : X.IsSymm) (hZ : Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1)
    (htr : (Z * X).trace = nuclearNorm X) (i : n)
    (hi : (isHermitian_iff_isSymm.mpr hX).eigenvalues i ≠ 0) :
    Z *ᵥ ((isHermitian_iff_isSymm.mpr hX).eigenvectorBasis i).ofLp =
      (if 0 < (isHermitian_iff_isSymm.mpr hX).eigenvalues i then (1 : ℝ) else -1) •
        ((isHermitian_iff_isSymm.mpr hX).eigenvectorBasis i).ofLp := by
  have hXh : X.IsHermitian := isHermitian_iff_isSymm.mpr hX
  let b := hXh.eigenvectorBasis
  let ev := hXh.eigenvalues
  have h1Z : (1 - Z).PosSemidef := nonneg_iff_posSemidef.mp (sub_nonneg.mpr hZ.2)
  have hZ1 : (Z + 1).PosSemidef := by
    have := sub_nonneg.mpr hZ.1
    rw [sub_neg_eq_add] at this
    exact nonneg_iff_posSemidef.mp this
  have hdot_one (j : n) : (b j).ofLp ⬝ᵥ (b j).ofLp = 1 := by
    have hnorm := b.norm_eq_one j
    have h := real_inner_self_eq_norm_sq (b j)
    rw [hnorm, one_pow] at h
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm] using h
  have hq_bounds (j : n) : -1 ≤ (b j).ofLp ⬝ᵥ (Z *ᵥ (b j).ofLp) ∧
      (b j).ofLp ⬝ᵥ (Z *ᵥ (b j).ofLp) ≤ 1 := by
    have hup := h1Z.dotProduct_mulVec_nonneg (b j).ofLp
    have hlo := hZ1.dotProduct_mulVec_nonneg (b j).ofLp
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, hdot_one j] at hup
    rw [star_trivial, add_mulVec, one_mulVec, dotProduct_add, hdot_one j] at hlo
    exact ⟨by linarith, by linarith⟩
  have htr_exp : (Z * X).trace = ∑ j : n, ev j * ((b j).ofLp ⬝ᵥ (Z *ᵥ (b j).ofLp)) := by
    have htr_lin : (Z * X).trace =
        LinearMap.trace ℝ (EuclideanSpace ℝ n) (Z.toEuclideanLin ∘ₗ X.toEuclideanLin) := by
      rw [show Z.toEuclideanLin ∘ₗ X.toEuclideanLin = (Z * X).toEuclideanLin from
        (toLpLin_mul_same (p := 2) Z X).symm, toEuclideanLin_eq_toLin_orthonormal]
      exact (Matrix.trace_toLin_eq (Z * X) (EuclideanSpace.basisFun n ℝ).toBasis).symm
    rw [htr_lin, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hXb : X.toEuclideanLin (b j) = ev j • b j :=
      WithLp.ofLp_injective 2 (by simpa only [toLpLin_apply, WithLp.ofLp_smul] using
        hXh.mulVec_eigenvectorBasis j)
    rw [LinearMap.comp_apply, hXb, map_smul, real_inner_smul_right]
    congr 1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toLpLin_apply, dotProduct,
      mul_comm]
  have hgap : ∀ j : n, 0 ≤ |ev j| - ev j * ((b j).ofLp ⬝ᵥ (Z *ᵥ (b j).ofLp)) := fun j ↦ by
    have habs : |(b j).ofLp ⬝ᵥ (Z *ᵥ (b j).ofLp)| ≤ 1 := abs_le.mpr (hq_bounds j)
    have hmul : ev j * ((b j).ofLp ⬝ᵥ (Z *ᵥ (b j).ofLp)) ≤ |ev j| := by
      calc ev j * ((b j).ofLp ⬝ᵥ (Z *ᵥ (b j).ofLp))
          ≤ |ev j * ((b j).ofLp ⬝ᵥ (Z *ᵥ (b j).ofLp))| := le_abs_self _
        _ = |ev j| * |(b j).ofLp ⬝ᵥ (Z *ᵥ (b j).ofLp)| := abs_mul _ _
        _ ≤ |ev j| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = |ev j| := mul_one _
    linarith
  have hsum_zero : ∑ j : n, (|ev j| - ev j * ((b j).ofLp ⬝ᵥ (Z *ᵥ (b j).ofLp))) = 0 := by
    rw [Finset.sum_sub_distrib, ← htr_exp, ← hX.nuclearNorm_eq_sum_abs_eigenvalues, htr, sub_self]
  have hi_eq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hgap j).mp hsum_zero i
    (Finset.mem_univ i)
  have hev_eq : ev i * ((b i).ofLp ⬝ᵥ (Z *ᵥ (b i).ofLp)) = |ev i| := by linarith
  change Z *ᵥ (b i).ofLp = (if 0 < ev i then (1 : ℝ) else -1) • (b i).ofLp
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · have hnotpos : ¬ 0 < ev i := not_lt.mpr hneg.le
    simp only [hnotpos, ↓reduceIte, neg_smul, one_smul]
    rw [abs_of_neg hneg] at hev_eq
    have hq_neg : (b i).ofLp ⬝ᵥ (Z *ᵥ (b i).ofLp) = -1 := by nlinarith
    have h0 : star (b i).ofLp ⬝ᵥ ((Z + 1) *ᵥ (b i).ofLp) = 0 := by
      rw [star_trivial, add_mulVec, one_mulVec, dotProduct_add, hq_neg, hdot_one i, neg_add_cancel]
    have hmv := hZ1.dotProduct_mulVec_zero_iff.mp h0
    rw [add_mulVec, one_mulVec] at hmv
    exact eq_neg_of_add_eq_zero_left hmv
  · have hpos' : 0 < ev i := hpos
    simp only [hpos', ↓reduceIte, one_smul]
    rw [abs_of_pos hpos'] at hev_eq
    have hq_pos : (b i).ofLp ⬝ᵥ (Z *ᵥ (b i).ofLp) = 1 := by nlinarith
    have h0 : star (b i).ofLp ⬝ᵥ ((1 - Z) *ᵥ (b i).ofLp) = 0 := by
      rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, hdot_one i, hq_pos, sub_self]
    have hmv := h1Z.dotProduct_mulVec_zero_iff.mp h0
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hmv
    exact hmv.symm

/-- **Eigenvector rigidity for symmetric nuclear-norm maximizers**: if `X` is symmetric,
`Z ∈ Set.Icc (-1) 1`, `(Z * X).trace = nuclearNorm X`, and `X *ᵥ x = r • x` with `r ≠ 0`, then
`Z *ᵥ x = (if 0 < r then 1 else -1) • x`. -/
theorem IsSymm.mulVec_eq_of_mem_Icc_of_trace_mul_eq {X Z : Matrix n n ℝ} (hX : X.IsSymm)
    (hZ : Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1) (htr : (Z * X).trace = nuclearNorm X)
    {x : n → ℝ} {r : ℝ} (hx : X *ᵥ x = r • x) (hr : r ≠ 0) :
    Z *ᵥ x = (if 0 < r then (1 : ℝ) else -1) • x := by
  have hXh : X.IsHermitian := isHermitian_iff_isSymm.mpr hX
  let b := hXh.eigenvectorBasis
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hXv : X.toEuclideanLin v = r • v := WithLp.ofLp_injective 2 (by simpa [v] using hx)
  have hZlin : Z.toEuclideanLin v = (if 0 < r then (1 : ℝ) else -1) • v := by
    conv_lhs => rw [← b.sum_repr' v]
    conv_rhs => rw [← b.sum_repr' v]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_comm]
    rcases eq_or_ne (⟪b i, v⟫_ℝ) 0 with hc | hc
    · simp [hc]
    · have heq_ev : (isHermitian_iff_isSymm.mpr hX).eigenvalues i = r := by
        have h1 : ⟪b i, X.toEuclideanLin v⟫_ℝ = r * ⟪b i, v⟫_ℝ := by
          rw [hXv, real_inner_smul_right]
        have h2 : ⟪b i, X.toEuclideanLin v⟫_ℝ = hXh.eigenvalues i * ⟪b i, v⟫_ℝ := by
          have hsym := isSymmetric_toEuclideanLin_iff.mpr hXh
          rw [← hsym (b i) v]
          have hXb : X.toEuclideanLin (b i) = hXh.eigenvalues i • b i :=
            WithLp.ofLp_injective 2 (by simpa only [toLpLin_apply, WithLp.ofLp_smul] using
              hXh.mulVec_eigenvectorBasis i)
          rw [hXb, real_inner_smul_left]
        exact mul_right_cancel₀ hc (h2.symm.trans h1)
      have hZb : Z.toEuclideanLin (b i) = (if 0 < r then (1 : ℝ) else -1) • b i := by
        have hmv := isSymm_mulVec_eigenvectorBasis_of_mem_Icc_of_trace_mul_eq hX hZ htr i
          (heq_ev ▸ hr)
        rw [heq_ev] at hmv
        exact WithLp.ofLp_injective 2 (by simpa only [toLpLin_apply, WithLp.ofLp_smul] using hmv)
      rw [hZb]
  have := congrArg WithLp.ofLp hZlin
  simpa only [v, toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using this

/-- Positive-eigenvalue specialization of `IsSymm.mulVec_eq_of_mem_Icc_of_trace_mul_eq`:
if `X *ᵥ x = r • x` with `0 < r`, then `Z *ᵥ x = x`. -/
theorem IsSymm.mulVec_eq_self_of_mem_Icc_of_trace_mul_eq {X Z : Matrix n n ℝ} (hX : X.IsSymm)
    (hZ : Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1) (htr : (Z * X).trace = nuclearNorm X)
    {x : n → ℝ} {r : ℝ} (hx : X *ᵥ x = r • x) (hr : 0 < r) : Z *ᵥ x = x := by
  simpa [hr] using hX.mulVec_eq_of_mem_Icc_of_trace_mul_eq hZ htr hx hr.ne'

/-- Negative-eigenvalue specialization of `IsSymm.mulVec_eq_of_mem_Icc_of_trace_mul_eq`:
if `X *ᵥ x = r • x` with `r < 0`, then `Z *ᵥ x = -x`. -/
theorem IsSymm.mulVec_eq_neg_of_mem_Icc_of_trace_mul_eq {X Z : Matrix n n ℝ} (hX : X.IsSymm)
    (hZ : Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1) (htr : (Z * X).trace = nuclearNorm X)
    {x : n → ℝ} {r : ℝ} (hx : X *ᵥ x = r • x) (hr : r < 0) : Z *ᵥ x = -x := by
  simpa [not_lt.mpr hr.le] using hX.mulVec_eq_of_mem_Icc_of_trace_mul_eq hZ htr hx hr.ne

/-- **Modulus identity for symmetric nuclear-norm maximizers**: if `X` is symmetric,
`Z ∈ Set.Icc (-1) 1`, and `(Z * X).trace = nuclearNorm X`, then `Z * X = CFC.abs X`. -/
theorem IsSymm.mul_eq_abs_of_mem_Icc_of_trace_mul_eq {X Z : Matrix n n ℝ} (hX : X.IsSymm)
    (hZ : Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1) (htr : (Z * X).trace = nuclearNorm X) :
    Z * X = CFC.abs X := by
  have hXh : X.IsHermitian := isHermitian_iff_isSymm.mpr hX
  let b := hXh.eigenvectorBasis
  apply toEuclideanLin.injective
  apply b.toBasis.ext
  intro i
  change (Z * X).toEuclideanLin (b i) = (CFC.abs X).toEuclideanLin (b i)
  have hXb : X.toEuclideanLin (b i) = hXh.eigenvalues i • b i :=
    WithLp.ofLp_injective 2 (by simpa only [toLpLin_apply, WithLp.ofLp_smul] using
      hXh.mulVec_eigenvectorBasis i)
  have habs_b : (CFC.abs X).toEuclideanLin (b i) = |hXh.eigenvalues i| • b i := by
    rw [hXh.abs_eq_cfc_abs]
    exact hXh.toEuclideanLin_cfc_apply_of_apply_eq_smul abs hXb
  rw [habs_b, show (Z * X).toEuclideanLin = Z.toEuclideanLin ∘ₗ X.toEuclideanLin from
    toLpLin_mul_same (p := 2) Z X, LinearMap.comp_apply, hXb, map_smul]
  rcases eq_or_ne (hXh.eigenvalues i) 0 with h0 | hne
  · simp [h0]
  · have hZb : Z.toEuclideanLin (b i) =
        (if 0 < hXh.eigenvalues i then (1 : ℝ) else -1) • b i :=
      WithLp.ofLp_injective 2 (by
        simpa only [toLpLin_apply, WithLp.ofLp_smul] using
          isSymm_mulVec_eigenvectorBasis_of_mem_Icc_of_trace_mul_eq hX hZ htr i hne)
    rw [hZb, smul_smul]
    congr 1
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · simp [not_lt.mpr hneg.le, abs_of_neg hneg]
    · simp [hpos, abs_of_pos hpos]

/-- Every symmetric nuclear-norm maximizer `Z ∈ Set.Icc (-1) 1` of a symmetric matrix `X` yields
a positive semidefinite product `(Z * X).PosSemidef`. -/
theorem IsSymm.posSemidef_mul_of_mem_Icc_of_trace_mul_eq {X Z : Matrix n n ℝ} (hX : X.IsSymm)
    (hZ : Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1) (htr : (Z * X).trace = nuclearNorm X) :
    (Z * X).PosSemidef := by
  rw [hX.mul_eq_abs_of_mem_Icc_of_trace_mul_eq hZ htr]
  exact posSemidef_abs X

/-- Every symmetric nuclear-norm maximizer `Z ∈ Set.Icc (-1) 1` of a symmetric matrix `X` commutes
with `X`: `Z * X = X * Z`. -/
theorem IsSymm.commute_of_mem_Icc_of_trace_mul_eq {X Z : Matrix n n ℝ} (hX : X.IsSymm)
    (hZ : Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1) (htr : (Z * X).trace = nuclearNorm X) :
    Z * X = X * Z := by
  have hZX_symm : (Z * X).IsSymm :=
    isHermitian_iff_isSymm.mp (hX.posSemidef_mul_of_mem_Icc_of_trace_mul_eq hZ htr).isHermitian
  have hZ_symm : Z.IsSymm := (mem_Icc_neg_one_one_iff_isSymm_l2_opNorm_le_one.mp hZ).1
  calc Z * X = (Z * X)ᵀ := hZX_symm.eq.symm
    _ = Xᵀ * Zᵀ := transpose_mul Z X
    _ = X * Z := by rw [hX.eq, hZ_symm.eq]

/-- **Additive nuclear-norm equality criterion**: for real symmetric matrices `X` and `Y`,
`nuclearNorm (X + Y) = nuclearNorm X + nuclearNorm Y` if and only if `X` and `Y` share a common
symmetric contraction maximizer `Z ∈ Set.Icc (-1) 1`. -/
theorem IsSymm.nuclearNorm_add_eq_iff_exists_mem_Icc {X Y : Matrix n n ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) :
    nuclearNorm (X + Y) = nuclearNorm X + nuclearNorm Y ↔
      ∃ Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1,
        (Z * X).trace = nuclearNorm X ∧ (Z * Y).trace = nuclearNorm Y := by
  constructor
  · intro heq
    obtain ⟨Z, hZ, htr⟩ := (hX.add hY).exists_mem_Icc_trace_mul_eq
    rw [Matrix.mul_add, trace_add, heq] at htr
    have hleX := trace_mul_le_nuclearNorm_of_mem_Icc (X := X) hZ
    have hleY := trace_mul_le_nuclearNorm_of_mem_Icc (X := Y) hZ
    exact ⟨Z, hZ, by linarith, by linarith⟩
  · rintro ⟨Z, hZ, htrX, htrY⟩
    refine le_antisymm (nuclearNorm_add_le X Y) ?_
    calc nuclearNorm X + nuclearNorm Y
        = (Z * X).trace + (Z * Y).trace := by rw [htrX, htrY]
      _ = (Z * (X + Y)).trace := by rw [← trace_add, ← Matrix.mul_add]
      _ ≤ nuclearNorm (X + Y) := trace_mul_le_nuclearNorm_of_mem_Icc hZ

/-- **Subtractive nuclear-norm equality criterion** (`‖A‖_* - ‖B‖_* = ‖A - B‖_*`): for real
symmetric `A, B`, `nuclearNorm A - nuclearNorm B = nuclearNorm (A - B)` if and only if `B` and
`A - B` share a common symmetric contraction maximizer `Z ∈ Set.Icc (-1) 1`. -/
theorem IsSymm.nuclearNorm_sub_eq_nuclearNorm_sub_iff {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    nuclearNorm A - nuclearNorm B = nuclearNorm (A - B) ↔
      ∃ Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1,
        (Z * B).trace = nuclearNorm B ∧ (Z * (A - B)).trace = nuclearNorm (A - B) := by
  have heq : nuclearNorm A - nuclearNorm B = nuclearNorm (A - B) ↔
      nuclearNorm (B + (A - B)) = nuclearNorm B + nuclearNorm (A - B) := by
    rw [add_sub_cancel]; constructor <;> intro h <;> linarith
  rw [heq]
  exact hB.nuclearNorm_add_eq_iff_exists_mem_Icc (hA.sub hB)

/-- **Reversed subtractive nuclear-norm equality criterion** (`‖B‖_* - ‖A‖_* = ‖A - B‖_*`): for
real symmetric `A, B`, `nuclearNorm B - nuclearNorm A = nuclearNorm (A - B)` if and only if `A`
and `B - A` share a common symmetric contraction maximizer `Z ∈ Set.Icc (-1) 1`. -/
theorem IsSymm.nuclearNorm_sub_left_eq_iff_exists_mem_Icc {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    nuclearNorm B - nuclearNorm A = nuclearNorm (A - B) ↔
      ∃ Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1,
        (Z * A).trace = nuclearNorm A ∧ (Z * (B - A)).trace = nuclearNorm (B - A) := by
  rw [show nuclearNorm (A - B) = nuclearNorm (B - A) by
    rw [show A - B = -(B - A) by abel, nuclearNorm_neg]]
  exact hB.nuclearNorm_sub_eq_nuclearNorm_sub_iff hA

end SymmMaximizers

end SymmetricDuality

/-! ### 3. Block-Diagonal Nuclear Norm, Reindexing, and Pinching Inequalities -/

section BlockPinching

/-- **Block-diagonal nuclear-norm additivity**: for rectangular blocks `A₁₁ : Matrix m₁ n₁ ℝ` and
`A₂₂ : Matrix m₂ n₂ ℝ`, `nuclearNorm (fromBlocks A₁₁ 0 0 A₂₂) = nuclearNorm A₁₁ + nuclearNorm A₂₂`.
-/
theorem nuclearNorm_fromBlocks_zero {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A₁₁ : Matrix m₁ n₁ ℝ) (A₂₂ : Matrix m₂ n₂ ℝ) :
    nuclearNorm (fromBlocks A₁₁ (0 : Matrix m₁ n₂ ℝ) 0 A₂₂) =
      nuclearNorm A₁₁ + nuclearNorm A₂₂ := by
  obtain ⟨U₁, V₁, σ₁, hU₁, hV₁, hσ₁, hA₁₁⟩ := exists_compactSVD_pos A₁₁
  obtain ⟨U₂, V₂, σ₂, hU₂, hV₂, hσ₂, hA₂₂⟩ := exists_compactSVD_pos A₂₂
  let U := fromBlocks U₁ (0 : Matrix m₁ (Fin A₂₂.rank) ℝ) 0 U₂
  let V := fromBlocks V₁ (0 : Matrix n₁ (Fin A₂₂.rank) ℝ) 0 V₂
  let σ : Fin A₁₁.rank ⊕ Fin A₂₂.rank → ℝ := Sum.elim σ₁ σ₂
  have hU : Uᵀ * U = 1 := by
    simp [U, fromBlocks_transpose, fromBlocks_multiply, hU₁, hU₂, fromBlocks_one]
  have hV : Vᵀ * V = 1 := by
    simp [V, fromBlocks_transpose, fromBlocks_multiply, hV₁, hV₂, fromBlocks_one]
  have hσ : ∀ k, 0 ≤ σ k := fun k ↦ Sum.casesOn k (fun i ↦ (hσ₁ i).le) (fun j ↦ (hσ₂ j).le)
  have hdiag : diagonal σ = fromBlocks (diagonal σ₁) (0 : Matrix _ _ ℝ) 0 (diagonal σ₂) := by
    ext (i | i) (j | j) <;> simp [σ, diagonal]
  have hblk : fromBlocks A₁₁ (0 : Matrix m₁ n₂ ℝ) 0 A₂₂ = U * diagonal σ * Vᵀ := by
    conv_lhs => rw [hA₁₁, hA₂₂]
    dsimp only [U, V]
    rw [hdiag, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp
  have h1 : nuclearNorm A₁₁ = ∑ i : Fin A₁₁.rank, σ₁ i := by
    conv_lhs => rw [hA₁₁]
    exact nuclearNorm_of_svd hU₁ hV₁ fun i ↦ (hσ₁ i).le
  have h2 : nuclearNorm A₂₂ = ∑ j : Fin A₂₂.rank, σ₂ j := by
    conv_lhs => rw [hA₂₂]
    exact nuclearNorm_of_svd hU₂ hV₂ fun j ↦ (hσ₂ j).le
  rw [hblk, nuclearNorm_of_svd hU hV hσ, Fintype.sum_sum_type, h1, h2]
  rfl

/-- **Block pinching inequality** (rectangular blocks): deleting off-diagonal blocks never increases
the nuclear norm, i.e.
`nuclearNorm A₁₁ + nuclearNorm A₂₂ ≤ nuclearNorm (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)`. -/
theorem nuclearNorm_add_le_nuclearNorm_fromBlocks {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A₁₁ : Matrix m₁ n₁ ℝ) (A₁₂ : Matrix m₁ n₂ ℝ) (A₂₁ : Matrix m₂ n₁ ℝ) (A₂₂ : Matrix m₂ n₂ ℝ) :
    nuclearNorm A₁₁ + nuclearNorm A₂₂ ≤ nuclearNorm (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) := by
  classical
  let M := fromBlocks A₁₁ A₁₂ A₂₁ A₂₂
  let U : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ := fromBlocks 1 0 0 (-1)
  let V : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ := fromBlocks 1 0 0 (-1)
  have hU : Uᵀ * U = 1 := by
    simp [U, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_one]
  have hV : Vᵀ * V = 1 := by
    simp [V, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_one]
  have havg : fromBlocks A₁₁ (0 : Matrix m₁ n₂ ℝ) 0 A₂₂ = (1 / 2 : ℝ) • (M + U * M * V) := by
    ext (i | i) (j | j) <;>
      simp [M, U, V, fromBlocks_multiply, fromBlocks_add] <;> ring
  rw [← nuclearNorm_fromBlocks_zero A₁₁ A₂₂, havg, nuclearNorm_smul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hUMV : nuclearNorm (U * M * V) = nuclearNorm M := by
    rw [nuclearNorm_mul_orthogonal hV (U * M), nuclearNorm_mul_left_of_transpose_mul_self hU M]
  have hle := nuclearNorm_add_le M (U * M * V)
  rw [hUMV] at hle
  linarith

/-- Reindexing rows and columns by equivalences preserves the nuclear norm. -/
theorem nuclearNorm_submatrix_equiv {m m' n n' : Type*}
    [Fintype m] [Fintype m'] [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n ℝ) :
    nuclearNorm (M.submatrix e₁ e₂) = nuclearNorm M := by
  classical
  let P : Matrix m' m ℝ := Matrix.of fun i' i ↦ if e₁ i' = i then (1 : ℝ) else 0
  let Q : Matrix n' n ℝ := Matrix.of fun j' j ↦ if e₂ j' = j then (1 : ℝ) else 0
  have hP : Pᵀ * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, P, Matrix.of_apply]
    rw [Fintype.sum_equiv e₁ _ (fun k ↦ (if k = i then (1 : ℝ) else 0) * if k = j then 1 else 0)
      fun _ ↦ rfl, Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, Q, Matrix.of_apply]
    rw [Fintype.sum_equiv e₂ _ (fun k ↦ (if k = i then (1 : ℝ) else 0) * if k = j then 1 else 0)
      fun _ ↦ rfl, Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsub : M.submatrix e₁ e₂ = P * M * Qᵀ := by
    ext i' j'
    simp only [submatrix_apply, Matrix.mul_apply, P, Q, transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (e₂ j')]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (e₁ i')]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl; simp [hl.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsub, nuclearNorm_mul_transpose_of_transpose_mul_self hQ (P * M),
    nuclearNorm_mul_left_of_transpose_mul_self hP M]

/-- `Matrix.reindex` preserves the nuclear norm. -/
theorem nuclearNorm_reindex {m m' n n' : Type*}
    [Fintype m] [Fintype m'] [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n ℝ) :
    nuclearNorm (M.reindex e₁ e₂) = nuclearNorm M :=
  nuclearNorm_submatrix_equiv e₁.symm e₂.symm M

/-- **Complementary principal-submatrix pinching inequality**: for any predicate `p` on a finite
index set `V` and any `M : Matrix V V ℝ`, the sum of the nuclear norms of the complementary
principal submatrices on `{v // p v}` and `{v // ¬ p v}` is at most `nuclearNorm M`. -/
theorem nuclearNorm_submatrix_add_submatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Prop) [DecidablePred p] (M : Matrix V V ℝ) :
    nuclearNorm (M.submatrix (Subtype.val : {v : V // p v} → V)
        (Subtype.val : {v : V // p v} → V)) +
      nuclearNorm (M.submatrix (Subtype.val : {v : V // ¬ p v} → V)
        (Subtype.val : {v : V // ¬ p v} → V)) ≤
      nuclearNorm M := by
  let e : {v : V // p v} ⊕ {v : V // ¬ p v} ≃ V := Equiv.sumCompl p
  let N := M.submatrix e e
  have h11 : N.toBlocks₁₁ = M.submatrix (Subtype.val : {v : V // p v} → V)
      (Subtype.val : {v : V // p v} → V) := by
    ext i j; rfl
  have h22 : N.toBlocks₂₂ = M.submatrix (Subtype.val : {v : V // ¬ p v} → V)
      (Subtype.val : {v : V // ¬ p v} → V) := by
    ext i j; rfl
  rw [← h11, ← h22, ← nuclearNorm_submatrix_equiv e e M]
  calc nuclearNorm N.toBlocks₁₁ + nuclearNorm N.toBlocks₂₂
      ≤ nuclearNorm (fromBlocks N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁ N.toBlocks₂₂) :=
        nuclearNorm_add_le_nuclearNorm_fromBlocks _ _ _ _
    _ = nuclearNorm N := by rw [fromBlocks_toBlocks]

/-- Principal compression decreases (or preserves) the nuclear norm. -/
theorem nuclearNorm_submatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Prop) [DecidablePred p] (M : Matrix V V ℝ) :
    nuclearNorm (M.submatrix (Subtype.val : {v : V // p v} → V)
      (Subtype.val : {v : V // p v} → V)) ≤ nuclearNorm M := by
  have h := nuclearNorm_submatrix_add_submatrix_le p M
  linarith [nuclearNorm_nonneg (M.submatrix (Subtype.val : {v : V // ¬ p v} → V)
    (Subtype.val : {v : V // ¬ p v} → V))]

/-- **Diagonal pinching inequality**: the sum of absolute diagonal entries of any square real
matrix `M` is at most `nuclearNorm M`. -/
theorem sum_abs_diag_le_nuclearNorm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    ∑ i : n, |M i i| ≤ nuclearNorm M := by
  open scoped Matrix.Norms.L2Operator in
  let Z : Matrix n n ℝ := diagonal fun i ↦ if 0 ≤ M i i then (1 : ℝ) else -1
  have hZ : ‖Z‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    split_ifs <;> norm_num
  have htr : (M * Z).trace = ∑ i : n, |M i i| := by
    simp only [trace, diag_apply, mul_diagonal, Z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [mul_one, abs_of_nonneg hi]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hi)]
  open scoped Matrix.Norms.L2Operator in
  calc ∑ i : n, |M i i| = (M * Z).trace := htr.symm
    _ ≤ |(M * Z).trace| := le_abs_self _
    _ ≤ nuclearNorm M := abs_trace_mul_le_nuclearNorm_of_opNorm_le_one hZ

end BlockPinching

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Fin 2` -/

section FinTwoWitnesses

open scoped Matrix.Norms.L2Operator

/-- Nuclear norm of `diagonal ![2, -3]` on `Fin 2` equals `5`. -/
theorem nuclearNorm_diag_two_neg_three_fin_two :
    nuclearNorm (diagonal (![2, -3] : Fin 2 → ℝ)) = 5 := by
  rw [nuclearNorm_diagonal, Fin.sum_univ_two]; norm_num

/-- **Symmetric maximizer witness**: `diagonal ![1, -1]` lies in `Set.Icc (-1) 1` and attains
`nuclearNorm (diagonal ![2, -3]) = 5`. -/
theorem diagSign_mem_Icc_and_trace_mul_eq_fin_two :
    diagonal (![1, -1] : Fin 2 → ℝ) ∈ Set.Icc (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ∧
      (diagonal (![1, -1] : Fin 2 → ℝ) * diagonal (![2, -3] : Fin 2 → ℝ)).trace =
        nuclearNorm (diagonal (![2, -3] : Fin 2 → ℝ)) := by
  have hmem : diagonal (![1, -1] : Fin 2 → ℝ) ∈ Set.Icc (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
    rw [mem_Icc_neg_one_one_iff_isSymm_l2_opNorm_le_one, l2_opNorm_diagonal]
    exact ⟨isSymm_diagonal _, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> norm_num⟩
  refine ⟨hmem, ?_⟩
  rw [nuclearNorm_diag_two_neg_three_fin_two, diagonal_mul_diagonal, trace_diagonal,
    Fin.sum_univ_two]
  norm_num

/-- **Eigenvector rigidity witness**: every `Z ∈ Set.Icc (-1) 1` attaining
`nuclearNorm (diagonal ![2, -3])` acts as `1` on `![1, 0]` and `-1` on `![0, 1]`. -/
theorem mulVec_basis_of_mem_Icc_trace_mul_eq_fin_two {Z : Matrix (Fin 2) (Fin 2) ℝ}
    (hZ : Z ∈ Set.Icc (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1)
    (htr : (Z * diagonal (![2, -3] : Fin 2 → ℝ)).trace =
      nuclearNorm (diagonal (![2, -3] : Fin 2 → ℝ))) :
    Z *ᵥ (![1, 0] : Fin 2 → ℝ) = ![1, 0] ∧ Z *ᵥ (![0, 1] : Fin 2 → ℝ) = -![0, 1] := by
  have hX : (diagonal (![2, -3] : Fin 2 → ℝ)).IsSymm := isSymm_diagonal _
  have he0 : diagonal (![2, -3] : Fin 2 → ℝ) *ᵥ (![1, 0] : Fin 2 → ℝ) = (2 : ℝ) • ![1, 0] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have he1 : diagonal (![2, -3] : Fin 2 → ℝ) *ᵥ (![0, 1] : Fin 2 → ℝ) = (-3 : ℝ) • ![0, 1] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hX.mulVec_eq_self_of_mem_Icc_of_trace_mul_eq hZ htr he0 (by norm_num),
    hX.mulVec_eq_neg_of_mem_Icc_of_trace_mul_eq hZ htr he1 (by norm_num)⟩

/-- **Non-uniqueness witness on a singular symmetric matrix**: on `diagonal ![1, 0]`, both `1` and
`diagonal ![1, -1]` lie in `Set.Icc (-1) 1`, attain the nuclear norm `1`, and are distinct. -/
theorem exists_ne_mem_Icc_trace_mul_eq_rankOne_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Set.Icc (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ∧
      diagonal (![1, -1] : Fin 2 → ℝ) ∈ Set.Icc (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) * diagonal (![1, 0] : Fin 2 → ℝ)).trace =
        nuclearNorm (diagonal (![1, 0] : Fin 2 → ℝ)) ∧
      (diagonal (![1, -1] : Fin 2 → ℝ) * diagonal (![1, 0] : Fin 2 → ℝ)).trace =
        nuclearNorm (diagonal (![1, 0] : Fin 2 → ℝ)) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ diagonal (![1, -1] : Fin 2 → ℝ) := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Set.Icc (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
    rw [mem_Icc_neg_one_one_iff_isSymm_l2_opNorm_le_one]
    exact ⟨isSymm_one, l2_opNorm_one_le⟩
  have h2 := diagSign_mem_Icc_and_trace_mul_eq_fin_two.1
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [nuclearNorm_rankOne_fin_two, Matrix.one_mul, trace_diagonal, Fin.sum_univ_two]; norm_num
  · rw [nuclearNorm_rankOne_fin_two, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two]
    norm_num
  · intro heq
    have h11 := congrFun (congrFun heq 1) 1
    norm_num [one_apply, diagonal] at h11

/-- **Symmetry-sharpness witness for `Set.Icc (-1) 1`**: the skew-symmetric orthogonal rotation
`[[0, 1], [-1, 0]]` on `Fin 2` satisfies `‖R‖ ≤ 1` yet does not belong to `Set.Icc (-1) 1`. -/
theorem skewOrthogonal_not_mem_Icc_fin_two :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    ‖R‖ ≤ 1 ∧ R ∉ Set.Icc (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  intro R
  have hR_orth : Rᵀ * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Function.swap, Matrix.mul_apply]
  have hnorm : ‖R‖ ≤ 1 := by
    rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
      conjTranspose_eq_transpose_of_trivial, hR_orth, sub_self]
    exact PosSemidef.zero
  refine ⟨hnorm, fun hmem ↦ ?_⟩
  have hsym := (mem_Icc_neg_one_one_iff_isSymm_l2_opNorm_le_one.mp hmem).1
  have h01 := congrFun (congrFun hsym.eq 0) 1
  norm_num [R, transpose_apply] at h01

/-- The swap block matrix `fromBlocks 0 1 1 0` on `Fin 1 ⊕ Fin 1` has nuclear norm `2`. -/
theorem nuclearNorm_fromBlocks_swap_fin_one :
    nuclearNorm (fromBlocks 0 1 1 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 2 := by
  let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 0 1 1 0
  have hM : Mᵀ * M = 1 := by
    simp [M, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_one]
  calc nuclearNorm M = nuclearNorm (M * 1) := by rw [Matrix.mul_one]
    _ = nuclearNorm (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :=
      nuclearNorm_mul_left_of_transpose_mul_self hM 1
    _ = 2 := by rw [nuclearNorm_one]; norm_num

/-- **Strict block-pinching witness**: `fromBlocks 0 1 1 0` on `Fin 1 ⊕ Fin 1` satisfies
`nuclearNorm 0 + nuclearNorm 0 < nuclearNorm (fromBlocks 0 1 1 0)`. -/
theorem strict_pinching_fromBlocks_fin_one :
    nuclearNorm (0 : Matrix (Fin 1) (Fin 1) ℝ) + nuclearNorm (0 : Matrix (Fin 1) (Fin 1) ℝ) <
      nuclearNorm (fromBlocks 0 1 1 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  rw [nuclearNorm_fromBlocks_swap_fin_one, nuclearNorm_zero, add_zero]
  norm_num

end FinTwoWitnesses

end Matrix

end
