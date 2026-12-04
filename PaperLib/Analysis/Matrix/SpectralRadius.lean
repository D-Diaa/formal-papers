module

public import PaperLib.Dynamics.IteratedFunctionSystem.SelfAffine.Basic
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Spectral Radius, Expanding Matrix Criterion, and Lind's Adapted Norm

Spectral-radius bounds in terms of characteristic-polynomial roots, geometric operator-norm and
Euclidean vector-norm decay, the spectral characterization of expanding real and rational matrices,
and Lind's adapted norm with norm-equivalence and strict contraction estimates:

1. **Spectrum and characteristic-polynomial roots (`Matrix`)**: re-exports
   `Matrix.mem_spectrum_iff_isRoot_charpoly` from `Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs`,
   establishes nonvanishing of characteristic roots for invertible matrices, proves the upper bound
   `Matrix.realSpectralRadius_lt_of_forall_isRoot_lt` and lower bound
   `Matrix.norm_le_realSpectralRadius_of_isRoot` (giving the equivalence
   `Matrix.realSpectralRadius_lt_iff_forall_isRoot_lt`), and identifies the complex characteristic
   roots of $A^{-1}$ as the reciprocals $\eta^{-1}$ of the characteristic roots $\eta$ of $A$.
2. **Geometric power decay (`Matrix`)**: bridges `Matrix.linftyOpNorm` with `Dynamics.matrixToCLM`
   and combines Gelfand's theorem (`Matrix.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt`) with
   spectral-radius root bounds to derive `Matrix.exists_opNorm_pow_le_of_forall_isRoot_lt` and its
   Euclidean `PiLp 2` counterpart `Matrix.exists_euclidean_pow_le_of_forall_isRoot_lt`.
3. **Expanding matrices (`Dynamics`)**: characterizes `Dynamics.IsExpandingMatrix A` by
   `IsUnit A.det` and $|\eta| > 1$ for every complex root $\eta$ of the characteristic polynomial of
   $A$ (`Dynamics.isExpandingMatrix_iff_forall_isRoot_one_lt`,
   `Dynamics.isExpandingMatrix_of_eigenvalues`), together with the rational-matrix specialization
   `Dynamics.isExpandingMatrix_map_rat_iff`.
4. **Lind's adapted norm (`Dynamics`)**: defines `Dynamics.lindNorm` as
   $\|x\|_{A, \rho} = \sum_{k=0}^\infty \rho^k \|(A^{-1})^k x\|_2$, proves summability,
   nonnegativity, positive definiteness, homogeneity, subadditivity, equivalence with both the
   supremum and Euclidean norms on $\mathbb{R}^n$, and the contraction inequality
   $\|A^{-1} x\|_{A, \rho} \le \rho^{-1} \|x\|_{A, \rho}$.
5. **Non-scalar witnesses (`Dynamics`)**: positive upper-triangular shear witnesses
   `Dynamics.shearExpandingMatrix` (both the standard shear at parameter `1` and the large-shear
   witness at parameter `4` whose inverse exceeds unit operator norm) and rational specialization
   `Dynamics.shearExpandingRatMatrix`, plus the invertible non-expanding diagonal witness
   `Dynamics.nonExpandingDiagMatrix`.

## Main declarations

* `Matrix.ne_zero_of_isRoot_charpoly`, `Matrix.isUnit_det_of_forall_isRoot_ne_zero`,
  `Matrix.realSpectralRadius_lt_of_forall_isRoot_lt`, `Matrix.norm_le_realSpectralRadius_of_isRoot`,
  `Matrix.realSpectralRadius_lt_iff_forall_isRoot_lt`, `Matrix.isRoot_charpoly_inv_iff`,
  `Matrix.isRoot_charpoly_inv_ofReal_iff`, `Matrix.isRoot_charpoly_inv_ofReal_iff_exists`.
* `Matrix.linftyOpNorm_eq_opNorm_matrixToCLM`,
  `Matrix.exists_linftyOpNorm_pow_le_of_realSpectralRadius_lt`,
  `Matrix.exists_opNorm_pow_le_of_realSpectralRadius_lt`,
  `Matrix.exists_opNorm_pow_le_of_forall_isRoot_lt`, `Matrix.norm_le_norm_toLp_two`,
  `Matrix.norm_toLp_two_le_sqrt_card_mul_norm`,
  `Matrix.exists_euclidean_pow_le_of_realSpectralRadius_lt`,
  `Matrix.exists_euclidean_pow_le_of_forall_isRoot_lt`.
* `Dynamics.IsExpandingMatrix.realSpectralRadius_inv_lt_one`,
  `Dynamics.IsExpandingMatrix.one_lt_norm_of_isRoot`, `Dynamics.isExpandingMatrix_of_eigenvalues`,
  `Dynamics.isExpandingMatrix_iff_forall_isRoot_one_lt`,
  `Dynamics.isExpandingMatrix_map_rat_of_eigenvalues`, `Dynamics.isExpandingMatrix_map_rat_iff`.
* `Dynamics.lindNorm`, `Dynamics.lindNorm_def`, `Dynamics.lindNorm_zero`, `Dynamics.lindNorm_neg`,
  `Dynamics.lindNorm_smul`, `Dynamics.lindNorm_nonneg`, `Dynamics.summable_lindNorm`,
  `Dynamics.norm_toLp_le_lindNorm`, `Dynamics.norm_le_lindNorm`, `Dynamics.lindNorm_eq_zero_iff`,
  `Dynamics.lindNorm_add_le`, `Dynamics.exists_lindNorm_equiv`,
  `Dynamics.exists_lindNorm_equiv_euclidean`, `Dynamics.lindNorm_eq_norm_toLp_add_mul`,
  `Dynamics.lindNorm_inv_mulVec_le`.
* `Dynamics.shearExpandingMatrix`, `Dynamics.shearExpandingMatrix_def`,
  `Dynamics.shearExpandingMatrix_apply`, `Dynamics.isExpandingMatrix_shearExpandingMatrix`,
  `Dynamics.exists_lindNorm_params_shearExpandingMatrix`,
  `Dynamics.shearExpandingMatrix_ne_scalar`, `Dynamics.one_lt_opNorm_matrixInvCLM_shear_four`,
  `Dynamics.shearExpandingRatMatrix`, `Dynamics.shearExpandingRatMatrix_def`,
  `Dynamics.shearExpandingRatMatrix_apply`, `Dynamics.isExpandingMatrix_shearExpandingRatMatrix`,
  `Dynamics.nonExpandingDiagMatrix`, `Dynamics.nonExpandingDiagMatrix_def`,
  `Dynamics.nonExpandingDiagMatrix_apply`, `Dynamics.isUnit_det_nonExpandingDiagMatrix`,
  `Dynamics.not_isExpandingMatrix_nonExpandingDiagMatrix`.
-/

@[expose] public section

open Filter Finset Polynomial
open scoped NNReal ENNReal Matrix Matrix.Norms.Operator Topology

/-! ### 1. Spectrum, characteristic-polynomial roots, and real spectral radius -/

namespace Matrix

section CharpolyRoots

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `B : Matrix n n K` over a field has invertible determinant, then every root of its
characteristic polynomial is nonzero. -/
theorem ne_zero_of_isRoot_charpoly {K : Type*} [Field K] {B : Matrix n n K} (hB : IsUnit B.det)
    {μ : K} (hμ : Polynomial.IsRoot B.charpoly μ) : μ ≠ 0 := by
  intro h0
  subst h0
  rw [Polynomial.IsRoot.def, eval_charpoly, scalar_apply, diagonal_zero, zero_sub, det_neg] at hμ
  have hdet0 : B.det = 0 := by
    have hpow : ((-1 : K) ^ Fintype.card n) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (mul_eq_zero.mp hμ).resolve_left hpow
  exact hB.ne_zero hdet0

/-- If every complex root of `(A.map Complex.ofRealHom).charpoly` is nonzero, then `A.det` is a
unit in `ℝ`. -/
theorem isUnit_det_of_forall_isRoot_ne_zero {A : Matrix n n ℝ}
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → η ≠ 0) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  apply hroots 0 _ rfl
  rw [Polynomial.IsRoot.def, eval_charpoly, scalar_apply, diagonal_zero, zero_sub, det_neg]
  have hmap : (A.map Complex.ofRealHom).det = 0 := by
    change (Complex.ofRealHom.mapMatrix A).det = 0
    rw [← RingHom.map_det, hdet, map_zero]
  rw [hmap, mul_zero]

/-- If `0 < R` and every complex root `μ` of `(M.map Complex.ofRealHom).charpoly` satisfies
`‖μ‖ < R`, then `M.realSpectralRadius < R`. -/
theorem realSpectralRadius_lt_of_forall_isRoot_lt (M : Matrix n n ℝ) {R : ℝ} (hR : 0 < R)
    (hroots : ∀ μ : ℂ, Polynomial.IsRoot (M.map Complex.ofRealHom).charpoly μ → ‖μ‖ < R) :
    M.realSpectralRadius < R := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [realSpectralRadius_def, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
    exact hR
  · let MC : Matrix n n ℂ := M.map Complex.ofRealHom
    have hne : MC.charpoly ≠ 0 := (charpoly_monic MC).ne_zero
    have hdeg : MC.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hne, charpoly_natDegree_eq_dim]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    obtain ⟨μ₀, hμ₀⟩ := IsAlgClosed.exists_root MC.charpoly hdeg
    let S : Finset ℂ := MC.charpoly.roots.toFinset
    have hμ₀_S : μ₀ ∈ S := Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hμ₀)
    have hS_ne : S.Nonempty := ⟨μ₀, hμ₀_S⟩
    let m : ℝ := S.sup' hS_ne fun μ ↦ ‖μ‖
    have hm_nonneg : 0 ≤ m :=
      (norm_nonneg μ₀).trans (Finset.le_sup' (fun μ : ℂ ↦ ‖μ‖) hμ₀_S)
    have hm_lt : m < R :=
      (Finset.sup'_lt_iff hS_ne).mpr fun μ hμ ↦
        hroots μ (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hμ))
    have hspec_le : spectralRadius ℂ MC ≤ ENNReal.ofReal m := by
      rw [spectralRadius_eq_of_unital]
      refine iSup₂_le fun μ hμ ↦ ?_
      have hmemS : μ ∈ S :=
        Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (mem_spectrum_iff_isRoot_charpoly.mp hμ))
      have hle_m : ‖μ‖ ≤ m := Finset.le_sup' (fun z : ℂ ↦ ‖z‖) hmemS
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal hle_m
    rw [realSpectralRadius_def]
    calc (spectralRadius ℂ MC).toReal
        ≤ (ENNReal.ofReal m).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hspec_le
      _ = m := ENNReal.toReal_ofReal hm_nonneg
      _ < R := hm_lt

/-- Every complex root `μ` of `(M.map Complex.ofRealHom).charpoly` satisfies
`‖μ‖ ≤ M.realSpectralRadius`. -/
theorem norm_le_realSpectralRadius_of_isRoot {M : Matrix n n ℝ} {μ : ℂ}
    (hμ : Polynomial.IsRoot (M.map Complex.ofRealHom).charpoly μ) :
    ‖μ‖ ≤ M.realSpectralRadius := by
  have hmem : μ ∈ spectrum ℂ (M.map Complex.ofRealHom : Matrix n n ℂ) :=
    mem_spectrum_iff_isRoot_charpoly.mpr hμ
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M.realSpectralRadius := by
    rw [M.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le μ hmem le_rfl
  rw [ENNReal.coe_nnreal_eq, coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff M.realSpectralRadius_nonneg).mp hle

/-- For `R > 0`, `M.realSpectralRadius < R` holds if and only if every complex root of
`(M.map Complex.ofRealHom).charpoly` has modulus strictly less than `R`. -/
theorem realSpectralRadius_lt_iff_forall_isRoot_lt (M : Matrix n n ℝ) {R : ℝ} (hR : 0 < R) :
    M.realSpectralRadius < R ↔
      ∀ μ : ℂ, Polynomial.IsRoot (M.map Complex.ofRealHom).charpoly μ → ‖μ‖ < R :=
  ⟨fun h _ hμ ↦ (norm_le_realSpectralRadius_of_isRoot hμ).trans_lt h,
    M.realSpectralRadius_lt_of_forall_isRoot_lt hR⟩

/-- For an invertible matrix `B` over a field `K`, a scalar `μ` is a root of `B⁻¹.charpoly` if
and only if `μ ≠ 0` and `μ⁻¹` is a root of `B.charpoly`. -/
theorem isRoot_charpoly_inv_iff {K : Type*} [Field K] {B : Matrix n n K} (hB : IsUnit B.det)
    (μ : K) : Polynomial.IsRoot B⁻¹.charpoly μ ↔ μ ≠ 0 ∧ Polynomial.IsRoot B.charpoly μ⁻¹ := by
  have hmul : B * B⁻¹ = 1 := mul_nonsing_inv B hB
  have hdet_inv : IsUnit B⁻¹.det := by
    refine IsUnit.of_mul_eq_one B.det ?_
    rw [mul_comm, ← det_mul, hmul, det_one]
  have hfactor : ∀ z : K, z ≠ 0 →
      scalar n z - B⁻¹ = ((-z) • B⁻¹) * (scalar n z⁻¹ - B) := fun z hz ↦ by
    calc scalar n z - B⁻¹
        = z • (1 : Matrix n n K) - (z * z⁻¹) • B⁻¹ := by
          rw [scalar_apply, ← smul_one_eq_diagonal, mul_inv_cancel₀ hz, one_smul]
      _ = (-z) • (z⁻¹ • B⁻¹) - (-z) • (1 : Matrix n n K) := by
          rw [smul_smul, neg_mul, neg_smul, neg_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm]
      _ = (-z) • (B⁻¹ * scalar n z⁻¹) - (-z) • (B⁻¹ * B) := by
          rw [scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one,
            nonsing_inv_mul B hB]
      _ = ((-z) • B⁻¹) * (scalar n z⁻¹ - B) := by
          rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul]
  constructor
  · intro hμ
    have hμ0 : μ ≠ 0 := ne_zero_of_isRoot_charpoly hdet_inv hμ
    refine ⟨hμ0, ?_⟩
    rw [Polynomial.IsRoot.def, eval_charpoly] at hμ ⊢
    rw [hfactor μ hμ0, det_mul, det_smul] at hμ
    have hunit : ((-μ) ^ Fintype.card n * B⁻¹.det) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hμ0)) hdet_inv.ne_zero
    exact (mul_eq_zero.mp hμ).resolve_left hunit
  · rintro ⟨hμ0, hinv⟩
    rw [Polynomial.IsRoot.def, eval_charpoly] at hinv ⊢
    rw [hfactor μ hμ0, det_mul, hinv, mul_zero]

/-- For an invertible real matrix `A`, a complex scalar `μ` is a root of
`(A⁻¹.map Complex.ofRealHom).charpoly` if and only if `μ ≠ 0` and `μ⁻¹` is a root of
`(A.map Complex.ofRealHom).charpoly`. -/
theorem isRoot_charpoly_inv_ofReal_iff {A : Matrix n n ℝ} (hA : IsUnit A.det) (μ : ℂ) :
    Polynomial.IsRoot (A⁻¹.map Complex.ofRealHom).charpoly μ ↔
      μ ≠ 0 ∧ Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly μ⁻¹ := by
  have hmap_inv : A⁻¹.map Complex.ofRealHom = (A.map Complex.ofRealHom)⁻¹ := by
    refine (inv_eq_right_inv ?_).symm
    change Complex.ofRealHom.mapMatrix A * Complex.ofRealHom.mapMatrix A⁻¹ = 1
    rw [← map_mul, mul_nonsing_inv A hA, map_one]
  have hdetC : IsUnit (A.map Complex.ofRealHom).det := by
    change IsUnit (Complex.ofRealHom.mapMatrix A).det
    rw [← RingHom.map_det]
    exact hA.map Complex.ofRealHom
  rw [hmap_inv]
  exact isRoot_charpoly_inv_iff hdetC μ

/-- For an invertible real matrix `A`, the complex roots of `(A⁻¹.map Complex.ofRealHom).charpoly`
are precisely the reciprocals `η⁻¹` of the complex roots `η` of
`(A.map Complex.ofRealHom).charpoly`. -/
theorem isRoot_charpoly_inv_ofReal_iff_exists {A : Matrix n n ℝ} (hA : IsUnit A.det) (μ : ℂ) :
    Polynomial.IsRoot (A⁻¹.map Complex.ofRealHom).charpoly μ ↔
      ∃ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η ∧ η ≠ 0 ∧ μ = η⁻¹ := by
  rw [isRoot_charpoly_inv_ofReal_iff hA μ]
  constructor
  · rintro ⟨hμ0, hinv⟩
    exact ⟨μ⁻¹, hinv, inv_ne_zero hμ0, (inv_inv μ).symm⟩
  · rintro ⟨η, hη, hη0, rfl⟩
    exact ⟨inv_ne_zero hη0, by simpa only [inv_inv] using hη⟩

end CharpolyRoots

/-! ### 2. Geometric operator-norm and Euclidean vector-norm decay -/

section GeometricDecay

/-- The `linftyOpNorm` of a real `n × n` matrix equals the operator norm of
`Dynamics.matrixToCLM M` on `(Fin n → ℝ)`. -/
theorem linftyOpNorm_eq_opNorm_matrixToCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.linftyOpNorm = ‖Dynamics.matrixToCLM M‖ := by
  have heq : Dynamics.matrixToCLM M =
      ContinuousLinearMap.mk M.mulVecLin (Dynamics.matrixToCLM M).continuous :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  exact Matrix.linfty_opNorm_eq_opNorm M

/-- If `M : Matrix n n ℝ` has `M.realSpectralRadius < R` with `0 < R`, then there exists `C > 0`
such that `(M ^ k).linftyOpNorm ≤ C * R ^ k` for every `k : ℕ`. -/
theorem exists_linftyOpNorm_pow_le_of_realSpectralRadius_lt {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {R : ℝ} (hR : 0 < R) (hsp : M.realSpectralRadius < R) :
    ∃ C > 0, ∀ k : ℕ, (M ^ k).linftyOpNorm ≤ C * R ^ k := by
  have hspT : Mᵀ.realSpectralRadius < R := by rwa [M.realSpectralRadius_transpose]
  obtain ⟨N, _, hN⟩ := Mᵀ.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt hspT
  let C : ℝ := 1 + ∑ j ∈ Finset.range N, (M ^ j).linftyOpNorm / R ^ j
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, (M ^ j).linftyOpNorm / R ^ j :=
    Finset.sum_nonneg fun j _ ↦
      div_nonneg (M ^ j).linftyOpNorm_nonneg (pow_nonneg hR.le j)
  refine ⟨C, by dsimp only [C]; linarith, fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · have hbound : (M ^ k).linftyOpNorm ≤ R ^ k := by
      have hT := hN k hk
      rwa [← Matrix.transpose_pow, Matrix.l1OpNorm_transpose] at hT
    calc (M ^ k).linftyOpNorm
        ≤ R ^ k := hbound
      _ = 1 * R ^ k := (one_mul _).symm
      _ ≤ C * R ^ k :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (pow_nonneg hR.le k)
  · have hk_lt : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_le hk)
    have hterm_le : (M ^ k).linftyOpNorm / R ^ k ≤ C := by
      have hle_sum := Finset.single_le_sum
        (fun j _ ↦ div_nonneg (M ^ j).linftyOpNorm_nonneg (pow_nonneg hR.le j)) hk_lt
      dsimp only [C]
      linarith
    exact (div_le_iff₀ (pow_pos hR k)).mp hterm_le

/-- If `M : Matrix (Fin n) (Fin n) ℝ` satisfies `M.realSpectralRadius < R` with `0 < R`, then
there exists `C > 0` such that `‖(Dynamics.matrixToCLM M) ^ k‖ ≤ C * R ^ k` for all `k : ℕ`. -/
theorem exists_opNorm_pow_le_of_realSpectralRadius_lt {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {R : ℝ} (hR : 0 < R) (hsp : M.realSpectralRadius < R) :
    ∃ C > 0, ∀ k : ℕ, ‖(Dynamics.matrixToCLM M) ^ k‖ ≤ C * R ^ k := by
  obtain ⟨C, hC, hbound⟩ := M.exists_linftyOpNorm_pow_le_of_realSpectralRadius_lt hR hsp
  refine ⟨C, hC, fun k ↦ ?_⟩
  rw [← Dynamics.matrixToCLM_pow, ← (M ^ k).linftyOpNorm_eq_opNorm_matrixToCLM]
  exact hbound k

/-- If `0 < R` and every complex root `μ` of `(M.map Complex.ofRealHom).charpoly` satisfies
`‖μ‖ < R`, then there exists `C > 0` such that `‖(Dynamics.matrixToCLM M) ^ k‖ ≤ C * R ^ k` for
all `k : ℕ`. -/
theorem exists_opNorm_pow_le_of_forall_isRoot_lt {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {R : ℝ} (hR : 0 < R)
    (hroots : ∀ μ : ℂ, Polynomial.IsRoot (M.map Complex.ofRealHom).charpoly μ → ‖μ‖ < R) :
    ∃ C > 0, ∀ k : ℕ, ‖(Dynamics.matrixToCLM M) ^ k‖ ≤ C * R ^ k :=
  M.exists_opNorm_pow_le_of_realSpectralRadius_lt hR
    (M.realSpectralRadius_lt_of_forall_isRoot_lt hR hroots)

/-- The $\ell^\infty$ norm on `ι → ℝ` is bounded above by the Euclidean `PiLp 2` norm. -/
theorem norm_le_norm_toLp_two {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖x‖ ≤ ‖WithLp.toLp 2 x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- The Euclidean `PiLp 2` norm on `ι → ℝ` is bounded above by `√(Fintype.card ι) * ‖x‖`. -/
theorem norm_toLp_two_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ √(Fintype.card ι : ℝ) * ‖x‖ := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ i : ι, ‖(WithLp.toLp 2 x) i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
    calc ∑ i : ι, ‖(WithLp.toLp 2 x) i‖ ^ 2
        ≤ ∑ _ : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
            exact sq_le_sq' (by linarith [norm_nonneg (x i)]) hi
      _ = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc √(∑ i : ι, ‖(WithLp.toLp 2 x) i‖ ^ 2)
      ≤ √((Fintype.card ι : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(Fintype.card ι : ℝ) * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg x)]

/-- Euclidean `PiLp 2` geometric decay from `M.realSpectralRadius < R`: there exists `C > 0` such
that `‖WithLp.toLp 2 ((M ^ k) *ᵥ x)‖ ≤ C * R ^ k * ‖WithLp.toLp 2 x‖` for all `k : ℕ` and
`x : Fin n → ℝ`. -/
theorem exists_euclidean_pow_le_of_realSpectralRadius_lt {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {R : ℝ} (hR : 0 < R) (hsp : M.realSpectralRadius < R) :
    ∃ C > 0, ∀ k : ℕ, ∀ x : Fin n → ℝ,
      ‖WithLp.toLp 2 ((M ^ k) *ᵥ x)‖ ≤ C * R ^ k * ‖WithLp.toLp 2 x‖ := by
  obtain ⟨C₀, hC₀, hbound⟩ := M.exists_opNorm_pow_le_of_realSpectralRadius_lt hR hsp
  let C : ℝ := (√(n : ℝ) + 1) * C₀
  have hC : 0 < C := mul_pos (by linarith [Real.sqrt_nonneg n]) hC₀
  refine ⟨C, hC, fun k x ↦ ?_⟩
  have hclm : (M ^ k) *ᵥ x = ((Dynamics.matrixToCLM M) ^ k) x := by
    rw [← Dynamics.matrixToCLM_pow, Dynamics.matrixToCLM_apply]
  have hop : ‖(M ^ k) *ᵥ x‖ ≤ C₀ * R ^ k * ‖x‖ := by
    rw [hclm]
    exact ((Dynamics.matrixToCLM M ^ k).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg x))
  calc ‖WithLp.toLp 2 ((M ^ k) *ᵥ x)‖
      ≤ √(n : ℝ) * ‖(M ^ k) *ᵥ x‖ := by
        simpa [Fintype.card_fin] using norm_toLp_two_le_sqrt_card_mul_norm ((M ^ k) *ᵥ x)
    _ ≤ (√(n : ℝ) + 1) * ‖(M ^ k) *ᵥ x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ (√(n : ℝ) + 1) * (C₀ * R ^ k * ‖x‖) :=
        mul_le_mul_of_nonneg_left hop (by linarith [Real.sqrt_nonneg n])
    _ ≤ (√(n : ℝ) + 1) * (C₀ * R ^ k * ‖WithLp.toLp 2 x‖) := by
        gcongr
        exact norm_le_norm_toLp_two x
    _ = C * R ^ k * ‖WithLp.toLp 2 x‖ := by ring

/-- Euclidean `PiLp 2` geometric decay from complex characteristic-root bounds: if `0 < R` and
every complex root `μ` of `(M.map Complex.ofRealHom).charpoly` satisfies `‖μ‖ < R`, then there
exists `C > 0` such that `‖WithLp.toLp 2 ((M ^ k) *ᵥ x)‖ ≤ C * R ^ k * ‖WithLp.toLp 2 x‖` for
all `k : ℕ` and `x : Fin n → ℝ`. -/
theorem exists_euclidean_pow_le_of_forall_isRoot_lt {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {R : ℝ} (hR : 0 < R)
    (hroots : ∀ μ : ℂ, Polynomial.IsRoot (M.map Complex.ofRealHom).charpoly μ → ‖μ‖ < R) :
    ∃ C > 0, ∀ k : ℕ, ∀ x : Fin n → ℝ,
      ‖WithLp.toLp 2 ((M ^ k) *ᵥ x)‖ ≤ C * R ^ k * ‖WithLp.toLp 2 x‖ :=
  M.exists_euclidean_pow_le_of_realSpectralRadius_lt hR
    (M.realSpectralRadius_lt_of_forall_isRoot_lt hR hroots)

end GeometricDecay

end Matrix

/-! ### 3. Expanding matrix equivalence -/

namespace Dynamics

section ExpandingEquivalence

open Matrix

/-- If `A : Matrix (Fin n) (Fin n) ℝ` is expanding, then `A⁻¹.realSpectralRadius < 1`. -/
theorem IsExpandingMatrix.realSpectralRadius_inv_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsExpandingMatrix A) :
    A⁻¹.realSpectralRadius < 1 := by
  obtain ⟨c, hc, η, hη, hbound⟩ := hA.exists_norm_bound
  have hlim_lhs := A⁻¹.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius
  have hc_lim : Tendsto (fun k : ℕ ↦ c ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    have hexp : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hc.ne').tendsto.comp hexp
  have hlim_rhs : Tendsto (fun k : ℕ ↦ c ^ (1 / (k : ℝ)) * η⁻¹) atTop (𝓝 (1 * η⁻¹)) :=
    hc_lim.mul_const η⁻¹
  have hle_event : (fun k : ℕ ↦ ((A⁻¹ ^ k).linftyOpNorm) ^ (1 / (k : ℝ))) ≤ᶠ[atTop]
      fun k : ℕ ↦ c ^ (1 / (k : ℝ)) * η⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hnorm_le : (A⁻¹ ^ k).linftyOpNorm ≤ c * (η ^ k)⁻¹ := by
      rw [linftyOpNorm_eq_opNorm_matrixToCLM, matrixToCLM_pow, ← matrixInvCLM_def]
      exact hbound k
    have hrpow : ((A⁻¹ ^ k).linftyOpNorm) ^ (1 / (k : ℝ)) ≤
        (c * (η ^ k)⁻¹) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (A⁻¹ ^ k).linftyOpNorm_nonneg hnorm_le (one_div_nonneg.mpr hk_pos.le)
    have hη0 : 0 < η := by linarith
    have hrhs_eq : (c * (η ^ k)⁻¹) ^ (1 / (k : ℝ)) = c ^ (1 / (k : ℝ)) * η⁻¹ := by
      rw [Real.mul_rpow hc.le (inv_nonneg.mpr (pow_nonneg hη0.le k)),
        ← Real.rpow_natCast η k, ← Real.rpow_neg hη0.le, ← Real.rpow_mul hη0.le,
        neg_mul, mul_one_div_cancel hk_pos.ne', Real.rpow_neg_one]
    exact hrpow.trans_eq hrhs_eq
  have hle : A⁻¹.realSpectralRadius ≤ η⁻¹ := by
    simpa only [one_mul] using le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_event
  exact hle.trans_lt (inv_lt_one_of_one_lt₀ hη)

/-- Every complex characteristic root `η` of an expanding real matrix satisfies `1 < ‖η‖`. -/
theorem IsExpandingMatrix.one_lt_norm_of_isRoot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsExpandingMatrix A) {η : ℂ}
    (hη : Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η) : 1 < ‖η‖ := by
  have hdetC : IsUnit (A.map Complex.ofRealHom).det := by
    change IsUnit (Complex.ofRealHom.mapMatrix A).det
    rw [← RingHom.map_det]
    exact hA.isUnit_det.map Complex.ofRealHom
  have hη_ne : η ≠ 0 := ne_zero_of_isRoot_charpoly hdetC hη
  have hinv_root : Polynomial.IsRoot (A⁻¹.map Complex.ofRealHom).charpoly η⁻¹ :=
    (isRoot_charpoly_inv_ofReal_iff hA.isUnit_det η⁻¹).mpr
      ⟨inv_ne_zero hη_ne, by simpa only [inv_inv] using hη⟩
  have hnorm_inv : ‖η⁻¹‖ < 1 :=
    (norm_le_realSpectralRadius_of_isRoot hinv_root).trans_lt hA.realSpectralRadius_inv_lt_one
  rw [norm_inv, ← one_div, div_lt_one (norm_pos_iff.mpr hη_ne)] at hnorm_inv
  exact hnorm_inv

/-- If every complex root `η` of `(A.map Complex.ofRealHom).charpoly` satisfies `1 < ‖η‖`, then
`A` is expanding (`Dynamics.IsExpandingMatrix A`). -/
theorem isExpandingMatrix_of_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → 1 < ‖η‖) :
    IsExpandingMatrix A := by
  have hdet : IsUnit A.det := isUnit_det_of_forall_isRoot_ne_zero fun η hη ↦
    norm_pos_iff.mp (zero_lt_one.trans (hroots η hη))
  have hinv_roots : ∀ μ : ℂ,
      Polynomial.IsRoot (A⁻¹.map Complex.ofRealHom).charpoly μ → ‖μ‖ < 1 := by
    intro μ hμ
    obtain ⟨hμ0, hinv⟩ := (isRoot_charpoly_inv_ofReal_iff hdet μ).mp hμ
    have hgt : 1 < ‖μ⁻¹‖ := hroots μ⁻¹ hinv
    rw [norm_inv, ← one_div, one_lt_div (norm_pos_iff.mpr hμ0)] at hgt
    exact hgt
  have hsp : A⁻¹.realSpectralRadius < 1 :=
    A⁻¹.realSpectralRadius_lt_of_forall_isRoot_lt zero_lt_one hinv_roots
  let r : ℝ := (1 + A⁻¹.realSpectralRadius) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [A⁻¹.realSpectralRadius_nonneg]
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hsp_lt : A⁻¹.realSpectralRadius < r := by dsimp only [r]; linarith
  obtain ⟨c, hc, hbound⟩ := A⁻¹.exists_opNorm_pow_le_of_realSpectralRadius_lt hr_pos hsp_lt
  refine ⟨hdet, c, hc, r⁻¹, (one_lt_inv₀ hr_pos).mpr hr_lt, fun l ↦ ?_⟩
  rw [matrixInvCLM_def]
  simpa only [inv_inv, inv_pow] using hbound l

/-- **Spectral characterization of expanding matrices**: `A : Matrix (Fin n) (Fin n) ℝ` is
expanding if and only if `IsUnit A.det` and every complex root `η` of
`(A.map Complex.ofRealHom).charpoly` satisfies `1 < ‖η‖`. -/
theorem isExpandingMatrix_iff_forall_isRoot_one_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsExpandingMatrix A ↔
      IsUnit A.det ∧
        ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → 1 < ‖η‖ :=
  ⟨fun hA ↦ ⟨hA.isUnit_det, fun _ hη ↦ hA.one_lt_norm_of_isRoot hη⟩,
    fun ⟨_, hroots⟩ ↦ isExpandingMatrix_of_eigenvalues hroots⟩

private lemma map_rat_ofRealHom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    (A.map (algebraMap ℚ ℝ)).map Complex.ofRealHom = A.map (algebraMap ℚ ℂ) := by
  ext i j
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe]
  exact Complex.ofReal_ratCast (A i j)

/-- A rational matrix `A : Matrix (Fin n) (Fin n) ℚ` embeds to an expanding real matrix if every
complex root `η` of `(A.map (algebraMap ℚ ℂ)).charpoly` satisfies `1 < ‖η‖`. -/
theorem isExpandingMatrix_map_rat_of_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map (algebraMap ℚ ℂ)).charpoly η → 1 < ‖η‖) :
    IsExpandingMatrix (A.map (algebraMap ℚ ℝ)) :=
  isExpandingMatrix_of_eigenvalues fun η hη ↦ hroots η (by rwa [← map_rat_ofRealHom A])

/-- A rational matrix `A : Matrix (Fin n) (Fin n) ℚ` embeds to an expanding real matrix if and
only if `A.det ≠ 0` and every complex root `η` of `(A.map (algebraMap ℚ ℂ)).charpoly` satisfies
`1 < ‖η‖`. -/
theorem isExpandingMatrix_map_rat_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    IsExpandingMatrix (A.map (algebraMap ℚ ℝ)) ↔
      A.det ≠ 0 ∧
        ∀ η : ℂ, Polynomial.IsRoot (A.map (algebraMap ℚ ℂ)).charpoly η → 1 < ‖η‖ := by
  rw [isExpandingMatrix_iff_forall_isRoot_one_lt, map_rat_ofRealHom]
  have hdet : IsUnit (A.map (algebraMap ℚ ℝ)).det ↔ A.det ≠ 0 := by
    change IsUnit ((algebraMap ℚ ℝ).mapMatrix A).det ↔ A.det ≠ 0
    rw [← RingHom.map_det, isUnit_iff_ne_zero]
    exact Rat.cast_ne_zero
  rw [hdet]

end ExpandingEquivalence

/-! ### 4. Lind's adapted norm -/

section LindNorm

open Matrix

/-- Lind's adapted norm $\|x\|_{A, \rho} = \sum_{k=0}^\infty \rho^k \|(A^{-1})^k x\|_2$ associated
with a matrix $A \in M_n(\mathbb{R})$ and contraction scale $\rho > 1$. -/
noncomputable def lindNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑' k : ℕ, ρ ^ k * ‖WithLp.toLp 2 ((A⁻¹ ^ k) *ᵥ x)‖

/-- Definitional expansion of `Dynamics.lindNorm`. -/
theorem lindNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x : Fin n → ℝ) :
    lindNorm A ρ x = ∑' k : ℕ, ρ ^ k * ‖WithLp.toLp 2 ((A⁻¹ ^ k) *ᵥ x)‖ := rfl

/-- `Dynamics.lindNorm` vanishes at `0`. -/
@[simp]
theorem lindNorm_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    lindNorm A ρ 0 = 0 := by
  simp [lindNorm_def]

/-- `Dynamics.lindNorm` is invariant under negation. -/
@[simp]
theorem lindNorm_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x : Fin n → ℝ) :
    lindNorm A ρ (-x) = lindNorm A ρ x := by
  simp only [lindNorm_def, mulVec_neg, WithLp.toLp_neg, norm_neg]

/-- `Dynamics.lindNorm` is absolutely homogeneous. -/
@[simp]
theorem lindNorm_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ρ c : ℝ) (x : Fin n → ℝ) :
    lindNorm A ρ (c • x) = |c| * lindNorm A ρ x := by
  simp only [lindNorm_def, mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    mul_left_comm, tsum_mul_left]

/-- `Dynamics.lindNorm` is nonnegative whenever `0 ≤ ρ`. -/
theorem lindNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : Fin n → ℝ) : 0 ≤ lindNorm A ρ x :=
  tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hρ k) (norm_nonneg _)

private lemma lindNorm_summable_and_upper {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hρ : 1 < ρ)
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → ρ < ‖η‖) :
    ∃ C > 0, ∀ x : Fin n → ℝ,
      Summable (fun k : ℕ ↦ ρ ^ k * ‖WithLp.toLp 2 ((A⁻¹ ^ k) *ᵥ x)‖) ∧
        lindNorm A ρ x ≤ C * ‖WithLp.toLp 2 x‖ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hdet : IsUnit A.det := isUnit_det_of_forall_isRoot_ne_zero fun η hη ↦
    norm_pos_iff.mp (hρ_pos.trans (hroots η hη))
  have hinv_roots : ∀ μ : ℂ,
      Polynomial.IsRoot (A⁻¹.map Complex.ofRealHom).charpoly μ → ‖μ‖ < ρ⁻¹ := by
    intro μ hμ
    obtain ⟨hμ0, hinv⟩ := (isRoot_charpoly_inv_ofReal_iff hdet μ).mp hμ
    have hgt : ρ < ‖μ⁻¹‖ := hroots μ⁻¹ hinv
    have hmul : ρ * ‖μ‖ < 1 := by
      rw [norm_inv, ← one_div, lt_div_iff₀ (norm_pos_iff.mpr hμ0)] at hgt
      exact hgt
    exact ((lt_div_iff₀' hρ_pos).mpr hmul).trans_eq (one_div ρ)
  have hsp : A⁻¹.realSpectralRadius < ρ⁻¹ :=
    A⁻¹.realSpectralRadius_lt_of_forall_isRoot_lt (inv_pos.mpr hρ_pos) hinv_roots
  let R₀ : ℝ := (A⁻¹.realSpectralRadius + ρ⁻¹) / 2
  have hR₀_pos : 0 < R₀ := by
    dsimp only [R₀]
    linarith [A⁻¹.realSpectralRadius_nonneg, inv_pos.mpr hρ_pos]
  have hsp_lt : A⁻¹.realSpectralRadius < R₀ := by dsimp only [R₀]; linarith
  have hR₀_lt : R₀ < ρ⁻¹ := by dsimp only [R₀]; linarith
  obtain ⟨C₀, hC₀, hbound⟩ := A⁻¹.exists_euclidean_pow_le_of_realSpectralRadius_lt hR₀_pos hsp_lt
  let q : ℝ := ρ * R₀
  have hq0 : 0 ≤ q := mul_nonneg hρ_pos.le hR₀_pos.le
  have hq1 : q < 1 := by
    calc ρ * R₀ < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left hR₀_lt hρ_pos
      _ = 1 := mul_inv_cancel₀ hρ_pos.ne'
  let C : ℝ := C₀ * (1 - q)⁻¹
  have hC_pos : 0 < C := mul_pos hC₀ (inv_pos.mpr (sub_pos.mpr hq1))
  refine ⟨C, hC_pos, fun x ↦ ?_⟩
  have hgeom : Summable (fun k : ℕ ↦ (C₀ * ‖WithLp.toLp 2 x‖) * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (C₀ * ‖WithLp.toLp 2 x‖)
  have hle_term : ∀ k : ℕ,
      ρ ^ k * ‖WithLp.toLp 2 ((A⁻¹ ^ k) *ᵥ x)‖ ≤ (C₀ * ‖WithLp.toLp 2 x‖) * q ^ k := fun k ↦ by
    calc ρ ^ k * ‖WithLp.toLp 2 ((A⁻¹ ^ k) *ᵥ x)‖
        ≤ ρ ^ k * (C₀ * R₀ ^ k * ‖WithLp.toLp 2 x‖) :=
          mul_le_mul_of_nonneg_left (hbound k x) (pow_nonneg hρ_pos.le k)
      _ = (C₀ * ‖WithLp.toLp 2 x‖) * (ρ * R₀) ^ k := by rw [mul_pow]; ring
  have hsum : Summable (fun k : ℕ ↦ ρ ^ k * ‖WithLp.toLp 2 ((A⁻¹ ^ k) *ᵥ x)‖) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hρ_pos.le k) (norm_nonneg _))
      hle_term hgeom
  refine ⟨hsum, ?_⟩
  calc lindNorm A ρ x
      ≤ ∑' k : ℕ, (C₀ * ‖WithLp.toLp 2 x‖) * q ^ k := hsum.tsum_le_tsum hle_term hgeom
    _ = (C₀ * ‖WithLp.toLp 2 x‖) * (1 - q)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = C * ‖WithLp.toLp 2 x‖ := by ring

/-- Summability of the defining series of `Dynamics.lindNorm`. -/
theorem summable_lindNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → ρ < ‖η‖)
    (x : Fin n → ℝ) :
    Summable (fun k : ℕ ↦ ρ ^ k * ‖WithLp.toLp 2 ((A⁻¹ ^ k) *ᵥ x)‖) :=
  let ⟨_, _, h⟩ := lindNorm_summable_and_upper hρ hroots
  (h x).1

/-- The Euclidean `PiLp 2` norm of `x` is bounded above by `Dynamics.lindNorm A ρ x`. -/
theorem norm_toLp_le_lindNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → ρ < ‖η‖)
    (x : Fin n → ℝ) : ‖WithLp.toLp 2 x‖ ≤ lindNorm A ρ x := by
  have hsum := summable_lindNorm hρ hroots x
  have h0 := hsum.le_tsum 0 fun k _ ↦
    mul_nonneg (pow_nonneg (zero_lt_one.trans hρ).le k) (norm_nonneg _)
  simpa only [pow_zero, one_mul, one_mulVec, lindNorm_def] using h0

/-- The $\ell^\infty$ norm of `x` is bounded above by `Dynamics.lindNorm A ρ x`. -/
theorem norm_le_lindNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → ρ < ‖η‖)
    (x : Fin n → ℝ) : ‖x‖ ≤ lindNorm A ρ x :=
  (norm_le_norm_toLp_two x).trans (norm_toLp_le_lindNorm hρ hroots x)

/-- Positive definiteness of `Dynamics.lindNorm`: `lindNorm A ρ x = 0 ↔ x = 0`. -/
theorem lindNorm_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → ρ < ‖η‖)
    (x : Fin n → ℝ) : lindNorm A ρ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ hx ▸ lindNorm_zero A ρ⟩
  have hnorm : ‖x‖ = 0 := le_antisymm (h ▸ norm_le_lindNorm hρ hroots x) (norm_nonneg x)
  exact norm_eq_zero.mp hnorm

/-- Triangle inequality `lindNorm A ρ (x + y) ≤ lindNorm A ρ x + lindNorm A ρ y`. -/
theorem lindNorm_add_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → ρ < ‖η‖)
    (x y : Fin n → ℝ) : lindNorm A ρ (x + y) ≤ lindNorm A ρ x + lindNorm A ρ y := by
  have hx := summable_lindNorm hρ hroots x
  have hy := summable_lindNorm hρ hroots y
  have hxy := summable_lindNorm hρ hroots (x + y)
  have hterm : ∀ k : ℕ,
      ρ ^ k * ‖WithLp.toLp 2 ((A⁻¹ ^ k) *ᵥ (x + y))‖ ≤
        ρ ^ k * ‖WithLp.toLp 2 ((A⁻¹ ^ k) *ᵥ x)‖ +
          ρ ^ k * ‖WithLp.toLp 2 ((A⁻¹ ^ k) *ᵥ y)‖ := fun k ↦ by
    rw [mulVec_add, WithLp.toLp_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (zero_lt_one.trans hρ).le k)
  rw [lindNorm_def, lindNorm_def, lindNorm_def, ← hx.tsum_add hy]
  exact hxy.tsum_le_tsum hterm (hx.add hy)

/-- Norm equivalence between `Dynamics.lindNorm A ρ` and the Euclidean `PiLp 2` norm on
`Fin n → ℝ`. -/
theorem exists_lindNorm_equiv_euclidean {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → ρ < ‖η‖) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : Fin n → ℝ,
      c₁ * ‖WithLp.toLp 2 x‖ ≤ lindNorm A ρ x ∧ lindNorm A ρ x ≤ c₂ * ‖WithLp.toLp 2 x‖ := by
  obtain ⟨c₂, hc₂, hbound⟩ := lindNorm_summable_and_upper hρ hroots
  refine ⟨1, zero_lt_one, c₂, hc₂, fun x ↦ ⟨?_, (hbound x).2⟩⟩
  simpa only [one_mul] using norm_toLp_le_lindNorm hρ hroots x

/-- Norm equivalence between `Dynamics.lindNorm A ρ` and the standard $\ell^\infty$ norm on
`Fin n → ℝ`. -/
theorem exists_lindNorm_equiv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → ρ < ‖η‖) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : Fin n → ℝ,
      c₁ * ‖x‖ ≤ lindNorm A ρ x ∧ lindNorm A ρ x ≤ c₂ * ‖x‖ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, heq⟩ := exists_lindNorm_equiv_euclidean hρ hroots
  let c₂' : ℝ := c₂ * (√(n : ℝ) + 1)
  have hc₂' : 0 < c₂' := mul_pos hc₂ (by linarith [Real.sqrt_nonneg n])
  refine ⟨c₁, hc₁, c₂', hc₂', fun x ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (norm_le_norm_toLp_two x) hc₁.le).trans (heq x).1
  · have hnorm2 : ‖WithLp.toLp 2 x‖ ≤ (√(n : ℝ) + 1) * ‖x‖ := by
      have hcard := norm_toLp_two_le_sqrt_card_mul_norm x
      rw [Fintype.card_fin] at hcard
      exact hcard.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
    exact (heq x).2.trans
      ((mul_le_mul_of_nonneg_left hnorm2 hc₂.le).trans_eq (by ring))

/-- Telescoping recurrence `lindNorm A ρ x = ‖WithLp.toLp 2 x‖ + ρ * lindNorm A ρ (A⁻¹ *ᵥ x)`. -/
theorem lindNorm_eq_norm_toLp_add_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → ρ < ‖η‖)
    (x : Fin n → ℝ) :
    lindNorm A ρ x = ‖WithLp.toLp 2 x‖ + ρ * lindNorm A ρ (A⁻¹ *ᵥ x) := by
  have hsum := summable_lindNorm hρ hroots x
  rw [lindNorm_def, hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, one_mulVec]
  congr 1
  rw [lindNorm_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [_root_.pow_succ', mulVec_mulVec, ← _root_.pow_succ, mul_assoc]

/-- Strict contraction of `A⁻¹` in `Dynamics.lindNorm`: `lindNorm A ρ (A⁻¹ *ᵥ x) ≤ ρ⁻¹ *
lindNorm A ρ x`, with contraction factor `0 ≤ ρ⁻¹ < 1`. -/
theorem lindNorm_inv_mulVec_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hroots : ∀ η : ℂ, Polynomial.IsRoot (A.map Complex.ofRealHom).charpoly η → ρ < ‖η‖)
    (x : Fin n → ℝ) :
    lindNorm A ρ (A⁻¹ *ᵥ x) ≤ ρ⁻¹ * lindNorm A ρ x := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hrec := lindNorm_eq_norm_toLp_add_mul hρ hroots x
  have hmul : ρ * lindNorm A ρ (A⁻¹ *ᵥ x) ≤ lindNorm A ρ x := by
    linarith [norm_nonneg (WithLp.toLp 2 x)]
  exact (le_inv_mul_iff₀ hρ_pos).mpr hmul

end LindNorm

/-! ### 5. Non-scalar positive and negative witnesses -/

section Witnesses

open Matrix

/-- Upper-triangular $2 \times 2$ shear matrix $\begin{pmatrix} 2 & c \\ 0 & 5/3 \end{pmatrix}$. -/
noncomputable def shearExpandingMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else c) else (if j = 0 then 0 else (5 / 3 : ℝ))

/-- Definitional formula for `Dynamics.shearExpandingMatrix`. -/
theorem shearExpandingMatrix_def (c : ℝ) : shearExpandingMatrix c =
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else c) else (if j = 0 then 0 else (5 / 3 : ℝ)) := rfl

/-- Entrywise evaluation of `Dynamics.shearExpandingMatrix`. -/
@[simp, grind =]
theorem shearExpandingMatrix_apply (c : ℝ) (i j : Fin 2) :
    shearExpandingMatrix c i j =
      if i = 0 then (if j = 0 then 2 else c) else (if j = 0 then 0 else (5 / 3 : ℝ)) := rfl

private lemma charpoly_shearExpandingMatrix (c : ℝ) :
    ((shearExpandingMatrix c).map Complex.ofRealHom).charpoly =
      (Polynomial.X - Polynomial.C (2 : ℂ)) *
        (Polynomial.X - Polynomial.C ((5 / 3 : ℝ) : ℂ)) := by
  have htri : ((shearExpandingMatrix c).map Complex.ofRealHom).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [shearExpandingMatrix_apply]
  rw [Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_two]
  simp [shearExpandingMatrix_apply]

/-- For every shear `c : ℝ` (including `c = 1` and `c = 4`), `Dynamics.shearExpandingMatrix c` is
expanding. -/
theorem isExpandingMatrix_shearExpandingMatrix (c : ℝ) :
    IsExpandingMatrix (shearExpandingMatrix c) := by
  refine isExpandingMatrix_of_eigenvalues fun η hη ↦ ?_
  rw [charpoly_shearExpandingMatrix c, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hη
  rcases hη with rfl | rfl
  · norm_num
  · rw [Complex.norm_real]
    norm_num

/-- For every shear `c : ℝ`, `ρ = 3 / 2 > 1` strictly bounds from below the moduli of all complex
eigenvalues of `Dynamics.shearExpandingMatrix c`, supplying valid `Dynamics.lindNorm` parameters. -/
theorem exists_lindNorm_params_shearExpandingMatrix (c : ℝ) :
    ∃ ρ : ℝ, 1 < ρ ∧
      ∀ η : ℂ, Polynomial.IsRoot ((shearExpandingMatrix c).map Complex.ofRealHom).charpoly η →
        ρ < ‖η‖ := by
  refine ⟨3 / 2, by norm_num, fun η hη ↦ ?_⟩
  rw [charpoly_shearExpandingMatrix c, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hη
  rcases hη with rfl | rfl
  · norm_num
  · rw [Complex.norm_real]
    norm_num

/-- Whenever `c ≠ 0`, `Dynamics.shearExpandingMatrix c` is not a scalar multiple of the identity
matrix. -/
theorem shearExpandingMatrix_ne_scalar {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    shearExpandingMatrix c ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  rw [shearExpandingMatrix_apply, Matrix.smul_apply, Matrix.one_apply_ne Fin.zero_ne_one,
    smul_zero] at h01
  exact hc h01

/-- For shear `c = 4`, the inverse `(shearExpandingMatrix 4)⁻¹` has operator norm strictly greater
than `1` on `(Fin 2 → ℝ)`, whereas `lindNorm (shearExpandingMatrix 4) (3 / 2)` contracts by
`(3 / 2)⁻¹ < 1`. -/
theorem one_lt_opNorm_matrixInvCLM_shear_four :
    1 < ‖matrixInvCLM (shearExpandingMatrix 4)‖ := by
  let A := shearExpandingMatrix 4
  have hA : IsExpandingMatrix A := isExpandingMatrix_shearExpandingMatrix 4
  let x : Fin 2 → ℝ := ![0, 1]
  have hx_le : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    fin_cases i <;> simp [x]
  have hmul : A *ᵥ ![-(6 / 5 : ℝ), (3 / 5 : ℝ)] = x := by
    ext i
    fin_cases i
    · simp [A, x, mulVec, dotProduct, Fin.sum_univ_two, shearExpandingMatrix_apply]; norm_num
    · simp [A, x, mulVec, dotProduct, Fin.sum_univ_two, shearExpandingMatrix_apply]
  have hinvx : matrixInvCLM A x = ![-(6 / 5 : ℝ), (3 / 5 : ℝ)] := by
    rw [matrixInvCLM_apply, ← hmul, mulVec_mulVec, nonsing_inv_mul A hA.isUnit_det, one_mulVec]
  have hle : ‖matrixInvCLM A x‖ ≤ ‖matrixInvCLM A‖ :=
    ((matrixInvCLM A).le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx_le)
  rw [hinvx] at hle
  have h65 : (6 / 5 : ℝ) ≤ ‖(![-(6 / 5 : ℝ), (3 / 5 : ℝ)] : Fin 2 → ℝ)‖ := by
    have h0 := norm_le_pi_norm (![-(6 / 5 : ℝ), (3 / 5 : ℝ)] : Fin 2 → ℝ) 0
    simpa [Real.norm_eq_abs] using h0
  linarith

/-- Rational upper-triangular shear witness $\begin{pmatrix} 2 & 1 \\ 0 & 5/3 \end{pmatrix}$ over
`ℚ`. -/
def shearExpandingRatMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else (5 / 3 : ℚ))

/-- Definitional formula for `Dynamics.shearExpandingRatMatrix`. -/
theorem shearExpandingRatMatrix_def : shearExpandingRatMatrix =
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else (5 / 3 : ℚ)) := rfl

/-- Entrywise evaluation of `Dynamics.shearExpandingRatMatrix`. -/
@[simp, grind =]
theorem shearExpandingRatMatrix_apply (i j : Fin 2) :
    shearExpandingRatMatrix i j =
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else (5 / 3 : ℚ)) := rfl

/-- The rational shear matrix `Dynamics.shearExpandingRatMatrix` embeds into an expanding real
matrix. -/
theorem isExpandingMatrix_shearExpandingRatMatrix :
    IsExpandingMatrix (shearExpandingRatMatrix.map (algebraMap ℚ ℝ)) := by
  refine isExpandingMatrix_map_rat_of_eigenvalues fun η hη ↦ ?_
  have htri : (shearExpandingRatMatrix.map (algebraMap ℚ ℂ)).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [shearExpandingRatMatrix_apply]
  rw [Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_two, Polynomial.IsRoot.def,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hη
  rcases hη with rfl | rfl
  · simp [shearExpandingRatMatrix_apply]
  · simp only [Matrix.map_apply, shearExpandingRatMatrix_apply, Fin.isValue,
      Fin.zero_ne_one.symm, eq_ratCast]
    norm_num

/-- Invertible $2 \times 2$ diagonal matrix $\begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ with an
eigenvalue of modulus `1`. -/
def nonExpandingDiagMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 0 else 1)

/-- Definitional formula for `Dynamics.nonExpandingDiagMatrix`. -/
theorem nonExpandingDiagMatrix_def : nonExpandingDiagMatrix =
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 0 else 1) := rfl

/-- Entrywise evaluation of `Dynamics.nonExpandingDiagMatrix`. -/
@[simp, grind =]
theorem nonExpandingDiagMatrix_apply (i j : Fin 2) :
    nonExpandingDiagMatrix i j =
      if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 0 else 1) := rfl

/-- `Dynamics.nonExpandingDiagMatrix` has invertible determinant `2`. -/
theorem isUnit_det_nonExpandingDiagMatrix : IsUnit nonExpandingDiagMatrix.det := by
  rw [Matrix.det_fin_two]
  simp only [nonExpandingDiagMatrix_apply, Fin.isValue, ↓reduceIte, Fin.zero_ne_one.symm]
  norm_num

/-- Negative witness: `Dynamics.nonExpandingDiagMatrix` is invertible yet not expanding because
`1` is a complex root of its characteristic polynomial. -/
theorem not_isExpandingMatrix_nonExpandingDiagMatrix :
    ¬ IsExpandingMatrix nonExpandingDiagMatrix := by
  intro h
  have htri : (nonExpandingDiagMatrix.map Complex.ofRealHom).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [nonExpandingDiagMatrix_apply]
  have hroot : Polynomial.IsRoot (nonExpandingDiagMatrix.map Complex.ofRealHom).charpoly 1 := by
    rw [Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_two, Polynomial.IsRoot.def,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp [nonExpandingDiagMatrix_apply]
  have hgt := h.one_lt_norm_of_isRoot hroot
  norm_num at hgt

end Witnesses

end Dynamics
