module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceLocalLaw

import Mathlib.Probability.Independence.Basic
import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.Weyl
import PaperLib.Probability.RandomMatrixUniversality.BBP.RademacherNetBound

/-!
# Coarse Spectral-Norm Bound for Sample Covariance Matrices

This module proves, under standard Lean axioms, a coarse high-probability spectral-norm upper
bound `P(λ_max(X Xᴴ) > marchenkoPasturUpperEdge γMax + δ) ≤ n⁻ᴰ` for arbitrary `δ > 0` and
`D > 0` on any `IsSampleCovarianceDataEnsemble P pDim X μ` with aspect ratio
`pDim n / n ∈ [γMin, γMax]` (`0 < γMin ≤ γMax`).

The proof combines:
1. Entry truncation (`P(λ_0(X Xᴴ) > n³) ≤ n⁻ᴰ` via high rescaled moments).
2. Sub-Gaussian Rademacher operator-norm concentration (`RademacherNetBound.lean`).
3. Compact-interval spectral localization on `(marchenkoPasturUpperEdge γMax + δ, M_max]` via
   an `η`-net and `product_entry_local_marchenko_pastur_law`.
4. Dyadic block-padding (`k = 2 ^ m`, `m < 3 n`): embedding `k⁻¹/² X` into the top-left `p × n`
   corner of an independent `(k p) × (k n)` matrix `Z` completed with Rademacher entries
   `± (k n)⁻¹/²` preserves `p / n ∈ [γMin, γMax]` and rescaled moments while localizing
   `λ_max(Z Zᴴ)` into `(marchenkoPasturUpperEdge γMax + δ, M_max]`.

## Main declarations

* `PaperLib.Matrix.trace_sampleCovResolvent_eq_sum`,
  `PaperLib.Matrix.im_trace_sampleCovResolvent_eq`,
  `PaperLib.Matrix.card_eigenvalues_Icc_le_two_mul_im_trace`,
  `PaperLib.Matrix.inv_two_mul_im_le_im_trace_of_abs_eigenvalues₀_le`,
  `PaperLib.Matrix.eigenvalues₀_zero_le_sum_norm_sq`: spectral trace and counting identities.
* `PaperLib.ProbabilityTheory.sampleCovariance_coarse_spectralNorm_bound`:
  `P(λ_max(X Xᴴ) > marchenkoPasturUpperEdge γMax + δ) ≤ n⁻ᴰ` for arbitrary `δ > 0`.

## References

* Z. D. Bai and Jack W. Silverstein, *No eigenvalues outside the support of the limiting spectral
  distribution of large-dimensional sample covariance matrices*, The Annals of Probability (1998),
  `doi:10.1214/aop/1022855421`.
* Zhidong Bai and Jack W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*,
  Springer New York, 2010, `doi:10.1007/978-1-4419-0661-8`.
* Ohad N. Feldheim and Sasha Sodin, *A Universality Result for the Smallest Eigenvalues of Certain
  Sample Covariance Matrices*, Geometric and Functional Analysis (2010),
  `doi:10.1007/s00039-010-0055-x`.
* Natesh S. Pillai and Jun Yin, *Universality of covariance matrices*, The Annals of Applied
  Probability (2014), `doi:10.1214/13-aap939`.
* Roman Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  `doi:10.1017/9781108231596`.
-/

public section
noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace PaperLib.Matrix

open _root_.Matrix

section SpectralTrace

variable {p n : ℕ}

/-- Spectral trace identity for `sampleCovResolvent X w`:
`Tr((X Xᴴ - w I)⁻¹) = ∑ k : Fin p, (λ_k - w)⁻¹` for `w.im ≠ 0`. -/
theorem trace_sampleCovResolvent_eq_sum (X : Matrix (Fin p) (Fin n) ℂ) {w : ℂ} (hw : w.im ≠ 0) :
    (sampleCovResolvent X w).trace =
      ∑ k : Fin p,
        (((_root_.Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k : ℂ) - w)⁻¹ := by
  set hH := _root_.Matrix.isHermitian_mul_conjTranspose_self X
  set U : Matrix (Fin p) (Fin p) ℂ := (hH.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ)
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : X * Xᴴ = U * _root_.Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, _root_.Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hsub : X * Xᴴ - w • 1 =
      U * _root_.Matrix.diagonal (fun k : Fin p ↦ (hH.eigenvalues k : ℂ) - w) * Uᴴ := by
    have hw1 : w • (1 : Matrix (Fin p) (Fin p) ℂ) =
        U * _root_.Matrix.diagonal (fun _ : Fin p ↦ w) * Uᴴ := by
      have hdw : _root_.Matrix.diagonal (fun _ : Fin p ↦ w) =
          w • (1 : Matrix (Fin p) (Fin p) ℂ) := by
        ext i j; simp [_root_.Matrix.diagonal, _root_.Matrix.one_apply]
      rw [hdw, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul, _root_.Matrix.mul_one, hU_mul]
    conv_lhs => rw [hspec, hw1]
    rw [← _root_.Matrix.sub_mul, ← _root_.Matrix.mul_sub, ← _root_.Matrix.diagonal_sub]; rfl
  have hne : ∀ k : Fin p, (hH.eigenvalues k : ℂ) - w ≠ 0 := fun k h0 ↦
    hw (by simpa using congr_arg Complex.im h0)
  have hdiag_inv : (X * Xᴴ - w • 1) *
      (U * _root_.Matrix.diagonal (fun k : Fin p ↦ ((hH.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ) =
        1 := by
    rw [hsub]
    calc (U * _root_.Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ) - w) * Uᴴ) *
          (U * _root_.Matrix.diagonal (fun k ↦ ((hH.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ)
        = U * (_root_.Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ) - w) *
            ((Uᴴ * U) *
              _root_.Matrix.diagonal (fun k ↦ ((hH.eigenvalues k : ℂ) - w)⁻¹))) * Uᴴ := by
            simp only [_root_.Matrix.mul_assoc]
      _ = U * _root_.Matrix.diagonal (fun _ : Fin p ↦ (1 : ℂ)) * Uᴴ := by
            rw [hU_mul', _root_.Matrix.one_mul, _root_.Matrix.diagonal_mul_diagonal]
            congr 2
            exact congrArg _root_.Matrix.diagonal (funext fun k ↦ mul_inv_cancel₀ (hne k))
      _ = 1 := by rw [_root_.Matrix.diagonal_one, _root_.Matrix.mul_one, hU_mul]
  have hinv : sampleCovResolvent X w =
      U * _root_.Matrix.diagonal (fun k : Fin p ↦ ((hH.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ := by
    rw [sampleCovResolvent_def]; exact _root_.Matrix.inv_eq_right_inv hdiag_inv
  rw [hinv, _root_.Matrix.trace_mul_cycle, hU_mul', _root_.Matrix.one_mul,
    _root_.Matrix.trace_diagonal]

/-- Imaginary-part spectral trace formula:
`Im Tr((X Xᴴ - w I)⁻¹) = ∑ k : Fin p, w.im / ((λ_k - w.re)² + w.im²)` for `w.im ≠ 0`. -/
theorem im_trace_sampleCovResolvent_eq (X : Matrix (Fin p) (Fin n) ℂ) {w : ℂ} (hw : w.im ≠ 0) :
    ((sampleCovResolvent X w).trace).im =
      ∑ k : Fin p, w.im /
        (((_root_.Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k - w.re) ^ 2 +
          w.im ^ 2) := by
  rw [trace_sampleCovResolvent_eq_sum X hw, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.inv_im]
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg, Complex.normSq_apply,
    Complex.sub_re, Complex.ofReal_re]
  ring

/-- Deterministic spectral counting inequality: for `0 < η`,
`#{k : Fin p | λ_k ∈ [E - η, E + η]} ≤ 2 * η * Im Tr((X Xᴴ - (E + i η) I)⁻¹)`. -/
theorem card_eigenvalues_Icc_le_two_mul_im_trace (X : Matrix (Fin p) (Fin n) ℂ)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (#{k : Fin p | (_root_.Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues k ∈
        Set.Icc (E - η) (E + η)} : ℝ) ≤
      2 * η * ((sampleCovResolvent X ((E : ℂ) + (η : ℂ) * I)).trace).im := by
  set hH := _root_.Matrix.isHermitian_mul_conjTranspose_self X
  set S : Finset (Fin p) := Finset.univ.filter fun k ↦ hH.eigenvalues k ∈ Set.Icc (E - η) (E + η)
  have hw : ((E : ℂ) + (η : ℂ) * I).im ≠ 0 := by simp [hη.ne']
  rw [im_trace_sampleCovResolvent_eq X hw]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  have hsub : ∑ k ∈ S, η / ((hH.eigenvalues k - E) ^ 2 + η ^ 2) ≤
      ∑ k : Fin p, η / ((hH.eigenvalues k - E) ^ 2 + η ^ 2) :=
    Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity
  have hlo (k : Fin p) (hk : k ∈ S) : (2 * η)⁻¹ ≤ η / ((hH.eigenvalues k - E) ^ 2 + η ^ 2) := by
    have hmem := (Finset.mem_filter.mp hk).2
    have hsq : (hH.eigenvalues k - E) ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs (hH.eigenvalues k - E)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩) 2
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h1 : (S.card : ℝ) * (2 * η)⁻¹ ≤
      ∑ k : Fin p, η / ((hH.eigenvalues k - E) ^ 2 + η ^ 2) := by
    calc (S.card : ℝ) * (2 * η)⁻¹ = ∑ _k ∈ S, (2 * η)⁻¹ := by simp
      _ ≤ ∑ k ∈ S, η / ((hH.eigenvalues k - E) ^ 2 + η ^ 2) := Finset.sum_le_sum hlo
      _ ≤ _ := hsub
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * η)
  rw [← mul_assoc, mul_comm (2 * η) (S.card : ℝ), mul_assoc, mul_inv_cancel₀ (by positivity),
    mul_one] at h2
  exact h2

/-- Single-eigenvalue lower bound on `Im Tr G(E + i η)`: if `0 < p` and `|λ_0(X Xᴴ) - E| ≤ η`,
then `(2 * η)⁻¹ ≤ Im Tr((X Xᴴ - (E + i η) I)⁻¹)`. -/
theorem inv_two_mul_im_le_im_trace_of_abs_eigenvalues₀_le (X : Matrix (Fin p) (Fin n) ℂ)
    (hp : 0 < p) {E η : ℝ} (hη : 0 < η)
    (hclose : |(_root_.Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ - E| ≤ η) :
    (2 * η)⁻¹ ≤ ((sampleCovResolvent X ((E : ℂ) + (η : ℂ) * I)).trace).im := by
  set hH := _root_.Matrix.isHermitian_mul_conjTranspose_self X
  let e : Fin (Fintype.card (Fin p)) ≃ Fin p :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  let k₀ : Fin p := e ⟨0, by rw [Fintype.card_fin]; exact hp⟩
  have hk₀_eq : hH.eigenvalues k₀ = hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ :=
    hH.eigenvalues_apply_equivOfCardEq _
  have hmem : k₀ ∈ Finset.univ.filter fun k ↦ hH.eigenvalues k ∈ Set.Icc (E - η) (E + η) := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [hk₀_eq]; have habs := abs_le.mp hclose; exact ⟨by linarith, by linarith⟩
  have hcard : (1 : ℝ) ≤
      (#{k : Fin p | hH.eigenvalues k ∈ Set.Icc (E - η) (E + η)} : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨k₀, hmem⟩
  have h1 := hcard.trans (card_eigenvalues_Icc_le_two_mul_im_trace X E hη)
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; linarith

/-- Deterministic Frobenius bound on the largest eigenvalue of `X * Xᴴ`:
`λ_0(X Xᴴ) ≤ ∑ i, ∑ μ, ‖X i μ‖²`. -/
theorem eigenvalues₀_zero_le_sum_norm_sq (X : Matrix (Fin p) (Fin n) ℂ) (hp : 0 < p) :
    (_root_.Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact hp⟩ ≤ ∑ i : Fin p, ∑ μ : Fin n, ‖X i μ‖ ^ 2 := by
  set hH := _root_.Matrix.isHermitian_mul_conjTranspose_self X
  have hpsd : (X * Xᴴ).PosSemidef := _root_.Matrix.posSemidef_self_mul_conjTranspose X
  have htr_ev : (∑ k : Fin p, hH.eigenvalues k : ℝ) = ((X * Xᴴ).trace).re := by
    set U : Matrix (Fin p) (Fin p) ℂ := (hH.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ)
    have hspec : X * Xᴴ = U * _root_.Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, _root_.Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    have hU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have htr : (X * Xᴴ).trace = ∑ k : Fin p, (hH.eigenvalues k : ℂ) := by
      conv_lhs => rw [hspec]
      rw [_root_.Matrix.trace_mul_cycle, hU', _root_.Matrix.one_mul,
        _root_.Matrix.trace_diagonal]
      rfl
    simpa [Complex.re_sum] using (congrArg Complex.re htr).symm
  have htr_norm : ((X * Xᴴ).trace).re = ∑ i : Fin p, ∑ μ : Fin n, ‖X i μ‖ ^ 2 := by
    simp only [_root_.Matrix.trace, _root_.Matrix.diag_apply, _root_.Matrix.mul_apply,
      _root_.Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  let e : Fin (Fintype.card (Fin p)) ≃ Fin p :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  let k₀ : Fin p := e ⟨0, by rw [Fintype.card_fin]; exact hp⟩
  have hk₀ : hH.eigenvalues k₀ = hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ :=
    hH.eigenvalues_apply_equivOfCardEq _
  rw [← htr_norm, ← htr_ev, ← hk₀]
  exact Finset.single_le_sum (fun k _ ↦ hpsd.eigenvalues_nonneg k) (Finset.mem_univ k₀)

end SpectralTrace

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

section CoarseNormBound

private lemma continuous_eigenvalues₀_of_entries {p n : ℕ} (k : Fin (Fintype.card (Fin p))) :
    Continuous (fun Y : Fin p → Fin n → ℂ ↦
      (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀ k) := by
  have hmat : Continuous (fun Y : Fin p → Fin n → ℂ ↦ Matrix.of Y * (Matrix.of Y)ᴴ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    fun_prop
  exact PaperLib.Matrix.IsHermitian.continuous_eigenvalues₀
    (fun Y ↦ Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)) hmat k

private lemma norm_sq_conjTranspose_eq_re_inner {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin p)) :
    ‖Xᴴ.toEuclideanLin u‖ ^ 2 = (⟪u, (X * Xᴴ).toEuclideanLin u⟫_ℂ).re := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Xᴴ.toEuclideanLin u)
  have h2 : ⟪Xᴴ.toEuclideanLin u, Xᴴ.toEuclideanLin u⟫_ℂ = ⟪u, (X * Xᴴ).toEuclideanLin u⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (Xᴴ *ᵥ u.ofLp) ⬝ᵥ star (Xᴴ *ᵥ u.ofLp) = ((X * Xᴴ) *ᵥ u.ofLp) ⬝ᵥ star u.ofLp
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [h2] at h1
  simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using (congrArg Complex.re h1).symm

private lemma norm_sq_conjTranspose_le_eigenvalues₀_zero {p n : ℕ} (hp : 0 < p)
    (X : Matrix (Fin p) (Fin n) ℂ) (u : EuclideanSpace ℂ (Fin p)) :
    ‖Xᴴ.toEuclideanLin u‖ ^ 2 ≤
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ * ‖u‖ ^ 2 := by
  set hH := Matrix.isHermitian_mul_conjTranspose_self X
  set b := hH.eigenvectorBasis
  set lam0 := hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩
  have hle (k : Fin p) : hH.eigenvalues k ≤ lam0 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    have hk : hH.eigenvalues k = hH.eigenvalues₀ (e.symm k) := by
      rw [← hH.eigenvalues_apply_equivOfCardEq (e.symm k), e.apply_symm_apply]
    rw [hk]
    exact hH.eigenvalues₀_antitone
      (show (⟨0, by rw [Fintype.card_fin]; exact hp⟩ : Fin (Fintype.card (Fin p))) ≤
        e.symm k from Nat.zero_le _)
  have hexp : (X * Xᴴ).toEuclideanLin u =
      ∑ k : Fin p, ((hH.eigenvalues k : ℂ) * ⟪b k, u⟫_ℂ) • b k := by
    conv_lhs => rw [← b.sum_repr' u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hH.toEuclideanLin_eigenvectorBasis k, smul_smul, mul_comm]; rfl
  have hinner : (⟪u, (X * Xᴴ).toEuclideanLin u⟫_ℂ).re =
      ∑ k : Fin p, hH.eigenvalues k * ‖⟪b k, u⟫_ℂ‖ ^ 2 := by
    rw [hexp, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, mul_assoc]
    have hconj : ⟪b k, u⟫_ℂ * ⟪u, b k⟫_ℂ = ((‖⟪b k, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (b k) u, RCLike.conj_mul, RCLike.norm_conj]; simp
    rw [hconj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [norm_sq_conjTranspose_eq_re_inner, hinner, ← b.sum_sq_norm_inner_right u, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle k) (sq_nonneg _)

private lemma exists_unit_norm_sq_conjTranspose_eq_eigenvalues₀ {p n : ℕ} (hp : 0 < p)
    (X : Matrix (Fin p) (Fin n) ℂ) :
    ∃ u : EuclideanSpace ℂ (Fin p), ‖u‖ = 1 ∧
      ‖Xᴴ.toEuclideanLin u‖ ^ 2 = (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ := by
  set hH := Matrix.isHermitian_mul_conjTranspose_self X
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  let k₀ : Fin p := e ⟨0, by rw [Fintype.card_fin]; exact hp⟩
  refine ⟨hH.eigenvectorBasis k₀, hH.eigenvectorBasis.orthonormal.1 k₀, ?_⟩
  rw [norm_sq_conjTranspose_eq_re_inner, hH.toEuclideanLin_eigenvectorBasis k₀,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 k₀]
  simp only [RCLike.ofReal_one, one_pow, mul_one]
  exact hH.eigenvalues_apply_equivOfCardEq _

/-! ### Entry Truncation and Moment Tail Bound -/

private lemma product_entry_topEigenvalue_gt_cube_le (γMax D : ℝ) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → (hp : 1 ≤ p) → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      (Measure.pi (entryRowMeasure ν)).real {Y : Fin p → Fin n → ℂ |
        (n : ℝ) ^ (3 : ℕ) <
          (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩} ≤ (n : ℝ) ^ (-D) := by
  let r : ℕ := Nat.ceil ((4 / 3 : ℝ) * (D + 3)) + 1
  have hr1 : 1 ≤ r := by omega
  have hr_ge : D + 3 ≤ (3 / 4 : ℝ) * r := by
    have h1 : (4 / 3 : ℝ) * (D + 3) ≤ r := by
      dsimp only [r]; push_cast; linarith [Nat.le_ceil ((4 / 3 : ℝ) * (D + 3))]
    linarith
  let M : ℝ := max (μ r) 1
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_const_mul_rpow_neg_le_one (C := γMax * M) (α := 1) one_pos
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_const_mul_rpow_neg_le_one (C := γMax) (α := 1 / 2) (by norm_num)
  refine ⟨max (max N₁ N₂) 1, le_max_right _ _, fun n p hn hp hγ_hi ν _ hmom ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hp_le : (p : ℝ) ≤ γMax * n := (div_le_iff₀ hn_pos).mp hγ_hi
  have hγ_le_sqrt : γMax ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hn_pos _)] at h
    exact h
  have hsub : {Y : Fin p → Fin n → ℂ |
      (n : ℝ) ^ (3 : ℕ) <
        (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; omega⟩} ⊆
      ⋃ idx ∈ (Finset.univ : Finset (Fin p × Fin n)),
        {Y : Fin p → Fin n → ℂ | (n : ℝ) ^ ((1 : ℝ) / 4) < ‖Y idx.1 idx.2‖} := by
    intro Y hY; by_contra hnone
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, not_exists,
      Set.mem_ofPred_eq, not_lt] at hnone
    have hle := PaperLib.Matrix.eigenvalues₀_zero_le_sum_norm_sq (Matrix.of Y) (by omega)
    have hterm (i : Fin p) (μ' : Fin n) : ‖Matrix.of Y i μ'‖ ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : ‖Y i μ'‖ ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hnone (i, μ')) 2
      have h2 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
      exact h1.trans_eq h2
    have hsum_le : ∑ i : Fin p, ∑ μ' : Fin n, ‖Matrix.of Y i μ'‖ ^ 2 ≤ (n : ℝ) ^ (3 : ℕ) := by
      have hhalf : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = n := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc ∑ i : Fin p, ∑ μ' : Fin n, ‖Matrix.of Y i μ'‖ ^ 2
          ≤ ∑ _i : Fin p, ∑ _μ' : Fin n, (n : ℝ) ^ ((1 : ℝ) / 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun μ' _ ↦ hterm i μ'
        _ = (p : ℝ) * n * (n : ℝ) ^ ((1 : ℝ) / 2) := by simp [mul_assoc]
        _ ≤ (γMax * n) * n * (n : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
        _ ≤ ((n : ℝ) ^ ((1 : ℝ) / 2) * n) * n * (n : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
        _ = ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) * n * n := by ring
        _ = (n : ℝ) ^ (3 : ℕ) := by rw [hhalf]; ring
    exact not_le.mpr hY (hle.trans hsum_le)
  have hsingle (idx : Fin p × Fin n) :
      (Measure.pi (entryRowMeasure ν)).real
        {Y : Fin p → Fin n → ℂ | (n : ℝ) ^ ((1 : ℝ) / 4) < ‖Y idx.1 idx.2‖} ≤
      M * (n : ℝ) ^ (-((3 / 4 : ℝ) * r)) := by
    let ev : (Fin p → Fin n → ℂ) → ℂ := fun Y ↦ Y idx.1 idx.2
    have hev_mp : MeasurePreserving ev (Measure.pi (entryRowMeasure ν)) (ν idx.1 idx.2) := by
      have h1 := MeasureTheory.measurePreserving_eval (entryRowMeasure ν) idx.1
      have h2 := MeasureTheory.measurePreserving_eval (ν idx.1) idx.2
      rw [← entryRowMeasure_def ν idx.1] at h2; exact h2.comp h1
    have hpre : {Y : Fin p → Fin n → ℂ | (n : ℝ) ^ ((1 : ℝ) / 4) < ‖Y idx.1 idx.2‖} =
        ev ⁻¹' {z : ℂ | (n : ℝ) ^ ((1 : ℝ) / 4) < ‖z‖} := rfl
    rw [hpre, measureReal_def, hev_mp.measure_preimage
        (isOpen_lt continuous_const continuous_norm).measurableSet.nullMeasurableSet,
      ← measureReal_def]
    have hsub_z : {z : ℂ | (n : ℝ) ^ ((1 : ℝ) / 4) < ‖z‖} ⊆
        {z : ℂ | (n : ℝ) ^ ((3 : ℝ) / 4) ≤ ‖((Real.sqrt n : ℝ) : ℂ) * z‖} := by
      intro z hz
      rw [Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow]
      have h1 := mul_le_mul_of_nonneg_left (Set.mem_ofPred.mp hz).le
        (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 2))
      rw [← Real.rpow_add hn_pos] at h1
      simpa only [show (1 : ℝ) / 2 + 1 / 4 = 3 / 4 by norm_num] using h1
    obtain ⟨hint, hbd⟩ := hmom idx.1 idx.2 r hr1
    have hmarkov := (measureReal_mono hsub_z).trans
      (measureReal_ge_le_of_integral_norm_pow_le (m := r) hint (Real.rpow_pos_of_pos hn_pos _))
    refine hmarkov.trans ?_
    have hpow : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ r = (n : ℝ) ^ ((3 / 4 : ℝ) * r) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
    rw [hpow, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (Real.rpow_nonneg hn_pos.le _)
  refine (measureReal_le_sum_of_subset_biUnion hsub).trans ?_
  calc ∑ idx ∈ (Finset.univ : Finset (Fin p × Fin n)),
        (Measure.pi (entryRowMeasure ν)).real {Y | (n : ℝ) ^ ((1 : ℝ) / 4) < ‖Y idx.1 idx.2‖}
      ≤ ∑ _idx ∈ (Finset.univ : Finset (Fin p × Fin n)), M * (n : ℝ) ^ (-((3 / 4 : ℝ) * r)) :=
        Finset.sum_le_sum fun idx _ ↦ hsingle idx
    _ = ((p : ℝ) * n) * (M * (n : ℝ) ^ (-((3 / 4 : ℝ) * r))) := by
        simp [Fintype.card_prod, mul_assoc]
    _ ≤ (γMax * n * n) * (M * (n : ℝ) ^ (-((3 / 4 : ℝ) * r))) := by gcongr
    _ = (γMax * M * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (3 - (3 / 4 : ℝ) * r) := by
        have h1 : (n : ℝ) * n * (n : ℝ) ^ (-((3 / 4 : ℝ) * r)) =
            (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (3 - (3 / 4 : ℝ) * r) := by
          rw [show (n : ℝ) * n = (n : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two, sq],
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
        calc (γMax * n * n) * (M * (n : ℝ) ^ (-((3 / 4 : ℝ) * r)))
            = (γMax * M) * (n * n * (n : ℝ) ^ (-((3 / 4 : ℝ) * r))) := by ring
          _ = (γMax * M) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (3 - (3 / 4 : ℝ) * r)) := by rw [h1]
          _ = _ := by ring
    _ ≤ 1 * (n : ℝ) ^ (-D) :=
        mul_le_mul (hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn))
          (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
          (Real.rpow_nonneg hn_pos.le _) zero_le_one
    _ = (n : ℝ) ^ (-D) := one_mul _

/-! ### Compact-Interval Spectral Localization -/

private lemma mp_outside_bounds_at_grid {γMin γMax δ M_max γ E : ℝ} {N : ℕ}
    (hγMin : 0 < γMin) (hγ_lo : γMin ≤ γ) (hγ_hi : γ ≤ γMax) (hδ : 0 < δ)
    (hN1 : 1 ≤ N) (hE_lo : marchenkoPasturUpperEdge γMax + δ ≤ E) (hE_hi : E ≤ M_max + 1) :
    let η : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 4)
    let w : ℂ := (E : ℂ) + (η : ℂ) * I
    let C_im : ℝ := (1 + (Real.sqrt γMin)⁻¹) ^ 2 *
      (2 * (M_max + 1) / Real.sqrt (Real.sqrt γMin) + 2 * Real.sqrt (M_max + 2)) / Real.sqrt δ
    δ ≤ ‖mpStabilityDenom 1 γ w‖ ∧
    (mpStieltjesScaled 1 γ w).im ≤ C_im * η ∧
    mpControl 1 γ N w ≤ (Real.sqrt C_im + 1) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
  intro η w C_im
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hγ_pos : 0 < γ := hγMin.trans_le hγ_lo
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  have hη_le1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  have hw_im : 0 < w.im := by simp [w, hη_pos]
  have hw_re : w.re = E := by simp [w]
  have haU_le : marchenkoPasturUpperEdge γ ≤ marchenkoPasturUpperEdge γMax := by
    rw [marchenkoPasturUpperEdge_def, marchenkoPasturUpperEdge_def]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_sqrt hγ_hi]) 2
  have hM_nn : 0 ≤ M_max + 1 := by linarith [one_le_marchenkoPasturUpperEdge γMax]
  have hgap : δ ≤ E - marchenkoPasturUpperEdge γ := by linarith
  have hw_norm1 : 1 ≤ ‖w‖ := by
    have := Complex.re_le_norm w; rw [hw_re] at this
    linarith [one_le_marchenkoPasturUpperEdge γMax]
  have hd_ge : δ ≤ ‖mpStabilityDenom 1 γ w‖ := by
    rw [norm_mpStabilityDenom zero_lt_one hγ_pos.le hw_im]; simp only [one_pow, one_mul]
    have h1 : δ ≤ ‖w - (marchenkoPasturLowerEdge γ : ℂ)‖ := by
      have := Complex.re_le_norm (w - (marchenkoPasturLowerEdge γ : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, hw_re] at this
      linarith [marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge γ]
    have h2 : δ ≤ ‖w - (marchenkoPasturUpperEdge γ : ℂ)‖ := by
      have := Complex.re_le_norm (w - (marchenkoPasturUpperEdge γ : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, hw_re] at this; linarith
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hAB_nn : 0 ≤ (1 + (Real.sqrt γMin)⁻¹) ^ 2 *
      (2 * (M_max + 1) / Real.sqrt (Real.sqrt γMin) + 2 * Real.sqrt (M_max + 2)) :=
    mul_nonneg (sq_nonneg _)
      (add_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity))
  have hCim_nn : 0 ≤ C_im := div_nonneg hAB_nn (Real.sqrt_nonneg _)
  have him_le : (mpStieltjesScaled 1 γ w).im ≤ C_im * η := by
    rw [mpStieltjesScaled_one]
    have hbd := im_mpStieltjes_le_outside_edge hγ_pos hw_im (by rw [hw_re]; linarith)
    rw [hw_re, show w.im = η by simp [w]] at hbd
    have hsqγ : Real.sqrt γMin ≤ Real.sqrt γ := Real.sqrt_le_sqrt hγ_lo
    have hinv : (Real.sqrt γ)⁻¹ ≤ (Real.sqrt γMin)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hγMin) hsqγ
    have hf1 : ((1 + (Real.sqrt γ)⁻¹) / ‖w‖) ^ 2 ≤ (1 + (Real.sqrt γMin)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        ((div_le_self (by positivity) hw_norm1).trans (by linarith)) 2
    have hf2 : 2 * E / Real.sqrt (Real.sqrt γ) + 2 * Real.sqrt (E + η) ≤
        2 * (M_max + 1) / Real.sqrt (Real.sqrt γMin) + 2 * Real.sqrt (M_max + 2) := by
      have hdiv : 2 * E / Real.sqrt (Real.sqrt γ) ≤
          2 * (M_max + 1) / Real.sqrt (Real.sqrt γMin) :=
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans
          (div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hγMin))
            (Real.sqrt_le_sqrt hsqγ))
      exact add_le_add hdiv
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two)
    have hf3 : η / Real.sqrt (E - marchenkoPasturUpperEdge γ + η) ≤ η / Real.sqrt δ :=
      div_le_div_of_nonneg_left hη_pos.le (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt (by linarith))
    have hE_pos : 0 ≤ E := by linarith [one_le_marchenkoPasturUpperEdge γMax]
    refine hbd.trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hf1 hf2
      (add_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity))
      (sq_nonneg _)) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hf3 hAB_nn).trans_eq (by dsimp only [C_im]; ring))
  have hNη_inv : ((N : ℝ) * η)⁻¹ = (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    dsimp only [η]; rw [← Real.rpow_one_add' hN_pos.le (by norm_num), ← Real.rpow_neg hN_pos.le]
    congr 1; ring
  have hΨ_le : mpControl 1 γ N w ≤ (Real.sqrt C_im + 1) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [mpControl_def, show w.im = η by simp [w], hNη_inv]
    have h1 : (mpStieltjesScaled 1 γ w).im / ((N : ℝ) * η) ≤ C_im / N := by
      rw [div_le_div_iff₀ (mul_pos hN_pos hη_pos) hN_pos]; nlinarith
    have h2 : Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((N : ℝ) * η)) ≤
        Real.sqrt C_im * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      refine (Real.sqrt_le_sqrt h1).trans_eq ?_
      rw [Real.sqrt_div hCim_nn, div_eq_mul_inv, Real.sqrt_eq_rpow (N : ℝ),
        ← Real.rpow_neg hN_pos.le, neg_div]
    have h3 : Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((N : ℝ) * η)) ≤
        Real.sqrt C_im * (N : ℝ) ^ (-(1 : ℝ) / 4) :=
      h2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num : -(1 : ℝ) / 2 ≤ -(1 : ℝ) / 4))
        (Real.sqrt_nonneg _))
    linarith
  exact ⟨hd_ge, him_le, hΨ_le⟩

private lemma product_entry_topEigenvalue_mem_Ioc_le {γMin γMax δ M_max D : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hδ : 0 < δ)
    (hM_ge : marchenkoPasturUpperEdge γMax + δ ≤ M_max) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N P' : ℕ), N₀ ≤ N → (hP' : 1 ≤ P') →
      γMin ≤ (P' : ℝ) / N → (P' : ℝ) / N ≤ γMax →
      ∀ (ν : Fin P' → Fin N → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (N : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt N : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt N : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      (Measure.pi (entryRowMeasure ν)).real {Y : Fin P' → Fin N → ℂ |
        marchenkoPasturUpperEdge γMax + δ <
          (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ ∧
        (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ M_max} ≤ (N : ℝ) ^ (-D) := by
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  have hM_pos : 0 < M_max := by linarith [one_le_marchenkoPasturUpperEdge γMax]
  let τ : ℝ := min (1 / 4) ((M_max + 3)⁻¹)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (inv_pos.mpr (by linarith))
  have hτ_lt1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hτ_inv : M_max + 3 ≤ τ⁻¹ := by
    rw [← inv_inv (M_max + 3)]; exact inv_anti₀ hτ_pos (min_le_right _ _)
  obtain ⟨N_ll, hN_ll, hlaw⟩ := product_entry_local_marchenko_pastur_law
    hγMin hγ_le ⟨hτ_pos, hτ_lt1⟩ (by norm_num : (0 : ℝ) < 1 / 8) (by linarith : 0 < D + 2) μ
  let C_im : ℝ := (1 + (Real.sqrt γMin)⁻¹) ^ 2 *
    (2 * (M_max + 1) / Real.sqrt (Real.sqrt γMin) + 2 * Real.sqrt (M_max + 2)) / Real.sqrt δ
  let C_Ψ : ℝ := Real.sqrt C_im + 1
  obtain ⟨N_sep, _, hN_sep⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := C_Ψ / δ) (α := 3 / 16) (by norm_num)
  obtain ⟨N_im, _, hN_im⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 5 * γMax * C_im) (α := 1 / 2) (by norm_num)
  obtain ⟨N_err, _, hN_err⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := (5 / δ) * γMax * C_Ψ ^ 2) (α := 1 / 8) (by norm_num)
  obtain ⟨N_cnt, _, hN_cnt⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := M_max + 3) (α := 5 / 4) (by norm_num)
  refine ⟨max (max N_ll N_sep) (max (max N_im N_err) N_cnt),
    le_trans hN_ll (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun N P' hN hP' hγ_lo hγ_hi ν _ hmean hvar hmom ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans hN_ll (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hP'_pos : (0 : ℝ) < P' := Nat.cast_pos.mpr hP'
  set η : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 4)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  have hη_le1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  let E₀ : ℝ := marchenkoPasturUpperEdge γMax + δ
  let K : ℕ := Nat.ceil ((M_max - E₀) / η) + 1
  let Egrid : ℕ → ℝ := fun j ↦ E₀ + (j : ℝ) * η
  let wgrid : ℕ → ℂ := fun j ↦ (Egrid j : ℂ) + (η : ℂ) * I
  have hN_sep' : (C_Ψ / δ) * (N : ℝ) ^ (-(3 : ℝ) / 16) ≤ 1 := by
    simpa only [neg_div] using hN_sep N
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hN_im' : 5 * γMax * C_im * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 := by
    simpa only [neg_div] using hN_im N (le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))) hN)
  have hN_err' : (5 / δ) * γMax * C_Ψ ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 8) ≤ 1 := by
    simpa only [neg_div] using hN_err N (le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))) hN)
  have hN_cnt' : (M_max + 3) * (N : ℝ) ^ (-(5 : ℝ) / 4) ≤ 1 := by
    simpa only [neg_div] using hN_cnt N
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have hME_nn : 0 ≤ M_max - E₀ := by dsimp only [E₀]; linarith
  have hK_le : (K : ℝ) ≤ (M_max + 3) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : (K : ℝ) ≤ (M_max - E₀) / η + 2 := by
      dsimp only [K]; push_cast
      linarith [Nat.ceil_lt_add_one (div_nonneg hME_nn hη_pos.le)]
    have hinv : η⁻¹ = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      dsimp only [η]; rw [← Real.rpow_neg hN_pos.le]; congr 1; ring
    have h2 : (M_max - E₀) / η ≤ M_max * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [div_eq_mul_inv, hinv]
      exact mul_le_mul_of_nonneg_right
        (by dsimp only [E₀]; linarith [one_le_marchenkoPasturUpperEdge γMax])
        (Real.rpow_nonneg hN_pos.le _)
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hN_ge1 (by norm_num)
    linarith
  have hEj (j : ℕ) (hj : j < K) : E₀ ≤ Egrid j ∧ Egrid j ≤ M_max + 1 := by
    refine ⟨by dsimp only [Egrid]; linarith [mul_nonneg (Nat.cast_nonneg j) hη_pos.le], ?_⟩
    have hj_le : (j : ℝ) ≤ (M_max - E₀) / η + 1 :=
      (by exact_mod_cast Nat.le_of_lt_succ hj : (j : ℝ) ≤ Nat.ceil ((M_max - E₀) / η)).trans
        (Nat.ceil_lt_add_one (div_nonneg hME_nn hη_pos.le)).le
    have hm := mul_le_mul_of_nonneg_right hj_le hη_pos.le
    rw [add_mul, div_mul_cancel₀ _ hη_pos.ne', one_mul] at hm
    dsimp only [Egrid]; linarith
  have hfail_grid (j : ℕ) (hj : j < K) :
      (Measure.pi (entryRowMeasure ν)).real {Y : Fin P' → Fin N → ℂ |
        (2 * (P' : ℝ) * η)⁻¹ ≤
          (((P' : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) (wgrid j)).trace).im} ≤
      (N : ℝ) ^ (-(D + 2)) := by
    obtain ⟨hEj_lo, hEj_hi⟩ := hEj j hj
    have hw_mem : wgrid j ∈ mpSpectralDomain N τ := by
      rw [mpSpectralDomain_def]
      have him : (wgrid j).im = η := by simp [wgrid]
      have hre : (wgrid j).re = Egrid j := by simp [wgrid]
      have hnl : Egrid j ≤ ‖wgrid j‖ := by rw [← hre]; exact Complex.re_le_norm _
      have hnh : ‖wgrid j‖ ≤ Egrid j + η := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real,
          Real.norm_of_nonneg (by dsimp only [E₀] at hEj_lo
                                  linarith [one_le_marchenkoPasturUpperEdge γMax]),
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      have hτ4 : τ ≤ 1 / 4 := min_le_left _ _
      refine ⟨by rw [him]; exact hη_pos,
        by dsimp only [E₀] at hEj_lo; linarith [one_le_marchenkoPasturUpperEdge γMax],
        by linarith, ?_, by rw [him]; linarith⟩
      rw [him]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hll := hlaw N P' (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
      hP' hγ_lo hγ_hi ν hmean hvar hmom hw_mem
    obtain ⟨hd_ge, him_le, hΨ_le⟩ :=
      mp_outside_bounds_at_grid hγMin hγ_lo hγ_hi hδ hN1 hEj_lo hEj_hi
    have hsep : (N : ℝ) ^ (((1 : ℝ) / 8) / 2) * mpControl 1 ((P' : ℝ) / N) N (wgrid j) ≤
        ‖mpStabilityDenom 1 ((P' : ℝ) / N) (wgrid j)‖ := by
      have hadd : (N : ℝ) ^ (((1 : ℝ) / 8) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 4) =
          (N : ℝ) ^ (-(3 : ℝ) / 16) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      have h1 : (N : ℝ) ^ (((1 : ℝ) / 8) / 2) * (C_Ψ * (N : ℝ) ^ (-(1 : ℝ) / 4)) =
          δ * ((C_Ψ / δ) * (N : ℝ) ^ (-(3 : ℝ) / 16)) := by
        rw [← hadd]; field_simp [hδ.ne']
      have h2 : δ * ((C_Ψ / δ) * (N : ℝ) ^ (-(3 : ℝ) / 16)) ≤ δ := by
        simpa using mul_le_mul_of_nonneg_left hN_sep' hδ.le
      exact ((mul_le_mul_of_nonneg_left hΨ_le (Real.rpow_nonneg hN_pos.le _)).trans_eq h1).trans
        (h2.trans hd_ge)
    have htarget : (2 * γMax)⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ (2 * (P' : ℝ) * η)⁻¹ := by
      have hNη : ((N : ℝ) * η)⁻¹ = (N : ℝ) ^ (-(1 : ℝ) / 4) := by
        dsimp only [η]; rw [← Real.rpow_one_add' hN_pos.le (by norm_num), ← Real.rpow_neg hN_pos.le]
        congr 1; ring
      rw [← hNη, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      have hP'le : (P' : ℝ) ≤ γMax * N := (div_le_iff₀ hN_pos).mp hγ_hi
      have h2le : 2 * (P' : ℝ) ≤ 2 * γMax * N := by linarith
      calc 2 * (P' : ℝ) * η ≤ (2 * γMax * N) * η := mul_le_mul_of_nonneg_right h2le hη_pos.le
        _ = 2 * γMax * (N * η) := by ring
    have hterm1 : (mpStieltjesScaled 1 ((P' : ℝ) / N) (wgrid j)).im ≤
        (5 * γMax)⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
      have hadd : (N : ℝ) ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 4) = η := by
        dsimp only [η]; rw [← Real.rpow_add hN_pos]; congr 1; ring
      refine him_le.trans ?_
      rw [show C_im * η = (5 * γMax)⁻¹ * (5 * γMax * C_im * (N : ℝ) ^ (-(1 : ℝ) / 2)) *
        (N : ℝ) ^ (-(1 : ℝ) / 4) by rw [← hadd]; field_simp [hγMax.ne']]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN_im' (by positivity))
        (Real.rpow_nonneg hN_pos.le _)).trans_eq (by ring)
    have hterm2 : (N : ℝ) ^ ((1 : ℝ) / 8) * (mpControl 1 ((P' : ℝ) / N) N (wgrid j)) ^ 2 /
        ‖mpStabilityDenom 1 ((P' : ℝ) / N) (wgrid j)‖ ≤
        (5 * γMax)⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
      have hΨ_nn : 0 ≤ mpControl 1 ((P' : ℝ) / N) N (wgrid j) :=
        mpControl_nonneg 1 _ N (by simp [wgrid, hη_pos.le])
      have hsq : (mpControl 1 ((P' : ℝ) / N) N (wgrid j)) ^ 2 ≤
          C_Ψ ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
        (pow_le_pow_left₀ hΨ_nn hΨ_le 2).trans_eq (by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
          congr 2; norm_num)
      have hadd1 : (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ (-(1 : ℝ) / 2) =
          (N : ℝ) ^ (-(3 : ℝ) / 8) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      have hadd2 : (N : ℝ) ^ (-(1 : ℝ) / 8) * (N : ℝ) ^ (-(1 : ℝ) / 4) =
          (N : ℝ) ^ (-(3 : ℝ) / 8) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      have h2 : (N : ℝ) ^ ((1 : ℝ) / 8) * (mpControl 1 ((P' : ℝ) / N) N (wgrid j)) ^ 2 /
          ‖mpStabilityDenom 1 ((P' : ℝ) / N) (wgrid j)‖ ≤
          (C_Ψ ^ 2 / δ) * (N : ℝ) ^ (-(3 : ℝ) / 8) :=
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hN_pos.le _))
          hδ hd_ge).trans_eq (by rw [← hadd1]; ring)
      refine h2.trans ?_
      rw [show (C_Ψ ^ 2 / δ) * (N : ℝ) ^ (-(3 : ℝ) / 8) =
        (5 * γMax)⁻¹ * ((5 / δ) * γMax * C_Ψ ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 8)) *
          (N : ℝ) ^ (-(1 : ℝ) / 4) by rw [← hadd2]; field_simp [hγMax.ne', hδ.ne']]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN_err' (by positivity))
        (Real.rpow_nonneg hN_pos.le _)).trans_eq (by ring)
    have hstrict : (mpStieltjesScaled 1 ((P' : ℝ) / N) (wgrid j)).im +
        (N : ℝ) ^ ((1 : ℝ) / 8) * (mpControl 1 ((P' : ℝ) / N) N (wgrid j)) ^ 2 /
          ‖mpStabilityDenom 1 ((P' : ℝ) / N) (wgrid j)‖ < (2 * (P' : ℝ) * η)⁻¹ := by
      have hc : (5 * γMax)⁻¹ + (5 * γMax)⁻¹ < (2 * γMax)⁻¹ := by
        rw [show (5 * γMax)⁻¹ + (5 * γMax)⁻¹ = (2 / 5 : ℝ) * γMax⁻¹ by ring,
          show (2 * γMax)⁻¹ = (1 / 2 : ℝ) * γMax⁻¹ by ring]
        exact mul_lt_mul_of_pos_right (by norm_num) (inv_pos.mpr hγMax)
      have hs := mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hN_pos (-(1 : ℝ) / 4))
      linarith
    refine (measureReal_mono ?_).trans hll
    intro Y hY hGood
    have hdiff := (Complex.abs_im_le_norm _).trans (hGood.2.2.2 hsep)
    rw [Complex.sub_im] at hdiff
    linarith [(abs_le.mp hdiff).2, Set.mem_ofPred.mp hY]
  have hsub : {Y : Fin P' → Fin N → ℂ |
      E₀ < (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; omega⟩ ∧
      (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ M_max} ⊆
      ⋃ j ∈ Finset.range K, {Y | (2 * (P' : ℝ) * η)⁻¹ ≤
        (((P' : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) (wgrid j)).trace).im} := by
    intro Y ⟨hlo, hhi⟩
    set lam := (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    let j : ℕ := Nat.floor ((lam - E₀) / η)
    have hj_lt : j < K := by
      have h1 : j ≤ Nat.ceil ((M_max - E₀) / η) :=
        Nat.floor_le_of_le
          ((div_le_div_of_nonneg_right (by linarith) hη_pos.le).trans (Nat.le_ceil _))
      omega
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    have hclose : |lam - Egrid j| ≤ η := by
      have h1 : (j : ℝ) * η ≤ lam - E₀ :=
        (le_div_iff₀ hη_pos).mp (Nat.floor_le (div_nonneg (by linarith) hη_pos.le))
      have h2 : lam - E₀ < ((j : ℝ) + 1) * η := (div_lt_iff₀ hη_pos).mp (Nat.lt_floor_add_one _)
      rw [abs_le]; dsimp only [Egrid]; constructor <;> linarith
    have htr := PaperLib.Matrix.inv_two_mul_im_le_im_trace_of_abs_eigenvalues₀_le (Matrix.of Y)
      (by omega) hη_pos hclose
    have him_eq : (((P' : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) (wgrid j)).trace).im =
        (P' : ℝ)⁻¹ * ((sampleCovResolvent (Matrix.of Y) (wgrid j)).trace).im := by
      rw [show ((P' : ℂ)⁻¹) = (((P' : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
    rw [Set.mem_ofPred_eq, him_eq, show (2 * (P' : ℝ) * η)⁻¹ = (P' : ℝ)⁻¹ * (2 * η)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hP'_pos.le)
  refine (measureReal_le_sum_of_subset_biUnion hsub).trans ?_
  have hadd : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ (-(D + 2)) =
      (N : ℝ) ^ (-(5 : ℝ) / 4) * (N : ℝ) ^ (-D) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
  calc ∑ j ∈ Finset.range K, (Measure.pi (entryRowMeasure ν)).real {Y | (2 * (P' : ℝ) * η)⁻¹ ≤
        (((P' : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of Y) (wgrid j)).trace).im}
      ≤ (K : ℝ) * (N : ℝ) ^ (-(D + 2)) := by
        simpa using Finset.sum_le_sum fun j hj ↦ hfail_grid j (Finset.mem_range.mp hj)
    _ ≤ ((M_max + 3) * (N : ℝ) ^ ((3 : ℝ) / 4)) * (N : ℝ) ^ (-(D + 2)) :=
        mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hN_pos.le _)
    _ = ((M_max + 3) * (N : ℝ) ^ (-(5 : ℝ) / 4)) * (N : ℝ) ^ (-D) := by
        rw [mul_assoc, hadd, ← mul_assoc]
    _ ≤ (N : ℝ) ^ (-D) := by
        simpa using mul_le_mul_of_nonneg_right hN_cnt' (Real.rpow_nonneg hN_pos.le _)

/-! ### Dyadic Block-Padding and Spectral-Norm Upper Tail -/

private lemma sum_fin_dite_lt {m M : ℕ} {α : Type*} [AddCommMonoid α] (hm : m ≤ M)
    (f : Fin m → α) :
    ∑ i : Fin M, (if hi : i.val < m then f ⟨i.val, hi⟩ else 0) = ∑ i : Fin m, f i := by
  classical
  have hfilt : ∑ i : Fin M, (if hi : i.val < m then f ⟨i.val, hi⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < m),
        (if hi : i.val < m then f ⟨i.val, hi⟩ else 0) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun (i : Fin m) _ ↦ (⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ : Fin M))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun a _ b _ h ↦ Fin.ext (by simpa using h))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ ↦ by simp [i.isLt])

private lemma block_embedding_eigenvalues₀_bounds {p n k : ℕ} (hp : 1 ≤ p)
    (hk : 1 ≤ k) (Z : Fin (k * p) → Fin (k * n) → ℂ) {C_Y : ℝ}
    (hY : ∀ u : EuclideanSpace ℂ (Fin (k * p)), ‖u‖ ≤ 1 →
      ‖(Matrix.of (maskTopLeft p n (k * p) (k * n) Z))ᴴ.toEuclideanLin u‖ ≤ C_Y) :
    let X : Fin p → Fin n → ℂ := fun i j ↦
      ((Real.sqrt k : ℝ) : ℂ) * Z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left p hk)⟩
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_left n hk)⟩
    let lamX := (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of X)).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    let lamZ := (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Z)).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact Nat.mul_pos hk hp⟩
    (k : ℝ)⁻¹ * lamX ≤ lamZ ∧ Real.sqrt lamZ ≤ (Real.sqrt k)⁻¹ * Real.sqrt lamX + C_Y := by
  intro X lamX lamZ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsqkC : ((Real.sqrt k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqk_pos.ne'
  have hp_le : p ≤ k * p := Nat.le_mul_of_pos_left p hk
  have hn_le : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  have hZ_tl_eq (i : Fin p) (j : Fin n) :
      Z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hp_le⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn_le⟩ =
        ((Real.sqrt k : ℝ) : ℂ)⁻¹ * X i j := by
    dsimp only [X]; rw [← mul_assoc, inv_mul_cancel₀ hsqkC, one_mul]
  constructor
  · obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_norm_sq_conjTranspose_eq_eigenvalues₀ (by omega)
      (Matrix.of X)
    let uPad : EuclideanSpace ℂ (Fin (k * p)) :=
      WithLp.toLp 2 (fun i : Fin (k * p) ↦ if hi : i.val < p then u ⟨i.val, hi⟩ else 0)
    have huPad_norm : ‖uPad‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin (k * p), ‖uPad i‖ ^ 2 = ∑ i : Fin p, ‖u i‖ ^ 2 := by
        have hrew : (fun i : Fin (k * p) ↦ ‖uPad i‖ ^ 2) =
            fun i : Fin (k * p) ↦ if hi : i.val < p then ‖u ⟨i.val, hi⟩‖ ^ 2 else 0 := by
          ext i; dsimp only [uPad]; split_ifs <;> simp
        rw [hrew]; exact sum_fin_dite_lt hp_le (fun i : Fin p ↦ ‖u i‖ ^ 2)
      rw [h1, ← EuclideanSpace.norm_sq_eq, hu_norm, one_pow]
    have hcoord (j : Fin n) :
        ((Matrix.of Z)ᴴ.toEuclideanLin uPad) ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn_le⟩ =
          ((Real.sqrt k : ℝ) : ℂ)⁻¹ * ((Matrix.of X)ᴴ.toEuclideanLin u) j := by
      change ∑ i : Fin (k * p), star (Z i ⟨j.val, _⟩) * uPad i =
        ((Real.sqrt k : ℝ) : ℂ)⁻¹ * ∑ i : Fin p, star (X i j) * u i
      have hrew : (fun i : Fin (k * p) ↦ star (Z i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn_le⟩) *
          uPad i) = fun i : Fin (k * p) ↦
            if hi : i.val < p then
              star (Z ⟨i.val, Nat.lt_of_lt_of_le hi hp_le⟩
                ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn_le⟩) * u ⟨i.val, hi⟩
            else 0 := by
        ext i; dsimp only [uPad]; split_ifs <;> simp
      rw [hrew, sum_fin_dite_lt hp_le (fun i : Fin p ↦
        star (Z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hp_le⟩
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn_le⟩) * u i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hZ_tl_eq i j, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]; ring
    have hnorm_ge : (k : ℝ)⁻¹ * ‖(Matrix.of X)ᴴ.toEuclideanLin u‖ ^ 2 ≤
        ‖(Matrix.of Z)ᴴ.toEuclideanLin uPad‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      have hsub : ∑ j : Fin n, (k : ℝ)⁻¹ * ‖((Matrix.of X)ᴴ.toEuclideanLin u) j‖ ^ 2 =
          ∑ j : Fin (k * n),
            (if hj : j.val < n then ‖((Matrix.of Z)ᴴ.toEuclideanLin uPad) j‖ ^ 2 else 0) := by
        symm
        have hrew : (fun j : Fin (k * n) ↦
            if hj : j.val < n then ‖((Matrix.of Z)ᴴ.toEuclideanLin uPad) j‖ ^ 2 else 0) =
            fun j : Fin (k * n) ↦ if hj : j.val < n then
              (k : ℝ)⁻¹ * ‖((Matrix.of X)ᴴ.toEuclideanLin u) ⟨j.val, hj⟩‖ ^ 2 else 0 := by
          ext j; split_ifs with hj
          · have hc := hcoord ⟨j.val, hj⟩
            have hj_eq : (⟨j.val, Nat.lt_of_lt_of_le hj hn_le⟩ : Fin (k * n)) = j := Fin.ext rfl
            rw [hj_eq] at hc
            rw [hc, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqk_pos.le,
              mul_pow, inv_pow, Real.sq_sqrt hk_pos.le]
          · rfl
        rw [hrew]
        exact sum_fin_dite_lt hn_le
          (fun j : Fin n ↦ (k : ℝ)⁻¹ * ‖((Matrix.of X)ᴴ.toEuclideanLin u) j‖ ^ 2)
      rw [hsub]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · positivity
    have hray := norm_sq_conjTranspose_le_eigenvalues₀_zero (Nat.mul_pos hk hp) (Matrix.of Z) uPad
    rw [huPad_norm, mul_one] at hray
    exact (hu_eq ▸ hnorm_ge).trans hray
  · obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_norm_sq_conjTranspose_eq_eigenvalues₀
      (Nat.mul_pos hk hp) (Matrix.of Z)
    let Ztl : Fin (k * p) → Fin (k * n) → ℂ :=
      fun i j ↦ if i.val < p ∧ j.val < n then Z i j else 0
    have hsplit : Matrix.of Z = Matrix.of Ztl + Matrix.of (maskTopLeft p n (k * p) (k * n) Z) := by
      ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Ztl, maskTopLeft_def]
      split_ifs <;> simp
    have htri : ‖(Matrix.of Z)ᴴ.toEuclideanLin u‖ ≤
        ‖(Matrix.of Ztl)ᴴ.toEuclideanLin u‖ +
          ‖(Matrix.of (maskTopLeft p n (k * p) (k * n) Z))ᴴ.toEuclideanLin u‖ := by
      rw [hsplit, Matrix.conjTranspose_add, map_add, LinearMap.add_apply]
      exact norm_add_le _ _
    let u₀ : EuclideanSpace ℂ (Fin p) :=
      WithLp.toLp 2 (fun i : Fin p ↦ u ⟨i.val, Nat.lt_of_lt_of_le i.isLt hp_le⟩)
    have hu₀_norm : ‖u₀‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← one_pow 2, ← hu_norm, EuclideanSpace.norm_sq_eq]
      rw [← sum_fin_dite_lt hp_le (fun i : Fin p ↦ ‖u₀ i‖ ^ 2)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · rfl
      · positivity
    have hZtl_sq : ‖(Matrix.of Ztl)ᴴ.toEuclideanLin u‖ ^ 2 ≤ (k : ℝ)⁻¹ * lamX := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord (j : Fin (k * n)) :
          ‖((Matrix.of Ztl)ᴴ.toEuclideanLin u) j‖ ^ 2 =
            if hj : j.val < n then
              (k : ℝ)⁻¹ * ‖((Matrix.of X)ᴴ.toEuclideanLin u₀) ⟨j.val, hj⟩‖ ^ 2 else 0 := by
        split_ifs with hj
        · have heq : ((Matrix.of Ztl)ᴴ.toEuclideanLin u) j =
              ((Real.sqrt k : ℝ) : ℂ)⁻¹ * ((Matrix.of X)ᴴ.toEuclideanLin u₀) ⟨j.val, hj⟩ := by
            change ∑ i : Fin (k * p), star (Ztl i j) * u i =
              ((Real.sqrt k : ℝ) : ℂ)⁻¹ * ∑ i : Fin p, star (X i ⟨j.val, hj⟩) * u₀ i
            have hrew : (fun i : Fin (k * p) ↦ star (Ztl i j) * u i) =
                fun i : Fin (k * p) ↦ if hi : i.val < p then
                  star (Z ⟨i.val, Nat.lt_of_lt_of_le hi hp_le⟩ j) *
                    u ⟨i.val, Nat.lt_of_lt_of_le hi hp_le⟩
                else 0 := by
              ext i; dsimp only [Ztl]
              by_cases hi : i.val < p
              · simp [hi, hj]
              · simp [hi]
            rw [hrew, sum_fin_dite_lt hp_le (fun i : Fin p ↦
              star (Z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hp_le⟩ j) *
                u ⟨i.val, Nat.lt_of_lt_of_le i.isLt hp_le⟩), Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hj_eq : (⟨j.val, Nat.lt_of_lt_of_le hj hn_le⟩ : Fin (k * n)) = j := Fin.ext rfl
            have hZ_eq : Z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hp_le⟩ j =
                ((Real.sqrt k : ℝ) : ℂ)⁻¹ * X i ⟨j.val, hj⟩ := by
              simpa [hj_eq] using hZ_tl_eq i ⟨j.val, hj⟩
            rw [hZ_eq, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
            dsimp only [u₀]; ring
          rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqk_pos.le,
            mul_pow, inv_pow, Real.sq_sqrt hk_pos.le]
        · have h0 : ((Matrix.of Ztl)ᴴ.toEuclideanLin u) j = 0 := by
            change ∑ i : Fin (k * p), star (Ztl i j) * u i = 0
            exact Finset.sum_eq_zero fun i _ ↦ by
              have hZ0 : Ztl i j = 0 := by dsimp only [Ztl]; simp [hj]
              rw [hZ0, star_zero, zero_mul]
          rw [h0, norm_zero, zero_pow two_ne_zero]
      simp_rw [hcoord, sum_fin_dite_lt hn_le
        (fun j : Fin n ↦ (k : ℝ)⁻¹ * ‖((Matrix.of X)ᴴ.toEuclideanLin u₀) j‖ ^ 2),
        ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
      have hray := norm_sq_conjTranspose_le_eigenvalues₀_zero (by omega) (Matrix.of X) u₀
      have hlamX_nn : 0 ≤ lamX := by
        obtain ⟨v, _, hveq⟩ := exists_unit_norm_sq_conjTranspose_eq_eigenvalues₀ (by omega)
          (Matrix.of X)
        dsimp only [lamX]; exact hveq ▸ sq_nonneg _
      calc (k : ℝ)⁻¹ * ‖(Matrix.of X)ᴴ.toEuclideanLin u₀‖ ^ 2
          ≤ (k : ℝ)⁻¹ * (lamX * ‖u₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hray (inv_nonneg.mpr hk_pos.le)
        _ ≤ (k : ℝ)⁻¹ * (lamX * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu₀_norm hlamX_nn)
              (inv_nonneg.mpr hk_pos.le)
        _ = (k : ℝ)⁻¹ * lamX := by rw [mul_one]
    have hZtl_le : ‖(Matrix.of Ztl)ᴴ.toEuclideanLin u‖ ≤ (Real.sqrt k)⁻¹ * Real.sqrt lamX := by
      have h1 := Real.sqrt_le_sqrt hZtl_sq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (inv_nonneg.mpr hk_pos.le),
        Real.sqrt_inv] at h1
      exact h1
    have hlamZ_eq : Real.sqrt lamZ = ‖(Matrix.of Z)ᴴ.toEuclideanLin u‖ := by
      dsimp only [lamZ]; rw [← hu_eq, Real.sqrt_sq (norm_nonneg _)]
    rw [hlamZ_eq]
    linarith [hY u hu_norm.le]

private lemma map_uncurry_pi_row {p n : ℕ} (ν : Fin p → Fin n → Measure ℂ)
    [∀ i j, IsProbabilityMeasure (ν i j)] :
    (Measure.pi (entryRowMeasure ν)).map
      (fun (Y : Fin p → Fin n → ℂ) (idx : Fin p × Fin n) ↦ Y idx.1 idx.2) =
    Measure.pi (fun idx : Fin p × Fin n ↦ ν idx.1 idx.2) := by
  let g : (Fin p → Fin n → ℂ) → (Fin p × Fin n → ℂ) := fun Y idx ↦ Y idx.1 idx.2
  have hg_meas : Measurable g :=
    measurable_pi_iff.mpr fun idx ↦ (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hg_meas (MeasurableSet.univ_pi hs)]
  have hpre : g ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin p ↦ Set.univ.pi (fun j : Fin n ↦ s (i, j))) := by
    ext Y; simp [g, Set.mem_pi]
  have hpi_eq : entryRowMeasure ν = fun i ↦ Measure.pi (ν i) :=
    funext fun i ↦ entryRowMeasure_def ν i
  rw [hpre, hpi_eq, Measure.pi_pi]
  simp_rw [Measure.pi_pi, Fintype.prod_prod_type]

private lemma map_dataMatrix_eq_pi_row {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p n : ℕ}
    (X : Ω → Matrix (Fin p) (Fin n) ℂ)
    (haem : ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P)
    (hind : iIndepFun (fun idx : Fin p × Fin n ↦ fun ω ↦ X ω idx.1 idx.2) P) :
    let ν : Fin p → Fin n → Measure ℂ := fun i j ↦ P.map (fun ω ↦ X ω i j)
    P.map (fun ω (i : Fin p) (j : Fin n) ↦ X ω i j) = Measure.pi (entryRowMeasure ν) := by
  intro ν
  let e : (Fin p × Fin n → ℂ) → (Fin p → Fin n → ℂ) := fun f i j ↦ f (i, j)
  let g : (Fin p → Fin n → ℂ) → (Fin p × Fin n → ℂ) := fun Y idx ↦ Y idx.1 idx.2
  have he_meas : Measurable e :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
  have hg_meas : Measurable g :=
    measurable_pi_iff.mpr fun idx ↦ (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
  have hpi_prod : P.map (fun ω (idx : Fin p × Fin n) ↦ X ω idx.1 idx.2) =
      Measure.pi (fun idx : Fin p × Fin n ↦ ν idx.1 idx.2) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun idx : Fin p × Fin n ↦ haem idx.1 idx.2)).mp hind
  have hg_map : (Measure.pi (entryRowMeasure ν)).map g =
      Measure.pi (fun idx : Fin p × Fin n ↦ ν idx.1 idx.2) :=
    @map_uncurry_pi_row p n ν
      (fun i j ↦ (Measure.isProbabilityMeasure_map_iff (haem i j)).mpr inferInstance)
  have hflat_aem : AEMeasurable (fun ω (idx : Fin p × Fin n) ↦ X ω idx.1 idx.2) P :=
    aemeasurable_pi_iff.mpr fun idx ↦ haem idx.1 idx.2
  have hlhs : (P.map (fun ω (idx : Fin p × Fin n) ↦ X ω idx.1 idx.2)).map e =
      P.map (fun ω (i : Fin p) (j : Fin n) ↦ X ω i j) := by
    rw [AEMeasurable.map_map_of_aemeasurable he_meas.aemeasurable hflat_aem]; rfl
  have hrhs : ((Measure.pi (entryRowMeasure ν)).map g).map e = Measure.pi (entryRowMeasure ν) := by
    rw [Measure.map_map he_meas hg_meas]
    exact Measure.map_id
  rw [← hlhs, hpi_prod, ← hg_map, hrhs]

/-- Single dyadic band bound via block-padding of size `(k p) × (k n)`:
`P(a₀² * k < λ_0(X Xᴴ) ≤ 2 * a₀² * k) ≤ 2 * (k * n)⁻ᴰ` whenever `k * n ≥ N₀`. -/
private lemma product_entry_topEigenvalue_dyadic_band_le {γMin γMax δ D : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hδ : 0 < δ) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n p k : ℕ), N₀ ≤ k * n → (hp : 1 ≤ p) → (hn : 1 ≤ n) → (hk : 1 ≤ k) →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      (Measure.pi (entryRowMeasure ν)).real {Y : Fin p → Fin n → ℂ |
        (marchenkoPasturUpperEdge γMax + δ) * (k : ℝ) <
          (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ ∧
        (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤
          2 * (marchenkoPasturUpperEdge γMax + δ) * (k : ℝ)} ≤ 2 * ((k * n : ℕ) : ℝ) ^ (-D) := by
  let a₀ : ℝ := Real.sqrt (marchenkoPasturUpperEdge γMax + δ)
  let M_max : ℝ := (Real.sqrt 2 * a₀ + 16 * Real.sqrt (γMax + 1)) ^ 2
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  have ha₀_sq : a₀ ^ 2 = marchenkoPasturUpperEdge γMax + δ :=
    Real.sq_sqrt (by linarith [one_le_marchenkoPasturUpperEdge γMax])
  have hM_ge : marchenkoPasturUpperEdge γMax + δ ≤ M_max := by
    rw [← ha₀_sq]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
    have h1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    nlinarith [Real.sqrt_nonneg (marchenkoPasturUpperEdge γMax + δ), Real.sqrt_nonneg (γMax + 1)]
  let μ' : ℕ → ℝ := fun r ↦ max (μ r) 1
  obtain ⟨N_ioc, hN_ioc1, hioc⟩ :=
    product_entry_topEigenvalue_mem_Ioc_le hγMin hγ_le hδ hM_ge hD μ'
  refine ⟨max N_ioc 2, le_max_right _ _,
    fun n p k hkn hp hn hk hγ_lo hγ_hi ν _ hmean hvar hmom ↦ ?_⟩
  have hN_ge2 : 2 ≤ k * n := le_trans (le_max_right _ _) hkn
  have hN_ge1 : 1 ≤ k * n := by omega
  have hP'_ge1 : 1 ≤ k * p := Nat.mul_pos hk hp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsqkC : ((Real.sqrt k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqk_pos.ne'
  have hp_le : p ≤ k * p := Nat.le_mul_of_pos_left p hk
  have hn_le : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  have hratio_eq : ((k * p : ℕ) : ℝ) / ((k * n : ℕ) : ℝ) = (p : ℝ) / n := by
    push_cast; field_simp [hk_pos.ne', hn_pos.ne']
  let scaleInv : ℂ → ℂ := fun z ↦ ((Real.sqrt k : ℝ) : ℂ)⁻¹ * z
  have hsc_meas : Measurable scaleInv := (continuous_const.mul continuous_id).measurable
  let ν_full : Fin (k * p) → Fin (k * n) → Measure ℂ := fun i j ↦
    if hi : i.val < p then
      if hj : j.val < n then (ν ⟨i.val, hi⟩ ⟨j.val, hj⟩).map scaleInv
      else rademacherMeasure (k * n)
    else rademacherMeasure (k * n)
  have hprob_full : ∀ (i : Fin (k * p)) (j : Fin (k * n)), IsProbabilityMeasure (ν_full i j) := by
    intro i j; dsimp only [ν_full]
    split_ifs with hi hj
    · exact (Measure.isProbabilityMeasure_map_iff hsc_meas.aemeasurable).mpr inferInstance
    · exact isProbabilityMeasure_rademacherMeasure (k * n)
    · exact isProbabilityMeasure_rademacherMeasure (k * n)
  have hRad : ∀ (i : Fin (k * p)) (j : Fin (k * n)), ¬(i.val < p ∧ j.val < n) →
      ν_full i j = rademacherMeasure (k * n) := by
    intro i j htl; dsimp only [ν_full]; split_ifs with hi hj
    · exact (htl ⟨hi, hj⟩).elim
    · rfl
    · rfl
  have hmean_full (i : Fin (k * p)) (j : Fin (k * n)) : ∫ z, z ∂(ν_full i j) = 0 := by
    dsimp only [ν_full]; split_ifs with hi hj
    · change ∫ z, id z ∂((ν ⟨i.val, hi⟩ ⟨j.val, hj⟩).map scaleInv) = 0
      rw [integral_map hsc_meas.aemeasurable aestronglyMeasurable_id]
      dsimp only [id_eq, scaleInv]
      rw [integral_const_mul, hmean ⟨i.val, hi⟩ ⟨j.val, hj⟩, mul_zero]
    · exact (rademacherMeasure_moments hN_ge1).1
    · exact (rademacherMeasure_moments hN_ge1).1
  have hvar_full (i : Fin (k * p)) (j : Fin (k * n)) :
      ∫ z, ‖z‖ ^ 2 ∂(ν_full i j) = ((k * n : ℕ) : ℝ)⁻¹ := by
    dsimp only [ν_full]; split_ifs with hi hj
    · have hcont2 : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
      rw [integral_map hsc_meas.aemeasurable hcont2.aestronglyMeasurable]
      have hrew : (fun z : ℂ ↦ ‖scaleInv z‖ ^ 2) = fun z ↦ (k : ℝ)⁻¹ * ‖z‖ ^ 2 := by
        ext z; dsimp only [scaleInv]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqk_pos.le,
          mul_pow, inv_pow, Real.sq_sqrt hk_pos.le]
      rw [hrew, integral_const_mul, hvar ⟨i.val, hi⟩ ⟨j.val, hj⟩]
      push_cast; rw [mul_inv]
    · exact (rademacherMeasure_moments hN_ge1).2.1
    · exact (rademacherMeasure_moments hN_ge1).2.1
  have hmom_full (i : Fin (k * p)) (j : Fin (k * n)) (r : ℕ) (hr : 1 ≤ r) :
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt (k * n : ℕ) : ℝ) : ℂ) * z‖ ^ r) (ν_full i j) ∧
      ∫ z : ℂ, ‖((Real.sqrt (k * n : ℕ) : ℝ) : ℂ) * z‖ ^ r ∂(ν_full i j) ≤ μ' r := by
    dsimp only [ν_full]; split_ifs with hi hj
    · have hsc : ∀ z : ℂ, ((Real.sqrt (k * n : ℕ) : ℝ) : ℂ) * scaleInv z =
          ((Real.sqrt n : ℝ) : ℂ) * z := by
        intro z; dsimp only [scaleInv]
        rw [Nat.cast_mul, Real.sqrt_mul hk_pos.le, Complex.ofReal_mul, mul_assoc,
          mul_left_comm ((Real.sqrt n : ℝ) : ℂ), ← mul_assoc, mul_inv_cancel₀ hsqkC, one_mul]
      obtain ⟨hint, hbd⟩ := hmom ⟨i.val, hi⟩ ⟨j.val, hj⟩ r hr
      have hcont_r : Continuous (fun z : ℂ ↦ ‖((Real.sqrt (k * n : ℕ) : ℝ) : ℂ) * z‖ ^ r) := by
        fun_prop
      refine ⟨(integrable_map_measure hcont_r.aestronglyMeasurable hsc_meas.aemeasurable).mpr
          (by simpa only [Function.comp_def, hsc] using hint), ?_⟩
      rw [integral_map hsc_meas.aemeasurable hcont_r.aestronglyMeasurable]
      simpa only [hsc] using hbd.trans (le_max_left _ _)
    · obtain ⟨hint, hbd⟩ := (rademacherMeasure_moments hN_ge1).2.2 r hr
      exact ⟨hint, hbd.le.trans (le_max_right _ _)⟩
    · obtain ⟨hint, hbd⟩ := (rademacherMeasure_moments hN_ge1).2.2 r hr
      exact ⟨hint, hbd.le.trans (le_max_right _ _)⟩
  have hcore : ∀ [∀ i j, IsProbabilityMeasure (ν_full i j)],
      (Measure.pi (entryRowMeasure ν)).real {Y : Fin p → Fin n → ℂ |
        (marchenkoPasturUpperEdge γMax + δ) * (k : ℝ) <
          (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ ∧
        (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤
          2 * (marchenkoPasturUpperEdge γMax + δ) * (k : ℝ)} ≤
        2 * ((k * n : ℕ) : ℝ) ^ (-D) := by
    intro _
    let Q_flat : Measure (Fin (k * p) × Fin (k * n) → ℂ) :=
      Measure.pi (fun idx : Fin (k * p) × Fin (k * n) ↦ ν_full idx.1 idx.2)
    let Q_row : Measure (Fin (k * p) → Fin (k * n) → ℂ) := Measure.pi (entryRowMeasure ν_full)
    let uncurryF : (Fin (k * p) → Fin (k * n) → ℂ) → (Fin (k * p) × Fin (k * n) → ℂ) :=
      fun Z idx ↦ Z idx.1 idx.2
    have hQ_map : Q_row.map uncurryF = Q_flat := map_uncurry_pi_row ν_full
    let π_X : (Fin (k * p) × Fin (k * n) → ℂ) → (Fin p → Fin n → ℂ) := fun Z i j ↦
      ((Real.sqrt k : ℝ) : ℂ) * Z (⟨i.val, Nat.lt_of_lt_of_le i.isLt hp_le⟩,
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn_le⟩)
    let π_Y : (Fin (k * p) × Fin (k * n) → ℂ) → (Fin (k * p) → Fin (k * n) → ℂ) :=
      fun Z ↦ maskTopLeft p n (k * p) (k * n) (fun i j ↦ Z (i, j))
    let S_top : Finset (Fin (k * p) × Fin (k * n)) :=
      Finset.univ.filter fun idx ↦ idx.1.val < p ∧ idx.2.val < n
    let S_bot : Finset (Fin (k * p) × Fin (k * n)) := S_topᶜ
    have hπX_meas : Measurable π_X :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        (continuous_const.mul continuous_id).measurable.comp (measurable_pi_apply _)
    have hπX_indep : IndepFun π_X π_Y Q_flat := by
      let fX : ((idx : S_top) → ℂ) → (Fin p → Fin n → ℂ) := fun g i j ↦
        ((Real.sqrt k : ℝ) : ℂ) *
          g ⟨(⟨i.val, Nat.lt_of_lt_of_le i.isLt hp_le⟩, ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn_le⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, j.isLt⟩⟩
      let fY : ((idx : S_bot) → ℂ) → (Fin (k * p) → Fin (k * n) → ℂ) := fun g i j ↦
        if htl : i.val < p ∧ j.val < n then 0
        else g ⟨(i, j), Finset.mem_compl.mpr (by simp [S_top, htl])⟩
      have hfX_meas : Measurable fX :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          (continuous_const.mul continuous_id).measurable.comp (measurable_pi_apply _)
      have hfY_meas : Measurable fY :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
          change Measurable (fun g : (idx : S_bot) → ℂ ↦
            if htl : i.val < p ∧ j.val < n then 0
            else g ⟨(i, j), Finset.mem_compl.mpr (by simp [S_top, htl])⟩)
          split_ifs
          · exact measurable_const
          · exact measurable_pi_apply _
      have hind := (iIndepFun_pi (μ := fun idx : Fin (k * p) × Fin (k * n) ↦ ν_full idx.1 idx.2)
        (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun_finset S_top S_bot
        disjoint_compl_right (fun idx ↦ measurable_pi_apply idx)
      have hπY_eq :
          π_Y = fY ∘ fun (a : Fin (k * p) × Fin (k * n) → ℂ) (i : S_bot) ↦ id (a i.1) := by
        ext Z i j; simp only [Function.comp_apply, id_eq, π_Y, maskTopLeft_def, fY]
        split_ifs <;> rfl
      rw [hπY_eq]
      exact hind.comp hfX_meas hfY_meas
    have hπX_law : Q_flat.map π_X = Measure.pi (entryRowMeasure ν) := by
      let π_X_flat : (Fin (k * p) × Fin (k * n) → ℂ) → (Fin p × Fin n → ℂ) := fun Z idx ↦
        π_X Z idx.1 idx.2
      have hπXf_meas : Measurable π_X_flat :=
        measurable_pi_iff.mpr fun idx ↦
          (continuous_const.mul continuous_id).measurable.comp (measurable_pi_apply _)
      have hflat_eq :
          Q_flat.map π_X_flat = Measure.pi (fun idx : Fin p × Fin n ↦ ν idx.1 idx.2) := by
        symm
        refine Measure.pi_eq fun s hs ↦ ?_
        rw [Measure.map_apply hπXf_meas (MeasurableSet.univ_pi hs)]
        let t : Fin (k * p) × Fin (k * n) → Set ℂ := fun idx ↦
          if hi : idx.1.val < p then
            if hj : idx.2.val < n then
              (fun z : ℂ ↦ ((Real.sqrt k : ℝ) : ℂ) * z) ⁻¹' s (⟨idx.1.val, hi⟩, ⟨idx.2.val, hj⟩)
            else Set.univ
          else Set.univ
        have hpre : π_X_flat ⁻¹' Set.univ.pi s = Set.univ.pi t := by
          ext Z; simp only [Set.mem_preimage, Set.mem_univ_pi, π_X_flat, π_X, t]
          constructor
          · intro h idx; split_ifs with hi hj
            · exact h (⟨idx.1.val, hi⟩, ⟨idx.2.val, hj⟩)
            · trivial
            · trivial
          · intro h idx
            have h1 := h (⟨idx.1.val, Nat.lt_of_lt_of_le idx.1.isLt hp_le⟩,
              ⟨idx.2.val, Nat.lt_of_lt_of_le idx.2.isLt hn_le⟩)
            simpa [idx.1.isLt, idx.2.isLt] using h1
        rw [hpre, Measure.pi_pi]
        have hfac (idx : Fin (k * p) × Fin (k * n)) :
            ν_full idx.1 idx.2 (t idx) =
              if hi : idx.1.val < p then
                if hj : idx.2.val < n then ν ⟨idx.1.val, hi⟩ ⟨idx.2.val, hj⟩
                  (s (⟨idx.1.val, hi⟩, ⟨idx.2.val, hj⟩))
                else 1
              else 1 := by
          dsimp only [ν_full, t]; split_ifs with hi hj
          · have hmul_meas : Measurable (fun z : ℂ ↦ ((Real.sqrt k : ℝ) : ℂ) * z) :=
              (continuous_const.mul continuous_id).measurable
            rw [Measure.map_apply hsc_meas (hmul_meas (hs _))]
            congr 1; ext z; simp [scaleInv, ← mul_assoc, mul_inv_cancel₀ hsqkC]
          · exact (isProbabilityMeasure_rademacherMeasure (k * n)).measure_univ
          · exact (isProbabilityMeasure_rademacherMeasure (k * n)).measure_univ
        simp_rw [hfac, Fintype.prod_prod_type]
        have hprod_fin {m M : ℕ} (hm : m ≤ M) (f : Fin m → ℝ≥0∞) :
            ∏ i : Fin M, (if hi : i.val < m then f ⟨i.val, hi⟩ else 1) = ∏ i : Fin m, f i := by
          classical
          have h1 : ∏ i : Fin M, (if hi : i.val < m then f ⟨i.val, hi⟩ else 1) =
              ∏ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < m),
                (if hi : i.val < m then f ⟨i.val, hi⟩ else 1) := by
            symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
          rw [h1]; symm
          exact Finset.prod_bij
            (fun (i : Fin m) _ ↦ (⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ : Fin M))
            (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
            (fun a _ b _ h ↦ Fin.ext (by simpa using h))
            (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun i _ ↦ by simp [i.isLt])
        have hinner (i : Fin (k * p)) :
            (∏ j : Fin (k * n), if hi : i.val < p then
              if hj : j.val < n then ν ⟨i.val, hi⟩ ⟨j.val, hj⟩
                (s (⟨i.val, hi⟩, ⟨j.val, hj⟩)) else 1
              else 1) =
              if hi : i.val < p then ∏ j : Fin n, ν ⟨i.val, hi⟩ j (s (⟨i.val, hi⟩, j)) else 1 := by
          split_ifs with hi
          · exact hprod_fin hn_le (fun j : Fin n ↦ ν ⟨i.val, hi⟩ j (s (⟨i.val, hi⟩, j)))
          · simp
        simp_rw [hinner]
        exact hprod_fin hp_le (fun i : Fin p ↦ ∏ j : Fin n, ν i j (s (i, j)))
      let curryF : (Fin p × Fin n → ℂ) → (Fin p → Fin n → ℂ) := fun f i j ↦ f (i, j)
      have hcurry_meas : Measurable curryF :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
      have hcomp : π_X = curryF ∘ π_X_flat := rfl
      rw [hcomp, ← Measure.map_map hcurry_meas hπXf_meas, hflat_eq,
        ← map_uncurry_pi_row ν, Measure.map_map hcurry_meas
          (measurable_pi_iff.mpr fun idx ↦
            (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1))]
      exact Measure.map_id
    let A : Set (Fin p → Fin n → ℂ) := {Y : Fin p → Fin n → ℂ |
      (marchenkoPasturUpperEdge γMax + δ) * (k : ℝ) <
        (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; omega⟩ ∧
      (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤
        2 * (marchenkoPasturUpperEdge γMax + δ) * (k : ℝ)}
    let B : Set (Fin (k * p) → Fin (k * n) → ℂ) := {W : Fin (k * p) → Fin (k * n) → ℂ |
      ∀ u : EuclideanSpace ℂ (Fin (k * p)), ‖u‖ ≤ 1 →
        ‖(Matrix.of W)ᴴ.toEuclideanLin u‖ ≤ 16 * Real.sqrt (γMax + 1)}
    have hA_meas : MeasurableSet A :=
      (isOpen_lt continuous_const (continuous_eigenvalues₀_of_entries _)).measurableSet.inter
        (isClosed_le (continuous_eigenvalues₀_of_entries _) continuous_const).measurableSet
    have hB_meas : MeasurableSet B := by
      have hclosed : IsClosed B := by
        have hrew : B = ⋂ u : {u : EuclideanSpace ℂ (Fin (k * p)) // ‖u‖ ≤ 1},
            {W : Fin (k * p) → Fin (k * n) → ℂ |
              ‖(Matrix.of W)ᴴ.toEuclideanLin u.1‖ ≤ 16 * Real.sqrt (γMax + 1)} := by
          ext W; simp [B]
        rw [hrew]
        refine isClosed_iInter fun u ↦ isClosed_le ?_ continuous_const
        have hcont_norm : Continuous (fun W : Fin (k * p) → Fin (k * n) → ℂ ↦
            Real.sqrt (∑ j : Fin (k * n), ‖∑ i : Fin (k * p), star (W i j) * u.1 i‖ ^ 2)) := by
          fun_prop
        refine hcont_norm.congr fun W ↦ ?_
        rw [EuclideanSpace.norm_eq]; rfl
      exact hclosed.measurableSet
    let C_loc : Set (Fin (k * p) → Fin (k * n) → ℂ) := {Z : Fin (k * p) → Fin (k * n) → ℂ |
      marchenkoPasturUpperEdge γMax + δ <
        (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Z)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.mul_pos hk hp⟩ ∧
      (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Z)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.mul_pos hk hp⟩ ≤ M_max}
    have hsub_loc : π_X ⁻¹' A ∩ π_Y ⁻¹' B ⊆
        (fun Z (i : Fin (k * p)) (j : Fin (k * n)) ↦ Z (i, j)) ⁻¹' C_loc := by
      intro Z ⟨hZA, hZB⟩
      let Zmat : Fin (k * p) → Fin (k * n) → ℂ := fun i j ↦ Z (i, j)
      obtain ⟨hlo, hhi⟩ := block_embedding_eigenvalues₀_bounds hp hk Zmat hZB
      have hA_lo : marchenkoPasturUpperEdge γMax + δ <
          (k : ℝ)⁻¹ * (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of (π_X Z))).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
        have h1 := hZA.1
        rw [← div_eq_inv_mul, lt_div_iff₀ hk_pos]; exact h1
      have hA_hi : (Real.sqrt k)⁻¹ *
          Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self (Matrix.of (π_X Z))).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩) ≤ Real.sqrt 2 * a₀ := by
        have h1 : (k : ℝ)⁻¹ *
            (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of (π_X Z))).eigenvalues₀
              ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 2 * (marchenkoPasturUpperEdge γMax + δ) := by
          rw [← div_eq_inv_mul, div_le_iff₀ hk_pos]; exact hZA.2
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (inv_nonneg.mpr hk_pos.le), Real.sqrt_inv,
          Real.sqrt_mul zero_le_two] at h2
        exact h2
      have hsq_le : Real.sqrt
          ((Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Zmat)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact Nat.mul_pos hk hp⟩) ≤
          Real.sqrt 2 * a₀ + 16 * Real.sqrt (γMax + 1) := by linarith
      have hZ_hi : (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Zmat)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.mul_pos hk hp⟩ ≤ M_max := by
        have hnn : 0 ≤ (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Zmat)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact Nat.mul_pos hk hp⟩ := by
          obtain ⟨v, _, hveq⟩ := exists_unit_norm_sq_conjTranspose_eq_eigenvalues₀
            (Nat.mul_pos hk hp) (Matrix.of Zmat)
          exact hveq ▸ sq_nonneg _
        rw [← Real.sq_sqrt hnn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
      exact ⟨lt_of_lt_of_le hA_lo hlo, hZ_hi⟩
    have hQ_inter : Q_flat.real (π_X ⁻¹' A ∩ π_Y ⁻¹' B) =
        (Measure.pi (entryRowMeasure ν)).real A * Q_flat.real (π_Y ⁻¹' B) := by
      have h1 := hπX_indep.measure_inter_preimage_eq_mul A B hA_meas hB_meas
      rw [measureReal_def, h1, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      congr 1
      rw [← hπX_law, measureReal_def, measureReal_def, Measure.map_apply hπX_meas hA_meas]
    have hB_half : (1 / 2 : ℝ) ≤ Q_flat.real (π_Y ⁻¹' B) :=
      prob_maskTopLeft_opNorm_le_ge_half hγMax hN_ge2 (hratio_eq.symm ▸ hγ_hi) ν_full hRad
    have hC_loc_le : Q_flat.real
        ((fun Z (i : Fin (k * p)) (j : Fin (k * n)) ↦ Z (i, j)) ⁻¹' C_loc) ≤
        ((k * n : ℕ) : ℝ) ^ (-D) := by
      have hC_meas : MeasurableSet C_loc :=
        (isOpen_lt continuous_const (continuous_eigenvalues₀_of_entries _)).measurableSet.inter
          (isClosed_le (continuous_eigenvalues₀_of_entries _) continuous_const).measurableSet
      have hcurry_meas : Measurable (fun (Z : Fin (k * p) × Fin (k * n) → ℂ)
          (i : Fin (k * p)) (j : Fin (k * n)) ↦ Z (i, j)) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
      have huncurry_meas : Measurable uncurryF :=
        measurable_pi_iff.mpr fun idx ↦ (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
      have hmap_back :
          Q_flat.map (fun Z (i : Fin (k * p)) (j : Fin (k * n)) ↦ Z (i, j)) = Q_row := by
        rw [← hQ_map, Measure.map_map hcurry_meas huncurry_meas]
        exact Measure.map_id
      have hpre_eq :
          Q_flat.real ((fun Z (i : Fin (k * p)) (j : Fin (k * n)) ↦ Z (i, j)) ⁻¹' C_loc) =
            Q_row.real C_loc := by
        rw [← hmap_back, measureReal_def, measureReal_def, Measure.map_apply hcurry_meas hC_meas]
      rw [hpre_eq]
      exact hioc (k * n) (k * p) (le_trans (le_max_left _ _) hkn) hP'_ge1
        (hratio_eq.symm ▸ hγ_lo) (hratio_eq.symm ▸ hγ_hi) ν_full hmean_full hvar_full hmom_full
    have hprod_le : (Measure.pi (entryRowMeasure ν)).real A * (1 / 2 : ℝ) ≤
        ((k * n : ℕ) : ℝ) ^ (-D) :=
      (mul_le_mul_of_nonneg_left hB_half measureReal_nonneg).trans
        (hQ_inter ▸ (measureReal_mono hsub_loc).trans hC_loc_le)
    linarith
  exact @hcore hprob_full

/-- Product-measure coarse spectral-norm bound:
`P(λ_0(X Xᴴ) > marchenkoPasturUpperEdge γMax + δ) ≤ n⁻ᴰ` for all sufficiently large `n`. -/
private lemma product_entry_topEigenvalue_gt_upperEdge_add_le {γMin γMax δ D : ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax) (hδ : 0 < δ) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → (hp : 1 ≤ p) →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      (Measure.pi (entryRowMeasure ν)).real {Y : Fin p → Fin n → ℂ |
        marchenkoPasturUpperEdge γMax + δ <
          (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩} ≤ (n : ℝ) ^ (-D) := by
  obtain ⟨N_cube, hNc1, hcube⟩ := product_entry_topEigenvalue_gt_cube_le γMax (D + 1) μ
  obtain ⟨N_band, hNb2, hband⟩ :=
    product_entry_topEigenvalue_dyadic_band_le hγMin hγ_le hδ (show 0 < D + 2 by linarith) μ
  obtain ⟨N_sum, _, hN_sum⟩ := exists_nat_const_mul_rpow_neg_le_one (C := 12) (α := 1) one_pos
  refine ⟨max (max N_cube N_band) N_sum,
    le_trans hNc1 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans hNc1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  let E₀ : ℝ := marchenkoPasturUpperEdge γMax + δ
  have hE₀_gt1 : 1 < E₀ := by dsimp only [E₀]; linarith [one_le_marchenkoPasturUpperEdge γMax]
  let Band (m : ℕ) : Set (Fin p → Fin n → ℂ) := {Y : Fin p → Fin n → ℂ |
    E₀ * ((2 ^ m : ℕ) : ℝ) <
      (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ ∧
    (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 2 * E₀ * ((2 ^ m : ℕ) : ℝ)}
  let Cube : Set (Fin p → Fin n → ℂ) := {Y : Fin p → Fin n → ℂ |
    (n : ℝ) ^ (3 : ℕ) <
      (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩}
  have hsub : {Y : Fin p → Fin n → ℂ |
      E₀ < (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩} ⊆
      Cube ∪ ⋃ m ∈ Finset.range (3 * n), Band m := by
    intro Y hY
    by_cases hC : Y ∈ Cube
    · exact Or.inl hC
    · refine Or.inr ?_
      set lam := (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩
      have hlam_le : lam ≤ (n : ℝ) ^ (3 : ℕ) := not_lt.mp hC
      have h2pow : (n : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (3 * n) := by
        have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
        have h3 := pow_lt_pow_left₀ h1 (Nat.cast_nonneg n) (by norm_num : 3 ≠ 0)
        rw [← pow_mul, mul_comm n 3] at h3; exact h3
      have htop : lam ≤ 2 * E₀ * ((2 ^ (3 * n - 1) : ℕ) : ℝ) := by
        have h3n : 3 * n - 1 + 1 = 3 * n := by omega
        have hpow_eq : 2 * ((2 ^ (3 * n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (3 * n) := by
          push_cast; rw [← pow_succ', h3n]
        calc lam ≤ (n : ℝ) ^ (3 : ℕ) := hlam_le
          _ ≤ (2 : ℝ) ^ (3 * n) := h2pow.le
          _ = 1 * (2 : ℝ) ^ (3 * n) := (one_mul _).symm
          _ ≤ E₀ * (2 : ℝ) ^ (3 * n) := mul_le_mul_of_nonneg_right hE₀_gt1.le (by positivity)
          _ = 2 * E₀ * ((2 ^ (3 * n - 1) : ℕ) : ℝ) := by rw [← hpow_eq]; ring
      have hex : ∃ m : ℕ, lam ≤ 2 * E₀ * ((2 ^ m : ℕ) : ℝ) := ⟨3 * n - 1, htop⟩
      classical
      let m := Nat.find hex
      have hm_spec : lam ≤ 2 * E₀ * ((2 ^ m : ℕ) : ℝ) := Nat.find_spec hex
      have hm_lt : m < 3 * n := by
        have hle : m ≤ 3 * n - 1 := Nat.find_min' hex htop
        omega
      have hm_lo : E₀ * ((2 ^ m : ℕ) : ℝ) < lam := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · simpa [hm0] using hY
        · have hprev := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)
          push Not at hprev
          have hpow_eq : 2 * ((2 ^ (m - 1) : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
            push_cast; rw [← pow_succ', Nat.sub_add_cancel hm_pos]
          linarith [show 2 * E₀ * ((2 ^ (m - 1) : ℕ) : ℝ) = E₀ * ((2 ^ m : ℕ) : ℝ) by
            rw [← hpow_eq]; ring]
      exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm_lt, hm_lo, hm_spec⟩
  have h1 : (Measure.pi (entryRowMeasure ν)).real {Y | E₀ <
        (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; omega⟩} ≤
      (Measure.pi (entryRowMeasure ν)).real Cube +
        ∑ m ∈ Finset.range (3 * n), (Measure.pi (entryRowMeasure ν)).real (Band m) :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_le_sum_of_subset_biUnion (Set.Subset.refl _))))
  have hCube_le : (Measure.pi (entryRowMeasure ν)).real Cube ≤ (n : ℝ) ^ (-(D + 1)) :=
    hcube n p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) hp hγ_hi ν hmom
  have hBand_le (m : ℕ) :
      (Measure.pi (entryRowMeasure ν)).real (Band m) ≤ 2 * (n : ℝ) ^ (-(D + 2)) := by
    have hk1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hkn : N_band ≤ 2 ^ m * n :=
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn).trans
        (Nat.le_mul_of_pos_left n hk1)
    refine (hband n p (2 ^ m) hkn hp hn1 hk1 hγ_lo hγ_hi ν hmean hvar hmom).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hle : (n : ℝ) ≤ ((2 ^ m * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hk1
    exact Real.rpow_le_rpow_of_nonpos hn_pos hle (by linarith)
  have h12 : 12 * (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 := hN_sum n (le_trans (le_max_right _ _) hn)
  have hadd1 : (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D) = (n : ℝ) ^ (-(D + 1)) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hadd2 : (n : ℝ) * (n : ℝ) ^ (-(D + 2)) = (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D) := by
    rw [← Real.rpow_one_add' hn_pos.le (by linarith), ← Real.rpow_add hn_pos]; congr 1; ring
  calc (Measure.pi (entryRowMeasure ν)).real {Y | E₀ <
          (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; omega⟩}
      ≤ (n : ℝ) ^ (-(D + 1)) + ∑ _m ∈ Finset.range (3 * n), (2 * (n : ℝ) ^ (-(D + 2))) :=
        h1.trans (add_le_add hCube_le (Finset.sum_le_sum fun m _ ↦ hBand_le m))
    _ = (n : ℝ) ^ (-(D + 1)) + 6 * ((n : ℝ) * (n : ℝ) ^ (-(D + 2))) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ = 7 * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D)) := by rw [← hadd1, hadd2]; ring
    _ ≤ (12 * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-D) := by
        have h7 : (7 : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) ≤ 12 * (n : ℝ) ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hn_pos.le _)
        calc 7 * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D))
            = (7 * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-D) := by ring
          _ ≤ (12 * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-D) :=
              mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hn_pos.le _)
    _ ≤ 1 * (n : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-D) := one_mul _

/-- **Coarse spectral-norm bound at `a_+(γMax) + δ`** for any `IsSampleCovarianceDataEnsemble`:
for every `δ > 0`, `D > 0`, and aspect-ratio bounds `0 < γMin ≤ pDim n / n ≤ γMax`,
`P(λ_max(X Xᴴ) > marchenkoPasturUpperEdge γMax + δ) ≤ n⁻ᴰ` for all sufficiently large `n`. -/
theorem sampleCovariance_coarse_spectralNorm_bound {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γMin γMax δ D : ℝ} {μ : ℕ → ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hdata : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    (hδ : 0 < δ) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      (P n).real {ω : Ω n | ∃ hp : 0 < pDim n,
        marchenkoPasturUpperEdge γMax + δ <
          (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
            ⟨0, by simpa using hp⟩} ≤ (n : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀, hprod⟩ :=
    product_entry_topEigenvalue_gt_upperEdge_add_le hγMin hγ_le hδ hD μ
  refine ⟨N₀, hN₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans hN₀ hn
  obtain ⟨hp1, haem, hindep, hmean, hvar, hmom⟩ :=
    (isSampleCovarianceDataEnsemble_def P pDim X μ).mp hdata n hn1
  obtain ⟨hγ_lo, hγ_hi⟩ := hγ_bounds n hn1
  let ν : Fin (pDim n) → Fin n → Measure ℂ := fun i μ' ↦ (P n).map (fun ω ↦ X n ω i μ')
  have hmean_ν (i : Fin (pDim n)) (μ' : Fin n) : ∫ z, z ∂(ν i μ') = 0 := by
    change ∫ z, id z ∂((P n).map (fun ω ↦ X n ω i μ')) = 0
    rw [integral_map (haem i μ') aestronglyMeasurable_id]; exact hmean i μ'
  have hvar_ν (i : Fin (pDim n)) (μ' : Fin n) : ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹ := by
    have hc : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
    rw [integral_map (haem i μ') hc.aestronglyMeasurable]; exact hvar i μ'
  have hmom_ν (i : Fin (pDim n)) (μ' : Fin n) (r : ℕ) (hr : 1 ≤ r) :
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r := by
    obtain ⟨_, hmem_r⟩ := hmom r hr
    have hcont : Continuous fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r := by fun_prop
    refine ⟨(integrable_map_measure hcont.aestronglyMeasurable
      (haem i μ')).mpr (hmem_r i μ').1.integrable_norm_pow', ?_⟩
    rw [integral_map (haem i μ') hcont.aestronglyMeasurable]; exact (hmem_r i μ').2
  have hmap := map_dataMatrix_eq_pi_row (P n) (X n) haem hindep
  let Φ : Ω n → (Fin (pDim n) → Fin n → ℂ) := fun ω i μ' ↦ X n ω i μ'
  have hΦ_aem : AEMeasurable Φ (P n) :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun μ' ↦ haem i μ'
  let S : Set (Fin (pDim n) → Fin n → ℂ) := {Y | marchenkoPasturUpperEdge γMax + δ <
    (Matrix.isHermitian_mul_conjTranspose_self (Matrix.of Y)).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_eigenvalues₀_of_entries _)).measurableSet
  have hpre : {ω : Ω n | ∃ hp : 0 < pDim n,
      marchenkoPasturUpperEdge γMax + δ <
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩} = Φ ⁻¹' S := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ_aem hS_meas,
    hmap, ← measureReal_def]
  exact @hprod n (pDim n) hn hp1 hγ_lo hγ_hi ν
    (fun i μ' ↦ (Measure.isProbabilityMeasure_map_iff (haem i μ')).mpr inferInstance)
    hmean_ν hvar_ν hmom_ν

end CoarseNormBound

end PaperLib.ProbabilityTheory
