module

public import PaperLib.NumericalAnalysis.Multigrid.Circulant.NotaySaddlePoint

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Notay's Saddle-Point Two-Grid Convergence Theorem and Sharpness

Complex spectral convergence theory for damped Jacobi / weighted post-smoothed Petrov–Galerkin
two-grid cycles applied to the Notay-transformed Hermitian saddle-point operator
`PaperLib.Matrix.notayTransformedMatrix`:

1. **Nonzero-eigenvalue bound
   (`PaperLib.Matrix.norm_mem_spectrum_weightedTwoGridMatrix_notay_le`)**: for every $\omega > 0$
   and nonzero $\mu \in \sigma_{\mathbb{C}}(T(\omega))$, $|\mu| \le \eta(\omega)$ via exact
   $2 \times 2$ block inversion, skew-Hermitian cancellation, real-vs-complex $\lambda$-branch
   analysis, and the arithmetic--harmonic mean inequality when $\omega \tilde{\gamma} > 2$.
2. **Spectral-radius bound (`PaperLib.Matrix.spectralRadius_weightedTwoGridMatrix_notay_le`,
   `PaperLib.Matrix.spectralRadius_diagTwoGridMatrix_notay_le`)**: whenever $|J_1| < |I_1|$ or
   $|J_2| < |I_2|$, $\eta(\omega) \ge 0$ for all $\omega \ge 0$
   (`PaperLib.Matrix.notayEta_nonneg_of_card_lt`), yielding $\rho_{\mathbb{C}}(T(\omega)) \le
   \eta(\omega)$ for all $\omega > 0$.
3. **Strict contraction (`PaperLib.Matrix.notayEta_lt_one`,
   `PaperLib.Matrix.spectralRadius_weightedTwoGridMatrix_notay_lt_one`,
   `PaperLib.Matrix.spectralRadius_diagTwoGridMatrix_notay_lt_one`)**: unconditional contraction
   $\rho_{\mathbb{C}}(T(\omega)) < 1$ on $0 < \omega < 2 \min(\hat{\gamma}_A^{-1},
   \hat{\gamma}_C^{-1})$.
4. **Sharpness of $\omega > 0$**: internally verified on a concrete `Fin 2` / `Fin 1` system with
   $\rho_{\mathbb{C}}(T(1/2)) < 1$, $\rho_{\mathbb{C}}(T(0)) = 1$, and
   $\rho_{\mathbb{C}}(T(-1)) > 1$.

## Main results

- `PaperLib.Matrix.norm_mem_spectrum_weightedTwoGridMatrix_notay_le`
- `PaperLib.Matrix.notayEta_nonneg_of_card_lt`
- `PaperLib.Matrix.spectralRadius_weightedTwoGridMatrix_notay_le`
- `PaperLib.Matrix.spectralRadius_diagTwoGridMatrix_notay_le`
- `PaperLib.Matrix.notayEta_lt_one`
- `PaperLib.Matrix.spectralRadius_weightedTwoGridMatrix_notay_lt_one`
- `PaperLib.Matrix.spectralRadius_diagTwoGridMatrix_notay_lt_one`

## References

- Y. Notay, *A New Analysis of Block Preconditioners for Saddle Point Problems*,
  SIAM J. Matrix Anal. Appl. (2014), DOI `10.1137/130911962`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  DOI `10.1137/1.9780898718003`.
- A. Greenbaum, *Iterative Methods for Solving Linear Systems*, Frontiers in Applied Mathematics 17,
  SIAM, 1997, DOI `10.1137/1.9781611970937`.
-/

public section

open scoped ComplexOrder ENNReal NNReal

open _root_.Matrix

namespace PaperLib.Matrix

/-! ### A. Complex spectral and algebraic helper lemmas -/

section SpectralHelpers
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma exists_eigenvector_of_mem_spectrum {M : Matrix I I ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) :
    ∃ u : I → ℂ, u ≠ 0 ∧ M *ᵥ u = μ • u := by
  have hnot : ¬ IsUnit (μ • (1 : Matrix I I ℂ) - M) := by
    simpa [spectrum, resolventSet, Algebra.algebraMap_eq_smul_one] using hμ
  have hninj : ¬ Function.Injective (μ • (1 : Matrix I I ℂ) - M).mulVec :=
    fun hinj ↦ hnot ((Matrix.mulVec_injective_iff_isUnit).mp hinj)
  have hker : ∃ u : I → ℂ, u ≠ 0 ∧ (μ • (1 : Matrix I I ℂ) - M) *ᵥ u = 0 := by
    by_contra hall
    push Not at hall
    refine hninj fun x y hxy ↦ ?_
    by_contra hne
    have hsub : (μ • (1 : Matrix I I ℂ) - M) *ᵥ (x - y) = 0 := by
      rw [mulVec_sub, hxy, sub_self]
    exact hall (x - y) (sub_ne_zero.mpr hne) hsub
  obtain ⟨u, hu, hzu⟩ := hker
  refine ⟨u, hu, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hzu
  exact hzu.symm

private lemma mem_spectrum_of_eigenvector {M : Matrix I I ℂ} {μ : ℂ}
    (u : I → ℂ) (hu : u ≠ 0) (heig : M *ᵥ u = μ • u) :
    μ ∈ spectrum ℂ M := by
  have hzero : (μ • (1 : Matrix I I ℂ) - M) *ᵥ u = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, heig, sub_self]
  have hninj : ¬ Function.Injective (μ • (1 : Matrix I I ℂ) - M).mulVec := fun hinj ↦
    hu (hinj (hzero.trans (mulVec_zero _).symm))
  have hnot : ¬ IsUnit (μ • (1 : Matrix I I ℂ) - M) := fun hunit ↦
    hninj (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  simpa [spectrum, resolventSet, Algebra.algebraMap_eq_smul_one] using hnot

private lemma exists_nonzero_orth_of_card_lt {I' J' : Type*} [Fintype I'] [Fintype J']
    (hcard : Fintype.card J' < Fintype.card I') (P : Matrix I' J' ℂ) :
    ∃ y : I' → ℂ, y ≠ 0 ∧ Pᴴ *ᵥ y = 0 := by
  classical
  let f : (I' → ℂ) →ₗ[ℂ] (J' → ℂ) := Pᴴ.mulVecLin
  have hfin_I : Module.finrank ℂ (I' → ℂ) = Fintype.card I' := Module.finrank_pi ℂ
  have hfin_J : Module.finrank ℂ (J' → ℂ) = Fintype.card J' := Module.finrank_pi ℂ
  have hrk : Module.finrank ℂ (LinearMap.range f) ≤ Fintype.card J' := by
    calc Module.finrank ℂ (LinearMap.range f)
      _ ≤ Module.finrank ℂ (J' → ℂ) := Submodule.finrank_le _
      _ = Fintype.card J' := hfin_J
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker f) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker f
    omega
  obtain ⟨⟨y, hy_mem⟩, hy_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  exact ⟨y, fun h0 ↦ hy_ne (Subtype.ext h0), LinearMap.mem_ker.mp hy_mem⟩

private lemma spectralRadius_le_of_forall_mem_spectrum_le {M : Matrix I I ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hle : ∀ μ ∈ spectrum ℂ M, ‖μ‖ ≤ B) :
    spectralRadius ℂ M ≤ ENNReal.ofReal B := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  rw [ENNReal.ofReal_eq_coe_nnreal hB]
  exact ENNReal.coe_le_coe.mpr (Subtype.coe_le_coe.mp (hle μ hμ))

private lemma spectralRadius_le_one_of_mul_self_eq {I' : Type*} [Fintype I']
    {M : Matrix I' I' ℂ} (hM : M * M = M) :
    spectralRadius ℂ M ≤ 1 := by
  classical
  simpa using spectralRadius_le_of_forall_mem_spectrum_le zero_le_one fun μ hμ ↦ by
    obtain ⟨u, hu_ne, hu_eig⟩ := exists_eigenvector_of_mem_spectrum hμ
    have hsq : (μ * μ) • u = μ • u := by
      calc (μ * μ) • u = μ • (μ • u) := mul_smul μ μ u
        _ = μ • (M *ᵥ u) := by rw [hu_eig]
        _ = M *ᵥ (M *ᵥ u) := by rw [← mulVec_smul, ← hu_eig]
        _ = (M * M) *ᵥ u := by rw [mulVec_mulVec]
        _ = μ • u := by rw [hM, hu_eig]
    have hsub : (μ * (μ - 1)) • u = 0 := by
      rw [mul_sub, mul_one, sub_smul, hsq, sub_self]
    rcases mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu_ne) with rfl | h1
    · simp
    · rw [sub_eq_zero.mp h1]; simp

private lemma coe_re_star_dotProduct_mulVec_self {I' : Type*} [Fintype I']
    {M : Matrix I' I' ℂ} (hM : M.IsHermitian) (x : I' → ℂ) :
    ((star x ⬝ᵥ (M *ᵥ x)).re : ℂ) = star x ⬝ᵥ (M *ᵥ x) :=
  Complex.ext rfl (star_dotProduct_mulVec_self_im_eq_zero hM x).symm

private lemma coarse_orth_amgErrorPropagation {I' J' : Type*} [Fintype I'] [DecidableEq I']
    [Fintype J'] [DecidableEq J'] {X : Matrix I' I' ℂ} {P : Matrix I' J' ℂ}
    (hPG : IsUnit (amgCoarseMatrix Pᴴ X P)) (u : I' → ℂ) :
    Pᴴ *ᵥ (X *ᵥ (amgErrorPropagation Pᴴ X P *ᵥ u)) = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, restriction_mul_mul_amgErrorPropagation hPG, zero_mulVec]

private lemma twoGrid_eigenvector_rescaled_residual {I' J' : Type*} [Fintype I'] [DecidableEq I']
    [Fintype J'] [DecidableEq J'] {D X : Matrix I' I' ℂ} {P : Matrix I' J' ℂ} {ω : ℝ} {μ : ℂ}
    (hD : D.PosDef) (hX : IsUnit X) (hPG : IsUnit (amgCoarseMatrix Pᴴ X P))
    (hω : 0 < ω) (hμ : μ ∈ spectrum ℂ (weightedTwoGridMatrix D X P ω)) (hμ_ne : μ ≠ 0) :
    μ ≠ 1 ∧ ∃ (x : I' → ℂ) (w : J' → ℂ),
      X *ᵥ x ≠ 0 ∧ Pᴴ *ᵥ (X *ᵥ x) = 0 ∧
      x - P *ᵥ w = ((ω : ℂ) / (1 - μ)) • (D⁻¹ *ᵥ (X *ᵥ x)) := by
  obtain ⟨u, hu_ne, hu_eig⟩ := exists_eigenvector_of_mem_spectrum hμ
  set x : I' → ℂ := amgErrorPropagation Pᴴ X P *ᵥ u
  set w₀ : J' → ℂ := (amgCoarseMatrix Pᴴ X P)⁻¹ *ᵥ (Pᴴ *ᵥ (X *ᵥ u))
  have hx_eq : x = u - P *ᵥ w₀ := by
    dsimp only [x, w₀]
    rw [amgErrorPropagation_def, amgCoarseCorrection_def, sub_mulVec, one_mulVec]
    simp only [Matrix.mul_assoc, mulVec_mulVec]
  have hu_eq : u = x + P *ᵥ w₀ := by rw [hx_eq]; abel
  have hsmooth : (1 - (ω : ℂ) • (D⁻¹ * X)) *ᵥ x = μ • u := by
    dsimp only [x]
    rw [mulVec_mulVec, ← weightedTwoGridMatrix_def]
    exact hu_eig
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    rw [hx0, mulVec_zero] at hsmooth
    exact smul_ne_zero hμ_ne hu_ne hsmooth.symm
  have hPG_orth : Pᴴ *ᵥ (X *ᵥ x) = 0 := coarse_orth_amgErrorPropagation hPG u
  have hXx_ne : X *ᵥ x ≠ 0 := fun hXx0 ↦ hx_ne <| by
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hX
    exact hinj (hXx0.trans (mulVec_zero X).symm)
  have hμ_ne_one : μ ≠ 1 := fun hμ1 ↦ by
    rw [hμ1, one_smul, hu_eq, sub_mulVec, one_mulVec, smul_mulVec] at hsmooth
    have hPw0 : P *ᵥ w₀ = -((ω : ℂ) • ((D⁻¹ * X) *ᵥ x)) := by
      have h2 : P *ᵥ w₀ = (x - (ω : ℂ) • ((D⁻¹ * X) *ᵥ x)) - x :=
        eq_sub_of_add_eq' hsmooth.symm
      rw [h2]; abel
    have h0 : star (P *ᵥ w₀) ⬝ᵥ (X *ᵥ x) = 0 := by
      rw [star_mulVec]
      calc (star w₀ ᵥ* Pᴴ) ⬝ᵥ (X *ᵥ x) = star w₀ ⬝ᵥ (Pᴴ *ᵥ (X *ᵥ x)) :=
            (dotProduct_mulVec _ _ _).symm
        _ = 0 := by rw [hPG_orth, dotProduct_zero]
    have h1 : star (P *ᵥ w₀) ⬝ᵥ (X *ᵥ x) =
        -((ω : ℂ) * (star (X *ᵥ x) ⬝ᵥ (D⁻¹ *ᵥ (X *ᵥ x)))) := by
      rw [hPw0, star_neg, star_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul,
        show star (ω : ℂ) = (ω : ℂ) from Complex.conj_ofReal ω, ← mulVec_mulVec]
      congr 1
      rw [star_mulVec, hD.inv.isHermitian.eq, ← dotProduct_mulVec]
    have hpos_d : 0 < (star (X *ᵥ x) ⬝ᵥ (D⁻¹ *ᵥ (X *ᵥ x))).re :=
      re_star_dotProduct_pos hD.inv hXx_ne
    have hre0 : (star (P *ᵥ w₀) ⬝ᵥ (X *ᵥ x)).re = 0 := by rw [h0, Complex.zero_re]
    have hre1 : (star (P *ᵥ w₀) ⬝ᵥ (X *ᵥ x)).re =
        -(ω * (star (X *ᵥ x) ⬝ᵥ (D⁻¹ *ᵥ (X *ᵥ x))).re) := by
      rw [h1, Complex.neg_re, Complex.re_ofReal_mul]
    nlinarith [mul_pos hω hpos_d]
  have h1m_ne : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.mpr hμ_ne_one.symm
  refine ⟨hμ_ne_one, x, (μ / (1 - μ)) • w₀, hXx_ne, hPG_orth, ?_⟩
  have hs1 : x - (ω : ℂ) • (D⁻¹ *ᵥ (X *ᵥ x)) = μ • (x + P *ᵥ w₀) := by
    simpa [mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec, hu_eq] using hsmooth
  have hs2 : ((1 : ℂ) - μ) • x - μ • (P *ᵥ w₀) = (ω : ℂ) • (D⁻¹ *ᵥ (X *ᵥ x)) := by
    rw [sub_smul, one_smul]
    have hsub := congr_arg (· - μ • x) hs1
    simp only [smul_add] at hsub
    calc x - μ • x - μ • (P *ᵥ w₀)
      _ = (x - (ω : ℂ) • (D⁻¹ *ᵥ (X *ᵥ x)) - μ • x) - μ • (P *ᵥ w₀) +
            (ω : ℂ) • (D⁻¹ *ᵥ (X *ᵥ x)) := by abel
      _ = (μ • x + μ • (P *ᵥ w₀) - μ • x) - μ • (P *ᵥ w₀) +
            (ω : ℂ) • (D⁻¹ *ᵥ (X *ᵥ x)) := by rw [hsub]
      _ = (ω : ℂ) • (D⁻¹ *ᵥ (X *ᵥ x)) := by abel
  have hs3 := congr_arg ((1 - μ)⁻¹ • ·) hs2
  simp only [smul_sub, smul_smul] at hs3
  rw [inv_mul_cancel₀ h1m_ne, one_smul, ← div_eq_inv_mul, ← div_eq_inv_mul, ← mulVec_smul] at hs3
  exact hs3

private lemma weighted_approx_bound_of_orth {I' J' : Type*} [Fintype I'] [DecidableEq I']
    [Fintype J'] {M D : Matrix I' I' ℂ} {P : Matrix I' J' ℂ} {κ : ℝ} {lam : ℂ}
    {x y : I' → ℂ} {w : J' → ℂ}
    (hD : D.PosDef) (hApprox : SatisfiesWeightedApproxProp M D P κ)
    (hxPw : x - P *ᵥ w = lam • (D⁻¹ *ᵥ y)) (hPy : Pᴴ *ᵥ y = 0) :
    ‖lam‖ ^ 2 * (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re ≤ κ * (star x ⬝ᵥ (M *ᵥ x)).re := by
  obtain ⟨v, hv⟩ := satisfiesWeightedApproxProp_iff.mp hApprox x
  have hDw : D *ᵥ (x - P *ᵥ w) = lam • y := by
    rw [hxPw, mulVec_smul, mulVec_mulVec,
      mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp hD.isUnit), one_mulVec]
  have horth : star (P *ᵥ (w - v)) ⬝ᵥ (D *ᵥ (x - P *ᵥ w)) = 0 := by
    rw [hDw, dotProduct_smul, star_mulVec]
    calc lam • ((star (w - v) ᵥ* Pᴴ) ⬝ᵥ y)
      _ = lam • (star (w - v) ⬝ᵥ (Pᴴ *ᵥ y)) := by rw [← dotProduct_mulVec]
      _ = 0 := by rw [hPy, dotProduct_zero, smul_zero]
  have hsplit : x - P *ᵥ v = (x - P *ᵥ w) + P *ᵥ (w - v) := by
    rw [mulVec_sub]; abel
  have hmin : (star (x - P *ᵥ w) ⬝ᵥ (D *ᵥ (x - P *ᵥ w))).re ≤
      (star (x - P *ᵥ v) ⬝ᵥ (D *ᵥ (x - P *ᵥ v))).re := by
    have hpyth : star (x - P *ᵥ v) ⬝ᵥ (D *ᵥ (x - P *ᵥ v)) =
        star (x - P *ᵥ w) ⬝ᵥ (D *ᵥ (x - P *ᵥ w)) +
          star (P *ᵥ (w - v)) ⬝ᵥ (D *ᵥ (P *ᵥ (w - v))) := by
      rw [hsplit, star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      have hcross : star (x - P *ᵥ w) ⬝ᵥ (D *ᵥ (P *ᵥ (w - v))) = 0 := by
        have hsym : star (x - P *ᵥ w) ⬝ᵥ (D *ᵥ (P *ᵥ (w - v))) =
            star (star (P *ᵥ (w - v)) ⬝ᵥ (D *ᵥ (x - P *ᵥ w))) := by
          calc star (x - P *ᵥ w) ⬝ᵥ (D *ᵥ (P *ᵥ (w - v)))
            _ = (star (x - P *ᵥ w) ᵥ* D) ⬝ᵥ (P *ᵥ (w - v)) := dotProduct_mulVec _ _ _
            _ = (star (x - P *ᵥ w) ᵥ* Dᴴ) ⬝ᵥ (P *ᵥ (w - v)) := by rw [hD.isHermitian.eq]
            _ = star (D *ᵥ (x - P *ᵥ w)) ⬝ᵥ (P *ᵥ (w - v)) := by rw [← star_mulVec]
            _ = star (star (P *ᵥ (w - v)) ⬝ᵥ (D *ᵥ (x - P *ᵥ w))) := by
                  rw [star_dotProduct, dotProduct_comm]
        rw [hsym, horth, star_zero]
      rw [horth, hcross]; ring
    have hnn := re_star_dotProduct_nonneg hD.posSemidef (P *ᵥ (w - v))
    rw [hpyth, Complex.add_re]
    linarith
  have hlam_d : (star (x - P *ᵥ w) ⬝ᵥ (D *ᵥ (x - P *ᵥ w))).re =
      ‖lam‖ ^ 2 * (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re := by
    rw [hDw, hxPw, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hquad : star (D⁻¹ *ᵥ y) ⬝ᵥ y = star y ⬝ᵥ (D⁻¹ *ᵥ y) := by
      rw [star_mulVec, hD.inv.isHermitian.eq, ← dotProduct_mulVec]
    have hmul : lam * star lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [hquad, ← mul_assoc, hmul, ← coe_re_star_dotProduct_mulVec_self hD.inv.isHermitian y,
      ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
  rw [← hlam_d]
  exact hmin.trans hv

end SpectralHelpers

/-! ### B. Scalar eigenvalue branch lemmas and Notay's convergence theorem -/

section ScalarBranchHelpers

private lemma notay_norm_le_eta_of_im_eq_zero
    {κ_A κ_C γ_A γ_C ω d₁ d₂ r₁ r₂ : ℝ} {lam μ : ℂ}
    (hκA : 0 < κ_A) (hκC : 0 < κ_C) (hγA : 0 < γ_A) (hγC : 0 < γ_C) (hω : 0 < ω)
    (hd₁_nn : 0 ≤ d₁) (hd₂_nn : 0 ≤ d₂) (hd_pos : 0 < d₁ + d₂)
    (hr₁_ge : γ_A⁻¹ * d₁ ≤ r₁) (hr₂_ge : γ_C⁻¹ * d₂ ≤ r₂)
    (hre_sum : lam.re * (d₁ + d₂) = r₁ + r₂) (hre_lam_pos : 0 < lam.re)
    (hkappa_sum : ‖lam‖ ^ 2 * (d₁ / κ_A + d₂ / κ_C) ≤ lam.re * (d₁ + d₂))
    (hmu_eq : μ = 1 - (ω : ℂ) / lam) (him : lam.im = 0) :
    ‖μ‖ ≤ notayEta κ_A κ_C γ_A γ_C ω := by
  have hlam_real : lam = (lam.re : ℂ) := Complex.ext rfl him
  have hnorm_lam : ‖lam‖ = lam.re := by
    conv_lhs => rw [hlam_real, Complex.norm_real, Real.norm_of_nonneg hre_lam_pos.le]
  have hlam_ge : min γ_A⁻¹ γ_C⁻¹ ≤ lam.re := by
    have h1 : min γ_A⁻¹ γ_C⁻¹ * (d₁ + d₂) ≤ lam.re * (d₁ + d₂) := by
      rw [hre_sum]
      have ha : min γ_A⁻¹ γ_C⁻¹ * d₁ ≤ γ_A⁻¹ * d₁ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hd₁_nn
      have hb : min γ_A⁻¹ γ_C⁻¹ * d₂ ≤ γ_C⁻¹ * d₂ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hd₂_nn
      linarith
    exact le_of_mul_le_mul_right h1 hd_pos
  have hlam_le : lam.re ≤ max κ_A κ_C := by
    have hdiv_ge : (d₁ + d₂) / max κ_A κ_C ≤ d₁ / κ_A + d₂ / κ_C := by
      have h1 : d₁ / max κ_A κ_C ≤ d₁ / κ_A :=
        div_le_div_of_nonneg_left hd₁_nn hκA (le_max_left _ _)
      have h2 : d₂ / max κ_A κ_C ≤ d₂ / κ_C :=
        div_le_div_of_nonneg_left hd₂_nn hκC (le_max_right _ _)
      rw [add_div]
      exact add_le_add h1 h2
    have hle_prod : lam.re ^ 2 * ((d₁ + d₂) / max κ_A κ_C) ≤ lam.re * (d₁ + d₂) := by
      calc lam.re ^ 2 * ((d₁ + d₂) / max κ_A κ_C)
        _ ≤ lam.re ^ 2 * (d₁ / κ_A + d₂ / κ_C) :=
              mul_le_mul_of_nonneg_left hdiv_ge (sq_nonneg _)
        _ ≤ lam.re * (d₁ + d₂) := by simpa [hnorm_lam] using hkappa_sum
    have h2 : lam.re * ((d₁ + d₂) / max κ_A κ_C) ≤ d₁ + d₂ :=
      le_of_mul_le_mul_left (by linarith [hle_prod]) hre_lam_pos
    have hmax_pos : 0 < max κ_A κ_C := lt_max_of_lt_left hκA
    have h3 : (lam.re / max κ_A κ_C) * (d₁ + d₂) ≤ 1 * (d₁ + d₂) := by
      calc (lam.re / max κ_A κ_C) * (d₁ + d₂)
        _ = lam.re * ((d₁ + d₂) / max κ_A κ_C) := by ring
        _ ≤ d₁ + d₂ := h2
        _ = 1 * (d₁ + d₂) := by ring
    exact (div_le_one hmax_pos).mp (le_of_mul_le_mul_right h3 hd_pos)
  have hmu_norm : ‖μ‖ = |1 - ω / lam.re| := by
    have hmu_real : μ = ((1 - ω / lam.re : ℝ) : ℂ) := by
      rw [hmu_eq, hlam_real]; push_cast; rfl
    rw [hmu_real, Complex.norm_real, Real.norm_eq_abs]
  have hupper : 1 - ω / lam.re ≤ max (1 - ω / κ_A) (1 - ω / κ_C) := by
    have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ hre_lam_pos hlam_le) hω.le
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hmul
    have hmax_eq : ω / max κ_A κ_C = min (ω / κ_A) (ω / κ_C) := by
      rcases le_total κ_A κ_C with hAC | hCA
      · rw [max_eq_right hAC, min_eq_right (div_le_div_of_nonneg_left hω.le hκA hAC)]
      · rw [max_eq_left hCA, min_eq_left (div_le_div_of_nonneg_left hω.le hκC hCA)]
    rw [hmax_eq] at hmul
    rcases min_cases (ω / κ_A) (ω / κ_C) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  have hlower : -(1 - ω / lam.re) ≤ max (ω * γ_A - 1) (ω * γ_C - 1) := by
    have hmin_pos : 0 < min γ_A⁻¹ γ_C⁻¹ := lt_min (inv_pos.mpr hγA) (inv_pos.mpr hγC)
    have hinv : (lam.re)⁻¹ ≤ (min γ_A⁻¹ γ_C⁻¹)⁻¹ := inv_anti₀ hmin_pos hlam_ge
    have hmax_eq : (min γ_A⁻¹ γ_C⁻¹)⁻¹ = max γ_A γ_C := by
      rcases le_total γ_A γ_C with hAC | hCA
      · rw [min_eq_right (inv_anti₀ hγA hAC), inv_inv, max_eq_right hAC]
      · rw [min_eq_left (inv_anti₀ hγC hCA), inv_inv, max_eq_left hCA]
    rw [hmax_eq] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hω.le
    rw [← div_eq_mul_inv] at hmul
    rcases le_total γ_A γ_C with hAC | hCA
    · rw [max_eq_right hAC] at hmul; exact le_max_of_le_right (by linarith)
    · rw [max_eq_left hCA] at hmul; exact le_max_of_le_left (by linarith)
  rw [hmu_norm]
  have habs : |1 - ω / lam.re| ≤
      max (max (max (1 - ω / κ_A) (1 - ω / κ_C)) (ω * γ_A - 1)) (ω * γ_C - 1) := by
    refine abs_le.mpr ⟨?_, hupper.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
    rcases le_max_iff.mp hlower with h1 | h2
    · have hle1 : ω * γ_A - 1 ≤
          max (max (max (1 - ω / κ_A) (1 - ω / κ_C)) (ω * γ_A - 1)) (ω * γ_C - 1) :=
        (le_max_right (max (1 - ω / κ_A) (1 - ω / κ_C)) (ω * γ_A - 1)).trans
          (le_max_left _ (ω * γ_C - 1))
      linarith
    · have hle2 : ω * γ_C - 1 ≤
          max (max (max (1 - ω / κ_A) (1 - ω / κ_C)) (ω * γ_A - 1)) (ω * γ_C - 1) :=
        le_max_right _ _
      linarith
  exact habs.trans (by rw [notayEta_def]; exact le_max_left _ _)

private lemma notay_norm_le_max_of_two_lt_mul_gamma
    {γ_A γ_C ω : ℝ} {lam μ : ℂ}
    (hγA : 0 < γ_A) (hγC : 0 < γ_C) (hω : 0 < ω)
    (hlam_norm_sq : 0 < ‖lam‖ ^ 2)
    (hre_ge : (γ_A⁻¹ + γ_C⁻¹) / 2 ≤ lam.re)
    (hnorm_ge_prod : (γ_A * γ_C)⁻¹ ≤ ‖lam‖ ^ 2)
    (hmu_sq : ‖μ‖ ^ 2 = 1 - ω * (2 * lam.re - ω) / ‖lam‖ ^ 2)
    (hωγ : 2 < ω * (2 * γ_A * γ_C / (γ_A + γ_C))) :
    ‖μ‖ ≤ max (ω * γ_A - 1) (ω * γ_C - 1) := by
  set γ_tilde : ℝ := 2 * γ_A * γ_C / (γ_A + γ_C)
  have ham_hm : 2 * γ_tilde ≤ γ_A + γ_C := by
    dsimp only [γ_tilde]
    rw [mul_div_assoc', div_le_iff₀ (add_pos hγA hγC)]
    linarith [sq_nonneg (γ_A - γ_C)]
  have hsum_gt : 2 < (ω * γ_A - 1) + (ω * γ_C - 1) := by
    have h2 : 2 * (ω * γ_tilde) ≤ ω * (γ_A + γ_C) := by
      linarith [mul_le_mul_of_nonneg_left ham_hm hω.le]
    linarith
  have hmax_gt_one : 1 < max (ω * γ_A - 1) (ω * γ_C - 1) := by
    by_contra hle
    push Not at hle
    linarith [(le_max_left _ _).trans hle, (le_max_right _ _).trans hle]
  by_cases hre2 : ω ≤ 2 * lam.re
  · have hterm_nn : 0 ≤ ω * (2 * lam.re - ω) / ‖lam‖ ^ 2 :=
      div_nonneg (mul_nonneg hω.le (sub_nonneg.mpr hre2)) hlam_norm_sq.le
    have hle_one : ‖μ‖ ≤ 1 := by
      rw [← Real.sqrt_sq (norm_nonneg μ)]
      simpa using Real.sqrt_le_sqrt (by linarith : ‖μ‖ ^ 2 ≤ 1)
    exact hle_one.trans hmax_gt_one.le
  · push Not at hre2
    have hpos_diff : 0 < ω * (ω - 2 * lam.re) := mul_pos hω (sub_pos.mpr hre2)
    have hinv_norm : (‖lam‖ ^ 2)⁻¹ ≤ γ_A * γ_C := by
      simpa using inv_anti₀ (inv_pos.mpr (mul_pos hγA hγC)) hnorm_ge_prod
    have hre_lb : γ_A⁻¹ + γ_C⁻¹ ≤ 2 * lam.re := by linarith
    have hsq_le : ‖μ‖ ^ 2 ≤ (ω * γ_A - 1) * (ω * γ_C - 1) := by
      calc ‖μ‖ ^ 2
        _ = 1 + ω * (ω - 2 * lam.re) * (‖lam‖ ^ 2)⁻¹ := by rw [hmu_sq]; ring
        _ ≤ 1 + ω * (ω - 2 * lam.re) * (γ_A * γ_C) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hinv_norm hpos_diff.le) 1
        _ ≤ 1 + ω * (ω - (γ_A⁻¹ + γ_C⁻¹)) * (γ_A * γ_C) := by
              have h1 : ω - 2 * lam.re ≤ ω - (γ_A⁻¹ + γ_C⁻¹) := by linarith [hre_lb]
              have h2 := mul_le_mul_of_nonneg_left h1 hω.le
              exact add_le_add_right (mul_le_mul_of_nonneg_right h2 (mul_pos hγA hγC).le) 1
        _ = (ω * γ_A - 1) * (ω * γ_C - 1) := by field_simp [hγA.ne', hγC.ne']; ring
    have hmax_nn : 0 ≤ max (ω * γ_A - 1) (ω * γ_C - 1) := by linarith [hmax_gt_one]
    have hprod_le : (ω * γ_A - 1) * (ω * γ_C - 1) ≤
        max (ω * γ_A - 1) (ω * γ_C - 1) ^ 2 := by
      rcases le_or_gt 0 (ω * γ_A - 1) with hA0 | hA0
      · rcases le_or_gt 0 (ω * γ_C - 1) with hC0 | hC0
        · rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hC0 hmax_nn
        · exact (mul_nonpos_of_nonneg_of_nonpos hA0 hC0.le).trans (sq_nonneg _)
      · rcases le_or_gt 0 (ω * γ_C - 1) with hC0 | hC0
        · rw [mul_comm]; exact (mul_nonpos_of_nonneg_of_nonpos hC0 hA0.le).trans (sq_nonneg _)
        · linarith [hmax_gt_one]
    rw [← Real.sqrt_sq (norm_nonneg μ), ← Real.sqrt_sq hmax_nn]
    exact Real.sqrt_le_sqrt (hsq_le.trans hprod_le)

private lemma notay_norm_le_eta_of_im_ne_zero
    {κ_A κ_C γ_A γ_C ω d₁ d₂ r₁ r₂ : ℝ} {zeta lam μ : ℂ}
    (hκA : 0 < κ_A) (hκC : 0 < κ_C) (hγA : 0 < γ_A) (hγC : 0 < γ_C) (hω : 0 < ω)
    (hd_pos : 0 < d₁ + d₂)
    (hr₁_ge : γ_A⁻¹ * d₁ ≤ r₁) (hr₂_ge : γ_C⁻¹ * d₂ ≤ r₂)
    (heq₁ : (r₁ : ℂ) + zeta = lam * (d₁ : ℂ))
    (heq₂ : (r₂ : ℂ) - star zeta = lam * (d₂ : ℂ))
    (hre_sum : lam.re * (d₁ + d₂) = r₁ + r₂)
    (hkappa_sum : ‖lam‖ ^ 2 * (d₁ / κ_A + d₂ / κ_C) ≤ lam.re * (d₁ + d₂))
    (hlam_ne : lam ≠ 0) (hmu_eq : μ = 1 - (ω : ℂ) / lam) (him : lam.im ≠ 0) :
    ‖μ‖ ≤ notayEta κ_A κ_C γ_A γ_C ω := by
  have him₁ := congr_arg Complex.im heq₁
  have him₂ := congr_arg Complex.im heq₂
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, zero_add, Complex.star_def,
    Complex.conj_im, sub_neg_eq_add, Complex.mul_im, mul_zero] at him₁ him₂
  have him₁' : zeta.im = lam.im * d₁ := by simpa using him₁
  have him₂' : zeta.im = lam.im * d₂ := by simpa using him₂
  have hd_eq : d₁ = d₂ := mul_left_cancel₀ him (him₁'.symm.trans him₂')
  set d : ℝ := d₁
  have hd_eq₂ : d₂ = d := hd_eq.symm
  have hd_pos' : 0 < d := by linarith [hd_pos, hd_eq]
  set γ_tilde : ℝ := 2 * γ_A * γ_C / (γ_A + γ_C)
  set κ_tilde : ℝ := 2 * κ_A * κ_C / (κ_A + κ_C)
  have hγA_add_C_pos : 0 < γ_A + γ_C := add_pos hγA hγC
  have hκA_add_C_pos : 0 < κ_A + κ_C := add_pos hκA hκC
  have hγ_tilde_pos : 0 < γ_tilde := div_pos (mul_pos (mul_pos two_pos hγA) hγC) hγA_add_C_pos
  have hκ_tilde_inv : κ_tilde⁻¹ = (κ_A⁻¹ + κ_C⁻¹) / 2 := by
    dsimp only [κ_tilde]; field_simp [hκA.ne', hκC.ne', hκA_add_C_pos.ne']; ring
  have hγ_tilde_inv : γ_tilde⁻¹ = (γ_A⁻¹ + γ_C⁻¹) / 2 := by
    dsimp only [γ_tilde]; field_simp [hγA.ne', hγC.ne', hγA_add_C_pos.ne']; ring
  have hlam_norm_sq : 0 < ‖lam‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlam_ne)
  have hre_div_norm : κ_tilde⁻¹ ≤ lam.re / ‖lam‖ ^ 2 := by
    have h1 : ‖lam‖ ^ 2 * (d * (κ_A⁻¹ + κ_C⁻¹)) ≤ lam.re * (2 * d) := by
      have hk := hkappa_sum
      rw [hd_eq₂] at hk
      calc ‖lam‖ ^ 2 * (d * (κ_A⁻¹ + κ_C⁻¹))
        _ = ‖lam‖ ^ 2 * (d / κ_A + d / κ_C) := by simp only [div_eq_mul_inv]; ring
        _ ≤ lam.re * (d + d) := hk
        _ = lam.re * (2 * d) := by ring
    have hmul : (κ_tilde⁻¹ * ‖lam‖ ^ 2) * (2 * d) ≤ lam.re * (2 * d) := by
      calc (κ_tilde⁻¹ * ‖lam‖ ^ 2) * (2 * d)
        _ = (((κ_A⁻¹ + κ_C⁻¹) / 2) * ‖lam‖ ^ 2) * (2 * d) := by rw [hκ_tilde_inv]
        _ = ‖lam‖ ^ 2 * (d * (κ_A⁻¹ + κ_C⁻¹)) := by ring
        _ ≤ lam.re * (2 * d) := h1
    exact (le_div_iff₀ hlam_norm_sq).mpr (le_of_mul_le_mul_right hmul (mul_pos two_pos hd_pos'))
  have hre_ge_half : (γ_A⁻¹ + γ_C⁻¹) / 2 ≤ lam.re := by
    have h1 : (γ_A⁻¹ + γ_C⁻¹) * d ≤ 2 * d * lam.re := by
      rw [hd_eq₂] at hr₂_ge hre_sum; linarith
    have h2 : ((γ_A⁻¹ + γ_C⁻¹) / 2) * (2 * d) ≤ lam.re * (2 * d) := by linarith
    exact le_of_mul_le_mul_right h2 (mul_pos two_pos hd_pos')
  have hre_ge_gamma : γ_tilde⁻¹ ≤ lam.re := by rwa [hγ_tilde_inv]
  have hnorm_ge_prod : (γ_A * γ_C)⁻¹ ≤ ‖lam‖ ^ 2 := by
    have hre_zeta : Complex.re zeta = (r₂ - r₁) / 2 := by
      have h1 := congr_arg Complex.re heq₁
      have h2 := congr_arg Complex.re heq₂
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.star_def,
        Complex.conj_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at h1 h2
      rw [hd_eq₂] at h2; linarith
    have hlam_sq_def : ‖lam‖ ^ 2 = lam.re ^ 2 + lam.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hzeta_sq_def : ‖zeta‖ ^ 2 = zeta.re ^ 2 + zeta.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hprod_d : ‖lam‖ ^ 2 * d ^ 2 = r₁ * r₂ + ‖zeta‖ ^ 2 := by
      have hre_lam_d : lam.re * d = (r₁ + r₂) / 2 := by rw [hd_eq₂] at hre_sum; linarith
      calc ‖lam‖ ^ 2 * d ^ 2
        _ = (lam.re * d) ^ 2 + (lam.im * d) ^ 2 := by rw [hlam_sq_def]; ring
        _ = ((r₁ + r₂) / 2) ^ 2 + zeta.im ^ 2 := by rw [hre_lam_d, him₁']
        _ = r₁ * r₂ + ((r₂ - r₁) / 2) ^ 2 + zeta.im ^ 2 := by ring
        _ = r₁ * r₂ + (zeta.re ^ 2 + zeta.im ^ 2) := by rw [hre_zeta]; ring
        _ = r₁ * r₂ + ‖zeta‖ ^ 2 := by rw [hzeta_sq_def]
    have hr₁_nn : 0 ≤ γ_A⁻¹ * d := mul_nonneg (inv_nonneg.mpr hγA.le) hd_pos'.le
    have hr₂_nn : 0 ≤ γ_C⁻¹ * d := mul_nonneg (inv_nonneg.mpr hγC.le) hd_pos'.le
    have hr_prod : (γ_A⁻¹ * d) * (γ_C⁻¹ * d) ≤ r₁ * r₂ := by
      rw [hd_eq₂] at hr₂_ge
      exact mul_le_mul hr₁_ge hr₂_ge hr₂_nn (hr₁_nn.trans hr₁_ge)
    have hmul_d : (γ_A * γ_C)⁻¹ * d ^ 2 ≤ ‖lam‖ ^ 2 * d ^ 2 := by
      calc (γ_A * γ_C)⁻¹ * d ^ 2
        _ = (γ_A⁻¹ * d) * (γ_C⁻¹ * d) := by rw [mul_inv]; ring
        _ ≤ r₁ * r₂ := hr_prod
        _ ≤ r₁ * r₂ + ‖zeta‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        _ = ‖lam‖ ^ 2 * d ^ 2 := hprod_d.symm
    exact le_of_mul_le_mul_right hmul_d (sq_pos_of_pos hd_pos')
  have hmu_sq : ‖μ‖ ^ 2 = 1 - ω * (2 * lam.re - ω) / ‖lam‖ ^ 2 := by
    have h1 : μ = (lam - (ω : ℂ)) / lam := by rw [hmu_eq]; field_simp [hlam_ne]
    have hlam_sq_def : ‖lam‖ ^ 2 = lam.re ^ 2 + lam.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hnum_sq : ‖lam - (ω : ℂ)‖ ^ 2 = (lam.re - ω) ^ 2 + lam.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      ring
    rw [h1, norm_div, div_pow, hnum_sq, hlam_sq_def]
    have hnz : lam.re ^ 2 + lam.im ^ 2 ≠ 0 := by linarith [hlam_sq_def, hlam_norm_sq]
    field_simp [hnz]; ring
  by_cases hωγ : ω * γ_tilde ≤ 2
  · have h2re_ge : (2 - ω * γ_tilde) * lam.re ≤ 2 * lam.re - ω := by
      have h1 : ω ≤ ω * γ_tilde * lam.re := by
        have := mul_le_mul_of_nonneg_left hre_ge_gamma (mul_nonneg hω.le hγ_tilde_pos.le)
        rwa [mul_assoc, mul_inv_cancel₀ hγ_tilde_pos.ne', mul_one] at this
      linarith
    have hterm_ge : ω * (2 - ω * γ_tilde) / κ_tilde ≤ ω * (2 * lam.re - ω) / ‖lam‖ ^ 2 := by
      have h1 : (2 - ω * γ_tilde) * κ_tilde⁻¹ ≤ (2 - ω * γ_tilde) * (lam.re / ‖lam‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hre_div_norm (sub_nonneg.mpr hωγ)
      have h2 : (2 - ω * γ_tilde) * (lam.re / ‖lam‖ ^ 2) ≤ (2 * lam.re - ω) / ‖lam‖ ^ 2 := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h2re_ge hlam_norm_sq.le
      simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left (h1.trans h2) hω.le
    have hsq_le : ‖μ‖ ^ 2 ≤ 1 - ω * (2 - ω * γ_tilde) / κ_tilde := by linarith
    have hle_sqrt : ‖μ‖ ≤ Real.sqrt (max 0 (1 - ω * (2 - ω * γ_tilde) / κ_tilde)) := by
      rw [← Real.sqrt_sq (norm_nonneg μ)]
      exact Real.sqrt_le_sqrt (hsq_le.trans (le_max_right _ _))
    exact hle_sqrt.trans (by rw [notayEta_def]; exact le_max_right _ _)
  · push Not at hωγ
    have hmu_le_max := notay_norm_le_max_of_two_lt_mul_gamma hγA hγC hω hlam_norm_sq
      hre_ge_half hnorm_ge_prod hmu_sq hωγ
    exact hmu_le_max.trans <| by
      rw [notayEta_def]
      rcases le_max_iff.mp (le_refl (max (ω * γ_A - 1) (ω * γ_C - 1))) with h1 | h2
      · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right h1))
      · exact le_max_of_le_left (le_max_of_le_right h2)

/-- **Strict contractivity of `PaperLib.Matrix.notayEta`**: whenever `0 < ω < 2 * min γ_A⁻¹ γ_C⁻¹`,
`notayEta κ_A κ_C γ_A γ_C ω < 1`. -/
theorem notayEta_lt_one {κ_A κ_C γ_A γ_C ω : ℝ}
    (hκA : 0 < κ_A) (hκC : 0 < κ_C) (hγA : 0 < γ_A) (hγC : 0 < γ_C)
    (hω0 : 0 < ω) (hω2 : ω < 2 * min γ_A⁻¹ γ_C⁻¹) :
    notayEta κ_A κ_C γ_A γ_C ω < 1 := by
  have h1 : 1 - ω / κ_A < 1 := by linarith [div_pos hω0 hκA]
  have h2 : 1 - ω / κ_C < 1 := by linarith [div_pos hω0 hκC]
  have hω_lt_A : ω < 2 * γ_A⁻¹ :=
    hω2.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) two_pos.le)
  have hω_lt_C : ω < 2 * γ_C⁻¹ :=
    hω2.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) two_pos.le)
  have h3 : ω * γ_A - 1 < 1 := by linarith [(lt_mul_inv_iff₀ hγA).mp hω_lt_A]
  have h4 : ω * γ_C - 1 < 1 := by linarith [(lt_mul_inv_iff₀ hγC).mp hω_lt_C]
  set γ_tilde : ℝ := 2 * γ_A * γ_C / (γ_A + γ_C)
  set κ_tilde : ℝ := 2 * κ_A * κ_C / (κ_A + κ_C)
  have hγ_tilde_pos : 0 < γ_tilde := div_pos (mul_pos (mul_pos two_pos hγA) hγC) (add_pos hγA hγC)
  have hκ_tilde_pos : 0 < κ_tilde := div_pos (mul_pos (mul_pos two_pos hκA) hκC) (add_pos hκA hκC)
  have hγ_inv : γ_tilde⁻¹ = (γ_A⁻¹ + γ_C⁻¹) / 2 := by
    dsimp only [γ_tilde]; field_simp [hγA.ne', hγC.ne', (add_pos hγA hγC).ne']; ring
  have hωγ : ω * γ_tilde < 2 := by
    have hmin_le : min γ_A⁻¹ γ_C⁻¹ ≤ γ_tilde⁻¹ := by
      rw [hγ_inv]; linarith [min_le_left γ_A⁻¹ γ_C⁻¹, min_le_right γ_A⁻¹ γ_C⁻¹]
    exact (lt_mul_inv_iff₀ hγ_tilde_pos).mp
      (hω2.trans_le (mul_le_mul_of_nonneg_left hmin_le two_pos.le))
  have hpos_term : 0 < ω * (2 - ω * γ_tilde) / κ_tilde :=
    div_pos (mul_pos hω0 (sub_pos.mpr hωγ)) hκ_tilde_pos
  have h5 : Real.sqrt (max 0 (1 - ω * (2 - ω * γ_tilde) / κ_tilde)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact max_lt one_pos (by linarith)
  rw [notayEta_def]
  exact max_lt (max_lt (max_lt (max_lt h1 h2) h3) h4) h5

end ScalarBranchHelpers

section BlockInverseIdentities
variable {I₁ I₂ J₁ J₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  [Fintype J₁] [Fintype J₂]

private lemma notay_block_inverse_identities
    {A D_A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ} {C D_C : Matrix I₂ I₂ ℂ}
    {P_A : Matrix I₁ J₁ ℂ} {P_C : Matrix I₂ J₂ ℂ} {α μ_A γ_C : ℝ} {lam : ℂ}
    {x : I₁ ⊕ I₂ → ℂ} {w₁ : J₁ → ℂ} {w₂ : J₂ → ℂ}
    (hA : A.PosDef) (hDA : D_A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0)
    (hA_le : ∀ z : I₁ → ℂ, (star z ⬝ᵥ (A *ᵥ z)).re ≤ μ_A * (star z ⬝ᵥ (D_A *ᵥ z)).re)
    (hDC : D_C.PosDef) (hγC : 0 < γ_C)
    (hS_le : ∀ q : I₂ → ℂ, (star q ⬝ᵥ (saddleSchurComplement A B C *ᵥ q)).re ≤
      γ_C * (star q ⬝ᵥ (D_C *ᵥ q)).re)
    (hX_unit : IsUnit (notayTransformedMatrix A D_A B C α))
    (hxPw₁ : x ∘ Sum.inl - P_A *ᵥ w₁ =
      lam • (D_A⁻¹ *ᵥ ((notayTransformedMatrix A D_A B C α *ᵥ x) ∘ Sum.inl)))
    (hxPw₂ : x ∘ Sum.inr - P_C *ᵥ w₂ =
      lam • (D_C⁻¹ *ᵥ ((notayTransformedMatrix A D_A B C α *ᵥ x) ∘ Sum.inr)))
    (hPAy₁ : P_Aᴴ *ᵥ ((notayTransformedMatrix A D_A B C α *ᵥ x) ∘ Sum.inl) = 0)
    (hPCy₂ : P_Cᴴ *ᵥ ((notayTransformedMatrix A D_A B C α *ᵥ x) ∘ Sum.inr) = 0) :
    let y₁ := (notayTransformedMatrix A D_A B C α *ᵥ x) ∘ Sum.inl
    let y₂ := (notayTransformedMatrix A D_A B C α *ᵥ x) ∘ Sum.inr
    ∃ (r₁ r₂ : ℝ) (zeta : ℂ),
      (notayGammaA α μ_A)⁻¹ * (star y₁ ⬝ᵥ (D_A⁻¹ *ᵥ y₁)).re ≤ r₁ ∧
      γ_C⁻¹ * (star y₂ ⬝ᵥ (D_C⁻¹ *ᵥ y₂)).re ≤ r₂ ∧
      (r₁ : ℂ) + zeta = lam * ((star y₁ ⬝ᵥ (D_A⁻¹ *ᵥ y₁)).re : ℂ) ∧
      (r₂ : ℂ) - star zeta = lam * ((star y₂ ⬝ᵥ (D_C⁻¹ *ᵥ y₂)).re : ℂ) := by
  set X : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ := notayTransformedMatrix A D_A B C α
  set y : I₁ ⊕ I₂ → ℂ := X *ᵥ x
  set y₁ : I₁ → ℂ := y ∘ Sum.inl
  set y₂ : I₂ → ℂ := y ∘ Sum.inr
  set x₁ : I₁ → ℂ := x ∘ Sum.inl
  set x₂ : I₂ → ℂ := x ∘ Sum.inr
  set W : Matrix I₁ I₁ ℂ := (α : ℂ) • D_A⁻¹ - A⁻¹
  set S : Matrix I₂ I₂ ℂ := saddleSchurComplement A B C
  have hS_pos : S.PosDef := posDef_saddleSchurComplement hA hC hBC
  have hx_inv : x = X⁻¹ *ᵥ y := by
    dsimp only [y]
    rw [mulVec_mulVec, nonsing_inv_mul X (X.isUnit_iff_isUnit_det.mp hX_unit), one_mulVec]
  have hX_inv := inv_notayTransformedMatrix α hA hC hBC (D_A := D_A)
  dsimp only at hX_inv
  have hx₁_eq : x₁ = (A⁻¹ - W * Bᴴ * S⁻¹ * B * W) *ᵥ y₁ + (W * Bᴴ * S⁻¹) *ᵥ y₂ := by
    ext i
    have hi := congr_fun hx_inv (Sum.inl i)
    dsimp only [x₁, Function.comp_apply]
    rw [hi, hX_inv, ← Sum.elim_comp_inl_inr y, fromBlocks_mulVec]; rfl
  have hx₂_eq : x₂ = (-S⁻¹ * B * W) *ᵥ y₁ + S⁻¹ *ᵥ y₂ := by
    ext i
    have hi := congr_fun hx_inv (Sum.inr i)
    dsimp only [x₂, Function.comp_apply]
    rw [hi, hX_inv, ← Sum.elim_comp_inl_inr y, fromBlocks_mulVec]; rfl
  set M₁₁ : Matrix I₁ I₁ ℂ := A⁻¹ - W * Bᴴ * S⁻¹ * B * W
  have hW_herm : W.IsHermitian := by
    dsimp only [W]
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, hDA.inv.isHermitian.eq,
      hA.inv.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have hM₁₁_herm : M₁₁.IsHermitian := by
    dsimp only [M₁₁]
    have hB : W * Bᴴ * S⁻¹ * B * W = (W * Bᴴ) * S⁻¹ * (W * Bᴴ)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hW_herm.eq, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hB]
    exact hA.inv.isHermitian.sub (isHermitian_mul_mul_conjTranspose _ hS_pos.inv.isHermitian)
  set r₁ : ℝ := (star y₁ ⬝ᵥ (M₁₁ *ᵥ y₁)).re
  set r₂ : ℝ := (star y₂ ⬝ᵥ (S⁻¹ *ᵥ y₂)).re
  set zeta : ℂ := star y₁ ⬝ᵥ ((W * Bᴴ * S⁻¹) *ᵥ y₂)
  refine ⟨r₁, r₂, zeta,
    inv_notayTransformedMatrix_primal_quadForm_ge hA hDA hC hBC hA_le y₁,
    inv_saddleSchurComplement_quadForm_ge hA hC hBC hDC hγC hS_le y₂, ?_, ?_⟩
  · have hy₁_x₁ : star y₁ ⬝ᵥ x₁ = (r₁ : ℂ) + zeta := by
      rw [hx₁_eq, dotProduct_add, coe_re_star_dotProduct_mulVec_self hM₁₁_herm y₁]
    have hy₁_Pw : star y₁ ⬝ᵥ (P_A *ᵥ w₁) = 0 := by
      have hstar : star y₁ ᵥ* P_A = star (P_Aᴴ *ᵥ y₁) := by
        calc star y₁ ᵥ* P_A = star y₁ ᵥ* P_Aᴴᴴ := by rw [conjTranspose_conjTranspose]
          _ = star (P_Aᴴ *ᵥ y₁) := (star_mulVec P_Aᴴ y₁).symm
      rw [dotProduct_mulVec, hstar, hPAy₁, star_zero, zero_dotProduct]
    have h := congr_arg (star y₁ ⬝ᵥ ·) hxPw₁
    rwa [dotProduct_sub, hy₁_Pw, sub_zero, hy₁_x₁, dotProduct_smul, smul_eq_mul,
      ← coe_re_star_dotProduct_mulVec_self hDA.inv.isHermitian y₁] at h
  · have hconj_eq : star y₂ ⬝ᵥ ((-S⁻¹ * B * W) *ᵥ y₁) = -(star zeta) := by
      have hadj : (W * Bᴴ * S⁻¹)ᴴ = S⁻¹ * B * W := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          hS_pos.inv.isHermitian.eq, hW_herm.eq, Matrix.mul_assoc]
      rw [show -S⁻¹ * B * W = -(S⁻¹ * B * W) by simp [Matrix.neg_mul], neg_mulVec,
        dotProduct_neg, ← hadj]
      congr 1
      calc star y₂ ⬝ᵥ ((W * Bᴴ * S⁻¹)ᴴ *ᵥ y₁)
        _ = (star y₂ ᵥ* (W * Bᴴ * S⁻¹)ᴴ) ⬝ᵥ y₁ := dotProduct_mulVec _ _ _
        _ = star ((W * Bᴴ * S⁻¹) *ᵥ y₂) ⬝ᵥ y₁ := by rw [← star_mulVec]
        _ = star (star y₁ ⬝ᵥ ((W * Bᴴ * S⁻¹) *ᵥ y₂)) := by
              rw [dotProduct_comm, star_dotProduct, dotProduct_comm, star_star]
    have hy₂_x₂ : star y₂ ⬝ᵥ x₂ = (r₂ : ℂ) - star zeta := by
      rw [hx₂_eq, dotProduct_add, hconj_eq,
        coe_re_star_dotProduct_mulVec_self hS_pos.inv.isHermitian y₂]
      ring
    have hy₂_Pw : star y₂ ⬝ᵥ (P_C *ᵥ w₂) = 0 := by
      have hstar : star y₂ ᵥ* P_C = star (P_Cᴴ *ᵥ y₂) := by
        calc star y₂ ᵥ* P_C = star y₂ ᵥ* P_Cᴴᴴ := by rw [conjTranspose_conjTranspose]
          _ = star (P_Cᴴ *ᵥ y₂) := (star_mulVec P_Cᴴ y₂).symm
      rw [dotProduct_mulVec, hstar, hPCy₂, star_zero, zero_dotProduct]
    have h := congr_arg (star y₂ ⬝ᵥ ·) hxPw₂
    rwa [dotProduct_sub, hy₂_Pw, sub_zero, hy₂_x₂, dotProduct_smul, smul_eq_mul,
      ← coe_re_star_dotProduct_mulVec_self hDC.inv.isHermitian y₂] at h

end BlockInverseIdentities

section NotayEtaNonneg
variable {I₁ I₂ J₁ J₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
  [Fintype J₁] [Fintype J₂]

private lemma gam_inv_le_kappa_of_card_lt {I' J' : Type*} [Fintype I'] [DecidableEq I']
    [Fintype J'] {X D : Matrix I' I' ℂ} {P : Matrix I' J' ℂ} {γ κ : ℝ}
    (hX : X.PosDef) (hD : D.PosDef)
    (hinv_ge : ∀ y : I' → ℂ, γ⁻¹ * (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re ≤ (star y ⬝ᵥ (X⁻¹ *ᵥ y)).re)
    (hApp : SatisfiesWeightedApproxProp X D P κ)
    (hlt : Fintype.card J' < Fintype.card I') :
    γ⁻¹ ≤ κ := by
  obtain ⟨y, hy_ne, hy_orth⟩ := exists_nonzero_orth_of_card_lt hlt P
  set u : I' → ℂ := X⁻¹ *ᵥ y
  have hXu : X *ᵥ u = y := by
    dsimp only [u]
    rw [mulVec_mulVec, mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX.isUnit), one_mulVec]
  obtain ⟨v, hv⟩ := satisfiesWeightedApproxProp_iff.mp hApp u
  have hcross1 : star (P *ᵥ v) ⬝ᵥ y = 0 := by
    rw [star_mulVec]
    calc (star v ᵥ* Pᴴ) ⬝ᵥ y = star v ⬝ᵥ (Pᴴ *ᵥ y) := (dotProduct_mulVec _ _ _).symm
      _ = 0 := by rw [hy_orth, dotProduct_zero]
  have hcross2 : star y ⬝ᵥ (P *ᵥ v) = 0 := by
    calc star y ⬝ᵥ (P *ᵥ v)
      _ = star (star (P *ᵥ v) ⬝ᵥ y) := by
            rw [dotProduct_comm, star_dotProduct, dotProduct_comm, star_star]
      _ = 0 := by rw [hcross1, star_zero]
  have hcs_err : ((star y ⬝ᵥ (X⁻¹ *ᵥ y)).re) ^ 2 ≤
      (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re * (star (u - P *ᵥ v) ⬝ᵥ (D *ᵥ (u - P *ᵥ v))).re := by
    have hdot : star y ⬝ᵥ (u - P *ᵥ v) = star y ⬝ᵥ u := by
      rw [dotProduct_sub, hcross2, sub_zero]
    have hDp : star (D⁻¹ *ᵥ y) ⬝ᵥ (D *ᵥ (u - P *ᵥ v)) = star y ⬝ᵥ u := by
      calc star (D⁻¹ *ᵥ y) ⬝ᵥ (D *ᵥ (u - P *ᵥ v))
        _ = (star y ᵥ* D⁻¹) ⬝ᵥ (D *ᵥ (u - P *ᵥ v)) := by rw [star_mulVec, hD.inv.isHermitian.eq]
        _ = star y ⬝ᵥ (D⁻¹ *ᵥ (D *ᵥ (u - P *ᵥ v))) := (dotProduct_mulVec _ _ _).symm
        _ = star y ⬝ᵥ (u - P *ᵥ v) := by
              rw [mulVec_mulVec, nonsing_inv_mul D (D.isUnit_iff_isUnit_det.mp hD.isUnit),
                one_mulVec]
        _ = star y ⬝ᵥ u := hdot
    have hcs := re_sq_dotProduct_mulVec_le hD.posSemidef (D⁻¹ *ᵥ y) (u - P *ᵥ v)
    have hDinv_quad : star (D⁻¹ *ᵥ y) ⬝ᵥ (D *ᵥ (D⁻¹ *ᵥ y)) = star y ⬝ᵥ (D⁻¹ *ᵥ y) := by
      calc star (D⁻¹ *ᵥ y) ⬝ᵥ (D *ᵥ (D⁻¹ *ᵥ y))
        _ = star (D⁻¹ *ᵥ y) ⬝ᵥ y := by
              rw [mulVec_mulVec, mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp hD.isUnit),
                one_mulVec]
        _ = (star y ᵥ* D⁻¹) ⬝ᵥ y := by rw [star_mulVec, hD.inv.isHermitian.eq]
        _ = star y ⬝ᵥ (D⁻¹ *ᵥ y) := (dotProduct_mulVec _ _ _).symm
    rwa [hDp, hDinv_quad] at hcs
  have hyu : star y ⬝ᵥ u = star u ⬝ᵥ (X *ᵥ u) := by
    calc star y ⬝ᵥ u
      _ = (star u ᵥ* X) ⬝ᵥ u := by rw [← hXu, star_mulVec, hX.isHermitian.eq]
      _ = star u ⬝ᵥ (X *ᵥ u) := (dotProduct_mulVec _ _ _).symm
  have hyu_pos : 0 < (star y ⬝ᵥ (X⁻¹ *ᵥ y)).re := re_star_dotProduct_pos hX.inv hy_ne
  have hyD_pos : 0 < (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re := re_star_dotProduct_pos hD.inv hy_ne
  have h2 : (star (u - P *ᵥ v) ⬝ᵥ (D *ᵥ (u - P *ᵥ v))).re ≤ κ * (star y ⬝ᵥ (X⁻¹ *ᵥ y)).re := by
    simpa [← hyu] using hv
  have hcs2 : ((star y ⬝ᵥ (X⁻¹ *ᵥ y)).re) ^ 2 ≤
      (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re * (κ * (star y ⬝ᵥ (X⁻¹ *ᵥ y)).re) :=
    hcs_err.trans (mul_le_mul_of_nonneg_left h2 hyD_pos.le)
  have hle_k : (star y ⬝ᵥ (X⁻¹ *ᵥ y)).re ≤ κ * (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re := by
    have hsq : (star y ⬝ᵥ (X⁻¹ *ᵥ y)).re * (star y ⬝ᵥ (X⁻¹ *ᵥ y)).re ≤
        (star y ⬝ᵥ (X⁻¹ *ᵥ y)).re * (κ * (star y ⬝ᵥ (D⁻¹ *ᵥ y)).re) := by
      simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hcs2
    exact le_of_mul_le_mul_left hsq hyu_pos
  exact le_of_mul_le_mul_right ((hinv_ge y).trans hle_k) hyD_pos

/-- **Nonnegativity of `PaperLib.Matrix.notayEta` when either coarse block is strictly smaller than
the fine block**: under `|J₁| < |I₁|` or `|J₂| < |I₂|`,
`0 ≤ notayEta κ_A κ_C (notayGammaA α μ_A) γ_C ω` for every `ω ≥ 0`. -/
theorem notayEta_nonneg_of_card_lt
    {A D_A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ} {C D_C : Matrix I₂ I₂ ℂ}
    {P_A : Matrix I₁ J₁ ℂ} {P_C : Matrix I₂ J₂ ℂ}
    {α μ_A γ_C κ_A κ_C ω : ℝ}
    (hA : A.PosDef) (hDA : D_A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0)
    (hα : 0 < α) (hαμ : α * μ_A < 2)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re)
    (hDC : D_C.PosDef) (hγC : 0 < γ_C)
    (hS_le : ∀ q : I₂ → ℂ, (star q ⬝ᵥ (saddleSchurComplement A B C *ᵥ q)).re ≤
      γ_C * (star q ⬝ᵥ (D_C *ᵥ q)).re)
    (hApproxA : SatisfiesWeightedApproxProp A D_A P_A κ_A)
    (hApproxC : SatisfiesWeightedApproxProp (notayStabilizedBlock A D_A B C α) D_C P_C κ_C)
    (hcard : Fintype.card J₁ < Fintype.card I₁ ∨ Fintype.card J₂ < Fintype.card I₂)
    (hω : 0 ≤ ω) :
    0 ≤ notayEta κ_A κ_C (notayGammaA α μ_A) γ_C ω := by
  classical
  set γ_A : ℝ := notayGammaA α μ_A
  have hγA : 0 < γ_A := notayGammaA_pos hα hαμ
  rcases hcard with hlt₁ | hlt₂
  · have hμA_le_γA : μ_A ≤ γ_A := by
      have hden : 0 < α * (2 - α * μ_A) := mul_pos hα (sub_pos.mpr hαμ)
      refine le_of_mul_le_mul_right ?_ hden
      rw [show γ_A = (α * (2 - α * μ_A))⁻¹ from notayGammaA_def α μ_A, inv_mul_cancel₀ hden.ne']
      nlinarith [sq_nonneg (1 - α * μ_A)]
    have hA_le_γA : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ γ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re :=
      fun x ↦ (hA_le x).trans (mul_le_mul_of_nonneg_right hμA_le_γA
        (re_star_dotProduct_nonneg hDA.posSemidef x))
    have hinvA : ∀ y : I₁ → ℂ, γ_A⁻¹ * (star y ⬝ᵥ (D_A⁻¹ *ᵥ y)).re ≤
        (star y ⬝ᵥ (A⁻¹ *ᵥ y)).re :=
      fun y ↦ inv_quadForm_ge_of_quadForm_le hA hDA hγA hA_le_γA y
    have hle_kA : γ_A⁻¹ ≤ κ_A :=
      gam_inv_le_kappa_of_card_lt hA hDA hinvA hApproxA hlt₁
    have hsum : 0 ≤ (1 - ω / κ_A) + (ω * γ_A - 1) := by
      have h1 : κ_A⁻¹ ≤ γ_A := by simpa using inv_anti₀ (inv_pos.mpr hγA) hle_kA
      have h2 := mul_le_mul_of_nonneg_left h1 hω
      rw [← div_eq_mul_inv] at h2
      linarith
    have hmax : 0 ≤ max (1 - ω / κ_A) (ω * γ_A - 1) := by
      by_contra hlt; push Not at hlt
      linarith [le_max_left (1 - ω / κ_A) (ω * γ_A - 1),
        le_max_right (1 - ω / κ_A) (ω * γ_A - 1)]
    rw [notayEta_def]
    rcases le_max_iff.mp (le_refl (max (1 - ω / κ_A) (ω * γ_A - 1))) with h1 | h2
    · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left
        (le_max_of_le_left (hmax.trans h1))))
    · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (hmax.trans h2)))
  · set C_hat : Matrix I₂ I₂ ℂ := notayStabilizedBlock A D_A B C α
    have hChat_pos : C_hat.PosDef := posDef_notayStabilizedBlock hA hDA hC hBC hα hαμ hA_le
    have hChat_le_S : ∀ q : I₂ → ℂ,
        (star q ⬝ᵥ (C_hat *ᵥ q)).re ≤ (star q ⬝ᵥ (saddleSchurComplement A B C *ᵥ q)).re := by
      intro q
      set W : Matrix I₁ I₁ ℂ := (α : ℂ) • D_A⁻¹ - A⁻¹
      have hsub := notayStabilizedBlock_eq_saddleSchurComplement_sub hA.isUnit B C α (D_A := D_A)
      dsimp only at hsub
      have hW_herm : W.IsHermitian := by
        dsimp only [W]
        rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, hDA.inv.isHermitian.eq,
          hA.inv.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
      have hquad : star q ⬝ᵥ ((B * W * A * W * Bᴴ) *ᵥ q) =
          star (W *ᵥ (Bᴴ *ᵥ q)) ⬝ᵥ (A *ᵥ (W *ᵥ (Bᴴ *ᵥ q))) := by
        calc star q ⬝ᵥ ((B * W * A * W * Bᴴ) *ᵥ q)
          _ = star q ⬝ᵥ (B *ᵥ (W *ᵥ (A *ᵥ (W *ᵥ (Bᴴ *ᵥ q))))) := by
                simp only [Matrix.mul_assoc, mulVec_mulVec]
          _ = (star q ᵥ* B) ⬝ᵥ (W *ᵥ (A *ᵥ (W *ᵥ (Bᴴ *ᵥ q)))) := dotProduct_mulVec _ _ _
          _ = star (Bᴴ *ᵥ q) ⬝ᵥ (W *ᵥ (A *ᵥ (W *ᵥ (Bᴴ *ᵥ q)))) := by
                have hstar : star q ᵥ* B = star (Bᴴ *ᵥ q) := by
                  calc star q ᵥ* B = star q ᵥ* Bᴴᴴ := by rw [conjTranspose_conjTranspose]
                    _ = star (Bᴴ *ᵥ q) := (star_mulVec Bᴴ q).symm
                rw [hstar]
          _ = (star (Bᴴ *ᵥ q) ᵥ* W) ⬝ᵥ (A *ᵥ (W *ᵥ (Bᴴ *ᵥ q))) := dotProduct_mulVec _ _ _
          _ = star (W *ᵥ (Bᴴ *ᵥ q)) ⬝ᵥ (A *ᵥ (W *ᵥ (Bᴴ *ᵥ q))) := by
                have hstar : star (Bᴴ *ᵥ q) ᵥ* W = star (W *ᵥ (Bᴴ *ᵥ q)) := by
                  calc star (Bᴴ *ᵥ q) ᵥ* W = star (Bᴴ *ᵥ q) ᵥ* Wᴴ := by rw [hW_herm.eq]
                    _ = star (W *ᵥ (Bᴴ *ᵥ q)) := (star_mulVec W _).symm
                rw [hstar]
      rw [show C_hat = saddleSchurComplement A B C - B * W * A * W * Bᴴ from hsub,
        sub_mulVec, dotProduct_sub, hquad, Complex.sub_re]
      linarith [re_star_dotProduct_nonneg hA.posSemidef (W *ᵥ (Bᴴ *ᵥ q))]
    have hChat_le_γC : ∀ q : I₂ → ℂ,
        (star q ⬝ᵥ (C_hat *ᵥ q)).re ≤ γ_C * (star q ⬝ᵥ (D_C *ᵥ q)).re :=
      fun q ↦ (hChat_le_S q).trans (hS_le q)
    have hinvChat : ∀ y : I₂ → ℂ, γ_C⁻¹ * (star y ⬝ᵥ (D_C⁻¹ *ᵥ y)).re ≤
        (star y ⬝ᵥ (C_hat⁻¹ *ᵥ y)).re :=
      fun y ↦ inv_quadForm_ge_of_quadForm_le hChat_pos hDC hγC hChat_le_γC y
    have hle_kC : γ_C⁻¹ ≤ κ_C :=
      gam_inv_le_kappa_of_card_lt hChat_pos hDC hinvChat hApproxC hlt₂
    have hsum : 0 ≤ (1 - ω / κ_C) + (ω * γ_C - 1) := by
      have h1 : κ_C⁻¹ ≤ γ_C := by simpa using inv_anti₀ (inv_pos.mpr hγC) hle_kC
      have h2 := mul_le_mul_of_nonneg_left h1 hω
      rw [← div_eq_mul_inv] at h2
      linarith
    have hmax : 0 ≤ max (1 - ω / κ_C) (ω * γ_C - 1) := by
      by_contra hlt; push Not at hlt
      linarith [le_max_left (1 - ω / κ_C) (ω * γ_C - 1),
        le_max_right (1 - ω / κ_C) (ω * γ_C - 1)]
    rw [notayEta_def]
    rcases le_max_iff.mp (le_refl (max (1 - ω / κ_C) (ω * γ_C - 1))) with h1 | h2
    · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left
        (le_max_of_le_right (hmax.trans h1))))
    · exact le_max_of_le_left (le_max_of_le_right (hmax.trans h2))

end NotayEtaNonneg

section NotayConvergenceTheorem
variable {I₁ I₂ J₁ J₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]

private lemma fromBlocks_diag_mulVec_inl {A' B' C' D' : Type*} [Fintype C'] [Fintype D']
    (M₁ : Matrix A' C' ℂ) (M₂ : Matrix B' D' ℂ) (v : C' ⊕ D' → ℂ) :
    (fromBlocks M₁ 0 0 M₂ *ᵥ v) ∘ Sum.inl = M₁ *ᵥ (v ∘ Sum.inl) := by
  ext i; rw [← Sum.elim_comp_inl_inr v, fromBlocks_mulVec]; simp [zero_mulVec]

private lemma fromBlocks_diag_mulVec_inr {A' B' C' D' : Type*} [Fintype C'] [Fintype D']
    (M₁ : Matrix A' C' ℂ) (M₂ : Matrix B' D' ℂ) (v : C' ⊕ D' → ℂ) :
    (fromBlocks M₁ 0 0 M₂ *ᵥ v) ∘ Sum.inr = M₂ *ᵥ (v ∘ Sum.inr) := by
  ext i; rw [← Sum.elim_comp_inl_inr v, fromBlocks_mulVec]; simp [zero_mulVec]

/-- **Universal nonzero-eigenvalue bound in Notay's two-grid convergence theorem**:
for every `ω > 0` and every nonzero `μ ∈ spectrum ℂ T(ω)`,
`‖μ‖ ≤ notayEta κ_A κ_C (notayGammaA α μ_A) γ_C ω`. -/
theorem norm_mem_spectrum_weightedTwoGridMatrix_notay_le
    {A D_A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ} {C D_C : Matrix I₂ I₂ ℂ}
    {P_A : Matrix I₁ J₁ ℂ} {P_C : Matrix I₂ J₂ ℂ}
    {α μ_A γ_C κ_A κ_C ω : ℝ}
    (hA : A.PosDef) (hDA : D_A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0)
    (hα : 0 < α) (hαμ : α * μ_A < 2)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re)
    (hDC : D_C.PosDef) (hγC : 0 < γ_C)
    (hS_le : ∀ q : I₂ → ℂ, (star q ⬝ᵥ (saddleSchurComplement A B C *ᵥ q)).re ≤
      γ_C * (star q ⬝ᵥ (D_C *ᵥ q)).re)
    (hPA : Function.Injective P_A.mulVec) (hPC : Function.Injective P_C.mulVec)
    (hκA : 0 < κ_A) (hκC : 0 < κ_C)
    (hApproxA : SatisfiesWeightedApproxProp A D_A P_A κ_A)
    (hApproxC : SatisfiesWeightedApproxProp (notayStabilizedBlock A D_A B C α) D_C P_C κ_C)
    (hω : 0 < ω)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (weightedTwoGridMatrix (fromBlocks D_A 0 0 D_C)
      (notayTransformedMatrix A D_A B C α) (fromBlocks P_A 0 0 P_C) ω))
    (hμ_ne : μ ≠ 0) :
    ‖μ‖ ≤ notayEta κ_A κ_C (notayGammaA α μ_A) γ_C ω := by
  set γ_A : ℝ := notayGammaA α μ_A
  have hγA : 0 < γ_A := notayGammaA_pos hα hαμ
  set D : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ := fromBlocks D_A 0 0 D_C
  set P : Matrix (I₁ ⊕ I₂) (J₁ ⊕ J₂) ℂ := fromBlocks P_A 0 0 P_C
  set X : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ := notayTransformedMatrix A D_A B C α
  set C_hat : Matrix I₂ I₂ ℂ := notayStabilizedBlock A D_A B C α
  have hD_pos : D.PosDef := PosDef.fromBlocks_diag_complex hDA hDC
  have hX_unit : IsUnit X := isUnit_notayTransformedMatrix hA hDA hC hBC hα hαμ hA_le
  have hPG_unit : IsUnit (amgCoarseMatrix Pᴴ X P) :=
    isUnit_amgCoarseMatrix_notayTransformedMatrix hA hDA hC hBC hα hαμ hA_le hPA hPC
  have hD_inv : D⁻¹ = fromBlocks D_A⁻¹ 0 0 D_C⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [D]; rw [fromBlocks_multiply]
    have h1 : D_A * D_A⁻¹ = 1 := mul_nonsing_inv D_A (D_A.isUnit_iff_isUnit_det.mp hDA.isUnit)
    have h2 : D_C * D_C⁻¹ = 1 := mul_nonsing_inv D_C (D_C.isUnit_iff_isUnit_det.mp hDC.isUnit)
    simp [h1, h2, fromBlocks_one]
  obtain ⟨hμ_ne_one, x, w, hy_ne, hPG_orth, hxPw⟩ :=
    twoGrid_eigenvector_rescaled_residual hD_pos hX_unit hPG_unit hω hμ hμ_ne
  set y : I₁ ⊕ I₂ → ℂ := X *ᵥ x
  have h1m_ne : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.mpr hμ_ne_one.symm
  set lam : ℂ := (ω : ℂ) / (1 - μ)
  have hlam_ne : lam ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne') h1m_ne
  have hmu_eq : μ = 1 - (ω : ℂ) / lam := by
    dsimp only [lam]; field_simp [h1m_ne, Complex.ofReal_ne_zero.mpr hω.ne']; ring
  set x₁ : I₁ → ℂ := x ∘ Sum.inl
  set x₂ : I₂ → ℂ := x ∘ Sum.inr
  set y₁ : I₁ → ℂ := y ∘ Sum.inl
  set y₂ : I₂ → ℂ := y ∘ Sum.inr
  set w₁ : J₁ → ℂ := w ∘ Sum.inl
  set w₂ : J₂ → ℂ := w ∘ Sum.inr
  have hxPw₁ : x₁ - P_A *ᵥ w₁ = lam • (D_A⁻¹ *ᵥ y₁) := by
    have h := congr_arg (· ∘ Sum.inl) hxPw
    rwa [show (x - P *ᵥ w) ∘ Sum.inl = x₁ - (P *ᵥ w) ∘ Sum.inl from rfl,
      show (lam • (D⁻¹ *ᵥ y)) ∘ Sum.inl = lam • ((D⁻¹ *ᵥ y) ∘ Sum.inl) from rfl,
      hD_inv, fromBlocks_diag_mulVec_inl, fromBlocks_diag_mulVec_inl] at h
  have hxPw₂ : x₂ - P_C *ᵥ w₂ = lam • (D_C⁻¹ *ᵥ y₂) := by
    have h := congr_arg (· ∘ Sum.inr) hxPw
    rwa [show (x - P *ᵥ w) ∘ Sum.inr = x₂ - (P *ᵥ w) ∘ Sum.inr from rfl,
      show (lam • (D⁻¹ *ᵥ y)) ∘ Sum.inr = lam • ((D⁻¹ *ᵥ y) ∘ Sum.inr) from rfl,
      hD_inv, fromBlocks_diag_mulVec_inr, fromBlocks_diag_mulVec_inr] at h
  have hP_conj : Pᴴ = fromBlocks P_Aᴴ 0 0 P_Cᴴ := by
    dsimp only [P]; rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]
  have hPAy₁ : P_Aᴴ *ᵥ y₁ = 0 := by
    simpa [hP_conj, fromBlocks_diag_mulVec_inl] using congr_arg (· ∘ Sum.inl) hPG_orth
  have hPCy₂ : P_Cᴴ *ᵥ y₂ = 0 := by
    simpa [hP_conj, fromBlocks_diag_mulVec_inr] using congr_arg (· ∘ Sum.inr) hPG_orth
  set d₁ : ℝ := (star y₁ ⬝ᵥ (D_A⁻¹ *ᵥ y₁)).re
  set d₂ : ℝ := (star y₂ ⬝ᵥ (D_C⁻¹ *ᵥ y₂)).re
  have hd₁_nn : 0 ≤ d₁ := re_star_dotProduct_nonneg hDA.inv.posSemidef y₁
  have hd₂_nn : 0 ≤ d₂ := re_star_dotProduct_nonneg hDC.inv.posSemidef y₂
  have hd_pos : 0 < d₁ + d₂ := by
    by_cases hy₁0 : y₁ = 0
    · have hy₂0 : y₂ ≠ 0 := fun hy₂0 ↦ hy_ne <| by
        rw [← Sum.elim_comp_inl_inr y, show y ∘ Sum.inl = y₁ from rfl,
          show y ∘ Sum.inr = y₂ from rfl, hy₁0, hy₂0]
        ext (_ | _) <;> rfl
      exact add_pos_of_nonneg_of_pos hd₁_nn (re_star_dotProduct_pos hDC.inv hy₂0)
    · exact add_pos_of_pos_of_nonneg (re_star_dotProduct_pos hDA.inv hy₁0) hd₂_nn
  have happrox₁ : ‖lam‖ ^ 2 * d₁ ≤ κ_A * (star x₁ ⬝ᵥ (A *ᵥ x₁)).re :=
    weighted_approx_bound_of_orth hDA hApproxA hxPw₁ hPAy₁
  have happrox₂ : ‖lam‖ ^ 2 * d₂ ≤ κ_C * (star x₂ ⬝ᵥ (C_hat *ᵥ x₂)).re :=
    weighted_approx_bound_of_orth hDC hApproxC hxPw₂ hPCy₂
  have hxy_re : (star x₁ ⬝ᵥ (A *ᵥ x₁)).re + (star x₂ ⬝ᵥ (C_hat *ᵥ x₂)).re =
      lam.re * (d₁ + d₂) := by
    have hdec := re_dotProduct_notayTransformedMatrix hA.isHermitian hDA.isHermitian B C α x
    have hPxy : star (P *ᵥ w) ⬝ᵥ y = 0 := by
      rw [star_mulVec]
      calc (star w ᵥ* Pᴴ) ⬝ᵥ y = star w ⬝ᵥ (Pᴴ *ᵥ y) := (dotProduct_mulVec _ _ _).symm
        _ = 0 := by rw [hPG_orth, dotProduct_zero]
    have hsub : star x ⬝ᵥ y = star (x - P *ᵥ w) ⬝ᵥ y := by
      rw [star_sub, sub_dotProduct, hPxy, sub_zero]
    have hDy : star (D⁻¹ *ᵥ y) ⬝ᵥ y = ((d₁ + d₂ : ℝ) : ℂ) := by
      rw [star_mulVec, hD_pos.inv.isHermitian.eq, ← dotProduct_mulVec, hD_inv,
        ← Sum.elim_comp_inl_inr y, fromBlocks_mulVec, dotProduct_block]
      have hsum : (Sum.elim (D_A⁻¹ *ᵥ ((Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) ∘ Sum.inl) +
            (0 : Matrix I₁ I₂ ℂ) *ᵥ ((Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) ∘ Sum.inr))
          ((0 : Matrix I₂ I₁ ℂ) *ᵥ ((Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) ∘ Sum.inl) +
            D_C⁻¹ *ᵥ ((Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) ∘ Sum.inr))) =
          Sum.elim (D_A⁻¹ *ᵥ y₁) (D_C⁻¹ *ᵥ y₂) := by
        ext (_ | _) <;> simp [y₁, y₂]
      rw [hsum]
      change star y₁ ⬝ᵥ (D_A⁻¹ *ᵥ y₁) + star y₂ ⬝ᵥ (D_C⁻¹ *ᵥ y₂) = ((d₁ + d₂ : ℝ) : ℂ)
      rw [← coe_re_star_dotProduct_mulVec_self hDA.inv.isHermitian y₁,
        ← coe_re_star_dotProduct_mulVec_self hDC.inv.isHermitian y₂]
      push_cast; rfl
    have hre_xy : (star x ⬝ᵥ y).re = lam.re * (d₁ + d₂) := by
      rw [hsub, hxPw, star_smul, smul_dotProduct, smul_eq_mul, hDy, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [← hre_xy, ← hdec]
  have hkappa_sum : ‖lam‖ ^ 2 * (d₁ / κ_A + d₂ / κ_C) ≤ lam.re * (d₁ + d₂) := by
    have h1 : ‖lam‖ ^ 2 * (d₁ / κ_A) ≤ (star x₁ ⬝ᵥ (A *ᵥ x₁)).re := by
      rw [mul_div_assoc', div_le_iff₀ hκA]; simpa [mul_comm] using happrox₁
    have h2 : ‖lam‖ ^ 2 * (d₂ / κ_C) ≤ (star x₂ ⬝ᵥ (C_hat *ᵥ x₂)).re := by
      rw [mul_div_assoc', div_le_iff₀ hκC]; simpa [mul_comm] using happrox₂
    rw [mul_add, ← hxy_re]; exact add_le_add h1 h2
  obtain ⟨r₁, r₂, zeta, hr₁_ge, hr₂_ge, heq₁, heq₂⟩ :=
    notay_block_inverse_identities hA hDA hC hBC hA_le hDC hγC hS_le hX_unit
      hxPw₁ hxPw₂ hPAy₁ hPCy₂
  have hre_sum : lam.re * (d₁ + d₂) = r₁ + r₂ := by
    have h1 := congr_arg Complex.re heq₁
    have h2 := congr_arg Complex.re heq₂
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.star_def,
      Complex.conj_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at h1 h2
    linarith
  have hre_lam_pos : 0 < lam.re := by
    have hmin_pos : 0 < min γ_A⁻¹ γ_C⁻¹ * (d₁ + d₂) :=
      mul_pos (lt_min (inv_pos.mpr hγA) (inv_pos.mpr hγC)) hd_pos
    have h1 : min γ_A⁻¹ γ_C⁻¹ * d₁ ≤ γ_A⁻¹ * d₁ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hd₁_nn
    have h2 : min γ_A⁻¹ γ_C⁻¹ * d₂ ≤ γ_C⁻¹ * d₂ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hd₂_nn
    exact (mul_pos_iff_of_pos_right hd_pos).mp (by linarith)
  by_cases him : lam.im = 0
  · exact notay_norm_le_eta_of_im_eq_zero hκA hκC hγA hγC hω hd₁_nn hd₂_nn hd_pos
      hr₁_ge hr₂_ge hre_sum hre_lam_pos hkappa_sum hmu_eq him
  · exact notay_norm_le_eta_of_im_ne_zero hκA hκC hγA hγC hω hd_pos hr₁_ge hr₂_ge
      heq₁ heq₂ hre_sum hkappa_sum hlam_ne hmu_eq him

/-- **Spectral-radius bound in Notay's two-grid convergence theorem**: when `|J₁| < |I₁|` or
`|J₂| < |I₂|`,
`spectralRadius ℂ T(ω) ≤ ENNReal.ofReal (notayEta κ_A κ_C (notayGammaA α μ_A) γ_C ω)`. -/
theorem spectralRadius_weightedTwoGridMatrix_notay_le
    {A D_A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ} {C D_C : Matrix I₂ I₂ ℂ}
    {P_A : Matrix I₁ J₁ ℂ} {P_C : Matrix I₂ J₂ ℂ}
    {α μ_A γ_C κ_A κ_C ω : ℝ}
    (hA : A.PosDef) (hDA : D_A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0)
    (hα : 0 < α) (hαμ : α * μ_A < 2)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re)
    (hDC : D_C.PosDef) (hγC : 0 < γ_C)
    (hS_le : ∀ q : I₂ → ℂ, (star q ⬝ᵥ (saddleSchurComplement A B C *ᵥ q)).re ≤
      γ_C * (star q ⬝ᵥ (D_C *ᵥ q)).re)
    (hPA : Function.Injective P_A.mulVec) (hPC : Function.Injective P_C.mulVec)
    (hκA : 0 < κ_A) (hκC : 0 < κ_C)
    (hApproxA : SatisfiesWeightedApproxProp A D_A P_A κ_A)
    (hApproxC : SatisfiesWeightedApproxProp (notayStabilizedBlock A D_A B C α) D_C P_C κ_C)
    (hcard : Fintype.card J₁ < Fintype.card I₁ ∨ Fintype.card J₂ < Fintype.card I₂)
    (hω : 0 < ω) :
    spectralRadius ℂ (weightedTwoGridMatrix (fromBlocks D_A 0 0 D_C)
      (notayTransformedMatrix A D_A B C α) (fromBlocks P_A 0 0 P_C) ω) ≤
      ENNReal.ofReal (notayEta κ_A κ_C (notayGammaA α μ_A) γ_C ω) := by
  have heta_nn : 0 ≤ notayEta κ_A κ_C (notayGammaA α μ_A) γ_C ω :=
    notayEta_nonneg_of_card_lt hA hDA hC hBC hα hαμ hA_le hDC hγC hS_le
      hApproxA hApproxC hcard hω.le
  refine spectralRadius_le_of_forall_mem_spectrum_le heta_nn fun μ hμ ↦ ?_
  by_cases hμ0 : μ = 0
  · subst hμ0; simpa using heta_nn
  · exact norm_mem_spectrum_weightedTwoGridMatrix_notay_le hA hDA hC hBC hα hαμ hA_le hDC hγC
      hS_le hPA hPC hκA hκC hApproxA hApproxC hω hμ hμ0

/-- **Diagonal Jacobi specialization of Notay's spectral-radius bound**. -/
theorem spectralRadius_diagTwoGridMatrix_notay_le
    {A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ} {C : Matrix I₂ I₂ ℂ}
    {P_A : Matrix I₁ J₁ ℂ} {P_C : Matrix I₂ J₂ ℂ}
    {α μ_A γ_C κ_A κ_C ω : ℝ}
    (hA : A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0)
    (hα : 0 < α) (hαμ : α * μ_A < 2)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (A.diagPart *ᵥ x)).re)
    (hγC : 0 < γ_C)
    (hS_le : ∀ q : I₂ → ℂ, (star q ⬝ᵥ (saddleSchurComplement A B C *ᵥ q)).re ≤
      γ_C * (star q ⬝ᵥ ((notayStabilizedBlock A A.diagPart B C α).diagPart *ᵥ q)).re)
    (hPA : Function.Injective P_A.mulVec) (hPC : Function.Injective P_C.mulVec)
    (hκA : 0 < κ_A) (hκC : 0 < κ_C)
    (hApproxA : SatisfiesDiagApproxProp A P_A κ_A)
    (hApproxC : SatisfiesDiagApproxProp (notayStabilizedBlock A A.diagPart B C α) P_C κ_C)
    (hcard : Fintype.card J₁ < Fintype.card I₁ ∨ Fintype.card J₂ < Fintype.card I₂)
    (hω : 0 < ω) :
    spectralRadius ℂ (diagTwoGridMatrix (notayTransformedMatrix A A.diagPart B C α)
      (fromBlocks P_A 0 0 P_C) ω) ≤
      ENNReal.ofReal (notayEta κ_A κ_C (notayGammaA α μ_A) γ_C ω) := by
  rw [diagTwoGridMatrix_eq_weightedTwoGridMatrix_of_diagPart_eq rfl,
    diagPart_notayTransformedMatrix]
  exact spectralRadius_weightedTwoGridMatrix_notay_le hA (PosDef.diagPart hA) hC hBC hα hαμ hA_le
    (PosDef.diagPart (posDef_notayStabilizedBlock hA (PosDef.diagPart hA) hC hBC hα hαμ hA_le))
    hγC hS_le hPA hPC hκA hκC (satisfiesDiagApproxProp_iff.mp hApproxA)
    (satisfiesDiagApproxProp_iff.mp hApproxC) hcard hω

/-- **Strict two-grid contraction in Notay's convergence theorem**: for
`0 < ω < 2 * min (notayGammaA α μ_A)⁻¹ γ_C⁻¹`, `spectralRadius ℂ T(ω) < 1` unconditionally
(without requiring `|J₁| < |I₁|` or `|J₂| < |I₂|`). -/
theorem spectralRadius_weightedTwoGridMatrix_notay_lt_one
    {A D_A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ} {C D_C : Matrix I₂ I₂ ℂ}
    {P_A : Matrix I₁ J₁ ℂ} {P_C : Matrix I₂ J₂ ℂ}
    {α μ_A γ_C κ_A κ_C ω : ℝ}
    (hA : A.PosDef) (hDA : D_A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0)
    (hα : 0 < α) (hαμ : α * μ_A < 2)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (D_A *ᵥ x)).re)
    (hDC : D_C.PosDef) (hγC : 0 < γ_C)
    (hS_le : ∀ q : I₂ → ℂ, (star q ⬝ᵥ (saddleSchurComplement A B C *ᵥ q)).re ≤
      γ_C * (star q ⬝ᵥ (D_C *ᵥ q)).re)
    (hPA : Function.Injective P_A.mulVec) (hPC : Function.Injective P_C.mulVec)
    (hκA : 0 < κ_A) (hκC : 0 < κ_C)
    (hApproxA : SatisfiesWeightedApproxProp A D_A P_A κ_A)
    (hApproxC : SatisfiesWeightedApproxProp (notayStabilizedBlock A D_A B C α) D_C P_C κ_C)
    (hω0 : 0 < ω) (hω2 : ω < 2 * min (notayGammaA α μ_A)⁻¹ γ_C⁻¹) :
    spectralRadius ℂ (weightedTwoGridMatrix (fromBlocks D_A 0 0 D_C)
      (notayTransformedMatrix A D_A B C α) (fromBlocks P_A 0 0 P_C) ω) < 1 := by
  have heta := notayEta_lt_one hκA hκC (notayGammaA_pos hα hαμ) hγC hω0 hω2
  set M := weightedTwoGridMatrix (fromBlocks D_A 0 0 D_C)
    (notayTransformedMatrix A D_A B C α) (fromBlocks P_A 0 0 P_C) ω
  set η : ℝ := notayEta κ_A κ_C (notayGammaA α μ_A) γ_C ω
  have hle : ∀ μ ∈ spectrum ℂ M, ‖μ‖ ≤ max 0 η := fun μ hμ ↦ by
    by_cases hμ0 : μ = 0
    · subst hμ0; simp
    · exact (norm_mem_spectrum_weightedTwoGridMatrix_notay_le hA hDA hC hBC hα hαμ hA_le hDC hγC
        hS_le hPA hPC hκA hκC hApproxA hApproxC hω0 hμ hμ0).trans (le_max_right _ _)
  have hrad : spectralRadius ℂ M ≤ ENNReal.ofReal (max 0 η) :=
    spectralRadius_le_of_forall_mem_spectrum_le (le_max_left _ _) hle
  have hmax_lt : max 0 η < 1 := max_lt one_pos heta
  exact hrad.trans_lt (by simpa using ENNReal.ofReal_lt_one.mpr hmax_lt)

/-- **Diagonal Jacobi specialization of Notay's strict contraction theorem**. -/
theorem spectralRadius_diagTwoGridMatrix_notay_lt_one
    {A : Matrix I₁ I₁ ℂ} {B : Matrix I₂ I₁ ℂ} {C : Matrix I₂ I₂ ℂ}
    {P_A : Matrix I₁ J₁ ℂ} {P_C : Matrix I₂ J₂ ℂ}
    {α μ_A γ_C κ_A κ_C ω : ℝ}
    (hA : A.PosDef) (hC : C.PosSemidef)
    (hBC : ∀ q : I₂ → ℂ, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0)
    (hα : 0 < α) (hαμ : α * μ_A < 2)
    (hA_le : ∀ x : I₁ → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ μ_A * (star x ⬝ᵥ (A.diagPart *ᵥ x)).re)
    (hγC : 0 < γ_C)
    (hS_le : ∀ q : I₂ → ℂ, (star q ⬝ᵥ (saddleSchurComplement A B C *ᵥ q)).re ≤
      γ_C * (star q ⬝ᵥ ((notayStabilizedBlock A A.diagPart B C α).diagPart *ᵥ q)).re)
    (hPA : Function.Injective P_A.mulVec) (hPC : Function.Injective P_C.mulVec)
    (hκA : 0 < κ_A) (hκC : 0 < κ_C)
    (hApproxA : SatisfiesDiagApproxProp A P_A κ_A)
    (hApproxC : SatisfiesDiagApproxProp (notayStabilizedBlock A A.diagPart B C α) P_C κ_C)
    (hω0 : 0 < ω) (hω2 : ω < 2 * min (notayGammaA α μ_A)⁻¹ γ_C⁻¹) :
    spectralRadius ℂ (diagTwoGridMatrix (notayTransformedMatrix A A.diagPart B C α)
      (fromBlocks P_A 0 0 P_C) ω) < 1 := by
  rw [diagTwoGridMatrix_eq_weightedTwoGridMatrix_of_diagPart_eq rfl,
    diagPart_notayTransformedMatrix]
  exact spectralRadius_weightedTwoGridMatrix_notay_lt_one hA (PosDef.diagPart hA) hC hBC hα hαμ
    hA_le
    (PosDef.diagPart (posDef_notayStabilizedBlock hA (PosDef.diagPart hA) hC hBC hα hαμ hA_le))
    hγC hS_le hPA hPC hκA hκC (satisfiesDiagApproxProp_iff.mp hApproxA)
    (satisfiesDiagApproxProp_iff.mp hApproxC) hω0 hω2

end NotayConvergenceTheorem

/-! ### C. Sharpness of `0 < ω` on a concrete saddle-point system -/

section SharpnessWitness

private def sharpP : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private lemma sharpP_inj : Function.Injective sharpP.mulVec := fun u v huv ↦ by
  ext j
  fin_cases j
  have h0 := congr_fun huv 0
  simpa [sharpP, Matrix.mulVec, dotProduct] using h0

private lemma sharp_approx_one :
    SatisfiesWeightedApproxProp (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 sharpP 1 :=
  satisfiesWeightedApproxProp_iff.mpr fun u ↦ by
    refine ⟨fun _ ↦ u 0, ?_⟩
    rw [one_mulVec, one_mulVec, one_mul]
    have h0 : (u - sharpP *ᵥ fun _ ↦ u 0) 0 = 0 := by
      simp [sharpP, Matrix.mulVec, dotProduct]
    have h1 : (u - sharpP *ᵥ fun _ ↦ u 0) 1 = u 1 := by
      simp [sharpP, Matrix.mulVec, dotProduct]
    have h0_nn : 0 ≤ (star (u 0) * u 0).re := by
      have h : star (u 0) * u 0 = ((‖u 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      rw [h, Complex.ofReal_re]
      exact sq_nonneg _
    have hdot_lhs : (star (u - sharpP *ᵥ fun _ ↦ u 0) ⬝ᵥ (u - sharpP *ᵥ fun _ ↦ u 0)).re =
        (star (u 1) * u 1).re := by
      rw [dotProduct, Fin.sum_univ_two]
      simp only [Pi.star_apply, h0, h1, star_zero, zero_mul, zero_add]
    have hdot_rhs : (star u ⬝ᵥ u).re = (star (u 0) * u 0).re + (star (u 1) * u 1).re := by
      rw [dotProduct, Fin.sum_univ_two, Complex.add_re]; rfl
    linarith

private lemma sharp_approx_two :
    SatisfiesWeightedApproxProp ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) sharpP 1 :=
  satisfiesWeightedApproxProp_iff.mpr fun u ↦ by
    obtain ⟨v, hv⟩ := satisfiesWeightedApproxProp_iff.mp sharp_approx_one u
    refine ⟨v, ?_⟩
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
    simpa [one_mulVec] using mul_le_mul_of_nonneg_left hv (show (0 : ℝ) ≤ 2 by norm_num)

private lemma sharp_S_eq :
    saddleSchurComplement (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 =
      (2 : ℂ) • 1 := by
  rw [saddleSchurComplement_def]
  simp only [inv_one, conjTranspose_one, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

private lemma sharp_Chat_eq :
    notayStabilizedBlock (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      (2 : ℂ) • 1 := by
  rw [notayStabilizedBlock_def (1 : Matrix (Fin 2) (Fin 2) ℂ) 1
      (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1,
    notayPrimalPrecond_def (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1]
  simp only [inv_one, Matrix.mul_one, Matrix.one_mul, conjTranspose_one]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

private lemma sharp_diag_two :
    ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).diagPart = (2 : ℂ) • 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private noncomputable abbrev sharpX : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  notayTransformedMatrix 1 1 1 1 1

private abbrev sharpBlockP : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℂ :=
  fromBlocks sharpP 0 0 sharpP

private def sharpVec : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] 0

private lemma sharpVec_ne_zero : sharpVec ≠ 0 := fun h0 ↦ by
  simpa [sharpVec] using congr_fun h0 (Sum.inl 1)

private lemma sharp_X_eq : sharpX = fromBlocks 1 0 0 ((2 : ℂ) • 1) := by
  rw [sharpX, notayTransformedMatrix_eq_fromBlocks]
  simp only [inv_one, Matrix.mul_one, conjTranspose_one]
  have h0 : (1 - ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by simp
  rw [h0, Matrix.mul_zero, neg_zero, sharp_Chat_eq]

private lemma sharp_X_diag : sharpX.diagPart = sharpX := by
  rw [sharp_X_eq, diagPart_fromBlocks, diagPart_one, sharp_diag_two]

private lemma sharp_orth : sharpBlockPᴴ *ᵥ (sharpX *ᵥ sharpVec) = 0 := by
  have hP_conj : sharpBlockPᴴ = fromBlocks sharpPᴴ 0 0 sharpPᴴ := by
    rw [sharpBlockP, fromBlocks_conjTranspose, conjTranspose_zero]
  rw [sharp_X_eq, hP_conj]
  ext (j | j) <;> fin_cases j <;> simp [sharpVec, sharpP, Matrix.mulVec, dotProduct]

private lemma sharp_errProp_mulVec :
    amgErrorPropagation sharpBlockPᴴ sharpX sharpBlockP *ᵥ sharpVec = sharpVec := by
  rw [amgErrorPropagation_def, amgCoarseCorrection_def, sub_mulVec, one_mulVec]
  have h0 : (sharpBlockP * (amgCoarseMatrix sharpBlockPᴴ sharpX sharpBlockP)⁻¹ *
      sharpBlockPᴴ * sharpX) *ᵥ sharpVec = 0 := by
    rw [Matrix.mul_assoc _ sharpBlockPᴴ sharpX, ← mulVec_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, sharp_orth, mulVec_zero, mulVec_zero]
  rw [h0, sub_zero]

private lemma sharp_diagTwoGrid_mulVec (ω : ℝ) :
    diagTwoGridMatrix sharpX sharpBlockP ω *ᵥ sharpVec = ((1 - ω : ℝ) : ℂ) • sharpVec := by
  have hX_unit : IsUnit sharpX := by
    rw [sharp_X_eq]
    exact (PosDef.fromBlocks_diag_complex PosDef.one (PosDef.one.smul two_pos)).isUnit
  have hXinvX : sharpX.diagPart⁻¹ * sharpX = 1 := by
    rw [sharp_X_diag]
    exact nonsing_inv_mul sharpX (sharpX.isUnit_iff_isUnit_det.mp hX_unit)
  rw [diagTwoGridMatrix_def, weightedTwoGridMatrix_def, ← mulVec_mulVec, sharp_errProp_mulVec,
    sub_mulVec, one_mulVec, smul_mulVec, hXinvX, one_mulVec]
  ext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- **Sharpness of `0 < ω`**: on `I₁ = I₂ = Fin 2`, `J₁ = J₂ = Fin 1`, with `A = B = C = D_A = 1`,
`α = 1`, and `P_A = P_C = (1, 0)ᵀ`, every hypothesis of Notay's theorem holds: `ρ(T(1/2)) < 1`,
while `ρ(T(0)) = 1` and `ρ(T(-1)) > 1` (`2 ∈ spectrum ℂ T(-1)`). -/
private theorem exists_notay_twoGrid_sharpness_witness :
    ∃ (A D_A B C : Matrix (Fin 2) (Fin 2) ℂ) (P_A P_C : Matrix (Fin 2) (Fin 1) ℂ),
      A.PosDef ∧ D_A.PosDef ∧ C.PosSemidef ∧
      (∀ q, Bᴴ *ᵥ q = 0 → C *ᵥ q = 0 → q = 0) ∧
      (∀ x, (star x ⬝ᵥ (A *ᵥ x)).re ≤ 1 * (star x ⬝ᵥ (D_A *ᵥ x)).re) ∧
      Function.Injective P_A.mulVec ∧ Function.Injective P_C.mulVec ∧
      SatisfiesDiagApproxProp A P_A 1 ∧
      SatisfiesDiagApproxProp (notayStabilizedBlock A D_A B C 1) P_C 1 ∧
      spectralRadius ℂ (diagTwoGridMatrix (notayTransformedMatrix A D_A B C 1)
        (fromBlocks P_A 0 0 P_C) (1 / 2)) < 1 ∧
      spectralRadius ℂ (diagTwoGridMatrix (notayTransformedMatrix A D_A B C 1)
        (fromBlocks P_A 0 0 P_C) 0) = 1 ∧
      1 < spectralRadius ℂ (diagTwoGridMatrix (notayTransformedMatrix A D_A B C 1)
        (fromBlocks P_A 0 0 P_C) (-1)) := by
  refine ⟨1, 1, 1, 1, sharpP, sharpP, PosDef.one, PosDef.one, PosSemidef.one, ?_, ?_,
    sharpP_inj, sharpP_inj, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq _; simpa using hq
  · intro x; simp
  · simp only [satisfiesDiagApproxProp_iff, diagPart_one]; exact sharp_approx_one
  · rw [satisfiesDiagApproxProp_def, sharp_Chat_eq, sharp_diag_two]
    exact sharp_approx_two
  · have hA_le : ∀ x : Fin 2 → ℂ,
        (star x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)).re ≤
          1 * (star x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ).diagPart *ᵥ x)).re := by
      intro x; simp [diagPart_one]
    have hS_le : ∀ q : Fin 2 → ℂ,
        (star q ⬝ᵥ (saddleSchurComplement (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *ᵥ q)).re ≤
          1 * (star q ⬝ᵥ ((notayStabilizedBlock (1 : Matrix (Fin 2) (Fin 2) ℂ)
            (1 : Matrix (Fin 2) (Fin 2) ℂ).diagPart 1 1 1).diagPart *ᵥ q)).re := by
      intro q
      rw [diagPart_one, sharp_S_eq, sharp_Chat_eq, sharp_diag_two, one_mul]
    have hChat_app : SatisfiesDiagApproxProp (notayStabilizedBlock (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (1 : Matrix (Fin 2) (Fin 2) ℂ).diagPart 1 1 1) sharpP 1 := by
      rw [satisfiesDiagApproxProp_def, diagPart_one, sharp_Chat_eq, sharp_diag_two]
      exact sharp_approx_two
    have hlt := spectralRadius_diagTwoGridMatrix_notay_lt_one (A := (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (B := (1 : Matrix (Fin 2) (Fin 2) ℂ)) (C := (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (P_A := sharpP) (P_C := sharpP) (α := 1) (μ_A := 1) (γ_C := 1)
      (κ_A := 1) (κ_C := 1) (ω := 1 / 2) PosDef.one PosSemidef.one (fun q hq _ ↦ by simpa using hq)
      one_pos (by norm_num) hA_le one_pos hS_le sharpP_inj sharpP_inj one_pos one_pos
      (by simp only [satisfiesDiagApproxProp_iff, diagPart_one]; exact sharp_approx_one) hChat_app
      (by norm_num) (by norm_num [notayGammaA_def])
    simpa [diagPart_one] using hlt
  · refine le_antisymm ?_ ?_
    · rw [diagTwoGridMatrix_zero_omega]
      have hPG : IsUnit (amgCoarseMatrix sharpBlockPᴴ sharpX sharpBlockP) :=
        isUnit_amgCoarseMatrix_notayTransformedMatrix PosDef.one PosDef.one PosSemidef.one
          (fun q hq _ ↦ by simpa using hq) one_pos (by norm_num : (1 : ℝ) * 1 < 2)
          (fun x ↦ by simp) sharpP_inj sharpP_inj
      exact spectralRadius_le_one_of_mul_self_eq (amgErrorPropagation_mul_self hPG)
    · have hmem : (1 : ℂ) ∈ spectrum ℂ (diagTwoGridMatrix sharpX sharpBlockP 0) :=
        mem_spectrum_of_eigenvector sharpVec sharpVec_ne_zero
          (by simpa using sharp_diagTwoGrid_mulVec 0)
      rw [spectralRadius_eq_of_unital]
      calc (1 : ENNReal) = (‖(1 : ℂ)‖₊ : ENNReal) := by simp
        _ ≤ ⨆ z ∈ spectrum ℂ (diagTwoGridMatrix sharpX sharpBlockP 0), (‖z‖₊ : ENNReal) :=
              le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ENNReal)) (1 : ℂ) hmem
  · have hmem : (2 : ℂ) ∈ spectrum ℂ (diagTwoGridMatrix sharpX sharpBlockP (-1)) :=
      mem_spectrum_of_eigenvector sharpVec sharpVec_ne_zero
        (by norm_num [sharp_diagTwoGrid_mulVec (-1)])
    rw [spectralRadius_eq_of_unital]
    calc (1 : ENNReal) < (‖(2 : ℂ)‖₊ : ENNReal) := by norm_num
      _ ≤ ⨆ z ∈ spectrum ℂ (diagTwoGridMatrix sharpX sharpBlockP (-1)), (‖z‖₊ : ENNReal) :=
            le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ENNReal)) (2 : ℂ) hmem

end SharpnessWitness

end PaperLib.Matrix
