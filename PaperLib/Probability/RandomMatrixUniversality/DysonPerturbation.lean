/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.CoupledDysonFlow

/-!
# Spectral Perturbation, Measurable Dyson Step Kernel, and Local Lipschitz Principle

This file establishes:
1. Quantitative deterministic first-order (`eigenvalue_first_order_perturbation`,
   `eigenvalue_first_order_perturbation_diagReal`) and second-order
   (`second_order_diag_perturbation`) eigenvalue and eigenvector perturbation bounds for Hermitian
   matrices with simple spectrum, plus the resolvent-to-eigenvector bound
   `eigenvector_sq_le_two_mul_im_resolvent`.
2. Explicit measurable Lagrange spectral projections `eigProj`, the measurable doubly stochastic
   single-step Dyson tangent kernel `dysonStepKernel`, and the global-from-local Lipschitz
   principle `abs_sub_le_of_local_lipschitz`.
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Deterministic first- and second-order spectral perturbation -/

section SpectralPerturbation

open scoped Matrix.Norms.L2Operator

/-- Orthonormal column inner product for a unitary matrix. -/
theorem unitary_col_inner {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (a b : Fin N) :
    ∑ c : Fin N, star (U.1 c a) * U.1 c b = if a = b then 1 else 0 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hab := congrFun (congrFun h a) b
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply] using hab

/-- Row squared-norm sum equals `1` for every unitary matrix. -/
theorem unitary_row_norm_sq {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (b : Fin N) :
    ∑ a : Fin N, ‖U.1 b a‖ ^ 2 = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp U.2
  have hbb := congrFun (congrFun h b) b
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] at hbb
  have hre := congrArg Complex.re hbb
  simp only [Complex.one_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Column squared-norm sum equals `1` for every unitary matrix. -/
theorem unitary_col_norm_sq {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (a : Fin N) :
    ∑ b : Fin N, ‖U.1 b a‖ ^ 2 = 1 := by
  have h := unitary_col_inner U a a
  simp only [ite_true] at h
  have hre := congrArg Complex.re h
  simp only [Complex.one_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Eigenvalue equation `(A * U) c a = (eigAsc A hA a) * U c a` when
`A = U * diagReal (eigAsc A hA) * Uᴴ`. -/
private lemma mul_unitary_eq_eigAsc_mul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {U : Matrix.unitaryGroup (Fin N) ℂ}
    (hU : A = U.1 * diagReal (eigAsc A hA) * U.1ᴴ) (c a : Fin N) :
    (A * U.1) c a = ((eigAsc A hA a : ℝ) : ℂ) * U.1 c a := by
  have hUU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hAU : A * U.1 = U.1 * diagReal (eigAsc A hA) := by
    calc A * U.1 = U.1 * diagReal (eigAsc A hA) * U.1ᴴ * U.1 := by rw [← hU]
      _ = U.1 * diagReal (eigAsc A hA) * (U.1ᴴ * U.1) := by rw [Matrix.mul_assoc]
      _ = U.1 * diagReal (eigAsc A hA) := by rw [hUU, Matrix.mul_one]
  rw [hAU, Matrix.mul_apply]
  simp only [diagReal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma opNorm_mulVec_sq_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    ∑ d : Fin N, ‖(M *ᵥ v) d‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ d : Fin N, ‖v d‖ ^ 2 := by
  let vE : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  have hclm : ‖M‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ := by
    simpa using (Matrix.l2_opNorm_toEuclideanCLM (A := M)).symm
  have hop := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) vE
  rw [← hclm] at hop
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M vE‖ ^ 2 ≤ (‖M‖ * ‖vE‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  exact hsq

/-- Operator-norm bound on `∑_c star (w c) * (M * v) c` via Euclidean norms. -/
private lemma norm_inner_mulVec_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (w v : Fin N → ℂ) :
    ‖∑ c : Fin N, star (w c) * (M *ᵥ v) c‖ ≤
      ‖M‖ * Real.sqrt (∑ c : Fin N, ‖w c‖ ^ 2) * Real.sqrt (∑ c : Fin N, ‖v c‖ ^ 2) := by
  let wE : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 w
  let vE : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  have hinner : ∑ c : Fin N, star (w c) * (M *ᵥ v) c =
      @inner ℂ _ _ wE (Matrix.toEuclideanCLM (𝕜 := ℂ) M vE) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change star (w c) * (M *ᵥ v) c = (M *ᵥ v) c * star (w c); ring
  rw [hinner]
  have hcs := @norm_inner_le_norm ℂ _ _ _ _ wE (Matrix.toEuclideanCLM (𝕜 := ℂ) M vE)
  have hclm : ‖M‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ := by
    simpa using (Matrix.l2_opNorm_toEuclideanCLM (A := M)).symm
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M vE‖ ≤ ‖M‖ * ‖vE‖ := by
    rw [hclm]; exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) vE
  have hw : ‖wE‖ = Real.sqrt (∑ c : Fin N, ‖w c‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
  have hv : ‖vE‖ = Real.sqrt (∑ c : Fin N, ‖v c‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
  calc ‖@inner ℂ _ _ wE (Matrix.toEuclideanCLM (𝕜 := ℂ) M vE)‖
      ≤ ‖wE‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M vE‖ := hcs
    _ ≤ ‖wE‖ * (‖M‖ * ‖vE‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
    _ = ‖M‖ * Real.sqrt (∑ c : Fin N, ‖w c‖ ^ 2) * Real.sqrt (∑ c : Fin N, ‖v c‖ ^ 2) := by
        rw [hw, hv]; ring

/-- **Deterministic first-order eigenvalue perturbation** (quantitative Hellmann--Feynman):
for Hermitian `A` with simple eigenvalues separated by `≥ r > 0`, unitary diagonalizer `U`
(`A = U * diagReal (eigAsc A hA) * Uᴴ`), and Hermitian perturbation `V` with `‖V‖ ≤ r / 4`,
every ascending eigenvalue satisfies
`|eigAsc (A + V) a - eigAsc A a - (∑_c star (U c a) * (V *ᵥ U · a) c).re| ≤ 16 * ‖V‖ ^ 2 / r`. -/
theorem eigenvalue_first_order_perturbation {N : ℕ}
    {A V : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hV : V.IsHermitian)
    {U : Matrix.unitaryGroup (Fin N) ℂ} (hU : A = U.1 * diagReal (eigAsc A hA) * U.1ᴴ)
    {r : ℝ} (hr : 0 < r) (hgap : ∀ a b : Fin N, a < b → r ≤ eigAsc A hA b - eigAsc A hA a)
    (hV_le : ‖V‖ ≤ r / 4) (a : Fin N) :
    |eigAsc (A + V) (hA.add hV) a - eigAsc A hA a -
        (∑ c : Fin N, star (U.1 c a) * (V *ᵥ fun d ↦ U.1 d a) c).re| ≤
      16 * ‖V‖ ^ 2 / r := by
  obtain ⟨W, hW⟩ := exists_unitary_eq_conj_diagReal_eigAsc (hA.add hV)
  let lamA := eigAsc A hA
  let lamB := eigAsc (A + V) (hA.add hV)
  let c : Fin N → ℂ := fun b ↦ ∑ d : Fin N, star (U.1 d b) * W.1 d a
  have hc_norm_sq : ∑ b : Fin N, ‖c b‖ ^ 2 = 1 := by
    let Q : Matrix.unitaryGroup (Fin N) ℂ := star U * W
    have hQ : ∀ b, Q.1 b a = c b := fun b ↦ by
      change (U.1ᴴ * W.1) b a = _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, c]
    simpa only [← hQ] using unitary_col_norm_sq Q a
  have hkey : ∀ b : Fin N, ((lamB a - lamA b : ℝ) : ℂ) * c b =
      ∑ d : Fin N, star (U.1 d b) * (V *ᵥ fun e ↦ W.1 e a) d := fun b ↦ by
    have h1 : ∑ d : Fin N, star (U.1 d b) * ((A + V) * W.1) d a =
        ((lamB a : ℝ) : ℂ) * c b := by
      dsimp only [c]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [mul_unitary_eq_eigAsc_mul (hA.add hV) hW d a]; ring
    have h2 : ∑ d : Fin N, star (U.1 d b) * (A * W.1) d a = ((lamA b : ℝ) : ℂ) * c b := by
      calc ∑ d : Fin N, star (U.1 d b) * (A * W.1) d a
          = ∑ d : Fin N, ∑ e : Fin N, star (U.1 d b) * (A d e * W.1 e a) := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [Matrix.mul_apply, Finset.mul_sum]
        _ = ∑ e : Fin N, (∑ d : Fin N, star (A e d * U.1 d b)) * W.1 e a := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [star_mul', hA.apply d e]; ring
        _ = ∑ e : Fin N, star ((A * U.1) e b) * W.1 e a := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Matrix.mul_apply, star_sum]
        _ = ((lamA b : ℝ) : ℂ) * c b := by
            dsimp only [c]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [mul_unitary_eq_eigAsc_mul hA hU e b, star_mul', Complex.star_def,
              Complex.conj_ofReal]; ring
    have h3 : ∑ d : Fin N, star (U.1 d b) * ((A + V) * W.1) d a =
        (∑ d : Fin N, star (U.1 d b) * (A * W.1) d a) +
        (∑ d : Fin N, star (U.1 d b) * (V *ᵥ fun e ↦ W.1 e a) d) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Matrix.add_mul, Matrix.add_apply, mul_add]; rfl
    rw [h1, h2] at h3
    push_cast; linear_combination h3
  have hweyl : |lamB a - lamA a| ≤ ‖V‖ := by
    have h := abs_eigAsc_sub_le_norm (hA.add hV) hA a
    simpa only [add_sub_cancel_left] using h
  have hsep : ∀ b : Fin N, b ≠ a → (3 / 4 : ℝ) * r ≤ |lamB a - lamA b| := fun b hba ↦ by
    have hAB : r ≤ |lamA a - lamA b| := by
      rcases lt_or_gt_of_ne hba with hlt | hgt
      · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_eigAsc A hA hlt.le))]; exact hgap b a hlt
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_eigAsc A hA hgt.le))]
        exact hgap a b hgt
    have htri : |lamA a - lamA b| ≤ |lamB a - lamA b| + |lamB a - lamA a| := by
      calc |lamA a - lamA b| = |(lamA a - lamB a) + (lamB a - lamA b)| := by ring_nf
        _ ≤ |lamA a - lamB a| + |lamB a - lamA b| := abs_add_le _ _
        _ = |lamB a - lamA b| + |lamB a - lamA a| := by rw [abs_sub_comm, add_comm]
    linarith only [hAB, htri, hweyl, hV_le]
  have hoff_sum : ∑ b ∈ Finset.univ.erase a, ‖c b‖ ^ 2 ≤ (4 * ‖V‖ / (3 * r)) ^ 2 := by
    have hparseval : ∑ b : Fin N,
        ‖∑ d : Fin N, star (U.1 d b) * (V *ᵥ fun e ↦ W.1 e a) d‖ ^ 2 ≤ ‖V‖ ^ 2 := by
      let y : Fin N → ℂ := V *ᵥ fun e ↦ W.1 e a
      have hy_eq : ∑ b : Fin N, ‖∑ d : Fin N, star (U.1 d b) * y d‖ ^ 2 =
          ∑ d : Fin N, ‖y d‖ ^ 2 := by
        have h1 : ∀ b, ∑ d : Fin N, star (U.1 d b) * y d = (U.1ᴴ *ᵥ y) b := fun _ ↦ rfl
        simp_rw [h1]
        have hUU : U.1 * U.1ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
        have hdot : (∑ b : Fin N, star ((U.1ᴴ *ᵥ y) b) * (U.1ᴴ *ᵥ y) b) =
            ∑ d : Fin N, star (y d) * y d := by
          calc ∑ b : Fin N, star ((U.1ᴴ *ᵥ y) b) * (U.1ᴴ *ᵥ y) b
              = dotProduct (star (U.1ᴴ *ᵥ y)) (U.1ᴴ *ᵥ y) := rfl
            _ = dotProduct (star y ᵥ* U.1) (U.1ᴴ *ᵥ y) := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
            _ = dotProduct (star y ᵥ* (U.1 * U.1ᴴ)) y := by
                rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
            _ = ∑ d : Fin N, star (y d) * y d := by rw [hUU, Matrix.vecMul_one]; rfl
        have hre := congrArg Complex.re hdot
        simp only [Complex.re_sum] at hre
        have hconv : ∀ (z : ℂ), (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        simpa only [hconv] using hre
      rw [hy_eq]
      have hmv := opNorm_mulVec_sq_le V (fun e ↦ W.1 e a)
      rwa [unitary_col_norm_sq W a, mul_one] at hmv
    have hmul : ((3 / 4 : ℝ) * r) ^ 2 * ∑ b ∈ Finset.univ.erase a, ‖c b‖ ^ 2 ≤ ‖V‖ ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ b ∈ Finset.univ.erase a, ((3 / 4 : ℝ) * r) ^ 2 * ‖c b‖ ^ 2
          ≤ ∑ b ∈ Finset.univ.erase a, |lamB a - lamA b| ^ 2 * ‖c b‖ ^ 2 :=
            Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (hsep b (Finset.ne_of_mem_erase hb)) 2)
              (sq_nonneg _)
        _ = ∑ b ∈ Finset.univ.erase a,
              ‖∑ d : Fin N, star (U.1 d b) * (V *ᵥ fun e ↦ W.1 e a) d‖ ^ 2 := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← hkey b, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ b : Fin N,
              ‖∑ d : Fin N, star (U.1 d b) * (V *ᵥ fun e ↦ W.1 e a) d‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ ≤ ‖V‖ ^ 2 := hparseval
    have hpos : 0 < ((3 / 4 : ℝ) * r) ^ 2 := by positivity
    calc ∑ b ∈ Finset.univ.erase a, ‖c b‖ ^ 2
        ≤ ‖V‖ ^ 2 / ((3 / 4 : ℝ) * r) ^ 2 := (le_div_iff₀' hpos).mpr hmul
      _ = (4 * ‖V‖ / (3 * r)) ^ 2 := by field_simp [hr.ne']
  have hca_sq : 1 - (4 * ‖V‖ / (3 * r)) ^ 2 ≤ ‖c a‖ ^ 2 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun b ↦ ‖c b‖ ^ 2) (Finset.mem_univ a)
    linarith only [hc_norm_sq, hoff_sum, hsp]
  have hratio_le : 4 * ‖V‖ / (3 * r) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hV_le, hr]
  have hca_ge : 1 / 2 ≤ ‖c a‖ := by
    have hrat_nn : 0 ≤ 4 * ‖V‖ / (3 * r) := by positivity
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖c a‖ ^ 2 := by nlinarith [hratio_le, hrat_nn, hca_sq]
    nlinarith [norm_nonneg (c a)]
  have hca_pos : 0 < ‖c a‖ := by linarith only [hca_ge]
  let r_perp : Fin N → ℂ := fun d ↦ W.1 d a - c a * U.1 d a
  have hr_perp_sq : ∑ d : Fin N, ‖r_perp d‖ ^ 2 = ∑ b ∈ Finset.univ.erase a, ‖c b‖ ^ 2 := by
    have hexp : ∀ d : Fin N, W.1 d a = ∑ b : Fin N, U.1 d b * c b := fun d ↦ by
      have hUU : U.1 * U.1ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
      have h1 : (U.1 * (U.1ᴴ * W.1)) d a = W.1 d a := by
        rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
      rw [← h1, Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hrp_eq : ∀ d : Fin N, r_perp d = (U.1 *ᵥ fun b ↦ if b = a then 0 else c b) d := fun d ↦ by
      simp only [r_perp, hexp d, Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [ite_true, mul_zero, zero_add]
      have hsum : ∑ b ∈ Finset.univ.erase a, U.1 d b * (if b = a then 0 else c b) =
          ∑ b ∈ Finset.univ.erase a, U.1 d b * c b :=
        Finset.sum_congr rfl fun b hb ↦ by simp [Finset.ne_of_mem_erase hb]
      rw [hsum]; ring
    simp_rw [hrp_eq]
    let z : Fin N → ℂ := fun b ↦ if b = a then 0 else c b
    have hUU : U.1ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    have hdot : ∑ d : Fin N, star ((U.1 *ᵥ z) d) * (U.1 *ᵥ z) d =
        ∑ b : Fin N, star (z b) * z b := by
      calc ∑ d : Fin N, star ((U.1 *ᵥ z) d) * (U.1 *ᵥ z) d
          = dotProduct (star (U.1 *ᵥ z)) (U.1 *ᵥ z) := rfl
        _ = dotProduct (star z ᵥ* U.1ᴴ) (U.1 *ᵥ z) := by rw [Matrix.star_mulVec]
        _ = dotProduct (star z) ((U.1ᴴ * U.1) *ᵥ z) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
        _ = ∑ b : Fin N, star (z b) * z b := by rw [hUU, Matrix.one_mulVec]; rfl
    have hre := congrArg Complex.re hdot
    simp only [Complex.re_sum] at hre
    have hconv : ∀ (w : ℂ), (star w * w).re = ‖w‖ ^ 2 := fun w ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    simp only [hconv] at hre
    rw [hre, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [z, ite_true, norm_zero, sq, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun b hb ↦ by simp [Finset.ne_of_mem_erase hb]
  have hsplit_a : ((lamB a - lamA a : ℝ) : ℂ) * c a =
      c a * (∑ d : Fin N, star (U.1 d a) * (V *ᵥ fun e ↦ U.1 e a) d) +
      (∑ d : Fin N, star (U.1 d a) * (V *ᵥ r_perp) d) := by
    rw [hkey a, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hlin : (V *ᵥ fun e ↦ W.1 e a) d =
        c a * (V *ᵥ fun e ↦ U.1 e a) d + (V *ᵥ r_perp) d := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, r_perp]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hlin]; ring
  have hdiff_c : (((lamB a - lamA a : ℝ) : ℂ) -
        ∑ d : Fin N, star (U.1 d a) * (V *ᵥ fun e ↦ U.1 e a) d) * c a =
      ∑ d : Fin N, star (U.1 d a) * (V *ᵥ r_perp) d := by
    linear_combination hsplit_a
  have hnorm_rem : ‖∑ d : Fin N, star (U.1 d a) * (V *ᵥ r_perp) d‖ ≤
      ‖V‖ * (4 * ‖V‖ / (3 * r)) := by
    have h1 := norm_inner_mulVec_le V (fun d ↦ U.1 d a) r_perp
    rw [unitary_col_norm_sq U a, Real.sqrt_one, mul_one, hr_perp_sq] at h1
    have h2 : Real.sqrt (∑ b ∈ Finset.univ.erase a, ‖c b‖ ^ 2) ≤ 4 * ‖V‖ / (3 * r) :=
      (Real.sqrt_le_sqrt hoff_sum).trans_eq (Real.sqrt_sq (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have hnorm_diff : ‖((lamB a - lamA a : ℝ) : ℂ) -
      ∑ d : Fin N, star (U.1 d a) * (V *ᵥ fun e ↦ U.1 e a) d‖ ≤ 16 * ‖V‖ ^ 2 / r := by
    have hmul : ‖((lamB a - lamA a : ℝ) : ℂ) -
          ∑ d : Fin N, star (U.1 d a) * (V *ᵥ fun e ↦ U.1 e a) d‖ * ‖c a‖ ≤
        ‖V‖ * (4 * ‖V‖ / (3 * r)) := by
      rw [← norm_mul, hdiff_c]; exact hnorm_rem
    calc ‖((lamB a - lamA a : ℝ) : ℂ) -
            ∑ d : Fin N, star (U.1 d a) * (V *ᵥ fun e ↦ U.1 e a) d‖
        ≤ (‖V‖ * (4 * ‖V‖ / (3 * r))) / ‖c a‖ := (le_div_iff₀ hca_pos).mpr hmul
      _ ≤ (‖V‖ * (4 * ‖V‖ / (3 * r))) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hca_ge
      _ ≤ 16 * ‖V‖ ^ 2 / r := by
          have : ‖V‖ * (4 * ‖V‖ / (3 * r)) / (1 / 2) = (8 / 3 : ℝ) * ‖V‖ ^ 2 / r := by
            field_simp [hr.ne']; ring
          rw [this]
          exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖V‖]) hr.le
  calc |lamB a - lamA a - (∑ c : Fin N, star (U.1 c a) * (V *ᵥ fun d ↦ U.1 d a) c).re|
      = |(((lamB a - lamA a : ℝ) : ℂ) -
          ∑ c : Fin N, star (U.1 c a) * (V *ᵥ fun d ↦ U.1 d a) c).re| := by
        simp only [Complex.sub_re, Complex.ofReal_re]
    _ ≤ ‖((lamB a - lamA a : ℝ) : ℂ) -
          ∑ c : Fin N, star (U.1 c a) * (V *ᵥ fun d ↦ U.1 d a) c‖ := Complex.abs_re_le_norm _
    _ ≤ 16 * ‖V‖ ^ 2 / r := hnorm_diff

/-- Diagonal specialization of `eigenvalue_first_order_perturbation`:
when `V = diagReal v` and `|v b| ≤ C ≤ r / 4`, the first-order term is `∑_b ‖U b a‖^2 * v b`. -/
theorem eigenvalue_first_order_perturbation_diagReal {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {U : Matrix.unitaryGroup (Fin N) ℂ} (hU : A = U.1 * diagReal (eigAsc A hA) * U.1ᴴ)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hCr : C ≤ r / 4)
    (hgap : ∀ a b : Fin N, a < b → r ≤ eigAsc A hA b - eigAsc A hA a)
    {v : Fin N → ℝ} (hv : ∀ b, |v b| ≤ C) (a : Fin N) :
    |eigAsc (A + diagReal v) (hA.add (isHermitian_diagReal v)) a - eigAsc A hA a -
        ∑ b : Fin N, ‖U.1 b a‖ ^ 2 * v b| ≤
      16 * C ^ 2 / r := by
  have hnormV : ‖diagReal v‖ ≤ C := norm_diagReal_le hC hv
  have hpert := eigenvalue_first_order_perturbation hA (isHermitian_diagReal v) hU hr hgap
    (hnormV.trans hCr) a
  have hre_eq : (∑ c : Fin N, star (U.1 c a) * (diagReal v *ᵥ fun d ↦ U.1 d a) c).re =
      ∑ b : Fin N, ‖U.1 b a‖ ^ 2 * v b := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hmv : (diagReal v *ᵥ fun d ↦ U.1 d a) b = ((v b : ℝ) : ℂ) * U.1 b a := by
      simp [Matrix.mulVec, dotProduct, diagReal_apply]
    rw [hmv, show star (U.1 b a) * (((v b : ℝ) : ℂ) * U.1 b a) =
        (U.1 b a * star (U.1 b a)) * ((v b : ℝ) : ℂ) by ring,
      Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [hre_eq] at hpert
  exact hpert.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnormV 2) (by norm_num)) hr.le)

/-- **Deterministic second-order eigenvalue & eigenvector perturbation** for
`M = a • diagReal x + b • H`, where `x` has minimum gap `r > 0`, `a > 0`, `0 ≤ b`, and
`b * ‖H‖ ≤ a * r / 8`. Gives both the off-diagonal eigenvector squared-modulus expansion and
the second-order eigenvalue drift expansion. -/
theorem second_order_diag_perturbation {N : ℕ}
    {x : Fin N → ℝ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 < r)
    (hgap : ∀ p q : Fin N, p < q → r ≤ x q - x p)
    (hsmall : b * ‖H‖ ≤ a * r / 8)
    {U : Matrix.unitaryGroup (Fin N) ℂ}
    (hU : ((a : ℝ) : ℂ) • diagReal x + ((b : ℝ) : ℂ) • H =
      U.1 * diagReal (eigAsc (((a : ℝ) : ℂ) • diagReal x + ((b : ℝ) : ℂ) • H)
        (((isHermitian_diagReal x).smul (Complex.conj_ofReal a)).add
          (hH.smul (Complex.conj_ofReal b)))) * U.1ᴴ) :
    let hM : (((a : ℝ) : ℂ) • diagReal x + ((b : ℝ) : ℂ) • H).IsHermitian :=
      ((isHermitian_diagReal x).smul (Complex.conj_ofReal a)).add (hH.smul (Complex.conj_ofReal b))
    let y := eigAsc (((a : ℝ) : ℂ) • diagReal x + ((b : ℝ) : ℂ) • H) hM
    (∀ p q : Fin N, q ≠ p →
      |‖U.1 q p‖ ^ 2 - (b / a) ^ 2 * ‖H q p‖ ^ 2 / (x p - x q) ^ 2| ≤
        128 * (b * ‖H‖) ^ 3 / (a * r) ^ 3) ∧
    (∀ p : Fin N,
      |y p - a * x p - b * (H p p).re -
          (b ^ 2 / a) * ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (x p - x q)| ≤
        64 * (b * ‖H‖) ^ 3 / (a * r) ^ 2) := by
  intro hM y
  set M := ((a : ℝ) : ℂ) • diagReal x + ((b : ℝ) : ℂ) • H
  set ε : ℝ := b * ‖H‖
  have hε_nn : 0 ≤ ε := mul_nonneg hb (norm_nonneg _)
  have har_pos : 0 < a * r := mul_pos ha hr
  have hx_mono : Monotone x := fun p q hpq ↦ by
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · linarith only [hgap p q hlt, hr]
  have hax_eq : eigAsc (((a : ℝ) : ℂ) • diagReal x)
      ((isHermitian_diagReal x).smul (Complex.conj_ofReal a)) = fun p ↦ a * x p := by
    have heq : ((a : ℝ) : ℂ) • diagReal x = diagReal (fun p ↦ a * x p) := by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, diagReal_apply]
      split_ifs <;> push_cast <;> ring
    have hsub : ∀ {B C : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian),
        B = C → eigAsc B hB = eigAsc C hC := by rintro B _ hB hC rfl; rfl
    rw [hsub _ (isHermitian_diagReal _) heq]
    exact eigAsc_diagReal_of_monotone fun p q hpq ↦ mul_le_mul_of_nonneg_left (hx_mono hpq) ha.le
  have hweyl : ∀ p : Fin N, |y p - a * x p| ≤ ε := fun p ↦ by
    have h := abs_eigAsc_sub_le_norm hM ((isHermitian_diagReal x).smul (Complex.conj_ofReal a)) p
    rw [hax_eq] at h
    have hdiff : M - ((a : ℝ) : ℂ) • diagReal x = ((b : ℝ) : ℂ) • H := by dsimp only [M]; abel
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb] at h
    exact h
  have hgap_abs : ∀ {p q : Fin N}, q ≠ p → r ≤ |x p - x q| := fun {p q} hqp ↦ by
    rcases lt_or_gt_of_ne hqp with hlt | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr (hx_mono hlt.le))]; exact hgap q p hlt
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hx_mono hgt.le))]; exact hgap p q hgt
  have heig_coord : ∀ p q : Fin N,
      ((y p - a * x q : ℝ) : ℂ) * U.1 q p = ((b : ℝ) : ℂ) * (H *ᵥ fun c ↦ U.1 c p) q := by
    intro p q
    have h1 := mul_unitary_eq_eigAsc_mul hM hU q p
    have h2 : (M * U.1) q p =
        ((a * x q : ℝ) : ℂ) * U.1 q p + ((b : ℝ) : ℂ) * (H *ᵥ fun c ↦ U.1 c p) q := by
      dsimp only [M]
      rw [Matrix.add_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      congr 1
      · simp only [Matrix.mul_apply, diagReal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]; push_cast; ring
    rw [h2] at h1
    have hy : eigAsc M hM p = y p := rfl
    rw [hy] at h1; push_cast at h1 ⊢; linear_combination -h1
  have hdenom_r : ∀ {p q : Fin N}, q ≠ p → (7 / 8 : ℝ) * (a * r) ≤ |y p - a * x q| := by
    intro p q hqp
    have h1 : a * |x p - x q| ≤ |y p - a * x q| + |y p - a * x p| := by
      rw [show a * |x p - x q| = |a * x p - a * x q| by rw [← mul_sub, abs_mul, abs_of_pos ha]]
      calc |a * x p - a * x q| = |(a * x p - y p) + (y p - a * x q)| := by ring_nf
        _ ≤ |a * x p - y p| + |y p - a * x q| := abs_add_le _ _
        _ = |y p - a * x q| + |y p - a * x p| := by rw [abs_sub_comm, add_comm]
    have h2 : a * r ≤ a * |x p - x q| := mul_le_mul_of_nonneg_left (hgap_abs hqp) ha.le
    linarith only [h1, h2, hweyl p, hsmall]
  have hoff : ∀ p : Fin N, ∑ q ∈ Finset.univ.erase p, ‖U.1 q p‖ ^ 2 ≤
      (8 * ε / (7 * (a * r))) ^ 2 := fun p ↦ by
    have hHu : ∑ q : Fin N, ‖(H *ᵥ fun c ↦ U.1 c p) q‖ ^ 2 ≤ ‖H‖ ^ 2 := by
      have hmv := opNorm_mulVec_sq_le H (fun c ↦ U.1 c p)
      rwa [unitary_col_norm_sq U p, mul_one] at hmv
    have hmul : ((7 / 8 : ℝ) * (a * r)) ^ 2 * ∑ q ∈ Finset.univ.erase p, ‖U.1 q p‖ ^ 2 ≤ ε ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ q ∈ Finset.univ.erase p, ((7 / 8 : ℝ) * (a * r)) ^ 2 * ‖U.1 q p‖ ^ 2
          ≤ ∑ q ∈ Finset.univ.erase p, |y p - a * x q| ^ 2 * ‖U.1 q p‖ ^ 2 :=
            Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (hdenom_r (Finset.ne_of_mem_erase hq)) 2)
              (sq_nonneg _)
        _ = ∑ q ∈ Finset.univ.erase p, b ^ 2 * ‖(H *ᵥ fun c ↦ U.1 c p) q‖ ^ 2 := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            have h1 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (heig_coord p q)
            simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hb] at h1
            exact h1
        _ ≤ ∑ q : Fin N, b ^ 2 * ‖(H *ᵥ fun c ↦ U.1 c p) q‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = b ^ 2 * ∑ q : Fin N, ‖(H *ᵥ fun c ↦ U.1 c p) q‖ ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ b ^ 2 * ‖H‖ ^ 2 := mul_le_mul_of_nonneg_left hHu (sq_nonneg b)
        _ = ε ^ 2 := by dsimp only [ε]; ring
    calc ∑ q ∈ Finset.univ.erase p, ‖U.1 q p‖ ^ 2
        ≤ ε ^ 2 / ((7 / 8 : ℝ) * (a * r)) ^ 2 := (le_div_iff₀' (by positivity)).mpr hmul
      _ = (8 * ε / (7 * (a * r))) ^ 2 := by field_simp [har_pos.ne']
  have hdiag_sq : ∀ p : Fin N, 1 - (8 * ε / (7 * (a * r))) ^ 2 ≤ ‖U.1 p p‖ ^ 2 ∧
      ‖U.1 p p‖ ^ 2 ≤ 1 := fun p ↦ by
    have hsp := Finset.add_sum_erase Finset.univ (fun q ↦ ‖U.1 q p‖ ^ 2) (Finset.mem_univ p)
    have htot := unitary_col_norm_sq U p
    have hnn : 0 ≤ ∑ q ∈ Finset.univ.erase p, ‖U.1 q p‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact ⟨by linarith only [hsp, htot, hoff p], by linarith only [hsp, htot, hnn]⟩
  have hH_entry : ∀ q p : Fin N, ‖H q p‖ ≤ ‖H‖ := fun q p ↦ by
    have h1 := norm_inner_mulVec_le H (Pi.single q (1 : ℂ)) (Pi.single p (1 : ℂ))
    have hlhs : ∑ c : Fin N, star ((Pi.single q (1 : ℂ) : Fin N → ℂ) c) *
        (H *ᵥ (Pi.single p (1 : ℂ) : Fin N → ℂ)) c = H q p := by
      simp [Pi.single_apply, Matrix.mulVec, dotProduct]
    have hsq1 : ∀ i : Fin N, ∑ c : Fin N, ‖(Pi.single i (1 : ℂ) : Fin N → ℂ) c‖ ^ 2 = 1 :=
      fun i ↦ by simp [Pi.single_apply, apply_ite norm]
    rw [hlhs, hsq1 q, hsq1 p, Real.sqrt_one, mul_one, mul_one] at h1; exact h1
  have hH_off : ∀ p q : Fin N,
      ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ ≤ ‖H‖ * (8 * ε / (7 * (a * r))) := fun p q ↦ by
    let u_off : Fin N → ℂ := fun c ↦ if c = p then 0 else U.1 c p
    have h1 := norm_inner_mulVec_le H (Pi.single q (1 : ℂ)) u_off
    have hlhs : ∑ d : Fin N, star ((Pi.single q (1 : ℂ) : Fin N → ℂ) d) * (H *ᵥ u_off) d =
        ∑ c ∈ Finset.univ.erase p, H q c * U.1 c p := by
      simp only [Pi.single_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
      simp only [u_off, ite_true, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun c hc ↦ by simp [Finset.ne_of_mem_erase hc]
    have hsq_q : ∑ c : Fin N, ‖(Pi.single q (1 : ℂ) : Fin N → ℂ) c‖ ^ 2 = 1 := by
      simp [Pi.single_apply, apply_ite norm]
    have hsq_u : ∑ c : Fin N, ‖u_off c‖ ^ 2 = ∑ c ∈ Finset.univ.erase p, ‖U.1 c p‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
      simp only [u_off, ite_true, norm_zero, sq, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun c hc ↦ by simp [Finset.ne_of_mem_erase hc]
    rw [hlhs, hsq_q, Real.sqrt_one, mul_one, hsq_u] at h1
    have hrt : Real.sqrt (∑ c ∈ Finset.univ.erase p, ‖U.1 c p‖ ^ 2) ≤ 8 * ε / (7 * (a * r)) :=
      (Real.sqrt_le_sqrt (hoff p)).trans_eq (Real.sqrt_sq (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_left hrt (norm_nonneg _))
  -- Exact decomposition of `U q p - (b/a) H q p U p p / (x p - x q)` for `q ≠ p`.
  have hU_sub_id : ∀ {p q : Fin N}, q ≠ p →
      U.1 q p - ((b / a : ℝ) : ℂ) * H q p * U.1 p p / ((x p - x q : ℝ) : ℂ) =
        ((b : ℝ) : ℂ) * H q p * U.1 p p *
          (((a * x p - y p : ℝ) : ℂ) /
            (((y p - a * x q : ℝ) : ℂ) * ((a * (x p - x q) : ℝ) : ℂ))) +
        ((b : ℝ) : ℂ) * (∑ c ∈ Finset.univ.erase p, H q c * U.1 c p) /
          ((y p - a * x q : ℝ) : ℂ) := by
    intro p q hqp
    have hxpq_ne : x p - x q ≠ 0 := by
      have := hgap_abs hqp; intro h0; rw [h0, abs_zero] at this; linarith only [hr, this]
    have hypq_ne : y p - a * x q ≠ 0 := by
      have := hdenom_r hqp; intro h0; rw [h0, abs_zero] at this; linarith only [har_pos, this]
    have hcoord := heig_coord p q
    have hmv : (H *ᵥ fun c ↦ U.1 c p) q =
        H q p * U.1 p p + ∑ c ∈ Finset.univ.erase p, H q c * U.1 c p := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    rw [hmv] at hcoord
    have hne1 : ((y p - a * x q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hypq_ne
    have hne2 : ((x p - x q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpq_ne
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hUq : U.1 q p = ((b : ℝ) : ℂ) * H q p * U.1 p p / ((y p - a * x q : ℝ) : ℂ) +
        ((b : ℝ) : ℂ) * (∑ c ∈ Finset.univ.erase p, H q c * U.1 c p) /
          ((y p - a * x q : ℝ) : ℂ) := by
      apply mul_left_cancel₀ hne1
      rw [hcoord]; field_simp [hne1]
    rw [hUq]; push_cast at hne1 hne2 ⊢; field_simp [hne1, hne2, ha_ne]; ring
  have hU_approx : ∀ {p q : Fin N}, q ≠ p →
      ‖U.1 q p - ((b / a : ℝ) : ℂ) * H q p * U.1 p p / ((x p - x q : ℝ) : ℂ)‖ ≤
        4 * ε ^ 2 / (a * r) ^ 2 := by
    intro p q hqp
    rw [hU_sub_id hqp]
    have hterm1 : ‖((b : ℝ) : ℂ) * H q p * U.1 p p *
          (((a * x p - y p : ℝ) : ℂ) /
            (((y p - a * x q : ℝ) : ℂ) * ((a * (x p - x q) : ℝ) : ℂ)))‖ ≤
        (8 / 7 : ℝ) * ε ^ 2 / (a * r) ^ 2 := by
      simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb,
        abs_of_pos ha]
      have hUpp : ‖U.1 p p‖ ≤ 1 := by nlinarith [(hdiag_sq p).2, norm_nonneg (U.1 p p)]
      have hnum : b * ‖H q p‖ * ‖U.1 p p‖ * |a * x p - y p| ≤ ε ^ 2 := by
        have h1 : b * ‖H q p‖ ≤ ε := mul_le_mul_of_nonneg_left (hH_entry q p) hb
        have h2 : |a * x p - y p| ≤ ε := by rw [abs_sub_comm]; exact hweyl p
        calc b * ‖H q p‖ * ‖U.1 p p‖ * |a * x p - y p|
            ≤ ε * 1 * ε := mul_le_mul (mul_le_mul h1 hUpp (norm_nonneg _) hε_nn) h2 (abs_nonneg _)
              (by positivity)
          _ = ε ^ 2 := by ring
      have hden : (7 / 8 : ℝ) * (a * r) ^ 2 ≤ |y p - a * x q| * (a * |x p - x q|) := by
        calc (7 / 8 : ℝ) * (a * r) ^ 2 = ((7 / 8 : ℝ) * (a * r)) * (a * r) := by ring
          _ ≤ |y p - a * x q| * (a * |x p - x q|) :=
              mul_le_mul (hdenom_r hqp) (mul_le_mul_of_nonneg_left (hgap_abs hqp) ha.le)
                har_pos.le (abs_nonneg _)
      calc b * ‖H q p‖ * ‖U.1 p p‖ * (|a * x p - y p| / (|y p - a * x q| * (a * |x p - x q|)))
          = (b * ‖H q p‖ * ‖U.1 p p‖ * |a * x p - y p|) /
              (|y p - a * x q| * (a * |x p - x q|)) := by ring
        _ ≤ ε ^ 2 / ((7 / 8 : ℝ) * (a * r) ^ 2) :=
            div_le_div₀ (sq_nonneg _) hnum (by positivity) hden
        _ = (8 / 7 : ℝ) * ε ^ 2 / (a * r) ^ 2 := by field_simp [har_pos.ne']
    have hterm2 : ‖((b : ℝ) : ℂ) * (∑ c ∈ Finset.univ.erase p, H q c * U.1 c p) /
          ((y p - a * x q : ℝ) : ℂ)‖ ≤ (64 / 49 : ℝ) * ε ^ 2 / (a * r) ^ 2 := by
      simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
      have hnum : b * ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ ≤
          ε * (8 * ε / (7 * (a * r))) := by
        calc b * ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖
            ≤ b * (‖H‖ * (8 * ε / (7 * (a * r)))) := mul_le_mul_of_nonneg_left (hH_off p q) hb
          _ = ε * (8 * ε / (7 * (a * r))) := by dsimp only [ε]; ring
      calc b * ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ / |y p - a * x q|
          ≤ (ε * (8 * ε / (7 * (a * r)))) / ((7 / 8 : ℝ) * (a * r)) :=
            div_le_div₀ (by positivity) hnum (by positivity) (hdenom_r hqp)
        _ = (64 / 49 : ℝ) * ε ^ 2 / (a * r) ^ 2 := by field_simp [har_pos.ne']; ring
    calc ‖((b : ℝ) : ℂ) * H q p * U.1 p p *
            (((a * x p - y p : ℝ) : ℂ) /
              (((y p - a * x q : ℝ) : ℂ) * ((a * (x p - x q) : ℝ) : ℂ))) +
          ((b : ℝ) : ℂ) * (∑ c ∈ Finset.univ.erase p, H q c * U.1 c p) /
            ((y p - a * x q : ℝ) : ℂ)‖
        ≤ ‖((b : ℝ) : ℂ) * H q p * U.1 p p *
            (((a * x p - y p : ℝ) : ℂ) /
              (((y p - a * x q : ℝ) : ℂ) * ((a * (x p - x q) : ℝ) : ℂ)))‖ +
          ‖((b : ℝ) : ℂ) * (∑ c ∈ Finset.univ.erase p, H q c * U.1 c p) /
            ((y p - a * x q : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (8 / 7 : ℝ) * ε ^ 2 / (a * r) ^ 2 + (64 / 49 : ℝ) * ε ^ 2 / (a * r) ^ 2 :=
          add_le_add hterm1 hterm2
      _ = (120 / 49 : ℝ) * ε ^ 2 / (a * r) ^ 2 := by ring
      _ ≤ 4 * ε ^ 2 / (a * r) ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ε]) (sq_nonneg _)
  constructor
  · intro p q hqp
    set z₀ : ℂ := ((b / a : ℝ) : ℂ) * H q p * U.1 p p / ((x p - x q : ℝ) : ℂ)
    have hz₀_le : ‖z₀‖ ≤ ε / (a * r) := by
      simp only [z₀, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hb, abs_of_pos ha]
      have hUpp : ‖U.1 p p‖ ≤ 1 := by nlinarith [(hdiag_sq p).2, norm_nonneg (U.1 p p)]
      calc (b / a) * ‖H q p‖ * ‖U.1 p p‖ / |x p - x q|
          = (b * ‖H q p‖ * ‖U.1 p p‖) / (a * |x p - x q|) := by field_simp [ha.ne']
        _ ≤ (ε * 1) / (a * r) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul_of_nonneg_left (hH_entry q p) hb) hUpp
                (norm_nonneg _) hε_nn) har_pos (mul_le_mul_of_nonneg_left (hgap_abs hqp) ha.le)
        _ = ε / (a * r) := by rw [mul_one]
    have hU_le : ‖U.1 q p‖ ≤ 2 * ε / (a * r) := by
      have h1 : ‖U.1 q p‖ ≤ ‖z₀‖ + ‖U.1 q p - z₀‖ := by
        simpa [add_sub_cancel] using norm_add_le z₀ (U.1 q p - z₀)
      have h2 : 4 * ε ^ 2 / (a * r) ^ 2 ≤ ε / (a * r) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos har_pos) har_pos]
        have h4 : 4 * ε ^ 2 ≤ ε * (a * r) := by nlinarith [hsmall, hε_nn, har_pos]
        nlinarith [h4, har_pos]
      have hsum : ε / (a * r) + ε / (a * r) = 2 * ε / (a * r) := by ring
      linarith only [h1, hz₀_le, hU_approx hqp, h2, hsum]
    have hdiff_sq1 : |‖U.1 q p‖ ^ 2 - ‖z₀‖ ^ 2| ≤ 12 * ε ^ 3 / (a * r) ^ 3 := by
      rw [show ‖U.1 q p‖ ^ 2 - ‖z₀‖ ^ 2 = (‖U.1 q p‖ - ‖z₀‖) * (‖U.1 q p‖ + ‖z₀‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hsum : 2 * ε / (a * r) + ε / (a * r) = 3 * ε / (a * r) := by ring
      calc |‖U.1 q p‖ - ‖z₀‖| * (‖U.1 q p‖ + ‖z₀‖)
          ≤ ‖U.1 q p - z₀‖ * (‖U.1 q p‖ + ‖z₀‖) :=
            mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
        _ ≤ (4 * ε ^ 2 / (a * r) ^ 2) * (3 * ε / (a * r)) :=
            mul_le_mul (hU_approx hqp) (by linarith only [hU_le, hz₀_le, hsum]) (by positivity)
              (by positivity)
        _ = 12 * ε ^ 3 / (a * r) ^ 3 := by ring
    have hz₀_sq : ‖z₀‖ ^ 2 = ((b / a) ^ 2 * ‖H q p‖ ^ 2 / (x p - x q) ^ 2) * ‖U.1 p p‖ ^ 2 := by
      simp only [z₀, norm_div, norm_mul, mul_pow, div_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]; ring
    have hdiff_sq2 : |‖z₀‖ ^ 2 - (b / a) ^ 2 * ‖H q p‖ ^ 2 / (x p - x q) ^ 2| ≤
        2 * ε ^ 4 / (a * r) ^ 4 := by
      rw [hz₀_sq, show ((b / a) ^ 2 * ‖H q p‖ ^ 2 / (x p - x q) ^ 2) * ‖U.1 p p‖ ^ 2 -
          (b / a) ^ 2 * ‖H q p‖ ^ 2 / (x p - x q) ^ 2 =
          ((b / a) ^ 2 * ‖H q p‖ ^ 2 / (x p - x q) ^ 2) * (‖U.1 p p‖ ^ 2 - 1) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
      have h1 : (b / a) ^ 2 * ‖H q p‖ ^ 2 / (x p - x q) ^ 2 ≤ ε ^ 2 / (a * r) ^ 2 := by
        rw [show (b / a) ^ 2 * ‖H q p‖ ^ 2 / (x p - x q) ^ 2 =
            (b * ‖H q p‖) ^ 2 / (a * |x p - x q|) ^ 2 by
          rw [mul_pow, mul_pow, sq_abs]; field_simp [ha.ne']]
        exact div_le_div₀ (sq_nonneg _)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hH_entry q p) hb) 2)
          (sq_pos_of_pos har_pos)
          (pow_le_pow_left₀ har_pos.le (mul_le_mul_of_nonneg_left (hgap_abs hqp) ha.le) 2)
      have h2 : |‖U.1 p p‖ ^ 2 - 1| ≤ 2 * ε ^ 2 / (a * r) ^ 2 := by
        rw [abs_le]
        have hsq := hdiag_sq p
        have h64 : (8 * ε / (7 * (a * r))) ^ 2 ≤ 2 * ε ^ 2 / (a * r) ^ 2 := by
          rw [show (8 * ε / (7 * (a * r))) ^ 2 = (64 / 49 : ℝ) * ε ^ 2 / (a * r) ^ 2 by
            field_simp [har_pos.ne']; ring]
          exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ε]) (sq_nonneg _)
        exact ⟨by linarith only [hsq.1, h64],
          by linarith only [hsq.2, show (0 : ℝ) ≤ 2 * ε ^ 2 / (a * r) ^ 2 by positivity]⟩
      calc ((b / a) ^ 2 * ‖H q p‖ ^ 2 / (x p - x q) ^ 2) * |‖U.1 p p‖ ^ 2 - 1|
          ≤ (ε ^ 2 / (a * r) ^ 2) * (2 * ε ^ 2 / (a * r) ^ 2) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 2 * ε ^ 4 / (a * r) ^ 4 := by ring
    have h4_le_3 : 2 * ε ^ 4 / (a * r) ^ 4 ≤ ε ^ 3 / (a * r) ^ 3 := by
      rw [show 2 * ε ^ 4 / (a * r) ^ 4 = (2 * ε / (a * r)) * (ε ^ 3 / (a * r) ^ 3) by ring]
      have hle1 : 2 * ε / (a * r) ≤ 1 := by rw [div_le_one har_pos]; linarith only [hsmall, har_pos]
      nlinarith [show (0 : ℝ) ≤ ε ^ 3 / (a * r) ^ 3 by positivity]
    calc |‖U.1 q p‖ ^ 2 - (b / a) ^ 2 * ‖H q p‖ ^ 2 / (x p - x q) ^ 2|
        ≤ |‖U.1 q p‖ ^ 2 - ‖z₀‖ ^ 2| +
            |‖z₀‖ ^ 2 - (b / a) ^ 2 * ‖H q p‖ ^ 2 / (x p - x q) ^ 2| := abs_sub_le _ _ _
      _ ≤ 12 * ε ^ 3 / (a * r) ^ 3 + ε ^ 3 / (a * r) ^ 3 :=
          add_le_add hdiff_sq1 (hdiff_sq2.trans h4_le_3)
      _ = 13 * (ε ^ 3 / (a * r) ^ 3) := by ring
      _ ≤ 128 * (ε ^ 3 / (a * r) ^ 3) := by
          have : 0 ≤ ε ^ 3 / (a * r) ^ 3 := by positivity
          linarith only [this]
      _ = 128 * ε ^ 3 / (a * r) ^ 3 := by ring
  · intro p
    have hcoord := heig_coord p p
    have hmv : (H *ᵥ fun c ↦ U.1 c p) p =
        H p p * U.1 p p + ∑ q ∈ Finset.univ.erase p, H p q * U.1 q p := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    rw [hmv] at hcoord
    let main_q : Fin N → ℂ := fun q ↦
      if q = p then 0 else ((b / a : ℝ) : ℂ) * H q p * U.1 p p / ((x p - x q : ℝ) : ℂ)
    let rem_q : Fin N → ℂ := fun q ↦ if q = p then 0 else U.1 q p - main_q q
    have hsum_split : ∑ q ∈ Finset.univ.erase p, H p q * U.1 q p =
        ((b / a : ℝ) : ℂ) * U.1 p p *
          (∑ q ∈ Finset.univ.erase p, (((‖H p q‖ ^ 2 / (x p - x q) : ℝ) : ℂ))) +
        ∑ q ∈ Finset.univ.erase p, H p q * rem_q q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqp : q ≠ p := Finset.ne_of_mem_erase hq
      have hstar : H q p = (starRingEnd ℂ) (H p q) := (hH.apply q p).symm
      have hmul_conj : H p q * H q p = ((‖H p q‖ : ℂ) ^ 2) := by
        rw [hstar, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp only [rem_q, main_q, hqp, ite_false]
      push_cast
      calc H p q * U.1 q p
          = H p q * (((b : ℂ) / (a : ℂ)) * H q p * U.1 p p / ((x p : ℂ) - (x q : ℂ))) +
              H p q * (U.1 q p - ((b : ℂ) / (a : ℂ)) * H q p * U.1 p p /
                ((x p : ℂ) - (x q : ℂ))) := by ring
        _ = ((b : ℂ) / (a : ℂ)) * U.1 p p *
              (((‖H p q‖ : ℂ) ^ 2) / ((x p : ℂ) - (x q : ℂ))) +
              H p q * (U.1 q p - ((b : ℂ) / (a : ℂ)) * H q p * U.1 p p /
                ((x p : ℂ) - (x q : ℂ))) := by rw [← hmul_conj]; ring
    have hHpp_real : H p p = ((H p p).re : ℂ) := by
      have him : (H p p).im = 0 := by
        have h1 := congrArg Complex.im (hH.apply p p)
        simp only [Complex.star_def, Complex.conj_im] at h1; linarith
      exact Complex.ext rfl (by simp [him])
    have heq_p : (((y p - a * x p - b * (H p p).re -
          (b ^ 2 / a) * ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (x p - x q) : ℝ) : ℂ)) * U.1 p p =
        ((b : ℝ) : ℂ) * ∑ q ∈ Finset.univ.erase p, H p q * rem_q q := by
      rw [hsum_split, hHpp_real] at hcoord
      push_cast at hcoord ⊢; linear_combination hcoord
    have hrem_l2 : ∑ q : Fin N, ‖rem_q q‖ ^ 2 ≤ (4 * ε ^ 2 / (a * r) ^ 2) ^ 2 := by
      have hsplit_rem : ∀ q : Fin N, ‖rem_q q‖ ^ 2 ≤
          2 * ((b * ‖H q p‖ * ‖U.1 p p‖ * |a * x p - y p|) / ((7 / 8 : ℝ) * (a * r) ^ 2)) ^ 2 +
          2 * (b * ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ / ((7 / 8 : ℝ) * (a * r))) ^ 2 := by
        intro q
        by_cases hqp : q = p
        · subst hqp; simp only [rem_q, ite_true, norm_zero, sq, mul_zero]; positivity
        · simp only [rem_q, main_q, hqp, ite_false]
          rw [hU_sub_id hqp]
          have h1 : ‖((b : ℝ) : ℂ) * H q p * U.1 p p *
                (((a * x p - y p : ℝ) : ℂ) /
                  (((y p - a * x q : ℝ) : ℂ) * ((a * (x p - x q) : ℝ) : ℂ)))‖ ≤
              (b * ‖H q p‖ * ‖U.1 p p‖ * |a * x p - y p|) / ((7 / 8 : ℝ) * (a * r) ^ 2) := by
            simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb,
              abs_of_pos ha]
            have hden : (7 / 8 : ℝ) * (a * r) ^ 2 ≤ |y p - a * x q| * (a * |x p - x q|) := by
              calc (7 / 8 : ℝ) * (a * r) ^ 2 = ((7 / 8 : ℝ) * (a * r)) * (a * r) := by ring
                _ ≤ |y p - a * x q| * (a * |x p - x q|) :=
                    mul_le_mul (hdenom_r hqp)
                      (mul_le_mul_of_nonneg_left (hgap_abs hqp) ha.le) har_pos.le (abs_nonneg _)
            rw [show b * ‖H q p‖ * ‖U.1 p p‖ * (|a * x p - y p| /
                  (|y p - a * x q| * (a * |x p - x q|))) =
                (b * ‖H q p‖ * ‖U.1 p p‖ * |a * x p - y p|) /
                  (|y p - a * x q| * (a * |x p - x q|)) by ring]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          have h2 : ‖((b : ℝ) : ℂ) * (∑ c ∈ Finset.univ.erase p, H q c * U.1 c p) /
                ((y p - a * x q : ℝ) : ℂ)‖ ≤
              b * ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ / ((7 / 8 : ℝ) * (a * r)) := by
            simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (hdenom_r hqp)
          have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg ((b * ‖H q p‖ * ‖U.1 p p‖ * |a * x p - y p|) /
              ((7 / 8 : ℝ) * (a * r) ^ 2) -
            b * ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ / ((7 / 8 : ℝ) * (a * r)))]
      have hcolH : ∑ q : Fin N, ‖H q p‖ ^ 2 ≤ ‖H‖ ^ 2 := by
        have hmv := opNorm_mulVec_sq_le H (Pi.single p (1 : ℂ))
        have hsq1 : ∑ d : Fin N, ‖(Pi.single p (1 : ℂ) : Fin N → ℂ) d‖ ^ 2 = 1 := by
          simp [Pi.single_apply, apply_ite norm]
        rw [hsq1, mul_one] at hmv
        refine le_trans (le_of_eq ?_) hmv
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        congr 1; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hHu_off : ∑ q : Fin N, ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ ^ 2 ≤
          ‖H‖ ^ 2 * (8 * ε / (7 * (a * r))) ^ 2 := by
        let u_off : Fin N → ℂ := fun c ↦ if c = p then 0 else U.1 c p
        have hmv := opNorm_mulVec_sq_le H u_off
        have hsq_u : ∑ c : Fin N, ‖u_off c‖ ^ 2 = ∑ c ∈ Finset.univ.erase p, ‖U.1 c p‖ ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
          simp only [u_off, ite_true, norm_zero, sq, mul_zero, zero_add]
          exact Finset.sum_congr rfl fun c hc ↦ by simp [Finset.ne_of_mem_erase hc]
        have hlhs : ∑ q : Fin N, ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ ^ 2 =
            ∑ q : Fin N, ‖(H *ᵥ u_off) q‖ ^ 2 := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          congr 2; simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
          simp only [u_off, ite_true, mul_zero, zero_add]
          exact Finset.sum_congr rfl fun c hc ↦ by simp [Finset.ne_of_mem_erase hc]
        rw [hlhs]
        exact hmv.trans (by rw [hsq_u]; exact mul_le_mul_of_nonneg_left (hoff p) (sq_nonneg _))
      have hUpp1 : ‖U.1 p p‖ ^ 2 ≤ 1 := (hdiag_sq p).2
      have hwy : |a * x p - y p| ^ 2 ≤ ε ^ 2 := by
        rw [abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) (hweyl p) 2
      have hs1 : ∑ q : Fin N,
          2 * ((b * ‖H q p‖ * ‖U.1 p p‖ * |a * x p - y p|) / ((7 / 8 : ℝ) * (a * r) ^ 2)) ^ 2 ≤
          2 * (64 / 49 : ℝ) * ε ^ 4 / (a * r) ^ 4 := by
        have hrew : ∀ q, 2 * ((b * ‖H q p‖ * ‖U.1 p p‖ * |a * x p - y p|) /
              ((7 / 8 : ℝ) * (a * r) ^ 2)) ^ 2 =
            (2 * (64 / 49 : ℝ) * b ^ 2 * ‖U.1 p p‖ ^ 2 * |a * x p - y p| ^ 2 / (a * r) ^ 4) *
              ‖H q p‖ ^ 2 := fun q ↦ by field_simp [har_pos.ne']; ring
        simp_rw [hrew, ← Finset.mul_sum]
        calc (2 * (64 / 49 : ℝ) * b ^ 2 * ‖U.1 p p‖ ^ 2 * |a * x p - y p| ^ 2 / (a * r) ^ 4) *
              ∑ q : Fin N, ‖H q p‖ ^ 2
            ≤ (2 * (64 / 49 : ℝ) * b ^ 2 * 1 * ε ^ 2 / (a * r) ^ 4) * ‖H‖ ^ 2 := by
              refine mul_le_mul (div_le_div_of_nonneg_right ?_ (by positivity)) hcolH
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
              have hprod : ‖U.1 p p‖ ^ 2 * |a * x p - y p| ^ 2 ≤ 1 * ε ^ 2 :=
                mul_le_mul hUpp1 hwy (sq_nonneg _) zero_le_one
              nlinarith [sq_nonneg b]
          _ = 2 * (64 / 49 : ℝ) * ε ^ 4 / (a * r) ^ 4 := by dsimp only [ε]; ring
      have hs2 : ∑ q : Fin N,
          2 * (b * ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ / ((7 / 8 : ℝ) * (a * r))) ^ 2 ≤
          2 * (64 / 49 : ℝ) ^ 2 * ε ^ 4 / (a * r) ^ 4 := by
        have hrew : ∀ q, 2 * (b * ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ /
              ((7 / 8 : ℝ) * (a * r))) ^ 2 =
            (2 * (64 / 49 : ℝ) * b ^ 2 / (a * r) ^ 2) *
              ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ ^ 2 := fun q ↦ by
          field_simp [har_pos.ne']; ring
        simp_rw [hrew, ← Finset.mul_sum]
        calc (2 * (64 / 49 : ℝ) * b ^ 2 / (a * r) ^ 2) *
              ∑ q : Fin N, ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ ^ 2
            ≤ (2 * (64 / 49 : ℝ) * b ^ 2 / (a * r) ^ 2) *
              (‖H‖ ^ 2 * (8 * ε / (7 * (a * r))) ^ 2) :=
              mul_le_mul_of_nonneg_left hHu_off (by positivity)
          _ = 2 * (64 / 49 : ℝ) ^ 2 * ε ^ 4 / (a * r) ^ 4 := by
              dsimp only [ε]; field_simp [har_pos.ne']; ring
      calc ∑ q : Fin N, ‖rem_q q‖ ^ 2
          ≤ ∑ q : Fin N, (2 * ((b * ‖H q p‖ * ‖U.1 p p‖ * |a * x p - y p|) /
                ((7 / 8 : ℝ) * (a * r) ^ 2)) ^ 2 +
              2 * (b * ‖∑ c ∈ Finset.univ.erase p, H q c * U.1 c p‖ /
                ((7 / 8 : ℝ) * (a * r))) ^ 2) := Finset.sum_le_sum fun q _ ↦ hsplit_rem q
        _ = _ := Finset.sum_add_distrib
        _ ≤ 2 * (64 / 49 : ℝ) * ε ^ 4 / (a * r) ^ 4 +
            2 * (64 / 49 : ℝ) ^ 2 * ε ^ 4 / (a * r) ^ 4 := add_le_add hs1 hs2
        _ = (2 * (64 / 49 : ℝ) + 2 * (64 / 49 : ℝ) ^ 2) * (ε ^ 4 / (a * r) ^ 4) := by ring
        _ ≤ 16 * (ε ^ 4 / (a * r) ^ 4) := by
            have hnn : 0 ≤ ε ^ 4 / (a * r) ^ 4 := by positivity
            linarith only [hnn]
        _ = (4 * ε ^ 2 / (a * r) ^ 2) ^ 2 := by ring
    have hrem_bd : ‖((b : ℝ) : ℂ) * ∑ q ∈ Finset.univ.erase p, H p q * rem_q q‖ ≤
        4 * ε ^ 3 / (a * r) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
      have h1 := norm_inner_mulVec_le H (Pi.single p (1 : ℂ)) rem_q
      have hlhs : ∑ d : Fin N, star ((Pi.single p (1 : ℂ) : Fin N → ℂ) d) * (H *ᵥ rem_q) d =
          ∑ q ∈ Finset.univ.erase p, H p q * rem_q q := by
        simp only [Pi.single_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
        simp only [rem_q, ite_true, mul_zero, zero_add]
      have hsq_p : ∑ c : Fin N, ‖(Pi.single p (1 : ℂ) : Fin N → ℂ) c‖ ^ 2 = 1 := by
        simp [Pi.single_apply, apply_ite norm]
      rw [hlhs, hsq_p, Real.sqrt_one, mul_one] at h1
      have hrt : Real.sqrt (∑ c : Fin N, ‖rem_q c‖ ^ 2) ≤ 4 * ε ^ 2 / (a * r) ^ 2 :=
        (Real.sqrt_le_sqrt hrem_l2).trans_eq (Real.sqrt_sq (by positivity))
      calc b * ‖∑ q ∈ Finset.univ.erase p, H p q * rem_q q‖
          ≤ b * (‖H‖ * (4 * ε ^ 2 / (a * r) ^ 2)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hrt (norm_nonneg _))) hb
        _ = 4 * ε ^ 3 / (a * r) ^ 2 := by dsimp only [ε]; ring
    have hUpp_ge : 1 / 2 ≤ ‖U.1 p p‖ := by
      have hrat : 8 * ε / (7 * (a * r)) ≤ 1 / 7 := by
        rw [div_le_iff₀ (by positivity)]; linarith only [hsmall, har_pos]
      have hrat_nn : 0 ≤ 8 * ε / (7 * (a * r)) := by positivity
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖U.1 p p‖ ^ 2 := by
        nlinarith [(hdiag_sq p).1, hrat, hrat_nn]
      nlinarith [norm_nonneg (U.1 p p)]
    have hnorm_eq := congrArg norm heq_p
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
    have hrem_bd' : |b| * ‖∑ q ∈ Finset.univ.erase p, H p q * rem_q q‖ ≤
        4 * ε ^ 3 / (a * r) ^ 2 := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hrem_bd
    have hmul_le : |y p - a * x p - b * (H p p).re -
          (b ^ 2 / a) * ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (x p - x q)| * ‖U.1 p p‖ ≤
        4 * ε ^ 3 / (a * r) ^ 2 := hnorm_eq ▸ hrem_bd'
    calc |y p - a * x p - b * (H p p).re -
            (b ^ 2 / a) * ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (x p - x q)|
        ≤ (4 * ε ^ 3 / (a * r) ^ 2) / ‖U.1 p p‖ :=
          (le_div_iff₀ (by linarith only [hUpp_ge])).mpr hmul_le
      _ ≤ (4 * ε ^ 3 / (a * r) ^ 2) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hUpp_ge
      _ ≤ 64 * ε ^ 3 / (a * r) ^ 2 := by
          rw [show 4 * ε ^ 3 / (a * r) ^ 2 / (1 / 2) = 8 * ε ^ 3 / (a * r) ^ 2 by ring]
          exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hε_nn 3]) (sq_nonneg _)

/-- **Spectral-projection bound from resolvent imaginary part**: if `A = U diagReal (eigAsc A) Uᴴ`,
`η > 0`, and `|eigAsc A a - E| ≤ η`, then `‖U b a‖^2 ≤ 2 * η * ((A - (E + i η) • 1)⁻¹ b b).im`. -/
theorem eigenvector_sq_le_two_mul_im_resolvent {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {U : Matrix.unitaryGroup (Fin N) ℂ} (hU : A = U.1 * diagReal (eigAsc A hA) * U.1ᴴ)
    {E η : ℝ} (hη : 0 < η) {a : Fin N} (ha : |eigAsc A hA a - E| ≤ η) (b : Fin N) :
    ‖U.1 b a‖ ^ 2 ≤ 2 * η * ((A - (⟨E, η⟩ : ℂ) • 1)⁻¹ b b).im := by
  let z : ℂ := ⟨E, η⟩
  have hz_im : 0 < z.im := hη
  have hUU : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hUU' : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  let Dinv : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal fun c : Fin N ↦ (((eigAsc A hA c : ℝ) : ℂ) - z)⁻¹
  have hAz : A - z • 1 = U.1 * Matrix.diagonal (fun c ↦ ((eigAsc A hA c : ℝ) : ℂ) - z) * U.1ᴴ := by
    conv_lhs => rw [hU]
    calc U.1 * diagReal (eigAsc A hA) * U.1ᴴ - z • (1 : Matrix (Fin N) (Fin N) ℂ)
        = U.1 * diagReal (eigAsc A hA) * U.1ᴴ - U.1 * (z • 1) * U.1ᴴ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      _ = U.1 * (diagReal (eigAsc A hA) - z • 1) * U.1ᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U.1 * Matrix.diagonal (fun c ↦ ((eigAsc A hA c : ℝ) : ℂ) - z) * U.1ᴴ := by
          congr 2; ext i j
          simp only [Matrix.sub_apply, diagReal_apply, Matrix.smul_apply, Matrix.one_apply,
            Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          split_ifs <;> simp
  have hmul_id : (A - z • 1) * (U.1 * Dinv * U.1ᴴ) = 1 := by
    rw [hAz]
    have hdiag_mul :
        Matrix.diagonal (fun c : Fin N ↦ ((eigAsc A hA c : ℝ) : ℂ) - z) * Dinv = 1 := by
      ext i j
      simp only [Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij
        have hne : ((eigAsc A hA i : ℝ) : ℂ) - z ≠ 0 := by
          intro h0; have him := congrArg Complex.im h0
          simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at him
          linarith only [him, hz_im]
        exact mul_inv_cancel₀ hne
      · rfl
    calc U.1 * Matrix.diagonal (fun c ↦ ((eigAsc A hA c : ℝ) : ℂ) - z) * U.1ᴴ *
            (U.1 * Dinv * U.1ᴴ)
        = U.1 * (Matrix.diagonal (fun c ↦ ((eigAsc A hA c : ℝ) : ℂ) - z) *
            ((U.1ᴴ * U.1) * Dinv)) * U.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U.1 * 1 * U.1ᴴ := by rw [hUU', Matrix.one_mul, hdiag_mul]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hinv_eq : (A - z • 1)⁻¹ = U.1 * Dinv * U.1ᴴ :=
    Matrix.inv_eq_right_inv hmul_id
  have hbb_im : ((A - z • 1)⁻¹ b b).im =
      ∑ c : Fin N, ‖U.1 b c‖ ^ 2 * (η / ((eigAsc A hA c - E) ^ 2 + η ^ 2)) := by
    rw [hinv_eq, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Dinv, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.conjTranspose_apply, Complex.im_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have him_inv : ((((eigAsc A hA c : ℝ) : ℂ) - z)⁻¹).im =
        η / ((eigAsc A hA c - E) ^ 2 + η ^ 2) := by
      rw [Complex.inv_im]
      simp only [z, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_sub, neg_neg, Complex.normSq_apply, neg_mul_neg]
      ring
    rw [show U.1 b c * (((eigAsc A hA c : ℝ) : ℂ) - z)⁻¹ * star (U.1 b c) =
        (U.1 b c * star (U.1 b c)) * (((eigAsc A hA c : ℝ) : ℂ) - z)⁻¹ by ring,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him_inv]
  rw [hbb_im]
  have hterm : ‖U.1 b a‖ ^ 2 * (η / ((eigAsc A hA a - E) ^ 2 + η ^ 2)) ≤
      ∑ c : Fin N, ‖U.1 b c‖ ^ 2 * (η / ((eigAsc A hA c - E) ^ 2 + η ^ 2)) :=
    Finset.single_le_sum
      (f := fun c ↦ ‖U.1 b c‖ ^ 2 * (η / ((eigAsc A hA c - E) ^ 2 + η ^ 2)))
      (fun c _ ↦ by positivity) (Finset.mem_univ a)
  have hden : (eigAsc A hA a - E) ^ 2 + η ^ 2 ≤ 2 * η ^ 2 := by
    have hsq : (eigAsc A hA a - E) ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    linarith only [hsq]
  have hge : ‖U.1 b a‖ ^ 2 / (2 * η) ≤ ‖U.1 b a‖ ^ 2 * (η / ((eigAsc A hA a - E) ^ 2 + η ^ 2)) := by
    have hfrac : 1 / (2 * η) ≤ η / ((eigAsc A hA a - E) ^ 2 + η ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hden, hη]
    calc ‖U.1 b a‖ ^ 2 / (2 * η) = ‖U.1 b a‖ ^ 2 * (1 / (2 * η)) := by ring
      _ ≤ ‖U.1 b a‖ ^ 2 * (η / ((eigAsc A hA a - E) ^ 2 + η ^ 2)) :=
          mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
  have hle : ‖U.1 b a‖ ^ 2 / (2 * η) ≤
      ∑ c : Fin N, ‖U.1 b c‖ ^ 2 * (η / ((eigAsc A hA c - E) ^ 2 + η ^ 2)) :=
    hge.trans hterm
  rwa [div_le_iff₀' (by positivity)] at hle

end SpectralPerturbation

/-! ### Section 2: Measurable spectral projections, Dyson step kernel, and local Lipschitz -/

section DysonStepKernel

/-- Explicit Lagrange interpolation matrix for the `a`-th eigenspace of a Hermitian matrix `A`.
Equals the rank-1 spectral projection `U * diag (Pi.single a 1) * Uᴴ` whenever `eigAsc A hA`
is strictly increasing and `A = U * diagReal (eigAsc A hA) * Uᴴ`. -/
noncomputable def eigProj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (a : Fin N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (((List.finRange N).erase a).map fun b ↦
    (((eigAsc A hA a - eigAsc A hA b)⁻¹ : ℝ) : ℂ) •
      (A - ((eigAsc A hA b : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod

private lemma list_prod_conj_diag {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (L : List (Fin N → ℂ)) :
    (L.map fun d ↦ U.1 * Matrix.diagonal d * U.1ᴴ).prod =
      U.1 * Matrix.diagonal (fun c ↦ (L.map fun d ↦ d c).prod) * U.1ᴴ := by
  have hUU : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hUU' : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.diagonal_one, Matrix.mul_one, hUU]
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    calc U.1 * Matrix.diagonal d * U.1ᴴ *
          (U.1 * Matrix.diagonal (fun c ↦ (ds.map fun f ↦ f c).prod) * U.1ᴴ)
        = U.1 * (Matrix.diagonal d * ((U.1ᴴ * U.1) *
            Matrix.diagonal (fun c ↦ (ds.map fun f ↦ f c).prod))) * U.1ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U.1 * (Matrix.diagonal d *
            Matrix.diagonal (fun c ↦ (ds.map fun f ↦ f c).prod)) * U.1ᴴ := by
          rw [hUU', Matrix.one_mul]
      _ = U.1 * Matrix.diagonal (fun c ↦ d c * (ds.map fun f ↦ f c).prod) * U.1ᴴ := by
          rw [Matrix.diagonal_mul_diagonal]

/-- On a Hermitian matrix with strictly increasing spectrum `A = U diagReal (eigAsc A hA) Uᴴ`,
`eigProj A hA a` equals the rank-1 orthogonal projection onto column `a` of `U`. -/
theorem eigProj_eq_rankOne {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {U : Matrix.unitaryGroup (Fin N) ℂ} (hU : A = U.1 * diagReal (eigAsc A hA) * U.1ᴴ)
    (hstrict : StrictMono (eigAsc A hA)) (a : Fin N) :
    eigProj A hA a = U.1 * Matrix.diagonal (fun c : Fin N ↦ if c = a then 1 else 0) * U.1ᴴ := by
  have hUU : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  let f : Fin N → Fin N → ℂ := fun b c ↦
    (((eigAsc A hA a - eigAsc A hA b)⁻¹ : ℝ) : ℂ) *
      (((eigAsc A hA c : ℝ) : ℂ) - ((eigAsc A hA b : ℝ) : ℂ))
  have hfac : ∀ b : Fin N,
      (((eigAsc A hA a - eigAsc A hA b)⁻¹ : ℝ) : ℂ) •
        (A - ((eigAsc A hA b : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      U.1 * Matrix.diagonal (f b) * U.1ᴴ := fun b ↦ by
    have hsub : A - ((eigAsc A hA b : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
        U.1 * Matrix.diagonal (fun c ↦ ((eigAsc A hA c : ℝ) : ℂ) -
          ((eigAsc A hA b : ℝ) : ℂ)) * U.1ᴴ := by
      conv_lhs => arg 1; rw [hU]
      calc U.1 * diagReal (eigAsc A hA) * U.1ᴴ - ((eigAsc A hA b : ℝ) : ℂ) • (1 : Matrix _ _ _)
          = U.1 * diagReal (eigAsc A hA) * U.1ᴴ -
              U.1 * (((eigAsc A hA b : ℝ) : ℂ) • (1 : Matrix _ _ _)) * U.1ᴴ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
        _ = U.1 * (diagReal (eigAsc A hA) - ((eigAsc A hA b : ℝ) : ℂ) • 1) * U.1ᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = U.1 * Matrix.diagonal (fun c ↦ ((eigAsc A hA c : ℝ) : ℂ) -
              ((eigAsc A hA b : ℝ) : ℂ)) * U.1ᴴ := by
            congr 2; ext i j
            simp only [Matrix.sub_apply, diagReal_apply, Matrix.smul_apply, Matrix.one_apply,
              Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
            split_ifs <;> simp
    rw [hsub, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    simp only [f, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  unfold eigProj
  have hmap : (((List.finRange N).erase a).map fun b ↦
      (((eigAsc A hA a - eigAsc A hA b)⁻¹ : ℝ) : ℂ) •
        (A - ((eigAsc A hA b : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) =
      (((List.finRange N).erase a).map f).map fun d ↦ U.1 * Matrix.diagonal d * U.1ᴴ := by
    rw [List.map_map]; exact List.map_congr_left fun b _ ↦ hfac b
  rw [hmap, list_prod_conj_diag]
  refine congrArg (fun M ↦ U.1 * M * U.1ᴴ) (congrArg Matrix.diagonal ?_)
  ext c
  rw [List.map_map]
  by_cases hca : c = a
  · subst hca
    simp only [ite_true]
    refine List.prod_eq_one fun z hz ↦ ?_
    rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩
    have hba : b ≠ c := ((List.Nodup.mem_erase_iff (List.nodup_finRange N)).mp hb).1
    have hne : eigAsc A hA c - eigAsc A hA b ≠ 0 :=
      sub_ne_zero.mpr (hstrict.injective.ne hba.symm)
    simp only [Function.comp_apply, f]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one]
  · simp only [hca, ite_false]
    refine List.prod_eq_zero (List.mem_map.mpr ⟨c, ?_, ?_⟩)
    · exact (List.Nodup.mem_erase_iff (List.nodup_finRange N)).mpr ⟨hca, List.mem_finRange c⟩
    · simp only [Function.comp_apply, f, sub_self, mul_zero]

/-- Diagonal real part of `eigProj A hA a` equals `‖U b a‖^2` on simple spectra. -/
theorem eigProj_diag_re_eq_norm_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {U : Matrix.unitaryGroup (Fin N) ℂ} (hU : A = U.1 * diagReal (eigAsc A hA) * U.1ᴴ)
    (hstrict : StrictMono (eigAsc A hA)) (a b : Fin N) :
    (eigProj A hA a b b).re = ‖U.1 b a‖ ^ 2 := by
  rw [eigProj_eq_rankOne hA hU hstrict a, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Measurability of `eigProj (f x) (hH x) a` for any measurable Hermitian-valued map `f`. -/
theorem measurable_eigProj {α : Type*} [MeasurableSpace α] {N : ℕ}
    {f : α → Matrix (Fin N) (Fin N) ℂ} (hf : Measurable f) (hH : ∀ x, (f x).IsHermitian)
    (a : Fin N) :
    Measurable (fun x ↦ eigProj (f x) (hH x) a) := by
  have heig : Measurable (fun x ↦ eigAsc (f x) (hH x)) := measurable_eigAsc_of_measurable hf hH
  have hmul : ∀ {g₁ g₂ : α → Matrix (Fin N) (Fin N) ℂ},
      Measurable g₁ → Measurable g₂ → Measurable (fun x ↦ g₁ x * g₂ x) := fun hg₁ hg₂ ↦
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hg₁)).mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg₂))
  have hlist : ∀ (L : List (Fin N)) (F : Fin N → α → Matrix (Fin N) (Fin N) ℂ),
      (∀ b ∈ L, Measurable (F b)) → Measurable (fun x ↦ (L.map fun b ↦ F b x).prod) := by
    intro L F hF
    induction L with
    | nil => simp only [List.map_nil, List.prod_nil]; exact measurable_const
    | cons b l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact hmul (hF b List.mem_cons_self) (ih fun c hc ↦ hF c (List.mem_cons_of_mem b hc))
  refine hlist ((List.finRange N).erase a) (fun b x ↦
    (((eigAsc (f x) (hH x) a - eigAsc (f x) (hH x) b)⁻¹ : ℝ) : ℂ) •
      (f x - ((eigAsc (f x) (hH x) b : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) fun b _ ↦ ?_
  have hea : Measurable (fun x ↦ eigAsc (f x) (hH x) a) := (measurable_pi_apply a).comp heig
  have heb : Measurable (fun x ↦ eigAsc (f x) (hH x) b) := (measurable_pi_apply b).comp heig
  have hc1 : Measurable (fun x ↦ (((eigAsc (f x) (hH x) a - eigAsc (f x) (hH x) b)⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((hea.sub heb).inv)
  have hc2 : Measurable (fun x ↦ ((eigAsc (f x) (hH x) b : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp heb
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  exact hc1.mul (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).sub
    (hc2.mul measurable_const))

/-- Measurable doubly stochastic single-step Dyson tangent kernel: for a Hermitian matrix `A`,
equals `(eigProj A hA a b b).re` (`= ‖U b a‖^2`) when `eigAsc A hA` is strictly increasing,
and the identity matrix `if b = a then 1 else 0` otherwise. -/
noncomputable def dysonStepKernel {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (a b : Fin N) : ℝ :=
  if StrictMono (eigAsc A hA) then (eigProj A hA a b b).re else if b = a then 1 else 0

/-- On simple spectra `A = U diagReal (eigAsc A hA) Uᴴ`, `dysonStepKernel A hA a b = ‖U b a‖^2`. -/
theorem dysonStepKernel_eq_norm_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {U : Matrix.unitaryGroup (Fin N) ℂ} (hU : A = U.1 * diagReal (eigAsc A hA) * U.1ᴴ)
    (hstrict : StrictMono (eigAsc A hA)) (a b : Fin N) :
    dysonStepKernel A hA a b = ‖U.1 b a‖ ^ 2 := by
  simp only [dysonStepKernel, hstrict, ite_true]
  exact eigProj_diag_re_eq_norm_sq hA hU hstrict a b

/-- Every entry of `dysonStepKernel` is nonnegative. -/
theorem dysonStepKernel_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (a b : Fin N) : 0 ≤ dysonStepKernel A hA a b := by
  by_cases hs : StrictMono (eigAsc A hA)
  · obtain ⟨U, hU⟩ := exists_unitary_eq_conj_diagReal_eigAsc hA
    rw [dysonStepKernel_eq_norm_sq hA hU hs]; positivity
  · simp only [dysonStepKernel, hs, ite_false]; split_ifs <;> norm_num

/-- Every row of `dysonStepKernel` sums to `1`. -/
@[simp]
theorem dysonStepKernel_sum_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (a : Fin N) : ∑ b : Fin N, dysonStepKernel A hA a b = 1 := by
  by_cases hs : StrictMono (eigAsc A hA)
  · obtain ⟨U, hU⟩ := exists_unitary_eq_conj_diagReal_eigAsc hA
    simp_rw [dysonStepKernel_eq_norm_sq hA hU hs]
    exact unitary_col_norm_sq U a
  · simp [dysonStepKernel, hs]

/-- Every column of `dysonStepKernel` sums to `1`. -/
@[simp]
theorem dysonStepKernel_sum_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (b : Fin N) : ∑ a : Fin N, dysonStepKernel A hA a b = 1 := by
  by_cases hs : StrictMono (eigAsc A hA)
  · obtain ⟨U, hU⟩ := exists_unitary_eq_conj_diagReal_eigAsc hA
    simp_rw [dysonStepKernel_eq_norm_sq hA hU hs]
    exact unitary_row_norm_sq U b
  · simp [dysonStepKernel, hs]

/-- Measurability of `dysonStepKernel (f x) (hH x) a b` for any measurable Hermitian map `f`. -/
theorem measurable_dysonStepKernel {α : Type*} [MeasurableSpace α] {N : ℕ}
    {f : α → Matrix (Fin N) (Fin N) ℂ} (hf : Measurable f) (hH : ∀ x, (f x).IsHermitian)
    (a b : Fin N) :
    Measurable (fun x ↦ dysonStepKernel (f x) (hH x) a b) := by
  have heig : Measurable (fun x ↦ eigAsc (f x) (hH x)) := measurable_eigAsc_of_measurable hf hH
  have hset : MeasurableSet {x : α | StrictMono (eigAsc (f x) (hH x))} := by
    have heq : {x : α | StrictMono (eigAsc (f x) (hH x))} =
        ⋂ p : Fin N, ⋂ q : Fin N, ⋂ (_ : p < q),
          {x : α | eigAsc (f x) (hH x) p < eigAsc (f x) (hH x) q} := by
      ext x; simp [StrictMono]
    rw [heq]
    refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun q ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt ((measurable_pi_apply p).comp heig) ((measurable_pi_apply q).comp heig)
  have hproj : Measurable (fun x ↦ (eigProj (f x) (hH x) a b b).re) :=
    Complex.continuous_re.measurable.comp
      ((measurable_pi_apply b).comp ((measurable_pi_apply b).comp (measurable_eigProj hf hH a)))
  exact Measurable.ite hset hproj measurable_const

/-- **Global Lipschitz bound from local Lipschitz bound on `[0, 1]`**: if `Φ : ℝ → ℝ` satisfies
that at every `α ∈ [0, 1]` there exists `η > 0` such that `|Φ β - Φ α| ≤ M * |β - α|` for all
`β ∈ [0, 1]` with `|β - α| ≤ η`, then `|Φ 1 - Φ 0| ≤ M`. -/
theorem abs_sub_le_of_local_lipschitz {Φ : ℝ → ℝ} {M : ℝ}
    (hloc : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∃ η > 0, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      |β - α| ≤ η → |Φ β - Φ α| ≤ M * |β - α|) :
    |Φ 1 - Φ 0| ≤ M := by
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | |Φ t - Φ 0| ≤ M * t}
  have h0S : (0 : ℝ) ∈ S := by simp [S]
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  let s : ℝ := sSup S
  have hs0 : 0 ≤ s := le_csSup hS_bdd h0S
  have hs1 : s ≤ 1 := csSup_le hS_ne fun t ht ↦ ht.1.2
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hs1⟩
  obtain ⟨η, hη, hη_lip⟩ := hloc s hs_mem
  have hs_in_S : s ∈ S := by
    by_cases hs_zero : s = 0
    · simpa only [hs_zero] using h0S
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      have hlt : s - η < s := by linarith only [hη]
      obtain ⟨t, htS, hts_lt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      have hts_le : t ≤ s := le_csSup hS_bdd htS
      have hdist : |t - s| ≤ η := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts_le)]; linarith only [hts_lt]
      have hlip := hη_lip t htS.1 hdist
      rw [abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts_le)] at hlip
      refine ⟨hs_mem, ?_⟩
      calc |Φ s - Φ 0| ≤ |Φ s - Φ t| + |Φ t - Φ 0| := abs_sub_le _ _ _
        _ = |Φ t - Φ s| + |Φ t - Φ 0| := by rw [abs_sub_comm]
        _ ≤ M * (s - t) + M * t := add_le_add hlip htS.2
        _ = M * s := by ring
  have hs_eq : s = 1 := by
    by_contra hne
    have hs_lt : s < 1 := lt_of_le_of_ne hs1 hne
    let t' : ℝ := min 1 (s + η)
    have ht'_gt : s < t' := lt_min hs_lt (by linarith only [hη])
    have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hs0 ht'_gt.le, min_le_left _ _⟩
    have hdist : |t' - s| ≤ η := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht'_gt.le)]
      have : t' ≤ s + η := min_le_right _ _
      linarith only [this]
    have hlip := hη_lip t' ht'_mem hdist
    rw [abs_of_nonneg (sub_nonneg.mpr ht'_gt.le)] at hlip
    have ht'_S : t' ∈ S := by
      refine ⟨ht'_mem, ?_⟩
      calc |Φ t' - Φ 0| ≤ |Φ t' - Φ s| + |Φ s - Φ 0| := abs_sub_le _ _ _
        _ ≤ M * (t' - s) + M * s := add_le_add hlip hs_in_S.2
        _ = M * t' := by ring
    exact not_lt_of_ge (le_csSup hS_bdd ht'_S) ht'_gt
  have h1S : (1 : ℝ) ∈ S := hs_eq ▸ hs_in_S
  simpa only [mul_one] using h1S.2

end DysonStepKernel

end ProbabilityTheory

end
