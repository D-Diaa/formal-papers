module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.OperatorScaling.ClassicalCapacity
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Extremal Eigenvalues, Spectral Operator Norm, and Kraus Conditioning Bounds

Spectral-norm and Loewner-order foundations for matrix and operator scaling on $M_n(\mathbb{C})$:
- Extremal eigenvalues `IsHermitian.minEigenvalue` ($l(X)$) and `IsHermitian.maxEigenvalue`
  ($u(X)$) of Hermitian matrices,
  their Loewner-order characterizations, exact spectral-norm identities in
  `Matrix.Norms.L2Operator` (`‖X‖ = u(X)` and `‖X⁻¹‖ = l(X)⁻¹` for positive definite $X$),
  entrywise vs spectral norm comparisons, trace-square perturbation bounds, and positive-definite
  determinant ratio bounds.
- Integer positive-definite eigenvalue conditioning bounds, operator spectral envelopes
  `HasKrausSpectralEnvelope`, integer Kraus conditioning theorems, and completely positive
  spectral Lipschitz and perturbation bounds.

## Main declarations

- `IsHermitian.minEigenvalue_eq_inf'`, `IsHermitian.maxEigenvalue_eq_sup'`,
  `posSemidef_sub_smul_one_iff_le_minEigenvalue`, `posSemidef_smul_one_sub_iff_maxEigenvalue_le`,
  `HasKrausSpectralEnvelope`, `krausConditioningAlphaGen`.
-/

@[expose] public section

open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

section SpectralNormAndEigenvalues

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `IsHermitian.minEigenvalue` agrees with the `Finset.inf'` of `hX.eigenvalues`. -/
theorem IsHermitian.minEigenvalue_eq_inf' [Nonempty n] {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    hX.minEigenvalue = Finset.univ.inf' Finset.univ_nonempty hX.eigenvalues :=
  le_antisymm
    (Finset.le_inf' Finset.univ_nonempty hX.eigenvalues fun i _ ↦ hX.minEigenvalue_le_eigenvalues i)
    (by obtain ⟨i, hi⟩ := hX.isLeast_range_eigenvalues_minEigenvalue.1
        exact hi ▸ Finset.inf'_le _ (Finset.mem_univ i))

/-- `IsHermitian.maxEigenvalue` agrees with the `Finset.sup'` of `hX.eigenvalues`. -/
theorem IsHermitian.maxEigenvalue_eq_sup' [Nonempty n] {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    hX.maxEigenvalue = Finset.univ.sup' Finset.univ_nonempty hX.eigenvalues :=
  le_antisymm
    (by obtain ⟨i, hi⟩ := hX.isGreatest_range_eigenvalues_maxEigenvalue.1
        exact hi ▸ Finset.le_sup' _ (Finset.mem_univ i))
    (Finset.sup'_le Finset.univ_nonempty hX.eigenvalues fun i _ ↦ hX.eigenvalues_le_maxEigenvalue i)

/-- The largest eigenvalue of a complex positive-definite matrix on a nonempty index type is
strictly positive. -/
theorem PosDef.hermitianMaxEigenvalue_pos [Nonempty n] {X : Matrix n n ℂ} (hX : X.PosDef) :
    0 < hX.isHermitian.maxEigenvalue :=
  hX.minEigenvalue_pos.trans_le hX.isHermitian.minEigenvalue_le_maxEigenvalue

private lemma spectral_decomp_herm {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    X = hX.eigenvectorUnitary.1 *
      diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) * (hX.eigenvectorUnitary.1)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc,
    Function.comp_def] using hX.spectral_theorem

omit [Fintype n] [DecidableEq n] in
private lemma posSemidef_real_smul [Finite n] {P : Matrix n n ℂ} (hP : P.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) :
    ((c : ℂ) • P).PosSemidef := by
  cases nonempty_fintype n
  classical
  let S : Matrix n n ℂ := (Real.sqrt c : ℂ) • 1
  have hS : Sᴴ * P * S = (c : ℂ) • P := by
    simp only [S, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  rw [← hS]
  exact hP.conjTranspose_mul_mul_same S

omit [Fintype n] in
private lemma posSemidef_diagonal_real_iff [Finite n] {d : n → ℝ} :
    (diagonal (fun i ↦ (d i : ℂ))).PosSemidef ↔ ∀ i, 0 ≤ d i := by
  cases nonempty_fintype n
  constructor
  · intro h i
    have hnn := (RCLike.nonneg_iff.mp (h.diag_nonneg (i := i))).1
    simpa [diagonal_apply_eq] using hnn
  · intro hd
    let S : Matrix n n ℂ := diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))
    have hSS : S * Sᴴ = diagonal (fun i ↦ (d i : ℂ)) := by
      ext i j
      simp only [S, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki]) (by simp)]
        simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : i = k
        · subst hik; simp [Ne.symm hij]
        · simp [hik]
    rw [← hSS]
    exact posSemidef_self_mul_conjTranspose S

/-- Loewner lower-bound characterization of `IsHermitian.minEigenvalue`:
`X - c • 1` is positive semidefinite
iff `c ≤ hX.minEigenvalue`. -/
theorem posSemidef_sub_smul_one_iff_le_minEigenvalue [Nonempty n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) {c : ℝ} :
    (X - (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef ↔ c ≤ hX.minEigenvalue := by
  set U : Matrix n n ℂ := hX.eigenvectorUnitary.1
  set μ := hX.eigenvalues
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hXeq : X = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := spectral_decomp_herm hX
  have hconj : Uᴴ * (X - (c : ℂ) • 1) * U = diagonal (fun i ↦ ((μ i - c : ℝ) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU'U,
      hXeq]
    have hmid : Uᴴ * (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) * U =
        diagonal (fun i ↦ (μ i : ℂ)) := by
      calc Uᴴ * (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun i ↦ (μ i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = diagonal (fun i ↦ (μ i : ℂ)) := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
    rw [hmid]
    ext i j; by_cases hij : i = j <;> simp [hij]
  constructor
  · intro hpsd
    have hd : (diagonal (fun i ↦ ((μ i - c : ℝ) : ℂ))).PosSemidef := by
      rw [← hconj]; exact hpsd.conjTranspose_mul_mul_same U
    have hall := posSemidef_diagonal_real_iff.mp hd
    rw [hX.minEigenvalue_eq_inf']
    exact Finset.le_inf' Finset.univ_nonempty μ fun i _ ↦ by linarith [hall i]
  · intro hc
    have hall : ∀ i, 0 ≤ μ i - c := fun i ↦ by
      linarith [hX.minEigenvalue_le_eigenvalues i]
    have hd := posSemidef_diagonal_real_iff.mpr hall
    have hback : X - (c : ℂ) • 1 = U * (diagonal (fun i ↦ ((μ i - c : ℝ) : ℂ))) * Uᴴ := by
      rw [← hconj]
      calc X - (c : ℂ) • 1
          = (U * Uᴴ) * (X - (c : ℂ) • 1) * (U * Uᴴ) := by
              rw [hUU', Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * (X - (c : ℂ) • 1) * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    generalize (U : Matrix n n ℂ) = W at hback
    have hpsd := hd.conjTranspose_mul_mul_same Wᴴ
    rw [conjTranspose_conjTranspose] at hpsd
    rwa [hback]

/-- Loewner upper-bound characterization of `IsHermitian.maxEigenvalue`:
`d • 1 - X` is positive semidefinite
iff `hX.maxEigenvalue ≤ d`. -/
theorem posSemidef_smul_one_sub_iff_maxEigenvalue_le [Nonempty n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) {d : ℝ} :
    ((d : ℂ) • (1 : Matrix n n ℂ) - X).PosSemidef ↔ hX.maxEigenvalue ≤ d := by
  set U : Matrix n n ℂ := hX.eigenvectorUnitary.1
  set μ := hX.eigenvalues
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hXeq : X = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := spectral_decomp_herm hX
  have hconj : Uᴴ * ((d : ℂ) • 1 - X) * U = diagonal (fun i ↦ ((d - μ i : ℝ) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU'U,
      hXeq]
    have hmid : Uᴴ * (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) * U =
        diagonal (fun i ↦ (μ i : ℂ)) := by
      calc Uᴴ * (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun i ↦ (μ i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = diagonal (fun i ↦ (μ i : ℂ)) := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
    rw [hmid]
    ext i j; by_cases hij : i = j <;> simp [hij]
  constructor
  · intro hpsd
    have hd : (diagonal (fun i ↦ ((d - μ i : ℝ) : ℂ))).PosSemidef := by
      rw [← hconj]; exact hpsd.conjTranspose_mul_mul_same U
    have hall := posSemidef_diagonal_real_iff.mp hd
    rw [hX.maxEigenvalue_eq_sup']
    exact Finset.sup'_le Finset.univ_nonempty μ fun i _ ↦ by linarith [hall i]
  · intro hd_le
    have hall : ∀ i, 0 ≤ d - μ i := fun i ↦ by
      linarith [hX.eigenvalues_le_maxEigenvalue i]
    have hd := posSemidef_diagonal_real_iff.mpr hall
    have hback : (d : ℂ) • 1 - X = U * (diagonal (fun i ↦ ((d - μ i : ℝ) : ℂ))) * Uᴴ := by
      rw [← hconj]
      calc (d : ℂ) • 1 - X
          = (U * Uᴴ) * ((d : ℂ) • 1 - X) * (U * Uᴴ) := by
              rw [hUU', Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * ((d : ℂ) • 1 - X) * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    generalize (U : Matrix n n ℂ) = W at hback
    have hpsd := hd.conjTranspose_mul_mul_same Wᴴ
    rw [conjTranspose_conjTranspose] at hpsd
    rwa [hback]

/-- A Hermitian matrix with strictly positive `IsHermitian.minEigenvalue` is positive definite. -/
theorem IsHermitian.posDef_of_minEigenvalue_pos [Nonempty n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) (hpos : 0 < hX.minEigenvalue) :
    X.PosDef :=
  hX.posDef_iff_eigenvalues_pos.mpr fun i ↦ hpos.trans_le (hX.minEigenvalue_le_eigenvalues i)


theorem l2_opNorm_one_le_spectral_norm : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  have hd : (1 : Matrix n n ℂ) = diagonal (fun _ : n ↦ (1 : ℂ)) := (diagonal_one).symm
  rw [hd, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

private lemma l2_opNorm_unitary_le_one {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hU]
    exact l2_opNorm_one_le_spectral_norm
  nlinarith [norm_nonneg U]

private lemma l2_opNorm_conj_unitary {U M : Matrix n n ℂ} (hU'U : Uᴴ * U = 1) :
    ‖U * M * Uᴴ‖ = ‖M‖ := by
  have h1 : ‖U‖ ≤ 1 := l2_opNorm_unitary_le_one hU'U
  have h2 : ‖Uᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact h1
  refine le_antisymm ?_ ?_
  · calc ‖U * M * Uᴴ‖ ≤ ‖U * M‖ * ‖Uᴴ‖ := l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖M‖) * ‖Uᴴ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖M‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
            (norm_nonneg _) (by positivity)
      _ = ‖M‖ := by ring
  · have hback : M = Uᴴ * (U * M * Uᴴ) * U := by
      calc M = (Uᴴ * U) * M * (Uᴴ * U) := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * M * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hback]
    calc ‖Uᴴ * (U * M * Uᴴ) * U‖ ≤ ‖Uᴴ * (U * M * Uᴴ)‖ * ‖U‖ := l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖U * M * Uᴴ‖) * ‖U‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖U * M * Uᴴ‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) h1
            (norm_nonneg _) (by positivity)
      _ = ‖U * M * Uᴴ‖ := by ring

/-- Spectral norm of a Hermitian matrix equals the maximum absolute value of its eigenvalues. -/
theorem IsHermitian.l2_opNorm_eq [Nonempty n] {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ‖X‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hX.eigenvalues i|) := by
  set U : Matrix n n ℂ := hX.eigenvectorUnitary.1
  set μ := hX.eigenvalues
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hXeq : X = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := spectral_decomp_herm hX
  conv_lhs => rw [hXeq]
  rw [l2_opNorm_conj_unitary hU'U, l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i ↦ ?_
    · obtain ⟨i₀⟩ := ‹Nonempty n›
      exact (abs_nonneg (μ i₀)).trans (Finset.le_sup' (fun k ↦ |μ k|) (Finset.mem_univ i₀))
    · rw [Complex.norm_real]
      exact Finset.le_sup' (fun k ↦ |μ k|) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty (fun k ↦ |μ k|) fun i _ ↦ ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact norm_le_pi_norm (fun k ↦ (μ k : ℂ)) i

/-- Spectral-norm bound characterization for Hermitian matrices via Loewner order. -/
theorem IsHermitian.l2_opNorm_le_iff_posSemidef [Nonempty n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) {β : ℝ} :
    ‖X‖ ≤ β ↔
      (X + (β : ℂ) • (1 : Matrix n n ℂ)).PosSemidef ∧
        ((β : ℂ) • (1 : Matrix n n ℂ) - X).PosSemidef := by
  have hadd_eq : X + (β : ℂ) • (1 : Matrix n n ℂ) = X - ((-β : ℝ) : ℂ) • 1 := by
    ext i j; simp
  rw [hX.l2_opNorm_eq, hadd_eq, posSemidef_sub_smul_one_iff_le_minEigenvalue hX,
    posSemidef_smul_one_sub_iff_maxEigenvalue_le hX]
  constructor
  · intro hle
    have hall : ∀ i, |hX.eigenvalues i| ≤ β := fun i ↦
      (Finset.le_sup' (fun k ↦ |hX.eigenvalues k|) (Finset.mem_univ i)).trans hle
    rw [hX.minEigenvalue_eq_inf', hX.maxEigenvalue_eq_sup']
    refine ⟨Finset.le_inf' Finset.univ_nonempty hX.eigenvalues fun i _ ↦ (abs_le.mp (hall i)).1,
      Finset.sup'_le Finset.univ_nonempty hX.eigenvalues fun i _ ↦ (abs_le.mp (hall i)).2⟩
  · rintro ⟨hmin, hmax⟩
    refine Finset.sup'_le Finset.univ_nonempty (fun k ↦ |hX.eigenvalues k|) fun i _ ↦
      abs_le.mpr ⟨?_, ?_⟩
    · exact hmin.trans (hX.minEigenvalue_le_eigenvalues i)
    · exact (hX.eigenvalues_le_maxEigenvalue i).trans hmax

theorem minEigenvalue_add_ge_sub_norm [Nonempty n] {X Δ : Matrix n n ℂ}
    (hX : X.IsHermitian) (hΔ : Δ.IsHermitian) :
    hX.minEigenvalue - ‖Δ‖ ≤ (hX.add hΔ).minEigenvalue := by
  rw [← posSemidef_sub_smul_one_iff_le_minEigenvalue (hX.add hΔ)]
  have h1 : (X - (hX.minEigenvalue : ℂ) • 1).PosSemidef :=
    (posSemidef_sub_smul_one_iff_le_minEigenvalue hX).mpr le_rfl
  have h2 : (Δ + (‖Δ‖ : ℂ) • 1).PosSemidef :=
    (hΔ.l2_opNorm_le_iff_posSemidef.mp le_rfl).1
  have heq : X + Δ - ((hX.minEigenvalue - ‖Δ‖ : ℝ) : ℂ) • 1 =
      (X - (hX.minEigenvalue : ℂ) • 1) + (Δ + (‖Δ‖ : ℂ) • 1) := by
    ext i j; simp; ring
  rw [heq]
  exact h1.add h2

theorem maxEigenvalue_add_le_add_norm [Nonempty n] {X Δ : Matrix n n ℂ}
    (hX : X.IsHermitian) (hΔ : Δ.IsHermitian) :
    (hX.add hΔ).maxEigenvalue ≤ hX.maxEigenvalue + ‖Δ‖ := by
  rw [← posSemidef_smul_one_sub_iff_maxEigenvalue_le (hX.add hΔ)]
  have h1 : ((hX.maxEigenvalue : ℂ) • 1 - X).PosSemidef :=
    (posSemidef_smul_one_sub_iff_maxEigenvalue_le hX).mpr le_rfl
  have h2 : ((‖Δ‖ : ℂ) • 1 - Δ).PosSemidef :=
    (hΔ.l2_opNorm_le_iff_posSemidef.mp le_rfl).2
  have heq : ((hX.maxEigenvalue + ‖Δ‖ : ℝ) : ℂ) • 1 - (X + Δ) =
      ((hX.maxEigenvalue : ℂ) • 1 - X) + ((‖Δ‖ : ℂ) • 1 - Δ) := by
    ext i j; simp; ring
  rw [heq]
  exact h1.add h2

private lemma inv_eq_spectral_inv {X : Matrix n n ℂ} (hX : X.PosDef) :
    X⁻¹ = hX.isHermitian.eigenvectorUnitary.1 *
      diagonal (fun i ↦ ((hX.isHermitian.eigenvalues i)⁻¹ : ℂ)) *
      (hX.isHermitian.eigenvectorUnitary.1)ᴴ := by
  set U : Matrix n n ℂ := hX.isHermitian.eigenvectorUnitary.1
  set μ := hX.isHermitian.eigenvalues
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hXeq : X = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := spectral_decomp_herm hX.isHermitian
  let R := U * diagonal (fun i ↦ ((μ i)⁻¹ : ℂ)) * Uᴴ
  have hXR : X * R = 1 := by
    calc X * R
        = U * (diagonal (fun i ↦ (μ i : ℂ)) * (Uᴴ * U) *
            diagonal (fun i ↦ ((μ i)⁻¹ : ℂ))) * Uᴴ := by
          rw [hXeq]; simp only [R, Matrix.mul_assoc]
      _ = U * (1 : Matrix n n ℂ) * Uᴴ := by
          rw [hU'U, Matrix.mul_one, diagonal_mul_diagonal]
          have hd : (diagonal fun i ↦ (μ i : ℂ) * ((μ i)⁻¹ : ℂ)) = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij
              have hne : (μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hX.eigenvalues_pos i).ne'
              simp [mul_inv_cancel₀ hne]
            · simp [hij]
          rw [hd]
      _ = 1 := by rw [Matrix.mul_one, hUU']
  have hdet : IsUnit X.det := isUnit_iff_ne_zero.mpr (hX.posSemidef.posDef_iff_det_ne_zero.mp hX)
  calc X⁻¹ = X⁻¹ * (X * R) := by rw [hXR, Matrix.mul_one]
    _ = (X⁻¹ * X) * R := by rw [Matrix.mul_assoc]
    _ = R := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]

theorem PosDef.l2_opNorm_inv [Nonempty n] {X : Matrix n n ℂ} (hX : X.PosDef) :
    ‖X⁻¹‖ = (hX.isHermitian.minEigenvalue)⁻¹ := by
  set U : Matrix n n ℂ := hX.isHermitian.eigenvectorUnitary.1
  set μ := hX.isHermitian.eigenvalues
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  rw [inv_eq_spectral_inv hX, l2_opNorm_conj_unitary hU'U, l2_opNorm_diagonal]
  have hmin_pos : 0 < hX.isHermitian.minEigenvalue := hX.minEigenvalue_pos
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    have hi_pos : 0 < μ i := hX.eigenvalues_pos i
    have hi_ge : hX.isHermitian.minEigenvalue ≤ μ i := hX.isHermitian.minEigenvalue_le_eigenvalues i
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hi_pos)]
    exact inv_anti₀ hmin_pos hi_ge
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty μ
    have hi₀_pos : 0 < μ i₀ := hX.eigenvalues_pos i₀
    have hμ_i₀ : hX.isHermitian.minEigenvalue = μ i₀ :=
      hX.isHermitian.minEigenvalue_eq_inf'.trans hi₀
    have hle := norm_le_pi_norm (fun i ↦ ((μ i)⁻¹ : ℂ)) i₀
    rwa [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hi₀_pos), ← hμ_i₀] at hle

/-- Entrywise bound `‖M k l‖ ≤ ‖M‖` for the L2 operator norm. -/
theorem norm_apply_le_l2_opNorm_spectral_norm (M : Matrix n n ℂ) (k l : n) :
    ‖M k l‖ ≤ ‖M‖ := by
  let e_l : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single l (1 : ℂ))
  have he_norm : ‖e_l‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : n, ‖e_l.ofLp i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single l
        (fun i _ hil ↦ by simp [e_l, Pi.single_eq_of_ne hil]) (by simp)]
      simp [e_l]
    rw [hsum, Real.sqrt_one]
  have hmul := l2_opNorm_mulVec M e_l
  have hcoord : ‖M k l‖ ≤ ‖(EuclideanSpace.equiv n ℂ).symm (M *ᵥ e_l.ofLp)‖ := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ‖M k l‖ ^ 2 ≤ ∑ i : n, ‖(M *ᵥ e_l.ofLp) i‖ ^ 2 := by
      have hk : (M *ᵥ e_l.ofLp) k = M k l := by simp [e_l, mulVec]
      rw [← hk]
      exact Finset.single_le_sum (f := fun i ↦ ‖(M *ᵥ e_l.ofLp) i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  exact hcoord.trans (hmul.trans (mul_le_of_le_one_right (norm_nonneg M) he_norm))

/-- L2 operator norm upper bound `‖M‖ ≤ card n * B` from uniform entrywise bound `‖M k l‖ ≤ B`. -/
theorem l2_opNorm_le_card_mul_of_norm_apply_le {M : Matrix n n ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ k l, ‖M k l‖ ≤ B) :
    ‖M‖ ≤ Fintype.card n * B := by
  rw [cstar_norm_def]
  refine (toEuclideanCLM (n := n) (𝕜 := ℂ) M).opNorm_le_bound (by positivity) fun x ↦ ?_
  rw [EuclideanSpace.norm_eq]
  have hrow : ∀ k : n, ‖(toEuclideanCLM (n := n) (𝕜 := ℂ) M x).ofLp k‖ ^ 2 ≤
      B ^ 2 * Fintype.card n * ‖x‖ ^ 2 := fun k ↦ by
    rw [ofLp_toEuclideanCLM]
    have h1 : ‖(M *ᵥ x.ofLp) k‖ ≤ B * ∑ l : n, ‖x.ofLp l‖ := by
      calc ‖(M *ᵥ x.ofLp) k‖ = ‖∑ l : n, M k l * x.ofLp l‖ := rfl
        _ ≤ ∑ l : n, ‖M k l * x.ofLp l‖ := norm_sum_le _ _
        _ = ∑ l : n, ‖M k l‖ * ‖x.ofLp l‖ := by simp_rw [norm_mul]
        _ ≤ ∑ l : n, B * ‖x.ofLp l‖ := Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_right (hM k l) (norm_nonneg _)
        _ = B * ∑ l : n, ‖x.ofLp l‖ := (Finset.mul_sum _ _ _).symm
    have hcs : (∑ l : n, ‖x.ofLp l‖) ^ 2 ≤ Fintype.card n * ∑ l : n, ‖x.ofLp l‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun l ↦ ‖x.ofLp l‖)
    have hx_sq : ∑ l : n, ‖x.ofLp l‖ ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.norm_sq_eq x).symm
    have hsq1 : ‖(M *ᵥ x.ofLp) k‖ ^ 2 ≤ B ^ 2 * (∑ l : n, ‖x.ofLp l‖) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hx_sq] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg B)
    linarith
  have hsum : ∑ k : n, ‖(toEuclideanCLM (n := n) (𝕜 := ℂ) M x).ofLp k‖ ^ 2 ≤
      (Fintype.card n * B * ‖x‖) ^ 2 := by
    calc ∑ k : n, ‖(toEuclideanCLM (n := n) (𝕜 := ℂ) M x).ofLp k‖ ^ 2
        ≤ ∑ _ : n, B ^ 2 * Fintype.card n * ‖x‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hrow k
      _ = (Fintype.card n * B * ‖x‖) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

theorem abs_trace_re_le_card_mul_l2_opNorm (M : Matrix n n ℂ) :
    |(M.trace).re| ≤ Fintype.card n * ‖M‖ := by
  calc |(M.trace).re| ≤ ‖M.trace‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i : n, M i i‖ := rfl
    _ ≤ ∑ i : n, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : n, ‖M‖ := Finset.sum_le_sum fun i _ ↦ norm_apply_le_l2_opNorm_spectral_norm M i i
    _ = Fintype.card n * ‖M‖ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Trace-square difference inequality
`|tr[(D₁ - I)²].re - tr[(D₂ - I)²].re| ≤ card n * (‖D₁‖ + ‖D₂‖ + 2) * ‖D₁ - D₂‖`. -/
theorem abs_trace_sq_sub_one_sub_le (D₁ D₂ : Matrix n n ℂ) :
    |(((D₁ - 1) ^ 2).trace).re - (((D₂ - 1) ^ 2).trace).re| ≤
      Fintype.card n * (‖D₁‖ + ‖D₂‖ + 2) * ‖D₁ - D₂‖ := by
  have hid : ((D₁ - 1) ^ 2).trace - ((D₂ - 1) ^ 2).trace =
      ((D₁ + D₂ - (2 : ℂ) • (1 : Matrix n n ℂ)) * (D₁ - D₂)).trace := by
    have hcomm : (D₁ * D₂).trace = (D₂ * D₁).trace := trace_mul_comm D₁ D₂
    simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_one, trace_sub, trace_add, hcomm, two_smul]
    abel
  have hre : (((D₁ - 1) ^ 2).trace).re - (((D₂ - 1) ^ 2).trace).re =
      (((D₁ + D₂ - (2 : ℂ) • (1 : Matrix n n ℂ)) * (D₁ - D₂)).trace).re := by
    simpa [Complex.sub_re] using congrArg Complex.re hid
  rw [hre]
  have h1 := abs_trace_re_le_card_mul_l2_opNorm
    ((D₁ + D₂ - (2 : ℂ) • (1 : Matrix n n ℂ)) * (D₁ - D₂))
  have h2 : ‖(D₁ + D₂ - (2 : ℂ) • (1 : Matrix n n ℂ)) * (D₁ - D₂)‖ ≤
      (‖D₁‖ + ‖D₂‖ + 2) * ‖D₁ - D₂‖ := by
    refine (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h2one : ‖(2 : ℂ) • (1 : Matrix n n ℂ)‖ ≤ 2 := by
      rw [norm_smul, Complex.norm_ofNat]
      exact mul_le_of_le_one_right zero_le_two l2_opNorm_one_le_spectral_norm
    calc ‖D₁ + D₂ - (2 : ℂ) • (1 : Matrix n n ℂ)‖
        ≤ ‖D₁ + D₂‖ + ‖(2 : ℂ) • (1 : Matrix n n ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖D₁‖ + ‖D₂‖ + 2 := by linarith [norm_add_le D₁ D₂]
  exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

/-- Positive-definite determinant ratio bound under spectral perturbation:
if `Q₁, Q₂` are positive definite with `‖Q₂⁻¹‖ * ‖Q₁ - Q₂‖ ≤ η` and `η < 1`, then
`(1 - η) ^ card n ≤ Q₁.det.re / Q₂.det.re ≤ (1 + η) ^ card n`. -/
theorem posDef_det_re_div_bounds_of_norm_sub_le [Nonempty n] {Q₁ Q₂ : Matrix n n ℂ}
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) {η : ℝ} (hη_lt : η < 1)
    (hsub : ‖Q₂⁻¹‖ * ‖Q₁ - Q₂‖ ≤ η) :
    (1 - η) ^ Fintype.card n ≤ (Q₁.det).re / (Q₂.det).re ∧
      (Q₁.det).re / (Q₂.det).re ≤ (1 + η) ^ Fintype.card n := by
  have hη_nn : 0 ≤ η := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsub
  set S := hermitianInvSqrt Q₂
  have hS_herm : S.IsHermitian := hQ₂.isHermitian_hermitianInvSqrt
  have hSS_inv : Sᴴ * S = Q₂⁻¹ := by
    rw [hS_herm.eq]
    have heq : S = (posSemidefSqrt hQ₂.posSemidef)⁻¹ := by
      rw [show S = hermitianInvSqrt Q₂ from rfl, hermitianInvSqrt_def]
      split_ifs with h
      · rfl
      · exact absurd hQ₂.posSemidef h
    rw [heq, ← Matrix.mul_inv_rev, posSemidefSqrt_mul_self hQ₂.posSemidef]
  have hS_sq : ‖S‖ * ‖S‖ = ‖Q₂⁻¹‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, hSS_inv]
  let M := S * Q₁ * S
  have hM_pd : M.PosDef := by
    have heq : M = Sᴴ * Q₁ * S := by simp [M, hS_herm.eq]
    rw [heq]
    exact hQ₁.conjTranspose_mul_mul_same hQ₂.posDef_hermitianInvSqrt.mulVec_injective
  have hM_sub : M - 1 = S * (Q₁ - Q₂) * S := by
    have h1 : S * Q₂ * S = 1 := by
      have := hQ₂.hermitianInvSqrt_mul_self_mul
      simpa [S, hS_herm.eq] using this
    calc M - 1 = S * Q₁ * S - S * Q₂ * S := by rw [h1]
      _ = S * (Q₁ - Q₂) * S := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hM_err : ‖M - 1‖ ≤ η := by
    rw [hM_sub]
    calc ‖S * (Q₁ - Q₂) * S‖ ≤ ‖S * (Q₁ - Q₂)‖ * ‖S‖ := l2_opNorm_mul _ _
      _ ≤ (‖S‖ * ‖Q₁ - Q₂‖) * ‖S‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = (‖S‖ * ‖S‖) * ‖Q₁ - Q₂‖ := by ring
      _ = ‖Q₂⁻¹‖ * ‖Q₁ - Q₂‖ := by rw [hS_sq]
      _ ≤ η := hsub
  have hM1_herm : (M - 1).IsHermitian := hM_pd.isHermitian.sub isHermitian_one
  obtain ⟨hpsd1, hpsd2⟩ := hM1_herm.l2_opNorm_le_iff_posSemidef.mp hM_err
  have hmin : 1 - η ≤ hM_pd.isHermitian.minEigenvalue := by
    rw [← posSemidef_sub_smul_one_iff_le_minEigenvalue hM_pd.isHermitian]
    have heq : M - ((1 - η : ℝ) : ℂ) • 1 = M - 1 + (η : ℂ) • 1 := by ext i j; simp; ring
    rwa [heq]
  have hmax : hM_pd.isHermitian.maxEigenvalue ≤ 1 + η := by
    rw [← posSemidef_smul_one_sub_iff_maxEigenvalue_le hM_pd.isHermitian]
    have heq : ((1 + η : ℝ) : ℂ) • 1 - M = (η : ℂ) • 1 - (M - 1) := by ext i j; simp; ring
    rwa [heq]
  have hM_det_prod : (M.det).re = ∏ i, hM_pd.isHermitian.eigenvalues i := by
    have hd := congrArg Complex.re hM_pd.isHermitian.det_eq_prod_eigenvalues
    have hp : (∏ i, (hM_pd.isHermitian.eigenvalues i : ℂ)).re =
        ∏ i, hM_pd.isHermitian.eigenvalues i := by
      rw [← Complex.ofReal_prod Finset.univ (fun i ↦ hM_pd.isHermitian.eigenvalues i),
        Complex.ofReal_re]
    exact hd.trans hp
  have hM_det_div : (M.det).re = (Q₁.det).re / (Q₂.det).re := by
    have hS2_det : S.det * S.det = (Q₂.det)⁻¹ := by
      have hd := congrArg Matrix.det hSS_inv
      rw [hS_herm.eq, det_mul, det_nonsing_inv, Ring.inverse_eq_inv] at hd
      exact hd
    have hdetM : M.det = Q₁.det * (Q₂.det)⁻¹ := by
      dsimp only [M]
      rw [det_mul, det_mul, mul_assoc, mul_comm Q₁.det S.det, ← mul_assoc, hS2_det, mul_comm]
    conv_lhs =>
      rw [hdetM, hQ₁.posSemidef.det_eq_ofReal_re, hQ₂.posSemidef.det_eq_ofReal_re,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, ← div_eq_mul_inv]
  rw [← hM_det_div, hM_det_prod]
  have hrec_lo : ∀ s : Finset n,
      ∏ _ ∈ s, (1 - η) ≤ ∏ i ∈ s, hM_pd.isHermitian.eigenvalues i := fun s ↦ by
    refine Finset.cons_induction (by simp) (fun a t _ ih ↦ ?_) s
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul (hmin.trans (hM_pd.isHermitian.minEigenvalue_le_eigenvalues a)) ih
      (Finset.prod_nonneg fun _ _ ↦ by linarith) (hM_pd.eigenvalues_pos a).le
  have hrec_hi : ∀ s : Finset n,
      ∏ i ∈ s, hM_pd.isHermitian.eigenvalues i ≤ ∏ _ ∈ s, (1 + η) := fun s ↦ by
    refine Finset.cons_induction (by simp) (fun a t _ ih ↦ ?_) s
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul ((hM_pd.isHermitian.eigenvalues_le_maxEigenvalue a).trans hmax) ih
      (Finset.prod_nonneg fun k _ ↦ (hM_pd.eigenvalues_pos k).le) (by linarith)
  refine ⟨?_, ?_⟩
  · simpa [Finset.prod_const, Finset.card_univ] using hrec_lo Finset.univ
  · simpa [Finset.prod_const, Finset.card_univ] using hrec_hi Finset.univ

/-- For an integer matrix `A_int` whose complexification `A` is positive definite and whose entries
have magnitude `≤ M`, `u(A) ≤ M * card n` and `((M * card n) ^ (card n - 1))⁻¹ ≤ l(A)`. -/
theorem intPosDef_eigenvalue_bounds [Nonempty n] {A_int : Matrix n n ℤ} {M : ℕ}
    (hbound : ∀ k l, |A_int k l| ≤ (M : ℤ))
    (hA : (A_int.map (Int.cast : ℤ → ℂ)).PosDef) :
    hA.isHermitian.maxEigenvalue ≤ (M : ℝ) * Fintype.card n ∧
      (((M : ℝ) * Fintype.card n) ^ (Fintype.card n - 1))⁻¹ ≤ hA.isHermitian.minEigenvalue := by
  set A : Matrix n n ℂ := A_int.map (Int.cast : ℤ → ℂ)
  have hentry : ∀ k l, ‖A k l‖ ≤ (M : ℝ) := fun k l ↦ by
    simp only [A, map_apply, Complex.norm_intCast]
    exact_mod_cast hbound k l
  have hu : hA.isHermitian.maxEigenvalue ≤ (M : ℝ) * Fintype.card n := by
    rw [← hA.posSemidef.l2_opNorm_eq_maxEigenvalue, mul_comm]
    exact l2_opNorm_le_card_mul_of_norm_apply_le (Nat.cast_nonneg M) hentry
  refine ⟨hu, ?_⟩
  have hM_pos : 0 < (M : ℝ) * Fintype.card n := by
    linarith [hA.hermitianMaxEigenvalue_pos]
  have hdet_int : A.det = (A_int.det : ℂ) := by
    simpa [A] using (RingHom.map_det (Int.castRingHom ℂ) A_int).symm
  have hdet_pos : 0 < (A.det).re := (RCLike.pos_iff.mp hA.det_pos).1
  have hdet_ge_one : (1 : ℝ) ≤ (A.det).re := by
    rw [hdet_int, Complex.intCast_re] at hdet_pos ⊢
    have hz : (0 : ℤ) < A_int.det := by exact_mod_cast hdet_pos
    exact_mod_cast Int.add_one_le_iff.mpr hz
  set μ := hA.isHermitian.eigenvalues
  have hprod_eq : (A.det).re = ∏ i, μ i := by
    have hd := congrArg Complex.re hA.isHermitian.det_eq_prod_eigenvalues
    have hp : (∏ i, (μ i : ℂ)).re = ∏ i, μ i := by
      rw [← Complex.ofReal_prod Finset.univ (fun i ↦ μ i), Complex.ofReal_re]
    exact hd.trans hp
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty μ
  have hprod_le : ∏ i, μ i ≤
      hA.isHermitian.minEigenvalue * ((M : ℝ) * Fintype.card n) ^ (Fintype.card n - 1) := by
    have hμ_i₀ : μ i₀ = hA.isHermitian.minEigenvalue :=
      hi₀.symm.trans hA.isHermitian.minEigenvalue_eq_inf'.symm
    rw [← Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ i₀), hμ_i₀]
    have herase : ∏ i ∈ Finset.univ.erase i₀, μ i ≤
        ((M : ℝ) * Fintype.card n) ^ (Fintype.card n - 1) := by
      have hcard_er : (Finset.univ.erase i₀).card = Fintype.card n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
      rw [← hcard_er, ← Finset.prod_const]
      have hrec : ∀ s : Finset n, ∏ i ∈ s, μ i ≤ ∏ _ ∈ s, ((M : ℝ) * Fintype.card n) := fun s ↦ by
        refine Finset.cons_induction (by simp) (fun a t _ ih ↦ ?_) s
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul ((hA.isHermitian.eigenvalues_le_maxEigenvalue a).trans hu) ih
          (Finset.prod_nonneg fun k _ ↦ (hA.eigenvalues_pos k).le) hM_pos.le
      exact hrec (Finset.univ.erase i₀)
    exact mul_le_mul_of_nonneg_left herase hA.minEigenvalue_pos.le
  have h1 : (1 : ℝ) ≤
      hA.isHermitian.minEigenvalue * ((M : ℝ) * Fintype.card n) ^ (Fintype.card n - 1) :=
    hdet_ge_one.trans (hprod_eq ▸ hprod_le)
  have hpow_pos : 0 < ((M : ℝ) * Fintype.card n) ^ (Fintype.card n - 1) :=
    pow_pos hM_pos _
  rw [inv_eq_one_div, div_le_iff₀ hpow_pos]
  linarith

end SpectralNormAndEigenvalues

section KrausConditioning

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- Spectral conditioning envelope `α ≥ 1` with `α⁻¹ • I ≤ T_A(I), T_A^*(I) ≤ α • I`. -/
def HasKrausSpectralEnvelope (A : ι → Matrix n n ℂ) (α : ℝ) : Prop :=
  1 ≤ α ∧
    (krausApply A 1 - ((α⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef ∧
    ((α : ℂ) • (1 : Matrix n n ℂ) - krausApply A 1).PosSemidef ∧
    (krausApply (dualKraus A) 1 - ((α⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef ∧
    ((α : ℂ) • (1 : Matrix n n ℂ) - krausApply (dualKraus A) 1).PosSemidef

theorem hasKrausSpectralEnvelope_def (A : ι → Matrix n n ℂ) (α : ℝ) :
    HasKrausSpectralEnvelope A α ↔
      1 ≤ α ∧
        (krausApply A 1 - ((α⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef ∧
        ((α : ℂ) • (1 : Matrix n n ℂ) - krausApply A 1).PosSemidef ∧
        (krausApply (dualKraus A) 1 - ((α⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef ∧
        ((α : ℂ) • (1 : Matrix n n ℂ) - krausApply (dualKraus A) 1).PosSemidef :=
  Iff.rfl

theorem HasKrausSpectralEnvelope.dual {A : ι → Matrix n n ℂ} {α : ℝ}
    (h : HasKrausSpectralEnvelope A α) :
    HasKrausSpectralEnvelope (dualKraus A) α := by
  rcases h with ⟨hα, h1, h2, h3, h4⟩
  rw [HasKrausSpectralEnvelope, dualKraus_dualKraus]
  exact ⟨hα, h3, h4, h1, h2⟩

/-- Conditioning parameter `(M^2 * card n ^ 2 * card ι) ^ (card n - 1)` for integer Kraus tuples on
`2 ≤ card n`. -/
def krausConditioningAlpha (M card_n card_ι : ℕ) : ℝ :=
  ((M : ℝ) ^ 2 * (card_n : ℝ) ^ 2 * (card_ι : ℝ)) ^ (card_n - 1)

theorem krausConditioningAlpha_def (M card_n card_ι : ℕ) :
    krausConditioningAlpha M card_n card_ι =
      ((M : ℝ) ^ 2 * (card_n : ℝ) ^ 2 * (card_ι : ℝ)) ^ (card_n - 1) :=
  rfl

/-- Dimension-uniform conditioning parameter `max 1 ((M^2 * n^2 * m) ^ max 1 (n - 1))` valid for
all `1 ≤ card n` (including `card n = 1`). -/
def krausConditioningAlphaGen (M card_n card_ι : ℕ) : ℝ :=
  max 1 (((M : ℝ) ^ 2 * (card_n : ℝ) ^ 2 * (card_ι : ℝ)) ^ max 1 (card_n - 1))

theorem krausConditioningAlphaGen_def (M card_n card_ι : ℕ) :
    krausConditioningAlphaGen M card_n card_ι =
      max 1 (((M : ℝ) ^ 2 * (card_n : ℝ) ^ 2 * (card_ι : ℝ)) ^ max 1 (card_n - 1)) :=
  rfl

private lemma intKraus_apply_one_eq_int (A_int : ι → Matrix n n ℤ) :
    krausApply (fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ)) 1 =
      (∑ i : ι, A_int i * (A_int i)ᵀ).map (Int.cast : ℤ → ℂ) := by
  ext k l
  rw [krausApply_def]; simp [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]

omit [DecidableEq n] in
private lemma intKraus_entry_bound {A_int : ι → Matrix n n ℤ} {M : ℕ}
    (hbound : ∀ i k l, |A_int i k l| ≤ (M : ℤ)) (k l : n) :
    |(∑ i : ι, A_int i * (A_int i)ᵀ) k l| ≤ (Fintype.card ι * Fintype.card n * M ^ 2 : ℕ) := by
  rw [Matrix.sum_apply]
  calc |∑ i : ι, (A_int i * (A_int i)ᵀ) k l|
      ≤ ∑ i : ι, |(A_int i * (A_int i)ᵀ) k l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (Fintype.card n * M ^ 2 : ℤ) := Finset.sum_le_sum fun i _ ↦ by
        rw [Matrix.mul_apply]
        calc |∑ r : n, A_int i k r * (A_int i)ᵀ r l|
            ≤ ∑ r : n, |A_int i k r * A_int i l r| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r : n, |A_int i k r| * |A_int i l r| := by simp_rw [abs_mul]
          _ ≤ ∑ _ : n, (M : ℤ) * M := Finset.sum_le_sum fun r _ ↦
              mul_le_mul (hbound i k r) (hbound i l r) (abs_nonneg _) (Nat.cast_nonneg _)
          _ = Fintype.card n * (M : ℤ) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, sq]
    _ = (Fintype.card ι * Fintype.card n * M ^ 2 : ℕ) := by
        simp [Finset.sum_const, Finset.card_univ]; ring

/-- Integer Kraus conditioning theorem (`2 ≤ card n`): if `A_int` has entries of magnitude `≤ M`
and `T_A(I), T_A^*(I)` are nonsingular, then `krausConditioningAlpha M (card n) (card ι)` is a
valid spectral envelope for `A`. -/
theorem hasKrausSpectralEnvelope_intKraus [Nonempty n] {A_int : ι → Matrix n n ℤ} {M : ℕ}
    (hn2 : 2 ≤ Fintype.card n) (hbound : ∀ i k l, |A_int i k l| ≤ (M : ℤ))
    (h1 : (krausApply (fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ)) 1).PosDef)
    (h2 : (krausApply (dualKraus fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ)) 1).PosDef) :
    HasKrausSpectralEnvelope (fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ))
      (krausConditioningAlpha M (Fintype.card n) (Fintype.card ι)) := by
  set A : ι → Matrix n n ℂ := fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ)
  set K : ℕ := Fintype.card ι * Fintype.card n * M ^ 2
  have h1_eq := intKraus_apply_one_eq_int A_int
  have h1_pd : ((∑ i : ι, A_int i * (A_int i)ᵀ).map (Int.cast : ℤ → ℂ)).PosDef := h1_eq ▸ h1
  have hb1 := intPosDef_eigenvalue_bounds (M := K) (intKraus_entry_bound hbound) h1_pd
  have hdual_eq : dualKraus A = fun i ↦ ((A_int i)ᵀ).map (Int.cast : ℤ → ℂ) := by
    rw [dualKraus_def]; funext i; ext k l; simp [A]
  have h2_eq := intKraus_apply_one_eq_int (fun i ↦ (A_int i)ᵀ)
  have h2_pd : ((∑ i : ι, (A_int i)ᵀ * (A_int i)ᵀᵀ).map (Int.cast : ℤ → ℂ)).PosDef := by
    rwa [← h2_eq, ← hdual_eq]
  have hb2 := intPosDef_eigenvalue_bounds (M := K)
    (intKraus_entry_bound (fun i k l ↦ hbound i l k)) h2_pd
  have hKN_eq :
      (K : ℝ) * Fintype.card n = (M : ℝ) ^ 2 * (Fintype.card n : ℝ) ^ 2 * Fintype.card ι := by
    simp only [K]; push_cast; ring
  have hKN_ge_one : 1 ≤ (K : ℝ) * Fintype.card n := by
    have hK_pos : 1 ≤ K := by
      by_contra! hK0
      have hK_eq0 : K = 0 := Nat.lt_one_iff.mp hK0
      have hu0 := hb1.1
      rw [hK_eq0, Nat.cast_zero, zero_mul] at hu0
      linarith [h1_pd.hermitianMaxEigenvalue_pos]
    have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast (by omega : 1 ≤ Fintype.card n)
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
    nlinarith
  set α := krausConditioningAlpha M (Fintype.card n) (Fintype.card ι)
  have hα_eq : α = ((K : ℝ) * Fintype.card n) ^ (Fintype.card n - 1) := by
    dsimp only [α]; rw [krausConditioningAlpha_def, ← hKN_eq]
  have hα_ge1 : 1 ≤ α := by rw [hα_eq]; exact one_le_pow₀ hKN_ge_one
  have hKN_le_α : (K : ℝ) * Fintype.card n ≤ α := by
    rw [hα_eq]
    have hexp : 1 ≤ Fintype.card n - 1 := by omega
    calc (K : ℝ) * Fintype.card n = ((K : ℝ) * Fintype.card n) ^ 1 := (pow_one _).symm
      _ ≤ ((K : ℝ) * Fintype.card n) ^ (Fintype.card n - 1) :=
          pow_le_pow_right₀ hKN_ge_one hexp
  refine ⟨hα_ge1, ?_, ?_, ?_, ?_⟩
  · rw [posSemidef_sub_smul_one_iff_le_minEigenvalue h1.isHermitian]
    have heq_min : h1.isHermitian.minEigenvalue = h1_pd.isHermitian.minEigenvalue := by
      congr 1
    rw [heq_min, hα_eq]
    exact hb1.2
  · rw [posSemidef_smul_one_sub_iff_maxEigenvalue_le h1.isHermitian]
    have heq_max : h1.isHermitian.maxEigenvalue = h1_pd.isHermitian.maxEigenvalue := by
      congr 1
    rw [heq_max]
    exact hb1.1.trans hKN_le_α
  · rw [posSemidef_sub_smul_one_iff_le_minEigenvalue h2.isHermitian]
    have heq_min : h2.isHermitian.minEigenvalue = h2_pd.isHermitian.minEigenvalue := by
      congr 1; rw [hdual_eq, h2_eq]
    rw [heq_min, hα_eq]
    exact hb2.2
  · rw [posSemidef_smul_one_sub_iff_maxEigenvalue_le h2.isHermitian]
    have heq_max : h2.isHermitian.maxEigenvalue = h2_pd.isHermitian.maxEigenvalue := by
      congr 1; rw [hdual_eq, h2_eq]
    rw [heq_max]
    exact hb2.1.trans hKN_le_α

/-- Dimension-uniform integer Kraus conditioning theorem (all `1 ≤ card n`, including `n = 1`). -/
theorem hasKrausSpectralEnvelope_intKrausGen [Nonempty n] {A_int : ι → Matrix n n ℤ} {M : ℕ}
    (hbound : ∀ i k l, |A_int i k l| ≤ (M : ℤ))
    (h1 : (krausApply (fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ)) 1).PosDef)
    (h2 : (krausApply (dualKraus fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ)) 1).PosDef) :
    HasKrausSpectralEnvelope (fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ))
      (krausConditioningAlphaGen M (Fintype.card n) (Fintype.card ι)) := by
  set A : ι → Matrix n n ℂ := fun i ↦ (A_int i).map (Int.cast : ℤ → ℂ)
  set K : ℕ := Fintype.card ι * Fintype.card n * M ^ 2
  have h1_eq := intKraus_apply_one_eq_int A_int
  have h1_pd : ((∑ i : ι, A_int i * (A_int i)ᵀ).map (Int.cast : ℤ → ℂ)).PosDef := h1_eq ▸ h1
  have hb1 := intPosDef_eigenvalue_bounds (M := K) (intKraus_entry_bound hbound) h1_pd
  have hdual_eq : dualKraus A = fun i ↦ ((A_int i)ᵀ).map (Int.cast : ℤ → ℂ) := by
    rw [dualKraus_def]; funext i; ext k l; simp [A]
  have h2_eq := intKraus_apply_one_eq_int (fun i ↦ (A_int i)ᵀ)
  have h2_pd : ((∑ i : ι, (A_int i)ᵀ * (A_int i)ᵀᵀ).map (Int.cast : ℤ → ℂ)).PosDef := by
    rwa [← h2_eq, ← hdual_eq]
  have hb2 := intPosDef_eigenvalue_bounds (M := K)
    (intKraus_entry_bound (fun i k l ↦ hbound i l k)) h2_pd
  have hKN_eq :
      (K : ℝ) * Fintype.card n = (M : ℝ) ^ 2 * (Fintype.card n : ℝ) ^ 2 * Fintype.card ι := by
    simp only [K]; push_cast; ring
  set α := krausConditioningAlphaGen M (Fintype.card n) (Fintype.card ι)
  have hα_ge1 : 1 ≤ α := le_max_left _ _
  have hbase_ge1 : 1 ≤ (K : ℝ) * Fintype.card n := by
    have hK_pos : 1 ≤ K := by
      by_contra! hK0
      have hK_eq0 : K = 0 := Nat.lt_one_iff.mp hK0
      have hu0 := hb1.1
      rw [hK_eq0, Nat.cast_zero, zero_mul] at hu0
      linarith [h1_pd.hermitianMaxEigenvalue_pos]
    have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
    nlinarith
  have hpow_le_α : ((K : ℝ) * Fintype.card n) ^ (Fintype.card n - 1) ≤ α := by
    refine (pow_le_pow_right₀ hbase_ge1 (le_max_right 1 _)).trans ?_
    dsimp only [α]; rw [krausConditioningAlphaGen_def, ← hKN_eq]
    exact le_max_right _ _
  have hKN_le_α : (K : ℝ) * Fintype.card n ≤ α := by
    calc (K : ℝ) * Fintype.card n = ((K : ℝ) * Fintype.card n) ^ 1 := (pow_one _).symm
      _ ≤ ((K : ℝ) * Fintype.card n) ^ max 1 (Fintype.card n - 1) :=
          pow_le_pow_right₀ hbase_ge1 (le_max_left 1 _)
      _ ≤ α := by
          dsimp only [α]; rw [krausConditioningAlphaGen_def, ← hKN_eq]; exact le_max_right _ _
  have hinv_le : α⁻¹ ≤ (((K : ℝ) * Fintype.card n) ^ (Fintype.card n - 1))⁻¹ :=
    inv_anti₀ (pow_pos (by positivity) _) hpow_le_α
  refine ⟨hα_ge1, ?_, ?_, ?_, ?_⟩
  · rw [posSemidef_sub_smul_one_iff_le_minEigenvalue h1.isHermitian]
    have heq_min : h1.isHermitian.minEigenvalue = h1_pd.isHermitian.minEigenvalue := by
      congr 1
    rw [heq_min]; exact hinv_le.trans hb1.2
  · rw [posSemidef_smul_one_sub_iff_maxEigenvalue_le h1.isHermitian]
    have heq_max : h1.isHermitian.maxEigenvalue = h1_pd.isHermitian.maxEigenvalue := by
      congr 1
    rw [heq_max]; exact hb1.1.trans hKN_le_α
  · rw [posSemidef_sub_smul_one_iff_le_minEigenvalue h2.isHermitian]
    have heq_min : h2.isHermitian.minEigenvalue = h2_pd.isHermitian.minEigenvalue := by
      congr 1; rw [hdual_eq, h2_eq]
    rw [heq_min]; exact hinv_le.trans hb2.2
  · rw [posSemidef_smul_one_sub_iff_maxEigenvalue_le h2.isHermitian]
    have heq_max : h2.isHermitian.maxEigenvalue = h2_pd.isHermitian.maxEigenvalue := by
      congr 1; rw [hdual_eq, h2_eq]
    rw [heq_max]; exact hb2.1.trans hKN_le_α

/-- Spectral norm contraction/expansion of `krausApply A` on Hermitian matrices under
`HasKrausSpectralEnvelope A α`. -/
theorem HasKrausSpectralEnvelope.l2_opNorm_krausApply_le [Nonempty n]
    {A : ι → Matrix n n ℂ} {α : ℝ} (henv : HasKrausSpectralEnvelope A α)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ‖krausApply A X‖ ≤ α * ‖X‖ := by
  rcases henv with ⟨hα, _, hupper, _, _⟩
  set β := ‖X‖
  have hβ : 0 ≤ β := norm_nonneg X
  obtain ⟨hX1, hX2⟩ := hX.l2_opNorm_le_iff_posSemidef.mp le_rfl
  rw [(hX.krausApply A).l2_opNorm_le_iff_posSemidef]
  have hlin_add : ∀ P Q, krausApply A (P + Q) = krausApply A P + krausApply A Q :=
    fun P Q ↦ map_add (krausMapLin A) P Q
  have hlin_sub : ∀ P Q, krausApply A (P - Q) = krausApply A P - krausApply A Q :=
    fun P Q ↦ map_sub (krausMapLin A) P Q
  have hp_scale : ((β : ℂ) • ((α : ℂ) • (1 : Matrix n n ℂ) - krausApply A 1)).PosSemidef :=
    posSemidef_real_smul hupper hβ
  constructor
  · have hp1 : (krausApply A X + (β : ℂ) • krausApply A 1).PosSemidef := by
      have heq : krausApply A (X + (β : ℂ) • 1) = krausApply A X + (β : ℂ) • krausApply A 1 := by
        rw [hlin_add, krausApply_smul]
      rw [← heq]; exact hX1.krausApply A
    have hsum : krausApply A X + ((α * β : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        (krausApply A X + (β : ℂ) • krausApply A 1) +
          (β : ℂ) • ((α : ℂ) • (1 : Matrix n n ℂ) - krausApply A 1) := by
      ext i j; simp; ring
    rw [hsum]; exact hp1.add hp_scale
  · have hp1 : ((β : ℂ) • krausApply A 1 - krausApply A X).PosSemidef := by
      have heq : krausApply A ((β : ℂ) • 1 - X) = (β : ℂ) • krausApply A 1 - krausApply A X := by
        rw [hlin_sub, krausApply_smul]
      rw [← heq]; exact hX2.krausApply A
    have hsum : ((α * β : ℝ) : ℂ) • (1 : Matrix n n ℂ) - krausApply A X =
        ((β : ℂ) • krausApply A 1 - krausApply A X) +
          (β : ℂ) • ((α : ℂ) • (1 : Matrix n n ℂ) - krausApply A 1) := by
      ext i j; simp; ring
    rw [hsum]; exact hp1.add hp_scale

/-- If `(krausApply A 1).PosDef` and `X.PosDef`, then `(krausApply A X).PosDef`. -/
theorem PosDef.krausApply_of_posDef_one {A : ι → Matrix n n ℂ}
    (h1 : (krausApply A 1).PosDef) {X : Matrix n n ℂ} (hX : X.PosDef) :
    (krausApply A X).PosDef := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine posDef_iff_dotProduct_mulVec.mpr ⟨by ext i; exact hn.elim i, fun x hx ↦ ?_⟩
    exact absurd (funext fun i ↦ hn.elim i) hx
  set c := hX.isHermitian.minEigenvalue
  have hc_pos : 0 < c := hX.minEigenvalue_pos
  have hc1_pos : 0 < c * h1.isHermitian.minEigenvalue := mul_pos hc_pos h1.minEigenvalue_pos
  have hX_ge : (X - (c : ℂ) • 1).PosSemidef :=
    (posSemidef_sub_smul_one_iff_le_minEigenvalue hX.isHermitian).mpr le_rfl
  have hTX_ge : (krausApply A X - (c : ℂ) • krausApply A 1).PosSemidef := by
    have heq : krausApply A (X - (c : ℂ) • 1) = krausApply A X - (c : ℂ) • krausApply A 1 := by
      have hlin : krausApply A (X - (c : ℂ) • 1) = krausApply A X - krausApply A ((c : ℂ) • 1) :=
        map_sub (krausMapLin A) X ((c : ℂ) • 1)
      rw [hlin, krausApply_smul]
    rw [← heq]; exact hX_ge.krausApply A
  have h1_ge : ((c : ℂ) • (krausApply A 1 - (h1.isHermitian.minEigenvalue : ℂ) • 1)).PosSemidef :=
    posSemidef_real_smul
      ((posSemidef_sub_smul_one_iff_le_minEigenvalue h1.isHermitian).mpr le_rfl) hc_pos.le
  have hcomb : (krausApply A X - ((c * h1.isHermitian.minEigenvalue : ℝ) : ℂ) • 1).PosSemidef := by
    have heq : krausApply A X - ((c * h1.isHermitian.minEigenvalue : ℝ) : ℂ) • 1 =
        (krausApply A X - (c : ℂ) • krausApply A 1) +
          (c : ℂ) • (krausApply A 1 - (h1.isHermitian.minEigenvalue : ℂ) • 1) := by
      ext i j; simp; ring
    rw [heq]; exact hTX_ge.add h1_ge
  have hmin_ge :=
    (posSemidef_sub_smul_one_iff_le_minEigenvalue (hX.isHermitian.krausApply A)).mp hcomb
  exact (hX.isHermitian.krausApply A).posDef_of_minEigenvalue_pos (hc1_pos.trans_le hmin_ge)

/-- Eigenvalue bounds `α⁻¹ * l(X) ≤ l(T_A(X))` and `u(T_A(X)) ≤ α * u(X)` for positive definite `X`
under `HasKrausSpectralEnvelope A α`. -/
theorem HasKrausSpectralEnvelope.krausApply_eigenvalue_bounds [Nonempty n]
    {A : ι → Matrix n n ℂ} {α : ℝ} (henv : HasKrausSpectralEnvelope A α)
    {X : Matrix n n ℂ} (hX : X.PosDef) :
    (krausApply A X).PosDef ∧
      α⁻¹ * hX.isHermitian.minEigenvalue ≤ (hX.isHermitian.krausApply A).minEigenvalue ∧
      (hX.isHermitian.krausApply A).maxEigenvalue ≤ α * hX.isHermitian.maxEigenvalue := by
  rcases henv with ⟨hα, hlo, hhi, hlo_d, hhi_d⟩
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr (by linarith)
  have h1_pd : (krausApply A 1).PosDef :=
    (isHermitian_one.krausApply A).posDef_of_minEigenvalue_pos
      (hα_inv_pos.trans_le
        ((posSemidef_sub_smul_one_iff_le_minEigenvalue (isHermitian_one.krausApply A)).mp hlo))
  have hTX_pd : (krausApply A X).PosDef := h1_pd.krausApply_of_posDef_one hX
  refine ⟨hTX_pd, ?_, ?_⟩
  · rw [← posSemidef_sub_smul_one_iff_le_minEigenvalue (hX.isHermitian.krausApply A)]
    set c := hX.isHermitian.minEigenvalue
    have hX_ge : (X - (c : ℂ) • 1).PosSemidef :=
      (posSemidef_sub_smul_one_iff_le_minEigenvalue hX.isHermitian).mpr le_rfl
    have h1 : (krausApply A X - (c : ℂ) • krausApply A 1).PosSemidef := by
      have heq : krausApply A (X - (c : ℂ) • 1) = krausApply A X - (c : ℂ) • krausApply A 1 := by
        have hlin : krausApply A (X - (c : ℂ) • 1) = krausApply A X - krausApply A ((c : ℂ) • 1) :=
          map_sub (krausMapLin A) X ((c : ℂ) • 1)
        rw [hlin, krausApply_smul]
      rw [← heq]; exact hX_ge.krausApply A
    have h2 := posSemidef_real_smul hlo hX.minEigenvalue_pos.le
    have hsum : krausApply A X - ((α⁻¹ * c : ℝ) : ℂ) • 1 =
        (krausApply A X - (c : ℂ) • krausApply A 1) +
          (c : ℂ) • (krausApply A 1 - ((α⁻¹ : ℝ) : ℂ) • 1) := by
      ext i j; simp; ring
    rw [hsum]; exact h1.add h2
  · rw [← hTX_pd.posSemidef.l2_opNorm_eq_maxEigenvalue,
      ← hX.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact (HasKrausSpectralEnvelope.l2_opNorm_krausApply_le ⟨hα, hlo, hhi, hlo_d, hhi_d⟩
      hX.isHermitian)

/-- Perturbation bound `‖krausApply A D - krausApply B D‖ ≤ card ι * (2 * K + δ) * ‖D‖ * δ`
when `‖A i‖ ≤ K` and `‖A i - B i‖ ≤ δ` for all `i`. -/
theorem l2_opNorm_krausApply_sub_le {A B : ι → Matrix n n ℂ} {K δ : ℝ}
    (hδ_nn : 0 ≤ δ) (hA : ∀ i, ‖A i‖ ≤ K) (hAB : ∀ i, ‖A i - B i‖ ≤ δ)
    (D : Matrix n n ℂ) :
    ‖krausApply A D - krausApply B D‖ ≤ Fintype.card ι * (2 * K + δ) * ‖D‖ * δ := by
  have hsum : krausApply A D - krausApply B D =
      ∑ i : ι, ((A i * D) * (A i - B i)ᴴ + (A i - B i) * (D * (B i)ᴴ)) := by
    simp only [krausApply_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc A i * D * (A i)ᴴ - B i * D * (B i)ᴴ
        = (A i * D * (A i)ᴴ - A i * D * (B i)ᴴ) + (A i * D * (B i)ᴴ - B i * D * (B i)ᴴ) := by
          abel
      _ = (A i * D) * (A i - B i)ᴴ + (A i - B i) * (D * (B i)ᴴ) := by
          simp only [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hsum]
  calc ‖∑ i : ι, ((A i * D) * (A i - B i)ᴴ + (A i - B i) * (D * (B i)ᴴ))‖
      ≤ ∑ i : ι, ‖(A i * D) * (A i - B i)ᴴ + (A i - B i) * (D * (B i)ᴴ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, (2 * K + δ) * ‖D‖ * δ := Finset.sum_le_sum fun i _ ↦ by
        have hBi : ‖(B i)ᴴ‖ ≤ K + δ := by
          rw [l2_opNorm_conjTranspose]
          have heq : B i = A i - (A i - B i) := by abel
          rw [heq]
          exact (norm_sub_le _ _).trans (add_le_add (hA i) (hAB i))
        have hABh : ‖(A i - B i)ᴴ‖ ≤ δ := by rw [l2_opNorm_conjTranspose]; exact hAB i
        have ht1 : ‖(A i * D) * (A i - B i)ᴴ‖ ≤ K * ‖D‖ * δ := by
          calc ‖(A i * D) * (A i - B i)ᴴ‖ ≤ ‖A i * D‖ * ‖(A i - B i)ᴴ‖ := l2_opNorm_mul _ _
            _ ≤ (‖A i‖ * ‖D‖) * δ :=
                mul_le_mul (l2_opNorm_mul _ _) hABh (norm_nonneg _) (by positivity)
            _ ≤ (K * ‖D‖) * δ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _)) hδ_nn
            _ = K * ‖D‖ * δ := by ring
        have ht2 : ‖(A i - B i) * (D * (B i)ᴴ)‖ ≤ (K + δ) * ‖D‖ * δ := by
          calc ‖(A i - B i) * (D * (B i)ᴴ)‖ ≤ ‖A i - B i‖ * ‖D * (B i)ᴴ‖ := l2_opNorm_mul _ _
            _ ≤ δ * (‖D‖ * ‖(B i)ᴴ‖) :=
                mul_le_mul (hAB i) (l2_opNorm_mul _ _) (norm_nonneg _) hδ_nn
            _ ≤ δ * (‖D‖ * (K + δ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hBi (norm_nonneg _)) hδ_nn
            _ = (K + δ) * ‖D‖ * δ := by ring
        calc ‖(A i * D) * (A i - B i)ᴴ + (A i - B i) * (D * (B i)ᴴ)‖
            ≤ _ := norm_add_le _ _
          _ ≤ K * ‖D‖ * δ + (K + δ) * ‖D‖ * δ := add_le_add ht1 ht2
          _ = (2 * K + δ) * ‖D‖ * δ := by ring
    _ = Fintype.card ι * (2 * K + δ) * ‖D‖ * δ := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end KrausConditioning

/-- At dimension `card_n = 1`, `krausConditioningAlpha M 1 card_ι = 1`. -/
@[simp]
theorem krausConditioningAlpha_one (M card_ι : ℕ) :
    krausConditioningAlpha M 1 card_ι = 1 := by
  simp [krausConditioningAlpha_def]

/-- `krausConditioningAlphaGen` is always at least `1`. -/
@[simp]
theorem one_le_krausConditioningAlphaGen (M card_n card_ι : ℕ) :
    1 ≤ krausConditioningAlphaGen M card_n card_ι :=
  le_max_left _ _

end Matrix
