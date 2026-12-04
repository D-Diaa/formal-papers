module

public import PaperLib.Analysis.Matrix.CongruenceDiag
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Quadratic

/-!
# Complex Hermitian Matrix Pencils, Generalized Rayleigh Quotients, and PSD Cauchy--Schwarz

This module builds on real-valued Hermitian quadratic forms `PaperLib.Matrix.hermQuadForm` (from
`PaperLib.Optimization.Nonconvex.MajorizationMinimization.Quadratic`) to develop congruence and
rank-one trace identities, the positive-semidefinite Hermitian Cauchy--Schwarz inequality,
simultaneous $*$-congruence reduction of complex Hermitian matrix pencils `(A, B)` with
positive-definite metric `B` to $B$-orthonormal generalized eigenbases, two-sided generalized
Rayleigh quotient bounds, exact closed-interval attainment on $\mathbb{C}^n \setminus \{0\}$,
and concrete `Fin 2` non-vacuity and sharpness witnesses.

## Main declarations

- **Hermitian quadratic form identities**: `Matrix.IsHermitian.star_dotProduct_mulVec`,
  `Matrix.hermQuadForm_conjTranspose_mul_mul`, `Matrix.PosDef.hermQuadForm_ne_zero`,
  `Matrix.hermTraceInner_vecMulVec_star`.
- **PSD Hermitian Cauchy--Schwarz**: `Matrix.PosSemidef.norm_dotProduct_mulVec_sq_le`,
  `Matrix.PosSemidef.norm_dotProduct_mulVec_le`.
- **Hermitian pencil eigenpairs and eigenbases**: `Matrix.IsHermPencilEigenpair`,
  `Matrix.IsHermPencilEigenpair.eq_rayleigh_div_of_posDef`, `Matrix.IsHermPencilEigenbasis`,
  `Matrix.IsHermPencilEigenbasis.isUnit`, `Matrix.posDef_of_conjTranspose_mul_mul_eq_one`,
  `Matrix.IsHermPencilEigenbasis.mul_eq_mul_diagonal`,
  `Matrix.IsHermPencilEigenbasis.isHermPencilEigenpair_col`,
  `Matrix.PosDef.exists_isHermPencilEigenbasis`.
- **Generalized Rayleigh quotient bounds and interval attainment**:
  `Matrix.IsHermPencilEigenbasis.minEigenvalue`, `Matrix.IsHermPencilEigenbasis.maxEigenvalue`,
  `Matrix.IsHermPencilEigenbasis.minEigenvalue_mul_le_hermQuadForm`,
  `Matrix.IsHermPencilEigenbasis.hermQuadForm_le_maxEigenvalue_mul`,
  `Matrix.IsHermPencilEigenbasis.minEigenvalue_le_rayleigh`,
  `Matrix.IsHermPencilEigenbasis.rayleigh_le_maxEigenvalue`,
  `Matrix.IsHermPencilEigenbasis.exists_minEigenpair`,
  `Matrix.IsHermPencilEigenbasis.exists_maxEigenpair`,
  `Matrix.IsHermPencilEigenbasis.exists_rayleigh_eq_of_mem_Icc`,
  `Matrix.IsHermPencilEigenbasis.range_rayleigh_eq_Icc`,
  `Matrix.IsHermPencilEigenbasis.nonneg_minEigenvalue_of_posSemidef`,
  `Matrix.IsHermPencilEigenbasis.minEigenvalue_eq_zero_of_exists_ker`.
- **Non-vacuity and sharpness witnesses**: `Matrix.hermitianPencil_fin_two_witness`,
  `Matrix.hermitianPencil_indefinite_sharpness_witness`.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Matrix

open PaperLib.Matrix (hermQuadForm hermQuadForm_def hermQuadForm_one
  hermQuadForm_diagonal hermQuadForm_zero_right)

/-! ### 1. Hermitian Quadratic Forms and Positive-Semidefinite Cauchy--Schwarz -/

section HermQuadForm

variable {n : Type*} [Fintype n]

/-- Conjugate symmetry of sesquilinear pairings for Hermitian matrices:
`star (star u ⬝ᵥ H *ᵥ v) = star v ⬝ᵥ H *ᵥ u`. -/
theorem IsHermitian.star_dotProduct_mulVec {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (u v : n → ℂ) :
    star (star u ⬝ᵥ H *ᵥ v) = star v ⬝ᵥ H *ᵥ u := by
  rw [star_dotProduct, star_star, star_mulVec, hH.eq, Matrix.dotProduct_mulVec]

/-- Congruence transformation law $q_{C^* A C}(w) = q_A(C w)$ for rectangular matrices `C`. -/
theorem hermQuadForm_conjTranspose_mul_mul {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) (C : Matrix m n ℂ) (w : n → ℂ) :
    hermQuadForm (Cᴴ * A * C) w = hermQuadForm A (C *ᵥ w) := by
  have hmul : (Cᴴ * A * C) *ᵥ w = Cᴴ *ᵥ (A *ᵥ (C *ᵥ w)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hquad : star w ⬝ᵥ (Cᴴ * A * C) *ᵥ w = star (C *ᵥ w) ⬝ᵥ A *ᵥ (C *ᵥ w) := by
    rw [hmul, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [hermQuadForm_def, hquad, hermQuadForm_def]

/-- Non-vanishing of `hermQuadForm A v` on nonzero vectors for positive-definite `A`. -/
theorem PosDef.hermQuadForm_ne_zero {A : Matrix n n ℂ} (hA : A.PosDef) {v : n → ℂ} (hv : v ≠ 0) :
    hermQuadForm A v ≠ 0 :=
  (PaperLib.Matrix.PosDef.hermQuadForm_pos hA hv).ne'

/-- Frobenius trace pairing with a rank-one outer product `v v*` equals `hermQuadForm A v`. -/
theorem hermTraceInner_vecMulVec_star (A : Matrix n n ℂ) (v : n → ℂ) :
    hermTraceInner A (Matrix.vecMulVec v (star v)) = hermQuadForm A v := by
  have htr : (A * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ A *ᵥ v := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hermTraceInner_def, htr, hermQuadForm_def]
  rfl

/-- **Hermitian PSD Cauchy--Schwarz inequality (squared form)**: for any positive-semidefinite
Hermitian matrix `H : Matrix n n ℂ` and any `u v : n → ℂ`,
`‖star u ⬝ᵥ H *ᵥ v‖ ^ 2 ≤ hermQuadForm H u * hermQuadForm H v`. -/
theorem PosSemidef.norm_dotProduct_mulVec_sq_le {H : Matrix n n ℂ} (hH : H.PosSemidef)
    (u v : n → ℂ) :
    ‖star u ⬝ᵥ H *ᵥ v‖ ^ 2 ≤ hermQuadForm H u * hermQuadForm H v := by
  set z : ℂ := star u ⬝ᵥ H *ᵥ v
  set a : ℝ := hermQuadForm H u
  set b : ℝ := hermQuadForm H v
  have ha : 0 ≤ a := PaperLib.Matrix.PosSemidef.hermQuadForm_nonneg hH u
  have hb : 0 ≤ b := PaperLib.Matrix.PosSemidef.hermQuadForm_nonneg hH v
  by_cases hz : z = 0
  · rw [hz, norm_zero, sq, zero_mul]
    exact mul_nonneg ha hb
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set ζ : ℂ := star z / (‖z‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
        div_self hz_pos.ne']
    have hζz : ζ * z = (‖z‖ : ℂ) := by
      rw [div_mul_eq_mul_div, mul_comm (star z) z, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
    have hquad_real (t : ℝ) : 0 ≤ a + 2 * ‖z‖ * t + b * t ^ 2 := by
      have hnonneg : 0 ≤ hermQuadForm H (u + ((t : ℂ) * ζ) • v) :=
        PaperLib.Matrix.PosSemidef.hermQuadForm_nonneg hH (u + ((t : ℂ) * ζ) • v)
      have hexp : star (u + ((t : ℂ) * ζ) • v) ⬝ᵥ H *ᵥ (u + ((t : ℂ) * ζ) • v) =
          (star u ⬝ᵥ H *ᵥ u) + ((t : ℂ) * (ζ * z)) + ((t : ℂ) * star (ζ * z)) +
            (((t ^ 2 * ‖ζ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ H *ᵥ v)) := by
        simp only [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
          add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, star_mul]
        rw [← hH.isHermitian.star_dotProduct_mulVec u v]
        simp only [z, Complex.star_def, Complex.conj_ofReal]
        have hconj_sq : (starRingEnd ℂ) ζ * ζ = (‖ζ‖ : ℂ) ^ 2 := by
          rw [mul_comm, Complex.mul_conj']
        push_cast
        linear_combination ((star v ⬝ᵥ H *ᵥ v) * (t : ℂ) ^ 2) * hconj_sq
      have hre : hermQuadForm H (u + ((t : ℂ) * ζ) • v) = a + 2 * ‖z‖ * t + b * t ^ 2 := by
        rw [hermQuadForm_def, hexp, hζz,
          ← PaperLib.Matrix.IsHermitian.ofReal_hermQuadForm_eq hH.isHermitian u,
          ← PaperLib.Matrix.IsHermitian.ofReal_hermQuadForm_eq hH.isHermitian v, hζ_norm]
        simp only [a, b, Complex.coe_algebraMap, Complex.star_def, Complex.conj_ofReal,
          one_pow, mul_one, RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re,
          Complex.re_ofReal_mul]
        ring
      rwa [hre] at hnonneg
    rcases lt_or_ge 0 b with hb_pos | hb_le
    · have hdisc := hquad_real (-‖z‖ / b)
      have hcalc : a + 2 * ‖z‖ * (-‖z‖ / b) + b * (-‖z‖ / b) ^ 2 = a - ‖z‖ ^ 2 / b := by
        field_simp [hb_pos.ne']; ring
      rw [hcalc, sub_nonneg, div_le_iff₀ hb_pos] at hdisc
      exact hdisc
    · have hb0 : b = 0 := le_antisymm hb_le hb
      have hcontra := hquad_real (-(a + 1) / (2 * ‖z‖))
      rw [hb0, zero_mul, add_zero] at hcontra
      have hcalc : a + 2 * ‖z‖ * (-(a + 1) / (2 * ‖z‖)) = -1 := by
        field_simp [hz_pos.ne']; ring
      linarith

/-- **Hermitian PSD Cauchy--Schwarz inequality**: for any positive-semidefinite Hermitian matrix
`H : Matrix n n ℂ` and any `u v : n → ℂ`,
`‖star u ⬝ᵥ H *ᵥ v‖ ≤ Real.sqrt (hermQuadForm H u) * Real.sqrt (hermQuadForm H v)`. -/
theorem PosSemidef.norm_dotProduct_mulVec_le {H : Matrix n n ℂ} (hH : H.PosSemidef)
    (u v : n → ℂ) :
    ‖star u ⬝ᵥ H *ᵥ v‖ ≤ Real.sqrt (hermQuadForm H u) * Real.sqrt (hermQuadForm H v) := by
  rw [← Real.sqrt_mul (PaperLib.Matrix.PosSemidef.hermQuadForm_nonneg hH u)]
  exact Real.le_sqrt_of_sq_le (hH.norm_dotProduct_mulVec_sq_le u v)

end HermQuadForm

/-! ### 2. Hermitian Matrix Pencil Eigenpairs, Eigenbases, and Generalized Rayleigh Quotients -/

section HermitianPencil

variable {n : Type*} [Fintype n]

/-- `IsHermPencilEigenpair A B d v` asserts that `v` is a nonzero right generalized eigenvector of
the complex matrix pencil `(A, B)` with real generalized eigenvalue `d`, satisfying
`A *ᵥ v = (d : ℂ) • (B *ᵥ v)`. -/
def IsHermPencilEigenpair (A B : Matrix n n ℂ) (d : ℝ) (v : n → ℂ) : Prop :=
  v ≠ 0 ∧ A *ᵥ v = (d : ℂ) • (B *ᵥ v)

lemma isHermPencilEigenpair_def (A B : Matrix n n ℂ) (d : ℝ) (v : n → ℂ) :
    IsHermPencilEigenpair A B d v = (v ≠ 0 ∧ A *ᵥ v = (d : ℂ) • (B *ᵥ v)) := rfl

@[simp, grind =]
lemma isHermPencilEigenpair_iff {A B : Matrix n n ℂ} {d : ℝ} {v : n → ℂ} :
    IsHermPencilEigenpair A B d v ↔ v ≠ 0 ∧ A *ᵥ v = (d : ℂ) • (B *ᵥ v) := Iff.rfl

theorem IsHermPencilEigenpair.ne_zero {A B : Matrix n n ℂ} {d : ℝ} {v : n → ℂ}
    (h : IsHermPencilEigenpair A B d v) : v ≠ 0 := h.1

theorem IsHermPencilEigenpair.mulVec_eq {A B : Matrix n n ℂ} {d : ℝ} {v : n → ℂ}
    (h : IsHermPencilEigenpair A B d v) : A *ᵥ v = (d : ℂ) • (B *ᵥ v) := h.2

/-- **Generalized Rayleigh quotient identity**: if `IsHermPencilEigenpair A B d v` and `B.PosDef`,
then `d = hermQuadForm A v / hermQuadForm B v`. -/
theorem IsHermPencilEigenpair.eq_rayleigh_div_of_posDef {A B : Matrix n n ℂ} {d : ℝ} {v : n → ℂ}
    (h : IsHermPencilEigenpair A B d v) (hB : B.PosDef) :
    d = hermQuadForm A v / hermQuadForm B v := by
  have hvB : hermQuadForm B v ≠ 0 := hB.hermQuadForm_ne_zero h.ne_zero
  have hnum : hermQuadForm A v = d * hermQuadForm B v := by
    rw [hermQuadForm_def, h.mulVec_eq, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex,
      Complex.re_ofReal_mul, hermQuadForm_def, RCLike.re_to_complex]
  rw [hnum, mul_div_cancel_right₀ d hvB]

/-- `IsHermPencilEigenbasis A B P d` states that `P` simultaneously $*$-congruence diagonalizes
`(A, B)` as `Pᴴ * B * P = 1` and `Pᴴ * A * P = diagonal (fun i ↦ (d i : ℂ))`. -/
def IsHermPencilEigenbasis [DecidableEq n] (A B P : Matrix n n ℂ) (d : n → ℝ) : Prop :=
  Pᴴ * B * P = 1 ∧ Pᴴ * A * P = diagonal (fun i ↦ (d i : ℂ))

lemma isHermPencilEigenbasis_def [DecidableEq n] (A B P : Matrix n n ℂ) (d : n → ℝ) :
    IsHermPencilEigenbasis A B P d =
      (Pᴴ * B * P = 1 ∧ Pᴴ * A * P = diagonal (fun i ↦ (d i : ℂ))) := rfl

@[simp, grind =]
lemma isHermPencilEigenbasis_iff [DecidableEq n] {A B P : Matrix n n ℂ} {d : n → ℝ} :
    IsHermPencilEigenbasis A B P d ↔
      Pᴴ * B * P = 1 ∧ Pᴴ * A * P = diagonal (fun i ↦ (d i : ℂ)) := Iff.rfl

private lemma isUnit_of_mul_eq_one_comm {R : Type*} [CommRing R] {a b : R} (h : a * b = 1) :
    IsUnit b :=
  ⟨⟨b, a, mul_comm a b ▸ h, h⟩, rfl⟩

/-- Every `B`-orthonormal generalized eigenbasis matrix `P` is invertible. -/
theorem IsHermPencilEigenbasis.isUnit [DecidableEq n] {A B P : Matrix n n ℂ} {d : n → ℝ}
    (h : IsHermPencilEigenbasis A B P d) : IsUnit P :=
  (Matrix.isUnit_iff_isUnit_det P).mpr
    (isUnit_of_mul_eq_one_comm (by rw [← Matrix.det_mul, h.1, Matrix.det_one]))

private lemma isUnit_conjTranspose_of_isUnit [DecidableEq n] {P : Matrix n n ℂ}
    (hP : IsUnit P) : IsUnit Pᴴ :=
  (Matrix.isUnit_iff_isUnit_det Pᴴ).mpr
    (by rw [Matrix.det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det P).mp hP).star)

/-- Any complex matrix `B` satisfying `Pᴴ * B * P = 1` for some `P : Matrix n n ℂ` is Hermitian
positive definite. -/
theorem posDef_of_conjTranspose_mul_mul_eq_one [DecidableEq n] {P B : Matrix n n ℂ}
    (hPBP : Pᴴ * B * P = 1) : B.PosDef := by
  have hP : IsUnit P :=
    (Matrix.isUnit_iff_isUnit_det P).mpr
      (isUnit_of_mul_eq_one_comm (by rw [← Matrix.det_mul, hPBP, Matrix.det_one]))
  have hstar : star P * B * P = 1 := hPBP
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hP).mp (hstar ▸ Matrix.PosDef.one)

/-- Matrix generalized eigenvalue equation `A * P = B * P * diagonal (fun i ↦ (d i : ℂ))`. -/
theorem IsHermPencilEigenbasis.mul_eq_mul_diagonal [DecidableEq n] {A B P : Matrix n n ℂ}
    {d : n → ℝ} (h : IsHermPencilEigenbasis A B P d) :
    A * P = B * P * diagonal (fun i ↦ (d i : ℂ)) := by
  have hPh_unit : IsUnit Pᴴ := isUnit_conjTranspose_of_isUnit h.isUnit
  have hPh_det : IsUnit Pᴴ.det := (Matrix.isUnit_iff_isUnit_det Pᴴ).mp hPh_unit
  calc
    A * P = (Pᴴ⁻¹ * Pᴴ) * (A * P) := by rw [Matrix.nonsing_inv_mul Pᴴ hPh_det, Matrix.one_mul]
    _ = Pᴴ⁻¹ * (Pᴴ * A * P) := by simp only [Matrix.mul_assoc]
    _ = Pᴴ⁻¹ * diagonal (fun i ↦ (d i : ℂ)) := by rw [h.2]
    _ = (Pᴴ⁻¹ * (Pᴴ * B * P)) * diagonal (fun i ↦ (d i : ℂ)) := by
        rw [h.1, Matrix.mul_one]
    _ = ((Pᴴ⁻¹ * Pᴴ) * (B * P)) * diagonal (fun i ↦ (d i : ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = B * P * diagonal (fun i ↦ (d i : ℂ)) := by
        rw [Matrix.nonsing_inv_mul Pᴴ hPh_det, Matrix.one_mul]

private lemma col_eq_mulVec_single [DecidableEq n] (P : Matrix n n ℂ) (k : n) :
    (fun i ↦ P i k) = P *ᵥ Pi.single k 1 := by
  ext i
  simp [Matrix.mulVec_single]

/-- The `k`-th column of a `B`-orthonormal generalized eigenbasis `P` is a `B`-unit generalized
eigenvector of `(A, B)` with eigenvalue `d k`. -/
theorem IsHermPencilEigenbasis.isHermPencilEigenpair_col [DecidableEq n] {A B P : Matrix n n ℂ}
    {d : n → ℝ} (h : IsHermPencilEigenbasis A B P d) (k : n) :
    IsHermPencilEigenpair A B (d k) (fun i ↦ P i k) := by
  have hcol_ne : (fun i ↦ P i k) ≠ 0 := by
    intro h0
    have h1 := congr_fun (congr_fun h.1 k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hzero : (∑ j : n, (Pᴴ * B) k j * P j k) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : P j k = 0 := congr_fun h0 j
      rw [hj, mul_zero]
    exact zero_ne_one (hzero.symm.trans h1)
  refine ⟨hcol_ne, ?_⟩
  rw [col_eq_mulVec_single P k, Matrix.mulVec_mulVec, h.mul_eq_mul_diagonal,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdiag : diagonal (fun i ↦ (d i : ℂ)) *ᵥ Pi.single k (1 : ℂ) =
      (d k : ℂ) • Pi.single k (1 : ℂ) := by
    ext i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [Pi.single_eq_of_ne hik]
  rw [hdiag, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- `B`-quadratic form evaluation on columns of a `B`-orthonormal generalized eigenbasis. -/
theorem IsHermPencilEigenbasis.hermQuadForm_right_col [DecidableEq n] {A B P : Matrix n n ℂ}
    {d : n → ℝ} (h : IsHermPencilEigenbasis A B P d) (k : n) :
    hermQuadForm B (fun i ↦ P i k) = 1 := by
  rw [col_eq_mulVec_single P k, ← hermQuadForm_conjTranspose_mul_mul B P (Pi.single k 1), h.1,
    hermQuadForm_one, Finset.sum_eq_single k (fun _ _ hb ↦ by simp [hb]) (by simp)]
  simp

/-- `A`-quadratic form evaluation on columns of a `B`-orthonormal generalized eigenbasis. -/
theorem IsHermPencilEigenbasis.hermQuadForm_left_col [DecidableEq n] {A B P : Matrix n n ℂ}
    {d : n → ℝ} (h : IsHermPencilEigenbasis A B P d) (k : n) :
    hermQuadForm A (fun i ↦ P i k) = d k := by
  rw [col_eq_mulVec_single P k, ← hermQuadForm_conjTranspose_mul_mul A P (Pi.single k 1), h.2,
    hermQuadForm_diagonal, Finset.sum_eq_single k (fun _ _ hb ↦ by simp [hb]) (by simp)]
  simp [RCLike.re_to_complex]

/-- **Existence of a `B`-orthonormal generalized eigenbasis** for any Hermitian matrix `A` and
positive-definite Hermitian matrix `B`. -/
theorem PosDef.exists_isHermPencilEigenbasis [DecidableEq n] {A B : Matrix n n ℂ}
    (hB : B.PosDef) (hA : A.IsHermitian) :
    ∃ (P : Matrix n n ℂ) (d : n → ℝ), IsHermPencilEigenbasis A B P d := by
  obtain ⟨P, d, _, hPBP, hPAP⟩ := hB.exists_simultaneous_conjTranspose_congruence_diag hA
  exact ⟨P, d, hPBP, hPAP⟩

section RayleighInterval

variable [Nonempty n]

/-- Smallest generalized eigenvalue $\lambda_{\min} = \min_{k \in n} d_k$ of a generalized
eigenbasis. -/
def IsHermPencilEigenbasis.minEigenvalue (d : n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty d

/-- Largest generalized eigenvalue $\lambda_{\max} = \max_{k \in n} d_k$ of a generalized
eigenbasis. -/
def IsHermPencilEigenbasis.maxEigenvalue (d : n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty d

theorem IsHermPencilEigenbasis.minEigenvalue_le (d : n → ℝ) (k : n) :
    IsHermPencilEigenbasis.minEigenvalue d ≤ d k :=
  Finset.inf'_le d (Finset.mem_univ k)

theorem IsHermPencilEigenbasis.le_maxEigenvalue (d : n → ℝ) (k : n) :
    d k ≤ IsHermPencilEigenbasis.maxEigenvalue d :=
  Finset.le_sup' d (Finset.mem_univ k)

theorem IsHermPencilEigenbasis.minEigenvalue_le_maxEigenvalue (d : n → ℝ) :
    IsHermPencilEigenbasis.minEigenvalue d ≤ IsHermPencilEigenbasis.maxEigenvalue d := by
  obtain ⟨k, hk⟩ := Finset.univ_nonempty (α := n)
  exact (Finset.inf'_le d hk).trans (Finset.le_sup' d hk)

variable [DecidableEq n]

omit [Nonempty n] in
private lemma hermQuadForm_right_mulVec_basis {A B P : Matrix n n ℂ} {d : n → ℝ}
    (h : IsHermPencilEigenbasis A B P d) (c : n → ℂ) :
    hermQuadForm B (P *ᵥ c) = ∑ k : n, ‖c k‖ ^ 2 := by
  rw [← hermQuadForm_conjTranspose_mul_mul B P c, h.1, hermQuadForm_one]

omit [Nonempty n] in
private lemma hermQuadForm_left_mulVec_basis {A B P : Matrix n n ℂ} {d : n → ℝ}
    (h : IsHermPencilEigenbasis A B P d) (c : n → ℂ) :
    hermQuadForm A (P *ᵥ c) = ∑ k : n, d k * ‖c k‖ ^ 2 := by
  rw [← hermQuadForm_conjTranspose_mul_mul A P c, h.2, hermQuadForm_diagonal]
  simp [RCLike.re_to_complex]

/-- **Lower Hermitian generalized Rayleigh bound**:
`minEigenvalue d * hermQuadForm B v ≤ hermQuadForm A v` for all `v : n → ℂ`. -/
theorem IsHermPencilEigenbasis.minEigenvalue_mul_le_hermQuadForm {A B P : Matrix n n ℂ}
    {d : n → ℝ} (h : IsHermPencilEigenbasis A B P d) (v : n → ℂ) :
    IsHermPencilEigenbasis.minEigenvalue d * hermQuadForm B v ≤ hermQuadForm A v := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp h.isUnit
  set c : n → ℂ := P⁻¹ *ᵥ v
  have hv : v = P *ᵥ c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_det, Matrix.one_mulVec]
  rw [hv, hermQuadForm_right_mulVec_basis h c, hermQuadForm_left_mulVec_basis h c,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (IsHermPencilEigenbasis.minEigenvalue_le d k) (sq_nonneg _)

/-- **Upper Hermitian generalized Rayleigh bound**:
`hermQuadForm A v ≤ maxEigenvalue d * hermQuadForm B v` for all `v : n → ℂ`. -/
theorem IsHermPencilEigenbasis.hermQuadForm_le_maxEigenvalue_mul {A B P : Matrix n n ℂ}
    {d : n → ℝ} (h : IsHermPencilEigenbasis A B P d) (v : n → ℂ) :
    hermQuadForm A v ≤ IsHermPencilEigenbasis.maxEigenvalue d * hermQuadForm B v := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp h.isUnit
  set c : n → ℂ := P⁻¹ *ᵥ v
  have hv : v = P *ᵥ c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_det, Matrix.one_mulVec]
  rw [hv, hermQuadForm_right_mulVec_basis h c, hermQuadForm_left_mulVec_basis h c,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (IsHermPencilEigenbasis.le_maxEigenvalue d k) (sq_nonneg _)

/-- **Lower Rayleigh quotient bound** for positive-definite `B` and nonzero `v`. -/
theorem IsHermPencilEigenbasis.minEigenvalue_le_rayleigh {A B P : Matrix n n ℂ}
    {d : n → ℝ} (h : IsHermPencilEigenbasis A B P d) (hB : B.PosDef) {v : n → ℂ} (hv : v ≠ 0) :
    IsHermPencilEigenbasis.minEigenvalue d ≤ hermQuadForm A v / hermQuadForm B v :=
  (le_div_iff₀ (PaperLib.Matrix.PosDef.hermQuadForm_pos hB hv)).mpr
    (h.minEigenvalue_mul_le_hermQuadForm v)

/-- **Upper Rayleigh quotient bound** for positive-definite `B` and nonzero `v`. -/
theorem IsHermPencilEigenbasis.rayleigh_le_maxEigenvalue {A B P : Matrix n n ℂ}
    {d : n → ℝ} (h : IsHermPencilEigenbasis A B P d) (hB : B.PosDef) {v : n → ℂ} (hv : v ≠ 0) :
    hermQuadForm A v / hermQuadForm B v ≤ IsHermPencilEigenbasis.maxEigenvalue d :=
  (div_le_iff₀ (PaperLib.Matrix.PosDef.hermQuadForm_pos hB hv)).mpr
    (h.hermQuadForm_le_maxEigenvalue_mul v)

/-- **Attainment of the minimum generalized eigenvalue** at a `B`-unit generalized eigenvector. -/
theorem IsHermPencilEigenbasis.exists_minEigenpair {A B P : Matrix n n ℂ} {d : n → ℝ}
    (h : IsHermPencilEigenbasis A B P d) :
    ∃ v : n → ℂ, IsHermPencilEigenpair A B (IsHermPencilEigenbasis.minEigenvalue d) v ∧
      hermQuadForm B v = 1 ∧ hermQuadForm A v = IsHermPencilEigenbasis.minEigenvalue d := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  have hmin : d k = IsHermPencilEigenbasis.minEigenvalue d := hk.symm
  refine ⟨fun i ↦ P i k, ?_, h.hermQuadForm_right_col k, ?_⟩
  · rw [← hmin]; exact h.isHermPencilEigenpair_col k
  · rw [← hmin]; exact h.hermQuadForm_left_col k

/-- **Attainment of the maximum generalized eigenvalue** at a `B`-unit generalized eigenvector. -/
theorem IsHermPencilEigenbasis.exists_maxEigenpair {A B P : Matrix n n ℂ} {d : n → ℝ}
    (h : IsHermPencilEigenbasis A B P d) :
    ∃ v : n → ℂ, IsHermPencilEigenpair A B (IsHermPencilEigenbasis.maxEigenvalue d) v ∧
      hermQuadForm B v = 1 ∧ hermQuadForm A v = IsHermPencilEigenbasis.maxEigenvalue d := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hmax : d k = IsHermPencilEigenbasis.maxEigenvalue d := hk.symm
  refine ⟨fun i ↦ P i k, ?_, h.hermQuadForm_right_col k, ?_⟩
  · rw [← hmax]; exact h.isHermPencilEigenpair_col k
  · rw [← hmax]; exact h.hermQuadForm_left_col k

/-- **Intermediate value attainment on `[minEigenvalue d, maxEigenvalue d]`**: every value
`t ∈ Set.Icc (minEigenvalue d) (maxEigenvalue d)` is attained as `hermQuadForm A v` for a `B`-unit
vector `v ≠ 0`. -/
theorem IsHermPencilEigenbasis.exists_rayleigh_eq_of_mem_Icc {A B P : Matrix n n ℂ} {d : n → ℝ}
    (h : IsHermPencilEigenbasis A B P d) {t : ℝ}
    (ht : t ∈ Set.Icc (IsHermPencilEigenbasis.minEigenvalue d)
      (IsHermPencilEigenbasis.maxEigenvalue d)) :
    ∃ v : n → ℂ, v ≠ 0 ∧ hermQuadForm B v = 1 ∧ hermQuadForm A v = t ∧
      hermQuadForm A v / hermQuadForm B v = t := by
  obtain ⟨kmin, _, hkmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  obtain ⟨kmax, _, hkmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hkmin' : d kmin = IsHermPencilEigenbasis.minEigenvalue d := hkmin.symm
  have hkmax' : d kmax = IsHermPencilEigenbasis.maxEigenvalue d := hkmax.symm
  rcases eq_or_lt_of_le (IsHermPencilEigenbasis.minEigenvalue_le_maxEigenvalue d) with heq | hlt
  · have htmin : t = IsHermPencilEigenbasis.minEigenvalue d :=
      le_antisymm (ht.2.trans heq.symm.le) ht.1
    subst htmin
    obtain ⟨v, hp, hBv, hAv⟩ := h.exists_minEigenpair
    exact ⟨v, hp.ne_zero, hBv, hAv, by rw [hAv, hBv, div_one]⟩
  · have hne : kmin ≠ kmax := fun hkk ↦ hlt.ne (by rw [← hkmin', hkk, hkmax'])
    set lamMin := IsHermPencilEigenbasis.minEigenvalue d
    set lamMax := IsHermPencilEigenbasis.maxEigenvalue d
    have hdiff : 0 < lamMax - lamMin := sub_pos.mpr hlt
    let w1 : ℝ := (lamMax - t) / (lamMax - lamMin)
    let w2 : ℝ := (t - lamMin) / (lamMax - lamMin)
    let s1 : ℝ := Real.sqrt w1
    let s2 : ℝ := Real.sqrt w2
    let c : n → ℂ := fun k ↦ if k = kmin then (s1 : ℂ) else if k = kmax then (s2 : ℂ) else 0
    have hs1_sq : s1 ^ 2 = w1 := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ht.2) hdiff.le)
    have hs2_sq : s2 ^ 2 = w2 := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ht.1) hdiff.le)
    have hnorm_c : ∀ k : n, ‖c k‖ ^ 2 =
        (if k = kmin then w1 else 0) + (if k = kmax then w2 else 0) := by
      intro k
      by_cases hk1 : k = kmin
      · subst hk1; simp [c, hs1_sq, hne]
      · by_cases hk2 : k = kmax
        · subst hk2; simp [c, hk1, hs2_sq]
        · simp [c, hk1, hk2]
    have hw_sum : w1 + w2 = 1 := by dsimp [w1, w2]; field_simp [hdiff.ne']; ring
    have hw_comb : lamMin * w1 + lamMax * w2 = t := by
      dsimp [w1, w2]; field_simp [hdiff.ne']; ring
    have hBv : hermQuadForm B (P *ᵥ c) = 1 := by
      rw [hermQuadForm_right_mulVec_basis h c]
      simp_rw [hnorm_c]
      rw [Finset.sum_add_distrib]
      simp [hw_sum]
    have hAv : hermQuadForm A (P *ᵥ c) = t := by
      rw [hermQuadForm_left_mulVec_basis h c]
      have hterm : ∀ k : n, d k * ‖c k‖ ^ 2 =
          (if k = kmin then lamMin * w1 else 0) + (if k = kmax then lamMax * w2 else 0) := by
        intro k
        by_cases hk1 : k = kmin
        · subst hk1; rw [hnorm_c]; simp [hkmin', hne]
        · by_cases hk2 : k = kmax
          · subst hk2; rw [hnorm_c]; simp [hk1, hkmax']
          · rw [hnorm_c]; simp [hk1, hk2]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp [hw_comb]
    have hv_ne : P *ᵥ c ≠ 0 := fun h0 ↦ by
      rw [h0, hermQuadForm_zero_right] at hBv
      exact zero_ne_one hBv
    exact ⟨P *ᵥ c, hv_ne, hBv, hAv, by rw [hAv, hBv, div_one]⟩

/-- **Exact closed-interval characterization** of the generalized Rayleigh quotient image on
$\mathbb{C}^n \setminus \{0\}$ for `B.PosDef` and `A.IsHermitian`. -/
theorem IsHermPencilEigenbasis.range_rayleigh_eq_Icc {A B P : Matrix n n ℂ} {d : n → ℝ}
    (h : IsHermPencilEigenbasis A B P d) (hB : B.PosDef) :
    { r : ℝ | ∃ v : n → ℂ, v ≠ 0 ∧ r = hermQuadForm A v / hermQuadForm B v } =
      Set.Icc (IsHermPencilEigenbasis.minEigenvalue d)
        (IsHermPencilEigenbasis.maxEigenvalue d) := by
  ext r
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨h.minEigenvalue_le_rayleigh hB hv, h.rayleigh_le_maxEigenvalue hB hv⟩
  · intro hr
    obtain ⟨v, hv, _, _, hray⟩ := h.exists_rayleigh_eq_of_mem_Icc hr
    exact ⟨v, hv, hray.symm⟩

/-- Nonnegativity of `minEigenvalue d` when `A.PosSemidef`. -/
theorem IsHermPencilEigenbasis.nonneg_minEigenvalue_of_posSemidef {A B P : Matrix n n ℂ}
    {d : n → ℝ} (h : IsHermPencilEigenbasis A B P d) (hA : A.PosSemidef) :
    0 ≤ IsHermPencilEigenbasis.minEigenvalue d := by
  obtain ⟨v, _, _, hAv⟩ := h.exists_minEigenpair
  rw [← hAv]
  exact PaperLib.Matrix.PosSemidef.hermQuadForm_nonneg hA v

/-- If `A.PosSemidef`, `B.PosDef`, and `A` has a nontrivial kernel vector `v₀ ≠ 0`, then
`minEigenvalue d = 0`. -/
theorem IsHermPencilEigenbasis.minEigenvalue_eq_zero_of_exists_ker {A B P : Matrix n n ℂ}
    {d : n → ℝ} (h : IsHermPencilEigenbasis A B P d) (hA : A.PosSemidef) (hB : B.PosDef)
    {v₀ : n → ℂ} (hv₀ : v₀ ≠ 0) (hker : A *ᵥ v₀ = 0) :
    IsHermPencilEigenbasis.minEigenvalue d = 0 := by
  have hle : IsHermPencilEigenbasis.minEigenvalue d ≤ 0 := by
    have hray := h.minEigenvalue_le_rayleigh hB hv₀
    have hq0 : hermQuadForm A v₀ = 0 := by simp [hermQuadForm_def, hker]
    rwa [hq0, zero_div] at hray
  exact le_antisymm hle (h.nonneg_minEigenvalue_of_posSemidef hA)

end RayleighInterval

end HermitianPencil

/-! ### 3. Non-Vacuity and Indefinite Metric Sharpness Witnesses -/

section Witnesses

private noncomputable def invSqrtC (r : ℝ) : ℂ := ((Real.sqrt r)⁻¹ : ℝ)

private lemma star_invSqrtC (r : ℝ) : (starRingEnd ℂ) (invSqrtC r) = invSqrtC r :=
  Complex.conj_ofReal _

private lemma invSqrtC_mul_self (r : ℝ) (hr : 0 < r) :
    invSqrtC r * invSqrtC r = ((r⁻¹ : ℝ) : ℂ) := by
  rw [invSqrtC, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr.le]

private noncomputable def witnessMatA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => Complex.I
    | 1, 0 => -Complex.I
    | 1, 1 => 1

private noncomputable def witnessMatB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => Complex.I
    | 1, 0 => -Complex.I
    | 1, 1 => 2

private noncomputable def witnessMatP : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => invSqrtC 6
    | 0, 1 => invSqrtC 2
    | 1, 0 => -Complex.I * invSqrtC 6
    | 1, 1 => Complex.I * invSqrtC 2

private noncomputable def witnessEigD : Fin 2 → ℝ
  | 0 => 2 / 3
  | 1 => 0

private lemma witness_isHermitian_A : witnessMatA.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMatA]

private lemma mul_apply_fin_two (X Y : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (X * Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma witness_isHermPencilEigenbasis :
    IsHermPencilEigenbasis witnessMatA witnessMatB witnessMatP witnessEigD := by
  have h6 : invSqrtC 6 * invSqrtC 6 = ((1 / 6 : ℝ) : ℂ) := by
    simpa using invSqrtC_mul_self 6 (by norm_num)
  have h2 : invSqrtC 2 * invSqrtC 2 = ((1 / 2 : ℝ) : ℂ) := by
    simpa using invSqrtC_mul_self 2 (by norm_num)
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [mul_apply_fin_two, Matrix.conjTranspose_apply, Matrix.one_apply,
        witnessMatP, witnessMatB, Matrix.of_apply, Complex.star_def, map_neg, map_mul,
        Complex.conj_I, neg_neg, star_invSqrtC]
    · calc
        (invSqrtC 6 * 2 + Complex.I * invSqrtC 6 * -Complex.I) * invSqrtC 6 +
            (invSqrtC 6 * Complex.I + Complex.I * invSqrtC 6 * 2) * (-Complex.I * invSqrtC 6)
          = (invSqrtC 6 * invSqrtC 6) * (2 - Complex.I ^ 2 - Complex.I ^ 2 * 3) := by ring
        _ = ((1 / 6 : ℝ) : ℂ) * 6 := by rw [h6, Complex.I_sq]; norm_num
        _ = 1 := by simp
    · calc
        (invSqrtC 6 * 2 + Complex.I * invSqrtC 6 * -Complex.I) * invSqrtC 2 +
            (invSqrtC 6 * Complex.I + Complex.I * invSqrtC 6 * 2) * (Complex.I * invSqrtC 2)
          = (invSqrtC 6 * invSqrtC 2) * (2 + Complex.I ^ 2 * 2) := by ring
        _ = 0 := by rw [Complex.I_sq]; norm_num
    · calc
        (invSqrtC 2 * 2 + -Complex.I * invSqrtC 2 * -Complex.I) * invSqrtC 6 +
            (invSqrtC 2 * Complex.I + -Complex.I * invSqrtC 2 * 2) * (-Complex.I * invSqrtC 6)
          = (invSqrtC 2 * invSqrtC 6) * (2 + Complex.I ^ 2 * 2) := by ring
        _ = 0 := by rw [Complex.I_sq]; norm_num
    · calc
        (invSqrtC 2 * 2 + -Complex.I * invSqrtC 2 * -Complex.I) * invSqrtC 2 +
            (invSqrtC 2 * Complex.I + -Complex.I * invSqrtC 2 * 2) * (Complex.I * invSqrtC 2)
          = (invSqrtC 2 * invSqrtC 2) * (2 + Complex.I ^ 2 - Complex.I ^ 2) := by ring
        _ = ((1 / 2 : ℝ) : ℂ) * 2 := by rw [h2]; norm_num
        _ = 1 := by simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [mul_apply_fin_two, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        witnessMatP, witnessMatA, witnessEigD, Matrix.of_apply, Complex.star_def, map_neg, map_mul,
        Complex.conj_I, neg_neg, star_invSqrtC]
    · calc
        (invSqrtC 6 * 1 + Complex.I * invSqrtC 6 * -Complex.I) * invSqrtC 6 +
            (invSqrtC 6 * Complex.I + Complex.I * invSqrtC 6 * 1) * (-Complex.I * invSqrtC 6)
          = (invSqrtC 6 * invSqrtC 6) * (1 - Complex.I ^ 2 - Complex.I ^ 2 * 2) := by ring
        _ = ((1 / 6 : ℝ) : ℂ) * 4 := by rw [h6, Complex.I_sq]; norm_num
        _ = ((2 / 3 : ℝ) : ℂ) := by norm_num
    · calc
        (invSqrtC 6 * 1 + Complex.I * invSqrtC 6 * -Complex.I) * invSqrtC 2 +
            (invSqrtC 6 * Complex.I + Complex.I * invSqrtC 6 * 1) * (Complex.I * invSqrtC 2)
          = (invSqrtC 6 * invSqrtC 2) * (1 + Complex.I ^ 2) := by ring
        _ = 0 := by rw [Complex.I_sq]; norm_num
    · calc
        (invSqrtC 2 * 1 + -Complex.I * invSqrtC 2 * -Complex.I) * invSqrtC 6 +
            (invSqrtC 2 * Complex.I + -Complex.I * invSqrtC 2 * 1) * (-Complex.I * invSqrtC 6)
          = (invSqrtC 2 * invSqrtC 6) * (1 + Complex.I ^ 2) := by ring
        _ = 0 := by rw [Complex.I_sq]; norm_num
    · calc
        (invSqrtC 2 * 1 + -Complex.I * invSqrtC 2 * -Complex.I) * invSqrtC 2 +
            (invSqrtC 2 * Complex.I + -Complex.I * invSqrtC 2 * 1) * (Complex.I * invSqrtC 2)
          = (invSqrtC 2 * invSqrtC 2) * (1 + Complex.I ^ 2) := by ring
        _ = 0 := by rw [Complex.I_sq]; norm_num

private lemma witness_posDef_B : witnessMatB.PosDef :=
  posDef_of_conjTranspose_mul_mul_eq_one witness_isHermPencilEigenbasis.1

/-- **Non-vacuity witness**: explicit coupled complex Hermitian `2 × 2` pencil `(A, B)` with
`B.PosDef`, `A.PosSemidef`, nontrivial kernel, and generalized Rayleigh quotient image equal to
`Set.Icc 0 (2 / 3)`. -/
private theorem hermitianPencil_fin_two_witness :
    ∃ (A B P : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℝ),
      B.PosDef ∧ A.PosSemidef ∧ IsHermPencilEigenbasis A B P d ∧
      { r : ℝ | ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ r = hermQuadForm A v / hermQuadForm B v } =
        Set.Icc 0 (2 / 3) := by
  have hbasis := witness_isHermPencilEigenbasis
  have hmin : IsHermPencilEigenbasis.minEigenvalue witnessEigD = 0 := by
    have h0 : IsHermPencilEigenbasis.minEigenvalue witnessEigD ≤ 0 :=
      IsHermPencilEigenbasis.minEigenvalue_le witnessEigD 1
    have hge : 0 ≤ IsHermPencilEigenbasis.minEigenvalue witnessEigD := by
      refine Finset.le_inf' Finset.univ_nonempty witnessEigD fun k _ ↦ ?_
      fin_cases k <;> simp [witnessEigD]; norm_num
    exact le_antisymm h0 hge
  have hmax : IsHermPencilEigenbasis.maxEigenvalue witnessEigD = 2 / 3 := by
    have h0 : 2 / 3 ≤ IsHermPencilEigenbasis.maxEigenvalue witnessEigD :=
      IsHermPencilEigenbasis.le_maxEigenvalue witnessEigD 0
    have hle : IsHermPencilEigenbasis.maxEigenvalue witnessEigD ≤ 2 / 3 := by
      refine Finset.sup'_le Finset.univ_nonempty witnessEigD fun k _ ↦ ?_
      fin_cases k <;> simp [witnessEigD]; norm_num
    exact le_antisymm hle h0
  have hA_psd : witnessMatA.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨witness_isHermitian_A, fun v ↦ ?_⟩
    have hlow := hbasis.minEigenvalue_mul_le_hermQuadForm v
    rw [hmin, zero_mul] at hlow
    have hreal : (hermQuadForm witnessMatA v : ℂ) = star v ⬝ᵥ witnessMatA *ᵥ v :=
      PaperLib.Matrix.IsHermitian.ofReal_hermQuadForm_eq witness_isHermitian_A v
    rw [← hreal, RCLike.nonneg_iff]
    exact ⟨hlow, by simp⟩
  refine ⟨witnessMatA, witnessMatB, witnessMatP, witnessEigD, witness_posDef_B, hA_psd,
    hbasis, ?_⟩
  rw [hbasis.range_rayleigh_eq_Icc witness_posDef_B, hmin, hmax]

/-- **Sharpness counterexample for `B.PosDef`**: when `B = diag(1, -1)` is indefinite and `A = 1`,
the generalized Rayleigh quotient `hermQuadForm A v / hermQuadForm B v` is unbounded above on
`{v : Fin 2 → ℂ | 0 < hermQuadForm B v}`. -/
private theorem hermitianPencil_indefinite_sharpness_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      A.IsHermitian ∧ B.IsHermitian ∧ ¬ B.PosDef ∧
      ∀ M : ℝ, ∃ v : Fin 2 → ℂ, 0 < hermQuadForm B v ∧
        M < hermQuadForm A v / hermQuadForm B v := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  refine ⟨A, B, Matrix.isHermitian_one, ?_, ?_, fun M ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  · intro hB
    have hneg := PaperLib.Matrix.PosDef.hermQuadForm_pos hB (x := ![0, 1]) (fun h0 ↦ by
      have h1 := congr_fun h0 1; simp at h1)
    have hval : hermQuadForm B ![0, 1] = -1 := by
      simp [B, hermQuadForm_diagonal, Fin.sum_univ_two]
    linarith
  · obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1) / 2)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let s : ℝ := Real.sqrt (1 - 1 / ((n : ℝ) + 1))
    let v : Fin 2 → ℂ := ![1, (s : ℂ)]
    have hs_nonneg : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hn1]; linarith
    have hs_sq : s ^ 2 = 1 - 1 / ((n : ℝ) + 1) := Real.sq_sqrt hs_nonneg
    have hBv : hermQuadForm B v = 1 / ((n : ℝ) + 1) := by
      have hdot : star v ⬝ᵥ B *ᵥ v = ((1 - s ^ 2 : ℝ) : ℂ) := by
        simp only [B, v, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.star_def, map_one, Complex.conj_ofReal]
        push_cast; ring
      rw [hermQuadForm_def, hdot, RCLike.re_to_complex, Complex.ofReal_re, hs_sq]
      ring
    have hAv : hermQuadForm A v = 2 - 1 / ((n : ℝ) + 1) := by
      have hdot : star v ⬝ᵥ A *ᵥ v = ((1 + s ^ 2 : ℝ) : ℂ) := by
        simp only [A, v, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.star_def, map_one, Complex.conj_ofReal]
        push_cast; ring
      rw [hermQuadForm_def, hdot, RCLike.re_to_complex, Complex.ofReal_re, hs_sq]
      ring
    have hBv_pos : 0 < hermQuadForm B v := by rw [hBv]; positivity
    refine ⟨v, hBv_pos, ?_⟩
    rw [hAv, hBv, lt_div_iff₀ (by positivity)]
    have hmul : M * (1 / ((n : ℝ) + 1)) < 2 - 1 / ((n : ℝ) + 1) := by
      rw [← sub_pos]
      have heq : 2 - 1 / ((n : ℝ) + 1) - M * (1 / ((n : ℝ) + 1)) =
          (2 * ((n : ℝ) + 1) - (M + 1)) / ((n : ℝ) + 1) := by
        field_simp [hn1.ne']; ring
      rw [heq]
      exact div_pos (by linarith) hn1
    exact hmul

end Witnesses

end Matrix
