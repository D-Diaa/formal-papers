module

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos

import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Weighted Inner Products, Oblique Projections, and Szyld's Projection Norm Identity

Finite-dimensional real weighted $Q$-inner products, dual $Q^{-1}$-norms, induced weighted operator
norms via Cholesky congruence, Szyld's (2006) oblique projection norm identity
$\|I - P\|_Q = \|P\|_Q$, $Q$-orthonormal bases, $Q$-orthogonal and oblique projections over
`Matrix.IsBiorthogonalPair`, trace tail-sum formulas, and `Fin 2` non-vacuity/sharpness witnesses.

## Main declarations

- `Matrix.qInner`, `Matrix.qNormSq`, `Matrix.qNorm`, `Matrix.qNorm_eq_weightedNorm`,
  `Matrix.abs_qInner_le_qNorm_mul_qNorm`, `Matrix.qNorm_add_le`,
  `Matrix.abs_dotProduct_le_qNorm_mul_qNorm_inv`.
- `Matrix.qOpNormFromTo`, `Matrix.qOpNorm`, `Matrix.qNorm_eq_norm_choleskyUpper`,
  `Matrix.qOpNorm_eq_l2OpNorm_choleskyUpper`, `Matrix.qOpNorm_inv_transpose`.
- `Matrix.qOpNorm_one_sub_le_of_isIdempotentElem`, `Matrix.qOpNorm_one_sub_eq_of_isIdempotentElem`,
  `Matrix.qOpNorm_inv_one_sub_transpose_eq_of_isIdempotentElem`,
  `Matrix.qOpNorm_inv_one_sub_transpose_le_of_isIdempotentElem`.
- `Matrix.isBiorthogonalPair_real_iff`, `Matrix.isBiorthogonalPair_real_comm`,
  `Matrix.IsQOrthonormal`, `Matrix.qOrthProj`, `Matrix.obliqueProj`,
  `Matrix.IsQOrthonormal.qNormSq_pythagorean`, `Matrix.IsQOrthonormal.qNorm_sub_qOrthProj_eq_sInf`,
  `Matrix.IsQOrthonormal.qOpNorm_qOrthProj_eq_one`, `Matrix.obliqueProj_mul_self`,
  `Matrix.one_sub_obliqueProj_mul_one_sub_qOrthProj`, `Matrix.qOpNorm_one_sub_obliqueProj_le`,
  `Matrix.qNormSq_one_sub_qOrthProj_eq_dotProduct`,
  `Matrix.trace_mul_one_sub_qOrthProj_eq_sum_tailEigenvalues`.
- `Matrix.szyld_obliqueProj_witness_fin_two`, `Matrix.isQOrthonormal_pythagorean_witness_fin_two`,
  `Matrix.not_isQOrthonormal_witness_fin_two`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Matrix

/-! ### 1. Weighted $Q$-Inner Product, Squared Norm, Norm, and $Q$/$Q^{-1}$ Duality -/

private lemma isSymm_of_posSemidef {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    Q.IsSymm := by
  change Qᵀ = Q
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.1

section WeightedQInner

variable {n : Type*} [Fintype n]

/-- The weighted bilinear pairing $\langle x, y \rangle_Q = x^{\mathsf{T}} Q y$ on `n → ℝ`. -/
def qInner (Q : Matrix n n ℝ) (x y : n → ℝ) : ℝ := dotProduct x (Q.mulVec y)

/-- Unfolded definition of `Matrix.qInner`. -/
theorem qInner_def (Q : Matrix n n ℝ) (x y : n → ℝ) :
    qInner Q x y = dotProduct x (Q.mulVec y) := by rfl

@[simp, grind =] theorem qInner_one [DecidableEq n] (x y : n → ℝ) :
    qInner (1 : Matrix n n ℝ) x y = dotProduct x y := by rw [qInner_def, one_mulVec]

@[simp, grind =] theorem qInner_zero_left (Q : Matrix n n ℝ) (y : n → ℝ) : qInner Q 0 y = 0 := by
  rw [qInner_def, zero_dotProduct]

@[simp, grind =] theorem qInner_zero_right (Q : Matrix n n ℝ) (x : n → ℝ) : qInner Q x 0 = 0 := by
  rw [qInner_def, mulVec_zero, dotProduct_zero]

theorem qInner_add_left (Q : Matrix n n ℝ) (x y z : n → ℝ) :
    qInner Q (x + y) z = qInner Q x z + qInner Q y z := by
  rw [qInner_def, qInner_def, qInner_def, add_dotProduct]

theorem qInner_add_right (Q : Matrix n n ℝ) (x y z : n → ℝ) :
    qInner Q x (y + z) = qInner Q x y + qInner Q x z := by
  rw [qInner_def, qInner_def, qInner_def, mulVec_add, dotProduct_add]

theorem qInner_sub_left (Q : Matrix n n ℝ) (x y z : n → ℝ) :
    qInner Q (x - y) z = qInner Q x z - qInner Q y z := by
  rw [qInner_def, qInner_def, qInner_def, sub_dotProduct]

theorem qInner_sub_right (Q : Matrix n n ℝ) (x y z : n → ℝ) :
    qInner Q x (y - z) = qInner Q x y - qInner Q x z := by
  rw [qInner_def, qInner_def, qInner_def, mulVec_sub, dotProduct_sub]

theorem qInner_smul_left (Q : Matrix n n ℝ) (c : ℝ) (x y : n → ℝ) :
    qInner Q (c • x) y = c * qInner Q x y := by
  rw [qInner_def, qInner_def, smul_dotProduct, smul_eq_mul]

theorem qInner_smul_right (Q : Matrix n n ℝ) (c : ℝ) (x y : n → ℝ) :
    qInner Q x (c • y) = c * qInner Q x y := by
  rw [qInner_def, qInner_def, mulVec_smul, dotProduct_smul, smul_eq_mul]

@[simp, grind =] theorem qInner_neg_left (Q : Matrix n n ℝ) (x y : n → ℝ) :
    qInner Q (-x) y = -qInner Q x y := by rw [qInner_def, qInner_def, neg_dotProduct]

@[simp, grind =] theorem qInner_neg_right (Q : Matrix n n ℝ) (x y : n → ℝ) :
    qInner Q x (-y) = -qInner Q x y := by rw [qInner_def, qInner_def, mulVec_neg, dotProduct_neg]

/-- Symmetry of `Matrix.qInner` when `Q` is symmetric (`Qᵀ = Q`). -/
theorem qInner_symm {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (x y : n → ℝ) :
    qInner Q x y = qInner Q y x := by
  rw [qInner_def, qInner_def, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hQ.eq]

/-- The squared weighted $Q$-norm $\|x\|_Q^2 = \langle x, x \rangle_Q$ on `n → ℝ`. -/
def qNormSq (Q : Matrix n n ℝ) (x : n → ℝ) : ℝ := qInner Q x x

/-- Unfolded definition of `Matrix.qNormSq`. -/
theorem qNormSq_def (Q : Matrix n n ℝ) (x : n → ℝ) : qNormSq Q x = qInner Q x x := by rfl

@[simp, grind =] theorem qNormSq_one [DecidableEq n] (x : n → ℝ) :
    qNormSq (1 : Matrix n n ℝ) x = dotProduct x x := by rw [qNormSq_def, qInner_one]

@[simp, grind =] theorem qNormSq_zero (Q : Matrix n n ℝ) : qNormSq Q 0 = 0 := by
  rw [qNormSq_def, qInner_zero_left]

@[simp, grind =] theorem qNormSq_neg (Q : Matrix n n ℝ) (x : n → ℝ) :
    qNormSq Q (-x) = qNormSq Q x := by
  rw [qNormSq_def, qInner_neg_left, qInner_neg_right, neg_neg, qNormSq_def]

@[simp, grind =] theorem qNormSq_smul (Q : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    qNormSq Q (c • x) = c ^ 2 * qNormSq Q x := by
  rw [qNormSq_def, qInner_smul_left, qInner_smul_right, qNormSq_def]; ring

/-- Expansion of `qNormSq Q (x + y)` for a symmetric matrix `Q`. -/
theorem qNormSq_add {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (x y : n → ℝ) :
    qNormSq Q (x + y) = qNormSq Q x + 2 * qInner Q x y + qNormSq Q y := by
  rw [qNormSq_def, qInner_add_left, qInner_add_right, qInner_add_right, qInner_symm hQ y x,
    ← qNormSq_def, ← qNormSq_def]; ring

/-- Expansion of `qNormSq Q (x - y)` for a symmetric matrix `Q`. -/
theorem qNormSq_sub {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (x y : n → ℝ) :
    qNormSq Q (x - y) = qNormSq Q x - 2 * qInner Q x y + qNormSq Q y := by
  rw [qNormSq_def, qInner_sub_left, qInner_sub_right, qInner_sub_right, qInner_symm hQ y x,
    ← qNormSq_def, ← qNormSq_def]; ring

/-- Nonnegativity of `qNormSq Q x` for every positive-semidefinite matrix `Q`. -/
theorem qNormSq_nonneg {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (x : n → ℝ) :
    0 ≤ qNormSq Q x := by
  simpa only [qNormSq_def, qInner_def, star_trivial] using hQ.dotProduct_mulVec_nonneg x

/-- Strict positivity of `qNormSq Q x` for `Q.PosDef` and `x ≠ 0`. -/
theorem qNormSq_pos {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < qNormSq Q x := by
  simpa only [qNormSq_def, qInner_def, star_trivial] using hQ.dotProduct_mulVec_pos hx

/-- Definiteness of `qNormSq Q x` for `Q.PosDef`: `qNormSq Q x = 0 ↔ x = 0`. -/
theorem qNormSq_eq_zero_iff {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : n → ℝ} :
    qNormSq Q x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (qNormSq_pos hQ hx).ne' h, fun h ↦ h ▸ qNormSq_zero Q⟩

/-- Parallelogram bound `qNormSq Q (x + y) ≤ 2 * qNormSq Q x + 2 * qNormSq Q y` for
`Q.PosSemidef`. -/
theorem qNormSq_add_le_two_mul {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (x y : n → ℝ) :
    qNormSq Q (x + y) ≤ 2 * qNormSq Q x + 2 * qNormSq Q y := by
  have hsymm : Q.IsSymm := isSymm_of_posSemidef hQ
  have hsub : 0 ≤ qNormSq Q (x - y) := qNormSq_nonneg hQ (x - y)
  rw [qNormSq_sub hsymm] at hsub; rw [qNormSq_add hsymm]; linarith

/-- The weighted $Q$-norm $\|x\|_Q = \sqrt{\langle x, x \rangle_Q}$ on `n → ℝ`. -/
noncomputable def qNorm (Q : Matrix n n ℝ) (x : n → ℝ) : ℝ := Real.sqrt (qNormSq Q x)

/-- Unfolded definition of `Matrix.qNorm`. -/
theorem qNorm_def (Q : Matrix n n ℝ) (x : n → ℝ) : qNorm Q x = Real.sqrt (qNormSq Q x) := by rfl

/-- Bridge between `Matrix.qNorm` on `n → ℝ` and `Matrix.weightedNorm` on `EuclideanSpace ℝ n`. -/
theorem qNorm_eq_weightedNorm [DecidableEq n] (Q : Matrix n n ℝ) (x : n → ℝ) :
    qNorm Q x = weightedNorm Q (WithLp.toLp 2 x) := by
  rw [qNorm_def, weightedNorm_def, qNormSq_def, qInner_def]; congr 1
  simpa only [toEuclideanCLM_apply] using
    (inner_toEuclideanCLM Q (WithLp.toLp 2 x) (WithLp.toLp 2 x)).symm

/-- Nonnegativity of `Matrix.qNorm`. -/
theorem qNorm_nonneg (Q : Matrix n n ℝ) (x : n → ℝ) : 0 ≤ qNorm Q x := Real.sqrt_nonneg _

@[simp, grind =] theorem qNorm_zero (Q : Matrix n n ℝ) : qNorm Q 0 = 0 := by
  rw [qNorm_def, qNormSq_zero, Real.sqrt_zero]

@[simp, grind =] theorem qNorm_neg (Q : Matrix n n ℝ) (x : n → ℝ) : qNorm Q (-x) = qNorm Q x := by
  rw [qNorm_def, qNormSq_neg, qNorm_def]

@[simp, grind =] theorem qNorm_smul (Q : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    qNorm Q (c • x) = |c| * qNorm Q x := by
  rw [qNorm_def, qNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, qNorm_def]

/-- Squared identity `(qNorm Q x) ^ 2 = qNormSq Q x` for every positive-semidefinite `Q`. -/
theorem qNorm_sq {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (x : n → ℝ) :
    qNorm Q x ^ 2 = qNormSq Q x := Real.sq_sqrt (qNormSq_nonneg hQ x)

/-- Definiteness of `qNorm Q x` for `Q.PosDef`: `qNorm Q x = 0 ↔ x = 0`. -/
theorem qNorm_eq_zero_iff {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : n → ℝ} :
    qNorm Q x = 0 ↔ x = 0 := by
  rw [qNorm_def, Real.sqrt_eq_zero (qNormSq_nonneg hQ.posSemidef x), qNormSq_eq_zero_iff hQ]

/-- Strict positivity of `qNorm Q x` for `Q.PosDef` and `x ≠ 0`. -/
theorem qNorm_pos {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < qNorm Q x := lt_of_le_of_ne (qNorm_nonneg Q x) fun h ↦ hx ((qNorm_eq_zero_iff hQ).mp h.symm)

/-- Cauchy–Schwarz inequality $|\langle x, y \rangle_Q| \le \|x\|_Q \|y\|_Q$ for `Q.PosSemidef`. -/
theorem abs_qInner_le_qNorm_mul_qNorm {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (x y : n → ℝ) :
    |qInner Q x y| ≤ qNorm Q x * qNorm Q y := by
  have hsymm : Q.IsSymm := isSymm_of_posSemidef hQ
  have hdisc : qInner Q x y ^ 2 ≤ qNormSq Q x * qNormSq Q y := by
    by_cases hy : qNormSq Q y = 0
    · have h0 : ∀ t : ℝ, 0 ≤ qNormSq Q x + 2 * t * qInner Q x y := fun t ↦ by
        have h := qNormSq_nonneg hQ (x + t • y)
        rw [qNormSq_add hsymm, qInner_smul_right, qNormSq_smul, hy, mul_zero, add_zero] at h
        linarith
      have hzero : qInner Q x y = 0 := by
        by_contra hne
        have hlt := h0 (-(qNormSq Q x + 1) / (2 * qInner Q x y))
        have hmul : 2 * (-(qNormSq Q x + 1) / (2 * qInner Q x y)) * qInner Q x y =
            -(qNormSq Q x + 1) := by field_simp [hne]
        linarith
      rw [hzero, hy]; norm_num
    · have hy_pos : 0 < qNormSq Q y := lt_of_le_of_ne (qNormSq_nonneg hQ y) (Ne.symm hy)
      have h := qNormSq_nonneg hQ (qNormSq Q y • x - qInner Q x y • y)
      rw [qNormSq_sub hsymm, qNormSq_smul, qNormSq_smul, qInner_smul_left, qInner_smul_right] at h
      have hfac : qNormSq Q y * (qNormSq Q x * qNormSq Q y - qInner Q x y ^ 2) ≥ 0 := by nlinarith
      nlinarith
  have hsq : |qInner Q x y| ^ 2 ≤ (qNorm Q x * qNorm Q y) ^ 2 := by
    rw [sq_abs, mul_pow, qNorm_sq hQ, qNorm_sq hQ]; exact hdisc
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (qNorm_nonneg Q x) (qNorm_nonneg Q y))).mp hsq

/-- Triangle inequality $\|x + y\|_Q \le \|x\|_Q + \|y\|_Q$ for every `Q.PosSemidef`. -/
theorem qNorm_add_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (x y : n → ℝ) :
    qNorm Q (x + y) ≤ qNorm Q x + qNorm Q y := by
  have hcs := le_trans (le_abs_self _) (abs_qInner_le_qNorm_mul_qNorm hQ x y)
  refine (sq_le_sq₀ (qNorm_nonneg Q _) (add_nonneg (qNorm_nonneg Q x) (qNorm_nonneg Q y))).mp ?_
  rw [qNorm_sq hQ, qNormSq_add (isSymm_of_posSemidef hQ), add_sq, qNorm_sq hQ, qNorm_sq hQ]
  linarith

/-- Subtractive triangle inequality $\|x - y\|_Q \le \|x\|_Q + \|y\|_Q$ for `Q.PosSemidef`. -/
theorem qNorm_sub_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (x y : n → ℝ) :
    qNorm Q (x - y) ≤ qNorm Q x + qNorm Q y := by
  rw [sub_eq_add_neg, ← qNorm_neg Q y]; exact qNorm_add_le hQ x (-y)

/-- Dual squared-norm identity $\|Q x\|_{Q^{-1}}^2 = \|x\|_Q^2$ for `Q.PosDef`. -/
theorem qNormSq_inv_mulVec [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosDef) (x : n → ℝ) :
    qNormSq Q⁻¹ (Q *ᵥ x) = qNormSq Q x := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  rw [qNormSq_def, qInner_def, qNormSq_def, qInner_def, mulVec_mulVec,
    nonsing_inv_mul Q hdet, one_mulVec, dotProduct_comm]

/-- Dual norm identity $\|Q x\|_{Q^{-1}} = \|x\|_Q$ for `Q.PosDef`. -/
theorem qNorm_inv_mulVec [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosDef) (x : n → ℝ) :
    qNorm Q⁻¹ (Q *ᵥ x) = qNorm Q x := by rw [qNorm_def, qNorm_def, qNormSq_inv_mulVec hQ]

/-- Dual $Q$/$Q^{-1}$ Cauchy–Schwarz bound $|x^{\mathsf{T}} y| \le \|x\|_Q \|y\|_{Q^{-1}}$ for
`Q.PosDef`. -/
theorem abs_dotProduct_le_qNorm_mul_qNorm_inv [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (x y : n → ℝ) : |dotProduct x y| ≤ qNorm Q x * qNorm Q⁻¹ y := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hQinv : Q⁻¹.PosDef := (Matrix.posDef_inv_iff (M := Q)).mpr hQ
  have hQsymm : Q.IsSymm := isSymm_of_posSemidef hQ.posSemidef
  have hpair : dotProduct x y = qInner Q⁻¹ (Q *ᵥ x) y := by
    rw [qInner_def, dotProduct_mulVec, vecMul_mulVec, hQsymm.eq, mul_nonsing_inv Q hdet, vecMul_one]
  rw [hpair, ← qNorm_inv_mulVec hQ x]
  exact abs_qInner_le_qNorm_mul_qNorm hQinv.posSemidef (Q *ᵥ x) y

end WeightedQInner

/-! ### 2. Induced Weighted Operator Norms, Cholesky Congruence, and Szyld's Identity -/

section WeightedOperatorNorm

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Induced rectangular weighted operator norm
$\|A\|_{Q_1 \to Q_2} = \sup \{ \|A x\|_{Q_2} : \|x\|_{Q_1} \le 1 \}$. -/
noncomputable def qOpNormFromTo (Q₁ : Matrix n n ℝ) (Q₂ : Matrix m m ℝ) (A : Matrix m n ℝ) : ℝ :=
  sSup {c : ℝ | ∃ x : n → ℝ, qNorm Q₁ x ≤ 1 ∧ c = qNorm Q₂ (A.mulVec x)}

/-- Unfolded definition of `Matrix.qOpNormFromTo`. -/
theorem qOpNormFromTo_def (Q₁ : Matrix n n ℝ) (Q₂ : Matrix m m ℝ) (A : Matrix m n ℝ) :
    qOpNormFromTo Q₁ Q₂ A =
      sSup {c : ℝ | ∃ x : n → ℝ, qNorm Q₁ x ≤ 1 ∧ c = qNorm Q₂ (A.mulVec x)} := by rfl

private lemma qOpNormFromTo_set_nonempty (Q₁ : Matrix n n ℝ) (Q₂ : Matrix m m ℝ)
    (A : Matrix m n ℝ) :
    {c : ℝ | ∃ x : n → ℝ, qNorm Q₁ x ≤ 1 ∧ c = qNorm Q₂ (A.mulVec x)}.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- Nonnegativity of `Matrix.qOpNormFromTo` (unconditionally for any matrices). -/
theorem qOpNormFromTo_nonneg (Q₁ : Matrix n n ℝ) (Q₂ : Matrix m m ℝ) (A : Matrix m n ℝ) :
    0 ≤ qOpNormFromTo Q₁ Q₂ A :=
  Real.sSup_nonneg fun _ ⟨x, _, hc⟩ ↦ hc ▸ qNorm_nonneg Q₂ (A *ᵥ x)

/-- Boundedness above of `{‖A x‖_{Q₂} | ‖x‖_{Q₁} ≤ 1}` when `Q₁.PosDef` and `Q₂.PosSemidef`. -/
theorem qOpNormFromTo_bddAbove {Q₁ : Matrix n n ℝ} {Q₂ : Matrix m m ℝ}
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosSemidef) (A : Matrix m n ℝ) :
    BddAbove {c : ℝ | ∃ x : n → ℝ, qNorm Q₁ x ≤ 1 ∧ c = qNorm Q₂ (A.mulVec x)} := by
  classical
  obtain ⟨R₁, hR₁⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hQ₁.posSemidef
  have hR₁T : R₁ᵀ * R₁ = Q₁ := by simpa only [conjTranspose_eq_transpose_of_trivial] using hR₁.symm
  have hR₁det : IsUnit R₁.det :=
    (Matrix.isUnit_iff_isUnit_det R₁).mp (hQ₁.isUnit_of_eq_transpose_mul_self hR₁T.symm)
  obtain ⟨R₂, hR₂⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hQ₂
  have hR₂T : R₂ᵀ * R₂ = Q₂ := by simpa only [conjTranspose_eq_transpose_of_trivial] using hR₂.symm
  refine ⟨‖R₂ * A * R₁⁻¹‖, ?_⟩
  rintro c ⟨x, hx, rfl⟩
  have hx1 : ‖R₁.toEuclideanLin (WithLp.toLp 2 x)‖ ≤ 1 := by
    rwa [← weightedNorm_eq_norm_toEuclideanLin hR₁T, ← qNorm_eq_weightedNorm]
  have hAx : qNorm Q₂ (A *ᵥ x) = ‖(R₂ * A * R₁⁻¹).toEuclideanLin
      (R₁.toEuclideanLin (WithLp.toLp 2 x))‖ := by
    rw [qNorm_eq_weightedNorm, weightedNorm_eq_norm_toEuclideanLin hR₂T]
    have hmul : (R₂ * A * R₁⁻¹) * R₁ = R₂ * A := by
      rw [Matrix.mul_assoc, nonsing_inv_mul R₁ hR₁det, Matrix.mul_one]
    congr 1; apply WithLp.ofLp_injective 2; simp only [toLpLin_apply, mulVec_mulVec, hmul]
  rw [hAx]
  exact (norm_toEuclideanLin_le (R₂ * A * R₁⁻¹) _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hx1)

/-- Operator norm action bound $\|A x\|_{Q_2} \le \|A\|_{Q_1 \to Q_2} \|x\|_{Q_1}$ when `Q₁.PosDef`
and `Q₂.PosSemidef`. -/
theorem qNorm_mulVec_le_qOpNormFromTo {Q₁ : Matrix n n ℝ} {Q₂ : Matrix m m ℝ}
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosSemidef) (A : Matrix m n ℝ) (x : n → ℝ) :
    qNorm Q₂ (A.mulVec x) ≤ qOpNormFromTo Q₁ Q₂ A * qNorm Q₁ x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < qNorm Q₁ x := qNorm_pos hQ₁ hx
    set y : n → ℝ := (qNorm Q₁ x)⁻¹ • x
    have hy : qNorm Q₁ y ≤ 1 := by
      rw [qNorm_smul, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hle : qNorm Q₂ (A *ᵥ y) ≤ qOpNormFromTo Q₁ Q₂ A :=
      le_csSup (qOpNormFromTo_bddAbove hQ₁ hQ₂ A) ⟨y, hy, rfl⟩
    rw [show qNorm Q₂ (A *ᵥ y) = (qNorm Q₁ x)⁻¹ * qNorm Q₂ (A *ᵥ x) by
      rw [mulVec_smul, qNorm_smul, abs_inv, abs_of_pos hpos]] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    rw [mul_inv_cancel_left₀ hpos.ne', mul_comm] at hmul; exact hmul

/-- Upper bound criterion for `qOpNormFromTo`: if `0 ≤ c` and
`∀ x, qNorm Q₂ (A *ᵥ x) ≤ c * qNorm Q₁ x`, then `qOpNormFromTo Q₁ Q₂ A ≤ c`. -/
theorem qOpNormFromTo_le_of_forall_le {Q₁ : Matrix n n ℝ} {Q₂ : Matrix m m ℝ} {A : Matrix m n ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : n → ℝ, qNorm Q₂ (A.mulVec x) ≤ c * qNorm Q₁ x) :
    qOpNormFromTo Q₁ Q₂ A ≤ c :=
  csSup_le (qOpNormFromTo_set_nonempty Q₁ Q₂ A) fun _ ⟨x, hx, hc'⟩ ↦
    hc' ▸ (h x).trans (mul_le_of_le_one_right hc hx)

@[simp, grind =] theorem qOpNormFromTo_zero (Q₁ : Matrix n n ℝ) (Q₂ : Matrix m m ℝ) :
    qOpNormFromTo Q₁ Q₂ (0 : Matrix m n ℝ) = 0 :=
  le_antisymm (qOpNormFromTo_le_of_forall_le le_rfl fun _ ↦ by simp)
    (qOpNormFromTo_nonneg Q₁ Q₂ 0)

/-- The induced square weighted operator norm $\|A\|_Q = \|A\|_{Q \to Q}$. -/
noncomputable def qOpNorm (Q : Matrix n n ℝ) (A : Matrix n n ℝ) : ℝ := qOpNormFromTo Q Q A

/-- Unfolded definition of `Matrix.qOpNorm`. -/
theorem qOpNorm_def (Q : Matrix n n ℝ) (A : Matrix n n ℝ) :
    qOpNorm Q A = qOpNormFromTo Q Q A := by rfl

/-- Nonnegativity of `Matrix.qOpNorm`. -/
theorem qOpNorm_nonneg (Q : Matrix n n ℝ) (A : Matrix n n ℝ) : 0 ≤ qOpNorm Q A :=
  qOpNormFromTo_nonneg Q Q A

@[simp, grind =] theorem qOpNorm_zero (Q : Matrix n n ℝ) : qOpNorm Q 0 = 0 :=
  qOpNormFromTo_zero Q Q

/-- Action bound $\|A x\|_Q \le \|A\|_Q \|x\|_Q$ for `Q.PosDef`. -/
theorem qNorm_mulVec_le_qOpNorm {Q : Matrix n n ℝ} (hQ : Q.PosDef) (A : Matrix n n ℝ)
    (x : n → ℝ) : qNorm Q (A.mulVec x) ≤ qOpNorm Q A * qNorm Q x :=
  qNorm_mulVec_le_qOpNormFromTo hQ hQ.posSemidef A x

/-- Upper bound criterion for `qOpNorm`: if `0 ≤ c` and `∀ x, qNorm Q (A *ᵥ x) ≤ c * qNorm Q x`,
then `qOpNorm Q A ≤ c`. -/
theorem qOpNorm_le_of_forall_le {Q : Matrix n n ℝ} {A : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → ℝ, qNorm Q (A.mulVec x) ≤ c * qNorm Q x) : qOpNorm Q A ≤ c :=
  qOpNormFromTo_le_of_forall_le hc h

/-- On a nonempty finite index type with `Q.PosDef`, the identity has unit $Q$-operator norm:
$\|I\|_Q = 1$. -/
theorem qOpNorm_one [DecidableEq n] [Nonempty n] {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    qOpNorm Q 1 = 1 := by
  refine le_antisymm (qOpNorm_le_of_forall_le zero_le_one fun _ ↦ by simp) ?_
  obtain ⟨i⟩ := ‹Nonempty n›
  let e : n → ℝ := Pi.single i (1 : ℝ)
  have he : e ≠ 0 := fun h ↦ (one_ne_zero (α := ℝ)) (by simpa [e] using congr_fun h i)
  have hpos : 0 < qNorm Q e := qNorm_pos hQ he
  have hle := qNorm_mulVec_le_qOpNorm hQ (1 : Matrix n n ℝ) e
  rw [one_mulVec] at hle; nlinarith

/-- Submultiplicativity $\|A B\|_Q \le \|A\|_Q \|B\|_Q$ for `Q.PosDef`. -/
theorem qOpNorm_mul_le {Q : Matrix n n ℝ} (hQ : Q.PosDef) (A B : Matrix n n ℝ) :
    qOpNorm Q (A * B) ≤ qOpNorm Q A * qOpNorm Q B := by
  refine qOpNorm_le_of_forall_le (mul_nonneg (qOpNorm_nonneg Q A) (qOpNorm_nonneg Q B)) fun x ↦ ?_
  rw [← mulVec_mulVec, mul_assoc]
  exact (qNorm_mulVec_le_qOpNorm hQ A (B *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (qNorm_mulVec_le_qOpNorm hQ B x) (qOpNorm_nonneg Q A))

end WeightedOperatorNorm

/-! ### 3. Cholesky Congruence, Dual Transpose Norm, and Szyld's Identity -/

section CholeskyCongruence

variable {n : Type*} [Fintype n]

private lemma qNorm_eq_norm_of_transpose_mul_self [DecidableEq n] {Q R : Matrix n n ℝ}
    (hQR : Rᵀ * R = Q) (x : n → ℝ) : qNorm Q x = ‖R.toEuclideanLin (WithLp.toLp 2 x)‖ := by
  rw [qNorm_eq_weightedNorm, weightedNorm_eq_norm_toEuclideanLin hQR]

private lemma qOpNorm_eq_l2OpNorm_of_transpose_mul_self [DecidableEq n] {Q R : Matrix n n ℝ}
    (hQ : Q.PosDef) (hQR : Rᵀ * R = Q) (A : Matrix n n ℝ) : qOpNorm Q A = ‖R * A * R⁻¹‖ := by
  have hRdet : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det R).mp (hQ.isUnit_of_eq_transpose_mul_self hQR.symm)
  have hmul : (R * A * R⁻¹) * R = R * A := by
    rw [Matrix.mul_assoc, nonsing_inv_mul R hRdet, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · refine qOpNorm_le_of_forall_le (norm_nonneg _) fun x ↦ ?_
    rw [qNorm_eq_norm_of_transpose_mul_self hQR, qNorm_eq_norm_of_transpose_mul_self hQR]
    have hact : R.toEuclideanLin (WithLp.toLp 2 (A *ᵥ x)) =
        (R * A * R⁻¹).toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 x)) := by
      apply WithLp.ofLp_injective 2; simp only [toLpLin_apply, mulVec_mulVec, hmul]
    rw [hact]; exact norm_toEuclideanLin_le (R * A * R⁻¹) _
  · refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le (qOpNorm_nonneg Q A) fun y ↦ ?_
    let x : n → ℝ := R⁻¹ *ᵥ y.ofLp
    have hRx : R.toEuclideanLin (WithLp.toLp 2 x) = y := by
      apply WithLp.ofLp_injective 2
      simp only [x, toLpLin_apply, mulVec_mulVec, mul_nonsing_inv R hRdet, one_mulVec]
    have hRAx : (R * A * R⁻¹).toEuclideanLin y = R.toEuclideanLin (WithLp.toLp 2 (A *ᵥ x)) := by
      apply WithLp.ofLp_injective 2; simp only [x, toLpLin_apply, mulVec_mulVec, Matrix.mul_assoc]
    rw [hRAx, ← qNorm_eq_norm_of_transpose_mul_self hQR,
      ← hRx, ← qNorm_eq_norm_of_transpose_mul_self hQR]
    exact qNorm_mulVec_le_qOpNorm hQ A x

/-- Cholesky norm identity on a finite linear order:
`qNorm Q x = ‖hQ.choleskyUpper.toEuclideanLin (WithLp.toLp 2 x)‖`. -/
theorem qNorm_eq_norm_choleskyUpper [LinearOrder n] {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (x : n → ℝ) : qNorm Q x = ‖hQ.choleskyUpper.toEuclideanLin (WithLp.toLp 2 x)‖ :=
  qNorm_eq_norm_of_transpose_mul_self hQ.transpose_choleskyUpper_mul_self x

/-- Cholesky congruence identity on a finite linear order:
`qOpNorm Q A = ‖(hQ.choleskyUpper * A * hQ.choleskyUpper⁻¹).toEuclideanLin.toContinuousLinearMap‖`
(equivalently `‖hQ.choleskyUpper * A * hQ.choleskyUpper⁻¹‖` in the $\ell_2$ operator norm). -/
theorem qOpNorm_eq_l2OpNorm_choleskyUpper [LinearOrder n] {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (A : Matrix n n ℝ) :
    qOpNorm Q A =
      ‖(hQ.choleskyUpper * A * hQ.choleskyUpper⁻¹).toEuclideanLin.toContinuousLinearMap‖ := by
  simpa only [l2_opNorm_def, LinearEquiv.trans_apply] using
    qOpNorm_eq_l2OpNorm_of_transpose_mul_self hQ hQ.transpose_choleskyUpper_mul_self A

/-- **Dual transpose operator norm identity**: for any `Q.PosDef` and any `A : Matrix n n ℝ`,
$\|A^{\mathsf{T}}\|_{Q^{-1}} = \|A\|_Q$. -/
theorem qOpNorm_inv_transpose [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (A : Matrix n n ℝ) : qOpNorm Q⁻¹ Aᵀ = qOpNorm Q A := by
  obtain ⟨R, hR⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hQ.posSemidef
  have hRT : Rᵀ * R = Q := by simpa only [conjTranspose_eq_transpose_of_trivial] using hR.symm
  have hQinv : Q⁻¹.PosDef := (Matrix.posDef_inv_iff (M := Q)).mpr hQ
  have hS : ((R⁻¹)ᵀ)ᵀ * (R⁻¹)ᵀ = Q⁻¹ := by
    rw [transpose_transpose, ← inv_eq_inv_mul_transpose_of_eq_transpose_mul_self hRT.symm]
  have hSinv : ((R⁻¹)ᵀ)⁻¹ = Rᵀ := by
    rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv R
      ((Matrix.isUnit_iff_isUnit_det R).mp (hQ.isUnit_of_eq_transpose_mul_self hRT.symm))]
  rw [qOpNorm_eq_l2OpNorm_of_transpose_mul_self hQinv hS Aᵀ,
    qOpNorm_eq_l2OpNorm_of_transpose_mul_self hQ hRT A, hSinv]
  have htr : (R * A * R⁻¹)ᵀ = (R⁻¹)ᵀ * Aᵀ * Rᵀ := by
    rw [transpose_mul, transpose_mul, Matrix.mul_assoc]
  rw [← htr, l2_opNorm_transpose]

end CholeskyCongruence

section SzyldIdentity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Szyld's (2006) inequality**: for any `Q.PosDef` and any nonzero idempotent `P * P = P`,
$\|I - P\|_Q \le \|P\|_Q$. -/
theorem qOpNorm_one_sub_le_of_isIdempotentElem {Q P : Matrix n n ℝ} (hQ : Q.PosDef)
    (hP : P * P = P) (hP0 : P ≠ 0) : qOpNorm Q (1 - P) ≤ qOpNorm Q P := by
  have hQsymm : Q.IsSymm := isSymm_of_posSemidef hQ.posSemidef
  have hPge1 : 1 ≤ qOpNorm Q P := by
    have hex : ∃ v : n → ℝ, P *ᵥ v ≠ 0 := by
      by_contra hall; push Not at hall; apply hP0; ext i j
      simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply,
        Pi.zero_apply, Matrix.zero_apply] using congr_fun (hall (Pi.single j (1 : ℝ))) i
    obtain ⟨v, hv⟩ := hex
    have hpos : 0 < qNorm Q (P *ᵥ v) := qNorm_pos hQ hv
    have hle := qNorm_mulVec_le_qOpNorm hQ P (P *ᵥ v)
    rw [mulVec_mulVec, hP] at hle; nlinarith
  refine qOpNorm_le_of_forall_le (qOpNorm_nonneg Q P) fun x ↦ ?_
  set y : n → ℝ := (1 - P) *ᵥ x
  set z : n → ℝ := P *ᵥ x
  have hsum : x = y + z := by simp only [y, z, sub_mulVec, one_mulVec, sub_add_cancel]
  have hPy : P *ᵥ y = 0 := by
    simp only [y, mulVec_mulVec, mul_sub, Matrix.mul_one, hP, sub_self, zero_mulVec]
  have hPz : P *ᵥ z = z := by simp only [z, mulVec_mulVec, hP]
  by_cases hy : y = 0
  · rw [hy, qNorm_zero]; exact mul_nonneg (qOpNorm_nonneg Q P) (qNorm_nonneg Q x)
  · have hy2_pos : 0 < qNormSq Q y := qNormSq_pos hQ hy
    let s : ℝ := -qInner Q y z / qNormSq Q y
    let w : n → ℝ := z + s • y
    have hPw : P *ᵥ w = z := by
      simp only [w, mulVec_add, mulVec_smul, hPz, hPy, smul_zero, add_zero]
    have hbound : qNorm Q z ^ 2 ≤ (qOpNorm Q P * qNorm Q w) ^ 2 := by
      have h1 := qNorm_mulVec_le_qOpNorm hQ P w; rw [hPw] at h1
      exact (sq_le_sq₀ (qNorm_nonneg Q z)
        (mul_nonneg (qOpNorm_nonneg Q P) (qNorm_nonneg Q w))).mpr h1
    rw [mul_pow, qNorm_sq hQ.posSemidef, qNorm_sq hQ.posSemidef] at hbound
    have hw_sq : qNormSq Q w = qNormSq Q z - qInner Q y z ^ 2 / qNormSq Q y := by
      rw [show w = z + s • y from rfl, qNormSq_add hQsymm, qInner_smul_right,
        qInner_symm hQsymm z y, qNormSq_smul]
      dsimp only [s]; field_simp [hy2_pos.ne']; ring
    rw [hw_sq] at hbound
    have hkey : qNormSq Q y * qNormSq Q z ≤
        qOpNorm Q P ^ 2 * (qNormSq Q y * qNormSq Q z - qInner Q y z ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hbound hy2_pos.le
      have hcancel : qNormSq Q y * (qOpNorm Q P ^ 2 * (qNormSq Q z - qInner Q y z ^ 2 /
          qNormSq Q y)) = qOpNorm Q P ^ 2 * (qNormSq Q y * qNormSq Q z - qInner Q y z ^ 2) := by
        field_simp [hy2_pos.ne']
      linarith
    have htarget_sq : qNormSq Q y ≤ qOpNorm Q P ^ 2 * qNormSq Q x := by
      rw [hsum, qNormSq_add hQsymm]
      set a := qNormSq Q y; set b := qNormSq Q z; set c := qInner Q y z; set p := qOpNorm Q P ^ 2
      have hp1 : 1 ≤ p := by dsimp only [p]; nlinarith
      have hkey' : p * c ^ 2 ≤ (p - 1) * (a * b) := by linarith
      have hprod_nonneg : 0 ≤ (p - 1) * a * (p * (a + 2 * c + b) - a) := by
        have h1 : (p - 1) * a * (p * (a + 2 * c + b) - a) =
            ((p - 1) * a + p * c) ^ 2 + p * ((p - 1) * (a * b) - p * c ^ 2) := by ring
        rw [h1]; nlinarith [sq_nonneg ((p - 1) * a + p * c)]
      by_cases hp_eq : p = 1
      · rw [hp_eq] at hkey' ⊢
        have hc0 : c = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c])
        nlinarith [qNormSq_nonneg hQ.posSemidef z]
      · have hpa : 0 < (p - 1) * a :=
          mul_pos (sub_pos.mpr (lt_of_le_of_ne hp1 (Ne.symm hp_eq))) hy2_pos
        nlinarith
    refine (sq_le_sq₀ (qNorm_nonneg Q y)
      (mul_nonneg (qOpNorm_nonneg Q P) (qNorm_nonneg Q x))).mp ?_
    rw [mul_pow, qNorm_sq hQ.posSemidef, qNorm_sq hQ.posSemidef]; exact htarget_sq

/-- **Szyld's (2006) oblique projection norm identity**: for any `Q.PosDef` and any nontrivial
idempotent `P * P = P` (`P ≠ 0`, `P ≠ 1`), $\|I - P\|_Q = \|P\|_Q$. -/
theorem qOpNorm_one_sub_eq_of_isIdempotentElem {Q P : Matrix n n ℝ} (hQ : Q.PosDef)
    (hP : P * P = P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) : qOpNorm Q (1 - P) = qOpNorm Q P := by
  have h1P : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hP]; abel
  refine le_antisymm (qOpNorm_one_sub_le_of_isIdempotentElem hQ hP hP0) ?_
  simpa only [sub_sub_cancel] using
    qOpNorm_one_sub_le_of_isIdempotentElem hQ h1P (sub_ne_zero.mpr hP1.symm)

/-- **Dual Szyld identity**: for `Q.PosDef` and nontrivial idempotent `P * P = P` (`P ≠ 0`,
`P ≠ 1`), $\|I - P^{\mathsf{T}}\|_{Q^{-1}} = \|P\|_Q$. -/
theorem qOpNorm_inv_one_sub_transpose_eq_of_isIdempotentElem {Q P : Matrix n n ℝ} (hQ : Q.PosDef)
    (hP : P * P = P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) : qOpNorm Q⁻¹ (1 - Pᵀ) = qOpNorm Q P := by
  rw [show (1 : Matrix n n ℝ) - Pᵀ = (1 - P)ᵀ by rw [transpose_sub, transpose_one],
    qOpNorm_inv_transpose hQ, qOpNorm_one_sub_eq_of_isIdempotentElem hQ hP hP0 hP1]

/-- **Dual Szyld inequality**: for `Q.PosDef` and nonzero idempotent `P * P = P` (`P ≠ 0`),
$\|I - P^{\mathsf{T}}\|_{Q^{-1}} \le \|P\|_Q$. -/
theorem qOpNorm_inv_one_sub_transpose_le_of_isIdempotentElem {Q P : Matrix n n ℝ} (hQ : Q.PosDef)
    (hP : P * P = P) (hP0 : P ≠ 0) : qOpNorm Q⁻¹ (1 - Pᵀ) ≤ qOpNorm Q P := by
  rw [show (1 : Matrix n n ℝ) - Pᵀ = (1 - P)ᵀ by rw [transpose_sub, transpose_one],
    qOpNorm_inv_transpose hQ]
  exact qOpNorm_one_sub_le_of_isIdempotentElem hQ hP hP0

end SzyldIdentity

/-! ### 4. Real Biorthogonal Bridges, $Q$-Orthonormal Bases, and Projectors -/

section RealBiorthogonalBridges

variable {n r : Type*} [Fintype n] [DecidableEq r]

/-- Over `ℝ`, `Matrix.IsBiorthogonalPair V W` simplifies to `Wᵀ * V = 1`. -/
theorem isBiorthogonalPair_real_iff {V W : Matrix n r ℝ} :
    IsBiorthogonalPair V W ↔ Wᵀ * V = 1 := by
  rw [isBiorthogonalPair_iff, conjTranspose_eq_transpose_of_trivial]

/-- Over `ℝ`, `IsBiorthogonalPair V W` is equivalent to `Vᵀ * W = 1`. -/
theorem isBiorthogonalPair_real_comm {V W : Matrix n r ℝ} :
    IsBiorthogonalPair V W ↔ Vᵀ * W = 1 :=
  isBiorthogonalPair_comm.trans isBiorthogonalPair_real_iff

end RealBiorthogonalBridges

section QOrthonormalDefs

variable {n r : Type*} [Fintype n] [DecidableEq r]

/-- A matrix `V : Matrix n r ℝ` has $Q$-orthonormal columns if $V^{\mathsf{T}} Q V = I_r$. -/
def IsQOrthonormal (Q : Matrix n n ℝ) (V : Matrix n r ℝ) : Prop := Vᵀ * Q * V = 1

/-- Unfolded definition of `Matrix.IsQOrthonormal`. -/
theorem isQOrthonormal_def (Q : Matrix n n ℝ) (V : Matrix n r ℝ) :
    IsQOrthonormal Q V ↔ Vᵀ * Q * V = 1 := by rfl

/-- When `Q` is symmetric and `IsQOrthonormal Q V`, `(V, Q * V)` is a biorthogonal pair. -/
theorem IsQOrthonormal.isBiorthogonalPair_mul_left {Q : Matrix n n ℝ} {V : Matrix n r ℝ}
    (hQ : Q.IsSymm) (hV : IsQOrthonormal Q V) : IsBiorthogonalPair V (Q * V) := by
  rw [isBiorthogonalPair_real_iff, transpose_mul, hQ.eq]; exact hV

end QOrthonormalDefs

section QOrthonormalAndOrthProj

variable {n r : Type*} [Fintype n] [Fintype r]

/-- $Q$-orthonormal columns preserve the inner product:
$\langle V a, V b \rangle_Q = a^{\mathsf{T}} b$. -/
theorem IsQOrthonormal.qInner_mulVec [DecidableEq r] {Q : Matrix n n ℝ} {V : Matrix n r ℝ}
    (hV : IsQOrthonormal Q V) (a b : r → ℝ) : qInner Q (V *ᵥ a) (V *ᵥ b) = dotProduct a b := by
  rw [qInner_def, dotProduct_mulVec, vecMul_mulVec, dotProduct_mulVec, vecMul_vecMul,
    (isQOrthonormal_def Q V).mp hV, vecMul_one]

/-- $Q$-orthonormal columns preserve squared norms: $\|V a\|_Q^2 = a^{\mathsf{T}} a$. -/
theorem IsQOrthonormal.qNormSq_mulVec [DecidableEq r] {Q : Matrix n n ℝ} {V : Matrix n r ℝ}
    (hV : IsQOrthonormal Q V) (a : r → ℝ) : qNormSq Q (V *ᵥ a) = dotProduct a a :=
  hV.qInner_mulVec a a

/-- $Q$-orthonormal columns are isometric from Euclidean `r → ℝ` to `(n → ℝ, ‖·‖_Q)`:
$\|V a\|_Q = \sqrt{a^{\mathsf{T}} a}$. -/
theorem IsQOrthonormal.qNorm_mulVec [DecidableEq r] {Q : Matrix n n ℝ} {V : Matrix n r ℝ}
    (hV : IsQOrthonormal Q V) (a : r → ℝ) : qNorm Q (V *ᵥ a) = Real.sqrt (dotProduct a a) := by
  rw [qNorm_def, hV.qNormSq_mulVec]

/-- Left-multiplication by a $Q$-orthonormal matrix `V` is injective. -/
theorem IsQOrthonormal.mulVec_injective [DecidableEq r] {Q : Matrix n n ℝ} {V : Matrix n r ℝ}
    (hV : IsQOrthonormal Q V) : Function.Injective V.mulVec := fun a b hab ↦ by
  have hmul : (Vᵀ * Q * V) *ᵥ a = (Vᵀ * Q * V) *ᵥ b := by
    rw [← mulVec_mulVec a (Vᵀ * Q) V, ← mulVec_mulVec b (Vᵀ * Q) V, hab]
  simpa only [(isQOrthonormal_def Q V).mp hV, one_mulVec] using hmul

/-- The $Q$-orthogonal projector $\Pi_{V, Q} = V V^{\mathsf{T}} Q$ onto $\mathrm{range}(V)$. -/
def qOrthProj (Q : Matrix n n ℝ) (V : Matrix n r ℝ) : Matrix n n ℝ := V * Vᵀ * Q

/-- Unfolded definition of `Matrix.qOrthProj`. -/
theorem qOrthProj_def (Q : Matrix n n ℝ) (V : Matrix n r ℝ) : qOrthProj Q V = V * Vᵀ * Q := by rfl

/-- Idempotence of the $Q$-orthogonal projector when `IsQOrthonormal Q V`. -/
theorem IsQOrthonormal.qOrthProj_mul_self [DecidableEq r] {Q : Matrix n n ℝ} {V : Matrix n r ℝ}
    (hV : IsQOrthonormal Q V) : qOrthProj Q V * qOrthProj Q V = qOrthProj Q V := by
  rw [qOrthProj_def]
  calc V * Vᵀ * Q * (V * Vᵀ * Q)
      = V * (Vᵀ * Q * V) * Vᵀ * Q := by simp only [Matrix.mul_assoc]
    _ = V * Vᵀ * Q := by rw [(isQOrthonormal_def Q V).mp hV, Matrix.mul_one]

/-- $Q$-self-adjointness of `qOrthProj Q V` when `Q.IsSymm`:
`(qOrthProj Q V)ᵀ * Q = Q * qOrthProj Q V`. -/
theorem qOrthProj_transpose_mul {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (V : Matrix n r ℝ) :
    (qOrthProj Q V)ᵀ * Q = Q * qOrthProj Q V := by
  rw [qOrthProj_def, transpose_mul, transpose_mul, transpose_transpose, hQ.eq]
  simp only [Matrix.mul_assoc]

/-- $Q$-orthogonality of the residual $(I - \Pi_{V, Q}) x$ to every $V a$ when
`IsQOrthonormal Q V`. -/
theorem IsQOrthonormal.qInner_qOrthProj_sub [DecidableEq r] {Q : Matrix n n ℝ} {V : Matrix n r ℝ}
    (hV : IsQOrthonormal Q V) (x : n → ℝ) (a : r → ℝ) :
    qInner Q (V *ᵥ a) (x - qOrthProj Q V *ᵥ x) = 0 := by
  rw [qInner_sub_right, qInner_def, qInner_def, qOrthProj_def,
    mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_mulVec, vecMul_mulVec]
  have h1 : Vᵀ * (Q * (V * Vᵀ * Q)) = Vᵀ * Q := by
    calc Vᵀ * (Q * (V * Vᵀ * Q))
        = (Vᵀ * Q * V) * (Vᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * Q := by rw [(isQOrthonormal_def Q V).mp hV, Matrix.one_mul]
  rw [h1, sub_self]

/-- **Pythagorean decomposition** for a $Q$-orthonormal basis `V`:
$\|x - V a\|_Q^2 = \|x - \Pi_{V, Q} x\|_Q^2 + \|\Pi_{V, Q} x - V a\|_Q^2$. -/
theorem IsQOrthonormal.qNormSq_pythagorean [DecidableEq r] {Q : Matrix n n ℝ} {V : Matrix n r ℝ}
    (hQ : Q.IsSymm) (hV : IsQOrthonormal Q V) (x : n → ℝ) (a : r → ℝ) :
    qNormSq Q (x - V *ᵥ a) =
      qNormSq Q (x - qOrthProj Q V *ᵥ x) + qNormSq Q (qOrthProj Q V *ᵥ x - V *ᵥ a) := by
  have hdiff : x - V *ᵥ a = (x - qOrthProj Q V *ᵥ x) + (qOrthProj Q V *ᵥ x - V *ᵥ a) := by abel
  have hvec : qOrthProj Q V *ᵥ x - V *ᵥ a = V *ᵥ ((Vᵀ * Q) *ᵥ x - a) := by
    rw [qOrthProj_def, Matrix.mul_assoc, ← mulVec_mulVec, mulVec_sub]
  rw [hdiff, qNormSq_add hQ, qInner_symm hQ, hvec, hV.qInner_qOrthProj_sub x _, mul_zero, add_zero]

/-- Best-approximation optimality: `qOrthProj Q V *ᵥ x` minimizes `qNorm Q (x - V *ᵥ a)`
over `a`. -/
theorem IsQOrthonormal.qNorm_sub_qOrthProj_le [DecidableEq r] {Q : Matrix n n ℝ} {V : Matrix n r ℝ}
    (hQ : Q.PosSemidef) (hV : IsQOrthonormal Q V) (x : n → ℝ) (a : r → ℝ) :
    qNorm Q (x - qOrthProj Q V *ᵥ x) ≤ qNorm Q (x - V *ᵥ a) := by
  refine Real.sqrt_le_sqrt ?_; rw [hV.qNormSq_pythagorean (isSymm_of_posSemidef hQ) x a]
  linarith [qNormSq_nonneg hQ (qOrthProj Q V *ᵥ x - V *ᵥ a)]

/-- Exact infimum characterization:
`qNorm Q (x - qOrthProj Q V *ᵥ x) = sInf {c | ∃ a, c = qNorm Q (x - V *ᵥ a)}`. -/
theorem IsQOrthonormal.qNorm_sub_qOrthProj_eq_sInf [DecidableEq r] {Q : Matrix n n ℝ}
    {V : Matrix n r ℝ} (hQ : Q.PosSemidef) (hV : IsQOrthonormal Q V) (x : n → ℝ) :
    qNorm Q (x - qOrthProj Q V *ᵥ x) =
      sInf {c : ℝ | ∃ a : r → ℝ, c = qNorm Q (x - V *ᵥ a)} := by
  have hmem : qNorm Q (x - qOrthProj Q V *ᵥ x) ∈
      {c : ℝ | ∃ a : r → ℝ, c = qNorm Q (x - V *ᵥ a)} :=
    ⟨(Vᵀ * Q) *ᵥ x, by rw [qOrthProj_def, Matrix.mul_assoc, ← mulVec_mulVec]⟩
  exact le_antisymm
    (le_csInf ⟨_, hmem⟩ fun _ ⟨a, ha⟩ ↦ ha ▸ hV.qNorm_sub_qOrthProj_le hQ x a)
    (csInf_le ⟨0, fun _ ⟨_, ha⟩ ↦ ha ▸ qNorm_nonneg Q _⟩ hmem)

/-- Every $Q$-orthogonal projector is a contraction in the $Q$-operator norm:
$\|\Pi_{V, Q}\|_Q \le 1$. -/
theorem IsQOrthonormal.qOpNorm_qOrthProj_le_one [DecidableEq r] {Q : Matrix n n ℝ}
    {V : Matrix n r ℝ} (hQ : Q.PosSemidef) (hV : IsQOrthonormal Q V) :
    qOpNorm Q (qOrthProj Q V) ≤ 1 := by
  refine qOpNorm_le_of_forall_le zero_le_one fun x ↦ ?_
  rw [one_mul]; refine Real.sqrt_le_sqrt ?_
  have hpyth := hV.qNormSq_pythagorean (isSymm_of_posSemidef hQ) x 0
  rw [mulVec_zero, sub_zero, sub_zero] at hpyth
  linarith [qNormSq_nonneg hQ (x - qOrthProj Q V *ᵥ x)]

/-- For a nonempty reduced index type `r` and `Q.PosDef`, a $Q$-orthogonal projector has exact
unit $Q$-operator norm: $\|\Pi_{V, Q}\|_Q = 1$. -/
theorem IsQOrthonormal.qOpNorm_qOrthProj_eq_one [DecidableEq r] [Nonempty r] {Q : Matrix n n ℝ}
    {V : Matrix n r ℝ} (hQ : Q.PosDef) (hV : IsQOrthonormal Q V) :
    qOpNorm Q (qOrthProj Q V) = 1 := by
  refine le_antisymm (hV.qOpNorm_qOrthProj_le_one hQ.posSemidef) ?_
  obtain ⟨i⟩ := ‹Nonempty r›
  let e : r → ℝ := Pi.single i (1 : ℝ)
  have he : e ≠ 0 := fun h ↦ (one_ne_zero (α := ℝ)) (by simpa [e] using congr_fun h i)
  have hVe : V *ᵥ e ≠ 0 := fun h ↦ he (hV.mulVec_injective (by simpa [mulVec_zero] using h))
  have hpos : 0 < qNorm Q (V *ᵥ e) := qNorm_pos hQ hVe
  have hfix : qOrthProj Q V *ᵥ (V *ᵥ e) = V *ᵥ e := by
    rw [qOrthProj_def, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ Q V, (isQOrthonormal_def Q V).mp hV, Matrix.mul_one]
  have hle := qNorm_mulVec_le_qOpNorm hQ (qOrthProj Q V) (V *ᵥ e)
  rw [hfix] at hle; nlinarith

/-- Basis-change invariance of `qOrthProj`: if `V₁, V₂` are both $Q$-orthonormal and `V₁ = V₂ * M`,
then `qOrthProj Q V₁ = qOrthProj Q V₂`. -/
theorem qOrthProj_eq_of_isQOrthonormal_of_eq_mul [DecidableEq r] {Q : Matrix n n ℝ}
    {V₁ V₂ : Matrix n r ℝ} {M : Matrix r r ℝ}
    (hV₁ : IsQOrthonormal Q V₁) (hV₂ : IsQOrthonormal Q V₂) (hM : V₁ = V₂ * M) :
    qOrthProj Q V₁ = qOrthProj Q V₂ := by
  have hMtM : Mᵀ * M = 1 := by
    calc Mᵀ * M
        = Mᵀ * (V₂ᵀ * Q * V₂) * M := by rw [(isQOrthonormal_def Q V₂).mp hV₂, Matrix.mul_one]
      _ = (V₂ * M)ᵀ * Q * (V₂ * M) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← hM, (isQOrthonormal_def Q V₁).mp hV₁]
  rw [qOrthProj_def, qOrthProj_def, hM, transpose_mul]
  calc V₂ * M * (Mᵀ * V₂ᵀ) * Q
      = V₂ * (M * Mᵀ) * V₂ᵀ * Q := by simp only [Matrix.mul_assoc]
    _ = V₂ * V₂ᵀ * Q := by rw [mul_eq_one_comm.mp hMtM, Matrix.mul_one]

end QOrthonormalAndOrthProj

/-! ### 5. Oblique Projectors and Trace Tail-Sum Identities -/

section ObliqueProjDef

variable {n r : Type*} [Fintype r]

/-- The oblique projector $P_{V, W} = V W^{\mathsf{T}}$ associated with a pair `(V, W)`. -/
def obliqueProj (V W : Matrix n r ℝ) : Matrix n n ℝ := V * Wᵀ

/-- Unfolded definition of `Matrix.obliqueProj`. -/
theorem obliqueProj_def (V W : Matrix n r ℝ) : obliqueProj V W = V * Wᵀ := by rfl

end ObliqueProjDef

section ObliqueProjectors

variable {n r : Type*} [Fintype n] [Fintype r]

/-- Idempotence of the oblique projector `obliqueProj V W` for any biorthogonal pair `(V, W)`. -/
theorem obliqueProj_mul_self [DecidableEq r] {V W : Matrix n r ℝ} (hVW : IsBiorthogonalPair V W) :
    obliqueProj V W * obliqueProj V W = obliqueProj V W := by
  rw [obliqueProj_def]
  calc V * Wᵀ * (V * Wᵀ)
      = V * (Wᵀ * V) * Wᵀ := by simp only [Matrix.mul_assoc]
    _ = V * Wᵀ := by rw [isBiorthogonalPair_real_iff.mp hVW, Matrix.mul_one]

/-- Left invariance on the trial basis: `obliqueProj V W * V = V`. -/
theorem obliqueProj_mul_left [DecidableEq r] {V W : Matrix n r ℝ} (hVW : IsBiorthogonalPair V W) :
    obliqueProj V W * V = V := by
  rw [obliqueProj_def, Matrix.mul_assoc, isBiorthogonalPair_real_iff.mp hVW, Matrix.mul_one]

/-- Left-transpose invariance on the test basis: `Wᵀ * obliqueProj V W = Wᵀ`. -/
theorem transpose_mul_obliqueProj [DecidableEq r] {V W : Matrix n r ℝ}
    (hVW : IsBiorthogonalPair V W) : Wᵀ * obliqueProj V W = Wᵀ := by
  rw [obliqueProj_def, ← Matrix.mul_assoc, isBiorthogonalPair_real_iff.mp hVW, Matrix.one_mul]

/-- When `W = Q * V` with `Q.IsSymm`, the oblique projector `obliqueProj V W` coincides with the
$Q$-orthogonal projector `qOrthProj Q V`. -/
theorem obliqueProj_eq_qOrthProj_of_eq_mul {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    {V W : Matrix n r ℝ} (hW : W = Q * V) : obliqueProj V W = qOrthProj Q V := by
  rw [obliqueProj_def, qOrthProj_def, hW, transpose_mul, hQ.eq, Matrix.mul_assoc]

/-- Petrov–Galerkin error factorization: if `IsBiorthogonalPair V W` and `U = V * M` (so
$\mathrm{range}(U) \subseteq \mathrm{range}(V)$), then
$(I - P_{V, W})(I - \Pi_{U, Q}) = I - P_{V, W}$. -/
theorem one_sub_obliqueProj_mul_one_sub_qOrthProj [DecidableEq n] [DecidableEq r]
    {Q : Matrix n n ℝ} {V W U : Matrix n r ℝ} {M : Matrix r r ℝ}
    (hVW : IsBiorthogonalPair V W) (hU : U = V * M) :
    (1 - obliqueProj V W) * (1 - qOrthProj Q U) = 1 - obliqueProj V W := by
  have hPU : obliqueProj V W * U = U := by rw [hU, ← Matrix.mul_assoc, obliqueProj_mul_left hVW]
  have hPPi : obliqueProj V W * qOrthProj Q U = qOrthProj Q U := by
    rw [qOrthProj_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPU]
  rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul, hPPi, sub_self, sub_zero]

/-- Dual Petrov–Galerkin error factorization: if `IsBiorthogonalPair V W` and `U = W * M`, then
$(I - P_{V, W}^{\mathsf{T}})(I - \Pi_{U, Q}) = I - P_{V, W}^{\mathsf{T}}$. -/
theorem one_sub_transpose_obliqueProj_mul_one_sub_qOrthProj [DecidableEq n] [DecidableEq r]
    {Q : Matrix n n ℝ} {V W U : Matrix n r ℝ} {M : Matrix r r ℝ}
    (hVW : IsBiorthogonalPair V W) (hU : U = W * M) :
    (1 - (obliqueProj V W)ᵀ) * (1 - qOrthProj Q U) = 1 - (obliqueProj V W)ᵀ := by
  have htr : (obliqueProj V W)ᵀ = obliqueProj W V := by
    rw [obliqueProj_def, obliqueProj_def, transpose_mul, transpose_transpose]
  rw [htr]
  exact one_sub_obliqueProj_mul_one_sub_qOrthProj (isBiorthogonalPair_comm.mp hVW) hU

/-- When `W = Q * V`, `IsQOrthonormal Q V`, `Q.PosDef`, and `[Nonempty r]`, the oblique projector
has exact unit $Q$-operator norm: $\|P_{V, W}\|_Q = 1$. -/
theorem qOpNorm_obliqueProj_eq_one_of_eq_mul [DecidableEq r] [Nonempty r] {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {V W : Matrix n r ℝ} (hV : IsQOrthonormal Q V) (hW : W = Q * V) :
    qOpNorm Q (obliqueProj V W) = 1 := by
  rw [obliqueProj_eq_qOrthProj_of_eq_mul (isSymm_of_posSemidef hQ.posSemidef) hW]
  exact hV.qOpNorm_qOrthProj_eq_one hQ

/-- **Petrov–Galerkin oblique-projection error bound**: for `Q.PosDef` and a biorthogonal pair
`(V, W)` with `obliqueProj V W ≠ 0`, $\|I - P_{V, W}\|_Q \le \|P_{V, W}\|_Q$. -/
theorem qOpNorm_one_sub_obliqueProj_le [DecidableEq n] [DecidableEq r] {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {V W : Matrix n r ℝ} (hVW : IsBiorthogonalPair V W)
    (hP0 : obliqueProj V W ≠ 0) :
    qOpNorm Q (1 - obliqueProj V W) ≤ qOpNorm Q (obliqueProj V W) :=
  qOpNorm_one_sub_le_of_isIdempotentElem hQ (obliqueProj_mul_self hVW) hP0

end ObliqueProjectors

section ComplementaryTraceTailSum

variable {n r s : Type*} [Fintype n] [Fintype r] [Fintype s]

/-- **Complementary squared-norm decomposition**: if `qOrthProj Q U + qOrthProj Q Utilde = 1` and
`IsQOrthonormal Q Utilde`, then
$\|(I - \Pi_{U, Q}) x\|_Q^2 = ((\tilde{U}^{\mathsf{T}} Q) x)^{\mathsf{T}}
((\tilde{U}^{\mathsf{T}} Q) x)$. -/
theorem qNormSq_one_sub_qOrthProj_eq_dotProduct [DecidableEq n] [DecidableEq s]
    {Q : Matrix n n ℝ} {U : Matrix n r ℝ} {Utilde : Matrix n s ℝ}
    (hcomp : qOrthProj Q U + qOrthProj Q Utilde = 1) (hUt : IsQOrthonormal Q Utilde)
    (x : n → ℝ) :
    qNormSq Q ((1 - qOrthProj Q U) *ᵥ x) =
      dotProduct ((Utildeᵀ * Q) *ᵥ x) ((Utildeᵀ * Q) *ᵥ x) := by
  rw [sub_eq_of_eq_add' hcomp.symm, qOrthProj_def, Matrix.mul_assoc, ← mulVec_mulVec]
  exact hUt.qNormSq_mulVec ((Utildeᵀ * Q) *ᵥ x)

/-- **Trace tail-sum identity**: if `qOrthProj Q U + qOrthProj Q Utilde = 1`,
`IsQOrthonormal Q Utilde`, and `K * Utilde = Utilde * diagonal σ`, then
$\mathrm{tr}(K (I - \Pi_{U, Q})) = \sum_i \sigma_i$. -/
theorem trace_mul_one_sub_qOrthProj_eq_sum_tailEigenvalues [DecidableEq n] [DecidableEq s]
    {Q K : Matrix n n ℝ} {U : Matrix n r ℝ} {Utilde : Matrix n s ℝ} {σ : s → ℝ}
    (hcomp : qOrthProj Q U + qOrthProj Q Utilde = 1) (hUt : IsQOrthonormal Q Utilde)
    (heig : K * Utilde = Utilde * diagonal σ) :
    Matrix.trace (K * (1 - qOrthProj Q U)) = ∑ i : s, σ i := by
  rw [sub_eq_of_eq_add' hcomp.symm, qOrthProj_def]
  calc Matrix.trace (K * (Utilde * Utildeᵀ * Q))
      = Matrix.trace ((K * Utilde) * (Utildeᵀ * Q)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Utilde * diagonal σ) * (Utildeᵀ * Q)) := by rw [heig]
    _ = Matrix.trace (diagonal σ * (Utildeᵀ * Q * Utilde)) := by
        rw [Matrix.mul_assoc Utilde (diagonal σ) (Utildeᵀ * Q), trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace (diagonal σ) := by rw [(isQOrthonormal_def Q Utilde).mp hUt, Matrix.mul_one]
    _ = ∑ i : s, σ i := trace_diagonal σ

end ComplementaryTraceTailSum

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma diag_one_four_ne_one : (Matrix.diagonal (![1, 4] : Fin 2 → ℝ)) ≠ 1 := fun h ↦ by
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h; simp at h11

private lemma diag_one_four_posDef : (Matrix.diagonal (![1, 4] : Fin 2 → ℝ)).PosDef :=
  PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma qNormSq_diag_one_four (v : Fin 2 → ℝ) :
    qNormSq (Matrix.diagonal (![1, 4] : Fin 2 → ℝ)) v = v 0 * v 0 + v 1 * (4 * v 1) := by
  simp only [qNormSq_def, qInner_def, dotProduct, mulVec_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]

/-- **Non-vacuity and sharpness witness for Szyld's identity on `Fin 2`**: with the non-identity
SPD weight $Q = \mathrm{diag}(1, 4)$ and the oblique projector $P = \begin{pmatrix} 1 & 1 \\ 0 & 0
\end{pmatrix}$ (arising from the biorthogonal pair $V = [1, 0]^{\mathsf{T}}$,
$W = [1, 1]^{\mathsf{T}}$), $P^2 = P$, $P \neq 0, I$, $\|P\|_Q > 1$, $\|I - P\|_Q = \|P\|_Q$,
and $\|I - P^{\mathsf{T}}\|_{Q^{-1}} = \|P\|_Q$. -/
theorem szyld_obliqueProj_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := obliqueProj V W
    Q ≠ 1 ∧ Q.PosDef ∧ IsBiorthogonalPair V W ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      1 < qOpNorm Q P ∧ qOpNorm Q (1 - P) = qOpNorm Q P ∧
      qOpNorm Q⁻¹ (1 - Pᵀ) = qOpNorm Q P := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := obliqueProj V W
  have hQ : Q.PosDef := diag_one_four_posDef
  have hVW : IsBiorthogonalPair V W := by
    rw [isBiorthogonalPair_real_iff]; ext i j; fin_cases i; fin_cases j
    simp [V, W, Matrix.mul_apply]
  have hPidem : P * P = P := obliqueProj_mul_self hVW
  have hP0 : P ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [P, obliqueProj_def, V, W, Matrix.mul_apply] at h00
  have hP1 : P ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    simp [P, obliqueProj_def, V, W, Matrix.mul_apply] at h11
  have hgt1 : 1 < qOpNorm Q P := by
    let u : Fin 2 → ℝ := ![4, 1]
    have hqu : qNormSq Q u = 20 := by rw [qNormSq_diag_one_four]; norm_num [u]
    have hPu : P *ᵥ u = ![5, 0] := by
      ext i; fin_cases i <;>
        simp [P, obliqueProj_def, V, W, u, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hqPu : qNormSq Q (P *ᵥ u) = 25 := by rw [hPu, qNormSq_diag_one_four]; norm_num
    have hsq := (sq_le_sq₀ (qNorm_nonneg Q (P *ᵥ u))
      (mul_nonneg (qOpNorm_nonneg Q P) (qNorm_nonneg Q u))).mpr (qNorm_mulVec_le_qOpNorm hQ P u)
    rw [mul_pow, qNorm_sq hQ.posSemidef, qNorm_sq hQ.posSemidef, hqPu, hqu] at hsq
    nlinarith [qOpNorm_nonneg Q P]
  exact ⟨diag_one_four_ne_one, hQ, hVW, hPidem, hP0, hP1, hgt1,
    qOpNorm_one_sub_eq_of_isIdempotentElem hQ hPidem hP0 hP1,
    qOpNorm_inv_one_sub_transpose_eq_of_isIdempotentElem hQ hPidem hP0 hP1⟩

/-- **Non-vacuity witness for `Matrix.IsQOrthonormal` and Pythagorean decomposition on `Fin 2`**:
for the non-identity SPD weight $Q = \mathrm{diag}(1, 4)$ and $V = [0, 1/2]^{\mathsf{T}}$,
`IsQOrthonormal Q V`, `qOpNorm Q (qOrthProj Q V) = 1`, and at $x = [3, 1]^{\mathsf{T}}$,
$a = [4]$, the Pythagorean identity evaluates explicitly to $13 = 9 + 4$. -/
theorem isQOrthonormal_pythagorean_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then (1 / 2 : ℝ) else 0
    let x : Fin 2 → ℝ := ![3, 1]
    let a : Fin 1 → ℝ := ![4]
    Q ≠ 1 ∧ Q.PosDef ∧ IsQOrthonormal Q V ∧ qOpNorm Q (qOrthProj Q V) = 1 ∧
      qNormSq Q (x - V *ᵥ a) = 13 ∧ qNormSq Q (x - qOrthProj Q V *ᵥ x) = 9 ∧
      qNormSq Q (qOrthProj Q V *ᵥ x - V *ᵥ a) = 4 := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then (1 / 2 : ℝ) else 0
  let x : Fin 2 → ℝ := ![3, 1]
  let a : Fin 1 → ℝ := ![4]
  have hQ : Q.PosDef := diag_one_four_posDef
  have hV : IsQOrthonormal Q V := by
    rw [isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j
    simp [Q, V, Matrix.mul_apply]; norm_num
  have hVa : V *ᵥ a = ![0, 2] := by
    ext i; fin_cases i <;> simp [V, a, mulVec, dotProduct]; norm_num
  have hPx : qOrthProj Q V *ᵥ x = ![0, 1] := by
    ext i; fin_cases i <;>
      simp [qOrthProj_def, Q, V, x, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨diag_one_four_ne_one, hQ, hV, hV.qOpNorm_qOrthProj_eq_one hQ, ?_, ?_, ?_⟩
  · rw [hVa, qNormSq_diag_one_four]; norm_num [x]
  · rw [hPx, qNormSq_diag_one_four]; norm_num [x]
  · rw [hPx, hVa, qNormSq_diag_one_four]; norm_num

/-- **Non-tautology witness for `Matrix.IsQOrthonormal` on `Fin 2`**: with the non-identity SPD
weight $Q = \mathrm{diag}(1, 4)$ and $V = [1, 1]^{\mathsf{T}}$,
$(V^{\mathsf{T}} Q V)_{0, 0} = 5 \neq 1$, so `¬ IsQOrthonormal Q V`. -/
theorem not_isQOrthonormal_witness_fin_two :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
      Q.PosDef ∧ Q ≠ 1 ∧ ¬ IsQOrthonormal Q V := by
  refine ⟨Matrix.diagonal ![1, 4], Matrix.of fun _ _ ↦ 1, diag_one_four_posDef,
    diag_one_four_ne_one, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) ((isQOrthonormal_def _ _).mp h)
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end Witnesses

end Matrix
