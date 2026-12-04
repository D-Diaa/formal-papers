module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.SingularValueCalculus
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Spectral Equivalence, Wielandt Product Positivity, and Loewner Squaring

Reusable matrix-analytic foundations for preconditioned saddle-point and stochastic Galerkin
Schur complements over `ℝ`:

1. **Spectral equivalence & generalized eigenpairs (`Matrix.IsSpectrallyEquiv`,
   `Matrix.IsGenEigenpair`)**: Loewner sandwich relation `a • B ≤ A ∧ A ≤ b • B` (`0 < a`),
   generalized eigenpairs `A *ᵥ v = μ • (B *ᵥ v)` (`v ≠ 0`), Rayleigh enclosure `μ ∈ [a, b]`,
   inversion/transitivity/nonnegative-scaling laws, invertible congruence invariance `Qᵀ * A * Q`
   and `Qᵀ * B * Q`, and additive PSD perturbation `(1 - ε₁)(A + R) ≤ A_r + R ≤ (1 + ε₂)(A + R)`.
2. **Wielandt SPD product positivity and non-commuting Loewner squaring**:
   - Wielandt's angle inequality: for SPD `P, Q` with `δ_P = (κ_P - 1) / (κ_P + 1)`,
     `δ_Q = (κ_Q - 1) / (κ_Q + 1)`, and `δ_P ^ 2 + δ_Q ^ 2 < 1` (equivalently
     `κ_Q < ((√κ_P + 1) / (√κ_P - 1)) ^ 2` when `1 < κ_P`), `P * Q + Q * P` is SPD.
   - Loewner squaring: from `a • B ≤ A ≤ b • B`, the generalized spectrum of
     `(A * W * A, B * W * B)` always lies in
     `[a ^ 2 / κ₂(W^{1/2} B W^{1/2}), b ^ 2 * κ₂(W^{1/2} B W^{1/2})]`, lies in `[a ^ 2, b ^ 2]`
     when `W^{1/2} A W^{1/2}` and `W^{1/2} B W^{1/2}` commute, and admits `Fin 2` separation
     witnesses for both non-commuting Loewner squaring and Wielandt's angle threshold.

## Main declarations

- `Matrix.IsSpectrallyEquiv`, `Matrix.IsGenEigenpair`,
  `Matrix.IsSpectrallyEquiv.mem_Icc_of_isGenEigenpair`,
  `Matrix.IsSpectrallyEquiv.inv_bounds`, `Matrix.IsSpectrallyEquiv.trans`,
  `Matrix.IsSpectrallyEquiv.posDef`, `Matrix.isGenEigenpair_swap_iff`,
  `Matrix.isGenEigenpair_transpose_mul_mul_iff`, `Matrix.IsSpectrallyEquiv.transpose_mul_mul`,
  `Matrix.IsSpectrallyEquiv.add_posSemidef_perturbation`.
- `Matrix.PosDef.isPosDef_mul_add_mul_of_wielandt`, `Matrix.PosDef.spectralCond_lt_of_wielandt`,
  `Matrix.PosDef.posDef_sqrt_mul_mul_sqrt`, `Matrix.PosDef.loewner_square_genEigenpair_mem_Icc`,
  `Matrix.PosDef.loewner_square_genEigenpair_mem_Icc_of_commute`,
  `Matrix.exists_loewner_square_counterexample_fin_two`,
  `Matrix.exists_wielandt_separation_witness_fin_two`.
-/

public section

open scoped InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Spectral Equivalence, Generalized Eigenpairs, Congruence, and Perturbations -/

section SpectralEquivalenceDefs

variable {I : Type*}

/-- Two real square matrices `A, B : Matrix I I ℝ` are **spectrally equivalent** with constants
`0 < a ≤ b` (`Matrix.IsSpectrallyEquiv A B a b`) if `a • B ≤ A` and `A ≤ b • B` in the Loewner
order. -/
def IsSpectrallyEquiv (A B : Matrix I I ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ a • B ≤ A ∧ A ≤ b • B

/-- Definitional expansion of `Matrix.IsSpectrallyEquiv`. -/
theorem isSpectrallyEquiv_def (A B : Matrix I I ℝ) (a b : ℝ) :
    IsSpectrallyEquiv A B a b ↔ 0 < a ∧ a ≤ b ∧ a • B ≤ A ∧ A ≤ b • B :=
  Iff.rfl

/-- Characterization of `Matrix.IsSpectrallyEquiv` in terms of Loewner inequalities. -/
@[simp, grind =]
theorem isSpectrallyEquiv_iff {A B : Matrix I I ℝ} {a b : ℝ} :
    IsSpectrallyEquiv A B a b ↔ 0 < a ∧ a ≤ b ∧ a • B ≤ A ∧ A ≤ b • B :=
  Iff.rfl

/-- Reflexivity of `Matrix.IsSpectrallyEquiv` with constants `(1, 1)`. -/
theorem isSpectrallyEquiv_self (A : Matrix I I ℝ) : IsSpectrallyEquiv A A 1 1 :=
  ⟨one_pos, le_rfl, by simp, by simp⟩

/-- Symmetry of spectral equivalence with inverted constants: if `IsSpectrallyEquiv A B a b`, then
`IsSpectrallyEquiv B A b⁻¹ a⁻¹`. -/
theorem IsSpectrallyEquiv.inv_bounds {A B : Matrix I I ℝ} {a b : ℝ}
    (hAB : IsSpectrallyEquiv A B a b) :
    IsSpectrallyEquiv B A b⁻¹ a⁻¹ := by
  obtain ⟨ha, hab, hlo, hhi⟩ := hAB
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine ⟨inv_pos.mpr hb, (inv_le_inv₀ hb ha).mpr hab, ?_, ?_⟩
  · rw [Matrix.le_iff] at hhi ⊢
    rw [show B - b⁻¹ • A = b⁻¹ • (b • B - A) by
      ext i j; simp [sub_eq_add_neg]; field_simp [hb.ne']]
    exact hhi.smul (inv_nonneg.mpr hb.le)
  · rw [Matrix.le_iff] at hlo ⊢
    rw [show a⁻¹ • A - B = a⁻¹ • (A - a • B) by
      ext i j; simp [sub_eq_add_neg]; field_simp [ha.ne']]
    exact hlo.smul (inv_nonneg.mpr ha.le)

/-- Nonnegative scalar scaling invariance on both arguments of `Matrix.IsSpectrallyEquiv`. -/
theorem IsSpectrallyEquiv.smul_same {A B : Matrix I I ℝ} {a b c : ℝ}
    (hAB : IsSpectrallyEquiv A B a b) (hc : 0 ≤ c) :
    IsSpectrallyEquiv (c • A) (c • B) a b := by
  obtain ⟨ha, hab, hlo, hhi⟩ := hAB
  refine ⟨ha, hab, ?_, ?_⟩
  · rw [Matrix.le_iff] at hlo ⊢
    rw [smul_comm a c B, ← smul_sub]
    exact hlo.smul hc
  · rw [Matrix.le_iff] at hhi ⊢
    rw [smul_comm b c B, ← smul_sub]
    exact hhi.smul hc

/-- Transitivity of `Matrix.IsSpectrallyEquiv` with multiplied constants: if
`IsSpectrallyEquiv A B a₁ b₁` and `IsSpectrallyEquiv B C a₂ b₂`, then
`IsSpectrallyEquiv A C (a₁ * a₂) (b₁ * b₂)`. -/
theorem IsSpectrallyEquiv.trans {A B C : Matrix I I ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hAB : IsSpectrallyEquiv A B a₁ b₁) (hBC : IsSpectrallyEquiv B C a₂ b₂) :
    IsSpectrallyEquiv A C (a₁ * a₂) (b₁ * b₂) := by
  obtain ⟨ha₁, hab₁, hlo₁, hhi₁⟩ := hAB
  obtain ⟨ha₂, hab₂, hlo₂, hhi₂⟩ := hBC
  refine ⟨mul_pos ha₁ ha₂, mul_le_mul hab₁ hab₂ ha₂.le (ha₁.trans_le hab₁).le, ?_, ?_⟩
  · have h1 : (a₁ * a₂) • C ≤ a₁ • B := by
      rw [mul_smul, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hlo₂).smul ha₁.le
    exact h1.trans hlo₁
  · have h2 : b₁ • B ≤ (b₁ * b₂) • C := by
      rw [mul_smul, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hhi₂).smul (ha₁.trans_le hab₁).le
    exact hhi₁.trans h2

/-- Positive definiteness propagates upward across `Matrix.IsSpectrallyEquiv`: if `A` is symmetric,
`B` is positive definite, and `IsSpectrallyEquiv A B a b`, then `A.PosDef`. -/
theorem IsSpectrallyEquiv.posDef [Finite I] {A B : Matrix I I ℝ} {a b : ℝ}
    (hAB : IsSpectrallyEquiv A B a b) (hA : A.IsSymm) (hB : B.PosDef) : A.PosDef := by
  cases nonempty_fintype I
  obtain ⟨ha, _, hlo, _⟩ := hAB
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hA) fun v hv ↦ ?_
  have hvB : 0 < dotProduct v (B *ᵥ v) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv
  have hle : a * dotProduct v (B *ᵥ v) ≤ dotProduct v (A *ᵥ v) := by
    have h := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg v
    rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_nonneg] at h
    exact h
  exact lt_of_lt_of_le (mul_pos ha hvB) hle

section GenEigenpairDefs

variable [Fintype I]

/-- A scalar `μ : ℝ` is a **generalized eigenvalue** of `(A, B)` if there exists a nonzero
vector `v : I → ℝ` satisfying `A *ᵥ v = μ • (B *ᵥ v)`. -/
def IsGenEigenpair (A B : Matrix I I ℝ) (μ : ℝ) (v : I → ℝ) : Prop :=
  v ≠ 0 ∧ A *ᵥ v = μ • (B *ᵥ v)

/-- Definitional expansion of `Matrix.IsGenEigenpair`. -/
theorem isGenEigenpair_def (A B : Matrix I I ℝ) (μ : ℝ) (v : I → ℝ) :
    IsGenEigenpair A B μ v ↔ v ≠ 0 ∧ A *ᵥ v = μ • (B *ᵥ v) :=
  Iff.rfl

/-- Simplification lemma for `Matrix.IsGenEigenpair`. -/
@[simp, grind =]
theorem isGenEigenpair_iff {A B : Matrix I I ℝ} {μ : ℝ} {v : I → ℝ} :
    IsGenEigenpair A B μ v ↔ v ≠ 0 ∧ A *ᵥ v = μ • (B *ᵥ v) :=
  Iff.rfl

/-- Nonzeroness of the eigenvector in `Matrix.IsGenEigenpair`. -/
theorem IsGenEigenpair.ne_zero {A B : Matrix I I ℝ} {μ : ℝ} {v : I → ℝ}
    (hv : IsGenEigenpair A B μ v) : v ≠ 0 :=
  hv.1

/-- Eigenvalue equation `A *ᵥ v = μ • (B *ᵥ v)` of `Matrix.IsGenEigenpair`. -/
theorem IsGenEigenpair.mulVec_eq {A B : Matrix I I ℝ} {μ : ℝ} {v : I → ℝ}
    (hv : IsGenEigenpair A B μ v) : A *ᵥ v = μ • (B *ᵥ v) :=
  hv.2

/-- When `μ ≠ 0`, `IsGenEigenpair A B μ v` is equivalent to `IsGenEigenpair B A μ⁻¹ v`. -/
theorem isGenEigenpair_swap_iff {A B : Matrix I I ℝ} {μ : ℝ} (hμ : μ ≠ 0) (v : I → ℝ) :
    IsGenEigenpair A B μ v ↔ IsGenEigenpair B A μ⁻¹ v := by
  simp only [isGenEigenpair_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [smul_smul, inv_mul_cancel₀ hμ] using (congr_arg (μ⁻¹ • ·) h).symm
  · simpa [smul_smul, mul_inv_cancel₀ hμ] using (congr_arg (μ • ·) h).symm

/-- When `B` is invertible, `IsGenEigenpair A B μ v` is equivalent to `(B⁻¹ * A) *ᵥ v = μ • v`. -/
theorem isGenEigenpair_inv_mul_iff [DecidableEq I] {A B : Matrix I I ℝ} (hB : IsUnit B)
    (μ : ℝ) (v : I → ℝ) :
    IsGenEigenpair A B μ v ↔ IsGenEigenpair (B⁻¹ * A) 1 μ v := by
  have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
  simp only [isGenEigenpair_iff, one_mulVec]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congr_arg (B⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul B hdet, one_mulVec] at h'
  · have h' := congr_arg (B *ᵥ ·) h
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv B hdet, Matrix.one_mul,
      mulVec_smul] at h'

end GenEigenpairDefs

end SpectralEquivalenceDefs

section SpectralEquivalenceProps

variable {I : Type*} [Fintype I]

private lemma dotProduct_mulVec_le_of_loewner {X Y : Matrix I I ℝ} (hXY : X ≤ Y) (v : I → ℝ) :
    dotProduct v (X *ᵥ v) ≤ dotProduct v (Y *ᵥ v) := by
  have h := (Matrix.le_iff.mp hXY).dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at h
  exact h

/-- If `IsSpectrallyEquiv A B a b` and `B` is positive definite, then every generalized eigenvalue
`μ` of `(A, B)` satisfies `μ ∈ Set.Icc a b`. -/
theorem IsSpectrallyEquiv.mem_Icc_of_isGenEigenpair {A B : Matrix I I ℝ} {a b : ℝ}
    (hAB : IsSpectrallyEquiv A B a b) (hB : B.PosDef) {μ : ℝ} {v : I → ℝ}
    (hv : IsGenEigenpair A B μ v) :
    μ ∈ Set.Icc a b := by
  obtain ⟨_, _, hlo, hhi⟩ := hAB
  obtain ⟨hv_ne, heig⟩ := hv
  have hq : 0 < dotProduct v (B *ᵥ v) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv_ne
  have h1 := dotProduct_mulVec_le_of_loewner hlo v
  have h2 := dotProduct_mulVec_le_of_loewner hhi v
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2
  rw [heig, dotProduct_smul, smul_eq_mul] at h1 h2
  exact ⟨le_of_mul_le_mul_right h1 hq, le_of_mul_le_mul_right h2 hq⟩

/-- Under `IsSpectrallyEquiv A B a b` and `B.PosDef`, any ordinary eigenpair of `B⁻¹ * A` lies in
`Set.Icc a b`. -/
theorem IsSpectrallyEquiv.inv_mul_eigenvalue_mem_Icc [DecidableEq I] {A B : Matrix I I ℝ}
    {a b : ℝ} (hAB : IsSpectrallyEquiv A B a b) (hB : B.PosDef) {μ : ℝ} {v : I → ℝ}
    (hv : v ≠ 0) (heig : (B⁻¹ * A) *ᵥ v = μ • v) :
    μ ∈ Set.Icc a b :=
  hAB.mem_Icc_of_isGenEigenpair hB
    ((isGenEigenpair_inv_mul_iff hB.isUnit μ v).mpr ⟨hv, by simpa only [one_mulVec] using heig⟩)

/-- **Congruence invariance of generalized eigenpairs**: for any invertible `Q : Matrix I I ℝ`,
`μ` is a generalized eigenvalue of `(A, B)` iff `μ` is a generalized eigenvalue of
`(Qᵀ * A * Q, Qᵀ * B * Q)`. -/
theorem isGenEigenpair_transpose_mul_mul_iff [DecidableEq I] {A B Q : Matrix I I ℝ}
    (hQ : IsUnit Q) (μ : ℝ) :
    (∃ v, IsGenEigenpair A B μ v) ↔ ∃ y, IsGenEigenpair (Qᵀ * A * Q) (Qᵀ * B * Q) μ y := by
  have hdet : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQ
  have hQt_inj : Function.Injective Qᵀ.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_transpose (A := Q)).mpr hQ)
  constructor
  · rintro ⟨v, hv, heig⟩
    refine ⟨Q⁻¹ *ᵥ v, fun h0 ↦ hv ?_, ?_⟩
    · have h := congr_arg (Q *ᵥ ·) h0
      rwa [mulVec_mulVec, mul_nonsing_inv Q hdet, one_mulVec, mulVec_zero] at h
    · have hQv : Q *ᵥ (Q⁻¹ *ᵥ v) = v := by
        rw [mulVec_mulVec, mul_nonsing_inv Q hdet, one_mulVec]
      simp only [Matrix.mul_assoc, ← mulVec_mulVec, hQv]
      rw [heig, mulVec_smul]
  · rintro ⟨y, hy, heig⟩
    refine ⟨Q *ᵥ y, fun h0 ↦ hy ?_, ?_⟩
    · have h := congr_arg (Q⁻¹ *ᵥ ·) h0
      rwa [mulVec_mulVec, nonsing_inv_mul Q hdet, one_mulVec, mulVec_zero] at h
    · apply hQt_inj
      rw [mulVec_smul]
      simpa only [Matrix.mul_assoc, ← mulVec_mulVec] using heig

/-- Spectral equivalence `IsSpectrallyEquiv A B a b` is preserved under congruence by any matrix
`Q : Matrix I I ℝ`. -/
theorem IsSpectrallyEquiv.transpose_mul_mul {A B : Matrix I I ℝ} {a b : ℝ}
    (hAB : IsSpectrallyEquiv A B a b) (Q : Matrix I I ℝ) :
    IsSpectrallyEquiv (Qᵀ * A * Q) (Qᵀ * B * Q) a b := by
  obtain ⟨ha, hab, hlo, hhi⟩ := hAB
  refine ⟨ha, hab, ?_, ?_⟩
  · rw [Matrix.le_iff] at hlo ⊢
    have hdiff : Qᵀ * A * Q - a • (Qᵀ * B * Q) = Qᴴ * (A - a • B) * Q := by
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hdiff]
    exact hlo.conjTranspose_mul_mul_same Q
  · rw [Matrix.le_iff] at hhi ⊢
    have hdiff : b • (Qᵀ * B * Q) - Qᵀ * A * Q = Qᴴ * (b • B - A) * Q := by
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hdiff]
    exact hhi.conjTranspose_mul_mul_same Q

omit [Fintype I] in
/-- **Additive PSD matrix perturbation**: if `(1 - ε₁) • A ≤ A_r ≤ (1 + ε₂) • A` with
`0 ≤ ε₁ < 1`, `0 ≤ ε₂`, `A.PosDef`, and `R.PosSemidef`, then `(A + R).PosDef` and
`IsSpectrallyEquiv (A_r + R) (A + R) (1 - ε₁) (1 + ε₂)`. -/
theorem IsSpectrallyEquiv.add_posSemidef_perturbation {A A_r R : Matrix I I ℝ}
    {ε₁ ε₂ : ℝ} (hε₁_nn : 0 ≤ ε₁) (hε₁ : ε₁ < 1) (hε₂_nn : 0 ≤ ε₂) (hA : A.PosDef)
    (hR : R.PosSemidef) (hlo : (1 - ε₁) • A ≤ A_r) (hhi : A_r ≤ (1 + ε₂) • A) :
    (A + R).PosDef ∧ IsSpectrallyEquiv (A_r + R) (A + R) (1 - ε₁) (1 + ε₂) := by
  refine ⟨hA.add_posSemidef hR, sub_pos.mpr hε₁, by linarith, ?_, ?_⟩
  · rw [Matrix.le_iff] at hlo ⊢
    have hdiff : (A_r + R) - (1 - ε₁) • (A + R) = (A_r - (1 - ε₁) • A) + ε₁ • R := by
      rw [smul_add]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    exact hlo.add (hR.smul hε₁_nn)
  · rw [Matrix.le_iff] at hhi ⊢
    have hdiff : (1 + ε₂) • (A + R) - (A_r + R) = ((1 + ε₂) • A - A_r) + ε₂ • R := by
      rw [smul_add]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    exact hhi.add (hR.smul hε₂_nn)

/-- Generalized eigenvalue corollary of `IsSpectrallyEquiv.add_posSemidef_perturbation`. -/
theorem isGenEigenpair_add_posSemidef_mem_Icc {A A_r R : Matrix I I ℝ}
    {ε₁ ε₂ : ℝ} (hε₁_nn : 0 ≤ ε₁) (hε₁ : ε₁ < 1) (hε₂_nn : 0 ≤ ε₂) (hA : A.PosDef)
    (hR : R.PosSemidef) (hlo : (1 - ε₁) • A ≤ A_r) (hhi : A_r ≤ (1 + ε₂) • A)
    {μ : ℝ} {v : I → ℝ} (hv : IsGenEigenpair (A_r + R) (A + R) μ v) :
    μ ∈ Set.Icc (1 - ε₁) (1 + ε₂) :=
  have ⟨hAR, hspec⟩ :=
    IsSpectrallyEquiv.add_posSemidef_perturbation hε₁_nn hε₁ hε₂_nn hA hR hlo hhi
  hspec.mem_Icc_of_isGenEigenpair hAR hv

end SpectralEquivalenceProps

/-! ### 2. Wielandt SPD Product Positivity and Non-Commuting Loewner Squaring -/

section WielandtAndLoewnerSquaring

private lemma l2_opNorm_sub_one_le_of_isSymm_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : (1 - δ) • (1 : Matrix n n ℝ) ≤ A) (hhi : A ≤ (1 + δ) • (1 : Matrix n n ℝ)) :
    ∀ x : EuclideanSpace ℝ n, ‖(A - 1).toEuclideanLin x‖ ≤ δ * ‖x‖ := by
  intro x
  have hB : (A - 1).IsSymm := hA.sub isSymm_one
  have hB_lo : (-δ) • (1 : Matrix n n ℝ) ≤ A - 1 := by
    rw [Matrix.le_iff] at hlo ⊢
    convert hlo using 1
    ext i j; simp [sub_eq_add_neg]; ring
  have hB_hi : A - 1 ≤ δ • (1 : Matrix n n ℝ) := by
    rw [Matrix.le_iff] at hhi ⊢
    convert hhi using 1
    ext i j; simp [sub_eq_add_neg]; ring
  have hmin : -δ ≤ hB.minEigenvalue := by
    by_cases hn : IsEmpty n
    · rw [IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]; linarith
    have : Nonempty n := not_isEmpty_iff.mp hn
    refine hB.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    have h := (Matrix.le_iff.mp hB_lo).dotProduct_mulVec_nonneg c
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at h
    exact h
  have hmax : hB.maxEigenvalue ≤ δ := by
    by_cases hn : IsEmpty n
    · rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]; exact hδ
    have : Nonempty n := not_isEmpty_iff.mp hn
    refine hB.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    have h := (Matrix.le_iff.mp hB_hi).dotProduct_mulVec_nonneg c
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at h
    exact h
  let hH := isHermitian_iff_isSymm.mpr hB
  let b := hH.eigenvectorBasis
  have hnorm_sq : ‖(A - 1).toEuclideanLin x‖ ^ 2 ≤ (δ * ‖x‖) ^ 2 := by
    have hx_norm : ‖x‖ ^ 2 = ∑ i, (b.repr x i) ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
    have hrepr : ∀ i, b.repr ((A - 1).toEuclideanLin x) i = hH.eigenvalues i * b.repr x i := by
      intro i
      rw [b.repr_apply_apply, b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      dsimp only [toEuclideanLin, toLpLin_apply]
      rw [← hB.dotProduct_mulVec_comm, hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul,
        dotProduct_comm, mul_comm]
    have hBx_sq : ‖(A - 1).toEuclideanLin x‖ ^ 2 =
        ∑ i, hH.eigenvalues i ^ 2 * (b.repr x i) ^ 2 := by
      rw [← b.repr.norm_map ((A - 1).toEuclideanLin x), EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrepr i, mul_pow]
    rw [hBx_sq, mul_pow, hx_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have heig_mem : hH.eigenvalues i ∈ Set.Icc hB.minEigenvalue hB.maxEigenvalue := by
      refine ⟨?_, ?_⟩
      · rw [IsSymm.minEigenvalue_def]; exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
      · rw [IsSymm.maxEigenvalue_def]; exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
    have hlo_i : -δ ≤ hH.eigenvalues i := hmin.trans heig_mem.1
    have hhi_i : hH.eigenvalues i ≤ δ := heig_mem.2.trans hmax
    nlinarith [sq_abs (hH.eigenvalues i), abs_le.mpr ⟨hlo_i, hhi_i⟩]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp hnorm_sq

private lemma posDef_scaled_one_sub_delta_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    0 < (hP.isHermitian.isSymm.minEigenvalue + hP.isHermitian.isSymm.maxEigenvalue) / 2 ∧
      0 ≤ (hP.spectralCond - 1) / (hP.spectralCond + 1) ∧
      (1 - (hP.spectralCond - 1) / (hP.spectralCond + 1)) • (1 : Matrix n n ℝ) ≤
        ((hP.isHermitian.isSymm.minEigenvalue + hP.isHermitian.isSymm.maxEigenvalue) / 2)⁻¹ • P ∧
      ((hP.isHermitian.isSymm.minEigenvalue + hP.isHermitian.isSymm.maxEigenvalue) / 2)⁻¹ • P ≤
        (1 + (hP.spectralCond - 1) / (hP.spectralCond + 1)) • (1 : Matrix n n ℝ) := by
  set hPs := hP.isHermitian.isSymm
  set cP := (hPs.minEigenvalue + hPs.maxEigenvalue) / 2
  set δP := (hP.spectralCond - 1) / (hP.spectralCond + 1)
  have hmin_pos : 0 < hPs.minEigenvalue := hP.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < hPs.maxEigenvalue := hP.maxEigenvalue_pos
  have hcP_pos : 0 < cP := by dsimp [cP]; linarith
  have hcond_ge : 1 ≤ hP.spectralCond := hP.one_le_spectralCond
  have hδP_nn : 0 ≤ δP := by dsimp [δP]; exact div_nonneg (by linarith) (by linarith)
  have hlo_id : 1 - δP = hPs.minEigenvalue / cP := by
    dsimp [δP, cP, PosDef.spectralCond_def]
    field_simp [hmin_pos.ne', (show hPs.minEigenvalue + hPs.maxEigenvalue ≠ 0 by linarith)]
    ring
  have hhi_id : 1 + δP = hPs.maxEigenvalue / cP := by
    dsimp [δP, cP, PosDef.spectralCond_def]
    field_simp [hmin_pos.ne', (show hPs.minEigenvalue + hPs.maxEigenvalue ≠ 0 by linarith)]
    ring
  refine ⟨hcP_pos, hδP_nn, ?_, ?_⟩
  · rw [hlo_id, Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      ((hPs.smul cP⁻¹).sub (isSymm_one.smul _)) fun v ↦ ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, sub_nonneg, div_eq_mul_inv,
      mul_comm hPs.minEigenvalue cP⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hPs.minEigenvalue_mul_dotProduct_le v)
      (inv_nonneg.mpr hcP_pos.le)
  · rw [hhi_id, Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      ((isSymm_one.smul _).sub (hPs.smul cP⁻¹)) fun v ↦ ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, sub_nonneg, div_eq_mul_inv,
      mul_comm hPs.maxEigenvalue cP⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hPs.dotProduct_mulVec_le_maxEigenvalue_mul v)
      (inv_nonneg.mpr hcP_pos.le)

private lemma wielandt_inner_pos {δP δQ α β up wp ip : ℝ}
    (hδP_nn : 0 ≤ δP) (hδQ_nn : 0 ≤ δQ) (hwiel : δP ^ 2 + δQ ^ 2 < 1)
    (hu_le : α ^ 2 + up ^ 2 ≤ δP ^ 2) (hw_le : β ^ 2 + wp ^ 2 ≤ δQ ^ 2)
    (hcs_sq : ip ^ 2 ≤ up ^ 2 * wp ^ 2) :
    0 < (1 + α) * (1 + β) + ip := by
  have hδP_lt1 : δP < 1 := by nlinarith [sq_nonneg δP, sq_nonneg δQ]
  have hδQ_lt1 : δQ < 1 := by nlinarith [sq_nonneg δP, sq_nonneg δQ]
  have h1α : 0 < 1 + α := by nlinarith [sq_nonneg up]
  have h1β : 0 < 1 + β := by nlinarith [sq_nonneg wp]
  have hA_bound : (1 - δP ^ 2) * up ^ 2 ≤ δP ^ 2 * (1 + α) ^ 2 := by
    have h1 : (1 - δP ^ 2) * (δP ^ 2 - α ^ 2) = δP ^ 2 * (1 + α) ^ 2 - (α + δP ^ 2) ^ 2 := by ring
    have h2 : (1 - δP ^ 2) * up ^ 2 ≤ (1 - δP ^ 2) * (δP ^ 2 - α ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
    linarith [sq_nonneg (α + δP ^ 2)]
  have hB_bound : (1 - δQ ^ 2) * wp ^ 2 ≤ δQ ^ 2 * (1 + β) ^ 2 := by
    have h1 : (1 - δQ ^ 2) * (δQ ^ 2 - β ^ 2) = δQ ^ 2 * (1 + β) ^ 2 - (β + δQ ^ 2) ^ 2 := by ring
    have h2 : (1 - δQ ^ 2) * wp ^ 2 ≤ (1 - δQ ^ 2) * (δQ ^ 2 - β ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
    linarith [sq_nonneg (β + δQ ^ 2)]
  have hprod_le : (1 - δP ^ 2) * (1 - δQ ^ 2) * (up ^ 2 * wp ^ 2) ≤
      δP ^ 2 * δQ ^ 2 * ((1 + α) ^ 2 * (1 + β) ^ 2) := by
    have hmul := mul_le_mul hA_bound hB_bound
      (mul_nonneg (by nlinarith) (sq_nonneg wp)) (mul_nonneg (sq_nonneg δP) (sq_nonneg (1 + α)))
    linarith
  have hgap : δP ^ 2 * δQ ^ 2 < (1 - δP ^ 2) * (1 - δQ ^ 2) := by nlinarith
  have hden_pos : 0 < (1 - δP ^ 2) * (1 - δQ ^ 2) := by
    nlinarith [show 0 < 1 - δP ^ 2 by nlinarith, show 0 < 1 - δQ ^ 2 by nlinarith]
  have hrhs_pos : 0 < (1 + α) ^ 2 * (1 + β) ^ 2 := mul_pos (sq_pos_of_pos h1α) (sq_pos_of_pos h1β)
  have hstrict : (1 - δP ^ 2) * (1 - δQ ^ 2) * (up ^ 2 * wp ^ 2) <
      (1 - δP ^ 2) * (1 - δQ ^ 2) * ((1 + α) ^ 2 * (1 + β) ^ 2) :=
    lt_of_le_of_lt hprod_le (mul_lt_mul_of_pos_right hgap hrhs_pos)
  have hperp_sq_lt : up ^ 2 * wp ^ 2 < (1 + α) ^ 2 * (1 + β) ^ 2 :=
    lt_of_mul_lt_mul_left hstrict hden_pos.le
  have hsq_lt : ip ^ 2 < ((1 + α) * (1 + β)) ^ 2 := by
    have hid : ((1 + α) * (1 + β)) ^ 2 = (1 + α) ^ 2 * (1 + β) ^ 2 := by ring
    linarith
  nlinarith [mul_pos h1α h1β]

/-- **Wielandt SPD product positivity** (`δ_P^2 + δ_Q^2 < 1` form): if `P, Q : Matrix n n ℝ` are
symmetric positive definite with `δ_P = (κ_2(P) - 1) / (κ_2(P) + 1)` and
`δ_Q = (κ_2(Q) - 1) / (κ_2(Q) + 1)` satisfying `δ_P ^ 2 + δ_Q ^ 2 < 1`, then `P * Q + Q * P` is
symmetric positive definite. -/
theorem PosDef.isPosDef_mul_add_mul_of_wielandt {n : Type*} [Fintype n]
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hwiel : ((hP.spectralCond - 1) / (hP.spectralCond + 1)) ^ 2 +
      ((hQ.spectralCond - 1) / (hQ.spectralCond + 1)) ^ 2 < 1) :
    (P * Q + Q * P).PosDef := by
  classical
  have hPQ_symm : (P * Q + Q * P).IsSymm := by
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, hP.isHermitian.isSymm.eq,
      hQ.isHermitian.isSymm.eq, add_comm]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hPQ_symm) fun v hv ↦ ?_
  have hn : Nonempty n := ⟨Classical.choose (Function.ne_iff.mp hv)⟩
  set cP := (hP.isHermitian.isSymm.minEigenvalue + hP.isHermitian.isSymm.maxEigenvalue) / 2
  set cQ := (hQ.isHermitian.isSymm.minEigenvalue + hQ.isHermitian.isSymm.maxEigenvalue) / 2
  obtain ⟨hcP_pos, hδP_nn, hP_lo, hP_hi⟩ := posDef_scaled_one_sub_delta_le hP
  obtain ⟨hcQ_pos, hδQ_nn, hQ_lo, hQ_hi⟩ := posDef_scaled_one_sub_delta_le hQ
  set δP := (hP.spectralCond - 1) / (hP.spectralCond + 1)
  set δQ := (hQ.spectralCond - 1) / (hQ.spectralCond + 1)
  set P₀ := cP⁻¹ • P
  set Q₀ := cQ⁻¹ • Q
  have hP₀_symm : P₀.IsSymm := hP.isHermitian.isSymm.smul cP⁻¹
  have hQ₀_symm : Q₀.IsSymm := hQ.isHermitian.isSymm.smul cQ⁻¹
  let x_raw : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hx_raw_pos : 0 < ‖x_raw‖ := norm_pos_iff.mpr fun h0 ↦ hv <| funext fun i ↦ by
    have := congrFun (congrArg WithLp.ofLp h0) i
    simpa [x_raw] using this
  let x : EuclideanSpace ℝ n := ‖x_raw‖⁻¹ • x_raw
  have hx1 : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_raw_pos.ne']
  have hP₀x : ‖(P₀ - 1).toEuclideanLin x‖ ≤ δP := by
    simpa only [hx1, mul_one] using
      l2_opNorm_sub_one_le_of_isSymm_eigenvalues hP₀_symm hδP_nn hP_lo hP_hi x
  have hQ₀x : ‖(Q₀ - 1).toEuclideanLin x‖ ≤ δQ := by
    simpa only [hx1, mul_one] using
      l2_opNorm_sub_one_le_of_isSymm_eigenvalues hQ₀_symm hδQ_nn hQ_lo hQ_hi x
  let u := (P₀ - 1).toEuclideanLin x
  let w := (Q₀ - 1).toEuclideanLin x
  let α : ℝ := ⟪x, u⟫_ℝ
  let β : ℝ := ⟪x, w⟫_ℝ
  let u_perp : EuclideanSpace ℝ n := u - α • x
  let w_perp : EuclideanSpace ℝ n := w - β • x
  have hu_orth : ⟪x, u_perp⟫_ℝ = 0 := by
    simp only [u_perp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx1, one_pow,
      mul_one, α, sub_self]
  have hw_orth : ⟪x, w_perp⟫_ℝ = 0 := by
    simp only [w_perp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx1, one_pow,
      mul_one, β, sub_self]
  have hu_sq : α ^ 2 + ‖u_perp‖ ^ 2 = ‖u‖ ^ 2 := by
    have hpy : ‖u‖ ^ 2 = ‖α • x‖ ^ 2 + ‖u_perp‖ ^ 2 := by
      have horth : ⟪α • x, u_perp⟫_ℝ = 0 := by rw [inner_smul_left, hu_orth, mul_zero]
      have hsum : α • x + u_perp = u := by simp [u_perp]
      rw [← hsum]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hpy, norm_smul, Real.norm_eq_abs, hx1, mul_one, sq_abs]
  have hw_sq : β ^ 2 + ‖w_perp‖ ^ 2 = ‖w‖ ^ 2 := by
    have hpy : ‖w‖ ^ 2 = ‖β • x‖ ^ 2 + ‖w_perp‖ ^ 2 := by
      have horth : ⟪β • x, w_perp⟫_ℝ = 0 := by rw [inner_smul_left, hw_orth, mul_zero]
      have hsum : β • x + w_perp = w := by simp [w_perp]
      rw [← hsum]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hpy, norm_smul, Real.norm_eq_abs, hx1, mul_one, sq_abs]
  have hu_le : α ^ 2 + ‖u_perp‖ ^ 2 ≤ δP ^ 2 := by
    rw [hu_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hP₀x 2
  have hw_le : β ^ 2 + ‖w_perp‖ ^ 2 ≤ δQ ^ 2 := by
    rw [hw_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hQ₀x 2
  have hcs_sq : ⟪u_perp, w_perp⟫_ℝ ^ 2 ≤ ‖u_perp‖ ^ 2 * ‖w_perp‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm u_perp w_perp
    rw [← sq_abs ⟪u_perp, w_perp⟫_ℝ, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hinner_gt : 0 < (1 + α) * (1 + β) + ⟪u_perp, w_perp⟫_ℝ :=
    wielandt_inner_pos hδP_nn hδQ_nn hwiel hu_le hw_le hcs_sq
  have hP₀_decomp : P₀.toEuclideanLin x = (1 + α) • x + u_perp := by
    have hu_eq : P₀.toEuclideanLin x - x = u :=
      WithLp.ofLp_injective 2 <| by
        change P₀ *ᵥ x.ofLp - x.ofLp = (P₀ - 1) *ᵥ x.ofLp
        rw [sub_mulVec, one_mulVec]
    have h1 : P₀.toEuclideanLin x = x + u := eq_add_of_sub_eq' hu_eq
    rw [h1]; simp only [u_perp, add_smul, one_smul]; abel
  have hQ₀_decomp : Q₀.toEuclideanLin x = (1 + β) • x + w_perp := by
    have hw_eq : Q₀.toEuclideanLin x - x = w :=
      WithLp.ofLp_injective 2 <| by
        change Q₀ *ᵥ x.ofLp - x.ofLp = (Q₀ - 1) *ᵥ x.ofLp
        rw [sub_mulVec, one_mulVec]
    have h1 : Q₀.toEuclideanLin x = x + w := eq_add_of_sub_eq' hw_eq
    rw [h1]; simp only [w_perp, add_smul, one_smul]; abel
  have hP₀Q₀_pos : 0 < ⟪P₀.toEuclideanLin x, Q₀.toEuclideanLin x⟫_ℝ := by
    have hcalc : ⟪P₀.toEuclideanLin x, Q₀.toEuclideanLin x⟫_ℝ =
        (1 + α) * (1 + β) + ⟪u_perp, w_perp⟫_ℝ := by
      rw [hP₀_decomp, hQ₀_decomp, inner_add_left, inner_add_right, inner_add_right]
      have h1 : ⟪(1 + α) • x, (1 + β) • x⟫_ℝ = (1 + α) * (1 + β) := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hx1,
          one_pow, mul_one]
      have h2 : ⟪(1 + α) • x, w_perp⟫_ℝ = 0 := by
        rw [real_inner_smul_left, hw_orth, mul_zero]
      have h3 : ⟪u_perp, (1 + β) • x⟫_ℝ = 0 := by
        rw [real_inner_smul_right, real_inner_comm, hu_orth, mul_zero]
      rw [h1, h2, h3, add_zero, zero_add]
    rw [hcalc]
    exact hinner_gt
  have hquad_id : dotProduct v ((P * Q + Q * P) *ᵥ v) =
      2 * (cP * cQ * ‖x_raw‖ ^ 2) * ⟪P₀.toEuclideanLin x, Q₀.toEuclideanLin x⟫_ℝ := by
    have hP₀v : P₀.toEuclideanLin x = (cP⁻¹ * ‖x_raw‖⁻¹) • P.toEuclideanLin x_raw :=
      WithLp.ofLp_injective 2 <| by
        change (cP⁻¹ • P) *ᵥ (‖x_raw‖⁻¹ • v) = (cP⁻¹ * ‖x_raw‖⁻¹) • (P *ᵥ v)
        rw [smul_mulVec, mulVec_smul, smul_smul]
    have hQ₀v : Q₀.toEuclideanLin x = (cQ⁻¹ * ‖x_raw‖⁻¹) • Q.toEuclideanLin x_raw :=
      WithLp.ofLp_injective 2 <| by
        change (cQ⁻¹ • Q) *ᵥ (‖x_raw‖⁻¹ • v) = (cQ⁻¹ * ‖x_raw‖⁻¹) • (Q *ᵥ v)
        rw [smul_mulVec, mulVec_smul, smul_smul]
    have hPQ_inner : ⟪P.toEuclideanLin x_raw, Q.toEuclideanLin x_raw⟫_ℝ =
        dotProduct v ((P * Q) *ᵥ v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change dotProduct (Q *ᵥ v) (P *ᵥ v) = dotProduct v ((P * Q) *ᵥ v)
      symm
      calc dotProduct v ((P * Q) *ᵥ v)
          = dotProduct v (P *ᵥ (Q *ᵥ v)) := by rw [mulVec_mulVec]
        _ = dotProduct (v ᵥ* P) (Q *ᵥ v) := by rw [dotProduct_mulVec]
        _ = dotProduct (Pᵀ *ᵥ v) (Q *ᵥ v) := by rw [mulVec_transpose]
        _ = dotProduct (P *ᵥ v) (Q *ᵥ v) := by rw [hP.isHermitian.isSymm.eq]
        _ = dotProduct (Q *ᵥ v) (P *ᵥ v) := dotProduct_comm _ _
    have hPQ_symm_eq : dotProduct v ((Q * P) *ᵥ v) = dotProduct v ((P * Q) *ᵥ v) := by
      calc dotProduct v ((Q * P) *ᵥ v)
          = dotProduct v (Q *ᵥ (P *ᵥ v)) := by rw [mulVec_mulVec]
        _ = dotProduct (v ᵥ* Q) (P *ᵥ v) := by rw [dotProduct_mulVec]
        _ = dotProduct (Qᵀ *ᵥ v) (P *ᵥ v) := by rw [mulVec_transpose]
        _ = dotProduct (Q *ᵥ v) (P *ᵥ v) := by rw [hQ.isHermitian.isSymm.eq]
        _ = dotProduct (P *ᵥ v) (Q *ᵥ v) := dotProduct_comm _ _
        _ = dotProduct (Pᵀ *ᵥ v) (Q *ᵥ v) := by rw [hP.isHermitian.isSymm.eq]
        _ = dotProduct (v ᵥ* P) (Q *ᵥ v) := by rw [← mulVec_transpose]
        _ = dotProduct v (P *ᵥ (Q *ᵥ v)) := by rw [← dotProduct_mulVec]
        _ = dotProduct v ((P * Q) *ᵥ v) := by rw [mulVec_mulVec]
    rw [add_mulVec, dotProduct_add, hPQ_symm_eq, hP₀v, hQ₀v, real_inner_smul_left,
      real_inner_smul_right, hPQ_inner]
    symm
    calc 2 * (cP * cQ * ‖x_raw‖ ^ 2) *
            ((cP⁻¹ * ‖x_raw‖⁻¹) * ((cQ⁻¹ * ‖x_raw‖⁻¹) * dotProduct v ((P * Q) *ᵥ v)))
        = 2 * (cP * cP⁻¹) * (cQ * cQ⁻¹) * (‖x_raw‖ ^ 2 * (‖x_raw‖⁻¹ * ‖x_raw‖⁻¹)) *
            dotProduct v ((P * Q) *ᵥ v) := by ring
      _ = 2 * 1 * 1 * 1 * dotProduct v ((P * Q) *ᵥ v) := by
          rw [mul_inv_cancel₀ hcP_pos.ne', mul_inv_cancel₀ hcQ_pos.ne',
            ← mul_inv, ← sq, mul_inv_cancel₀ (sq_pos_of_pos hx_raw_pos).ne']
      _ = dotProduct v ((P * Q) *ᵥ v) + dotProduct v ((P * Q) *ᵥ v) := by ring
  rw [star_trivial, hquad_id]
  exact mul_pos (mul_pos two_pos (mul_pos (mul_pos hcP_pos hcQ_pos) (sq_pos_of_pos hx_raw_pos)))
    hP₀Q₀_pos

/-- **Wielandt SPD product positivity (condition-number form)**: for SPD `P, Q : Matrix n n ℝ`, if
either `κ_2(P) = 1` or `1 < κ_2(P)` with `κ_2(Q) < ((√κ_2(P) + 1) / (√κ_2(P) - 1)) ^ 2`, then
`P * Q + Q * P` is symmetric positive definite. -/
theorem PosDef.spectralCond_lt_of_wielandt {n : Type*} [Fintype n]
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hcond : hP.spectralCond = 1 ∨
      (1 < hP.spectralCond ∧
        hQ.spectralCond <
          ((Real.sqrt hP.spectralCond + 1) / (Real.sqrt hP.spectralCond - 1)) ^ 2)) :
    (P * Q + Q * P).PosDef := by
  classical
  by_cases hn : IsEmpty n
  · exact PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by rw [IsSymm, transpose_add, transpose_mul, transpose_mul,
        hP.isHermitian.isSymm.eq, hQ.isHermitian.isSymm.eq, add_comm]))
      fun v hv ↦ False.elim (hv (funext fun i ↦ (IsEmpty.false i).elim))
  have : Nonempty n := not_isEmpty_iff.mp hn
  refine hP.isPosDef_mul_add_mul_of_wielandt hQ ?_
  have hκP_ge : 1 ≤ hP.spectralCond := hP.one_le_spectralCond
  have hκQ_ge : 1 ≤ hQ.spectralCond := hQ.one_le_spectralCond
  set δP := (hP.spectralCond - 1) / (hP.spectralCond + 1)
  set δQ := (hQ.spectralCond - 1) / (hQ.spectralCond + 1)
  rcases hcond with h1 | ⟨hgt, hlt⟩
  · have hδP0 : δP = 0 := by simp [δP, h1]
    have hδQ_lt1 : δQ < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hδQ_nn : 0 ≤ δQ := div_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg δQ]
  · have hsqrt_gt : 1 < Real.sqrt hP.spectralCond := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hgt
    have hsub_pos : 0 < Real.sqrt hP.spectralCond - 1 := sub_pos.mpr hsqrt_gt
    have hadd_pos : 0 < Real.sqrt hP.spectralCond + 1 := by linarith
    have hsqrt_sq : Real.sqrt hP.spectralCond ^ 2 = hP.spectralCond :=
      Real.sq_sqrt (zero_le_one.trans hκP_ge)
    have hδQ_nn : 0 ≤ δQ := div_nonneg (by linarith) (by linarith)
    have hδP_nn : 0 ≤ δP := div_nonneg (by linarith) (by linarith)
    have h_ratio_lt : δQ < 2 * Real.sqrt hP.spectralCond / (hP.spectralCond + 1) := by
      have hκQ_lt' : hQ.spectralCond * (Real.sqrt hP.spectralCond - 1) ^ 2 <
          (Real.sqrt hP.spectralCond + 1) ^ 2 := by
        rwa [div_pow, lt_div_iff₀ (sq_pos_of_pos hsub_pos)] at hlt
      have h1 : (hQ.spectralCond - 1) * (hP.spectralCond + 1) <
          2 * Real.sqrt hP.spectralCond * (hQ.spectralCond + 1) := by
        have hlin : (hQ.spectralCond - 1) * (hP.spectralCond + 1) -
            2 * Real.sqrt hP.spectralCond * (hQ.spectralCond + 1) =
            hQ.spectralCond * (Real.sqrt hP.spectralCond - 1) ^ 2 -
              (Real.sqrt hP.spectralCond + 1) ^ 2 := by
          nlinarith [hsqrt_sq]
        linarith
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      exact h1
    have h_sq_lt : δQ ^ 2 < (2 * Real.sqrt hP.spectralCond / (hP.spectralCond + 1)) ^ 2 :=
      pow_lt_pow_left₀ h_ratio_lt hδQ_nn two_ne_zero
    have hid : 1 - δP ^ 2 = (2 * Real.sqrt hP.spectralCond / (hP.spectralCond + 1)) ^ 2 := by
      dsimp [δP]
      field_simp [(show hP.spectralCond + 1 ≠ 0 by linarith)]
      nlinarith [hsqrt_sq]
    linarith

/-- For positive definite `M, W : Matrix n n ℝ`, `CFC.sqrt W * M * CFC.sqrt W` is positive
definite. -/
theorem PosDef.posDef_sqrt_mul_mul_sqrt {n : Type*} [Fintype n]
    {M W : Matrix n n ℝ} (hM : M.PosDef) (hW : W.PosDef) :
    let _dec : DecidableEq n := Classical.decEq n
    (CFC.sqrt W * M * CFC.sqrt W).PosDef := by
  classical
  have hS : (CFC.sqrt W).PosDef := hW.posDef_sqrt
  have hstar : star (CFC.sqrt W) = CFC.sqrt W := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      hS.isHermitian.isSymm.eq]
  have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := M) hS.isUnit).mpr hM
  rwa [hstar] at hconj

private lemma sq_norm_mulVec_between_of_loewner_one {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) {a b : ℝ} (ha : 0 ≤ a)
    (hlo : a • (1 : Matrix n n ℝ) ≤ S) (hhi : S ≤ b • (1 : Matrix n n ℝ)) (w : n → ℝ) :
    a ^ 2 * dotProduct w w ≤ dotProduct (S *ᵥ w) (S *ᵥ w) ∧
      dotProduct (S *ᵥ w) (S *ᵥ w) ≤ b ^ 2 * dotProduct w w := by
  by_cases hn : IsEmpty n
  · have hw0 : w = 0 := funext fun i ↦ (IsEmpty.false i).elim
    subst hw0
    simp
  have : Nonempty n := not_isEmpty_iff.mp hn
  have hmin : a ≤ hS.minEigenvalue := by
    refine hS.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    have h := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg c
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at h
    exact h
  have hmax : hS.maxEigenvalue ≤ b := by
    refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    have h := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg c
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at h
    exact h
  let hH := isHermitian_iff_isSymm.mpr hS
  let eigB := hH.eigenvectorBasis
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 w
  have hx_norm : dotProduct w w = ∑ i, (eigB.repr x i) ^ 2 := by
    calc dotProduct w w = ∑ i, w i ^ 2 := by simp [dotProduct, sq]
      _ = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
      _ = ‖eigB.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i, (eigB.repr x i) ^ 2 := EuclideanSpace.real_norm_sq_eq (eigB.repr x)
  have hrepr : ∀ i, eigB.repr (S.toEuclideanLin x) i = hH.eigenvalues i * eigB.repr x i := by
    intro i
    rw [eigB.repr_apply_apply, eigB.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    dsimp only [toEuclideanLin, toLpLin_apply]
    rw [← hS.dotProduct_mulVec_comm, hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul,
      dotProduct_comm, mul_comm]
  have hSx_norm : dotProduct (S *ᵥ w) (S *ᵥ w) =
      ∑ i, hH.eigenvalues i ^ 2 * (eigB.repr x i) ^ 2 := by
    calc dotProduct (S *ᵥ w) (S *ᵥ w)
        = ∑ i, (S *ᵥ w) i ^ 2 := by simp [dotProduct, sq]
      _ = ‖S.toEuclideanLin x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq (S.toEuclideanLin x)).symm
      _ = ‖eigB.repr (S.toEuclideanLin x)‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i, (eigB.repr (S.toEuclideanLin x) i) ^ 2 :=
          EuclideanSpace.real_norm_sq_eq (eigB.repr (S.toEuclideanLin x))
      _ = ∑ i, hH.eigenvalues i ^ 2 * (eigB.repr x i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hrepr i, mul_pow]
  have hlam_bounds : ∀ i, a ^ 2 ≤ hH.eigenvalues i ^ 2 ∧ hH.eigenvalues i ^ 2 ≤ b ^ 2 := fun i ↦ by
    have hmem_lo : hS.minEigenvalue ≤ hH.eigenvalues i := by
      rw [IsSymm.minEigenvalue_def]; exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
    have hmem_hi : hH.eigenvalues i ≤ hS.maxEigenvalue := by
      rw [IsSymm.maxEigenvalue_def]; exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
    have hlo_i : a ≤ hH.eigenvalues i := hmin.trans hmem_lo
    have hhi_i : hH.eigenvalues i ≤ b := hmem_hi.trans hmax
    have hnn_i : 0 ≤ hH.eigenvalues i := ha.trans hlo_i
    exact ⟨pow_le_pow_left₀ ha hlo_i 2, pow_le_pow_left₀ hnn_i hhi_i 2⟩
  rw [hx_norm, hSx_norm, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlam_bounds i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlam_bounds i).2 (sq_nonneg _)⟩

/-- **Unconditional non-commuting Loewner squaring bound**: if `A, B, W : Matrix n n ℝ` are SPD
with `a • B ≤ A ≤ b • B` (`0 < a ≤ b`), then every generalized eigenvalue `μ` of
`(A * W * A, B * W * B)` satisfies
`a ^ 2 / κ_2(W^{1/2} B W^{1/2}) ≤ μ ≤ b ^ 2 * κ_2(W^{1/2} B W^{1/2})`. -/
theorem PosDef.loewner_square_genEigenpair_mem_Icc {n : Type*} [Fintype n]
    {A B W : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) (hW : W.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hlo : a • B ≤ A) (hhi : A ≤ b • B)
    {μ : ℝ} {v : n → ℝ} (hv : IsGenEigenpair (A * W * A) (B * W * B) μ v) :
    let _dec : DecidableEq n := Classical.decEq n
    μ ∈ Set.Icc (a ^ 2 / (hB.posDef_sqrt_mul_mul_sqrt hW).spectralCond)
      (b ^ 2 * (hB.posDef_sqrt_mul_mul_sqrt hW).spectralCond) := by
  classical
  have hn : Nonempty n := ⟨Classical.choose (Function.ne_iff.mp hv.ne_zero)⟩
  set SW := CFC.sqrt W
  have hSW : SW.PosDef := hW.posDef_sqrt
  have hSW_symm : SWᵀ = SW := hSW.isHermitian.isSymm.eq
  have hSW_sq : SW * SW = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  set At := SW * A * SW
  set Bt := SW * B * SW
  have hBt : Bt.PosDef := hB.posDef_sqrt_mul_mul_sqrt hW
  have hA_cong : SWᵀ * (A * W * A) * SW = At * At := by
    rw [hSW_symm, ← hSW_sq]; simp only [At, Matrix.mul_assoc]
  have hB_cong : SWᵀ * (B * W * B) * SW = Bt * Bt := by
    rw [hSW_symm, ← hSW_sq]; simp only [Bt, Matrix.mul_assoc]
  obtain ⟨y, hy⟩ := (isGenEigenpair_transpose_mul_mul_iff hSW.isUnit μ).mp ⟨v, hv⟩
  rw [hA_cong, hB_cong] at hy
  have hspec_t : IsSpectrallyEquiv At Bt a b := by
    have h := (isSpectrallyEquiv_iff.mpr ⟨ha, hab, hlo, hhi⟩).transpose_mul_mul SW
    simpa only [At, Bt, hSW_symm] using h
  set Q := hBt.invSqrt
  have hQ_symm : Qᵀ = Q := hBt.isSymm_invSqrt.eq
  set S := Q * At * Q
  have hBt_Q : Q * Bt * Q = 1 := hBt.invSqrt_mul_self_mul_invSqrt
  have hS_spec : IsSpectrallyEquiv S 1 a b := by
    have h := hspec_t.transpose_mul_mul Q
    rwa [hQ_symm, hBt_Q] at h
  obtain ⟨_, _, hS_lo, hS_hi⟩ := hS_spec
  have hS_symm : S.IsSymm :=
    hBt.isSymm_invSqrt_mul_mul_invSqrt (hA.posDef_sqrt_mul_mul_sqrt hW).isHermitian.isSymm
  set SB := CFC.sqrt Bt
  have hSB : SB.PosDef := hBt.posDef_sqrt
  have hSB_symm : SBᵀ = SB := hSB.isHermitian.isSymm.eq
  have hSB_sq : SB * SB = Bt := CFC.sqrt_mul_sqrt_self Bt hBt.posSemidef.nonneg
  have hSB_Q : SB * Q = 1 := hBt.sqrt_mul_invSqrt
  have hQ_SB : Q * SB = 1 := hBt.invSqrt_mul_sqrt
  have hAt_fac : At = SB * S * SB := by
    calc At = (SB * Q) * At * (Q * SB) := by rw [hSB_Q, hQ_SB, Matrix.one_mul, Matrix.mul_one]
      _ = SB * (Q * At * Q) * SB := by simp only [Matrix.mul_assoc]
      _ = SB * S * SB := by rfl
  have hAt_sq : At * At = SB * S * Bt * S * SB := by
    calc At * At = (SB * S * SB) * (SB * S * SB) := by rw [hAt_fac]
      _ = SB * S * (SB * SB) * S * SB := by simp only [Matrix.mul_assoc]
      _ = SB * S * Bt * S * SB := by rw [hSB_sq]
  have hBt_sq : Bt * Bt = SB * Bt * SB := by
    calc Bt * Bt = (SB * SB) * (SB * SB) := by rw [hSB_sq]
      _ = SB * (SB * SB) * SB := by simp only [Matrix.mul_assoc]
      _ = SB * Bt * SB := by rw [hSB_sq]
  set u := SB *ᵥ y
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hinj := mulVec_injective_iff_isUnit.mpr hSB.isUnit
    exact hy.ne_zero (hinj (by simpa [u, mulVec_zero] using hu0))
  have hu_pos : 0 < dotProduct u u := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := u)).mpr hu_ne
  have hLHS : dotProduct y ((At * At) *ᵥ y) = dotProduct (S *ᵥ u) (Bt *ᵥ (S *ᵥ u)) := by
    rw [hAt_sq]
    calc dotProduct y ((SB * S * Bt * S * SB) *ᵥ y)
        = dotProduct y (SB *ᵥ ((S * Bt * S) *ᵥ u)) := by
          simp only [Matrix.mul_assoc, ← mulVec_mulVec, u]
      _ = dotProduct (SBᵀ *ᵥ y) ((S * Bt * S) *ᵥ u) := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = dotProduct u ((S * Bt * S) *ᵥ u) := by rw [hSB_symm]
      _ = dotProduct u (S *ᵥ (Bt *ᵥ (S *ᵥ u))) := by
          simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      _ = dotProduct (Sᵀ *ᵥ u) (Bt *ᵥ (S *ᵥ u)) := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = dotProduct (S *ᵥ u) (Bt *ᵥ (S *ᵥ u)) := by rw [hS_symm.eq]
  have hRHS : dotProduct y ((Bt * Bt) *ᵥ y) = dotProduct u (Bt *ᵥ u) := by
    rw [hBt_sq]
    calc dotProduct y ((SB * Bt * SB) *ᵥ y)
        = dotProduct y (SB *ᵥ (Bt *ᵥ u)) := by
          simp only [Matrix.mul_assoc, ← mulVec_mulVec, u]
      _ = dotProduct (SBᵀ *ᵥ y) (Bt *ᵥ u) := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = dotProduct u (Bt *ᵥ u) := by rw [hSB_symm]
  have heq : dotProduct (S *ᵥ u) (Bt *ᵥ (S *ᵥ u)) = μ * dotProduct u (Bt *ᵥ u) := by
    rw [← hLHS, ← hRHS, hy.mulVec_eq, dotProduct_smul, smul_eq_mul]
  have hBt_symm := hBt.isHermitian.isSymm
  have hBt_min_pos : 0 < hBt_symm.minEigenvalue := hBt.isSymm_minEigenvalue_pos
  have hBt_max_pos : 0 < hBt_symm.maxEigenvalue := hBt.maxEigenvalue_pos
  have ⟨hS_norm_lo, hS_norm_hi⟩ := sq_norm_mulVec_between_of_loewner_one hS_symm ha.le hS_lo hS_hi u
  have hnum_lo := hBt_symm.minEigenvalue_mul_dotProduct_le (S *ᵥ u)
  have hnum_hi := hBt_symm.dotProduct_mulVec_le_maxEigenvalue_mul (S *ᵥ u)
  have hden_lo := hBt_symm.minEigenvalue_mul_dotProduct_le u
  have hden_hi := hBt_symm.dotProduct_mulVec_le_maxEigenvalue_mul u
  have hμ_nn : 0 ≤ μ := by
    have hSu_nn : 0 ≤ dotProduct (S *ᵥ u) (Bt *ᵥ (S *ᵥ u)) := by
      simpa only [star_trivial] using hBt.posSemidef.dotProduct_mulVec_nonneg (S *ᵥ u)
    have hu_Bt : 0 < dotProduct u (Bt *ᵥ u) := by
      simpa only [star_trivial] using hBt.dotProduct_mulVec_pos hu_ne
    exact nonneg_of_mul_nonneg_left (heq ▸ hSu_nn) hu_Bt
  have hlower_chain : a ^ 2 * hBt_symm.minEigenvalue * dotProduct u u ≤
      μ * (hBt_symm.maxEigenvalue * dotProduct u u) := by
    have h1 : a ^ 2 * hBt_symm.minEigenvalue * dotProduct u u ≤
        hBt_symm.minEigenvalue * dotProduct (S *ᵥ u) (S *ᵥ u) := by
      calc a ^ 2 * hBt_symm.minEigenvalue * dotProduct u u
          = hBt_symm.minEigenvalue * (a ^ 2 * dotProduct u u) := by ring
        _ ≤ hBt_symm.minEigenvalue * dotProduct (S *ᵥ u) (S *ᵥ u) :=
            mul_le_mul_of_nonneg_left hS_norm_lo hBt_min_pos.le
    have h2 : μ * dotProduct u (Bt *ᵥ u) ≤ μ * (hBt_symm.maxEigenvalue * dotProduct u u) :=
      mul_le_mul_of_nonneg_left hden_hi hμ_nn
    exact h1.trans (hnum_lo.trans (heq ▸ h2))
  have hupper_chain : μ * (hBt_symm.minEigenvalue * dotProduct u u) ≤
      b ^ 2 * hBt_symm.maxEigenvalue * dotProduct u u := by
    have h1 : μ * (hBt_symm.minEigenvalue * dotProduct u u) ≤ μ * dotProduct u (Bt *ᵥ u) :=
      mul_le_mul_of_nonneg_left hden_lo hμ_nn
    have h2 : hBt_symm.maxEigenvalue * dotProduct (S *ᵥ u) (S *ᵥ u) ≤
        b ^ 2 * hBt_symm.maxEigenvalue * dotProduct u u := by
      calc hBt_symm.maxEigenvalue * dotProduct (S *ᵥ u) (S *ᵥ u)
          ≤ hBt_symm.maxEigenvalue * (b ^ 2 * dotProduct u u) :=
            mul_le_mul_of_nonneg_left hS_norm_hi hBt_max_pos.le
        _ = b ^ 2 * hBt_symm.maxEigenvalue * dotProduct u u := by ring
    exact h1.trans (heq.symm ▸ (hnum_hi.trans h2))
  rw [Set.mem_Icc, PosDef.spectralCond_def]
  constructor
  · rw [div_div_eq_mul_div, div_le_iff₀ hBt_max_pos]
    exact le_of_mul_le_mul_right (by linarith [hlower_chain]) hu_pos
  · rw [mul_div_assoc', le_div_iff₀ hBt_min_pos]
    exact le_of_mul_le_mul_right (by linarith [hupper_chain]) hu_pos

private lemma loewner_square_rayleigh_mem_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS_symm : S.IsSymm) {a b μ : ℝ} (ha : 0 ≤ a)
    (hS_lo : a • (1 : Matrix n n ℝ) ≤ S) (hS_hi : S ≤ b • (1 : Matrix n n ℝ))
    (w : n → ℝ) (hw_ne : w ≠ 0) (heq : dotProduct (S *ᵥ w) (S *ᵥ w) = μ * dotProduct w w) :
    μ ∈ Set.Icc (a ^ 2) (b ^ 2) := by
  have hw_pos : 0 < dotProduct w w := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  have ⟨hlo_S, hhi_S⟩ := sq_norm_mulVec_between_of_loewner_one hS_symm ha hS_lo hS_hi w
  rw [heq] at hlo_S hhi_S
  exact ⟨le_of_mul_le_mul_right hlo_S hw_pos, le_of_mul_le_mul_right hhi_S hw_pos⟩

private lemma loewner_square_commute_core {n : Type*} [Fintype n] [DecidableEq n]
    {At Bt Q S : Matrix n n ℝ} {a b : ℝ} (hBt : Bt.PosDef) (hS_symm : S.IsSymm)
    (hQ_comm : Commute Q At) (hQ_def : S = Q * At * Q)
    (hSB_mul_Q : CFC.sqrt Bt * Q = 1) (hQ_mul_SB : Q * CFC.sqrt Bt = 1)
    (hS_lo : a • (1 : Matrix n n ℝ) ≤ S) (hS_hi : S ≤ b • (1 : Matrix n n ℝ)) (ha : 0 ≤ a)
    {μ : ℝ} {y : n → ℝ} (hy : IsGenEigenpair (At * At) (Bt * Bt) μ y) :
    μ ∈ Set.Icc (a ^ 2) (b ^ 2) := by
  let SB := CFC.sqrt Bt
  have hAt_eq_S_Bt : At = S * Bt := by
    calc At = At * (Q * SB) := by rw [hQ_mul_SB, Matrix.mul_one]
      _ = (At * Q) * SB := by simp only [Matrix.mul_assoc]
      _ = (Q * At) * SB := by rw [← hQ_comm.eq]
      _ = (Q * At) * (Q * SB) * SB := by rw [hQ_mul_SB, Matrix.mul_one]
      _ = (Q * At * Q) * (SB * SB) := by simp only [Matrix.mul_assoc]
      _ = S * Bt := by rw [← hQ_def, CFC.sqrt_mul_sqrt_self Bt hBt.posSemidef.nonneg]
  have hAt_eq_Bt_S : At = Bt * S := by
    calc At = (SB * Q) * At := by rw [hSB_mul_Q, Matrix.one_mul]
      _ = SB * (Q * At) := by simp only [Matrix.mul_assoc]
      _ = SB * (At * Q) := by rw [hQ_comm.eq]
      _ = SB * (SB * Q) * (At * Q) := by rw [hSB_mul_Q, Matrix.mul_one]
      _ = (SB * SB) * (Q * At * Q) := by simp only [Matrix.mul_assoc]
      _ = Bt * S := by rw [← hQ_def, CFC.sqrt_mul_sqrt_self Bt hBt.posSemidef.nonneg]
  have hAt_sq : At * At = Bt * (S * S) * Bt := by
    calc At * At = (Bt * S) * (S * Bt) := by rw [← hAt_eq_Bt_S, ← hAt_eq_S_Bt]
      _ = Bt * (S * S) * Bt := by simp only [Matrix.mul_assoc]
  set w := Bt *ᵥ y
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hinj := mulVec_injective_iff_isUnit.mpr hBt.isUnit
    exact hy.ne_zero (hinj (by simpa [w, mulVec_zero] using hw0))
  have hBt_symm : Btᵀ = Bt := hBt.isHermitian.isSymm.eq
  have hLHS : dotProduct y ((At * At) *ᵥ y) = dotProduct (S *ᵥ w) (S *ᵥ w) := by
    rw [hAt_sq]
    calc dotProduct y ((Bt * (S * S) * Bt) *ᵥ y)
        = dotProduct y (Bt *ᵥ ((S * S * Bt) *ᵥ y)) := by
          rw [Matrix.mul_assoc Bt (S * S) Bt, ← mulVec_mulVec]
      _ = dotProduct (Btᵀ *ᵥ y) ((S * S * Bt) *ᵥ y) := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = dotProduct w ((S * S) *ᵥ w) := by rw [hBt_symm, ← mulVec_mulVec]
      _ = dotProduct w (S *ᵥ (S *ᵥ w)) := congrArg (dotProduct w) (mulVec_mulVec w S S).symm
      _ = dotProduct (Sᵀ *ᵥ w) (S *ᵥ w) := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = dotProduct (S *ᵥ w) (S *ᵥ w) := by rw [hS_symm.eq]
  have hRHS : dotProduct y ((Bt * Bt) *ᵥ y) = dotProduct w w := by
    calc dotProduct y ((Bt * Bt) *ᵥ y)
        = dotProduct y (Bt *ᵥ w) := by rw [← mulVec_mulVec]
      _ = dotProduct (Btᵀ *ᵥ y) w := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = dotProduct w w := by rw [hBt_symm]
  have heq : dotProduct (S *ᵥ w) (S *ᵥ w) = μ * dotProduct w w := by
    rw [← hLHS, ← hRHS, hy.mulVec_eq, dotProduct_smul, smul_eq_mul]
  exact loewner_square_rayleigh_mem_Icc hS_symm ha hS_lo hS_hi w hw_ne heq

/-- **Commuting Loewner squaring bound**: if `A, B, W : Matrix n n ℝ` are SPD with
`a • B ≤ A ≤ b • B` (`0 < a ≤ b`) and `W^{1/2} A W^{1/2}` commutes with `W^{1/2} B W^{1/2}`,
then every generalized eigenvalue `μ` of `(A * W * A, B * W * B)` lies in `[a ^ 2, b ^ 2]`. -/
theorem PosDef.loewner_square_genEigenpair_mem_Icc_of_commute {n : Type*} [Fintype n]
    {A B W : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) (hW : W.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hlo : a • B ≤ A) (hhi : A ≤ b • B)
    (hcomm :
      let _dec : DecidableEq n := Classical.decEq n
      Commute (CFC.sqrt W * A * CFC.sqrt W) (CFC.sqrt W * B * CFC.sqrt W))
    {μ : ℝ} {v : n → ℝ} (hv : IsGenEigenpair (A * W * A) (B * W * B) μ v) :
    μ ∈ Set.Icc (a ^ 2) (b ^ 2) := by
  classical
  set SW := CFC.sqrt W
  have hSW : SW.PosDef := hW.posDef_sqrt
  have hSW_symm : SWᵀ = SW := hSW.isHermitian.isSymm.eq
  have hSW_sq : SW * SW = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  set At := SW * A * SW
  set Bt := SW * B * SW
  have hBt : Bt.PosDef := hB.posDef_sqrt_mul_mul_sqrt hW
  have hA_cong : SWᵀ * (A * W * A) * SW = At * At := by
    rw [hSW_symm, ← hSW_sq]; simp only [At, Matrix.mul_assoc]
  have hB_cong : SWᵀ * (B * W * B) * SW = Bt * Bt := by
    rw [hSW_symm, ← hSW_sq]; simp only [Bt, Matrix.mul_assoc]
  obtain ⟨y, hy⟩ := (isGenEigenpair_transpose_mul_mul_iff hSW.isUnit μ).mp ⟨v, hv⟩
  rw [hA_cong, hB_cong] at hy
  have hspec_t : IsSpectrallyEquiv At Bt a b := by
    have h := (isSpectrallyEquiv_iff.mpr ⟨ha, hab, hlo, hhi⟩).transpose_mul_mul SW
    simpa only [At, Bt, hSW_symm] using h
  set Q := hBt.invSqrt
  have hQ_symm : Qᵀ = Q := hBt.isSymm_invSqrt.eq
  set S := Q * At * Q
  have hBt_Q : Q * Bt * Q = 1 := hBt.invSqrt_mul_self_mul_invSqrt
  have hS_spec : IsSpectrallyEquiv S 1 a b := by
    have h := hspec_t.transpose_mul_mul Q
    rwa [hQ_symm, hBt_Q] at h
  obtain ⟨_, _, hS_lo, hS_hi⟩ := hS_spec
  have hS_symm : S.IsSymm :=
    hBt.isSymm_invSqrt_mul_mul_invSqrt (hA.posDef_sqrt_mul_mul_sqrt hW).isHermitian.isSymm
  have hcomm_symm : Commute Bt At := hcomm.symm
  have hSB_comm_At : Commute (CFC.sqrt Bt) At := by
    rw [CFC.sqrt_eq_real_sqrt Bt hBt.posSemidef.nonneg]
    exact Commute.cfcₙ_real hcomm_symm Real.sqrt
  have hQ_comm_At : Commute Q At := by
    rw [Commute, SemiconjBy]
    have hSB_mul : CFC.sqrt Bt * Q = 1 := hBt.sqrt_mul_invSqrt
    have hQ_mul : Q * CFC.sqrt Bt = 1 := hBt.invSqrt_mul_sqrt
    calc Q * At = Q * At * (CFC.sqrt Bt * Q) := by rw [hSB_mul, Matrix.mul_one]
      _ = Q * (At * CFC.sqrt Bt) * Q := by simp only [Matrix.mul_assoc]
      _ = Q * (CFC.sqrt Bt * At) * Q := by rw [hSB_comm_At.symm.eq]
      _ = (Q * CFC.sqrt Bt) * At * Q := by simp only [Matrix.mul_assoc]
      _ = At * Q := by rw [hQ_mul, Matrix.one_mul]
  exact loewner_square_commute_core hBt hS_symm hQ_comm_At rfl hBt.sqrt_mul_invSqrt
    hBt.invSqrt_mul_sqrt hS_lo hS_hi ha.le hy

/-- **Non-commuting Loewner squaring separation witness** on `Fin 2`: there exist SPD matrices
`A, B, W : Matrix (Fin 2) (Fin 2) ℝ` with `IsSpectrallyEquiv A B (1 / 2) 2`, yet `(A * W * A)` and
`(B * W * B)` have a generalized eigenvalue strictly larger than `2 ^ 2 = 4`. -/
theorem exists_loewner_square_counterexample_fin_two :
    ∃ (A B W : Matrix (Fin 2) (Fin 2) ℝ) (_ : A.PosDef) (_ : B.PosDef) (_ : W.PosDef),
      IsSpectrallyEquiv A B (1 / 2) 2 ∧
      ∃ (μ : ℝ) (v : Fin 2 → ℝ), IsGenEigenpair (A * W * A) (B * W * B) μ v ∧
        μ ∉ Set.Icc ((1 / 2 : ℝ) ^ 2) ((2 : ℝ) ^ 2) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 9]
  let B_sqrt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 3]
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (5 : ℝ) / 4 else 3 / 4
  let A : Matrix (Fin 2) (Fin 2) ℝ := B_sqrt * S * B_sqrt
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hB : B.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB_sqrt : B_sqrt.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hW : W.PosDef := PosDef.one
  have hS_symm : S.IsSymm := IsSymm.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [S]
  have hS_lo : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ S := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hS_symm.sub (isSymm_one.smul _))) fun c ↦ ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, S, Matrix.of_apply]
    norm_num
    nlinarith [sq_nonneg (c 0 + c 1)]
  have hS_hi : S ≤ ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((isSymm_one.smul _).sub hS_symm)) fun c ↦ ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, S, Matrix.of_apply]
    norm_num
    nlinarith [sq_nonneg (c 0 - c 1)]
  have hS_spec : IsSpectrallyEquiv S 1 (1 / 2) 2 := ⟨by norm_num, by norm_num, hS_lo, hS_hi⟩
  have hS : S.PosDef := hS_spec.posDef hS_symm PosDef.one
  have hB_sqrt_sq : B_sqrt * B_sqrt = B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B_sqrt, B]; norm_num
  have hA : A.PosDef := by
    have hstar : star B_sqrt = B_sqrt := by
      rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        hB_sqrt.isHermitian.isSymm.eq]
    have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := S) hB_sqrt.isUnit).mpr hS
    rwa [hstar] at hconj
  have hspec : IsSpectrallyEquiv A B (1 / 2) 2 := by
    have h := hS_spec.transpose_mul_mul B_sqrt
    simpa only [hB_sqrt.isHermitian.isSymm.eq, Matrix.mul_one, hB_sqrt_sq] using h
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  have hB_symm : B.IsSymm := hB.isHermitian.isSymm
  let M : Matrix (Fin 2) (Fin 2) ℝ := B⁻¹ * (A * W * A) * B⁻¹
  have hM_symm : M.IsSymm := by
    have hAWA : (A * W * A)ᵀ = A * W * A := by
      rw [transpose_mul, hA_symm.eq, transpose_mul, hW.isHermitian.isSymm.eq, hA_symm.eq,
        ← Matrix.mul_assoc]
    dsimp only [M]
    rw [IsSymm, transpose_mul, transpose_mul, transpose_nonsing_inv, hB_symm.eq, hAWA]
    simp only [Matrix.mul_assoc]
  obtain ⟨w, hw1, heig⟩ := hM_symm.exists_unit_eigenvector_maxEigenvalue
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
  set μ := hM_symm.maxEigenvalue
  set v := B⁻¹ *ᵥ w
  have hv_ne : v ≠ 0 := fun hv0 ↦
    hw_ne (mulVec_injective_iff_isUnit.mpr hB.inv.isUnit (by simpa [v, mulVec_zero] using hv0))
  have hB_det : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB.isUnit
  have hv_eig : (A * W * A) *ᵥ v = μ • ((B * W * B) *ᵥ v) := by
    have h1 := congrArg (B *ᵥ ·) heig
    have hBM : B * M = (A * W * A) * B⁻¹ := by
      calc B * M = (B * B⁻¹) * ((A * W * A) * B⁻¹) := by simp only [M, Matrix.mul_assoc]
        _ = (A * W * A) * B⁻¹ := by rw [mul_nonsing_inv B hB_det, Matrix.one_mul]
    rw [mulVec_mulVec, hBM, mulVec_smul, ← mulVec_mulVec] at h1
    calc (A * W * A) *ᵥ v = μ • (B *ᵥ w) := h1
      _ = μ • ((B * W * B) *ᵥ (B⁻¹ *ᵥ w)) := by
          rw [show B * W * B = B * B by simp [W], mulVec_mulVec, Matrix.mul_assoc B B B⁻¹,
            mul_nonsing_inv B hB_det, Matrix.mul_one]
  have hB_inv : B⁻¹ = Matrix.diagonal ![(1 : ℝ), 1 / 9] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]
  have hμ_ge : (53 : ℝ) / 8 ≤ μ := by
    let e0 : Fin 2 → ℝ := ![1, 0]
    have he0_dot : dotProduct e0 e0 = 1 := by simp [e0, dotProduct, Fin.sum_univ_two]
    have hray := hM_symm.dotProduct_mulVec_le_maxEigenvalue_mul e0
    rw [he0_dot, mul_one] at hray
    have hcalc : dotProduct e0 (M *ᵥ e0) = 53 / 8 := by
      simp only [M, W, Matrix.mul_one, A, B_sqrt, S, hB_inv, e0, dotProduct, mulVec,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
    linarith
  have hnot_mem : μ ∉ Set.Icc ((1 / 2 : ℝ) ^ 2) ((2 : ℝ) ^ 2) := fun hmem ↦ by
    have : μ ≤ (2 : ℝ) ^ 2 := hmem.2
    linarith
  exact ⟨A, B, W, hA, hB, hW, hspec, μ, v, ⟨hv_ne, hv_eig⟩, hnot_mem⟩

/-- **Wielandt threshold non-vacuity and sharpness witness** on `Fin 2`:
1. There exist non-commuting SPD matrices `P₁, Q₁` with `1 < κ_2(P₁)`, `1 < κ_2(Q₁)`, and
   `δ_{P₁}^2 + δ_{Q₁}^2 < 1` (yielding `(P₁ * Q₁ + Q₁ * P₁).PosDef`);
2. Violating `δ_P^2 + δ_Q^2 < 1` can destroy positivity of `P * Q + Q * P`. -/
theorem exists_wielandt_separation_witness_fin_two :
    (∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef) (hQ : Q.PosDef),
      1 < hP.spectralCond ∧ 1 < hQ.spectralCond ∧
      ((hP.spectralCond - 1) / (hP.spectralCond + 1)) ^ 2 +
        ((hQ.spectralCond - 1) / (hQ.spectralCond + 1)) ^ 2 < 1 ∧
      (P * Q + Q * P).PosDef) ∧
    (∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef) (hQ : Q.PosDef),
      1 ≤ ((hP.spectralCond - 1) / (hP.spectralCond + 1)) ^ 2 +
        ((hQ.spectralCond - 1) / (hQ.spectralCond + 1)) ^ 2 ∧
      ¬ (P * Q + Q * P).PosDef) := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (3 : ℝ) / 5 else 4 / 5) else (if j = 0 then -4 / 5 else 3 / 5)
  have hR_orth : Rᵀ * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have spec_diag : ∀ {d₀ d₁ : ℝ}, 0 < d₀ → d₀ ≤ d₁ →
      ∀ (hD : (Matrix.diagonal ![d₀, d₁]).PosDef),
        hD.spectralCond = d₁ / d₀ := by
    intro d₀ d₁ hd₀ hd₀₁ hD
    have hDs := hD.isHermitian.isSymm
    have hquad : ∀ c : Fin 2 → ℝ,
        dotProduct c (Matrix.diagonal ![d₀, d₁] *ᵥ c) = d₀ * c 0 ^ 2 + d₁ * c 1 ^ 2 := fun c ↦ by
      simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
    have hmin_ge : d₀ ≤ hDs.minEigenvalue :=
      hDs.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
        rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]
        nlinarith [sq_nonneg (c 1)]
    have hmin_le : hDs.minEigenvalue ≤ d₀ := by
      have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
        have := congrFun h0 0; norm_num at this
      have heig : Matrix.diagonal ![d₀, d₁] *ᵥ ![1, 0] = d₀ • ![1, 0] := by
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
      exact (hDs.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
    have hmax_le : hDs.maxEigenvalue ≤ d₁ :=
      hDs.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
        rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]
        nlinarith [sq_nonneg (c 0)]
    have hmax_ge : d₁ ≤ hDs.maxEigenvalue := by
      have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
        have := congrFun h0 1; norm_num at this
      have heig : Matrix.diagonal ![d₀, d₁] *ᵥ ![0, 1] = d₁ • ![0, 1] := by
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
      exact (hDs.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2
    rw [PosDef.spectralCond_def, le_antisymm hmax_le hmax_ge, le_antisymm hmin_le hmin_ge]
  constructor
  · let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 2]
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := Rᵀ * P₁ * R
    have hP₁ : P₁.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hQ₁ : Q₁.PosDef := hP₁.transpose_mul_mul_of_orthogonal hR_orth
    have hkP₁ : hP₁.spectralCond = 2 := by
      have h := spec_diag (d₀ := 1) (d₁ := 2) one_pos (by norm_num) hP₁
      simpa using h
    have hkQ₁ : hQ₁.spectralCond = 2 := by
      have h := hP₁.spectralCond_congr_orthogonal hR_orth
      simpa [Q₁, hkP₁] using h
    have hwiel : ((hP₁.spectralCond - 1) / (hP₁.spectralCond + 1)) ^ 2 +
        ((hQ₁.spectralCond - 1) / (hQ₁.spectralCond + 1)) ^ 2 < 1 := by
      rw [hkP₁, hkQ₁]; norm_num
    refine ⟨P₁, Q₁, hP₁, hQ₁, by linarith, by linarith, hwiel,
      hP₁.isPosDef_mul_add_mul_of_wielandt hQ₁ hwiel⟩
  · let P₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 25]
    let D₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(25 : ℝ), 1]
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := Rᵀ * D₂ * R
    have hP₂ : P₂.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hD₂ : D₂.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hQ₂ : Q₂.PosDef := hD₂.transpose_mul_mul_of_orthogonal hR_orth
    have hkP₂ : hP₂.spectralCond = 25 := by
      have h := spec_diag (d₀ := 1) (d₁ := 25) one_pos (by norm_num) hP₂
      simpa using h
    have hkD₂ : hD₂.spectralCond = 25 := by
      have hDs := hD₂.isHermitian.isSymm
      have hquad : ∀ c : Fin 2 → ℝ, dotProduct c (D₂ *ᵥ c) = 25 * c 0 ^ 2 + c 1 ^ 2 := fun c ↦ by
        simp [D₂, dotProduct, mulVec, Fin.sum_univ_two]; ring
      have hmin : hDs.minEigenvalue = 1 := le_antisymm
        (by
          have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
            have := congrFun h0 1; norm_num at this
          have heig : D₂ *ᵥ ![0, 1] = (1 : ℝ) • ![0, 1] := by
            ext i; fin_cases i <;> simp [D₂, mulVec, dotProduct, Fin.sum_univ_two]
          exact (hDs.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1)
        (hDs.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
          rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]
          nlinarith [sq_nonneg (c 0)])
      have hmax : hDs.maxEigenvalue = 25 := le_antisymm
        (hDs.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
          rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]
          nlinarith [sq_nonneg (c 1)])
        (by
          have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
            have := congrFun h0 0; norm_num at this
          have heig : D₂ *ᵥ ![1, 0] = (25 : ℝ) • ![1, 0] := by
            ext i; fin_cases i <;> simp [D₂, mulVec, dotProduct, Fin.sum_univ_two]
          exact (hDs.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2)
      rw [PosDef.spectralCond_def, hmax, hmin, div_one]
    have hkQ₂ : hQ₂.spectralCond = 25 := by
      have h := hD₂.spectralCond_congr_orthogonal hR_orth
      simpa [Q₂, hkD₂] using h
    have hge1 : 1 ≤ ((hP₂.spectralCond - 1) / (hP₂.spectralCond + 1)) ^ 2 +
        ((hQ₂.spectralCond - 1) / (hQ₂.spectralCond + 1)) ^ 2 := by
      rw [hkP₂, hkQ₂]; norm_num
    refine ⟨P₂, Q₂, hP₂, hQ₂, hge1, fun hpd ↦ ?_⟩
    let v : Fin 2 → ℝ := ![-15, 1]
    have hv : v ≠ 0 := fun h0 ↦ by have := congrFun h0 1; norm_num [v] at this
    have hpos := hpd.dotProduct_mulVec_pos hv
    have hval : dotProduct (star v) ((P₂ * Q₂ + Q₂ * P₂) *ᵥ v) < 0 := by
      rw [star_trivial]
      simp only [v, P₂, Q₂, D₂, R, dotProduct, mulVec, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
    linarith

end WielandtAndLoewnerSquaring

end Matrix
