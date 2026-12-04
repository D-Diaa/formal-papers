module

public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import PaperLib.Probability.SpikedSampleCovariance.LowerEdgeKernel
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Probability.SpikedSampleCovariance.LowerEdgeTail
import PaperLib.Probability.SpikedSampleCovariance.SecularReduction

/-!
# Bai–Yin Smallest Eigenvalue Theorem at the Lower Marchenko–Pastur Spectral Edge

This module establishes the Bai–Yin (1993) almost-sure and in-probability convergence theorems for
the smallest eigenvalue of high-dimensional isotropic sample covariance matrices
`Matrix.sampleCovariance Z` (`n⁻¹ Z Zᵀ`) and row-wise design Gram matrices `n⁻¹ Xᵀ X` under
standardized finite fourth moments:

1. **Deterministic Hermitian & Design-Gram Spectral API**:
   - `Matrix.IsHermitian.posDef_iff_nthEigenvalue_pred_pos`,
   - `Matrix.IsHermitian.l2_opNorm_inv_eq_inv_nthEigenvalue_pred`,
   - `Matrix.IsHermitian.l2_opNorm_inv_le_of_le_nthEigenvalue_pred`,
   - `Matrix.sampleCovariance_transpose`.
2. **Bai–Yin Almost-Sure and In-Probability Smallest-Eigenvalue Theorems**:
   - `ProbabilityTheory.sampleCovariance_smallestEigenvalue_tendsto_ae`: unified limit
     `if c ≤ 1 then marchenkoPasturLowerEdge c else 0` across all aspect ratios `c > 0`,
   - `ProbabilityTheory.sampleCovariance_smallestEigenvalue_tendsto_ae_of_le_one`: limit
     `marchenkoPasturLowerEdge c = (1 - √c)²` when `0 < c ≤ 1`,
   - `ProbabilityTheory.sampleCovariance_smallestEigenvalue_tendstoInMeasure`,
   - `ProbabilityTheory.sampleCovariance_smallestEigenvalue_tendstoInMeasure_of_le_one`.
3. **Design-Gram Corollaries (`n⁻¹ Xᵀ X` for `n × d` Design Matrices `X`)**:
   - `ProbabilityTheory.designGram_smallestEigenvalue_tendsto_ae`: row-wise design Gram matrix
     `n⁻¹ X_kᵀ X_k` (`X_k = nestedMatrixSlice X (n k) (d k) ω`, `d k / n k → c ≤ 1`) has smallest
     eigenvalue converging a.s. to `(1 - √c)²`,
   - `ProbabilityTheory.ae_eventually_posDef_and_l2_opNorm_inv_designGram_le`: when `0 < c < 1`,
     almost surely eventually `n⁻¹ X_kᵀ X_k` is positive definite (`PosDef`), invertible (`IsUnit`),
     satisfies `(1 - √c)² / 2 ≤ vᵀ (n⁻¹ X_kᵀ X_k) v`, and `‖(n⁻¹ X_kᵀ X_k)⁻¹‖ ≤ 2 / (1 - √c)²`.
4. **Witnesses under standard Lean axioms & Hypothesis-Sharpness Counterexamples**:
   - `ProbabilityTheory.rademacher_sampleCovariance_smallestEigenvalue_tendsto_ae`: concrete
     Rademacher evaluation at `d_k = k + 1`, `n_k = 4(k + 1)` (`c = 1/4`, limit `(1 - 1/2)² = 1/4`),
   - `ProbabilityTheory.sampleCovariance_smallestEigenvalue_eq_zero_of_gt_one`: singular rectangular
     regime `c = 2 > 1` where `marchenkoPasturLowerEdge 2 = (1 - √2)² > 0` while `λ_{p_k - 1} = 0`,
   - `ProbabilityTheory.not_tendsto_smallestEigenvalue_zero_array`: failure of `(1 - √c)²` lower
     edge without unit-variance standardization.

## Main declarations

- `Matrix.IsHermitian.posDef_iff_nthEigenvalue_pred_pos`,
  `Matrix.IsHermitian.l2_opNorm_inv_eq_inv_nthEigenvalue_pred`,
  `Matrix.IsHermitian.l2_opNorm_inv_le_of_le_nthEigenvalue_pred`,
  `Matrix.sampleCovariance_transpose`.
- `ProbabilityTheory.sampleCovariance_smallestEigenvalue_tendsto_ae`,
  `ProbabilityTheory.sampleCovariance_smallestEigenvalue_tendsto_ae_of_le_one`,
  `ProbabilityTheory.sampleCovariance_smallestEigenvalue_tendstoInMeasure`,
  `ProbabilityTheory.sampleCovariance_smallestEigenvalue_tendstoInMeasure_of_le_one`,
  `ProbabilityTheory.designGram_smallestEigenvalue_tendsto_ae`,
  `ProbabilityTheory.ae_eventually_posDef_and_l2_opNorm_inv_designGram_le`,
  `ProbabilityTheory.rademacher_sampleCovariance_smallestEigenvalue_tendsto_ae`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix MatrixOrder NNReal
open scoped Matrix.Norms.L2Operator

namespace Matrix

/-! ### Section 1: Smallest-Eigenvalue PosDef, Inverse Operator Norm, and Design Gram Identity -/

/-- A `p × p` real Hermitian matrix (`Nonempty (Fin p)`) is positive definite if and only if its
smallest eigenvalue `hA.nthEigenvalue (p - 1)` is strictly positive. -/
theorem IsHermitian.posDef_iff_nthEigenvalue_pred_pos {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    A.PosDef ↔ 0 < hA.nthEigenvalue (p - 1) := by
  have hp_pos : 0 < p := Fin.pos_iff_nonempty.mpr ‹_›
  have hpred_lt : p - 1 < Fintype.card (Fin p) := by simp; omega
  rw [hA.posDef_iff_eigenvalues_pos, hA.nthEigenvalue_of_lt hpred_lt]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  constructor
  · intro hall
    have heq : hA.eigenvalues (e ⟨p - 1, hpred_lt⟩) = hA.eigenvalues₀ ⟨p - 1, hpred_lt⟩ :=
      hA.eigenvalues_apply_equivOfCardEq ⟨p - 1, hpred_lt⟩
    rw [← heq]; exact hall _
  · intro hmin i
    have heq : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
      simpa [e] using hA.eigenvalues_apply_equivOfCardEq (e.symm i)
    rw [heq]
    have hle : hA.eigenvalues₀ ⟨p - 1, hpred_lt⟩ ≤ hA.eigenvalues₀ (e.symm i) :=
      hA.eigenvalues₀_antitone (by
        change (e.symm i).val ≤ p - 1
        have := (e.symm i).isLt; simp at this; omega)
    exact hmin.trans_le hle

/-- Rayleigh-quotient lower bound for any real Hermitian matrix in terms of its smallest eigenvalue:
`hA.nthEigenvalue (p - 1) * ‖v‖ ^ 2 ≤ star v ⬝ᵥ (A *ᵥ v)` (expressed on `Fin p → ℝ`). -/
theorem IsHermitian.nthEigenvalue_pred_mul_dotProduct_le {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (v : Fin p → ℝ) :
    hA.nthEigenvalue (p - 1) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  set μ := hA.nthEigenvalue (p - 1)
  have hp_pos : 0 < p := Fin.pos_iff_nonempty.mpr ‹_›
  have hpred_lt : p - 1 < Fintype.card (Fin p) := by simp; omega
  have hshift_H : (A - μ • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian :=
    hA.sub (Matrix.isHermitian_one.smul (star_trivial μ))
  have hshift_psd : (A - μ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
    rw [hshift_H.posSemidef_iff_eigenvalues_nonneg]
    intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    have heq1 : hshift_H.eigenvalues i = hshift_H.eigenvalues₀ (e.symm i) := by
      simpa [e] using hshift_H.eigenvalues_apply_equivOfCardEq (e.symm i)
    rw [Pi.zero_apply, heq1, hA.eigenvalues₀_sub_smul_one μ (e.symm i)]
    have hμ_eq : μ = hA.eigenvalues₀ ⟨p - 1, hpred_lt⟩ := hA.nthEigenvalue_of_lt hpred_lt
    rw [hμ_eq, sub_nonneg]
    exact hA.eigenvalues₀_antitone (by
      change (e.symm i).val ≤ p - 1
      have := (e.symm i).isLt; simp at this; omega)
  have hnn := hshift_psd.dotProduct_mulVec_nonneg v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] at hnn
  exact hnn

/-- For a positive-definite `p × p` real matrix (`Nonempty (Fin p)`), the Euclidean operator norm of
`A⁻¹` equals `(hA.isHermitian.nthEigenvalue (p - 1))⁻¹`. -/
theorem PosDef.l2_opNorm_inv_eq_inv_nthEigenvalue_pred {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    ‖A⁻¹‖ = (hA.isHermitian.nthEigenvalue (p - 1))⁻¹ := by
  have hp_pos : 0 < p := Fin.pos_iff_nonempty.mpr ‹_›
  have hpred_lt : p - 1 < Fintype.card (Fin p) := by simp; omega
  have h0_notMem : (0 : ℝ) ∉ spectrum ℝ A := by
    rw [hA.isHermitian.spectrum_eq_image_range]
    rintro ⟨_, ⟨i, rfl⟩, h0⟩
    exact (hA.eigenvalues_pos i).ne' h0
  have hnorm := hA.isHermitian.l2_opNorm_inv_sub_smul_one h0_notMem
  simp only [zero_smul, sub_zero, RCLike.ofReal_real_eq_id, id_eq] at hnorm
  rw [hnorm]
  have hmin_pos : 0 < hA.isHermitian.nthEigenvalue (p - 1) :=
    (hA.isHermitian.posDef_iff_nthEigenvalue_pred_pos).mp hA
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hmin_pos.le)).2 fun i ↦ ?_
    have hi_pos : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hi_pos, hA.isHermitian.nthEigenvalue_of_lt hpred_lt]
    have heq : hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ (e.symm i) := by
      simpa [e] using hA.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i)
    rw [heq]
    refine inv_anti₀ ?_ (hA.isHermitian.eigenvalues₀_antitone ?_)
    · rwa [← hA.isHermitian.nthEigenvalue_of_lt hpred_lt]
    · change (e.symm i).val ≤ p - 1
      have := (e.symm i).isLt; simp at this; omega
  · set i₀ := e ⟨p - 1, hpred_lt⟩
    have heq : hA.isHermitian.eigenvalues i₀ = hA.isHermitian.nthEigenvalue (p - 1) := by
      rw [hA.isHermitian.nthEigenvalue_of_lt hpred_lt]
      exact hA.isHermitian.eigenvalues_apply_equivOfCardEq ⟨p - 1, hpred_lt⟩
    calc (hA.isHermitian.nthEigenvalue (p - 1))⁻¹
        = ‖(hA.isHermitian.eigenvalues i₀)⁻¹‖ := by
            rw [heq, Real.norm_eq_abs, abs_inv, abs_of_pos hmin_pos]
      _ ≤ ‖fun j : Fin p ↦ (hA.isHermitian.eigenvalues j)⁻¹‖ :=
            norm_le_pi_norm (fun j : Fin p ↦ (hA.isHermitian.eigenvalues j)⁻¹) i₀

/-- If a real Hermitian `p × p` matrix `A` has smallest eigenvalue `≥ c > 0`, then `A` is positive
definite, invertible (`IsUnit A`), and satisfies `‖A⁻¹‖ ≤ c⁻¹`. -/
theorem IsHermitian.posDef_and_l2_opNorm_inv_le_of_le_nthEigenvalue_pred {p : ℕ}
    [Nonempty (Fin p)] {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 < c) (hle : c ≤ hA.nthEigenvalue (p - 1)) :
    A.PosDef ∧ IsUnit A ∧ ‖A⁻¹‖ ≤ c⁻¹ := by
  have hpd : A.PosDef := hA.posDef_iff_nthEigenvalue_pred_pos.mpr (hc.trans_le hle)
  refine ⟨hpd, hpd.isUnit, ?_⟩
  rw [hpd.l2_opNorm_inv_eq_inv_nthEigenvalue_pred]
  exact inv_anti₀ hc hle

/-- For an `n × d` real design matrix `X`, the sample covariance of `Xᵀ` (`d × n`) is the empirical
design Gram matrix `n⁻¹ Xᵀ X`. -/
theorem sampleCovariance_transpose {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    sampleCovariance Xᵀ = (1 / (n : ℝ)) • (Xᵀ * X) := by
  rw [sampleCovariance_def, Fintype.card_fin, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose]

end Matrix

namespace ProbabilityTheory

/-! ### Section 2: Bai–Yin Almost-Sure and In-Probability Smallest-Eigenvalue Theorems -/

/-- **Bai–Yin Almost-Sure Smallest Eigenvalue Theorem** (Bai–Yin, 1993, Theorem 2): under a
Marchenko–Pastur schedule `p k / n k → c > 0` with strictly increasing sample sizes `StrictMono n`
and a standardized fourth-moment i.i.d. array `X : Ω → ℕ × ℕ → ℝ` with bound `M₄ > 0`, the smallest
eigenvalue `λ_{p_k - 1}(S_k)` of `Matrix.sampleCovariance (nestedMatrixSlice X (p k) (n k) ω)`
converges almost surely to `marchenkoPasturLowerEdge c = (1 - √c)²` when `c ≤ 1` and to `0` when
`1 < c`. -/
theorem sampleCovariance_smallestEigenvalue_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_sampleCovariance
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue (p k - 1))
      atTop (𝓝 (if c ≤ 1 then marchenkoPasturLowerEdge c else 0)) :=
  ae_tendsto_nthEigenvalue_pred_sampleCovariance hS hn_mono hM₄ hX

/-- **Bai–Yin Almost-Sure Smallest Eigenvalue Theorem (`0 < c ≤ 1`)**: when `p k / n k → c` with
`0 < c ≤ 1`, the smallest eigenvalue `λ_{p_k - 1}(S_k)` converges almost surely to
`marchenkoPasturLowerEdge c = (1 - √c)²`. -/
theorem sampleCovariance_smallestEigenvalue_tendsto_ae_of_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hc_le1 : c ≤ 1) (hn_mono : StrictMono n)
    (hM₄ : 0 < M₄) {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_sampleCovariance
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue (p k - 1))
      atTop (𝓝 (marchenkoPasturLowerEdge c)) :=
  ae_tendsto_nthEigenvalue_pred_sampleCovariance_of_le_one hS hc_le1 hn_mono hM₄ hX

private lemma aestronglyMeasurable_smallestEigenvalue_sampleCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p n : ℕ} {M₄ : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M₄) :
    AEStronglyMeasurable
      (fun ω ↦ (Matrix.isHermitian_sampleCovariance (Z ω)).nthEigenvalue (p - 1)) P := by
  refine Matrix.aestronglyMeasurable_nthEigenvalue
    (fun ω ↦ Matrix.isHermitian_sampleCovariance (Z ω)) (fun i j ↦ ?_) (p - 1)
  have hrew : (fun ω ↦ Matrix.sampleCovariance (Z ω) i j) =
      fun ω ↦ (1 / (n : ℝ)) * ∑ l : Fin n, Z ω i l * Z ω j l := by
    ext ω
    rw [Matrix.sampleCovariance_def, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply]
    simp
  rw [hrew]
  exact aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
    ((hZ.integrable_entry i l).aestronglyMeasurable).mul
      (hZ.integrable_entry j l).aestronglyMeasurable)

/-- **Bai–Yin Smallest Eigenvalue Theorem in Probability**: under `IsMarchenkoPasturSchedule p n c`,
`StrictMono n`, and `IsStandardizedFourthMomentIIDArray X P M₄`, `λ_{p_k - 1}(S_k)` converges in
measure to `if c ≤ 1 then marchenkoPasturLowerEdge c else 0`. -/
theorem sampleCovariance_smallestEigenvalue_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    TendstoInMeasure P
      (fun k ω ↦ (Matrix.isHermitian_sampleCovariance
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue (p k - 1))
      atTop (fun _ ↦ if c ≤ 1 then marchenkoPasturLowerEdge c else 0) :=
  tendstoInMeasure_of_probMeasure_ae
    (fun k ↦ aestronglyMeasurable_smallestEigenvalue_sampleCovariance
      (hX.isStandardizedFourthMomentMatrix_nestedMatrixSlice (p k) (n k)))
    (sampleCovariance_smallestEigenvalue_tendsto_ae hS hn_mono hM₄ hX)

/-- **Bai–Yin Smallest Eigenvalue Theorem in Probability (`0 < c ≤ 1`)**. -/
theorem sampleCovariance_smallestEigenvalue_tendstoInMeasure_of_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hc_le1 : c ≤ 1) (hn_mono : StrictMono n)
    (hM₄ : 0 < M₄) {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    TendstoInMeasure P
      (fun k ω ↦ (Matrix.isHermitian_sampleCovariance
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue (p k - 1))
      atTop (fun _ ↦ marchenkoPasturLowerEdge c) :=
  tendstoInMeasure_of_probMeasure_ae
    (fun k ↦ aestronglyMeasurable_smallestEigenvalue_sampleCovariance
      (hX.isStandardizedFourthMomentMatrix_nestedMatrixSlice (p k) (n k)))
    (sampleCovariance_smallestEigenvalue_tendsto_ae_of_le_one hS hc_le1 hn_mono hM₄ hX)

/-! ### Section 3: Row-Wise Design Gram Matrix Corollaries (`n⁻¹ Xᵀ X` for `n × d` Design `X`) -/

/-- Transposing the `(i, j)` indices of a standardized fourth-moment i.i.d. array preserves
`IsStandardizedFourthMomentIIDArray`. -/
theorem IsStandardizedFourthMomentIIDArray.prodSwap
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M₄ : ℝ}
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    IsStandardizedFourthMomentIIDArray (fun ω q ↦ X ω q.swap) P M₄ := by
  rw [isStandardizedFourthMomentIIDArray_iff] at hX ⊢
  rcases hX with ⟨hind, hid, hint1, hmean, hvar, hint4, hle4⟩
  refine ⟨hind.precomp Prod.swap_injective, fun q ↦ hid q.swap, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hint1
  · simpa using hmean
  · simpa using hvar
  · simpa using hint4
  · simpa using hle4

/-- **Bai–Yin Design Gram Smallest-Eigenvalue Theorem**: for an `n_k × d_k` row-observation design
matrix `X_k(ω) = nestedMatrixSlice X (n k) (d k) ω` (`d k / n k → c ≤ 1`, `StrictMono n`), the
smallest eigenvalue of the `d_k × d_k` design Gram matrix `(1 / (n k : ℝ)) • (X_kᵀ * X_k)` converges
almost surely to `marchenkoPasturLowerEdge c = (1 - √c)²`. -/
theorem designGram_smallestEigenvalue_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} [∀ k, Nonempty (Fin (d k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule d n c) (hc_le1 : c ≤ 1) (hn_mono : StrictMono n)
    (hM₄ : 0 < M₄) {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦
        let Xk := nestedMatrixSlice X (n k) (d k) ω
        ((Matrix.posSemidef_conjTranspose_mul_self Xk).smul
          (show (0 : ℝ) ≤ 1 / (n k : ℝ) by positivity)).isHermitian.nthEigenvalue (d k - 1))
      atTop (𝓝 (marchenkoPasturLowerEdge c)) := by
  have htr := sampleCovariance_smallestEigenvalue_tendsto_ae_of_le_one hS hc_le1 hn_mono hM₄
    hX.prodSwap
  filter_upwards [htr] with ω hω
  refine hω.congr fun k ↦ ?_
  set Xk := nestedMatrixSlice X (n k) (d k) ω
  have hslice : nestedMatrixSlice (fun ω' q ↦ X ω' q.swap) (d k) (n k) ω = Xkᵀ := by
    ext i j; simp [Xk, nestedMatrixSlice_apply]
  have hmat : Matrix.sampleCovariance (nestedMatrixSlice (fun ω' q ↦ X ω' q.swap) (d k) (n k) ω) =
      (1 / (n k : ℝ)) • (Xkᴴ * Xk) := by
    rw [hslice, Matrix.sampleCovariance_transpose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hmat) _

/-- **Eventual Positive Definiteness, Strong Convexity Lower Bound, and Inverse Operator-Norm Bound
for Design Gram Matrices (`0 < c < 1`)**: when `d k / n k → c ∈ (0, 1)` with `StrictMono n`, almost
surely eventually for all `k`, `G_k = (1 / (n k : ℝ)) • (X_kᵀ * X_k)` satisfies:
1. `G_k.PosDef` and `IsUnit G_k`,
2. `((1 - √c)² / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G_k *ᵥ v)` for all `v : Fin (d k) → ℝ`,
3. `‖G_k⁻¹‖ ≤ 2 / (1 - √c)²`. -/
theorem ae_eventually_posDef_and_l2_opNorm_inv_designGram_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} [∀ k, Nonempty (Fin (d k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule d n c) (hc_lt1 : c < 1) (hn_mono : StrictMono n)
    (hM₄ : 0 < M₄) {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      let Xk := nestedMatrixSlice X (n k) (d k) ω
      let Gk : Matrix (Fin (d k)) (Fin (d k)) ℝ := (1 / (n k : ℝ)) • (Xkᵀ * Xk)
      Gk.PosDef ∧ IsUnit Gk ∧
        (∀ v : Fin (d k) → ℝ, (marchenkoPasturLowerEdge c / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Gk *ᵥ v)) ∧
        ‖Gk⁻¹‖ ≤ 2 / marchenkoPasturLowerEdge c := by
  have hedge_pos : 0 < marchenkoPasturLowerEdge c := by
    rw [marchenkoPasturLowerEdge_def]
    have hsq_lt1 : Real.sqrt c < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    exact sq_pos_of_pos (sub_pos.mpr hsq_lt1)
  have hhalf_pos : 0 < marchenkoPasturLowerEdge c / 2 := half_pos hedge_pos
  have hlt : marchenkoPasturLowerEdge c / 2 < marchenkoPasturLowerEdge c :=
    half_lt_self hedge_pos
  filter_upwards [designGram_smallestEigenvalue_tendsto_ae hS hc_lt1.le hn_mono hM₄ hX] with ω hω
  filter_upwards [hω.eventually (Ici_mem_nhds hlt)] with k hk
  intro Xk Gk
  have hGk_eq : Gk = (1 / (n k : ℝ)) • (Xkᴴ * Xk) := by
    dsimp only [Gk]; rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hGH : Gk.IsHermitian := by
    rw [hGk_eq]
    exact ((Matrix.posSemidef_conjTranspose_mul_self Xk).smul
      (show (0 : ℝ) ≤ 1 / (n k : ℝ) by positivity)).isHermitian
  have hk' : marchenkoPasturLowerEdge c / 2 ≤ hGH.nthEigenvalue (d k - 1) := by
    have heq := Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq hGH
      ((Matrix.posSemidef_conjTranspose_mul_self Xk).smul
        (show (0 : ℝ) ≤ 1 / (n k : ℝ) by positivity)).isHermitian
      (congrArg Matrix.charpoly hGk_eq) (d k - 1)
    rw [heq]; exact hk
  obtain ⟨hpd, hu, hinv⟩ := hGH.posDef_and_l2_opNorm_inv_le_of_le_nthEigenvalue_pred hhalf_pos hk'
  refine ⟨hpd, hu, fun v ↦ ?_, ?_⟩
  · have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    exact (mul_le_mul_of_nonneg_right hk' hv_nn).trans
      (hGH.nthEigenvalue_pred_mul_dotProduct_le v)
  · exact hinv.trans_eq (inv_div (marchenkoPasturLowerEdge c) 2)

/-! ### Section 4: Concrete Rademacher Witness and Hypothesis-Sharpness Counterexamples -/

/-- **Concrete Rademacher witness (`c = 1 / 4`, limit `(1 - 1 / 2)² = 1 / 4`)**: for the rectangular
schedule `p k = k + 1`, `n k = 4 * (k + 1)` on `rademacherNestedArray`, the smallest eigenvalue
`λ_k(S_k)` converges almost surely to `1 / 4`. -/
theorem rademacher_sampleCovariance_smallestEigenvalue_tendsto_ae :
    ∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
      (fun k ↦ (Matrix.isHermitian_sampleCovariance
        (nestedMatrixSlice rademacherNestedArray (k + 1) (4 * (k + 1)) ω)).nthEigenvalue k)
      atTop (𝓝 (1 / 4 : ℝ)) := by
  have hsched : IsMarchenkoPasturSchedule (fun k ↦ k + 1) (fun k ↦ 4 * (k + 1)) (1 / 4) := by
    rw [isMarchenkoPasturSchedule_iff]
    refine ⟨fun k ↦ by omega, fun k ↦ by omega,
      (tendsto_add_atTop_nat 1).const_mul_atTop' (by omega), by norm_num, ?_⟩
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hk]
  have hedge : marchenkoPasturLowerEdge (1 / 4 : ℝ) = 1 / 4 := by
    rw [marchenkoPasturLowerEdge_def]
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [hsq]; norm_num
  have h := sampleCovariance_smallestEigenvalue_tendsto_ae_of_le_one hsched (by norm_num)
    (fun a b hab ↦ Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hab 1) (by omega))
    zero_lt_one isStandardizedFourthMomentIIDArray_rademacherNestedArray
  simpa only [hedge, Nat.add_sub_cancel] using h

/-- **Hypothesis-sharpness witness (`c > 1`)**: for `p k = 2 * (k + 1)` and `n k = k + 1` (`c = 2`),
`marchenkoPasturLowerEdge 2 = (1 - √2)² > 0`, whereas the smallest eigenvalue `λ_{p_k - 1}(S_k)` is
identically `0` for every `k` and `ω`. -/
theorem sampleCovariance_smallestEigenvalue_eq_zero_of_gt_one :
    0 < marchenkoPasturLowerEdge 2 ∧
      ∀ (ω : RademacherArraySpace) (k : ℕ),
        (Matrix.isHermitian_sampleCovariance
          (nestedMatrixSlice rademacherNestedArray (2 * (k + 1)) (k + 1) ω)).nthEigenvalue
            (2 * (k + 1) - 1) = 0 := by
  refine ⟨?_, fun ω k ↦ ?_⟩
  · rw [marchenkoPasturLowerEdge_def]
    have hgt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hgt.ne)
  · set Zk := nestedMatrixSlice rademacherNestedArray (2 * (k + 1)) (k + 1) ω
    set S := Matrix.sampleCovariance Zk
    have hSH := Matrix.isHermitian_sampleCovariance Zk
    have hpred_lt : 2 * (k + 1) - 1 < Fintype.card (Fin (2 * (k + 1))) := by simp
    have hge : 0 ≤ hSH.nthEigenvalue (2 * (k + 1) - 1) :=
      (Matrix.posSemidef_sampleCovariance Zk).nthEigenvalue_nonneg _
    have hrank : S.rank ≤ k + 1 := by
      have hfac : S = (((k + 1 : ℕ) : ℝ)⁻¹ • Zk) * Zkᴴ := by
        dsimp only [S]
        rw [Matrix.sampleCovariance_def, Fintype.card_fin, one_div, Matrix.smul_mul]
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans
        (by simpa [Fintype.card_fin] using Matrix.rank_le_width (((k + 1 : ℕ) : ℝ)⁻¹ • Zk))
    have hle : hSH.nthEigenvalue (2 * (k + 1) - 1) ≤ 0 := by
      rw [hSH.nthEigenvalue_of_lt hpred_lt]
      exact hSH.eigenvalues₀_nonpos_of_rank_le hrank ⟨2 * (k + 1) - 1, hpred_lt⟩
        (show k + 1 ≤ 2 * (k + 1) - 1 by omega)
    exact le_antisymm hle hge

/-- **Hypothesis-sharpness witness (failure without unit-variance standardization)**: for the
identically zero array (`𝔼 X² = 0 ≠ 1`), at `p k = k + 1`, `n k = 4 * (k + 1)` (`c = 1 / 4`), the
smallest eigenvalue is identically `0` and fails to converge to `marchenkoPasturLowerEdge (1/4)`. -/
theorem not_tendsto_smallestEigenvalue_zero_array :
    ¬ Tendsto
      (fun k : ℕ ↦ (Matrix.isHermitian_sampleCovariance
        (nestedMatrixSlice (fun (_ : RademacherArraySpace) (_ : ℕ × ℕ) ↦ (0 : ℝ))
          (k + 1) (4 * (k + 1)) default)).nthEigenvalue k)
      atTop (𝓝 (marchenkoPasturLowerEdge (1 / 4))) := by
  have hzero : ∀ k : ℕ, (Matrix.isHermitian_sampleCovariance
      (nestedMatrixSlice (fun (_ : RademacherArraySpace) (_ : ℕ × ℕ) ↦ (0 : ℝ))
        (k + 1) (4 * (k + 1)) default)).nthEigenvalue k = 0 := by
    intro k
    set Z0 := nestedMatrixSlice (fun (_ : RademacherArraySpace) (_ : ℕ × ℕ) ↦ (0 : ℝ))
      (k + 1) (4 * (k + 1)) default
    have hz : Z0 = 0 := by ext i j; simp [Z0, nestedMatrixSlice_apply]
    have hS0 : Matrix.sampleCovariance Z0 = 0 := by
      rw [hz]; simp [Matrix.sampleCovariance_def]
    have hlt : k < Fintype.card (Fin (k + 1)) := by simp
    have hH0 : (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).IsHermitian := Matrix.isHermitian_zero
    have heq := Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq
      (Matrix.isHermitian_sampleCovariance Z0) hH0
      (congrArg Matrix.charpoly hS0) k
    rw [heq, hH0.nthEigenvalue_of_lt hlt]
    have h0_ev : hH0.eigenvalues = 0 := hH0.eigenvalues_eq_zero_iff.mpr rfl
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (k + 1))))
    have h1 := hH0.eigenvalues_apply_equivOfCardEq ⟨k, hlt⟩
    rw [h0_ev] at h1; exact h1.symm
  simp_rw [hzero]
  have hedge : marchenkoPasturLowerEdge (1 / 4 : ℝ) = 1 / 4 := by
    rw [marchenkoPasturLowerEdge_def]
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [hsq]; norm_num
  rw [hedge]
  intro ht
  have := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at this

end ProbabilityTheory
