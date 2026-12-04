/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.SymmetricEntryLaw
public import PaperLib.Probability.RandomMatrix.CompressibleInvertibility

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.RandomMatrixUniversality.SubgaussianMatrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Subspace Gaussian Fourier Small-Ball Bound and Bipartite-Complement Projection

This module develops the anti-concentration infrastructure underlying the Rudelson--Vershynin
no-gaps eigenvector delocalization theorem for real symmetric sub-Gaussian random matrices:
1. **Entry-law bridge**
   (`ProbabilityTheory.HasSymmEntryLaw.isCenteredUnitVarSubgaussianSymmMatrix`): embeds any
   `HasSymmEntryLaw A μ P` ensemble (`μ ∈ Γ_B`) into `IsCenteredUnitVarSubgaussianSymmMatrix`.
2. **Subspace Gaussian Fourier small-ball inequality**
   (`ProbabilityTheory.measureReal_mulVec_le_of_charFun_proj`): bounds
   `ℙ(‖Q *ᵥ Z - z₀‖₂ ≤ τ)` for row-orthonormal `Q` (`Q * Qᵀ = 1`) via Gaussian Esseen Fourier
   inversion, coordinatewise frequency truncation, and `stdGaussian` quadratic-form MGFs.
3. **Decoupled bipartite-complement projection small-ball bound**
   (`ProbabilityTheory.HasSymmEntryLaw.measureReal_exists_vec_block_add_le`): conditions on the
   `(Iᶜ, R)` block `Y`, projects onto `(range Y)ᗮ` to annihilate complement coordinates
   deterministically, and bounds the small-ball probability of the independent `(Iᶜ, I)` block `X`
   applied to an `ℓ_∞`-flat unit vector.
4. **Non-vacuity witness** (`ProbabilityTheory.exists_nontrivial_subspace_small_ball_witness`).

## Main declarations

* `ProbabilityTheory.HasSymmEntryLaw.isCenteredUnitVarSubgaussianSymmMatrix`
* `ProbabilityTheory.measureReal_mulVec_le_of_charFun_proj`
* `ProbabilityTheory.HasSymmEntryLaw.measureReal_exists_vec_block_add_le`
* `ProbabilityTheory.exists_nontrivial_subspace_small_ball_witness`
-/

public section
noncomputable section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. Entry-law bridge to sub-Gaussian symmetric matrix ensembles -/

section EntryLawBridge

/-- Any symmetric matrix ensemble `HasSymmEntryLaw A μ P` with entry law `μ ∈ Γ_B` satisfies
`IsCenteredUnitVarSubgaussianSymmMatrix` with variance proxy `32 * B ^ 2`. -/
theorem HasSymmEntryLaw.isCenteredUnitVarSubgaussianSymmMatrix {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B) :
    IsCenteredUnitVarSubgaussianSymmMatrix A P (Real.toNNReal (32 * B ^ 2)) := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  refine isCenteredUnitVarSubgaussianSymmMatrix_iff.mpr ⟨hA.isSymm, hA.measurable_entry,
    hA.iIndepFun_upperTri, fun i j _ ↦ ?_, fun i j _ ↦ ?_, fun i j _ ↦ ?_⟩
  · simpa using (hA.hasLaw i j).integral_eq.trans hμ.integral_eq_zero
  · exact ((hA.hasLaw i j).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).aestronglyMeasurable).trans hμ.integral_sq_eq_one
  · rw [show Real.toNNReal (32 * B ^ 2) = ⟨32 * B ^ 2, by positivity⟩ from
      NNReal.coe_injective (Real.coe_toNNReal _ (by positivity))]
    exact ((HasLaw.isSubgaussianUnitVar_iff (hA.hasLaw i j)).mpr hμ).hasSubgaussianMGF

end EntryLawBridge

/-! ### 2. Characteristic-function decay and subspace Gaussian Fourier small-ball bound -/

section SubspaceSmallBall

private abbrev γE (m : ℕ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  stdGaussian (EuclideanSpace ℝ (Fin m))

private lemma integrable_of_norm_le_one {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : α → E} (hm : AEStronglyMeasurable f μ)
    (hb : ∀ x, ‖f x‖ ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hm (ae_of_all μ hb)

private lemma norm_charFun_le_exp_of_hasLaw_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : Ω → ℝ} {B : ℝ}
    (hX : HasLaw X μ P) (hμ : IsSubgaussianUnitVar id μ B)
    {t : ℝ} (ht : |t| ≤ 1 / (24 * B ^ 3)) :
    ‖∫ ω, Complex.exp ((t * X ω : ℝ) * Complex.I) ∂P‖ ≤ Real.exp (-t ^ 2 / 4) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp inferInstance
  have hB : 0 < B := hμ.pos_bound
  obtain ⟨hμ_mb, hμ_mean, hμ_var⟩ := (isSubgaussianUnitVar_iff id μ B).mp hμ
  have hmean : ∫ x : ℝ, x ∂μ = 0 := by simpa using hμ_mean
  have hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1 := by simpa using hμ_var
  have h3_int : Integrable (fun x : ℝ ↦ |x| ^ 3) μ := by
    simpa only [Real.norm_eq_abs, id_eq] using
      (hμ_mb.memLp_natCast (k := 3) (by omega)).integrable_norm_pow (by omega)
  have h3_le : ∫ x : ℝ, |x| ^ 3 ∂μ ≤ 8 * B ^ 3 := by
    have h : ∫ x : ℝ, |x| ^ 3 ∂μ ≤ (B * Real.sqrt 3) ^ 3 := by
      simpa only [id_eq, Real.rpow_ofNat] using hμ_mb.integral_abs_rpow_le (p := 3) (by norm_num)
    have hs3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact h.trans
      ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs3 hμ_mb.nonneg) 3).trans_eq
        (by ring))
  have hcf_eq : ∫ ω, Complex.exp ((t * X ω : ℝ) * Complex.I) ∂P = charFun μ t := by
    rw [charFun_apply_real]
    simpa [Function.comp_def, Complex.ofReal_mul] using
      hX.integral_comp (f := fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
        (by fun_prop)
  rw [hcf_eq]
  refine (norm_charFun_le_exp_of_integral_eq_zero h3_int hmean t).trans (Real.exp_le_exp.mpr ?_)
  rw [hvar, mul_one, show |t| ^ 3 = t ^ 2 * |t| by rw [pow_succ, sq_abs]]
  have hprod : |t| * (∫ x : ℝ, |x| ^ 3 ∂μ) ≤ 1 / 3 :=
    (mul_le_mul ht h3_le (integral_nonneg fun _ ↦ by positivity) (by positivity)).trans_eq
      (by field_simp [hB.ne']; ring)
  have hcub :
      (2 / 3 : ℝ) * (t ^ 2 * |t|) * (∫ x : ℝ, |x| ^ 3 ∂μ) ≤ (2 / 9 : ℝ) * t ^ 2 := by
    rw [show (2 / 3 : ℝ) * (t ^ 2 * |t|) * (∫ x : ℝ, |x| ^ 3 ∂μ) =
      ((2 / 3 : ℝ) * t ^ 2) * (|t| * ∫ x : ℝ, |x| ^ 3 ∂μ) by ring]
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)
  nlinarith [sq_nonneg t]

private lemma sum_sq_mul_eq_norm_sq {m N : ℕ} {Q : Matrix (Fin m) (Fin N) ℝ} (hQ : Q * Qᵀ = 1)
    (g : EuclideanSpace ℝ (Fin m)) : ∑ a : Fin N, (Qᵀ *ᵥ g.ofLp) a ^ 2 = ‖g‖ ^ 2 := by
  have hcol (i j : Fin m) : ∑ a : Fin N, Q i a * Q j a = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQ i) j
  calc ∑ a : Fin N, (Qᵀ *ᵥ g.ofLp) a ^ 2
      = ∑ a : Fin N, ∑ i : Fin m, ∑ j : Fin m, g.ofLp i * g.ofLp j * (Q i a * Q j a) :=
        Finset.sum_congr rfl fun a _ ↦ by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sq, Finset.sum_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : Fin m, ∑ j : Fin m, g.ofLp i * g.ofLp j * ∑ a : Fin N, Q i a * Q j a := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ i : Fin m, g.ofLp i ^ 2 := by simp [hcol, sq]
    _ = ‖g‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma sum_col_sq_le_one_of_mul_transpose_eq_one {m N : ℕ} {Q : Matrix (Fin m) (Fin N) ℝ}
    (hQ : Q * Qᵀ = 1) (a : Fin N) : ∑ i : Fin m, Q i a ^ 2 ≤ 1 := by
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ Q i a
  have hle : ((Qᵀ *ᵥ v.ofLp) a) ^ 2 ≤ ∑ b : Fin N, (Qᵀ *ᵥ v.ofLp) b ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have hv : (Qᵀ *ᵥ v.ofLp) a = ∑ i : Fin m, Q i a ^ 2 := by
    simp [Matrix.mulVec, dotProduct, v, sq]
  rw [hv, sum_sq_mul_eq_norm_sq hQ v, EuclideanSpace.norm_sq_eq] at hle
  simp only [v, Real.norm_eq_abs, sq_abs] at hle
  nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (Q i a)]

private lemma le_rows_of_mul_transpose_eq_one {m N : ℕ} {Q : Matrix (Fin m) (Fin N) ℝ}
    (hQ : Q * Qᵀ = 1) : m ≤ N := by
  have h1 : (m : ℝ) = ∑ i : Fin m, ∑ a : Fin N, Q i a ^ 2 := by
    simpa [Matrix.trace, Matrix.mul_apply, sq] using (congrArg Matrix.trace hQ).symm
  have hle : ∑ a : Fin N, ∑ i : Fin m, Q i a ^ 2 ≤ (N : ℝ) :=
    (Finset.sum_le_sum fun a _ ↦
      sum_col_sq_le_one_of_mul_transpose_eq_one hQ a).trans_eq (by simp)
  exact_mod_cast (h1.trans Finset.sum_comm).trans_le hle

private lemma integral_exp_quadForm_compl_le {m N : ℕ} {Q : Matrix (Fin m) (Fin N) ℝ}
    (hQ : Q * Qᵀ = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (T : Finset (Fin N))
    (hTm : T.card ≤ m) :
    ∫ g, Real.exp (-(1 / (2 * s ^ 2)) * ∑ a ∈ Tᶜ, (Qᵀ *ᵥ g.ofLp) a ^ 2) ∂(γE m) ≤
      s ^ (m - T.card) := by
  let S : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ∑ a ∈ Tᶜ, Q i a * Q j a
  have hS_herm : S.IsHermitian := by
    ext i j; simp only [S, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hquad (g : EuclideanSpace ℝ (Fin m)) :
      ⟪g, S.toEuclideanLin g⟫_ℝ = ∑ a ∈ Tᶜ, (Qᵀ *ᵥ g.ofLp) a ^ 2 := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, S, Matrix.of_apply, Matrix.transpose_apply]
    calc ∑ i : Fin m, (∑ j : Fin m, (∑ a ∈ Tᶜ, Q i a * Q j a) * g.ofLp j) * g.ofLp i
        = ∑ i : Fin m, ∑ a ∈ Tᶜ, ∑ j : Fin m, Q i a * Q j a * g.ofLp j * g.ofLp i :=
          Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = ∑ a ∈ Tᶜ, (∑ i : Fin m, Q i a * g.ofLp i) ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have heig_bounds (j : Fin m) : 0 ≤ hS_herm.eigenvalues j ∧ hS_herm.eigenvalues j ≤ 1 := by
    let ej := hS_herm.eigenvectorBasis j
    have hej_norm : ‖ej‖ = 1 := hS_herm.eigenvectorBasis.orthonormal.1 j
    have hSej : ⟪ej, S.toEuclideanLin ej⟫_ℝ = hS_herm.eigenvalues j := by
      rw [hS_herm.toEuclideanLin_eigenvectorBasis, real_inner_smul_right,
        RCLike.ofReal_real_eq_id, id_eq, real_inner_self_eq_norm_sq, hej_norm]; ring
    rw [← hSej, hquad ej]; refine ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ sq_nonneg _).trans_eq (by rw [sum_sq_mul_eq_norm_sq hQ ej, hej_norm, one_pow])
  have htr_ge : ((m - T.card : ℕ) : ℝ) ≤ ∑ j : Fin m, hS_herm.eigenvalues j := by
    have htr_eq := hS_herm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr_eq
    rw [← htr_eq, show S.trace = ∑ a ∈ Tᶜ, ∑ i : Fin m, Q i a ^ 2 by
      simp only [Matrix.trace, Matrix.diag, S, Matrix.of_apply, ← sq]; exact Finset.sum_comm]
    have h1 := congrArg Matrix.trace hQ; rw [Matrix.trace_one, Fintype.card_fin] at h1
    have hfull : (m : ℝ) =
        (∑ a ∈ T, ∑ i : Fin m, Q i a ^ 2) + ∑ a ∈ Tᶜ, ∑ i : Fin m, Q i a ^ 2 := by
      rw [← h1, show (Q * Qᵀ).trace = ∑ a : Fin N, ∑ i : Fin m, Q i a ^ 2 by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
        exact Finset.sum_comm, ← Finset.sum_add_sum_compl T]
    have hT_le : ∑ a ∈ T, ∑ i : Fin m, Q i a ^ 2 ≤ (T.card : ℝ) :=
      (Finset.sum_le_sum fun a _ ↦ sum_col_sq_le_one_of_mul_transpose_eq_one hQ a).trans_eq
        (by simp)
    rw [Nat.cast_sub hTm]; linarith
  have ht_dom : ∀ j : Fin m, 2 * (-(1 / (2 * s ^ 2))) * hS_herm.eigenvalues j < 1 := fun j ↦ by
    linarith [mul_nonpos_of_nonpos_of_nonneg
      (by nlinarith [show 0 ≤ 1 / (2 * s ^ 2) by positivity] : 2 * -(1 / (2 * s ^ 2)) ≤ 0)
      (heig_bounds j).1]
  simp_rw [← hquad]
  change mgf (fun g ↦ ⟪g, S.toEuclideanLin g⟫_ℝ) (γE m) (-(1 / (2 * s ^ 2))) ≤
    s ^ (m - T.card)
  rw [TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hS_herm ht_dom]
  have hterm_le (j : Fin m) :
      (1 - 2 * (-(1 / (2 * s ^ 2))) * hS_herm.eigenvalues j) ^ (-1 / 2 : ℝ) ≤
        Real.exp (hS_herm.eigenvalues j * Real.log s) := by
    obtain ⟨hu0, hu1⟩ := heig_bounds j
    set a : ℝ := 1 / s ^ 2
    have ha_pos : 0 < a := by positivity
    rw [show 1 - 2 * (-(1 / (2 * s ^ 2))) * hS_herm.eigenvalues j =
        1 + a * hS_herm.eigenvalues j by dsimp [a]; field_simp [hs0.ne']; ring,
      Real.rpow_def_of_pos (by positivity)]
    refine Real.exp_le_exp.mpr ?_
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr (by linarith : 0 < 1 + a)) (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 _)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
    rw [show (1 - hS_herm.eigenvalues j) * 1 + hS_herm.eigenvalues j * (1 + a) =
      1 + a * hS_herm.eigenvalues j by ring] at hconc
    have h1 : Real.log a ≤ Real.log (1 + a) := Real.log_le_log ha_pos (by linarith)
    have hlog_a : -2 * Real.log s ≤ Real.log (1 + a) := by
      simpa [a, Real.log_inv, Real.log_pow] using h1
    linarith [mul_le_mul_of_nonneg_left hlog_a hu0]
  calc ∏ j : Fin m, (1 - 2 * (-(1 / (2 * s ^ 2))) * hS_herm.eigenvalues j) ^ (-1 / 2 : ℝ)
      ≤ ∏ j : Fin m, Real.exp (hS_herm.eigenvalues j * Real.log s) :=
        Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (by linarith [ht_dom j]) _)
          fun j _ ↦ hterm_le j
    _ = Real.exp ((∑ j : Fin m, hS_herm.eigenvalues j) * Real.log s) := by
        rw [← Real.exp_sum, Finset.sum_mul]
    _ ≤ Real.exp (((m - T.card : ℕ) : ℝ) * Real.log s) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right htr_ge (Real.log_nonpos hs0.le hs1))
    _ = s ^ (m - T.card) := by rw [Real.exp_nat_mul, Real.exp_log hs0]

private lemma stdGaussian_measureReal_norm_gt_le (m : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    (γE m).real {g | M * Real.sqrt m < ‖g‖} ≤ (2 * Real.exp (-M ^ 2 / 4)) ^ m := by
  let oneH := (Matrix.isHermitian_one : (1 : Matrix (Fin m) (Fin m) ℝ).IsHermitian)
  have heig_one (j : Fin m) : oneH.eigenvalues j = 1 := by
    let ej := oneH.eigenvectorBasis j
    have h2 : ⟪ej, (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin ej⟫_ℝ = 1 := by
      simp [ej, oneH.eigenvectorBasis.orthonormal.1 j]
    rw [oneH.toEuclideanLin_eigenvectorBasis j, real_inner_smul_right, RCLike.ofReal_real_eq_id,
      id_eq, real_inner_self_eq_norm_sq, oneH.eigenvectorBasis.orthonormal.1 j] at h2
    linarith
  have heig_lt : ∀ j : Fin m, 2 * (1 / 4 : ℝ) * oneH.eigenvalues j < 1 := fun j ↦ by
    rw [heig_one j]; norm_num
  have hinner_eq (g : EuclideanSpace ℝ (Fin m)) :
      ⟪g, (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin g⟫_ℝ = ‖g‖ ^ 2 := by simp
  have hint : Integrable (fun g ↦ Real.exp ((1 / 4 : ℝ) * ‖g‖ ^ 2)) (γE m) := by
    simp_rw [← hinner_eq]
    exact (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff oneH
      (1 / 4 : ℝ)).mpr heig_lt
  have hmgf_le : ∫ g, Real.exp ((1 / 4 : ℝ) * ‖g‖ ^ 2) ∂(γE m) ≤ (2 : ℝ) ^ m := by
    change mgf (fun g ↦ ‖g‖ ^ 2) (γE m) (1 / 4 : ℝ) ≤ 2 ^ m
    simp_rw [← hinner_eq]
    rw [TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian oneH heig_lt]
    simp_rw [heig_one]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by norm_num) _)
      (fun _ _ ↦ ?_) |>.trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    rw [show (1 - 2 * (1 / 4 : ℝ) * 1) = (1 / 2 : ℝ) by norm_num,
      show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num)]
    have hsq :
        ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ) ^ (1 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel two_ne_zero, Real.rpow_one] at hsq
    exact (inv_anti₀ (by positivity) hsq).trans_eq (by norm_num)
  have hmarkov :
      Real.exp (M ^ 2 * m / 4) * (γE m).real {g | M * Real.sqrt m < ‖g‖} ≤ 2 ^ m := by
    refine (le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (fun g hg ↦ ?_)
      (measure_ne_top _ _)) (Real.exp_nonneg _))
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hint _)).trans
      hmgf_le
    have hlt : M * Real.sqrt m < ‖g‖ := hg
    have hsq := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
    exact Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_nonneg (-(M ^ 2 * (m : ℝ) / 4)))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul.trans_eq (by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf)

private lemma integrable_norm_charFun_proj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m N : ℕ} {Z : Ω → Fin N → ℝ}
    (hZ : ∀ a, Measurable fun ω ↦ Z ω a) (Q : Matrix (Fin m) (Fin N) ℝ) (s : ℝ) :
    Integrable (fun g : EuclideanSpace ℝ (Fin m) ↦
      ‖∫ ω, Complex.exp (((∑ a : Fin N,
        ((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) * Z ω a) : ℝ) * Complex.I) ∂P‖)
      (γE m) := by
  have hF2 : Integrable (fun p : EuclideanSpace ℝ (Fin m) × Ω ↦
      Complex.exp (((∑ a : Fin N,
        ((Real.sqrt 2 / s) * (Qᵀ *ᵥ p.1.ofLp) a) * Z p.2 a) : ℝ) * Complex.I))
      ((γE m).prod P) :=
    integrable_of_norm_le_one
      ((Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_sum Finset.univ fun a _ ↦
          ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
            measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
              measurable_fst)))).mul ((hZ a).comp measurable_snd))).mul
        measurable_const))).aestronglyMeasurable
      fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I]
  refine integrable_of_norm_le_one hF2.integral_prod_left.norm.aestronglyMeasurable fun _ ↦ ?_
  rw [Real.norm_eq_abs, abs_norm]
  exact (norm_integral_le_integral_norm _).trans <| by
    rw [integral_congr_ae (ae_of_all P fun _ ↦ Complex.norm_exp_ofReal_mul_I _)]; simp

private lemma integral_exp_neg_norm_sq_le_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m N : ℕ} {Z : Ω → Fin N → ℝ}
    (hZ : ∀ a, Measurable fun ω ↦ Z ω a) (Q : Matrix (Fin m) (Fin N) ℝ)
    (z₀ : Fin m → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ ω, Real.exp (-‖WithLp.toLp 2 (Q *ᵥ Z ω - z₀)‖ ^ 2 / s ^ 2) ∂P ≤
      ∫ g : EuclideanSpace ℝ (Fin m), ‖∫ ω, Complex.exp (((∑ a : Fin N,
        ((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) * Z ω a) : ℝ) * Complex.I) ∂P‖
        ∂(γE m) := by
  let Y : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ WithLp.toLp 2 (Q *ᵥ Z ω - z₀)
  have hexp_eq (ω : Ω) : Real.exp (-‖Y ω‖ ^ 2 / s ^ 2) =
      ∫ g, Real.cos (⟪g, (Real.sqrt 2 / s) • Y ω⟫_ℝ) ∂(γE m) := by
    have hcf := congrArg Complex.re (charFun_stdGaussian ((Real.sqrt 2 / s) • Y ω))
    rw [charFun_apply] at hcf
    have hlin_meas : Measurable fun g : EuclideanSpace ℝ (Fin m) ↦
        ⟪g, (Real.sqrt 2 / s) • Y ω⟫_ℝ := by
      rw [show (fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, (Real.sqrt 2 / s) • Y ω⟫_ℝ) =
          fun g ↦ ∑ i : Fin m, ((Real.sqrt 2 / s) • Y ω).ofLp i * g.ofLp i from
        funext fun g ↦ by rw [PiLp.inner_apply]; simp]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    let f_cf : EuclideanSpace ℝ (Fin m) → ℂ :=
      fun g ↦ Complex.exp ((⟪g, (Real.sqrt 2 / s) • Y ω⟫_ℝ : ℂ) * Complex.I)
    have hint : Integrable f_cf (γE m) := integrable_of_norm_le_one
      ((hlin_meas.complex_ofReal.mul measurable_const).cexp.aestronglyMeasurable)
      fun _ ↦ by dsimp [f_cf]; rw [Complex.norm_exp_ofReal_mul_I]
    have hre := Complex.reCLM.integral_comp_comm hint
    simp only [f_cf, Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re] at hre
    have hnorm : -‖(Real.sqrt 2 / s) • Y ω‖ ^ 2 / 2 = -‖Y ω‖ ^ 2 / s ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
        Real.sq_sqrt zero_le_two]; field_simp [hs.ne']
    have hcast :
        -(‖(Real.sqrt 2 / s) • Y ω‖ : ℂ) ^ 2 / 2 = ((-‖Y ω‖ ^ 2 / s ^ 2 : ℝ) : ℂ) := by
      rw [← hnorm]; push_cast; ring
    rw [hcast, Complex.exp_ofReal_re] at hcf
    exact hcf.symm.trans hre.symm
  let F_cos : Ω × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun p ↦ Real.cos (⟪p.2, (Real.sqrt 2 / s) • Y p.1⟫_ℝ)
  have hinner_meas : Measurable fun p : Ω × EuclideanSpace ℝ (Fin m) ↦
      ⟪p.2, (Real.sqrt 2 / s) • Y p.1⟫_ℝ := by
    have hfn : (fun p : Ω × EuclideanSpace ℝ (Fin m) ↦ ⟪p.2, (Real.sqrt 2 / s) • Y p.1⟫_ℝ) =
        fun p ↦ ∑ i : Fin m, (Real.sqrt 2 / s) *
          (((∑ a : Fin N, Q i a * Z p.1 a) - z₀ i) * p.2.ofLp i) := funext fun p ↦ by
      rw [PiLp.inner_apply]
      simp only [Y, RCLike.inner_apply, conj_trivial, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfn]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
      (((Finset.measurable_sum Finset.univ fun a _ ↦
        measurable_const.mul ((hZ a).comp measurable_fst)).sub measurable_const).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd))
  have hF_int : Integrable F_cos (P.prod (γE m)) :=
    integrable_of_norm_le_one (Real.continuous_cos.measurable.comp hinner_meas).aestronglyMeasurable
      fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  change (∫ ω, Real.exp (-‖Y ω‖ ^ 2 / s ^ 2) ∂P) ≤ _
  simp_rw [hexp_eq]; change (∫ ω, ∫ g, F_cos (ω, g) ∂(γE m) ∂P) ≤ _
  rw [(integral_prod F_cos hF_int).symm.trans (integral_prod_symm F_cos hF_int)]
  refine integral_mono hF_int.integral_prod_right (integrable_norm_charFun_proj hZ Q s) fun g ↦ ?_
  have hinner_rw (ω : Ω) : ⟪g, (Real.sqrt 2 / s) • Y ω⟫_ℝ =
      (∑ a : Fin N, ((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) * Z ω a) -
        ⟪g, (Real.sqrt 2 / s) • WithLp.toLp 2 z₀⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [Y, RCLike.inner_apply, conj_trivial, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc ∑ i : Fin m, Real.sqrt 2 / s * ((∑ a : Fin N, Q i a * Z ω a) - z₀ i) * g.ofLp i
        = (∑ i : Fin m, ∑ a : Fin N, (Real.sqrt 2 / s) * (Q i a * g.ofLp i) * Z ω a) -
            ∑ i : Fin m, Real.sqrt 2 / s * z₀ i * g.ofLp i := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show Real.sqrt 2 / s * ((∑ a : Fin N, Q i a * Z ω a) - z₀ i) * g.ofLp i =
              (Real.sqrt 2 / s * g.ofLp i) * (∑ a : Fin N, Q i a * Z ω a) -
                Real.sqrt 2 / s * z₀ i * g.ofLp i by ring, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          rw [Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
  let w₀ : ℝ := ⟪g, (Real.sqrt 2 / s) • WithLp.toLp 2 z₀⟫_ℝ
  let c₀ : ℂ := Complex.exp ((-w₀ : ℝ) * Complex.I)
  let φ : Ω → ℂ := fun ω ↦ Complex.exp
    (((∑ a : Fin N, ((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) * Z ω a) : ℝ) * Complex.I)
  have hφ_int : Integrable φ P := integrable_of_norm_le_one
    (((Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul (hZ a)).complex_ofReal.mul
      measurable_const).cexp.aestronglyMeasurable)
    fun _ ↦ by dsimp [φ]; rw [Complex.norm_exp_ofReal_mul_I]
  have hre_eq : ∫ ω, F_cos (ω, g) ∂P = (c₀ * ∫ ω, φ ω ∂P).re := by
    rw [← integral_const_mul]
    have hre := Complex.reCLM.integral_comp_comm (hφ_int.const_mul c₀)
    simp only [Complex.reCLM_apply] at hre
    refine (integral_congr_ae (ae_of_all P fun ω ↦ ?_)).trans hre
    dsimp [F_cos, c₀, φ]; rw [← Complex.exp_add, hinner_rw ω]
    let sum_Z : ℝ := ∑ a : Fin N, ((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) * Z ω a
    have hexp_arg : (-w₀ : ℝ) * Complex.I + (sum_Z : ℂ) * Complex.I =
        ((sum_Z - w₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp_arg, Complex.exp_ofReal_mul_I_re]
  rw [hre_eq]; exact (Complex.re_le_norm _).trans_eq
    (by rw [norm_mul, show ‖c₀‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul])

private lemma integrable_prod_charFun_filter {m N : ℕ} (Q : Matrix (Fin m) (Fin N) ℝ)
    (s R : ℝ) :
    Integrable (fun g : EuclideanSpace ℝ (Fin m) ↦
      ∏ a ∈ Finset.univ.filter (fun a ↦ |(Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a| ≤ R),
        Real.exp (-((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) ^ 2 / 4)) (γE m) := by
  let term : Fin N → EuclideanSpace ℝ (Fin m) → ℝ := fun a g ↦
    if |(Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a| ≤ R then
      Real.exp (-((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) ^ 2 / 4) else 1
  rw [show (fun g : EuclideanSpace ℝ (Fin m) ↦
      ∏ a ∈ Finset.univ.filter (fun a ↦ |(Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a| ≤ R),
        Real.exp (-((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) ^ 2 / 4)) =
      fun g ↦ ∏ a : Fin N, term a g from funext fun g ↦ by simp [term, Finset.prod_filter]]
  refine integrable_of_norm_le_one ?_ fun g ↦ ?_
  · refine (Finset.measurable_prod Finset.univ fun a _ ↦ ?_).aestronglyMeasurable
    have hm_lin : Measurable fun g : EuclideanSpace ℝ (Fin m) ↦
        (Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
    exact Measurable.ite
      (measurableSet_le (continuous_abs.measurable.comp hm_lin) measurable_const)
      (((hm_lin.pow_const 2).neg.div_const 4).exp) measurable_const
  · have hnn (a : Fin N) (_ : a ∈ (Finset.univ : Finset (Fin N))) : 0 ≤ term a g := by
      dsimp [term]; split_ifs <;> positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg hnn)]
    exact Finset.prod_le_one₀ hnn fun a _ ↦ by
      dsimp [term]; split_ifs
      · exact Real.exp_le_one_iff.mpr
          (by linarith [sq_nonneg ((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a)])
      · exact le_rfl

private lemma integral_prod_charFun_good_le {m N K : ℕ} {Q : Matrix (Fin m) (Fin N) ℝ}
    (hQ : Q * Qᵀ = 1) {s R M : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hR : 0 < R)
    (hKm : K ≤ m) (hK_thresh : 2 * M ^ 2 * (m : ℝ) < ((K : ℝ) + 1) * s ^ 2 * R ^ 2) :
    ∫ g in {g : EuclideanSpace ℝ (Fin m) | ‖g‖ ≤ M * Real.sqrt m},
      (∏ a ∈ Finset.univ.filter (fun a ↦ |(Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a| ≤ R),
        Real.exp (-((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) ^ 2 / 4))
      ∂(γE m) ≤ (Nat.choose N K : ℝ) * s ^ (m - K) := by
  have hKN : K ≤ N := hKm.trans (le_rows_of_mul_transpose_eq_one hQ)
  let PK := (Finset.univ : Finset (Fin N)).powersetCard K
  let G : Set (EuclideanSpace ℝ (Fin m)) := {g | ‖g‖ ≤ M * Real.sqrt m}
  have hG_meas : MeasurableSet G := measurableSet_le continuous_norm.measurable measurable_const
  let F_lhs : EuclideanSpace ℝ (Fin m) → ℝ := fun g ↦
    ∏ a ∈ Finset.univ.filter (fun a ↦ |(Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a| ≤ R),
      Real.exp (-((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) ^ 2 / 4)
  let F_T : Finset (Fin N) → EuclideanSpace ℝ (Fin m) → ℝ := fun T g ↦
    Real.exp (-(1 / (2 * s ^ 2)) * ∑ a ∈ Tᶜ, (Qᵀ *ᵥ g.ofLp) a ^ 2)
  have hpt : ∀ g ∈ G, F_lhs g ≤ ∑ T ∈ PK, F_T T g := fun g hg ↦ by
    let Bad : Finset (Fin N) :=
      Finset.univ.filter fun a : Fin N ↦ R < |(Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a|
    have hBad_card : Bad.card ≤ K := by
      by_contra hgt; push Not at hgt
      have hne : Bad.Nonempty := Finset.card_pos.mp (by omega)
      have hsum_bad : (Bad.card : ℝ) * (s ^ 2 * R ^ 2 / 2) <
          ∑ a ∈ Bad, (Qᵀ *ᵥ g.ofLp) a ^ 2 := by
        rw [show (Bad.card : ℝ) * (s ^ 2 * R ^ 2 / 2) = ∑ _a ∈ Bad, (s ^ 2 * R ^ 2 / 2) by
          rw [Finset.sum_const, nsmul_eq_mul]]
        refine Finset.sum_lt_sum_of_nonempty hne fun a ha ↦ ?_
        have hsq := pow_lt_pow_left₀ (Finset.mem_filter.mp ha).2 hR.le two_ne_zero
        rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt zero_le_two] at hsq
        have hm1 := mul_lt_mul_of_pos_left hsq (by positivity : 0 < s ^ 2 / 2)
        field_simp [hs0.ne'] at hm1 ⊢; linarith
      have hsum_all : ∑ a ∈ Bad, (Qᵀ *ᵥ g.ofLp) a ^ 2 ≤ M ^ 2 * m :=
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ sq_nonneg _).trans_eq (sum_sq_mul_eq_norm_sq hQ g)).trans
          ((pow_le_pow_left₀ (norm_nonneg g) hg 2).trans_eq
            (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]))
      have hK1 : (K : ℝ) + 1 ≤ Bad.card := by exact_mod_cast hgt
      linarith [mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ s ^ 2 * R ^ 2 / 2)]
    obtain ⟨T, hBad_T, _, hT_card⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ Bad) hBad_card (by simpa using hKN)
    have hT_mem : T ∈ PK := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT_card⟩
    have hTc_sub : Tᶜ ⊆ Finset.univ.filter
        (fun a : Fin N ↦ |(Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a| ≤ R) := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_of_not_gt fun hgt ↦
        (Finset.mem_compl.mp ha) (hBad_T (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt⟩))⟩
    have hprod_le : F_lhs g ≤ ∏ a ∈ Tᶜ,
        Real.exp (-((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) ^ 2 / 4) := by
      dsimp [F_lhs]; rw [← Finset.prod_sdiff hTc_sub]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ Real.exp_nonneg _) fun a _ ↦
          Real.exp_le_one_iff.mpr
            (by nlinarith [sq_nonneg ((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a)]))
    have hprod_eq : (∏ a ∈ Tᶜ,
        Real.exp (-((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) ^ 2 / 4)) = F_T T g := by
      rw [← Real.exp_sum]; dsimp [F_T]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]; field_simp [hs0.ne']; ring
    exact (hprod_le.trans_eq hprod_eq).trans
      (Finset.single_le_sum (f := fun T ↦ F_T T g) (fun _ _ ↦ Real.exp_nonneg _) hT_mem)
  have hFT_int (T : Finset (Fin N)) : Integrable (F_T T) (γE m) := by
    have hmeas_sum : Measurable fun g : EuclideanSpace ℝ (Fin m) ↦
        ∑ a ∈ Tᶜ, (∑ i : Fin m, Q i a * g.ofLp i) ^ 2 :=
      Finset.measurable_sum Tᶜ fun _ _ ↦
        (Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun i _ ↦
          measurable_const.mul
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).pow_const 2
    refine integrable_of_norm_le_one ((hmeas_sum.const_mul _).exp).aestronglyMeasurable fun _ ↦ ?_
    change ‖Real.exp _‖ ≤ 1; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hsum_int : Integrable (fun g ↦ ∑ T ∈ PK, F_T T g) (γE m) :=
    Finset.induction_on PK (by simp) fun T s hT ih ↦ by
      have hadd : (fun g ↦ F_T T g + ∑ T' ∈ s, F_T T' g) =
        F_T T + fun g ↦ ∑ T' ∈ s, F_T T' g := rfl
      simpa only [Finset.sum_insert hT, hadd] using (hFT_int T).add ih
  calc ∫ g in G, F_lhs g ∂(γE m)
      ≤ ∫ g in G, (∑ T ∈ PK, F_T T g) ∂(γE m) :=
        setIntegral_mono_on (integrable_prod_charFun_filter Q s R).integrableOn
          hsum_int.integrableOn hG_meas hpt
    _ ≤ ∫ g, (∑ T ∈ PK, F_T T g) ∂(γE m) :=
        setIntegral_le_integral hsum_int
          (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
    _ = ∑ T ∈ PK, ∫ g, F_T T g ∂(γE m) := integral_finsetSum PK fun T _ ↦ hFT_int T
    _ ≤ ∑ T ∈ PK, s ^ (m - K) := Finset.sum_le_sum fun T hT ↦ by
        have hcard := (Finset.mem_powersetCard.mp hT).2
        have hle := integral_exp_quadForm_compl_le hQ hs0 hs1 T (hcard ▸ hKm)
        rwa [hcard] at hle
    _ = (Nat.choose N K : ℝ) * s ^ (m - K) := by
        simp [PK, Finset.card_powersetCard, nsmul_eq_mul]

/-- **Subspace Gaussian Fourier small-ball inequality**: for any random vector
`Z : Ω → Fin N → ℝ` whose linear characteristic function decays on small coordinate frequencies
`|ξ_a| ≤ R`, and any `m × N` row-orthonormal matrix `Q` (`Q * Qᵀ = 1`), the Euclidean small-ball
probability of `Q *ᵥ Z ω - z₀` at radius `τ ≤ s * √m` (`0 < s ≤ 1`) is bounded by
`(6 * exp (-M ^ 2 / 4)) ^ m + C(N, K) * 3 ^ m * s ^ (m - K)` whenever `K ≤ m` and
`2 * M ^ 2 * m < (K + 1) * s ^ 2 * R ^ 2`. -/
theorem measureReal_mulVec_le_of_charFun_proj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m N K : ℕ} {Z : Ω → Fin N → ℝ}
    (hZ : ∀ a, Measurable fun ω ↦ Z ω a) {R : ℝ} (hR : 0 < R)
    (hchar : ∀ ξ : Fin N → ℝ,
      ‖∫ ω, Complex.exp (((∑ a : Fin N, ξ a * Z ω a) : ℝ) * Complex.I) ∂P‖ ≤
        ∏ a ∈ Finset.univ.filter (fun a : Fin N ↦ |ξ a| ≤ R), Real.exp (-(ξ a) ^ 2 / 4))
    {Q : Matrix (Fin m) (Fin N) ℝ} (hQ : Q * Qᵀ = 1) (z₀ : Fin m → ℝ)
    {s M τ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (hKm : K ≤ m)
    (hK_thresh : 2 * M ^ 2 * (m : ℝ) < ((K : ℝ) + 1) * s ^ 2 * R ^ 2)
    (hτ : τ ≤ s * Real.sqrt m) :
    P.real {ω | ‖WithLp.toLp 2 (Q *ᵥ Z ω - z₀)‖ ≤ τ} ≤
      (6 * Real.exp (-M ^ 2 / 4)) ^ m + (Nat.choose N K : ℝ) * 3 ^ m * s ^ (m - K) := by
  by_cases hτ0 : τ < 0
  · rw [show {ω | ‖WithLp.toLp 2 (Q *ᵥ Z ω - z₀)‖ ≤ τ} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ (norm_nonneg _).not_gt (h.trans_lt hτ0), measureReal_empty]
    positivity
  · push Not at hτ0
    let Y : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ WithLp.toLp 2 (Q *ᵥ Z ω - z₀)
    have hY_meas : Measurable Y := (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun _ ↦ (Finset.measurable_sum Finset.univ fun a _ ↦
        measurable_const.mul (hZ a)).sub measurable_const)
    have hY_int : Integrable (fun ω ↦ Real.exp (-‖Y ω‖ ^ 2 / s ^ 2)) P :=
      integrable_of_norm_le_one
        (((hY_meas.norm.pow_const 2).neg.div_const (s ^ 2)).exp.aestronglyMeasurable) fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg s))
    have hmarkov : Real.exp (-(m : ℝ)) * P.real {ω | ‖Y ω‖ ≤ τ} ≤
        ∫ ω, Real.exp (-‖Y ω‖ ^ 2 / s ^ 2) ∂P := by
      refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω ↦ ?_)
        (measure_ne_top P _)) (Real.exp_nonneg _))
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ Real.exp_nonneg _) hY_int _)
      have hsq : ‖Y ω‖ ^ 2 ≤ s ^ 2 * m :=
        (pow_le_pow_left₀ (norm_nonneg _) (hω.trans hτ) 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)])
      exact Real.exp_le_exp.mpr ((le_div_iff₀ (sq_pos_of_pos hs0)).mpr (by linarith))
    let Φ : EuclideanSpace ℝ (Fin m) → ℝ := fun g ↦
      ‖∫ ω, Complex.exp (((∑ a : Fin N,
        ((Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a) * Z ω a) : ℝ) * Complex.I) ∂P‖
    have hΦ_int : Integrable Φ (γE m) := integrable_norm_charFun_proj hZ Q s
    let G : Set (EuclideanSpace ℝ (Fin m)) := {g | ‖g‖ ≤ M * Real.sqrt m}
    have hG_meas : MeasurableSet G := measurableSet_le continuous_norm.measurable measurable_const
    have hG_le : ∫ g in G, Φ g ∂(γE m) ≤ (Nat.choose N K : ℝ) * s ^ (m - K) :=
      (setIntegral_mono_on hΦ_int.integrableOn
        (integrable_prod_charFun_filter Q s R).integrableOn hG_meas
        fun g _ ↦ hchar fun a ↦ (Real.sqrt 2 / s) * (Qᵀ *ᵥ g.ofLp) a).trans
        (integral_prod_charFun_good_le hQ hs0 hs1 hR hKm hK_thresh)
    have hGc_le : ∫ g in Gᶜ, Φ g ∂(γE m) ≤ (2 * Real.exp (-M ^ 2 / 4)) ^ m := by
      have h1 : ∫ g in Gᶜ, Φ g ∂(γE m) ≤ ∫ _g in Gᶜ, (1 : ℝ) ∂(γE m) :=
        setIntegral_mono_on hΦ_int.integrableOn (integrable_const 1).integrableOn hG_meas.compl
          fun _ _ ↦ (norm_integral_le_integral_norm _).trans <| by
            rw [integral_congr_ae (ae_of_all P fun _ ↦ Complex.norm_exp_ofReal_mul_I _)]; simp
      rw [setIntegral_const, smul_eq_mul, mul_one] at h1
      exact h1.trans ((show Gᶜ = {g | M * Real.sqrt m < ‖g‖} by ext g; simp [G, not_le]) ▸
        stdGaussian_measureReal_norm_gt_le m hM)
    have hexp_m : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
      rw [show (m : ℝ) = (m : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_one_lt_d9]) m
    have hmarkov2 : Real.exp (-(m : ℝ)) * P.real {ω | ‖Y ω‖ ≤ τ} ≤
        (2 * Real.exp (-M ^ 2 / 4)) ^ m + (Nat.choose N K : ℝ) * s ^ (m - K) :=
      hmarkov.trans ((integral_exp_neg_norm_sq_le_charFun hZ Q z₀ hs0).trans
        (by rw [← integral_add_compl hG_meas hΦ_int]; linarith [hG_le, hGc_le]))
    have hmul := mul_le_mul_of_nonneg_left hmarkov2 (Real.exp_nonneg (m : ℝ))
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    refine (hmul.trans (mul_le_mul_of_nonneg_right hexp_m (by positivity))).trans_eq ?_
    rw [mul_add, ← mul_pow]; ring

end SubspaceSmallBall

/-! ### 3. Decoupled bipartite-complement projection small-ball bound -/

section BipartiteComplementProjection

private lemma exists_orthonormal_rows_compl_range {m r N : ℕ} (hmr : m + r ≤ N)
    (Y : Matrix (Fin N) (Fin r) ℝ) :
    ∃ Q : Matrix (Fin m) (Fin N) ℝ, Q * Qᵀ = 1 ∧ Q * Y = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (LinearMap.range Y.toEuclideanLin)ᗮ
  have hr_le : Module.finrank ℝ (LinearMap.range Y.toEuclideanLin) ≤ r := by
    simpa [finrank_euclideanSpace_fin] using Y.toEuclideanLin.finrank_range_le
  have hm_le : m ≤ Module.finrank ℝ W := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range Y.toEuclideanLin)
    rw [finrank_euclideanSpace_fin] at hsum; dsimp [W]; omega
  let b := stdOrthonormalBasis ℝ W
  let Q : Matrix (Fin m) (Fin N) ℝ :=
    Matrix.of fun i a ↦ ((b (Fin.castLE hm_le i) : W) : EuclideanSpace ℝ (Fin N)).ofLp a
  refine ⟨Q, ?_, ?_⟩
  · ext i j
    have hij := b.orthonormal.2 (i := Fin.castLE hm_le i) (j := Fin.castLE hm_le j)
    have hinner : ⟪b (Fin.castLE hm_le i), b (Fin.castLE hm_le j)⟫_ℝ =
        ∑ a : Fin N, Q i a * Q j a := by
      change ⟪((b (Fin.castLE hm_le i) : W) : EuclideanSpace ℝ (Fin N)),
        ((b (Fin.castLE hm_le j) : W) : EuclideanSpace ℝ (Fin N))⟫_ℝ = _
      rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Q, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    by_cases h : i = j
    · subst h; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte]
      exact hinner.symm.trans (by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 (Fin.castLE hm_le i), one_pow])
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, h, ↓reduceIte]
      exact hinner.symm.trans (hij fun heq ↦
        h (Fin.ext (congrArg (fun x : Fin (Module.finrank ℝ W) ↦ x.val) heq)))
  · ext i c
    let ec : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Pi.single c (1 : ℝ))
    have horth := (b (Fin.castLE hm_le i)).2 (Y.toEuclideanLin ec) ⟨ec, rfl⟩
    rw [PiLp.inner_apply] at horth
    simp only [RCLike.inner_apply, conj_trivial,
      show ∀ a : Fin N, (Y.toEuclideanLin ec).ofLp a = Y a c from fun a ↦ by
        simp [Matrix.toLpLin_apply, ec]] at horth
    simpa only [Matrix.mul_apply, Q, Matrix.of_apply, Matrix.zero_apply] using horth

private lemma norm_toEuclideanLin_le_of_mul_transpose_eq_one {m N : ℕ}
    {Q : Matrix (Fin m) (Fin N) ℝ} (hQ : Q * Qᵀ = 1) (v : EuclideanSpace ℝ (Fin N)) :
    ‖Q.toEuclideanLin v‖ ≤ ‖v‖ := by
  have hadj : (Qᵀ)ᴴ = Q := by ext i a; simp
  have hop_sq : ‖Q‖ ^ 2 ≤ 1 := by
    rw [← hadj, Matrix.l2_opNorm_conjTranspose, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      hadj, hQ]
    exact Matrix.l2_opNorm_one_le
  exact (Q.l2_opNorm_mulVec v).trans ((mul_le_mul_of_nonneg_right
    (by nlinarith [norm_nonneg Q] : ‖Q‖ ≤ 1) (norm_nonneg v)).trans_eq (one_mul _))

private lemma indepFun_block_submatrices {Ω : Type*} [MeasurableSpace Ω] {n N k r : ℕ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hA : HasSymmEntryLaw A μ P) (fIc : Fin N ↪ Fin n) (fI : Fin k ↪ Fin n)
    (fR : Fin r ↪ Fin n) (hdisj : ∀ a b, fIc a ≠ fI b)
    (hfR : ∀ c, ∃ a, fIc a = fR c) (lam : ℝ) :
    let X : Ω → Matrix (Fin N) (Fin k) ℝ := fun ω a b ↦ A ω (fIc a) (fI b)
    let Y : Ω → Matrix (Fin N) (Fin r) ℝ :=
      fun ω a c ↦ (A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) (fIc a) (fR c)
    IndepFun Y X P ∧ iIndepFun (fun ab : Fin N × Fin k ↦ fun ω ↦ X ω ab.1 ab.2) P ∧
      ∀ a b, HasLaw (fun ω ↦ X ω a b) μ P := by
  classical
  intro X Y
  let UT := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
  let up : Fin n → Fin n → UT := fun i j ↦
    if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
  have hup_val (ω : Ω) (i j : Fin n) : A ω (up i j).1.1 (up i j).1.2 = A ω i j := by
    dsimp [up]; split_ifs with h
    · rfl
    · exact hA.apply_symm ω i j
  let S : Finset UT := Finset.univ.filter fun p : UT ↦
    p.1.1 ∈ Set.range fIc ∧ p.1.2 ∈ Set.range fIc
  let T : Finset UT := Finset.univ.filter fun p : UT ↦
    (p.1.1 ∈ Set.range fIc ∧ p.1.2 ∈ Set.range fI) ∨
      (p.1.1 ∈ Set.range fI ∧ p.1.2 ∈ Set.range fIc)
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun p hpS hpT ↦ by
    have hS' := (Finset.mem_filter.mp hpS).2
    rcases (Finset.mem_filter.mp hpT).2 with ⟨_, ⟨b, hb⟩⟩ | ⟨⟨b, hb⟩, _⟩
    · rcases hS'.2 with ⟨a, ha⟩; exact hdisj a b (ha.trans hb.symm)
    · rcases hS'.1 with ⟨a, ha⟩; exact hdisj a b (ha.trans hb.symm)
  have hind_sets := hA.iIndepFun_upperTri.indepFun_finset S T hST
    fun p ↦ hA.measurable_entry p.1.1 p.1.2
  have hmemS (a : Fin N) (c : Fin r) : up (fIc a) (fIc (hfR c).choose) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, up]
    split_ifs <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hmemT (a : Fin N) (b : Fin k) : up (fIc a) (fI b) ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, up]
    split_ifs
    · exact Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · exact Or.inr ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩
  let fY : (S → ℝ) → Matrix (Fin N) (Fin r) ℝ := fun u a c ↦
    u ⟨_, hmemS a c⟩ - if fIc a = fR c then lam else 0
  let fX : (T → ℝ) → Matrix (Fin N) (Fin k) ℝ := fun u a b ↦ u ⟨_, hmemT a b⟩
  have hcomp := hind_sets.comp
    (Matrix.measurable_iff.mpr fun _ _ ↦ (measurable_pi_apply _).sub measurable_const :
      Measurable fY)
    (Matrix.measurable_iff.mpr fun _ _ ↦ measurable_pi_apply _ : Measurable fX)
  have hEqY : (fY ∘ fun ω (p : S) ↦ A ω p.1.1.1 p.1.1.2) = Y := by
    ext ω a c; dsimp [fY, Y]
    rw [hup_val, (hfR c).choose_spec]; simp [Matrix.one_apply]
  have hEqX : (fX ∘ fun ω (p : T) ↦ A ω p.1.1.1 p.1.1.2) = X := by
    ext ω a b; exact hup_val ω (fIc a) (fI b)
  rw [hEqY, hEqX] at hcomp
  let g_bip : Fin N × Fin k → UT := fun ab ↦ up (fIc ab.1) (fI ab.2)
  have hg_inj : Function.Injective g_bip := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq ↦ by
    dsimp [g_bip, up] at hEq; split_ifs at hEq with h1 h2 h2
    · exact Prod.ext (fIc.injective (congrArg (fun p : UT ↦ p.1.1) hEq))
        (fI.injective (congrArg (fun p : UT ↦ p.1.2) hEq))
    · exact absurd (congrArg (fun p : UT ↦ p.1.1) hEq) (hdisj a₁ b₂)
    · exact absurd (congrArg (fun p : UT ↦ p.1.1) hEq).symm (hdisj a₂ b₁)
    · exact Prod.ext (fIc.injective (congrArg (fun p : UT ↦ p.1.2) hEq))
        (fI.injective (congrArg (fun p : UT ↦ p.1.1) hEq))
  refine ⟨hcomp, ?_, fun a b ↦ hA.hasLaw (fIc a) (fI b)⟩
  rw [show (fun ab : Fin N × Fin k ↦ fun ω ↦ X ω ab.1 ab.2) =
      fun ab ω ↦ A ω (g_bip ab).1.1 (g_bip ab).1.2 from
    funext fun ab ↦ funext fun ω ↦ (hup_val ω (fIc ab.1) (fI ab.2)).symm]
  exact hA.iIndepFun_upperTri.precomp hg_inj

/-- **Decoupled bipartite-complement projection small-ball bound**: for a symmetric random matrix
`A ~ Sym_n(μ)` (`μ ∈ Γ_B`), disjoint coordinate embeddings `fIc : Fin N ↪ Fin n` and
`fI : Fin k ↪ Fin n`, a sub-embedding `fR : Fin r ↪ Fin n` of `fIc` (`m + r ≤ N`), and an
`ℓ_∞`-flat unit vector `u` (`‖u‖ = 1`, `|u_b| ≤ α`), the probability that `(A ω)_{Iᶜ, I} *ᵥ u`
lies within distance `τ` (`0 < τ`, `2 * τ ≤ s * √m`) of the column span of `(A ω - lam • 1)_{Iᶜ, R}`
is at most `(6 * exp (-M ^ 2 / 4)) ^ m + C(N, K) * 3 ^ m * s ^ (m - K)` whenever `K ≤ m` and
`2 * M ^ 2 * m < (K + 1) * s ^ 2 * (1 / (24 * B ^ 3 * α)) ^ 2`. -/
theorem HasSymmEntryLaw.measureReal_exists_vec_block_add_le {Ω : Type*} [MeasurableSpace Ω]
    {n N k r m K : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω}
    {B α s M τ : ℝ} (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B)
    (hα : 0 < α) (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (hτ0 : 0 < τ)
    (hmr : m + r ≤ N) (hKm : K ≤ m)
    (hK_thresh : 2 * M ^ 2 * (m : ℝ) < ((K : ℝ) + 1) * s ^ 2 * (1 / (24 * B ^ 3 * α)) ^ 2)
    (hτ_le : 2 * τ ≤ s * Real.sqrt m)
    (fIc : Fin N ↪ Fin n) (fI : Fin k ↪ Fin n) (fR : Fin r ↪ Fin n)
    (hdisj : ∀ a b, fIc a ≠ fI b) (hfR : ∀ c, ∃ a, fIc a = fR c) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin k)} (hu_norm : ‖u‖ = 1)
    (hu_inf : ∀ b : Fin k, |u.ofLp b| ≤ α) :
    P.real {ω | ∃ w : Fin r → ℝ,
      ‖WithLp.toLp 2 (((A ω).submatrix fIc fI) *ᵥ u.ofLp +
        ((A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix fIc fR) *ᵥ w)‖ ≤ τ} ≤
      (6 * Real.exp (-M ^ 2 / 4)) ^ m + (Nat.choose N K : ℝ) * 3 ^ m * s ^ (m - K) := by
  let X : Ω → Matrix (Fin N) (Fin k) ℝ := fun ω a b ↦ A ω (fIc a) (fI b)
  let Y : Ω → Matrix (Fin N) (Fin r) ℝ :=
    fun ω a c ↦ (A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) (fIc a) (fR c)
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hB : 0 < B := hμ.pos_bound
  obtain ⟨hYX_ind, hX_ind, hX_law⟩ := indepFun_block_submatrices hA fIc fI fR hdisj hfR lam
  have hY_meas : Measurable Y := Matrix.measurable_iff.mpr fun a c ↦
    (hA.measurable_entry (fIc a) (fR c)).sub measurable_const
  have hX_meas : Measurable X := Matrix.measurable_iff.mpr fun a b ↦
    hA.measurable_entry (fIc a) (fI b)
  let S_rat : Set (Matrix (Fin N) (Fin r) ℝ × Matrix (Fin N) (Fin k) ℝ) :=
    ⋃ q : Fin r → ℚ,
      {yx | ‖WithLp.toLp 2 (yx.2 *ᵥ u.ofLp + yx.1 *ᵥ fun c ↦ (q c : ℝ))‖ < 2 * τ}
  have hS_meas : MeasurableSet S_rat := MeasurableSet.iUnion fun q ↦ by
    have hm_vec : Measurable fun yx : Matrix (Fin N) (Fin r) ℝ × Matrix (Fin N) (Fin k) ℝ ↦
        (yx.2 *ᵥ u.ofLp + yx.1 *ᵥ fun c ↦ (q c : ℝ)) :=
      measurable_pi_iff.mpr fun _ ↦ by
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
        exact (Finset.measurable_sum Finset.univ fun _ _ ↦
          measurable_snd.eval_matrix.mul measurable_const).add
          (Finset.measurable_sum Finset.univ fun _ _ ↦
            measurable_fst.eval_matrix.mul measurable_const)
    exact measurableSet_lt (((WithLp.measurable_toLp 2 _).comp hm_vec).norm) measurable_const
  have hsub_rat :
      {ω | ∃ w : Fin r → ℝ, ‖WithLp.toLp 2 (X ω *ᵥ u.ofLp + Y ω *ᵥ w)‖ ≤ τ} ⊆
        {ω | Y ω ∈ Set.univ ∧ (Y ω, X ω) ∈ S_rat} := by
    rintro ω ⟨w, hw⟩; refine ⟨trivial, ?_⟩
    let δ : ℝ := τ / (2 * (‖Y ω‖ + 1) * ((r : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    let q : Fin r → ℚ := fun c ↦ (exists_rat_btwn (lt_add_of_pos_right (w c) hδ_pos)).choose
    have hq_diff (c : Fin r) : |(q c : ℝ) - w c| ≤ δ := by
      obtain ⟨h1, h2⟩ := (exists_rat_btwn (lt_add_of_pos_right (w c) hδ_pos)).choose_spec
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let dq : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun c ↦ (q c : ℝ) - w c
    have hdq_norm : ‖dq‖ ≤ ((r : ℝ) + 1) * δ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.norm_sq_eq, mul_pow]
      calc ∑ c : Fin r, ‖dq.ofLp c‖ ^ 2
          ≤ ∑ _c : Fin r, δ ^ 2 := Finset.sum_le_sum fun c _ ↦ by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hq_diff c) 2
        _ = (r : ℝ) * δ ^ 2 := by simp
        _ ≤ ((r : ℝ) + 1) ^ 2 * δ ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) r]) (sq_nonneg δ)
    have herr_norm : ‖(Y ω).toEuclideanLin dq‖ < τ / 2 :=
      (((Y ω).l2_opNorm_mulVec dq).trans
        (mul_le_mul_of_nonneg_left hdq_norm (norm_nonneg _))).trans_lt
        ((mul_lt_mul_of_pos_right (lt_add_one ‖Y ω‖) (by positivity)).trans_eq (by
          dsimp [δ]; field_simp [(by positivity : (0 : ℝ) < ‖Y ω‖ + 1).ne',
            (by positivity : (0 : ℝ) < (r : ℝ) + 1).ne']))
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    change ‖WithLp.toLp 2 (X ω *ᵥ u.ofLp + Y ω *ᵥ fun c ↦ (q c : ℝ))‖ < 2 * τ
    have hsplit_q : WithLp.toLp 2 (X ω *ᵥ u.ofLp + Y ω *ᵥ fun c ↦ (q c : ℝ)) =
        WithLp.toLp 2 (X ω *ᵥ u.ofLp + Y ω *ᵥ w) + (Y ω).toEuclideanLin dq := by
      apply WithLp.ofLp_injective 2; ext a
      simp only [dq, Matrix.toLpLin_apply, WithLp.ofLp_add, Pi.add_apply]
      rw [add_assoc]; congr 1
      rw [← Pi.add_apply, ← Matrix.mulVec_add]; congr 1; ext c; simp
    rw [hsplit_q]
    have htri := norm_add_le (WithLp.toLp 2 (X ω *ᵥ u.ofLp + Y ω *ᵥ w)) ((Y ω).toEuclideanLin dq)
    linarith
  set p_bound : ℝ :=
    (6 * Real.exp (-M ^ 2 / 4)) ^ m + (Nat.choose N K : ℝ) * 3 ^ m * s ^ (m - K)
  refine (measureReal_mono hsub_rat (measure_ne_top P _)).trans
    (indepFun_measureReal_and_le hY_meas hX_meas hYX_ind hS_meas MeasurableSet.univ
      (by positivity : 0 ≤ p_bound) fun y _ ↦ ?_)
  obtain ⟨Q, hQQ, hQY⟩ := exists_orthonormal_rows_compl_range hmr y
  have hQ_sub : {ω | (y, X ω) ∈ S_rat} ⊆
      {ω | ‖WithLp.toLp 2 (Q *ᵥ (X ω *ᵥ u.ofLp) - 0)‖ ≤ 2 * τ} := fun ω hω ↦ by
    rcases Set.mem_iUnion.mp hω with ⟨q, hq⟩
    let vω : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 (X ω *ᵥ u.ofLp + y *ᵥ fun c ↦ (q c : ℝ))
    have hQv : WithLp.toLp 2 (Q *ᵥ (X ω *ᵥ u.ofLp) - 0) = Q.toEuclideanLin vω := by
      apply WithLp.ofLp_injective 2
      simp only [vω, sub_zero, Matrix.toLpLin_apply, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, hQY, Matrix.zero_mulVec, add_zero]
    change ‖WithLp.toLp 2 (Q *ᵥ (X ω *ᵥ u.ofLp) - 0)‖ ≤ 2 * τ
    rw [hQv]; exact (norm_toEuclideanLin_le_of_mul_transpose_eq_one hQQ vω).trans (le_of_lt hq)
  let Z : Ω → Fin N → ℝ := fun ω a ↦ (X ω *ᵥ u.ofLp) a
  have hZ_meas : ∀ a, Measurable fun ω ↦ Z ω a := fun a ↦
    Finset.measurable_sum Finset.univ fun b _ ↦
      (hA.measurable_entry (fIc a) (fI b)).mul measurable_const
  set R : ℝ := 1 / (24 * B ^ 3 * α)
  have hR : 0 < R := by positivity
  have hu_sum : ∑ b : Fin k, u.ofLp b ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
  have hchar : ∀ ξ : Fin N → ℝ,
      ‖∫ ω, Complex.exp (((∑ a : Fin N, ξ a * Z ω a) : ℝ) * Complex.I) ∂P‖ ≤
        ∏ a ∈ Finset.univ.filter (fun a ↦ |ξ a| ≤ R), Real.exp (-(ξ a) ^ 2 / 4) := by
    intro ξ
    let ψ : Fin N × Fin k → ℝ → ℂ := fun ab x ↦
      Complex.exp (((ξ ab.1 * u.ofLp ab.2 * x) : ℝ) * Complex.I)
    have hexp_prod (ω : Ω) : Complex.exp (((∑ a : Fin N, ξ a * Z ω a) : ℝ) * Complex.I) =
        ∏ ab : Fin N × Fin k, ψ ab (X ω ab.1 ab.2) := by
      rw [← Complex.exp_sum, Fintype.sum_prod_type]; congr 1
      simp only [Z, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp_prod]
    rw [hX_ind.integral_fun_prod_comp
      (fun ab ↦ (hA.measurable_entry (fIc ab.1) (fI ab.2)).aemeasurable)
      (fun ab ↦ (by dsimp [ψ]; fun_prop : Continuous (ψ ab)).aestronglyMeasurable),
      Fintype.prod_prod_type]
    simp_rw [norm_prod]
    rw [← Finset.prod_sdiff (Finset.filter_subset (fun a : Fin N ↦ |ξ a| ≤ R) Finset.univ)]
    have hbad_le : ∏ a ∈ Finset.univ \ Finset.univ.filter (fun a : Fin N ↦ |ξ a| ≤ R),
        ∏ b : Fin k, ‖∫ ω, ψ (a, b) (X ω a b) ∂P‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun a _ ↦
        Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun b _ ↦
          (norm_integral_le_integral_norm _).trans_eq ((integral_congr_ae (ae_of_all P fun ω ↦
            Complex.norm_exp_ofReal_mul_I (ξ a * u.ofLp b * X ω a b))).trans
            (by simp : (∫ _ : Ω, (1 : ℝ) ∂P) = 1))
    refine (mul_le_of_le_one_left (Finset.prod_nonneg fun a _ ↦ Finset.prod_nonneg
      fun b _ ↦ norm_nonneg (∫ ω, ψ (a, b) (X ω a b) ∂P)) hbad_le).trans
      (Finset.prod_le_prod₀
        (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun a ha ↦ ?_)
    have hξa : |ξ a| ≤ R := (Finset.mem_filter.mp ha).2
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun b _ ↦
      norm_charFun_le_exp_of_hasLaw_subgaussian (hX_law a b) hμ (by
        rw [abs_mul]; exact (mul_le_mul hξa (hu_inf b) (abs_nonneg _) hR.le).trans_eq
          (by dsimp [R]; field_simp [hB.ne', hα.ne']))).trans_eq ?_
    rw [← Real.exp_sum]; congr 1
    rw [show (∑ b : Fin k, -(ξ a * u.ofLp b) ^ 2 / 4) =
        (-(ξ a) ^ 2 / 4) * ∑ b : Fin k, u.ofLp b ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hu_sum, mul_one]
  exact (measureReal_mono hQ_sub (measure_ne_top P _)).trans
    (measureReal_mulVec_le_of_charFun_proj hZ_meas hR hchar hQQ 0 hs0 hs1 hM hKm hK_thresh hτ_le)

/-- **`[Nontrivial]` non-vacuity witness for the decoupled bipartite-complement small-ball bound**:
on the canonical symmetric Rademacher ensemble (`μ = rademacherMeasure ∈ Γ_1`), there exist a
`[Nontrivial]` probability space, disjoint row/column blocks, and an `ℓ_∞`-flat unit vector `u`
for which `HasSymmEntryLaw.measureReal_exists_vec_block_add_le` certifies a small-ball probability
strictly below `4 / 5`. -/
theorem exists_nontrivial_subspace_small_ball_witness :
    ∃ (n k : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (A : Ω → Matrix (Fin n) (Fin n) ℝ)
      (fIc : Fin 1 ↪ Fin n) (fI : Fin k ↪ Fin n) (u : EuclideanSpace ℝ (Fin k)),
      2 ≤ n ∧ ‖u‖ = 1 ∧ HasSymmEntryLaw A TauCeti.Probability.rademacherMeasure P ∧
      P.real {ω |
        ‖WithLp.toLp 2 (((A ω).submatrix fIc fI) *ᵥ u.ofLp)‖ ≤ 1 / 20} < 4 / 5 := by
  obtain ⟨k, hk_real, hk1⟩ : ∃ k : ℕ, (k : ℝ) = 1440 ^ 2 ∧ 1 ≤ k :=
    ⟨1440 ^ 2, by norm_num, by norm_num⟩
  let n : ℕ := k + 1
  let UT := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
  let Ω := UT → ℝ
  let P : Measure Ω := Measure.pi fun _ : UT ↦ TauCeti.Probability.rademacherMeasure
  have hnt : Nontrivial Ω := ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦
    zero_ne_one (congrFun h ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩)⟩
  have hA :=
    hasSymmEntryLaw_symmMatrixOfUpperTri_pi (n := n) TauCeti.Probability.rademacherMeasure
  let fIc : Fin 1 ↪ Fin n :=
    ⟨fun _ ↦ ⟨k, by omega⟩, fun a b _ ↦ Subsingleton.elim a b⟩
  let fI : Fin k ↪ Fin n := Fin.castLEEmb (by omega)
  let fR : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩
  let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun _ : Fin k ↦ (1 / 1440 : ℝ)
  have hu_norm : ‖u‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg u])
    rw [EuclideanSpace.norm_sq_eq]; simp only [u, Real.norm_eq_abs, sq_abs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk_real]
    norm_num
  have hbound := ProbabilityTheory.HasSymmEntryLaw.measureReal_exists_vec_block_add_le
    hA isSubgaussianUnitVar_rademacherMeasure
    (α := (1 / 1440 : ℝ)) (s := 1 / 10) (M := 4) (τ := 1 / 20) (m := 1) (K := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    (by norm_num) (by rw [Nat.cast_one, Real.sqrt_one]; norm_num) fIc fI fR
    (fun _ b h ↦ b.isLt.ne (congrArg Fin.val h).symm)
    (fun c ↦ Fin.elim0 c) 0 hu_norm (fun _ ↦ by simp only [u]; norm_num)
  refine ⟨n, k, Ω, inferInstance, hnt, P, inferInstance, symmMatrixOfUpperTri, fIc, fI, u,
    by omega, hu_norm, hA, ?_⟩
  have hsub :
      {ω : Ω | ‖WithLp.toLp 2 (((symmMatrixOfUpperTri ω).submatrix fIc fI) *ᵥ u.ofLp)‖ ≤
        1 / 20} ⊆
      {ω : Ω | ∃ w : Fin 0 → ℝ,
        ‖WithLp.toLp 2 (((symmMatrixOfUpperTri ω).submatrix fIc fI) *ᵥ u.ofLp +
          ((symmMatrixOfUpperTri ω - (0 : ℝ) • 1).submatrix fIc fR) *ᵥ w)‖ ≤
          1 / 20} :=
    fun _ h ↦ ⟨Fin.elim0, by simpa [Matrix.mulVec, dotProduct] using h⟩
  have hexp4 : Real.exp (-4) ≤ 1 / 13 := by
    rw [Real.exp_neg]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have h13 : (13 : ℝ) ≤ Real.exp 4 := by norm_num at hsum; linarith
    exact (inv_anti₀ (by norm_num) h13).trans_eq (by norm_num)
  refine ((measureReal_mono hsub (measure_ne_top P _)).trans hbound).trans_lt ?_
  simp only [pow_one, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  rw [show -(4 : ℝ) ^ 2 / 4 = -4 by norm_num]
  linarith

end BipartiteComplementProjection

end ProbabilityTheory

end
