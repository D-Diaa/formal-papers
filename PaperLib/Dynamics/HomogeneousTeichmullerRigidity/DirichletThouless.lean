module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Off-Real-Axis Thouless Formula via Dirichlet Determinants

This module establishes the Thouless–Avron–Simon formula off the real axis ($\mathrm{Im}\, z \ne 0$)
for analytic $1$-periodic quasiperiodic Schrödinger operators:

1. For $\mathrm{Im}\, z \ne 0$, Hermitian resolvent and adjugate cofactor bounds compare the
   $2 \times 2$ transfer matrix norm $\|M_{N+1}(x, z)\|$ with the Dirichlet characteristic
   determinant $|P_{N+1}(x, z)|$ up to a uniform factor $(1 + |\mathrm{Im}\, z|^{-1})^2$.
2. Finite propagation speed of the tridiagonal Schrödinger operator equates interior diagonal
   entries of finite-volume powers $H_{x, N}^k$ with shifted whole-line diagonal expectations,
   yielding normalized polynomial trace convergence and hence the Thouless formula off the real
   axis via Weierstrass approximation.

## Main declarations

- `Dynamics.thouless_lyapunov_ids_formula_im_ne_zero`: Thouless formula for all non-real complex
  energies $z \in \mathbb{C}$ ($\mathrm{Im}\, z \ne 0$).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology PaperLib.Dynamics
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Polynomial

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

namespace Dynamics

/-! ### 1. Dirichlet Determinants, Adjugate Bounds, and Lyapunov Limit (`Im z ≠ 0`) -/

section DirichletAndTransfer

/-- An analytic $1$-periodic potential is continuous along the real axis. -/
lemma analyticPotential_continuous_real {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) : Continuous (fun x : ℝ ↦ v x) :=
  (isAnalyticPotential_iff.mp hv).2.1.continuousOn.comp_continuous Complex.continuous_ofReal
    fun _ ↦ by simpa [TransferCocycle.mem_horizontalStrip] using (isAnalyticPotential_iff.mp hv).1

private lemma analyticPotential_periodic_real {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) : Function.Periodic (fun x : ℝ ↦ v x) 1 := fun x ↦ by
  simpa using (isAnalyticPotential_iff.mp hv).2.2.1 x
    (by simpa [TransferCocycle.mem_horizontalStrip] using (isAnalyticPotential_iff.mp hv).1)

/-- Uniform norm bound for an analytic $1$-periodic potential along the real axis. -/
lemma analyticPotential_norm_bound {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) :
    ∃ M ≥ 0, ∀ t : ℝ, ‖v t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (analyticPotential_continuous_real hv).continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun x ↦ ?_⟩
  rw [show v x = v ((Int.fract x : ℝ) : ℂ) by
    simpa [Int.fract_add_floor] using
      (analyticPotential_periodic_real hv).int_mul ⌊x⌋ (Int.fract x)]
  exact (hM _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).trans (le_max_right _ _)

private lemma qpPotential_abs_le {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    {M : ℝ} (hM : ∀ t : ℝ, ‖v t‖ ≤ M) (α x : ℝ) (n : ℤ) :
    |qpPotential α v x n| ≤ M := by
  rw [qpPotential_apply hv]
  exact (Complex.abs_re_le_norm _).trans (hM _)

private lemma norm_qpSchrodingerOp_le {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, ‖v t‖ ≤ M) (α x : ℝ) :
    ‖qpSchrodingerOp α v x‖ ≤ 2 + M := by
  have hpot : ‖qpPotential α v x‖ ≤ M := lp.norm_le_of_forall_le hM0 fun n ↦ by
    simpa [Real.norm_eq_abs] using qpPotential_abs_le hv hM α x n
  rw [qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_def]
  have h1 := JacobiOperator.norm_jacobiOperator_le (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) (qpPotential α v x)
  rw [norm_one, mul_one] at h1
  linarith

/-- The IDS measure is supported in `[-(2 + M), 2 + M]` whenever `‖v t‖ ≤ M` on `ℝ`. -/
lemma idsMeasure_compl_Icc_eq_zero {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, ‖v t‖ ≤ M) :
    idsMeasure α v (Icc (-(2 + M)) (2 + M))ᶜ = 0 := by
  have hpot : ‖qpPotential α v 0‖ ≤ M := lp.norm_le_of_forall_le hM0 fun n ↦ by
    simpa [Real.norm_eq_abs] using qpPotential_abs_le hv hM α 0 n
  have hspec : qpSchrodingerSpectrum α v ⊆ Icc (-(2 + M)) (2 + M) := by
    rw [qpSchrodingerSpectrum_def, qpSchrodingerOp_def, JacobiOperator.discreteSchrodinger_def]
    exact (JacobiOperator.spectrum_real_jacobiOperator_subset_Icc 1 _).trans
      (by rw [norm_one]; exact Icc_subset_Icc (by linarith) (by linarith))
  exact measure_mono_null (compl_subset_compl.mpr hspec)
    (idsMeasure_compl_qpSchrodingerSpectrum_eq_zero hv hα)

private lemma isHermitian_dirichletMatrix (a b : ℤ → ℝ) (m N : ℕ) :
    (JacobiOperator.dirichletMatrix a b m N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, JacobiOperator.dirichletMatrix_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> try omega
  · simp [h1]
  · simp
  · simp
  · simp

private lemma dirichletMatrix_mul_sum_eq (b : ℤ → ℝ) (m N : ℕ) (w : Fin N → ℂ) (i : Fin N) :
    ∑ j : Fin N, JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) b m N i j * w j =
      (b ((m : ℤ) + (i : ℕ)) : ℂ) * w i +
      (if h : (i : ℕ) + 1 < N then w ⟨(i : ℕ) + 1, h⟩ else 0) +
      (if h : 0 < (i : ℕ) then w ⟨(i : ℕ) - 1, by omega⟩ else 0) := by
  have hterm : ∀ j : Fin N,
      JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) b m N i j * w j =
        (if j = i then (b ((m : ℤ) + (i : ℕ)) : ℂ) * w j else 0) +
        (if (i : ℕ) + 1 = (j : ℕ) then w j else 0) +
        (if (j : ℕ) + 1 = (i : ℕ) then w j else 0) := fun j ↦ by
    simp only [JacobiOperator.dirichletMatrix_apply]
    by_cases h1 : (i : ℕ) = (j : ℕ)
    · have hji : j = i := Fin.ext h1.symm
      simp [h1, hji]
    · have hji : j ≠ i := fun h ↦ h1 (congrArg Fin.val h).symm
      by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
      · have h3 : ¬ (j : ℕ) + 1 = (i : ℕ) := by omega
        simp [h1, hji, h2, h3]
      · by_cases h3 : (j : ℕ) + 1 = (i : ℕ)
        · simp [h1, hji, h2, h3]
        · simp [h1, hji, h2, h3]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp
    · split_ifs with h
      · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
        · simp
        · intro j _ hj
          have hne : ¬ (i : ℕ) + 1 = (j : ℕ) := fun heq ↦ hj (Fin.ext heq.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : ¬ (i : ℕ) + 1 = (j : ℕ) := fun heq ↦ h (heq ▸ j.isLt)
        simp [hne]
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · have heq : ((⟨(i : ℕ) - 1, by omega⟩ : Fin N) : ℕ) + 1 = (i : ℕ) := by dsimp; omega
        simp [heq]
      · intro j _ hj
        have hne : ¬ (j : ℕ) + 1 = (i : ℕ) := fun heq ↦ hj (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : ¬ (j : ℕ) + 1 = (i : ℕ) := by omega
      simp [hne]

private lemma l2_opNorm_dirichletMatrix_le {b : ℤ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hb : ∀ k : ℤ, |b k| ≤ M) (m N : ℕ) :
    ‖JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) b m N‖ ≤ 2 + M := by
  let H := JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) b m N
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u ↦ ?_
  let Tu := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) H u
  let vDiag : EuclideanSpace ℂ (Fin N) :=
    WithLp.toLp 2 fun i : Fin N ↦ (b ((m : ℤ) + (i : ℕ)) : ℂ) * u i
  let vUp : EuclideanSpace ℂ (Fin N) :=
    WithLp.toLp 2 fun i : Fin N ↦ if h : (i : ℕ) + 1 < N then u ⟨(i : ℕ) + 1, h⟩ else 0
  let vDn : EuclideanSpace ℂ (Fin N) :=
    WithLp.toLp 2 fun i : Fin N ↦ if h : 0 < (i : ℕ) then u ⟨(i : ℕ) - 1, by omega⟩ else 0
  have hTu : Tu = vDiag + vUp + vDn := by
    ext i
    simp only [Tu, Matrix.toEuclideanCLM_apply_apply, PiLp.add_apply, vDiag, vUp, vDn, H]
    exact dirichletMatrix_mul_sum_eq b m N (fun j ↦ u j) i
  have hvDiag : ‖vDiag‖ ≤ M * ‖u‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i : Fin N, ‖vDiag i‖ ^ 2)
        ≤ Real.sqrt (∑ i : Fin N, (M * ‖u i‖) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          have hbi : ‖vDiag i‖ ≤ M * ‖u i‖ := by
            simp only [vDiag, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
          exact pow_le_pow_left₀ (norm_nonneg _) hbi 2
      _ = Real.sqrt (M ^ 2 * ∑ i : Fin N, ‖u i‖ ^ 2) := by
          congr 1; simp_rw [mul_pow, ← Finset.mul_sum]
      _ = M * Real.sqrt (∑ i : Fin N, ‖u i‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]
  have hvUp : ‖vUp‖ ≤ ‖u‖ := by
    cases N with
    | zero => simp [vUp, EuclideanSpace.norm_eq]
    | succ k =>
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      have hlast : ‖vUp (Fin.last k)‖ ^ 2 = 0 := by simp [vUp]
      rw [hlast, add_zero]
      have hcast : ∀ i : Fin k, ‖vUp i.castSucc‖ ^ 2 = ‖u i.succ‖ ^ 2 := fun i ↦ by
        simp [vUp, i.isLt]; rfl
      simp_rw [hcast]
      linarith [sq_nonneg ‖u 0‖]
  have hvDn : ‖vDn‖ ≤ ‖u‖ := by
    cases N with
    | zero => simp [vDn, EuclideanSpace.norm_eq]
    | succ k =>
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have hzero : ‖vDn 0‖ ^ 2 = 0 := by simp [vDn]
      rw [hzero, zero_add]
      have hsucc : ∀ i : Fin k, ‖vDn i.succ‖ ^ 2 = ‖u i.castSucc‖ ^ 2 := fun i ↦ by
        simp [vDn]; rfl
      simp_rw [hsucc]
      linarith [sq_nonneg ‖u (Fin.last k)‖]
  calc ‖Tu‖ = ‖vDiag + vUp + vDn‖ := by rw [hTu]
    _ ≤ ‖vDiag‖ + ‖vUp‖ + ‖vDn‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ M * ‖u‖ + ‖u‖ + ‖u‖ := by linarith
    _ = (2 + M) * ‖u‖ := by ring

private lemma abs_eigenvalues_le_l2_opNorm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (j : Fin N) : |hA.eigenvalues j| ≤ ‖A‖ := by
  have hnorm : ‖A‖ = ‖fun i : Fin N ↦ (hA.eigenvalues i : ℂ)‖ := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  rw [hnorm, ← Real.norm_eq_abs, ← Complex.norm_real]
  exact norm_le_pi_norm (fun i : Fin N ↦ (hA.eigenvalues i : ℂ)) j

private lemma det_smul_one_sub_eq_prod_eigenvalues {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (z : ℂ) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A).det =
      ∏ j : Fin N, (z - (hA.eigenvalues j : ℂ)) := by
  have hconj : z • (1 : Matrix (Fin N) (Fin N) ℂ) - A =
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Matrix.diagonal fun j : Fin N ↦ z - (hA.eigenvalues j : ℂ)) := by
    have h1 := hA.sub_smul_one_eq_conjStarAlgAut_diagonal z
    have h2 : z • (1 : Matrix (Fin N) (Fin N) ℂ) - A = -(A - z • 1) := by abel
    rw [h2, h1, ← map_neg]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hconj, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one, one_mul,
    Matrix.det_diagonal]

private lemma re_trace_pow_eq_sum_eigenvalues_pow {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (k : ℕ) :
    ((A ^ k).trace).re = ∑ j : Fin N, hA.eigenvalues j ^ k := by
  have hpow : A ^ k = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (Matrix.diagonal fun j : Fin N ↦ ((hA.eigenvalues j : ℂ) ^ k)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_pow]
    congr 1
    rw [Matrix.diagonal_pow]
    rfl
  rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma log_norm_dirichletPolyP_eq_sum_eigenvalues (a b : ℤ → ℝ) {z : ℂ}
    (hz : z.im ≠ 0) (N : ℕ) :
    JacobiOperator.dirichletPolyP a b z N ≠ 0 ∧
      Real.log ‖JacobiOperator.dirichletPolyP a b z N‖ =
        ∑ j : Fin N,
          Real.log ‖z - ((isHermitian_dirichletMatrix a b 0 N).eigenvalues j : ℂ)‖ := by
  have hH := isHermitian_dirichletMatrix a b 0 N
  have hdet : JacobiOperator.dirichletPolyP a b z N =
      ∏ j : Fin N, (z - (hH.eigenvalues j : ℂ)) := by
    rw [JacobiOperator.dirichletPolyP_def]
    exact det_smul_one_sub_eq_prod_eigenvalues hH z
  have hne : ∀ j : Fin N, z - (hH.eigenvalues j : ℂ) ≠ 0 := fun j heq ↦ by
    have him : (z - (hH.eigenvalues j : ℂ)).im = 0 := by rw [heq, Complex.zero_im]
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
    exact hz him
  refine ⟨by rw [hdet]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j, ?_⟩
  rw [hdet, norm_prod, Real.log_prod fun j _ ↦ norm_ne_zero_iff.mpr (hne j)]

private lemma norm_det_submatrix_succAbove_le_of_isHermitian {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (i : Fin (N + 1)) :
    (z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - A).det ≠ 0 ∧
      ‖((z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - A).submatrix
          i.succAbove i.succAbove).det‖ ≤
        |z.im|⁻¹ * ‖(z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - A).det‖ := by
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := z • 1 - A
  have hMneg : M = -(A - z • 1) := by dsimp [M]; abel
  have huA : IsUnit (A - z • 1) := hA.isUnit_sub_smul_one_of_im_ne_zero hz
  have huM : IsUnit M := hMneg ▸ huA.neg
  have hdet_ne : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp huM)
  have hMinv : M⁻¹ = -(A - z • 1)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hMneg, neg_mul_neg]
    exact Matrix.mul_nonsing_inv (A - z • 1) ((Matrix.isUnit_iff_isUnit_det _).mp huA)
  have hnorm_inv : ‖M⁻¹‖ ≤ |z.im|⁻¹ := by
    rw [hMinv, norm_neg]
    exact hA.l2_opNorm_inv_sub_smul_one_le hz
  have hadj : M.adjugate i i = (M.submatrix i.succAbove i.succAbove).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Even.neg_one_pow ⟨(i : ℕ), rfl⟩, one_mul]
  have hrel : (M.submatrix i.succAbove i.succAbove).det = M⁻¹ i i * M.det := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hadj]
    field_simp [hdet_ne]
  refine ⟨hdet_ne, ?_⟩
  rw [hrel, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((Matrix.norm_apply_le_l2_opNorm M⁻¹ i i).trans hnorm_inv) (norm_nonneg _)

private lemma norm_dirichletPoly_bounds (a b : ℤ → ℝ) {z : ℂ} (hz : z.im ≠ 0) (N : ℕ) :
    ‖JacobiOperator.dirichletPolyP a b z N‖ ≤
        |z.im|⁻¹ * ‖JacobiOperator.dirichletPolyP a b z (N + 1)‖ ∧
      ‖JacobiOperator.dirichletPolyQ a b z (N + 1)‖ ≤
        |z.im|⁻¹ * ‖JacobiOperator.dirichletPolyP a b z (N + 1)‖ ∧
      ‖JacobiOperator.dirichletPolyQ a b z N‖ ≤
        |z.im|⁻¹ ^ 2 * ‖JacobiOperator.dirichletPolyP a b z (N + 1)‖ := by
  have hA0 := isHermitian_dirichletMatrix a b 0 (N + 1)
  have hPN : ‖JacobiOperator.dirichletPolyP a b z N‖ ≤
      |z.im|⁻¹ * ‖JacobiOperator.dirichletPolyP a b z (N + 1)‖ := by
    have h := (norm_det_submatrix_succAbove_le_of_isHermitian hA0 hz (Fin.last N)).2
    have hsub : (z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
        JacobiOperator.dirichletMatrix a b 0 (N + 1)).submatrix
          (Fin.last N).succAbove (Fin.last N).succAbove =
        z • 1 - JacobiOperator.dirichletMatrix a b 0 N := by
      ext i j; simp [Fin.succAbove_last, Matrix.one_apply, Fin.ext_iff]
    rw [hsub] at h
    simpa [JacobiOperator.dirichletPolyP_def] using h
  have hQN1 : ‖JacobiOperator.dirichletPolyQ a b z (N + 1)‖ ≤
      |z.im|⁻¹ * ‖JacobiOperator.dirichletPolyP a b z (N + 1)‖ := by
    have h := (norm_det_submatrix_succAbove_le_of_isHermitian hA0 hz 0).2
    have hsub : (z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
        JacobiOperator.dirichletMatrix a b 0 (N + 1)).submatrix
          (0 : Fin (N + 1)).succAbove (0 : Fin (N + 1)).succAbove =
        z • 1 - JacobiOperator.dirichletMatrix a b 1 N := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, JacobiOperator.dirichletMatrix_apply, Fin.val_succ, Fin.ext_iff]
      have h1 : (i : ℕ) + 1 = (j : ℕ) + 1 ↔ (i : ℕ) = (j : ℕ) := Nat.add_right_cancel_iff
      have h2 : (i : ℕ) + 1 + 1 = (j : ℕ) + 1 ↔ (i : ℕ) + 1 = (j : ℕ) := Nat.add_right_cancel_iff
      have h3 : (j : ℕ) + 1 + 1 = (i : ℕ) + 1 ↔ (j : ℕ) + 1 = (i : ℕ) := Nat.add_right_cancel_iff
      have hi : ((0 : ℕ) : ℤ) + ((i : ℕ) + 1 : ℕ) = ((1 : ℕ) : ℤ) + (i : ℕ) := by push_cast; ring
      have hj : ((0 : ℕ) : ℤ) + ((j : ℕ) + 1 : ℕ) = ((1 : ℕ) : ℤ) + (j : ℕ) := by push_cast; ring
      simp only [h1, h2, h3, hi, hj]
    rw [hsub] at h
    simpa [JacobiOperator.dirichletPolyP_def, JacobiOperator.dirichletPolyQ_succ] using h
  have hQN : ‖JacobiOperator.dirichletPolyQ a b z N‖ ≤
      |z.im|⁻¹ ^ 2 * ‖JacobiOperator.dirichletPolyP a b z (N + 1)‖ := by
    cases N with
    | zero =>
      simp only [JacobiOperator.dirichletPolyQ_zero, norm_zero]
      positivity
    | succ k =>
      have hA1 := isHermitian_dirichletMatrix a b 1 (k + 1)
      have h := (norm_det_submatrix_succAbove_le_of_isHermitian hA1 hz (Fin.last k)).2
      have hsub : (z • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) -
          JacobiOperator.dirichletMatrix a b 1 (k + 1)).submatrix
            (Fin.last k).succAbove (Fin.last k).succAbove =
          z • 1 - JacobiOperator.dirichletMatrix a b 1 k := by
        ext i j; simp [Fin.succAbove_last, Matrix.one_apply, Fin.ext_iff]
      rw [hsub] at h
      have hQk : ‖JacobiOperator.dirichletPolyQ a b z (k + 1)‖ ≤
          |z.im|⁻¹ * ‖JacobiOperator.dirichletPolyQ a b z (k + 2)‖ := by
        simpa [JacobiOperator.dirichletPolyQ_succ] using h
      calc ‖JacobiOperator.dirichletPolyQ a b z (k + 1)‖
          ≤ |z.im|⁻¹ * ‖JacobiOperator.dirichletPolyQ a b z (k + 2)‖ := hQk
        _ ≤ |z.im|⁻¹ * (|z.im|⁻¹ * ‖JacobiOperator.dirichletPolyP a b z (k + 2)‖) :=
            mul_le_mul_of_nonneg_left hQN1 (by positivity)
        _ = |z.im|⁻¹ ^ 2 * ‖JacobiOperator.dirichletPolyP a b z (k + 2)‖ := by ring
  exact ⟨hPN, hQN1, hQN⟩

/-- Entrywise upper bound on the $\ell^2$ operator norm of a $2 \times 2$ complex matrix. -/
lemma l2_opNorm_fin_two_le_sum (T : Mat2ℂ) :
    ‖T‖ ≤ ‖T 0 0‖ + ‖T 0 1‖ + ‖T 1 0‖ + ‖T 1 1‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hcoord : ∀ i : Fin 2, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) T u i‖ ≤
      (‖T i 0‖ + ‖T i 1‖) * ‖u‖ := fun i ↦ by
    rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    calc ‖T i 0 * u 0 + T i 1 * u 1‖
        ≤ ‖T i 0‖ * ‖u 0‖ + ‖T i 1‖ * ‖u 1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖T i 0‖ * ‖u‖ + ‖T i 1‖ * ‖u‖ := by
          gcongr <;> exact PiLp.norm_apply_le u _
      _ = (‖T i 0‖ + ‖T i 1‖) * ‖u‖ := by ring
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) T u‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) T u 0‖ +
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) T u 1‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) T u 0),
      norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) T u 1)]
  calc ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) T u‖
      ≤ (‖T 0 0‖ + ‖T 0 1‖) * ‖u‖ + (‖T 1 0‖ + ‖T 1 1‖) * ‖u‖ :=
        hsq.trans (add_le_add (hcoord 0) (hcoord 1))
    _ = (‖T 0 0‖ + ‖T 0 1‖ + ‖T 1 0‖ + ‖T 1 1‖) * ‖u‖ := by ring

private lemma log_norm_transferProd_bounds (b : ℤ → ℝ) {z : ℂ} (hz : z.im ≠ 0) (N : ℕ) :
    Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) b z (N + 1)‖ ≤
        Real.log ‖JacobiOperator.transferProd (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) b z (N + 1)‖ ∧
      Real.log ‖JacobiOperator.transferProd (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) b z (N + 1)‖ ≤
        Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) b z (N + 1)‖ +
          2 * Real.log (1 + |z.im|⁻¹) := by
  let a : ℤ → ℝ := (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
  have ha1 : ∀ k : ℤ, a k = 1 := fun _ ↦ rfl
  have hT := JacobiOperator.transferProd_succ_eq_dirichlet (a := a) b (fun _ ↦ one_ne_zero) z N
  have hT_simp : JacobiOperator.transferProd a b z (N + 1) =
      Matrix.of ![![JacobiOperator.dirichletPolyP a b z (N + 1),
          -JacobiOperator.dirichletPolyQ a b z (N + 1)],
        ![JacobiOperator.dirichletPolyP a b z N,
          -JacobiOperator.dirichletPolyQ a b z N]] := by
    rw [hT]; ext i j; fin_cases i <;> fin_cases j <;> simp [ha1]
  have hPne : JacobiOperator.dirichletPolyP a b z (N + 1) ≠ 0 :=
    (log_norm_dirichletPolyP_eq_sum_eigenvalues a b hz (N + 1)).1
  have hPpos : 0 < ‖JacobiOperator.dirichletPolyP a b z (N + 1)‖ := norm_pos_iff.mpr hPne
  have hlow : ‖JacobiOperator.dirichletPolyP a b z (N + 1)‖ ≤
      ‖JacobiOperator.transferProd a b z (N + 1)‖ := by
    have h00 := Matrix.norm_apply_le_l2_opNorm (JacobiOperator.transferProd a b z (N + 1)) 0 0
    have hentry : JacobiOperator.transferProd a b z (N + 1) 0 0 =
        JacobiOperator.dirichletPolyP a b z (N + 1) := by
      rw [hT_simp]; rfl
    rwa [hentry] at h00
  obtain ⟨hPN, hQN1, hQN⟩ := norm_dirichletPoly_bounds a b hz N
  have hhigh : ‖JacobiOperator.transferProd a b z (N + 1)‖ ≤
      (1 + |z.im|⁻¹) ^ 2 * ‖JacobiOperator.dirichletPolyP a b z (N + 1)‖ := by
    have hsum := l2_opNorm_fin_two_le_sum (JacobiOperator.transferProd a b z (N + 1))
    have he00 : JacobiOperator.transferProd a b z (N + 1) 0 0 =
        JacobiOperator.dirichletPolyP a b z (N + 1) := by rw [hT_simp]; rfl
    have he01 : JacobiOperator.transferProd a b z (N + 1) 0 1 =
        -JacobiOperator.dirichletPolyQ a b z (N + 1) := by rw [hT_simp]; rfl
    have he10 : JacobiOperator.transferProd a b z (N + 1) 1 0 =
        JacobiOperator.dirichletPolyP a b z N := by rw [hT_simp]; rfl
    have he11 : JacobiOperator.transferProd a b z (N + 1) 1 1 =
        -JacobiOperator.dirichletPolyQ a b z N := by rw [hT_simp]; rfl
    rw [he00, he01, he10, he11, norm_neg, norm_neg] at hsum
    nlinarith [hsum, hPN, hQN1, hQN]
  have hc_pos : 0 < 1 + |z.im|⁻¹ := by positivity
  refine ⟨Real.log_le_log hPpos hlow, ?_⟩
  calc Real.log ‖JacobiOperator.transferProd a b z (N + 1)‖
      ≤ Real.log ((1 + |z.im|⁻¹) ^ 2 * ‖JacobiOperator.dirichletPolyP a b z (N + 1)‖) :=
        Real.log_le_log (hPpos.trans_le hlow) hhigh
    _ = Real.log ‖JacobiOperator.dirichletPolyP a b z (N + 1)‖ +
          2 * Real.log (1 + |z.im|⁻¹) := by
        rw [Real.log_mul (pow_ne_zero 2 hc_pos.ne') hPpos.ne', Real.log_pow]; ring

private lemma continuous_dirichletMatrix {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (m N : ℕ) :
    Continuous (fun x : ℝ ↦
      JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) (qpPotential α v x) m N) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [JacobiOperator.dirichletMatrix_apply]
  split_ifs
  · refine Complex.continuous_ofReal.comp ?_
    have hcont : Continuous (fun x : ℝ ↦
        (v ((x + (((m : ℤ) + (i : ℕ) : ℤ) : ℝ) * α : ℝ) : ℂ)).re) :=
      Complex.continuous_re.comp ((analyticPotential_continuous_real hv).comp
        (continuous_id.add continuous_const))
    exact hcont.congr fun x ↦ (qpPotential_apply hv α x _).symm
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

private lemma continuous_log_norm_dirichletPolyP {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) (N : ℕ) :
    Continuous (fun x : ℝ ↦
      Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
        (qpPotential α v x) z N‖) := by
  have hdet : Continuous (fun x : ℝ ↦
      JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) (qpPotential α v x) z N) := by
    simp_rw [JacobiOperator.dirichletPolyP_def]
    exact Continuous.matrix_det (continuous_const.sub (continuous_dirichletMatrix hv α 0 N))
  exact (continuous_norm.comp hdet).log fun x ↦
    norm_ne_zero_iff.mpr (log_norm_dirichletPolyP_eq_sum_eigenvalues _ _ hz N).1

private lemma tendsto_avg_log_norm_dirichletPolyP {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun N : ℕ ↦
      (∫ x in (0 : ℝ)..1,
        Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) z (N + 1)‖) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle z v) 0)) := by
  have hA := isAnalyticCocycle_qpSchrodingerCocycle hv z
  have h0 : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ :=
    ⟨neg_lt_zero.mpr (isAnalyticPotential_iff.mp hv).1, (isAnalyticPotential_iff.mp hv).1⟩
  have hlyap : Tendsto (fun N : ℕ ↦
      (∫ x in (0 : ℝ)..1,
        Real.log ‖JacobiOperator.transferProd (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) z (N + 1)‖) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle z v) 0)) := by
    have ht := (TransferCocycle.tendsto_qpLyapunov α (hA.continuous_complexifiedSlice h0)
      (hA.periodic_complexifiedSlice h0)).comp (tendsto_add_atTop_nat 1)
    rw [← TransferCocycle.complexifiedLyapunov_apply] at ht
    refine ht.congr fun N ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [qpIterate_qpSchrodingerCocycle_eq_transferProd hv]
  let c : ℝ := 2 * Real.log (1 + |z.im|⁻¹)
  have hlow_t : Tendsto (fun N : ℕ ↦
      (∫ x in (0 : ℝ)..1,
        Real.log ‖JacobiOperator.transferProd (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) z (N + 1)‖) / ((N + 1 : ℕ) : ℝ) - c / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle z v) 0 - 0)) :=
    hlyap.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  rw [sub_zero] at hlow_t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_t hlyap (fun N ↦ ?_) (fun N ↦ ?_)
  · have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hintP :=
      (continuous_log_norm_dirichletPolyP hv α hz (N + 1)).intervalIntegrable (μ := volume) 0 1
    have hintT : IntervalIntegrable (fun x : ℝ ↦
        Real.log ‖JacobiOperator.transferProd (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) z (N + 1)‖) volume 0 1 := by
      have hcont := TransferCocycle.continuous_log_norm_qpIterate α
        (hA.continuous_complexifiedSlice h0) (N + 1)
      simpa only [qpIterate_qpSchrodingerCocycle_eq_transferProd hv] using
        hcont.intervalIntegrable 0 1
    have hmono : (∫ x in (0 : ℝ)..1,
        Real.log ‖JacobiOperator.transferProd (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) z (N + 1)‖) ≤
        (∫ x in (0 : ℝ)..1,
          Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
            (qpPotential α v x) z (N + 1)‖) + c := by
      have := intervalIntegral.integral_mono_on zero_le_one hintT
        (hintP.add (intervalIntegrable_const (μ := volume)))
        fun x _ ↦ (log_norm_transferProd_bounds (qpPotential α v x) hz N).2
      rwa [intervalIntegral.integral_add hintP (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at this
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  · have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hintP :=
      (continuous_log_norm_dirichletPolyP hv α hz (N + 1)).intervalIntegrable (μ := volume) 0 1
    have hintT : IntervalIntegrable (fun x : ℝ ↦
        Real.log ‖JacobiOperator.transferProd (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) z (N + 1)‖) volume 0 1 := by
      have hcont := TransferCocycle.continuous_log_norm_qpIterate α
        (hA.continuous_complexifiedSlice h0) (N + 1)
      simpa only [qpIterate_qpSchrodingerCocycle_eq_transferProd hv] using
        hcont.intervalIntegrable 0 1
    exact div_le_div_of_nonneg_right
      (intervalIntegral.integral_mono_on zero_le_one hintP hintT
        fun x _ ↦ (log_norm_transferProd_bounds (qpPotential α v x) hz N).1) hpos.le

end DirichletAndTransfer

/-! ### 2. Finite Propagation Speed and Thouless Formula off the Real Axis (`Im z ≠ 0`) -/

section OffRealAxis

private lemma discreteSchrodinger_pow_single_eq_zero (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    ∀ (k : ℕ) (j n : ℤ), (n < j - (k : ℤ) ∨ j + (k : ℤ) < n) →
      ((JacobiOperator.discreteSchrodinger V ^ k) (lp.single 2 j (1 : ℂ))) n = 0
  | 0, j, n, h => by
    have hnj : n ≠ j := by omega
    rw [pow_zero, one_apply_eq_self]
    exact lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 j (1 : ℂ) hnj
  | k + 1, j, n, h => by
    rw [pow_succ', mul_apply_eq_comp, JacobiOperator.discreteSchrodinger_apply]
    have h1 : ((JacobiOperator.discreteSchrodinger V ^ k) (lp.single 2 j (1 : ℂ))) (n + 1) = 0 :=
      discreteSchrodinger_pow_single_eq_zero V k j (n + 1) (by omega)
    have h2 : ((JacobiOperator.discreteSchrodinger V ^ k) (lp.single 2 j (1 : ℂ))) n = 0 :=
      discreteSchrodinger_pow_single_eq_zero V k j n (by omega)
    have h3 : ((JacobiOperator.discreteSchrodinger V ^ k) (lp.single 2 j (1 : ℂ))) (n - 1) = 0 :=
      discreteSchrodinger_pow_single_eq_zero V k j (n - 1) (by omega)
    rw [h1, h2, h3]; ring

private lemma dirichletMatrix_pow_eq_discreteSchrodinger_pow (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (N : ℕ) :
    ∀ (k : ℕ) (j : Fin N), k ≤ (j : ℕ) → (j : ℕ) + k < N → ∀ i : Fin N,
      (JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) V 0 N ^ k) i j =
        ((JacobiOperator.discreteSchrodinger V ^ k) (lp.single 2 (j : ℤ) (1 : ℂ))) (i : ℤ)
  | 0, j, _, _, i => by
    simp only [pow_zero, Matrix.one_apply, one_apply_eq_self]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) := by exact_mod_cast Fin.val_ne_of_ne hij
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 ((j : ℕ) : ℤ) (1 : ℂ) hne]
  | k + 1, j, hkj, hjk, i => by
    let H := JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) V 0 N
    let ψ : ℓ²ℤ := (JacobiOperator.discreteSchrodinger V ^ k) (lp.single 2 (j : ℤ) (1 : ℂ))
    have ih : ∀ m : Fin N, (H ^ k) m j = ψ (m : ℤ) :=
      dirichletMatrix_pow_eq_discreteSchrodinger_pow V N k j (by omega) (by omega)
    rw [pow_succ', Matrix.mul_apply, pow_succ', mul_apply_eq_comp,
      JacobiOperator.discreteSchrodinger_apply]
    change ∑ m : Fin N, H i m * (H ^ k) m j =
      ψ ((i : ℤ) + 1) + (V (i : ℤ) : ℂ) * ψ (i : ℤ) + ψ ((i : ℤ) - 1)
    simp_rw [ih]
    have hsum := dirichletMatrix_mul_sum_eq V 0 N (fun m : Fin N ↦ ψ (m : ℤ)) i
    simp only [Nat.cast_zero, zero_add] at hsum
    rw [hsum]
    have hup : (if h : (i : ℕ) + 1 < N then ψ ((⟨(i : ℕ) + 1, h⟩ : Fin N) : ℤ) else 0) =
        ψ ((i : ℤ) + 1) := by
      split_ifs with hi
      · congr 1
      · have hiN : ((i : ℕ) : ℤ) + 1 = (N : ℤ) := by omega
        rw [hiN]
        exact (discreteSchrodinger_pow_single_eq_zero V k (j : ℤ) (N : ℤ) (Or.inr (by omega))).symm
    have hdn : (if h : 0 < (i : ℕ) then ψ ((⟨(i : ℕ) - 1, by omega⟩ : Fin N) : ℤ) else 0) =
        ψ ((i : ℤ) - 1) := by
      split_ifs with hi
      · dsimp only; rw [Nat.cast_sub hi, Nat.cast_one]
      · have hi0 : ((i : ℕ) : ℤ) - 1 = -1 := by omega
        rw [hi0]
        exact (discreteSchrodinger_pow_single_eq_zero V k (j : ℤ) (-1) (Or.inl (by omega))).symm
    rw [hup, hdn]; ring

private lemma inner_single_qpSchrodingerOp_pow {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α x : ℝ) (j k : ℕ) :
    ⟪lp.single 2 (j : ℤ) (1 : ℂ),
        (qpSchrodingerOp α v x ^ k) (lp.single 2 (j : ℤ) (1 : ℂ))⟫_ℂ =
      ⟪lp.single 2 (0 : ℤ) (1 : ℂ),
        (qpSchrodingerOp α v (x + (j : ℝ) * α) ^ k) (lp.single 2 (0 : ℤ) (1 : ℂ))⟫_ℂ := by
  let S := JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap
  let Si := JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap
  have hSSi : S * Si = 1 := by ext ψ n; simp [S, Si]
  have hSiS : Si * S = 1 := by ext ψ n; simp [S, Si]
  have hSSi_pow : ∀ m : ℕ, (S ^ m) * (Si ^ m) = 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc S Si, hSSi, one_mul, ih]
  have hSiS_pow : ∀ m : ℕ, (Si ^ m) * (S ^ m) = 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc Si S, hSiS, one_mul, ih]
  have hSadj : ∀ m : ℕ, ∀ φ ψ : ℓ²ℤ, ⟪(Si ^ m) φ, ψ⟫_ℂ = ⟪φ, (S ^ m) ψ⟫_ℂ := by
    intro m
    induction m with
    | zero => intro φ ψ; simp
    | succ m ih =>
      intro φ ψ
      rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      change ⟪JacobiOperator.bilateralShift.symm φ, (S ^ m) ψ⟫_ℂ =
        ⟪φ, JacobiOperator.bilateralShift ((S ^ m) ψ)⟫_ℂ
      rw [← JacobiOperator.bilateralShift.inner_map_map,
        LinearIsometryEquiv.apply_symm_apply]
  have hSi_single : ∀ m : ℕ, (Si ^ m) (lp.single 2 (0 : ℤ) (1 : ℂ)) =
      lp.single 2 (m : ℤ) (1 : ℂ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      ext n
      simp only [Si, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, JacobiOperator.bilateralShift_symm_apply]
      by_cases hn : n = (m : ℤ) + 1
      · subst hn; simp
      · have hn' : n - 1 ≠ (m : ℤ) := by omega
        rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 (m : ℤ) (1 : ℂ) hn',
          lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 ((m + 1 : ℕ) : ℤ) (1 : ℂ)
            (by push_cast; exact hn)]
  have hconj : ∀ m : ℕ, (S ^ m) * qpSchrodingerOp α v x * (Si ^ m) =
      qpSchrodingerOp α v (x + (m : ℝ) * α) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ, show (S * S ^ m) * qpSchrodingerOp α v x * (Si ^ m * Si) =
          S * ((S ^ m) * qpSchrodingerOp α v x * (Si ^ m)) * Si by simp only [mul_assoc],
        ih, conj_bilateralShift_qpSchrodingerOp hv α (x + (m : ℝ) * α)]
      congr 1; push_cast; ring
  have hconj_pow : ∀ m : ℕ, (S ^ m) * (qpSchrodingerOp α v x ^ k) * (Si ^ m) =
      qpSchrodingerOp α v (x + (m : ℝ) * α) ^ k := fun m ↦ by
    rw [← hconj m]
    induction k with
    | zero => simpa using hSSi_pow m
    | succ r ih =>
      rw [pow_succ, pow_succ, ← ih]
      symm
      calc (S ^ m * qpSchrodingerOp α v x ^ r * Si ^ m) *
              (S ^ m * qpSchrodingerOp α v x * Si ^ m)
          = S ^ m * qpSchrodingerOp α v x ^ r * (Si ^ m * S ^ m) *
              qpSchrodingerOp α v x * Si ^ m := by simp only [mul_assoc]
        _ = S ^ m * (qpSchrodingerOp α v x ^ r * qpSchrodingerOp α v x) * Si ^ m := by
            rw [hSiS_pow m, mul_one]; simp only [mul_assoc]
  rw [← hSi_single j, hSadj j, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hconj_pow j]

private lemma integral_idsMeasure_pow {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (k : ℕ) :
    ∫ t : ℝ, t ^ k ∂(idsMeasure α v) =
      ∫ x in (0 : ℝ)..1,
        (⟪lp.single 2 (0 : ℤ) (1 : ℂ),
          (qpSchrodingerOp α v x ^ k) (lp.single 2 (0 : ℤ) (1 : ℂ))⟫_ℂ).re := by
  rw [integral_idsMeasure_of_continuous hv α (continuous_pow k),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  have := isSelfAdjoint_qpSchrodingerOp α v x
  rw [cfc_pow_id (R := ℝ) (qpSchrodingerOp α v x) k]

private lemma l2_opNorm_pow_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hA : ‖A‖ ≤ R) : ∀ r : ℕ, ‖A ^ r‖ ≤ R ^ r
  | 0 => by simpa using Matrix.l2_opNorm_one_le (n := Fin N) (𝕜 := ℂ)
  | r + 1 => by
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (l2_opNorm_pow_le hR hA r) hA (norm_nonneg _) (pow_nonneg hR r))

private lemma tendsto_avg_trace_dirichletMatrix_pow {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ ↦
      (∫ x in (0 : ℝ)..1,
        ((JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) 0 (N + 1) ^ k).trace).re) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ t : ℝ, t ^ k ∂(idsMeasure α v))) := by
  obtain ⟨M, hM0, hM⟩ := analyticPotential_norm_bound hv
  let R : ℝ := 2 + M
  have hR_ge : 1 ≤ R := by dsimp [R]; linarith
  let e0 : ℓ²ℤ := lp.single 2 (0 : ℤ) (1 : ℂ)
  let gDiag : ℝ → ℝ := fun x ↦ (⟪e0, (qpSchrodingerOp α v x ^ k) e0⟫_ℂ).re
  let ck : ℝ := ∫ x in (0 : ℝ)..1, gDiag x
  have hck_eq : ∫ t : ℝ, t ^ k ∂(idsMeasure α v) = ck := integral_idsMeasure_pow hv α k
  rw [hck_eq]
  have hf_cont : Continuous gDiag :=
    Complex.continuous_re.comp ((continuous_const (y := e0)).inner
      ((ContinuousLinearMap.apply ℂ _ e0).continuous.comp
        ((continuous_qpSchrodingerOp hv α).pow k)))
  have hf_per : Function.Periodic gDiag 1 := fun x ↦ by
    simpa [gDiag, Int.cast_one] using congrArg (fun T : ℓ²ℤ →L[ℂ] ℓ²ℤ ↦
      (⟪e0, (T ^ k) e0⟫_ℂ).re) (qpSchrodingerOp_add_int hv α x 1)
  have hf_bound : ∀ x : ℝ, |gDiag x| ≤ R ^ k := fun x ↦ by
    have hsingle : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
    have hpow : ∀ r : ℕ, ‖qpSchrodingerOp α v x ^ r‖ ≤ R ^ r := fun r ↦ by
      induction r with
      | zero =>
        simp only [pow_zero]
        exact ContinuousLinearMap.norm_id_le (E := ℓ²ℤ) (𝕜 := ℂ)
      | succ r ih =>
        rw [pow_succ, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ih (norm_qpSchrodingerOp_le hv hM0 hM α x) (norm_nonneg _) (by positivity))
    calc |gDiag x|
        ≤ ‖⟪e0, (qpSchrodingerOp α v x ^ k) e0⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖e0‖ * ‖(qpSchrodingerOp α v x ^ k) e0‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖qpSchrodingerOp α v x ^ k‖ * 1) := by
          rw [hsingle]; gcongr
          simpa [hsingle] using (qpSchrodingerOp α v x ^ k).le_opNorm e0
      _ ≤ R ^ k := by simpa using hpow k
  have hck_bound : |ck| ≤ R ^ k := by
    calc |ck| ≤ ∫ x in (0 : ℝ)..1, |gDiag x| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, R ^ k :=
          intervalIntegral.integral_mono_on zero_le_one (hf_cont.abs.intervalIntegrable 0 1)
            (intervalIntegrable_const (μ := volume)) fun x _ ↦ hf_bound x
      _ = R ^ k := by simp
  have hdiff_le : ∀ N : ℕ,
      |(∫ x in (0 : ℝ)..1,
          ((JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
            (qpPotential α v x) 0 (N + 1) ^ k).trace).re) / ((N + 1 : ℕ) : ℝ) - ck| ≤
        (4 * (k : ℝ) * R ^ k) / ((N + 1 : ℕ) : ℝ) := fun N ↦ by
    let m := N + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let H : ℝ → Matrix (Fin m) (Fin m) ℂ :=
      fun x ↦ JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) (qpPotential α v x) 0 m
    have hH_cont : Continuous H := continuous_dirichletMatrix hv α 0 m
    have hdiag_cont : ∀ j : Fin m, Continuous (fun x : ℝ ↦ ((H x ^ k) j j).re) := fun j ↦
      Complex.continuous_re.comp ((continuous_apply j).comp ((continuous_apply j).comp
        (hH_cont.pow k)))
    have htr : (∫ x in (0 : ℝ)..1, ((H x ^ k).trace).re) =
        ∑ j : Fin m, ∫ x in (0 : ℝ)..1, ((H x ^ k) j j).re := by
      have hre : ∀ x : ℝ, ((H x ^ k).trace).re = ∑ j : Fin m, ((H x ^ k) j j).re := fun x ↦ by
        simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      simp_rw [hre]
      exact intervalIntegral.integral_finsetSum fun j _ ↦ (hdiag_cont j).intervalIntegrable 0 1
    have hinterior : ∀ j : Fin m, k ≤ (j : ℕ) → (j : ℕ) + k < m →
        (∫ x in (0 : ℝ)..1, ((H x ^ k) j j).re) = ck := fun j hkj hjm ↦ by
      have hpt : ∀ x : ℝ, ((H x ^ k) j j).re = gDiag (x + (j : ℝ) * α) := fun x ↦ by
        have h1 :=
          dirichletMatrix_pow_eq_discreteSchrodinger_pow (qpPotential α v x) m k j hkj hjm j
        have h2 : ((JacobiOperator.discreteSchrodinger (qpPotential α v x) ^ k)
            (lp.single 2 (j : ℤ) (1 : ℂ))) (j : ℤ) =
            ⟪lp.single 2 (j : ℤ) (1 : ℂ),
              (qpSchrodingerOp α v x ^ k) (lp.single 2 (j : ℤ) (1 : ℂ))⟫_ℂ := by
          rw [qpSchrodingerOp_def]; simp [lp.inner_single_left]
        rw [show (H x ^ k) j j = _ from h1, h2, inner_single_qpSchrodingerOp_pow hv α x j k]
      simp_rw [hpt]
      rw [intervalIntegral.integral_comp_add_right gDiag ((j : ℝ) * α)]
      simpa [ck, zero_add, add_comm] using hf_per.intervalIntegral_add_eq ((j : ℝ) * α) 0
    have hdiag_bound : ∀ j : Fin m, |∫ x in (0 : ℝ)..1, ((H x ^ k) j j).re| ≤ R ^ k := fun j ↦ by
      have hpt_b : ∀ x : ℝ, |((H x ^ k) j j).re| ≤ R ^ k := fun x ↦ by
        have hHx : ‖H x‖ ≤ R := l2_opNorm_dirichletMatrix_le hM0 (qpPotential_abs_le hv hM α x) 0 m
        exact (Complex.abs_re_le_norm _).trans
          ((Matrix.norm_apply_le_l2_opNorm (H x ^ k) j j).trans
            (l2_opNorm_pow_le (by positivity) hHx k))
      calc |∫ x in (0 : ℝ)..1, ((H x ^ k) j j).re|
          ≤ ∫ x in (0 : ℝ)..1, |((H x ^ k) j j).re| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, R ^ k :=
            intervalIntegral.integral_mono_on zero_le_one
              ((hdiag_cont j).abs.intervalIntegrable 0 1)
              (intervalIntegrable_const (μ := volume)) fun x _ ↦ hpt_b x
        _ = R ^ k := by simp
    let B : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ ¬ (k ≤ (j : ℕ) ∧ (j : ℕ) + k < m)
    have hB_card : B.card ≤ 2 * k := by
      have hsub : B ⊆ (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k) ∪
          (Finset.univ.filter fun j : Fin m ↦ m ≤ (j : ℕ) + k) := fun j hj ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
        omega
      have hc1 : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k).card ≤ k := by
        calc (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k).card
            ≤ ((Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).ge
          _ ≤ (Finset.range k).card := Finset.card_le_card fun a ha ↦ by
              rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_range.mpr hj
          _ = k := Finset.card_range k
      have hc2 : (Finset.univ.filter fun j : Fin m ↦ m ≤ (j : ℕ) + k).card ≤ k := by
        let g : Fin m → ℕ := fun j ↦ m - 1 - (j : ℕ)
        have hg_inj : Function.Injective g := fun a b hab ↦ Fin.ext (by
          dsimp [g] at hab; have := a.isLt; have := b.isLt; omega)
        calc (Finset.univ.filter fun j : Fin m ↦ m ≤ (j : ℕ) + k).card
            = ((Finset.univ.filter fun j : Fin m ↦ m ≤ (j : ℕ) + k).image g).card :=
              (Finset.card_image_of_injective _ hg_inj).symm
          _ ≤ (Finset.range k).card := Finset.card_le_card fun a ha ↦ by
              rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_range.mpr (by dsimp [g]; have := j.isLt; omega)
          _ = k := Finset.card_range k
      calc B.card ≤ ((Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k) ∪
              (Finset.univ.filter fun j : Fin m ↦ m ≤ (j : ℕ) + k)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k).card +
              (Finset.univ.filter fun j : Fin m ↦ m ≤ (j : ℕ) + k).card := Finset.card_union_le _ _
        _ ≤ 2 * k := by omega
    have hsum_eq : (∫ x in (0 : ℝ)..1, ((H x ^ k).trace).re) / (m : ℝ) - ck =
        (∑ j : Fin m, ((∫ x in (0 : ℝ)..1, ((H x ^ k) j j).re) - ck)) / (m : ℝ) := by
      rw [htr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ ck hm_pos.ne']
    rw [hsum_eq, abs_div, abs_of_pos hm_pos]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    calc |∑ j : Fin m, ((∫ x in (0 : ℝ)..1, ((H x ^ k) j j).re) - ck)|
        ≤ ∑ j : Fin m, |(∫ x in (0 : ℝ)..1, ((H x ^ k) j j).re) - ck| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ B, |(∫ x in (0 : ℝ)..1, ((H x ^ k) j j).re) - ck| := by
          symm
          refine Finset.sum_subset (Finset.subset_univ B) fun j _ hjB ↦ ?_
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjB
          rw [hinterior j hjB.1 hjB.2, sub_self, abs_zero]
      _ ≤ ∑ _ ∈ B, (2 * R ^ k) := Finset.sum_le_sum fun j _ ↦ by
          calc |(∫ x in (0 : ℝ)..1, ((H x ^ k) j j).re) - ck|
              ≤ |∫ x in (0 : ℝ)..1, ((H x ^ k) j j).re| + |ck| := abs_sub _ _
            _ ≤ R ^ k + R ^ k := add_le_add (hdiag_bound j) hck_bound
            _ = 2 * R ^ k := by ring
      _ = (B.card : ℝ) * (2 * R ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * k : ℕ) : ℝ) * (2 * R ^ k) := by gcongr
      _ = 4 * (k : ℝ) * R ^ k := by push_cast; ring
  have hzero : Tendsto (fun N : ℕ ↦ (4 * (k : ℝ) * R ^ k) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hzero ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  rw [Real.dist_eq]
  exact (hdiff_le N).trans_lt h

/-- Every continuous real-valued function is integrable against the compactly supported IDS
measure. -/
lemma integrable_of_continuous_idsMeasure {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (idsMeasure α v) := by
  have := isProbabilityMeasure_idsMeasure hv α
  have hrestrict : (idsMeasure α v).restrict (qpSchrodingerSpectrum α v) = idsMeasure α v :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (idsMeasure_compl_qpSchrodingerSpectrum_eq_zero hv hα))
  rw [← hrestrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_qpSchrodingerSpectrum α v)

/-- **Thouless Formula off the Real Axis**: for irrational `α`, analytic $1$-periodic real
potential `v`, and non-real energy `z` ($\mathrm{Im}\, z \ne 0$), `t ↦ log ‖z - t‖` is integrable
against `idsMeasure α v` with integral equal to $L(\alpha, A^{(z, v)}_0)$. -/
theorem thouless_lyapunov_ids_formula_im_ne_zero {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ ↦ Real.log ‖z - (t : ℂ)‖) (idsMeasure α v) ∧
    TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle z v) 0 =
      ∫ t : ℝ, Real.log ‖z - (t : ℂ)‖ ∂(idsMeasure α v) := by
  have := isProbabilityMeasure_idsMeasure hv α
  obtain ⟨M, hM0, hM⟩ := analyticPotential_norm_bound hv
  let R : ℝ := 2 + M
  let f : ℝ → ℝ := fun t ↦ Real.log ‖z - (t : ℂ)‖
  have hf_ne : ∀ t : ℝ, ‖z - (t : ℂ)‖ ≠ 0 := fun t h0 ↦ by
    have hzt : z = (t : ℂ) := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact hz (by simp [hzt])
  have hf_cont : Continuous f :=
    (continuous_norm.comp (continuous_const.sub Complex.continuous_ofReal)).log hf_ne
  refine ⟨integrable_of_continuous_idsMeasure hα hv hf_cont, ?_⟩
  have hA := tendsto_avg_log_norm_dirichletPolyP hv α hz
  suffices hA_f : Tendsto (fun N : ℕ ↦
      (∫ x in (0 : ℝ)..1,
        Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) z (N + 1)‖) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ t : ℝ, f t ∂(idsMeasure α v))) by
    exact tendsto_nhds_unique hA hA_f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf_cont.continuousOn
    (ε / 3) (by linarith)
  have hp_int_eq : ∫ t : ℝ, p.eval t ∂(idsMeasure α v) =
      ∑ k ∈ p.support, p.coeff k * ∫ t : ℝ, t ^ k ∂(idsMeasure α v) := by
    simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    rw [integral_finsetSum p.support fun k _ ↦
      (integrable_of_continuous_idsMeasure hα hv (continuous_pow k)).const_mul (p.coeff k)]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hIp_diff : |∫ t : ℝ, p.eval t ∂(idsMeasure α v) - ∫ t : ℝ, f t ∂(idsMeasure α v)| ≤
      ε / 3 := by
    have hcomp := idsMeasure_compl_Icc_eq_zero hα hv hM0 hM
    rw [← integral_sub (integrable_of_continuous_idsMeasure hα hv p.continuous)
      (integrable_of_continuous_idsMeasure hα hv hf_cont)]
    calc |∫ t : ℝ, (p.eval t - f t) ∂(idsMeasure α v)|
        ≤ ∫ t : ℝ, |p.eval t - f t| ∂(idsMeasure α v) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, (ε / 3) ∂(idsMeasure α v) := by
          refine integral_mono_ae
            ((integrable_of_continuous_idsMeasure hα hv p.continuous).sub
              (integrable_of_continuous_idsMeasure hα hv hf_cont)).abs
            (integrable_const _) ?_
          filter_upwards [ae_iff.mpr hcomp] with t ht
          exact (hp t ht).le
      _ = ε / 3 := by simp
  let B : ℕ → ℝ := fun N ↦
    ∑ k ∈ p.support, p.coeff k *
      ((∫ x in (0 : ℝ)..1,
        ((JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) 0 (N + 1) ^ k).trace).re) / ((N + 1 : ℕ) : ℝ))
  have hB_tendsto : Tendsto B atTop (𝓝 (∫ t : ℝ, p.eval t ∂(idsMeasure α v))) := by
    rw [hp_int_eq]
    exact tendsto_finsetSum p.support fun k _ ↦
      (tendsto_avg_trace_dirichletMatrix_pow hv α k).const_mul (p.coeff k)
  have hAB_diff : ∀ N : ℕ,
      |(∫ x in (0 : ℝ)..1,
          Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
            (qpPotential α v x) z (N + 1)‖) / ((N + 1 : ℕ) : ℝ) - B N| ≤ ε / 3 := fun N ↦ by
    let m := N + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let H : ℝ → Matrix (Fin m) (Fin m) ℂ :=
      fun x ↦ JacobiOperator.dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) (qpPotential α v x) 0 m
    have hH_cont : Continuous H := continuous_dirichletMatrix hv α 0 m
    have hB_int : B N = (∫ x in (0 : ℝ)..1,
        ∑ k ∈ p.support, p.coeff k * ((H x ^ k).trace).re) / (m : ℝ) := by
      rw [intervalIntegral.integral_finsetSum
        (f := fun k x ↦ p.coeff k * ((H x ^ k).trace).re)
        (fun k _ ↦ (continuous_const.mul (Complex.continuous_re.comp
          (Continuous.matrix_trace (hH_cont.pow k)))).intervalIntegrable 0 1), Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, mul_div_assoc]
    have hpt : ∀ x : ℝ,
        |Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
            (qpPotential α v x) z m‖ -
          ∑ k ∈ p.support, p.coeff k * ((H x ^ k).trace).re| ≤ (m : ℝ) * (ε / 3) := fun x ↦ by
      have hHx : (H x).IsHermitian :=
        isHermitian_dirichletMatrix (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) (qpPotential α v x) 0 m
      have hlog := (log_norm_dirichletPolyP_eq_sum_eigenvalues
        (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) (qpPotential α v x) hz m).2
      have hpoly : ∑ k ∈ p.support, p.coeff k * ((H x ^ k).trace).re =
          ∑ j : Fin m, p.eval (hHx.eigenvalues j) := by
        have htr_k : ∀ k : ℕ, ((H x ^ k).trace).re = ∑ j : Fin m, hHx.eigenvalues j ^ k :=
          re_trace_pow_eq_sum_eigenvalues_pow hHx
        simp_rw [htr_k, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      rw [hlog, hpoly, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin m, (f (hHx.eigenvalues j) - p.eval (hHx.eigenvalues j))|
          ≤ ∑ j : Fin m, |f (hHx.eigenvalues j) - p.eval (hHx.eigenvalues j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin m, (ε / 3) := Finset.sum_le_sum fun j _ ↦ by
            have hnorm := l2_opNorm_dirichletMatrix_le hM0 (qpPotential_abs_le hv hM α x) 0 m
            have heig : hHx.eigenvalues j ∈ Icc (-R) R := abs_le.mp
              ((abs_eigenvalues_le_l2_opNorm hHx j).trans hnorm)
            rw [abs_sub_comm]
            exact (hp _ heig).le
        _ = (m : ℝ) * (ε / 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hB_int, ← sub_div, abs_div, abs_of_pos hm_pos]
    have hcont1 := continuous_log_norm_dirichletPolyP hv α hz m
    have hcont2 : Continuous (fun x : ℝ ↦ ∑ k ∈ p.support, p.coeff k * ((H x ^ k).trace).re) :=
      continuous_finsetSum p.support fun k _ ↦
        continuous_const.mul (Complex.continuous_re.comp (Continuous.matrix_trace (hH_cont.pow k)))
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1)]
    have hint_le : |∫ x in (0 : ℝ)..1,
          (Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
              (qpPotential α v x) z m‖ -
            ∑ k ∈ p.support, p.coeff k * ((H x ^ k).trace).re)| ≤ (m : ℝ) * (ε / 3) := by
      calc |∫ x in (0 : ℝ)..1,
              (Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
                  (qpPotential α v x) z m‖ -
                ∑ k ∈ p.support, p.coeff k * ((H x ^ k).trace).re)|
          ≤ ∫ x in (0 : ℝ)..1,
              |Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
                  (qpPotential α v x) z m‖ -
                ∑ k ∈ p.support, p.coeff k * ((H x ^ k).trace).re| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, ((m : ℝ) * (ε / 3)) :=
            intervalIntegral.integral_mono_on zero_le_one
              ((hcont1.sub hcont2).abs.intervalIntegrable 0 1)
              (intervalIntegrable_const (μ := volume)) fun x _ ↦ hpt x
        _ = (m : ℝ) * (ε / 3) := by simp
    exact (div_le_div_of_nonneg_right hint_le hm_pos.le).trans_eq
      (mul_div_cancel_left₀ (ε / 3) hm_pos.ne')
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hB_tendsto (ε / 3) (by linarith)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := hAB_diff N
  have h2 : |B N - ∫ t : ℝ, p.eval t ∂(idsMeasure α v)| < ε / 3 := by
    simpa [Real.dist_eq] using hN₀ N hN
  have h3 := hIp_diff
  have htri : (∫ x in (0 : ℝ)..1,
        Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) z (N + 1)‖) / ((N + 1 : ℕ) : ℝ) -
        ∫ t : ℝ, f t ∂(idsMeasure α v) =
      ((∫ x in (0 : ℝ)..1,
        Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) z (N + 1)‖) / ((N + 1 : ℕ) : ℝ) - B N) +
      (B N - ∫ t : ℝ, p.eval t ∂(idsMeasure α v)) +
      (∫ t : ℝ, p.eval t ∂(idsMeasure α v) - ∫ t : ℝ, f t ∂(idsMeasure α v)) := by ring
  rw [htri]
  linarith [abs_add_le
    ((∫ x in (0 : ℝ)..1,
      Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
        (qpPotential α v x) z (N + 1)‖) / ((N + 1 : ℕ) : ℝ) - B N +
      (B N - ∫ t : ℝ, p.eval t ∂(idsMeasure α v)))
    (∫ t : ℝ, p.eval t ∂(idsMeasure α v) - ∫ t : ℝ, f t ∂(idsMeasure α v)),
    abs_add_le
      ((∫ x in (0 : ℝ)..1,
        Real.log ‖JacobiOperator.dirichletPolyP (1 : lp (fun _ : ℤ ↦ ℝ) ⊤)
          (qpPotential α v x) z (N + 1)‖) / ((N + 1 : ℕ) : ℝ) - B N)
      (B N - ∫ t : ℝ, p.eval t ∂(idsMeasure α v))]

end OffRealAxis

end Dynamics
