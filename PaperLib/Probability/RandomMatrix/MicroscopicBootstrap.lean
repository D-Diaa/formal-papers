/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.MicroscopicResolvent
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent

import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Microscopic All-Rows Vertical Resolvent Bootstrap

Under standard Lean axioms, vertical resolvent bootstrap from $\eta = 2$ down to microscopic
imaginary heights
$\eta \ge C_1 \delta^{-2} n^{-1} \max(1, \log n)$ for real symmetric sub-Gaussian random matrices
$A \sim \mathrm{Sym}_n(\mu)$ ($\mu \in \Gamma_B$):

1. Quantitative stability bounds for the standard semicircle Stieltjes transform on
   $|E| \le 21 / 20$, $0 < \eta \le 2$, and vertical Lipschitz comparison of diagonal resolvent
   entries.
2. Single-row Schur fluctuation tail bound `single_row_schur_step_tail` combining diagonal
   sub-Gaussianity and independent principal-minor Hanson--Wright concentration.
3. All-rows vertical bootstrap
   `HasSymmEntryLaw.measureReal_normalized_trace_resolvent_sub_semicircleReal_gt_le`.

## Main declarations

* `HasSymmEntryLaw.measureReal_normalized_trace_resolvent_sub_semicircleReal_gt_le`.
-/

public section
noncomputable section

open Complex MeasureTheory PaperLib.ProbabilityTheory TauCeti.Probability
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

section VerticalBootstrap

/-- Quantitative stability bounds for the standard semicircle Stieltjes transform on
$|E| \le 21/20$, $0 < \eta \le 2$, including the bulk lower bound $\mathrm{Im}\,m_{\mathrm{sc}} \ge
87/100$ on $|E| \le 19/20$, $\eta \le 1/100$. -/
theorem semicircleReal_zero_one_stability_bounds {E η : ℝ} (hE : |E| ≤ 21 / 20)
    (hη_pos : 0 < η) (hη_le : η ≤ 2) :
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    let m : ℂ := resolventTransform (semicircleReal 0 1) z
    let m_ : ℂ := semicircleUnstableRoot 0 1 z
    (1 / 5 : ℝ) ≤ m.im ∧ m.im ≤ 1 ∧ ‖m‖ < 1 ∧ 1 < ‖m⁻¹‖ ∧
      (8 / 5 : ℝ) ≤ ‖semicircleStabilityDenom 0 1 z‖ ∧
      m_.im < -(1 / 5 : ℝ) ∧
      (|E| ≤ 19 / 20 → η ≤ 1 / 100 → (87 / 100 : ℝ) ≤ m.im) := by
  intro z m m_
  have hz_im : z.im = η := by simp [z]
  have hz_pos : 0 < z.im := hz_im ▸ hη_pos
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos
  have hm_norm_lt : ‖m‖ < 1 := by
    set w := m
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hm_im_pos
    have hquad : w * w + z * w + 1 = 0 := by
      have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz_pos
      rw [semicircleResidual_def] at h
      simpa only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero]
        using h
    have hz_eq : z = -(w + w⁻¹) := mul_right_cancel₀ hw_ne <| calc
      z * w = -(w * w + 1) := by linear_combination hquad
      _ = -(w * w + w⁻¹ * w) := by rw [inv_mul_cancel₀ hw_ne]
      _ = -(w + w⁻¹) * w := by ring
    have him : z.im = w.im * ((Complex.normSq w)⁻¹ - 1) := by
      have h1 := congr_arg Complex.im hz_eq
      simp only [Complex.neg_im, Complex.add_im, Complex.inv_im] at h1; rw [h1]; ring
    have hnsq_lt : Complex.normSq w < 1 :=
      (one_lt_inv₀ (Complex.normSq_pos.mpr hw_ne)).mp (by nlinarith)
    rw [Complex.normSq_eq_norm_sq] at hnsq_lt; nlinarith [norm_nonneg w]
  have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm_im_pos
  have hm_im_le : m.im ≤ 1 := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hm_norm_lt.le
  have hm_inv_gt : 1 < ‖m⁻¹‖ := by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hm_ne)).mpr hm_norm_lt
  set D : ℂ := semicircleStabilityDenom 0 1 z
  have hD_im : D.im = 2 * m.im + η := by
    dsimp only [D]; rw [semicircleStabilityDenom_def]; simp [m, hz_im]
  have hD_re_sq : D.re ^ 2 - D.im ^ 2 = E ^ 2 - η ^ 2 - 4 := by
    have hre := congrArg Complex.re (semicircleStabilityDenom_sq (a := 0) (v := 1) hz_pos)
    simp [sq, Complex.mul_re, z] at hre; linarith
  have hE2 : E ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := (sq_abs E) ▸ pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hD_im_ge : (8 / 5 : ℝ) ≤ D.im := by nlinarith [sq_nonneg D.re, sq_nonneg η]
  have hD_norm_ge : (8 / 5 : ℝ) ≤ ‖D‖ :=
    hD_im_ge.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hm_im_ge : (1 / 5 : ℝ) ≤ m.im := by
    have h1 : D.im ^ 2 = 4 * m.im ^ 2 + 4 * m.im * η + η ^ 2 := by rw [hD_im]; ring
    nlinarith [sq_nonneg D.re]
  have hm_neg_im : m_.im < -(1 / 5 : ℝ) := by
    have hm_eq : m_ = m⁻¹ := by dsimp only [m_, m]; simp [semicircleUnstableRoot_def]
    rw [hm_eq, Complex.inv_im, neg_div]
    have hnsq_lt1 : Complex.normSq m < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg m]
    linarith [(lt_div_iff₀ (Complex.normSq_pos.mpr hm_ne)).mpr (by nlinarith :
      m.im * Complex.normSq m < m.im)]
  refine ⟨hm_im_ge, hm_im_le, hm_norm_lt, hm_inv_gt, hD_norm_ge, hm_neg_im, fun hE_in hη_in ↦ ?_⟩
  have hE_in2 : E ^ 2 ≤ (19 / 20 : ℝ) ^ 2 := (sq_abs E) ▸ pow_le_pow_left₀ (abs_nonneg _) hE_in 2
  have hD_in_ge : (7 / 4 : ℝ) ≤ D.im := by nlinarith [sq_nonneg D.re, sq_nonneg η]
  linarith

private lemma im_inv_sub_smul_one_apply_self_le_mul {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (E : ℝ) {η η' : ℝ}
    (hη : 0 < η) (hle : η ≤ η') (i : Fin d) :
    ((M - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ i i).im ≤
      (η' / η) * ((M - ((E : ℂ) + (η' : ℂ) * Complex.I) • 1)⁻¹ i i).im := by
  have hη' : 0 < η' := hη.trans_le hle
  let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  let w : ℂ := (E : ℂ) + (η' : ℂ) * Complex.I
  have hz_not : z ∉ spectrum ℂ M := hM.notMem_spectrum_of_im_ne_zero (by simp [z, hη.ne'])
  have hw_not : w ∉ spectrum ℂ M := hM.notMem_spectrum_of_im_ne_zero (by simp [w, hη'.ne'])
  let U : Matrix (Fin d) (Fin d) ℂ := hM.eigenvectorUnitary
  have hexp (y : ℝ) (hy : 0 < y) (hy_not : ((E : ℂ) + (y : ℂ) * Complex.I) ∉ spectrum ℂ M) :
      ((M - ((E : ℂ) + (y : ℂ) * Complex.I) • 1)⁻¹ i i).im =
        ∑ k : Fin d, ‖U i k‖ ^ 2 * (y / ((hM.eigenvalues k - E) ^ 2 + y ^ 2)) := by
    rw [hM.inv_sub_smul_one_apply hy_not i i, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm :
        U i k * ((hM.eigenvalues k : ℂ) - ((E : ℂ) + (y : ℂ) * Complex.I))⁻¹ * star (U i k) =
          ((‖U i k‖ ^ 2 : ℝ) : ℂ) *
            ((hM.eigenvalues k : ℂ) - ((E : ℂ) + (y : ℂ) * Complex.I))⁻¹ := by
      rw [mul_right_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    change (U i k * ((hM.eigenvalues k : ℂ) - ((E : ℂ) + (y : ℂ) * Complex.I))⁻¹ *
        star (U i k)).im = _
    rw [hterm, Complex.im_ofReal_mul]; congr 1
    have hres := Complex.im_resolvent_real ((E : ℂ) + (y : ℂ) * Complex.I) (hM.eigenvalues k)
    simpa [resolvent, Ring.inverse_eq_inv'] using hres
  rw [hexp η hη hz_not, hexp η' hη' hw_not, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hd1 : 0 < (hM.eigenvalues k - E) ^ 2 + η ^ 2 := by positivity
  have hd2 : 0 < (hM.eigenvalues k - E) ^ 2 + η' ^ 2 := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ hd1 (mul_pos hη hd2)]
  nlinarith [sq_nonneg (hM.eigenvalues k - E), mul_self_le_mul_self hη.le hle]

private lemma norm_inv_sub_smul_one_apply_self_sub_le {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (E : ℝ) {η η' : ℝ}
    (hη : 0 < η) (hle : η ≤ η') (i : Fin d) :
    ‖(M - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ i i -
        (M - ((E : ℂ) + (η' : ℂ) * Complex.I) • 1)⁻¹ i i‖ ≤
      ((η' - η) / η) * ((M - ((E : ℂ) + (η' : ℂ) * Complex.I) • 1)⁻¹ i i).im := by
  have hη' : 0 < η' := hη.trans_le hle
  let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  let w : ℂ := (E : ℂ) + (η' : ℂ) * Complex.I
  let Rz := (M - z • 1)⁻¹
  let Rw := (M - w • 1)⁻¹
  have hres := hM.inv_sub_smul_one_sub_inv_sub_smul_one_eq (z := z) (w := w)
    (by simp [z, hη.ne']) (by simp [w, hη'.ne'])
  have hentry : Rz i i - Rw i i = (z - w) * ∑ j : Fin d, Rz i j * Rw j i := by
    have h := congrFun (congrFun hres i) i
    simpa [Rz, Rw, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] using h
  have hzw : ‖z - w‖ = η' - η := by
    rw [show z - w = ((η - η' : ℝ) : ℂ) * Complex.I by dsimp [z, w]; push_cast; ring,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hsum_row : ∑ j : Fin d, ‖Rz i j‖ ^ 2 = (Rz i i).im / η := by
    have hw1 := hM.sum_norm_inv_sub_smul_one_apply_sq (z := z) (by simp [z, hη.ne']) i
    simpa [Rz, z] using hw1
  have hsum_col : ∑ j : Fin d, ‖Rw j i‖ ^ 2 = (Rw i i).im / η' := by
    have hconj : Rwᴴ = (M - star w • 1)⁻¹ := hM.conjTranspose_inv_sub_smul_one w
    have hwc_im : (star w).im = -η' := by simp [w]
    have hw2 := hM.sum_norm_inv_sub_smul_one_apply_sq (z := star w)
      (by rw [RCLike.im_eq_complex_im, hwc_im]; exact neg_ne_zero.mpr hη'.ne') i
    have hsq_eq : ∑ j : Fin d, ‖Rw j i‖ ^ 2 = ∑ j : Fin d, ‖(M - star w • 1)⁻¹ i j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hconj, Matrix.conjTranspose_apply, norm_star]
    have him_eq : ((M - star w • 1)⁻¹ i i).im = -(Rw i i).im := by
      rw [← hconj, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im]
    simp only [RCLike.im_eq_complex_im] at hw2
    rw [hsq_eq, hw2, hwc_im, him_eq, neg_div_neg_eq]
  have hcs : ‖∑ j : Fin d, Rz i j * Rw j i‖ ^ 2 ≤ ((Rz i i).im / η) * ((Rw i i).im / η') := by
    have h1 : ‖∑ j : Fin d, Rz i j * Rw j i‖ ≤ ∑ j : Fin d, ‖Rz i j‖ * ‖Rw j i‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    have h2 : (∑ j : Fin d, ‖Rz i j‖ * ‖Rw j i‖) ^ 2 ≤
        (∑ j : Fin d, ‖Rz i j‖ ^ 2) * ∑ j : Fin d, ‖Rw j i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖Rz i j‖) (fun j ↦ ‖Rw j i‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans_eq (by rw [hsum_row, hsum_col]))
  have hRw_nn : 0 ≤ (Rw i i).im :=
    (hM.im_inv_sub_smul_one_apply_self_pos (z := w) (by simp [w, hη']) i).le
  have hprod_le : ((Rz i i).im / η) * ((Rw i i).im / η') ≤ ((Rw i i).im / η) ^ 2 := by
    have hmono := im_inv_sub_smul_one_apply_self_le_mul hM E hη hle i
    have hRz_nn : 0 ≤ (Rz i i).im :=
      (hM.im_inv_sub_smul_one_apply_self_pos (z := z) (by simp [z, hη]) i).le
    calc ((Rz i i).im / η) * ((Rw i i).im / η')
        ≤ (((η' / η) * (Rw i i).im) / η) * ((Rw i i).im / η') := by gcongr
      _ = ((Rw i i).im / η) ^ 2 := by field_simp [hη.ne', hη'.ne']
  have hsum_le : ‖∑ j : Fin d, Rz i j * Rw j i‖ ≤ (Rw i i).im / η := by
    have hsq := hcs.trans hprod_le
    nlinarith [norm_nonneg (∑ j : Fin d, Rz i j * Rw j i), div_nonneg hRw_nn hη.le]
  calc ‖Rz i i - Rw i i‖ = ‖z - w‖ * ‖∑ j : Fin d, Rz i j * Rw j i‖ := by rw [hentry, norm_mul]
    _ ≤ (η' - η) * ((Rw i i).im / η) := by rw [hzw]; gcongr
    _ = ((η' - η) / η) * (Rw i i).im := by ring

private lemma isHermitian_map_ofReal {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) :
    (B.map Complex.ofReal).IsHermitian := by
  ext a b; simp [Matrix.conjTranspose_apply, hB.apply a b]

private lemma measurable_matrix_entry {d : ℕ} {α : Type*} [MeasurableSpace α] (a b : Fin d) :
    Measurable (fun M : Matrix (Fin d) (Fin d) α ↦ M a b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

private lemma measurable_inv_matrix_complex {d : ℕ} :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹) := by
  have hdet : Measurable (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.det) :=
    continuous_id.matrix_det.measurable
  have hadj : Measurable (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  rw [show (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact (measurable_inv.comp hdet).smul hadj

private lemma single_row_schur_step_tail {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {A : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B)
    (E : ℝ) {η η' δ : ℝ} (hη : 0 < η) (hη_le : η ≤ 2) (hη_ratio : η' ≤ (5 / 4 : ℝ) * η)
    (hη_ge : η ≤ η') (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hnη_ge : 4 / δ ≤ ((d + 1 : ℕ) : ℝ) * η) (i : Fin (d + 1)) :
    let H : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun ω ↦ (Real.sqrt (d + 1))⁻¹ • A ω
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    let w : ℂ := (E : ℂ) + (η' : ℂ) * Complex.I
    P.real {ω | (((((d + 1 : ℕ) : ℂ)⁻¹) *
        ((((H ω).map Complex.ofReal) - w • 1)⁻¹).trace).im ≤ 5 / 4) ∧
        δ < ‖((H ω).map Complex.ofReal).schurFluctuation 1 z i‖} ≤
      6 * Real.exp (-((4 * 16416 * (32 * B ^ 2) ^ 2)⁻¹) * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η) := by
  intro H z w
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  let n : ℕ := d + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  set c_row : ℝ := (4 * 16416 * (32 * B ^ 2) ^ 2)⁻¹
  have hc_diag : c_row * δ ^ 2 * (n : ℝ) * η ≤ (δ * Real.sqrt n / 4) ^ 2 / (2 * (32 * B ^ 2)) := by
    rw [show (δ * Real.sqrt n / 4) ^ 2 / (2 * (32 * B ^ 2)) =
        δ ^ 2 * (n : ℝ) / (1024 * B ^ 2) by
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring]
    calc c_row * δ ^ 2 * (n : ℝ) * η
        ≤ c_row * δ ^ 2 * (n : ℝ) * 2 := by gcongr
      _ = δ ^ 2 * (n : ℝ) / (2 * 16416 * (32 * B ^ 2) ^ 2) := by dsimp only [c_row]; ring
      _ ≤ δ ^ 2 * (n : ℝ) / (1024 * B ^ 2) := by
          have h2 : 1024 * B ^ 2 ≤ 2 * 16416 * (32 * B ^ 2) ^ 2 := by nlinarith [hB2_ge]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
  have hdiag_tail : P.real {ω | δ / 4 < |H ω i i|} ≤
      2 * Real.exp (-(c_row * δ ^ 2 * (n : ℝ) * η)) := by
    set K : ℝ≥0 := ⟨32 * B ^ 2, by positivity⟩
    have hAii_subg : HasSubgaussianMGF (fun ω ↦ A ω i i) K P :=
      ((HasLaw.isSubgaussianUnitVar_iff (hA.hasLaw i i)).mpr hμ).hasSubgaussianMGF
    have hsub_diag : {ω | δ / 4 < |H ω i i|} ⊆
        {ω | δ * Real.sqrt n / 4 ≤ A ω i i} ∪ {ω | δ * Real.sqrt n / 4 ≤ -(A ω i i)} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      have hHii : H ω i i = (Real.sqrt n)⁻¹ * A ω i i := by simp [H, n]
      rw [hHii, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hω
      exact le_abs.mp (by linarith [(lt_inv_mul_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hω])
    refine (measureReal_mono hsub_diag (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans ?_)
    have hpos_t := hAii_subg.measure_ge_le (ε := δ * Real.sqrt n / 4) (by positivity)
    have hneg_t : P.real {ω | δ * Real.sqrt n / 4 ≤ -(A ω i i)} ≤
        Real.exp (-(δ * Real.sqrt n / 4) ^ 2 / (2 * (K : ℝ))) :=
      hAii_subg.neg.measure_ge_le (ε := δ * Real.sqrt n / 4) (by positivity)
    have hexp_le : Real.exp (-(δ * Real.sqrt n / 4) ^ 2 / (2 * (K : ℝ))) ≤
        Real.exp (-(c_row * δ ^ 2 * (n : ℝ) * η)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show (K : ℝ) = 32 * B ^ 2 from rfl]
      linarith [hc_diag, show -(δ * Real.sqrt n / 4) ^ 2 / (2 * (32 * B ^ 2)) =
        -((δ * Real.sqrt n / 4) ^ 2 / (2 * (32 * B ^ 2))) by ring]
    linarith
  let Y : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ (A ω).submatrix i.succAbove i.succAbove
  let Z : Ω → Fin d → ℝ := fun ω j ↦ A ω (i.succAbove j) i
  obtain ⟨hY_law, hZ_law, hind⟩ := hA.submatrix_principal i
  let minorB : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ (Real.sqrt n)⁻¹ • y - E • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hminorB_meas : Measurable minorB :=
    (measurable_id.const_smul (Real.sqrt n)⁻¹).sub measurable_const
  let E₁ : Set (Matrix (Fin d) (Fin d) ℝ) :=
    {y | y.IsSymm ∧ ((n : ℝ)⁻¹) * ((((minorB y).map Complex.ofReal -
      (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹).trace).im ≤ 4}
  have hE₁_meas : MeasurableSet E₁ := by
    have hsym : MeasurableSet {y : Matrix (Fin d) (Fin d) ℝ | y.IsSymm} := by
      rw [show {y : Matrix (Fin d) (Fin d) ℝ | y.IsSymm} = ⋂ a : Fin d, ⋂ b : Fin d,
          {y : Matrix (Fin d) (Fin d) ℝ | y a b = y b a} from by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h a b ↦ (h.apply a b).symm, fun h ↦ by ext a b; exact (h a b).symm⟩]
      exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
        measurableSet_eq_fun (measurable_matrix_entry a b) (measurable_matrix_entry b a)
    have hmap : Measurable (fun y : Matrix (Fin d) (Fin d) ℝ ↦
        ((minorB y).map Complex.ofReal -
          (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹) :=
      measurable_inv_matrix_complex.comp ((measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr
        fun b ↦ Complex.continuous_ofReal.measurable.comp
          ((measurable_matrix_entry a b).comp hminorB_meas)).sub measurable_const)
    have htr : Measurable (fun y : Matrix (Fin d) (Fin d) ℝ ↦
        ((n : ℝ)⁻¹) * ((((minorB y).map Complex.ofReal -
          (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹).trace).im) :=
      measurable_const.mul (Complex.continuous_im.measurable.comp
        (Finset.measurable_sum Finset.univ fun a _ ↦ (measurable_matrix_entry a a).comp hmap))
    exact hsym.inter (measurableSet_le htr measurable_const)
  let quadDiff : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) → ℂ := fun p ↦
    star (fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * p.2 j : ℝ) : ℂ)) ⬝ᵥ
      ((((minorB p.1).map Complex.ofReal -
        (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹) *ᵥ
          fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * p.2 j : ℝ) : ℂ)) -
      ((n : ℂ)⁻¹) * (((minorB p.1).map Complex.ofReal -
        (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹).trace
  have hquad_meas : Measurable quadDiff := by
    have hinv : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
        ((minorB p.1).map Complex.ofReal -
          (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹) :=
      measurable_inv_matrix_complex.comp ((measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr
        fun b ↦ Complex.continuous_ofReal.measurable.comp
          (((measurable_matrix_entry a b).comp hminorB_meas).comp measurable_fst)).sub
        measurable_const)
    have hv : ∀ j : Fin d, Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
        (((Real.sqrt n)⁻¹ * p.2 j : ℝ) : ℂ)) := fun j ↦
      Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))
    have hdot : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
        star (fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * p.2 j : ℝ) : ℂ)) ⬝ᵥ
          ((((minorB p.1).map Complex.ofReal -
            (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹) *ᵥ
              fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * p.2 j : ℝ) : ℂ))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      exact Finset.measurable_sum Finset.univ fun a _ ↦
        (continuous_star.measurable.comp (hv a)).mul
          (Finset.measurable_sum Finset.univ fun b _ ↦
            ((measurable_matrix_entry a b).comp hinv).mul (hv b))
    have htr : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
        ((n : ℂ)⁻¹) * (((minorB p.1).map Complex.ofReal -
          (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹).trace) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun a _ ↦
        (measurable_matrix_entry a a).comp hinv)
    exact hdot.sub htr
  let E₂ : Set (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) := {p | δ / 2 < ‖quadDiff p‖}
  have hfiber : ∀ y ∈ E₁, P.real {ω | (y, Z ω) ∈ E₂} ≤
      4 * Real.exp (-(c_row * δ ^ 2 * (n : ℝ) * η)) := by
    intro y hy
    have hy_symm : (minorB y).IsSymm := by
      ext a b; simp [minorB, hy.1.apply a b, Matrix.one_apply, eq_comm]
    refine (HasColEntryLaw.measureReal_schurQuad_sub_minorTrace_gt_le (n := n) (by omega)
      hZ_law hμ hy_symm hη (by positivity) (by linarith) hy.2).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    exact (show -((δ / 2) ^ 2 / (16416 * (32 * B ^ 2) ^ 2)) * ((n : ℝ) * η) =
      -(c_row * δ ^ 2 * (n : ℝ) * η) by dsimp only [c_row]; ring).le
  have hquad_tail : P.real {ω | Y ω ∈ E₁ ∧ (Y ω, Z ω) ∈ E₂} ≤
      4 * Real.exp (-(c_row * δ ^ 2 * (n : ℝ) * η)) :=
    hind.measureReal_inter_le hY_law.measurable hZ_law.measurable hE₁_meas
      (measurableSet_lt measurable_const hquad_meas.norm) (by positivity) hfiber
  have hsub_all :
      {ω | (((((n : ℂ)⁻¹) * ((((H ω).map Complex.ofReal) - w • 1)⁻¹).trace).im ≤ 5 / 4) ∧
          δ < ‖((H ω).map Complex.ofReal).schurFluctuation 1 z i‖)} ⊆
        {ω | δ / 4 < |H ω i i|} ∪ {ω | Y ω ∈ E₁ ∧ (Y ω, Z ω) ∈ E₂} := by
    intro ω ⟨him_w, hfluct⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hfluct ⊢
    have hH_symm : (H ω).IsSymm := by ext a b; simp [H, (hA.isSymm ω).apply a b]
    have hH_herm : ((H ω).map Complex.ofReal).IsHermitian := isHermitian_map_ofReal hH_symm
    have htr_im_z : (((n : ℂ)⁻¹) * ((((H ω).map Complex.ofReal) - z • 1)⁻¹).trace).im ≤ 2 := by
      have hsum_le : ∑ j : Fin n, ((((H ω).map Complex.ofReal) - z • 1)⁻¹ j j).im ≤
          (η' / η) * ∑ j : Fin n, ((((H ω).map Complex.ofReal) - w • 1)⁻¹ j j).im := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦
          im_inv_sub_smul_one_apply_self_le_mul hH_herm E hη hη_ge j
      have hcoe : ∀ c : ℂ, (((n : ℂ)⁻¹) * c).im = (n : ℝ)⁻¹ * c.im := fun c ↦ by
        rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
      rw [hcoe] at him_w ⊢
      have htr_z : ((((H ω).map Complex.ofReal) - z • 1)⁻¹).trace.im =
          ∑ j : Fin n, ((((H ω).map Complex.ofReal) - z • 1)⁻¹ j j).im := by
        simp only [Matrix.trace, Matrix.diag, Complex.im_sum]; rfl
      have htr_w : ((((H ω).map Complex.ofReal) - w • 1)⁻¹).trace.im =
          ∑ j : Fin n, ((((H ω).map Complex.ofReal) - w • 1)⁻¹ j j).im := by
        simp only [Matrix.trace, Matrix.diag, Complex.im_sum]; rfl
      rw [htr_z]; rw [htr_w] at him_w
      have hw_nn : 0 ≤ ∑ j : Fin n, ((((H ω).map Complex.ofReal) - w • 1)⁻¹ j j).im :=
        Finset.sum_nonneg fun j _ ↦ (hH_herm.im_inv_sub_smul_one_apply_self_pos
          (z := w) (by simp [w, hη.trans_le hη_ge]) j).le
      calc (n : ℝ)⁻¹ * ∑ j : Fin n, ((((H ω).map Complex.ofReal) - z • 1)⁻¹ j j).im
          ≤ (n : ℝ)⁻¹ * ((η' / η) * ∑ j : Fin n, ((((H ω).map Complex.ofReal) - w • 1)⁻¹ j j).im)
            := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        _ = (η' / η) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ((((H ω).map Complex.ofReal) - w • 1)⁻¹ j j).im)
            := by ring
        _ ≤ (5 / 4) * (5 / 4) := mul_le_mul ((div_le_iff₀ hη).mpr hη_ratio) him_w
            (mul_nonneg (inv_nonneg.mpr hn_pos.le) hw_nn) (by norm_num)
        _ ≤ 2 := by norm_num
    have hminor_sub := hH_herm.norm_normalized_minor_trace_sub_le (z := z) (by simp [z, hη]) i
    rw [Fintype.card_fin] at hminor_sub
    have hs := submatrix_succAbove_resolvent_eq ((H ω).map Complex.ofReal) hH_herm
      (z := z) (by simp [z, hη]) i
    have hminor_sub_le : ‖((n : ℂ)⁻¹) *
        ((((H ω).map Complex.ofReal).submatrix i.succAbove i.succAbove - z • 1)⁻¹).trace -
        ((n : ℂ)⁻¹) * ((((H ω).map Complex.ofReal) - z • 1)⁻¹).trace‖ ≤
        ((n : ℝ) * η)⁻¹ := by
      dsimp only [n] at *; rw [hs.1]; simpa [z] using hminor_sub
    have hminor_eq : ((H ω).map Complex.ofReal).submatrix i.succAbove i.succAbove - z • 1 =
        (minorB (Y ω)).map Complex.ofReal - (((η : ℂ) * Complex.I) • 1) := by
      ext a b; by_cases hab : a = b <;> simp [minorB, Y, H, n, z, hab]; ring
    have hY_mem : Y ω ∈ E₁ := by
      refine ⟨hY_law.isSymm ω, ?_⟩
      rw [← hminor_eq]
      have him_diff : (((n : ℂ)⁻¹) * ((((H ω).map Complex.ofReal).submatrix i.succAbove
          i.succAbove - z • 1)⁻¹).trace).im -
          (((n : ℂ)⁻¹) * ((((H ω).map Complex.ofReal) - z • 1)⁻¹).trace).im ≤
          ‖((n : ℂ)⁻¹) * ((((H ω).map Complex.ofReal).submatrix i.succAbove i.succAbove -
              z • 1)⁻¹).trace -
            ((n : ℂ)⁻¹) * ((((H ω).map Complex.ofReal) - z • 1)⁻¹).trace‖ := by
        rw [← Complex.sub_im]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have h4 : 4 ≤ (n : ℝ) * η * δ := (div_le_iff₀ hδ_pos).mp hnη_ge
      have h1 : ((n : ℝ) * η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have hcoe : (((n : ℂ)⁻¹) * ((((H ω).map Complex.ofReal).submatrix i.succAbove i.succAbove -
          z • 1)⁻¹).trace).im = ((n : ℝ)⁻¹) * ((((H ω).map Complex.ofReal).submatrix i.succAbove
            i.succAbove - z • 1)⁻¹).trace.im := by
        rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
      rw [← hcoe]; linarith
    have hschur_eq : ((H ω).map Complex.ofReal).schurFluctuation 1 z i =
        ((H ω i i : ℝ) : ℂ) - (quadDiff (Y ω, Z ω) +
          (((n : ℂ)⁻¹) * ((((H ω).map Complex.ofReal).submatrix i.succAbove i.succAbove -
            z • 1)⁻¹).trace - ((n : ℂ)⁻¹) * ((((H ω).map Complex.ofReal) - z • 1)⁻¹).trace)) := by
      rw [Matrix.schurFluctuation_def, Fintype.card_fin]
      have hcol_eq : (fun j : Fin d ↦ ((H ω).map Complex.ofReal) (i.succAbove j) i) =
          fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * Z ω j : ℝ) : ℂ) := by
        ext j; simp [H, Z, n]
      have hq_eq : quadDiff (Y ω, Z ω) =
          star (fun a : {a // a ≠ i} ↦ ((H ω).map Complex.ofReal) a.1 i) ⬝ᵥ
            ((((((H ω).map Complex.ofReal).submatrix (↑) (↑) :
              Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
              fun a : {a // a ≠ i} ↦ ((H ω).map Complex.ofReal) a.1 i) -
            ((n : ℂ)⁻¹) * ((((H ω).map Complex.ofReal).submatrix i.succAbove i.succAbove -
              z • 1)⁻¹).trace := by
        dsimp only [quadDiff]; rw [← hminor_eq, ← hcol_eq, hs.2]
      rw [hq_eq, Matrix.map_apply]; dsimp only [n]; push_cast; ring
    have htri : ‖((H ω).map Complex.ofReal).schurFluctuation 1 z i‖ ≤
        |H ω i i| + ‖quadDiff (Y ω, Z ω)‖ + ((n : ℝ) * η)⁻¹ := by
      rw [hschur_eq]
      calc ‖((H ω i i : ℝ) : ℂ) - _‖
          ≤ ‖((H ω i i : ℝ) : ℂ)‖ + ‖quadDiff (Y ω, Z ω) + _‖ := norm_sub_le _ _
        _ ≤ |H ω i i| + (‖quadDiff (Y ω, Z ω)‖ + ‖((n : ℂ)⁻¹) * _ - _‖) := by
            gcongr; · simp [Real.norm_eq_abs]
            · exact norm_add_le _ _
        _ ≤ |H ω i i| + ‖quadDiff (Y ω, Z ω)‖ + ((n : ℝ) * η)⁻¹ := by linarith
    have hnη_inv : ((n : ℝ) * η)⁻¹ ≤ δ / 4 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      simpa [n, inv_div] using hnη_ge
    by_cases hdiag : δ / 4 < |H ω i i|
    · exact Or.inl hdiag
    · refine Or.inr ⟨hY_mem, ?_⟩
      change δ / 2 < ‖quadDiff (Y ω, Z ω)‖
      linarith [not_lt.mp hdiag]
  refine (measureReal_mono hsub_all (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hdiag_tail hquad_tail).trans_eq ?_))
  rw [← add_mul, show (2 : ℝ) + 4 = 6 by norm_num]
  congr 2; dsimp only [c_row, n]; ring

private lemma vertical_bootstrap_init {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {E δ' : ℝ}
    (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ 1 / 100)
    (hfl : ∀ i : Fin n, ‖(M.map Complex.ofReal).schurFluctuation 1
      ((E : ℂ) + (2 : ℂ) * Complex.I) i‖ ≤ δ') :
    let H := M.map Complex.ofReal
    let w : ℂ := (E : ℂ) + (2 : ℂ) * Complex.I
    let sM : ℂ := ((n : ℂ)⁻¹) * ((H - w • 1)⁻¹).trace
    ‖sM - resolventTransform (semicircleReal 0 1) w‖ ≤ 2 * δ' ∧
      ‖sM - resolventTransform (semicircleReal 0 1) w‖ ≤ 1 / 8 ∧
      sM.im ≤ 5 / 4 ∧ ∀ i : Fin n, ‖(H - w • 1)⁻¹ i i‖ ≤ 4 / 3 := by
  intro H w sM
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH : H.IsHermitian := isHermitian_map_ofReal hM
  have hw_im : w.im = 2 := by simp [w]
  have hop : ‖(H - w • 1)⁻¹‖ ≤ 1 / 2 := by
    simpa [hw_im] using hH.l2_opNorm_inv_sub_smul_one_le (z := w) (by simp [hw_im])
  have hR_le (i : Fin n) : ‖(H - w • 1)⁻¹ i i‖ ≤ 4 / 3 :=
    ((Matrix.norm_apply_le_l2_opNorm _ i i).trans hop).trans (by norm_num)
  have hsM_im_nn : 0 ≤ sM.im := by
    have hcoe : sM.im = (n : ℝ)⁻¹ * ∑ i : Fin n, ((H - w • 1)⁻¹ i i).im := by
      dsimp only [sM]
      rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
      simp [Matrix.trace, Matrix.diag]
    rw [hcoe]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦
      (hH.im_inv_sub_smul_one_apply_self_pos (z := w) (by simp [hw_im]) i).le)
  have hsM_im_le : sM.im ≤ 5 / 4 := by
    have hnorm_sM : ‖sM‖ ≤ 1 / 2 := by
      dsimp only [sM]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      have htr : ‖((H - w • 1)⁻¹).trace‖ ≤ ∑ i : Fin n, ‖(H - w • 1)⁻¹ i i‖ := norm_sum_le _ _
      have hsum : ∑ i : Fin n, ‖(H - w • 1)⁻¹ i i‖ ≤ (n : ℝ) * (1 / 2) := by
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          (Matrix.norm_apply_le_l2_opNorm _ i i).trans hop
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc (n : ℝ)⁻¹ * ‖((H - w • 1)⁻¹).trace‖
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(H - w • 1)⁻¹ i i‖ := by gcongr
        _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (1 / 2)) := by gcongr
        _ = 1 / 2 := by field_simp [hn_pos.ne']
    exact ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnorm_sM)).trans (by norm_num)
  have hres : ‖semicircleResidual 0 1 w sM‖ ≤ δ' / 2 := by
    have h0 := hH.norm_semicircleResidual_normalized_trace_le 1 (z := w) (by simp [hw_im])
    rw [Fintype.card_fin, hw_im] at h0
    have hsum : ∑ i : Fin n, ‖H.schurFluctuation 1 w i‖ ≤ (n : ℝ) * δ' := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hfl i
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc ‖semicircleResidual 0 1 w sM‖ ≤ ((n : ℝ) * 2)⁻¹ * ∑ i : Fin n, ‖H.schurFluctuation 1 w i‖
          := h0
      _ ≤ ((n : ℝ) * 2)⁻¹ * ((n : ℝ) * δ') := by gcongr
      _ = δ' / 2 := by field_simp [hn_pos.ne']
  have hstab := (norm_sub_resolventTransform_semicircleReal_le_div_im (a := 0) (v := 1)
    (by simp [hw_im]) hsM_im_nn).trans (div_le_div_of_nonneg_right hres (by simp [hw_im]))
  rw [hw_im] at hstab
  exact ⟨hstab.trans (by linarith), hstab.trans (by linarith), hsM_im_le, hR_le⟩

private lemma vertical_bootstrap_step {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {E η η' δ' : ℝ}
    (hE : |E| ≤ 21 / 20) (hη : 0 < η) (hη' : η' ≤ 2) (hle : η ≤ η')
    (hstep : η' - η ≤ η / 80) (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ 1 / 100)
    (hw_m : ‖((n : ℂ)⁻¹) *
        ((M.map Complex.ofReal - ((E : ℂ) + (η' : ℂ) * Complex.I) • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η' : ℂ) * Complex.I)‖ ≤ 1 / 8)
    (hw_R : ∀ i : Fin n,
      ‖(M.map Complex.ofReal - ((E : ℂ) + (η' : ℂ) * Complex.I) • 1)⁻¹ i i‖ ≤ 4 / 3)
    (hfl : ∀ i : Fin n, ‖(M.map Complex.ofReal).schurFluctuation 1
      ((E : ℂ) + (η : ℂ) * Complex.I) i‖ ≤ δ') :
    let H := M.map Complex.ofReal
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    let sM : ℂ := ((n : ℂ)⁻¹) * ((H - z • 1)⁻¹).trace
    ‖sM - resolventTransform (semicircleReal 0 1) z‖ ≤ 2 * δ' ∧
      ‖sM - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 8 ∧
      sM.im ≤ 5 / 4 ∧ ∀ i : Fin n, ‖(H - z • 1)⁻¹ i i‖ ≤ 4 / 3 := by
  intro H z sM
  let w : ℂ := (E : ℂ) + (η' : ℂ) * Complex.I
  let sMw : ℂ := ((n : ℂ)⁻¹) * ((H - w • 1)⁻¹).trace
  let mz : ℂ := resolventTransform (semicircleReal 0 1) z
  let mw : ℂ := resolventTransform (semicircleReal 0 1) w
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hH : H.IsHermitian := isHermitian_map_ofReal hM
  have hstab_z := semicircleReal_zero_one_stability_bounds hE hη (hle.trans hη')
  have hstab_w := semicircleReal_zero_one_stability_bounds hE (hη.trans_le hle) hη'
  have hRz_diff (i : Fin n) : ‖(H - z • 1)⁻¹ i i - (H - w • 1)⁻¹ i i‖ ≤ 1 / 60 := by
    have h1 := norm_inv_sub_smul_one_apply_self_sub_le hH E hη hle i
    have him_le : ((H - w • 1)⁻¹ i i).im ≤ 4 / 3 :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hw_R i)
    have him_nn : 0 ≤ ((H - w • 1)⁻¹ i i).im :=
      (hH.im_inv_sub_smul_one_apply_self_pos (z := w) (by simp [w, hη.trans_le hle]) i).le
    have hrat : (η' - η) / η ≤ 1 / 80 := (div_le_iff₀ hη).mpr (by linarith)
    exact h1.trans ((mul_le_mul hrat him_le him_nn (by norm_num)).trans (by norm_num))
  have hsM_diff : ‖sM - sMw‖ ≤ 1 / 60 := by
    have hEq : sM - sMw = ((n : ℂ)⁻¹) * ∑ i : Fin n, ((H - z • 1)⁻¹ i i - (H - w • 1)⁻¹ i i) := by
      dsimp only [sM, sMw, Matrix.trace, Matrix.diag]
      rw [← mul_sub, Finset.sum_sub_distrib]
    rw [hEq, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ i : Fin n, ((H - z • 1)⁻¹ i i - (H - w • 1)⁻¹ i i)‖ ≤ (n : ℝ) * (1 / 60) :=
      (norm_sum_le _ _).trans (by
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hRz_diff i)
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, _‖ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (1 / 60)) := by gcongr
      _ = 1 / 60 := by field_simp [hn_pos.ne']
  have hm_diff : ‖mw - mz‖ ≤ 1 / 16 := by
    have hres : semicircleResidual 0 1 z mw = (z - w) * mw := by
      have hw := semicircleResidual_at_resolventTransform (a := 0) (v := 1)
        (z := w) (by simp [w, hη.trans_le hle])
      rw [semicircleResidual_def] at hw ⊢
      linear_combination hw
    rw [semicircleResidual_eq_mul_sub_unstableRoot zero_lt_one (z := z) (by simp [z, hη])] at hres
    have hres' : (mw - mz) * (mw - semicircleUnstableRoot 0 1 z) = (z - w) * mw := by
      simpa [mz] using hres
    have hden_im : (2 / 5 : ℝ) ≤ (mw - semicircleUnstableRoot 0 1 z).im := by
      rw [Complex.sub_im]; linarith [hstab_w.1, hstab_z.2.2.2.2.2.1]
    have hden_norm : (2 / 5 : ℝ) ≤ ‖mw - semicircleUnstableRoot 0 1 z‖ :=
      hden_im.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hzw : ‖z - w‖ = η' - η := by
      rw [show z - w = ((η - η' : ℝ) : ℂ) * Complex.I by dsimp [z, w]; push_cast; ring,
        norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hprod : (2 / 5 : ℝ) * ‖mw - mz‖ ≤ η' - η := by
      calc (2 / 5 : ℝ) * ‖mw - mz‖ ≤ ‖mw - semicircleUnstableRoot 0 1 z‖ * ‖mw - mz‖ := by gcongr
        _ = ‖(mw - mz) * (mw - semicircleUnstableRoot 0 1 z)‖ := by rw [norm_mul, mul_comm]
        _ = ‖(z - w) * mw‖ := by rw [hres']
        _ = (η' - η) * ‖mw‖ := by rw [norm_mul, hzw]
        _ ≤ (η' - η) * 1 := mul_le_mul_of_nonneg_left hstab_w.2.2.1.le (sub_nonneg.mpr hle)
        _ = η' - η := mul_one _
    have hη_bd : η' - η ≤ 1 / 40 := hstep.trans (by linarith [hη'.trans' hle])
    linarith
  have hrough : ‖sM - mz‖ ≤ ‖semicircleStabilityDenom 0 1 z‖ / 2 := by
    have htri : ‖sM - mz‖ ≤ ‖sM - sMw‖ + ‖sMw - mw‖ + ‖mw - mz‖ := by
      calc ‖sM - mz‖ = ‖(sM - sMw) + ((sMw - mw) + (mw - mz))‖ := by ring_nf
        _ ≤ ‖sM - sMw‖ + ‖(sMw - mw) + (mw - mz)‖ := norm_add_le _ _
        _ ≤ ‖sM - sMw‖ + (‖sMw - mw‖ + ‖mw - mz‖) := by gcongr; exact norm_add_le _ _
        _ = _ := by ring
    linarith [hstab_z.2.2.2.2.1]
  have hR_rough (i : Fin n) : ‖(H - z • 1)⁻¹ i i‖ ≤ 27 / 20 := by
    have h1 := norm_add_le ((H - z • 1)⁻¹ i i - (H - w • 1)⁻¹ i i) ((H - w • 1)⁻¹ i i)
    rw [sub_add_cancel] at h1
    linarith [hRz_diff i, hw_R i]
  have hres_sM : ‖semicircleResidual 0 1 z sM‖ ≤ (27 / 20 : ℝ) * δ' := by
    have h0 := hH.semicircleResidual_normalized_trace_eq 1 (z := z) (by simp [z, hη.ne'])
    rw [Fintype.card_fin] at h0
    change semicircleResidual 0 1 z sM =
      ((n : ℂ)⁻¹) * ∑ i : Fin n, H.schurFluctuation 1 z i * (H - z • 1)⁻¹ i i at h0
    rw [h0, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ i : Fin n, H.schurFluctuation 1 z i * (H - z • 1)⁻¹ i i‖ ≤
        (n : ℝ) * ((27 / 20 : ℝ) * δ') := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin n, ‖H.schurFluctuation 1 z i * (H - z • 1)⁻¹ i i‖
          ≤ ∑ _i : Fin n, δ' * (27 / 20 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul]; exact mul_le_mul (hfl i) (hR_rough i) (norm_nonneg _) hδ'_pos.le
        _ = (n : ℝ) * ((27 / 20 : ℝ) * δ') := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, _‖ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((27 / 20 : ℝ) * δ')) := by gcongr
      _ = (27 / 20 : ℝ) * δ' := by field_simp [hn_pos.ne']
  have hsM_fine : ‖sM - mz‖ ≤ 2 * δ' := by
    have h2 := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1)
      (z := z) (by simp [z, hη]) (by simpa [mz] using hrough)
    have hD : 2 * ‖semicircleResidual 0 1 z sM‖ / ‖semicircleStabilityDenom 0 1 z‖ ≤
        2 * ((27 / 20 : ℝ) * δ') / (8 / 5) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hstab_z.2.2.2.2.1
    exact h2.trans (hD.trans (by linarith))
  have hsM_im : sM.im ≤ 5 / 4 := by
    have him : sM.im - mz.im ≤ ‖sM - mz‖ := by
      rw [← Complex.sub_im]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    linarith [hstab_z.2.1]
  have hR_fine (i : Fin n) : ‖(H - z • 1)⁻¹ i i‖ ≤ 4 / 3 := by
    have hmz_im : 0 < mz.im := hstab_z.1.trans_lt' (by norm_num)
    have hmz_ne : mz ≠ 0 := fun h0 ↦ by simp [h0] at hmz_im
    have hquad : mz * mz + z * mz + 1 = 0 := by
      have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1)
        (z := z) (by simp [z, hη])
      rw [semicircleResidual_def] at h
      simpa only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero]
        using h
    have hmz_inv : mz⁻¹ = -z - mz := mul_right_cancel₀ hmz_ne <| by
      rw [inv_mul_cancel₀ hmz_ne]
      exact (eq_neg_of_add_eq_zero_right hquad).trans (by ring)
    have hden_eq : H.schurFluctuation 1 z i - z - sM =
        mz⁻¹ + (H.schurFluctuation 1 z i - (sM - mz)) := by rw [hmz_inv]; ring
    have hden_low : (3 / 4 : ℝ) ≤ ‖H.schurFluctuation 1 z i - z - sM‖ := by
      have h1 : ‖mz⁻¹‖ ≤ ‖H.schurFluctuation 1 z i - z - sM‖ +
          ‖H.schurFluctuation 1 z i - (sM - mz)‖ := by
        calc ‖mz⁻¹‖ = ‖(H.schurFluctuation 1 z i - z - sM) -
              (H.schurFluctuation 1 z i - (sM - mz))‖ := by rw [hden_eq]; ring_nf
          _ ≤ _ := norm_sub_le _ _
      have hfl' : ‖H.schurFluctuation 1 z i‖ ≤ δ' := hfl i
      have h2 : ‖H.schurFluctuation 1 z i - (sM - mz)‖ ≤ 3 * δ' :=
        (norm_sub_le _ _).trans ((add_le_add hfl' hsM_fine).trans_eq (by ring))
      linarith [hstab_z.2.2.2.1]
    have hinv_eq :=
      hH.inv_sub_smul_one_apply_self_eq_schurFluctuation 1 (z := z) (by simp [z, hη.ne']) i
    rw [Fintype.card_fin, NNReal.coe_one, Complex.ofReal_one, one_mul] at hinv_eq
    change (H - z • 1)⁻¹ i i = (H.schurFluctuation 1 z i - z - sM)⁻¹ at hinv_eq
    rw [hinv_eq, norm_inv]
    exact (inv_le_comm₀ (by positivity) (by positivity)).mpr (by linarith)
  exact ⟨hsM_fine, hsM_fine.trans (by linarith), hsM_im, hR_fine⟩

/-- **All-rows microscopic semicircle resolvent bound** (`n η ≥ C₁ max(1, log n)`):
for `A ∼ Sym_n(μ)` with `μ ∈ Γ_B`, `|E| ≤ 21/20`, `0 < η ≤ 2`, `0 < δ ≤ 1`, and
`C₁ max(1, log n) ≤ δ² n η`, the normalized trace of `((n⁻¹/² A - (E + i η) I)⁻¹)` lies within
`δ` of the standard semicircle Stieltjes transform outside probability `2 exp(-c₁ δ² n η)`. -/
theorem HasSymmEntryLaw.measureReal_normalized_trace_resolvent_sub_semicircleReal_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 1 ≤ n)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B)
    {E η δ : ℝ} (hE : |E| ≤ 21 / 20) (hη : 0 < η) (hη_le : η ≤ 2)
    (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hlog : (300000 * 4 * 16416 * (32 * B ^ 2) ^ 2) * max 1 (Real.log n) ≤
      δ ^ 2 * ((n : ℝ) * η)) :
    P.real {ω | δ < ‖((n : ℂ)⁻¹) *
        ((((((Real.sqrt n)⁻¹ • A ω).map Complex.ofReal) -
          (((E : ℂ) + (η : ℂ) * Complex.I) • 1))⁻¹).trace) -
        resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)‖} ≤
      2 * Real.exp (-((300000 * 4 * 16416 * (32 * B ^ 2) ^ 2)⁻¹ * δ ^ 2 * ((n : ℝ) * η))) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hB_pos : 0 < B := hμ.pos_bound
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  set c_row : ℝ := (4 * 16416 * (32 * B ^ 2) ^ 2)⁻¹
  set c_boot : ℝ := (300000 * 4 * 16416 * (32 * B ^ 2) ^ 2)⁻¹
  let δ' : ℝ := min (δ / 2) (1 / 100)
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by norm_num)
  have hδ'_le100 : δ' ≤ 1 / 100 := min_le_right _ _
  have hδ'_le1 : δ' ≤ 1 := hδ'_le100.trans (by norm_num)
  have hδ'_2 : 2 * δ' ≤ δ := by linarith [min_le_left (δ / 2) (1 / 100)]
  have hδ'_sq : δ ^ 2 / 10000 ≤ δ' ^ 2 := by
    rcases le_total (δ / 2) (1 / 100) with h | h
    · dsimp only [δ']; rw [min_eq_left h]; nlinarith
    · dsimp only [δ']; rw [min_eq_right h]; nlinarith
  let M : ℕ := 80 * (Nat.log 2 (d + 1) + 2)
  let ηk : ℕ → ℝ := fun k ↦ max η ((80 / 81 : ℝ) ^ k * 2)
  have hηk_pos (k : ℕ) : 0 < ηk k := hη.trans_le (le_max_left _ _)
  have hηk_le2 (k : ℕ) : ηk k ≤ 2 := max_le hη_le
    (mul_le_of_le_one_left zero_le_two (pow_le_one₀ (by norm_num) (by norm_num)))
  have hηk_0 : ηk 0 = 2 := by dsimp only [ηk]; simpa using hη_le
  have hηk_M : ηk M = η := by
    have hbern : (2 : ℝ) ≤ (81 / 80 : ℝ) ^ 80 := by
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 80 by norm_num) 80; norm_num at h1 ⊢
    have hpow80 : (80 / 81 : ℝ) ^ 80 ≤ 1 / 2 := by
      rw [show (80 / 81 : ℝ) = (81 / 80 : ℝ)⁻¹ by norm_num, inv_pow]
      exact (inv_le_comm₀ (by positivity) (by positivity)).mpr (by linarith)
    have hpow_M : (80 / 81 : ℝ) ^ M * 2 ≤ ((d + 1 : ℕ) : ℝ)⁻¹ := by
      rw [show M = 80 * (Nat.log 2 (d + 1) + 2) from rfl, pow_mul]
      have hhalf : ((80 / 81 : ℝ) ^ 80) ^ (Nat.log 2 (d + 1) + 2) ≤
          (1 / 2 : ℝ) ^ (Nat.log 2 (d + 1) + 2) := pow_le_pow_left₀ (by positivity) hpow80 _
      have hpow2 : ((d + 1 : ℕ) : ℝ) * 2 ≤ 2 ^ (Nat.log 2 (d + 1) + 2) := by
        have hlt : ((d + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (d + 1) + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two _
        rw [pow_succ]; linarith
      calc ((80 / 81 : ℝ) ^ 80) ^ (Nat.log 2 (d + 1) + 2) * 2
          ≤ (1 / 2 : ℝ) ^ (Nat.log 2 (d + 1) + 2) * 2 := by gcongr
        _ = 2 / (2 : ℝ) ^ (Nat.log 2 (d + 1) + 2) := by rw [one_div, inv_pow]; ring
        _ ≤ 2 / (((d + 1 : ℕ) : ℝ) * 2) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hpow2
        _ = ((d + 1 : ℕ) : ℝ)⁻¹ := by field_simp
    have hinv_le : ((d + 1 : ℕ) : ℝ)⁻¹ ≤ η := by
      have h1 : (1 : ℝ) ≤ max 1 (Real.log (d + 1 : ℕ)) := le_max_left _ _
      have hcb : 1 ≤ 300000 * 4 * 16416 * (32 * B ^ 2) ^ 2 := by nlinarith [hB2_ge]
      have hc1 : (1 : ℝ) ≤ δ ^ 2 * (((d + 1 : ℕ) : ℝ) * η) := by nlinarith
      have hδ1 : δ ^ 2 ≤ 1 := by nlinarith
      exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by
        nlinarith [mul_pos (by positivity : (0 : ℝ) < (d + 1 : ℕ)) hη])
    exact max_eq_left (hpow_M.trans hinv_le)
  have hηk_anti (k : ℕ) : ηk (k + 1) ≤ ηk k := max_le_max_left η (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) zero_le_two)
  have hηk_ratio (k : ℕ) : ηk k ≤ (81 / 80 : ℝ) * ηk (k + 1) := by
    refine max_le ((le_mul_iff_one_le_left hη).mpr (by norm_num) |>.trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) ?_
    calc (80 / 81 : ℝ) ^ k * 2 = (81 / 80 : ℝ) * ((80 / 81 : ℝ) ^ (k + 1) * 2) := by
          rw [pow_succ]; ring
      _ ≤ (81 / 80 : ℝ) * ηk (k + 1) := by gcongr; exact le_max_right _ _
  have hηk_step (k : ℕ) : ηk k - ηk (k + 1) ≤ ηk (k + 1) / 80 := by linarith [hηk_ratio k]
  have hηk_54 (k : ℕ) : ηk k ≤ (5 / 4 : ℝ) * ηk (k + 1) :=
    (hηk_ratio k).trans (mul_le_mul_of_nonneg_right (by norm_num) (hηk_pos _).le)
  have hηk_nη (k : ℕ) : 4 / δ' ≤ ((d + 1 : ℕ) : ℝ) * ηk k := by
    have h1 : 4 / δ' ≤ 400 / δ := by
      rcases le_total (δ / 2) (1 / 100) with h | h <;>
        [rw [show δ' = δ / 2 from min_eq_left h]; rw [show δ' = 1 / 100 from min_eq_right h]] <;>
        rw [div_le_div_iff₀ (by positivity) hδ] <;> linarith
    have h2 : 400 / δ ≤ 400 / δ ^ 2 := by rw [div_le_div_iff₀ hδ (sq_pos_of_pos hδ)]; nlinarith
    have hcb : 400 ≤ 300000 * 4 * 16416 * (32 * B ^ 2) ^ 2 := by nlinarith [hB2_ge]
    have hnη_ge : 400 / δ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) * η := by
      rw [div_le_iff₀ (sq_pos_of_pos hδ)]; nlinarith [le_max_left (1 : ℝ) (Real.log (d + 1 : ℕ))]
    exact (h1.trans (h2.trans hnη_ge)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  let H : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun ω ↦ (Real.sqrt (d + 1))⁻¹ • A ω
  let bad : ℕ → Fin (d + 1) → Set Ω := fun k i ↦
    let z : ℂ := (E : ℂ) + (ηk k : ℂ) * Complex.I
    let w : ℂ := (E : ℂ) + (ηk (k - 1) : ℂ) * Complex.I
    {ω | (((((d + 1 : ℕ) : ℂ)⁻¹) *
        ((((H ω).map Complex.ofReal) - w • 1)⁻¹).trace).im ≤ 5 / 4) ∧
        δ' < ‖((H ω).map Complex.ofReal).schurFluctuation 1 z i‖}
  have hsub_union :
      {ω | δ < ‖((d + 1 : ℕ) : ℂ)⁻¹ *
          (((((H ω).map Complex.ofReal) -
            (((E : ℂ) + (η : ℂ) * Complex.I) • 1))⁻¹).trace) -
          resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)‖} ⊆
        ⋃ k : Fin (M + 1), ⋃ i : Fin (d + 1), bad k.1 i := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hgood (k : ℕ) (hk : k ≤ M) :
        let z : ℂ := (E : ℂ) + (ηk k : ℂ) * Complex.I
        let sM := (((d + 1 : ℕ) : ℂ)⁻¹) * ((((H ω).map Complex.ofReal) - z • 1)⁻¹).trace
        ‖sM - resolventTransform (semicircleReal 0 1) z‖ ≤ 2 * δ' ∧
          ‖sM - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 8 ∧
          sM.im ≤ 5 / 4 ∧
          ∀ i : Fin (d + 1), ‖(((H ω).map Complex.ofReal) - z • 1)⁻¹ i i‖ ≤ 4 / 3 := by
      have hH_symm : (H ω).IsSymm := by ext a b; simp [H, (hA.isSymm ω).apply a b]
      have hH_herm : ((H ω).map Complex.ofReal).IsHermitian := isHermitian_map_ofReal hH_symm
      induction k with
      | zero =>
        have hfl (i : Fin (d + 1)) : ‖((H ω).map Complex.ofReal).schurFluctuation 1
            ((E : ℂ) + (2 : ℂ) * Complex.I) i‖ ≤ δ' := by
          have hb := hnot ⟨0, Nat.zero_lt_succ M⟩ i
          simp only [bad, Set.mem_ofPred_eq, not_and, not_lt, hηk_0, Nat.zero_sub] at hb
          refine hb ?_
          have hnorm :
              ‖((H ω).map Complex.ofReal - ((E : ℂ) + (2 : ℂ) * Complex.I) • 1)⁻¹‖ ≤ 1 / 2 := by
            simpa using hH_herm.l2_opNorm_inv_sub_smul_one_le
              (z := (E : ℂ) + (2 : ℂ) * Complex.I) (by simp)
          have htr_im : (((((d + 1 : ℕ) : ℂ)⁻¹) * ((((H ω).map Complex.ofReal) -
              ((E : ℂ) + (2 : ℂ) * Complex.I) • 1)⁻¹).trace).im) ≤ 1 / 2 := by
            refine ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans ?_
            rw [norm_mul, norm_inv, Complex.norm_natCast]
            have hsum : ‖((((H ω).map Complex.ofReal) -
                ((E : ℂ) + (2 : ℂ) * Complex.I) • 1)⁻¹).trace‖ ≤
                  ((d + 1 : ℕ) : ℝ) * (1 / 2) := (norm_sum_le _ _).trans (by
              simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
                (Matrix.norm_apply_le_l2_opNorm _ j j).trans hnorm)
            exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)
          exact htr_im.trans (by norm_num)
        simpa [hηk_0] using vertical_bootstrap_init hn hH_symm hδ'_pos hδ'_le100 hfl
      | succ k ih =>
        obtain ⟨_, ihm, him, ihR⟩ := ih (Nat.le_of_succ_le hk)
        have hfl (i : Fin (d + 1)) : ‖((H ω).map Complex.ofReal).schurFluctuation 1
            ((E : ℂ) + (ηk (k + 1) : ℂ) * Complex.I) i‖ ≤ δ' := by
          have hb := hnot ⟨k + 1, Nat.succ_lt_succ hk⟩ i
          simp only [bad, Set.mem_ofPred_eq, not_and, not_lt, Nat.add_sub_cancel] at hb
          exact hb him
        exact vertical_bootstrap_step hn hH_symm hE (hηk_pos (k + 1)) (hηk_le2 k) (hηk_anti k)
          (hηk_step k) hδ'_pos hδ'_le100 ihm ihR hfl
    have hM := (hgood M le_rfl).1; rw [hηk_M] at hM
    simp only [Set.mem_ofPred_eq] at hω; linarith [hδ'_2]
  have hbad_tail (k : Fin (M + 1)) (i : Fin (d + 1)) :
      P.real (bad k.1 i) ≤ 6 * Real.exp (-(c_row * δ' ^ 2 * ((d + 1 : ℕ) : ℝ) * η)) := by
    have hprev_anti : ηk k.1 ≤ ηk (k.1 - 1) := by
      cases hk : k.1 with | zero => simp | succ j => simpa using hηk_anti j
    have hprev_54 : ηk (k.1 - 1) ≤ (5 / 4 : ℝ) * ηk k.1 := by
      cases hk : k.1 with | zero => simp [hηk_0]; linarith | succ j => simpa using hηk_54 j
    refine (single_row_schur_step_tail hA hμ E (hηk_pos k.1) (hηk_le2 k.1)
      hprev_54 hprev_anti hδ'_pos hδ'_le1 (hηk_nη k.1) i).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hk_le : η ≤ ηk k.1 := le_max_left _ _; dsimp only [c_row]
    have h1 : (4 * 16416 * (32 * B ^ 2) ^ 2)⁻¹ * δ' ^ 2 * ((d + 1 : ℕ) : ℝ) * η ≤
        (4 * 16416 * (32 * B ^ 2) ^ 2)⁻¹ * δ' ^ 2 * ((d + 1 : ℕ) : ℝ) * ηk k.1 := by gcongr
    linarith
  have hunion : P.real (⋃ k : Fin (M + 1), ⋃ i : Fin (d + 1), bad k.1 i) ≤
      ((M + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) *
        (6 * Real.exp (-(c_row * δ' ^ 2 * ((d + 1 : ℕ) : ℝ) * η))) :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun k _ ↦
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦
        hbad_tail k i)).trans_eq (by simp; ring))
  have hlogn_le : Nat.log 2 (d + 1) ≤ d :=
    Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self)
  have hpref : 6 * ((M + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ≤
      Real.exp (12 * max 1 (Real.log (d + 1 : ℕ))) := by
    have hM_le : ((M + 1 : ℕ) : ℝ) ≤ 161 * ((d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show M + 1 ≤ 161 * (d + 1) by dsimp [M]; linarith)
    have h966 : (966 : ℝ) ≤ Real.exp 10 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [show Real.exp 10 = Real.exp 1 ^ 10 by rw [← Real.exp_nat_mul]; norm_num]
      exact (by norm_num : (966 : ℝ) ≤ 2 ^ 10).trans (pow_le_pow_left₀ (by positivity) he 10)
    have hn2 : ((d + 1 : ℕ) : ℝ) ^ 2 = Real.exp (2 * Real.log (d + 1 : ℕ)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity)]; norm_cast
    calc 6 * ((M + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)
        ≤ 6 * (161 * ((d + 1 : ℕ) : ℝ)) * ((d + 1 : ℕ) : ℝ) := by gcongr
      _ = 966 * ((d + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ Real.exp 10 * Real.exp (2 * Real.log (d + 1 : ℕ)) := by rw [hn2]; gcongr
      _ = Real.exp (10 + 2 * Real.log (d + 1 : ℕ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (12 * max 1 (Real.log (d + 1 : ℕ))) := Real.exp_le_exp.mpr
          (by linarith [le_max_left (1 : ℝ) (Real.log (d + 1 : ℕ)),
            le_max_right (1 : ℝ) (Real.log (d + 1 : ℕ))])
  have hexp_split : 12 * max 1 (Real.log (d + 1 : ℕ)) + c_boot * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η ≤
      c_row * δ' ^ 2 * ((d + 1 : ℕ) : ℝ) * η := by
    have hpos : 0 < 300000 * 4 * 16416 * (32 * B ^ 2) ^ 2 := by positivity
    have hcb : max 1 (Real.log (d + 1 : ℕ)) ≤ c_boot * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η := by
      calc max 1 (Real.log (d + 1 : ℕ)) ≤ (δ ^ 2 * (((d + 1 : ℕ) : ℝ) * η)) * c_boot := by
            dsimp only [c_boot]; exact (le_mul_inv_iff₀ hpos).mpr (by linarith [hlog])
        _ = c_boot * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η := by ring
    have h30 : 13 * c_boot * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η ≤
        c_row * δ' ^ 2 * ((d + 1 : ℕ) : ℝ) * η := by
      have hnn : 0 ≤ c_boot * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η := by positivity
      calc 13 * c_boot * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η
          ≤ 30 * c_boot * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η := by linarith
        _ = c_row * (δ ^ 2 / 10000) * ((d + 1 : ℕ) : ℝ) * η := by
            dsimp only [c_boot, c_row]; ring
        _ ≤ c_row * δ' ^ 2 * ((d + 1 : ℕ) : ℝ) * η := by gcongr
    linarith
  have hset_eq :
      {ω | δ < ‖((d + 1 : ℕ) : ℂ)⁻¹ *
          ((((Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ • A ω).map Complex.ofReal -
            (((E : ℂ) + (η : ℂ) * Complex.I) • 1))⁻¹).trace -
          resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)‖} =
        {ω | δ < ‖((d + 1 : ℕ) : ℂ)⁻¹ *
          (((((H ω).map Complex.ofReal) -
            (((E : ℂ) + (η : ℂ) * Complex.I) • 1))⁻¹).trace) -
          resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)‖} := by
    ext ω; dsimp only [H]; norm_cast
  rw [hset_eq]
  calc P.real {ω | δ < ‖((d + 1 : ℕ) : ℂ)⁻¹ *
          (((((H ω).map Complex.ofReal) -
            (((E : ℂ) + (η : ℂ) * Complex.I) • 1))⁻¹).trace) -
          resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)‖}
      ≤ P.real (⋃ k : Fin (M + 1), ⋃ i : Fin (d + 1), bad k.1 i) :=
        measureReal_mono hsub_union (measure_ne_top P _)
    _ ≤ (6 * ((M + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) *
          Real.exp (-(c_row * δ' ^ 2 * ((d + 1 : ℕ) : ℝ) * η)) := hunion.trans_eq (by ring)
    _ ≤ Real.exp (12 * max 1 (Real.log (d + 1 : ℕ))) *
          Real.exp (-(12 * max 1 (Real.log (d + 1 : ℕ)) +
            c_boot * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η)) :=
        mul_le_mul hpref (Real.exp_le_exp.mpr (neg_le_neg hexp_split)) (Real.exp_pos _).le
          (Real.exp_pos _).le
    _ = Real.exp (-(c_boot * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ 2 * Real.exp (-(c_boot * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η)) := by
        linarith [Real.exp_pos (-(c_boot * δ ^ 2 * ((d + 1 : ℕ) : ℝ) * η))]
    _ = 2 * Real.exp (-((300000 * 4 * 16416 * (32 * B ^ 2) ^ 2)⁻¹ * δ ^ 2 *
          (((d + 1 : ℕ) : ℝ) * η))) := by congr 2; dsimp only [c_boot]; ring

end VerticalBootstrap

end ProbabilityTheory
