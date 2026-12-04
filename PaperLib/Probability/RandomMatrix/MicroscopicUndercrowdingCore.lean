/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.MicroscopicSemicircle

import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
import Mathlib.Topology.Instances.Matrix

/-!
# Unconditional Microscopic Singular-Value Undercrowding via Dyadic Backward Induction

Under standard Lean axioms, unconditional proof of the microscopic singular-value undercrowding
tail across all
scales $C_B \le s k \le n$ (`1 ≤ k ≤ n`) for real symmetric sub-Gaussian random matrices
$A \sim \mathrm{Sym}_n(\mu)$ ($\mu \in \Gamma_B$).

Starting from the all-rows resolvent bootstrap at height $n \eta_J \asymp C_1(B) \max(1, \log n)$
(`HasSymmEntryLaw.measureReal_normalized_trace_resolvent_sub_semicircleReal_gt_le`), we run a
dyadic backward induction along $\eta_r = 2^r K / (8 n)$ ($K = s k$) down to $\eta_3 = K / n$
combining:

1. Deterministic vertical Stieltjes doubling, global imaginary-axis semicircle stability, and
   $M = 8$ Poisson-kernel counting.
2. Cauchy singular-value interlacing from $H = n^{-1/2} A$ to every principal minor $H^{(k)}$
   simultaneously without union-bound loss.
3. Sub-Gaussian Hanson--Wright quadratic-form concentration and spectral-projection lower-tail
   bounds along a telescopic dyadic cap on the Schur denominators.

## Main declarations

* `ProbabilityTheory.HasSymmEntryLaw.measureReal_singularValues_sub_ge_le_uncond`:
  unconditional singular-value undercrowding tail across all scales $s \ge C_B$, $1 \le k \le n$,
  $s k \le n$.
* `ProbabilityTheory.rademacher_symm_undercrowding_witness`: `[Nontrivial]` Rademacher product
  witness.
-/

public section
noncomputable section

open PaperLib.ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. Deterministic dyadic resolvent doubling, Poisson counting, and Schur stability -/

section DeterministicBackwardStep

open Complex MeasureTheory TauCeti.Probability

private abbrev symmRes {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((M.map Complex.ofReal) - (((y : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)))⁻¹

private abbrev symmNormTr {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : ℝ) : ℂ :=
  ((n : ℂ)⁻¹) * (symmRes M y).trace

private abbrev minorQuadAt {d : ℕ} (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (k : Fin (d + 1)) (y : ℝ) : ℂ :=
  star (fun j : Fin d ↦ (H (k.succAbove j) k : ℂ)) ⬝ᵥ
    (symmRes (H.submatrix k.succAbove k.succAbove) y *ᵥ fun j : Fin d ↦ (H (k.succAbove j) k : ℂ))

private abbrev minorDiagInvAt {d : ℕ} (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (k : Fin (d + 1)) (y : ℝ) : ℝ := (y + (minorQuadAt H k y).im)⁻¹

private lemma isHermitian_map_ofReal_symm {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) : (B.map Complex.ofReal).IsHermitian := by
  ext a b; simp [Matrix.conjTranspose_apply, hB.apply a b]

private lemma sum_range_half_pow_le_two (L : ℕ) : ∑ j ∈ Finset.range L, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h : ∀ M : ℕ, ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ M := fun M ↦ by
    induction M with
    | zero => norm_num
    | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h L]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) L]

private lemma sum_Ico_half_pow_le_two {r J : ℕ} (hrJ : r + 4 ≤ J) :
    ∑ u ∈ Finset.Ico (r + 4) J, (1 / 2 : ℝ) ^ (u - r) ≤ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrJ
  have hsum_eq : ∑ u ∈ Finset.Ico (r + 4) (r + 4 + m), (1 / 2 : ℝ) ^ (u - r) =
      ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 4) :=
    Finset.sum_bij (fun u _ ↦ u - (r + 4))
      (fun u hu ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hu; omega))
      (fun u₁ hu₁ u₂ hu₂ h ↦ by
        have := Finset.mem_Ico.mp hu₁; have := Finset.mem_Ico.mp hu₂; omega)
      (fun j hj ↦ ⟨r + 4 + j, Finset.mem_Ico.mpr ⟨by omega, by
        have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
      (fun u hu ↦ by have := Finset.mem_Ico.mp hu; congr 1; omega)
  rw [hsum_eq]
  exact (Finset.sum_le_sum fun j _ ↦
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : j ≤ j + 4)).trans
    (sum_range_half_pow_le_two m)

private lemma im_trace_inv_map_ofReal_sub_I_smul_doubling {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) {y : ℝ} (hy : 0 < y) :
    (1 / 2 : ℝ) * (symmRes B (2 * y)).trace.im ≤ (symmRes B y).trace.im ∧
      (symmRes B y).trace.im ≤ 2 * (symmRes B (2 * y)).trace.im ∧
      0 ≤ (symmRes B y).trace.im := by
  let hM : (B.map Complex.ofReal).IsHermitian := isHermitian_map_ofReal_symm hB
  let U : Matrix (Fin d) (Fin d) ℂ := hM.eigenvectorUnitary
  have hexp (t : ℝ) (ht : 0 < t) :
      (symmRes B t).trace.im =
        ∑ i : Fin d, ∑ k : Fin d, ‖U i k‖ ^ 2 * (t / (hM.eigenvalues k ^ 2 + t ^ 2)) := by
    have ht_not : ((t : ℂ) * Complex.I) ∉ spectrum ℂ (B.map Complex.ofReal) :=
      hM.notMem_spectrum_of_im_ne_zero (by simp [ht.ne'])
    dsimp only [symmRes]
    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM.inv_sub_smul_one_apply ht_not i i, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : U i k * ((hM.eigenvalues k : ℂ) - (t : ℂ) * Complex.I)⁻¹ * star (U i k) =
        ((‖U i k‖ ^ 2 : ℝ) : ℂ) * ((hM.eigenvalues k : ℂ) - (t : ℂ) * Complex.I)⁻¹ := by
      rw [mul_right_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    change (U i k * ((hM.eigenvalues k : ℂ) - (t : ℂ) * Complex.I)⁻¹ * star (U i k)).im = _
    rw [hterm, Complex.im_ofReal_mul]; congr 1
    have hres := Complex.im_resolvent_real ((0 : ℂ) + (t : ℂ) * Complex.I) (hM.eigenvalues k)
    simpa [resolvent, Ring.inverse_eq_inv'] using hres
  have hy2 : 0 < 2 * y := by positivity
  rw [hexp y hy, hexp (2 * y) hy2]
  refine ⟨?_, ?_, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity⟩
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hd2 : 0 < hM.eigenvalues k ^ 2 + y ^ 2 := by positivity
    rw [show (1 / 2 : ℝ) * (2 * y / (hM.eigenvalues k ^ 2 + (2 * y) ^ 2)) =
      y / (hM.eigenvalues k ^ 2 + 4 * y ^ 2) by ring, div_le_div_iff₀ (by positivity) hd2]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg y]) hy.le
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hd1 : 0 < hM.eigenvalues k ^ 2 + y ^ 2 := by positivity
    rw [show 2 * (2 * y / (hM.eigenvalues k ^ 2 + (2 * y) ^ 2)) =
      4 * y / (hM.eigenvalues k ^ 2 + 4 * y ^ 2) by ring, div_le_div_iff₀ hd1 (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (hM.eigenvalues k)] :
      hM.eigenvalues k ^ 2 + 4 * y ^ 2 ≤ 4 * (hM.eigenvalues k ^ 2 + y ^ 2)) hy.le).trans_eq
      (by ring)

private lemma semicircle_imag_axis_bounds {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 2) :
    let z : ℂ := (y : ℂ) * Complex.I
    let m : ℂ := resolventTransform (semicircleReal 0 1) z
    m.re = 0 ∧ m.im ≤ 1 ∧ (y ≤ 1 / 10 → (19 / 20 : ℝ) ≤ m.im) ∧
      ∀ w : ℂ, 0 ≤ w.im → ‖w - m‖ ≤ ‖semicircleResidual 0 1 z w‖ := by
  intro z m
  have hstab := semicircleReal_zero_one_stability_bounds (E := 0) (η := y) (by norm_num) hy hy2
  simp only [Complex.ofReal_zero, zero_add] at hstab
  have hm_im_ge : (1 / 5 : ℝ) ≤ m.im := hstab.1
  have hm_im_le : m.im ≤ 1 := hstab.2.1
  have hquad : m * m + z * m + 1 = 0 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) (z := z) (by simp [z, hy])
    rw [semicircleResidual_def] at h
    simpa only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero] using h
  have hm_re : m.re = 0 := by
    have him := congrArg Complex.im hquad
    simp only [z, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, Complex.zero_im] at him
    have hpos : 0 < 2 * m.im + y := by linarith
    have hmul : m.re * (2 * m.im + y) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hpos.ne'
  have hm_prod : m.im * (m.im + y) = 1 := by
    have hre := congrArg Complex.re hquad
    simp only [z, hm_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hmy_ge1 : 1 ≤ m.im + y := by
    have hpos : 0 < m.im + y := by linarith
    calc (1 : ℝ) = m.im * (m.im + y) := hm_prod.symm
      _ ≤ 1 * (m.im + y) := mul_le_mul_of_nonneg_right hm_im_le hpos.le
      _ = m.im + y := one_mul _
  refine ⟨hm_re, hm_im_le, fun hy10 ↦ ?_, fun w hw_im ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have h1 : m.im * (m.im + y) < (19 / 20) * (19 / 20 + 1 / 10) :=
      mul_lt_mul'' hlt (by linarith) (by linarith) (by linarith)
    linarith
  · have hfact : semicircleResidual 0 1 z w = (w - m) * (w + m + z) := by
      rw [semicircleResidual_def]
      simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero]
      calc w * w + z * w + 1 = w * w + z * w + 1 - (m * m + z * m + 1) := by rw [hquad, sub_zero]
        _ = (w - m) * (w + m + z) := by ring
    have hden_ge1 : 1 ≤ ‖w + m + z‖ := by
      have him_ge : 1 ≤ (w + m + z).im := by simp only [z, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; linarith
      exact him_ge.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    rw [hfact, norm_mul]
    exact (mul_one ‖w - m‖).symm.trans_le (mul_le_mul_of_nonneg_left hden_ge1 (norm_nonneg _))

private lemma card_singularValues_ge_of_semicircle_approx {n : ℕ} (hn : 1 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {y : ℝ} (hy : 0 < y) (hy8 : 8 * y ≤ 1 / 10)
    (h1 : ‖symmNormTr H y - resolventTransform (semicircleReal 0 1) ((y : ℂ) * Complex.I)‖ ≤
      1 / 10)
    (h8 : ‖symmNormTr H (8 * y) -
        resolventTransform (semicircleReal 0 1) (((8 * y : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 10) :
    (n : ℝ) * (8 * y) / 16 ≤
      ((Finset.filter (fun i : Fin n ↦ H.toEuclideanLin.singularValues i < 8 * y)
        Finset.univ).card : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsc1 := semicircle_imag_axis_bounds hy (by linarith)
  have hsc8 := semicircle_imag_axis_bounds (by positivity : 0 < 8 * y) (by linarith)
  have him_coe (t : ℝ) : (symmNormTr H t).im = ((n : ℝ)⁻¹) * (symmRes H t).trace.im := by
    dsimp only [symmNormTr]
    rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
  have hm1_im : (17 / 20 : ℝ) ≤ (symmNormTr H y).im := by
    have hdiff : (resolventTransform (semicircleReal 0 1) ((y : ℂ) * Complex.I) -
        symmNormTr H y).im ≤
        ‖symmNormTr H y - resolventTransform (semicircleReal 0 1) ((y : ℂ) * Complex.I)‖ := by
      rw [norm_sub_rev]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    rw [Complex.sub_im] at hdiff
    linarith [hsc1.2.2.1 (by linarith), h1]
  have hm8_im : (symmNormTr H (8 * y)).im ≤ 11 / 10 := by
    have hdiff : (symmNormTr H (8 * y) - resolventTransform (semicircleReal 0 1)
        (((8 * y : ℝ) : ℂ) * Complex.I)).im ≤
        ‖symmNormTr H (8 * y) -
          resolventTransform (semicircleReal 0 1) (((8 * y : ℝ) : ℂ) * Complex.I)‖ :=
      (le_abs_self _).trans (Complex.abs_im_le_norm _)
    rw [Complex.sub_im] at hdiff
    linarith [hsc8.2.1, h8]
  have hpois := mul_le_mul_of_nonneg_left (hH.im_trace_inv_map_ofReal_sub_I_smul_le hy)
    (inv_nonneg.mpr hn_pos.le)
  change ((n : ℝ)⁻¹) * (symmRes H y).trace.im ≤
    ((n : ℝ)⁻¹) * (((Finset.filter (fun i : Fin n ↦ H.toEuclideanLin.singularValues i < 8 * y)
      Finset.univ).card : ℝ) / y + (1 / 4 : ℝ) * (symmRes H (8 * y)).trace.im) at hpois
  rw [mul_add, ← him_coe y, mul_left_comm ((n : ℝ)⁻¹) (1 / 4 : ℝ), ← him_coe (8 * y)] at hpois
  have hdiv : (1 / 2 : ℝ) ≤ ((n : ℝ)⁻¹) *
      (((Finset.filter (fun i : Fin n ↦ H.toEuclideanLin.singularValues i < 8 * y)
        Finset.univ).card : ℝ) / y) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (mul_pos hn_pos hy).le
  have hrhs : (n : ℝ) * y * (((n : ℝ)⁻¹) *
      (((Finset.filter (fun i : Fin n ↦ H.toEuclideanLin.singularValues i < 8 * y)
        Finset.univ).card : ℝ) / y)) =
      ((Finset.filter (fun i : Fin n ↦ H.toEuclideanLin.singularValues i < 8 * y)
        Finset.univ).card : ℝ) := by field_simp [hn_pos.ne', hy.ne']
  rw [hrhs] at hmul
  linarith

private lemma dyadic_cap_le_sum {r J : ℕ} (hrJ : r + 4 ≤ J) {η₀ D : ℝ} (hη₀ : 0 < η₀)
    (hcap : D ≤ 128 * ((2 : ℝ) ^ J * η₀ / ((2 : ℝ) ^ r * η₀))) :
    D ≤ 2048 + ∑ u ∈ Finset.Ico (r + 4) J,
      if 128 * ((2 : ℝ) ^ u * η₀ / ((2 : ℝ) ^ r * η₀)) < D then
        256 * ((2 : ℝ) ^ u * η₀ / ((2 : ℝ) ^ r * η₀))
      else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrJ
  induction m with
  | zero =>
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at hcap ⊢
    have hpow : (2 : ℝ) ^ (r + 4) * η₀ / ((2 : ℝ) ^ r * η₀) = 16 := by
      rw [pow_add]; field_simp [hη₀.ne']; norm_num
    rw [hpow] at hcap; linarith
  | succ m ih =>
    rw [show r + 4 + (m + 1) = (r + 4 + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    by_cases hle : D ≤ 128 * ((2 : ℝ) ^ (r + 4 + m) * η₀ / ((2 : ℝ) ^ r * η₀))
    · have hterm_nn : 0 ≤ (if 128 * ((2 : ℝ) ^ (r + 4 + m) * η₀ / ((2 : ℝ) ^ r * η₀)) < D then
          256 * ((2 : ℝ) ^ (r + 4 + m) * η₀ / ((2 : ℝ) ^ r * η₀)) else 0) := by
        split_ifs <;> positivity
      linarith [ih (by omega) hle]
    · push Not at hle
      simp only [hle, ↓reduceIte]
      have hsum_nn : 0 ≤ ∑ u ∈ Finset.Ico (r + 4) (r + 4 + m),
          if 128 * ((2 : ℝ) ^ u * η₀ / ((2 : ℝ) ^ r * η₀)) < D then
            256 * ((2 : ℝ) ^ u * η₀ / ((2 : ℝ) ^ r * η₀)) else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      have htop : 128 * ((2 : ℝ) ^ (r + 4 + m + 1) * η₀ / ((2 : ℝ) ^ r * η₀)) =
          256 * ((2 : ℝ) ^ (r + 4 + m) * η₀ / ((2 : ℝ) ^ r * η₀)) := by
        rw [pow_succ]; ring
      rw [show r + 4 + (m + 1) = r + 4 + m + 1 by omega, htop] at hcap
      linarith

private lemma schur_minor_deterministic_bounds {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hH : H.IsSymm) (k : Fin (d + 1))
    {y : ℝ} (hy : 0 < y) :
    0 ≤ (minorQuadAt H k y).im ∧ ‖symmRes H y k k‖ ≤ minorDiagInvAt H k y ∧
      ‖(((d + 1 : ℕ) : ℂ)⁻¹) * (symmRes (H.submatrix k.succAbove k.succAbove) y).trace -
        symmNormTr H y‖ ≤ (((d + 1 : ℕ) : ℝ) * y)⁻¹ ∧
      ‖(H.map Complex.ofReal).schurFluctuation 1 ((y : ℂ) * Complex.I) k‖ ≤ |H k k| +
        ‖minorQuadAt H k y - (((d + 1 : ℕ) : ℂ)⁻¹) *
          (symmRes (H.submatrix k.succAbove k.succAbove) y).trace‖ +
          (((d + 1 : ℕ) : ℝ) * y)⁻¹ := by
  let n : ℕ := d + 1; let z : ℂ := (y : ℂ) * Complex.I
  have hH_herm : (H.map Complex.ofReal).IsHermitian := isHermitian_map_ofReal_symm hH
  let B_ℂ : Matrix (Fin d) (Fin d) ℂ := (H.submatrix k.succAbove k.succAbove).map Complex.ofReal
  have hB_herm : B_ℂ.IsHermitian := isHermitian_map_ofReal_symm (hH.submatrix _)
  have hunit : IsUnit (B_ℂ - z • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
    hB_herm.isUnit_sub_smul_one_of_im_ne_zero (by simp [z, hy.ne'])
  let v : Fin d → ℂ := fun j ↦ (H (k.succAbove j) k : ℂ)
  let u : Fin d → ℂ := symmRes (H.submatrix k.succAbove k.succAbove) y *ᵥ v
  have hv_eq : v = (B_ℂ - z • 1) *ᵥ u := by
    dsimp only [u, symmRes, B_ℂ, z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec]
  have hQ_im : 0 ≤ (minorQuadAt H k y).im := by
    have hQ_eq : minorQuadAt H k y = star ((B_ℂ - z • 1) *ᵥ u) ⬝ᵥ u := by
      change star v ⬝ᵥ u = _; rw [hv_eq]
    have hself_im : (star (B_ℂ *ᵥ u) ⬝ᵥ u).im = 0 := by
      have hconj : star (star (B_ℂ *ᵥ u) ⬝ᵥ u) = star (B_ℂ *ᵥ u) ⬝ᵥ u := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have h := congrFun (congrFun hB_herm.eq j) i; simp only [Matrix.conjTranspose_apply] at h
        rw [h]; ring
      have him := congrArg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hnorm_im : (star (z • u) ⬝ᵥ u).im = -y * ∑ j : Fin d, ‖u j‖ ^ 2 := by
      simp only [z, dotProduct, Pi.smul_apply, Pi.star_apply, star_mul', Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal, smul_eq_mul, Complex.im_sum]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hu2 : (starRingEnd ℂ) (u j) * u j = ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [mul_assoc, hu2]
      simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hsub_dot : star ((B_ℂ - z • 1) *ᵥ u) ⬝ᵥ u = star (B_ℂ *ᵥ u) ⬝ᵥ u - star (z • u) ⬝ᵥ u := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, star_sub, sub_dotProduct]
    rw [hQ_eq, hsub_dot, Complex.sub_im, hself_im, hnorm_im]
    linarith [mul_nonneg hy.le (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖u j‖)]
  have hs := submatrix_succAbove_resolvent_eq (H.map Complex.ofReal) hH_herm
    (z := z) (by simp [z, hy]) k
  have hsub_map : (H.submatrix k.succAbove k.succAbove).map Complex.ofReal =
      (H.map Complex.ofReal).submatrix k.succAbove k.succAbove := rfl
  have htr_diff : ‖((n : ℂ)⁻¹) * (symmRes (H.submatrix k.succAbove k.succAbove) y).trace -
      symmNormTr H y‖ ≤ ((n : ℝ) * y)⁻¹ := by
    have hm := hH_herm.norm_normalized_minor_trace_sub_le (z := z) (by simp [z, hy]) k
    rw [Fintype.card_fin, show z.im = y by simp [z]] at hm; dsimp only [symmRes, symmNormTr, n]
    rw [show (y : ℂ) * Complex.I = z from rfl, hsub_map]
    change ‖_ - ((d + 1 : ℕ) : ℂ)⁻¹ * (((H.map Complex.ofReal) - z • 1)⁻¹).trace‖ ≤ _
    rw [hs.1]; exact hm
  have hfluct_eq : (H.map Complex.ofReal).schurFluctuation 1 z k = (H k k : ℂ) -
      (minorQuadAt H k y - ((n : ℂ)⁻¹) * (symmRes (H.submatrix k.succAbove k.succAbove) y).trace +
        (((n : ℂ)⁻¹) * (symmRes (H.submatrix k.succAbove k.succAbove) y).trace -
          symmNormTr H y)) := by
    rw [Matrix.schurFluctuation_def, Fintype.card_fin]
    have hq_sub : minorQuadAt H k y = star (fun a : {a // a ≠ k} ↦ (H.map Complex.ofReal) a.1 k) ⬝ᵥ
        ((((H.map Complex.ofReal).submatrix (↑) (↑) : Matrix {a // a ≠ k} {a // a ≠ k} ℂ) -
          z • 1)⁻¹ *ᵥ fun a : {a // a ≠ k} ↦ (H.map Complex.ofReal) a.1 k) := by
      dsimp only [minorQuadAt, symmRes]
      rw [show (y : ℂ) * Complex.I = z from rfl, hsub_map]; exact hs.2
    rw [← hq_sub]
    simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Matrix.map_apply, symmNormTr, symmRes,
      z, n]; ring
  have hGkk_eq : symmRes H y k k = ((H k k : ℂ) - z - minorQuadAt H k y)⁻¹ := by
    have h1 := hH_herm.inv_sub_smul_one_apply_self_eq_schurFluctuation 1
      (z := z) (by simp [z, hy.ne']) k
    rw [Fintype.card_fin, NNReal.coe_one, Complex.ofReal_one, one_mul] at h1
    change symmRes H y k k =
      ((H.map Complex.ofReal).schurFluctuation 1 z k - z - symmNormTr H y)⁻¹ at h1
    rw [h1, hfluct_eq]; congr 1; ring
  have hGkk_le : ‖symmRes H y k k‖ ≤ minorDiagInvAt H k y := by
    dsimp only [minorDiagInvAt]; rw [hGkk_eq, norm_inv]
    have him : ((H k k : ℂ) - z - minorQuadAt H k y).im = -(y + (minorQuadAt H k y).im) := by
      simp [z]; ring
    refine (inv_le_inv₀ (norm_pos_iff.mpr fun h0 ↦ by rw [h0, Complex.zero_im] at him; linarith)
      (by linarith)).mpr ?_
    exact (show y + (minorQuadAt H k y).im = |((H k k : ℂ) - z - minorQuadAt H k y).im| by
      rw [him, abs_neg, abs_of_pos (by linarith)]).trans_le (Complex.abs_im_le_norm _)
  refine ⟨hQ_im, hGkk_le, htr_diff, ?_⟩
  change ‖(H.map Complex.ofReal).schurFluctuation 1 z k‖ ≤ _; rw [hfluct_eq]
  have h1 := norm_sub_le (H k k : ℂ)
    (minorQuadAt H k y - ((n : ℂ)⁻¹) * (symmRes (H.submatrix k.succAbove k.succAbove) y).trace +
      (((n : ℂ)⁻¹) * (symmRes (H.submatrix k.succAbove k.succAbove) y).trace - symmNormTr H y))
  have h2 := norm_add_le
    (minorQuadAt H k y - ((n : ℂ)⁻¹) * (symmRes (H.submatrix k.succAbove k.succAbove) y).trace)
    (((n : ℂ)⁻¹) * (symmRes (H.submatrix k.succAbove k.succAbove) y).trace - symmNormTr H y)
  rw [Complex.norm_real, Real.norm_eq_abs] at h1; dsimp only [n] at h1 h2 htr_diff; linarith

private lemma backward_step_deterministic {d r J : ℕ} (hrJ : r + 4 ≤ J)
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hH : H.IsSymm)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hηJ_le : (2 : ℝ) ^ J * η₀ ≤ 1 / 10)
    (hKr_ge : 120000 ≤ ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * η₀))
    (hbad_card : ((Finset.filter (fun k : Fin (d + 1) ↦
        (1 / 240000 : ℝ) < |H k k| ∨
        (1 / 240000 : ℝ) < ‖minorQuadAt H k ((2 : ℝ) ^ r * η₀) -
          (((d + 1 : ℕ) : ℂ)⁻¹) *
            (symmRes (H.submatrix k.succAbove k.succAbove) ((2 : ℝ) ^ r * η₀)).trace‖)
      Finset.univ).card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / 200000000)
    (htop_cap : ∀ k : Fin (d + 1),
      minorDiagInvAt H k ((2 : ℝ) ^ r * η₀) ≤
        128 * ((2 : ℝ) ^ J * η₀ / ((2 : ℝ) ^ r * η₀)))
    (hmid_cap : ∀ u ∈ Finset.Ico (r + 4) J,
      ((Finset.filter (fun k : Fin (d + 1) ↦
        128 * ((2 : ℝ) ^ u * η₀ / ((2 : ℝ) ^ r * η₀)) <
          minorDiagInvAt H k ((2 : ℝ) ^ r * η₀))
        Finset.univ).card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / 40000000 * (1 / 4 : ℝ) ^ (u - r)) :
    ‖symmNormTr H ((2 : ℝ) ^ r * η₀) -
      resolventTransform (semicircleReal 0 1)
        ((((2 : ℝ) ^ r * η₀ : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 10 := by
  let n : ℕ := d + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  let ηr : ℝ := (2 : ℝ) ^ r * η₀
  have hηr_pos : 0 < ηr := by positivity
  have hηr_le10 : ηr ≤ 1 / 10 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega : r ≤ J)) hη₀.le).trans
      hηJ_le
  let zr : ℂ := (ηr : ℂ) * Complex.I
  let G := symmRes H ηr
  let sM : ℂ := symmNormTr H ηr
  let D : Fin n → ℝ := fun k ↦ minorDiagInvAt H k ηr
  have hD_nn (k : Fin n) : 0 ≤ D k :=
    inv_nonneg.mpr (add_nonneg hηr_pos.le (schur_minor_deterministic_bounds hH k hηr_pos).1)
  have hG_le_D (k : Fin n) : ‖G k k‖ ≤ D k := (schur_minor_deterministic_bounds hH k hηr_pos).2.1
  have hD_pt (k : Fin n) : D k ≤ 2048 + ∑ u ∈ Finset.Ico (r + 4) J,
      if 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k then 256 * ((2 : ℝ) ^ u * η₀ / ηr) else 0 :=
    dyadic_cap_le_sum hrJ hη₀ (htop_cap k)
  have hgeom_half := sum_Ico_half_pow_le_two hrJ
  have htail_avg : ((n : ℝ)⁻¹) * ∑ k : Fin n, ∑ u ∈ Finset.Ico (r + 4) J,
      (if 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k then 256 * ((2 : ℝ) ^ u * η₀ / ηr) else 0) ≤
      1 / 60000 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm (u : ℕ) (hu : u ∈ Finset.Ico (r + 4) J) :
        ((n : ℝ)⁻¹) * ∑ k : Fin n,
          (if 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k then 256 * ((2 : ℝ) ^ u * η₀ / ηr) else 0) ≤
          (256 / 40000000 : ℝ) * (1 / 2 : ℝ) ^ (u - r) := by
      have hsum_card : (∑ k : Fin n,
          if 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k then 256 * ((2 : ℝ) ^ u * η₀ / ηr) else 0) =
          256 * ((2 : ℝ) ^ u * η₀ / ηr) *
            ((Finset.filter (fun k : Fin n ↦ 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k)
              Finset.univ).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum_card]
      have hpow_ratio : (2 : ℝ) ^ u * η₀ / ηr = (2 : ℝ) ^ (u - r) := by
        dsimp only [ηr]
        have hu_ge : r ≤ u := by have := (Finset.mem_Ico.mp hu).1; omega
        rw [show (2 : ℝ) ^ u = (2 : ℝ) ^ (u - r) * (2 : ℝ) ^ r by
          rw [← pow_add, Nat.sub_add_cancel hu_ge]]
        field_simp [hη₀.ne']
      have hmc := hmid_cap u hu
      calc ((n : ℝ)⁻¹) * (256 * ((2 : ℝ) ^ u * η₀ / ηr) *
              ((Finset.filter (fun k : Fin n ↦ 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k)
                Finset.univ).card : ℝ))
          ≤ ((n : ℝ)⁻¹) * (256 * ((2 : ℝ) ^ u * η₀ / ηr) *
              ((n : ℝ) / 40000000 * (1 / 4 : ℝ) ^ (u - r))) := by gcongr
        _ = ((n : ℝ)⁻¹) * (256 * (2 : ℝ) ^ (u - r) *
              ((n : ℝ) / 40000000 * (1 / 4 : ℝ) ^ (u - r))) := by rw [hpow_ratio]
        _ = (256 / 40000000 : ℝ) * ((2 : ℝ) * (1 / 4 : ℝ)) ^ (u - r) := by
            rw [mul_pow]; field_simp [hn_pos.ne']
        _ = (256 / 40000000 : ℝ) * (1 / 2 : ℝ) ^ (u - r) := by norm_num
    calc ∑ u ∈ Finset.Ico (r + 4) J, ((n : ℝ)⁻¹) * ∑ k : Fin n,
            (if 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k then 256 * ((2 : ℝ) ^ u * η₀ / ηr) else 0)
        ≤ ∑ u ∈ Finset.Ico (r + 4) J, (256 / 40000000 : ℝ) * (1 / 2 : ℝ) ^ (u - r) :=
          Finset.sum_le_sum hterm
      _ = (256 / 40000000 : ℝ) * ∑ u ∈ Finset.Ico (r + 4) J, (1 / 2 : ℝ) ^ (u - r) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (256 / 40000000 : ℝ) * 2 := by gcongr
      _ ≤ 1 / 60000 := by norm_num
  have hD_avg : ((n : ℝ)⁻¹) * ∑ k : Fin n, D k ≤ 2049 := by
    have hsum_le : ∑ k : Fin n, D k ≤ (n : ℝ) * 2048 + ∑ k : Fin n, ∑ u ∈ Finset.Ico (r + 4) J,
        (if 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k then 256 * ((2 : ℝ) ^ u * η₀ / ηr) else 0) := by
      simpa [Finset.sum_add_distrib] using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hD_pt k
    have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    rw [mul_add, inv_mul_cancel_left₀ hn_pos.ne'] at h1
    linarith
  have hsM_norm : ‖sM‖ ≤ 2049 := by
    dsimp only [sM, symmNormTr]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have htr_norm : ‖G.trace‖ ≤ ∑ k : Fin n, D k :=
      (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ hG_le_D k)
    exact (mul_le_mul_of_nonneg_left htr_norm (inv_nonneg.mpr hn_pos.le)).trans hD_avg
  have hsM_z_norm : ‖sM + zr‖ ≤ 2050 := by
    have hzr_norm : ‖zr‖ = ηr := by
      simp [zr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hηr_pos]
    exact (norm_add_le _ _).trans (by rw [hzr_norm]; linarith)
  have hH_herm : (H.map Complex.ofReal).IsHermitian := isHermitian_map_ofReal_symm hH
  have hres_eq : semicircleResidual 0 1 zr sM =
      ((n : ℂ)⁻¹) * ∑ k : Fin n, (H.map Complex.ofReal).schurFluctuation 1 zr k * G k k := by
    simpa only [Fintype.card_fin, sM, symmNormTr, G, symmRes, zr, n] using
      hH_herm.semicircleResidual_normalized_trace_eq 1 (z := zr) (by simp [zr, hηr_pos.ne'])
  let badSet : Finset (Fin n) := Finset.filter (fun k : Fin n ↦
    (1 / 240000 : ℝ) < |H k k| ∨
    (1 / 240000 : ℝ) < ‖minorQuadAt H k ηr -
      ((n : ℂ)⁻¹) * (symmRes (H.submatrix k.succAbove k.succAbove) ηr).trace‖) Finset.univ
  have hrow_id (k : Fin n) :
      (H.map Complex.ofReal).schurFluctuation 1 zr k * G k k = (sM + zr) * G k k + 1 := by
    have hG_eq := hH_herm.inv_sub_smul_one_apply_self_eq_schurFluctuation 1
      (z := zr) (by simp [zr, hηr_pos.ne']) k
    rw [Fintype.card_fin, NNReal.coe_one, Complex.ofReal_one, one_mul] at hG_eq
    change G k k = ((H.map Complex.ofReal).schurFluctuation 1 zr k - zr - sM)⁻¹ at hG_eq
    have hG_ne : G k k ≠ 0 := fun h0 ↦ by
      have him := hH_herm.im_inv_sub_smul_one_apply_self_pos (z := zr) (by simp [zr, hηr_pos]) k
      change 0 < (G k k).im at him; simp [h0] at him
    have hden_ne : (H.map Complex.ofReal).schurFluctuation 1 zr k - zr - sM ≠ 0 := fun h0 ↦ by
      rw [h0, inv_zero] at hG_eq; exact hG_ne hG_eq
    calc (H.map Complex.ofReal).schurFluctuation 1 zr k * G k k
        = ((H.map Complex.ofReal).schurFluctuation 1 zr k - zr - sM) * G k k + (sM + zr) * G k k :=
          by ring
      _ = 1 + (sM + zr) * G k k := by rw [hG_eq, mul_inv_cancel₀ hden_ne]
      _ = (sM + zr) * G k k + 1 := add_comm _ _
  have hpt_row (k : Fin n) :
      ‖(H.map Complex.ofReal).schurFluctuation 1 zr k * G k k‖ ≤
        (1 / 60000 : ℝ) * D k +
          (if k ∈ badSet then (4198401 : ℝ) else 0) +
          2050 * ∑ u ∈ Finset.Ico (r + 4) J,
            (if 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k then 256 * ((2 : ℝ) ^ u * η₀ / ηr) else 0) := by
    have htail_nn : 0 ≤ ∑ u ∈ Finset.Ico (r + 4) J,
        (if 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k then 256 * ((2 : ℝ) ^ u * η₀ / ηr) else 0) :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    by_cases hk : k ∈ badSet
    · simp only [hk, ↓reduceIte]
      rw [hrow_id k]
      have h1 : ‖(sM + zr) * G k k + 1‖ ≤ 2050 * D k + 1 := by
        calc ‖(sM + zr) * G k k + 1‖
            ≤ ‖(sM + zr) * G k k‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = ‖sM + zr‖ * ‖G k k‖ + 1 := by rw [norm_mul, norm_one]
          _ ≤ 2050 * D k + 1 := add_le_add
              (mul_le_mul hsM_z_norm (hG_le_D k) (norm_nonneg _) (by positivity)) le_rfl
      have h2 := mul_le_mul_of_nonneg_left (hD_pt k) (by norm_num : (0 : ℝ) ≤ 2050)
      linarith [hD_nn k]
    · simp only [hk, ↓reduceIte, add_zero]
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hk
      have hfl_le : ‖(H.map Complex.ofReal).schurFluctuation 1 zr k‖ ≤ 1 / 60000 := by
        have hinv_le : ((n : ℝ) * ηr)⁻¹ ≤ 1 / 120000 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          exact (by norm_num : ((1 : ℝ) / 120000)⁻¹ = 120000).trans_le hKr_ge
        linarith [(schur_minor_deterministic_bounds hH k hηr_pos).2.2.2, hk.1, hk.2]
      rw [norm_mul]
      have hmul : ‖(H.map Complex.ofReal).schurFluctuation 1 zr k‖ * ‖G k k‖ ≤
          (1 / 60000 : ℝ) * D k :=
        mul_le_mul hfl_le (hG_le_D k) (norm_nonneg _) (by positivity)
      linarith
  have hres_le : ‖semicircleResidual 0 1 zr sM‖ ≤ 1 / 10 := by
    rw [hres_eq, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum1 : ‖∑ k : Fin n, (H.map Complex.ofReal).schurFluctuation 1 zr k * G k k‖ ≤
        (1 / 60000 : ℝ) * (∑ k : Fin n, D k) +
          (4198401 : ℝ) * (badSet.card : ℝ) +
          2050 * ∑ k : Fin n, ∑ u ∈ Finset.Ico (r + 4) J,
            (if 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k then
              256 * ((2 : ℝ) ^ u * η₀ / ηr) else 0) := by
      refine (norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun k _ ↦ hpt_row k).trans_eq ?_)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    have hdiv := mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hn_pos.le)
    have hrw : ((n : ℝ)⁻¹) * ((1 / 60000 : ℝ) * (∑ k : Fin n, D k) +
          (4198401 : ℝ) * (badSet.card : ℝ) +
          2050 * ∑ k : Fin n, ∑ u ∈ Finset.Ico (r + 4) J,
            (if 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k then
              256 * ((2 : ℝ) ^ u * η₀ / ηr) else 0)) =
        (1 / 60000 : ℝ) * (((n : ℝ)⁻¹) * ∑ k : Fin n, D k) +
          (4198401 : ℝ) * (((n : ℝ)⁻¹) * (badSet.card : ℝ)) +
          2050 * (((n : ℝ)⁻¹) * ∑ k : Fin n, ∑ u ∈ Finset.Ico (r + 4) J,
            (if 128 * ((2 : ℝ) ^ u * η₀ / ηr) < D k then
              256 * ((2 : ℝ) ^ u * η₀ / ηr) else 0)) := by ring
    rw [hrw] at hdiv
    have hbad_div : ((n : ℝ)⁻¹) * (badSet.card : ℝ) ≤ 1 / 200000000 := by
      have hm := mul_le_mul_of_nonneg_left hbad_card (inv_nonneg.mpr hn_pos.le)
      dsimp only [badSet, ηr, n] at hm ⊢
      rwa [show ((n : ℝ)⁻¹) * ((n : ℝ) / 200000000) = 1 / 200000000 by field_simp [hn_pos.ne']]
        at hm
    linarith
  have hsM_im_nn : 0 ≤ sM.im := by
    have him : sM.im = ((n : ℝ)⁻¹) * G.trace.im := by
      dsimp only [sM, symmNormTr, G]
      rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
    rw [him]
    exact mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (im_trace_inv_map_ofReal_sub_I_smul_doubling hH hηr_pos).2.2
  exact (semicircle_imag_axis_bounds hηr_pos (by linarith)).2.2.2 sM hsM_im_nn |>.trans hres_le

end DeterministicBackwardStep

/-! ### 2. Probabilistic dyadic backward induction and unconditional undercrowding -/

section DyadicUndercrowding

open Complex MeasureTheory TauCeti.Probability

private abbrev dyadicInvEvent {Ω : Type*} {d : ℕ} (H : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (η₀ : ℝ) (J m : ℕ) : Set Ω :=
  {ω | (∀ s ∈ Finset.Icc m J,
      ‖symmNormTr (H ω) ((2 : ℝ) ^ s * η₀) -
        resolventTransform (semicircleReal 0 1)
          ((((2 : ℝ) ^ s * η₀ : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 10) ∧
    (∀ s ∈ Finset.Icc (m + 3) J,
      ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ s * η₀) / 16 ≤
        ((Finset.filter (fun i : Fin (d + 1) ↦
          (H ω).toEuclideanLin.singularValues i < (2 : ℝ) ^ s * η₀) Finset.univ).card : ℝ))}

private lemma measurable_matrix_entry_aux {d : ℕ} {α : Type*} [MeasurableSpace α] (a b : Fin d) :
    Measurable (fun M : Matrix (Fin d) (Fin d) α ↦ M a b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

private lemma measurable_inv_matrix_complex_aux {d : ℕ} :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹) := by
  have hdet : Measurable (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.det) :=
    continuous_id.matrix_det.measurable
  have hadj : Measurable (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  rw [show (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact (measurable_inv.comp hdet).smul hadj

private lemma measureReal_card_filter_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {E : Fin n → Set Ω}
    [∀ ω, DecidablePred (fun k ↦ ω ∈ E k)]
    (hE : ∀ k, MeasurableSet (E k)) {α b : ℝ} (hα : 0 < α) (hb : ∀ k, P.real (E k) ≤ b) :
    P.real {ω | (n : ℝ) * α <
        ((Finset.filter (fun k : Fin n ↦ ω ∈ E k) Finset.univ).card : ℝ)} ≤
      α⁻¹ * b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let S : Ω → ℝ := fun ω ↦ ∑ k : Fin n, (E k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hS_eq (ω : Ω) :
      ((Finset.filter (fun k : Fin n ↦ ω ∈ E k) Finset.univ).card : ℝ) = S ω := by
    simp only [S, Set.indicator_apply, Finset.sum_boole]
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.indicator (hE k)
  have hsum_int_bd (s : Finset (Fin n)) :
      Integrable (fun ω ↦ ∑ k ∈ s, (E k).indicator (fun _ ↦ (1 : ℝ)) ω) P ∧
        (∫ ω, (∑ k ∈ s, (E k).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P) ≤ (s.card : ℝ) * b := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have ha_int : Integrable ((E a).indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator (hE a)
      rw [show (fun ω ↦ ∑ k ∈ insert a s, (E k).indicator (fun _ ↦ (1 : ℝ)) ω) =
        fun ω ↦ (E a).indicator (fun _ ↦ (1 : ℝ)) ω +
          ∑ k ∈ s, (E k).indicator (fun _ ↦ (1 : ℝ)) ω from funext fun _ ↦ Finset.sum_insert ha]
      refine ⟨ha_int.add ih.1, ?_⟩
      have hadd := integral_add ha_int ih.1
      have hind_a := integral_indicator_const (μ := P) (1 : ℝ) (hE a)
      simp only [smul_eq_mul, mul_one] at hadd hind_a ⊢
      rw [hadd, hind_a, Finset.card_insert_of_notMem ha]; push_cast; linarith [hb a, ih.2]
  have hS_int : Integrable S P := (hsum_int_bd Finset.univ).1
  let F : Set Ω := {ω | (n : ℝ) * α < S ω}
  have hF_meas : MeasurableSet F := measurableSet_lt measurable_const hS_meas
  have hpt (ω : Ω) : F.indicator (fun _ ↦ (n : ℝ) * α) ω ≤ S ω := by
    by_cases hω : ω ∈ F
    · rw [Set.indicator_of_mem hω]; exact hω.le
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hint1 := integral_mono ((integrable_const ((n : ℝ) * α)).indicator hF_meas) hS_int hpt
  rw [integral_indicator_const _ hF_meas, smul_eq_mul, mul_comm (P.real F)] at hint1
  have hint2 : ∫ ω, S ω ∂P ≤ (n : ℝ) * b := by simpa using (hsum_int_bd Finset.univ).2
  have hmul : ((n : ℝ) * α) * P.real F ≤ (n : ℝ) * b := hint1.trans hint2
  rw [show {ω | (n : ℝ) * α < ((Finset.filter (fun k : Fin n ↦ ω ∈ E k) Finset.univ).card : ℝ)} =
    F by ext ω; simp [F, hS_eq]]
  exact (le_inv_mul_iff₀ hα).mpr ((mul_le_mul_iff_right₀ hn_pos).mp (by linarith))

private lemma two_pow_ge_three_mul_add_one {m : ℕ} (hm : 4 ≤ m) : 3 * m + 1 ≤ 2 ^ m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction j with
  | zero => norm_num
  | succ j ih =>
    have := ih (by omega); rw [show 4 + (j + 1) = (4 + j) + 1 by omega, pow_succ]; omega

private def dyadicStepRate (B : ℝ) : ℝ := ((240000 : ℝ) ^ 2 * 16416 * (32 * B ^ 2) ^ 2)⁻¹

private lemma dyadicStepRate_pos {B : ℝ} (hB : 0 < B) : 0 < dyadicStepRate B := by
  rw [dyadicStepRate]; positivity

private lemma dyadicStepRate_bounds {B : ℝ} (hB2 : (1 / 2 : ℝ) ≤ B ^ 2) :
    dyadicStepRate B ≤ ((240000 : ℝ) ^ 2 * 64 * B ^ 2)⁻¹ ∧
      2 * dyadicStepRate B ≤ 1 / (132096 * (32 * B ^ 2) ^ 2) := by
  have hB2_pos : 0 < B ^ 2 := by linarith
  rw [dyadicStepRate]; refine ⟨?_, ?_⟩
  · rw [inv_le_inv₀ (by positivity) (by positivity)]
    have hB4 : 64 * B ^ 2 ≤ 16416 * (32 * B ^ 2) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hB2 hB2_pos.le]
    calc (240000 : ℝ) ^ 2 * 64 * B ^ 2 = (240000 : ℝ) ^ 2 * (64 * B ^ 2) := by ring
      _ ≤ (240000 : ℝ) ^ 2 * (16416 * (32 * B ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hB4 (sq_nonneg _)
      _ = (240000 : ℝ) ^ 2 * 16416 * (32 * B ^ 2) ^ 2 := by ring
  · rw [show 2 * ((240000 : ℝ) ^ 2 * 16416 * (32 * B ^ 2) ^ 2)⁻¹ =
      2 / ((240000 : ℝ) ^ 2 * 16416 * (32 * B ^ 2) ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_assoc (2 : ℝ) 132096 ((32 * B ^ 2) ^ 2)).symm.trans_le
      ((mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) * 132096 ≤ (240000 : ℝ) ^ 2 * 16416)
        (sq_nonneg _)).trans_eq (by ring))

private lemma backward_step_fiber_events {Ω : Type*} [MeasurableSpace Ω] {d r J : ℕ}
    (hrJ : r + 4 ≤ J) {A : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {μ : Measure ℝ}
    {P : Measure Ω} {B η₀ : ℝ} (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B)
    (hη₀ : 0 < η₀) (hηJ_le : (2 : ℝ) ^ J * η₀ ≤ 1 / 10)
    (hKr_ge : 120000 ≤ ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * η₀)) :
    ∃ (E_bad : Fin (d + 1) → Set Ω) (E_diag : ℕ → Fin (d + 1) → Set Ω),
      (∀ k, MeasurableSet (E_bad k)) ∧
      (∀ k, P.real (E_bad k) ≤
        6 * Real.exp (-(dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * η₀))))) ∧
      (∀ u k, MeasurableSet (E_diag u k)) ∧
      (∀ u ∈ Finset.Icc (r + 4) J, ∀ k, P.real (E_diag u k) ≤
        2 * Real.exp (-(2 * dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ u * η₀))))) ∧
      (∀ ω ∈ dyadicInvEvent (fun ω' ↦ (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ • A ω') η₀ J (r + 1),
        let Hω := (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ • A ω
        let ηr := (2 : ℝ) ^ r * η₀
        (∀ k, ((1 / 240000 : ℝ) < |Hω k k| ∨
          (1 / 240000 : ℝ) < ‖minorQuadAt Hω k ηr -
            (((d + 1 : ℕ) : ℂ)⁻¹) * (symmRes (Hω.submatrix k.succAbove k.succAbove) ηr).trace‖) →
          ω ∈ E_bad k) ∧
        (∀ u k, 128 * ((2 : ℝ) ^ u * η₀ / ηr) < minorDiagInvAt Hω k ηr → ω ∈ E_diag u k)) := by
  let n : ℕ := d + 1
  let H : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • A ω
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := by positivity
  have hB_pos : 0 < B := hμ.pos_bound
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  obtain ⟨hc_diag_bd, hc_proj_bd⟩ := dyadicStepRate_bounds hB2_ge
  let η : ℕ → ℝ := fun s ↦ (2 : ℝ) ^ s * η₀
  have hη_pos (s : ℕ) : 0 < η s := by dsimp only [η]; positivity
  let Kr : ℝ := (n : ℝ) * η r
  have hKr_le_n : Kr ≤ n := mul_le_of_le_one_right hn_pos.le
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega : r ≤ J)) hη₀.le).trans
      (hηJ_le.trans (by norm_num)))
  let minorB : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ (Real.sqrt (n : ℝ))⁻¹ • y
  have hminorB_meas : Measurable minorB := measurable_id.const_smul (Real.sqrt (n : ℝ))⁻¹
  let minorGood : Set (Matrix (Fin d) (Fin d) ℝ) :=
    {y | y.IsSymm ∧ ((n : ℝ)⁻¹) * (symmRes (minorB y) (η r)).trace.im ≤ 4 ∧
      ∀ s ∈ Finset.Icc (r + 4) J, (n : ℝ) * η s / 32 ≤
        ((Finset.filter (fun j : Fin d ↦ (minorB y).toEuclideanLin.singularValues j < η s)
          Finset.univ).card : ℝ)}
  have hminorGood_meas : MeasurableSet minorGood := by
    classical
    have hsym : MeasurableSet {y : Matrix (Fin d) (Fin d) ℝ | y.IsSymm} := by
      rw [show {y : Matrix (Fin d) (Fin d) ℝ | y.IsSymm} = ⋂ a : Fin d, ⋂ b : Fin d,
          {y : Matrix (Fin d) (Fin d) ℝ | y a b = y b a} from by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h a b ↦ (h.apply a b).symm, fun h ↦ by ext a b; exact (h a b).symm⟩]
      exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
        measurableSet_eq_fun (measurable_matrix_entry_aux a b) (measurable_matrix_entry_aux b a)
    have hinv_m : Measurable (fun y : Matrix (Fin d) (Fin d) ℝ ↦ symmRes (minorB y) (η r)) :=
      measurable_inv_matrix_complex_aux.comp ((measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr
        fun b ↦ Complex.continuous_ofReal.measurable.comp
          ((measurable_matrix_entry_aux a b).comp hminorB_meas)).sub measurable_const)
    have htr_m : Measurable (fun y : Matrix (Fin d) (Fin d) ℝ ↦
        ((n : ℝ)⁻¹) * (symmRes (minorB y) (η r)).trace.im) :=
      measurable_const.mul (Complex.continuous_im.measurable.comp
        (Finset.measurable_sum Finset.univ fun a _ ↦ (measurable_matrix_entry_aux a a).comp hinv_m))
    have hcnt (s : ℕ) : Measurable (fun y : Matrix (Fin d) (Fin d) ℝ ↦
        ((Finset.filter (fun j : Fin d ↦ (minorB y).toEuclideanLin.singularValues j < η s)
          Finset.univ).card : ℝ)) := by
      have heq : (fun y : Matrix (Fin d) (Fin d) ℝ ↦
          ((Finset.filter (fun j : Fin d ↦ (minorB y).toEuclideanLin.singularValues j < η s)
            Finset.univ).card : ℝ)) =
          fun y ↦ ∑ j : Fin d,
            {y' : Matrix (Fin d) (Fin d) ℝ |
              (minorB y').toEuclideanLin.singularValues j < η s}.indicator (fun _ ↦ (1 : ℝ)) y := by
        ext y; simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator
        (measurableSet_lt ((Matrix.measurable_singularValues_apply j.1).comp hminorB_meas)
          measurable_const)
    have hall : MeasurableSet {y : Matrix (Fin d) (Fin d) ℝ | ∀ s ∈ Finset.Icc (r + 4) J,
        (n : ℝ) * η s / 32 ≤
          ((Finset.filter (fun j : Fin d ↦ (minorB y).toEuclideanLin.singularValues j < η s)
            Finset.univ).card : ℝ)} := by
      rw [show {y : Matrix (Fin d) (Fin d) ℝ | ∀ s ∈ Finset.Icc (r + 4) J, _} =
          ⋂ s ∈ Finset.Icc (r + 4) J, {y | (n : ℝ) * η s / 32 ≤
            ((Finset.filter (fun j : Fin d ↦ (minorB y).toEuclideanLin.singularValues j < η s)
              Finset.univ).card : ℝ)} by ext y; simp]
      exact Finset.measurableSet_biInter _ fun s _ ↦ measurableSet_le measurable_const (hcnt s)
    exact hsym.inter ((measurableSet_le htr_m measurable_const).inter hall)
  let Y : Fin n → Ω → Matrix (Fin d) (Fin d) ℝ := fun k ω ↦ (A ω).submatrix k.succAbove k.succAbove
  let Z : Fin n → Ω → Fin d → ℝ := fun k ω j ↦ A ω (k.succAbove j) k
  have hmem_minor (ω : Ω) (hω : ω ∈ dyadicInvEvent H η₀ J (r + 1)) (k : Fin n) :
      Y k ω ∈ minorGood := by
    have hH_symm : (H ω).IsSymm := by ext a b; simp [H, (hA.isSymm ω).apply a b]
    have hmin_eq : minorB (Y k ω) = (H ω).submatrix k.succAbove k.succAbove := by
      ext a b; simp [minorB, Y, H]
    refine ⟨(hA.submatrix_principal k).1.isSymm ω, ?_, fun s hs ↦ ?_⟩
    · rw [hmin_eq]
      have hr1_mem : r + 1 ∈ Finset.Icc (r + 1) J := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hsc_r1 := semicircle_imag_axis_bounds (hη_pos (r + 1)) (by
        have : η (r + 1) ≤ η J := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (by omega)) hη₀.le
        linarith)
      have hm_H : (symmNormTr (H ω) (η (r + 1))).im ≤ 11 / 10 := by
        have hd := (le_abs_self _).trans (Complex.abs_im_le_norm (symmNormTr (H ω) (η (r + 1)) -
          resolventTransform (semicircleReal 0 1) ((η (r + 1) : ℂ) * Complex.I)))
        rw [Complex.sub_im] at hd; linarith [hsc_r1.2.1, hω.1 (r + 1) hr1_mem]
      have hdiff := (schur_minor_deterministic_bounds hH_symm k (hη_pos (r + 1))).2.2.1
      have hKr1_inv : ((n : ℝ) * η (r + 1))⁻¹ ≤ 1 / 120000 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have : η r ≤ η (r + 1) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.le_succ r)) hη₀.le
        linarith [mul_le_mul_of_nonneg_left this hn_pos.le, hKr_ge]
      have hm_min_r1 : ((n : ℝ)⁻¹) *
          (symmRes ((H ω).submatrix k.succAbove k.succAbove) (η (r + 1))).trace.im ≤ 2 := by
        have hd := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hdiff
        rw [Complex.sub_im, show (((n : ℂ)⁻¹) *
            (symmRes ((H ω).submatrix k.succAbove k.succAbove) (η (r + 1))).trace).im =
            ((n : ℝ)⁻¹) * (symmRes ((H ω).submatrix k.succAbove k.succAbove)
              (η (r + 1))).trace.im by
          rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]]
          at hd
        linarith
      have hdoub := (im_trace_inv_map_ofReal_sub_I_smul_doubling
        (hH_symm.submatrix k.succAbove) (hη_pos r)).2.1
      rw [show 2 * η r = η (r + 1) by dsimp only [η]; rw [pow_succ]; ring] at hdoub
      linarith [mul_le_mul_of_nonneg_left hdoub (inv_nonneg.mpr hn_pos.le)]
    · rw [hmin_eq]
      have hinter_r : ((Finset.filter (fun i : Fin n ↦ (H ω).toEuclideanLin.singularValues i < η s)
          Finset.univ).card : ℝ) ≤
          ((Finset.filter (fun j : Fin d ↦
            ((H ω).submatrix k.succAbove k.succAbove).toEuclideanLin.singularValues j < η s)
            Finset.univ).card : ℝ) + 1 := by
        exact_mod_cast hH_symm.card_singularValues_lt_le_succAbove_add_one k (η s)
      have hrs : r ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
      have hη_le : η r ≤ η s := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hrs) hη₀.le
      linarith [hω.2 s hs, mul_le_mul_of_nonneg_left hη_le hn_pos.le, hKr_ge]
  let quadDiffPair : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) → ℂ := fun p ↦
    star (fun j : Fin d ↦ (((Real.sqrt (n : ℝ))⁻¹ * p.2 j : ℝ) : ℂ)) ⬝ᵥ
      (symmRes (minorB p.1) (η r) *ᵥ
        fun j : Fin d ↦ (((Real.sqrt (n : ℝ))⁻¹ * p.2 j : ℝ) : ℂ)) -
      ((n : ℂ)⁻¹) * (symmRes (minorB p.1) (η r)).trace
  let diagInvPair : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) → ℝ := fun p ↦
    (η r + (star (fun j : Fin d ↦ (((Real.sqrt (n : ℝ))⁻¹ * p.2 j : ℝ) : ℂ)) ⬝ᵥ
      (symmRes (minorB p.1) (η r) *ᵥ
        fun j : Fin d ↦ (((Real.sqrt (n : ℝ))⁻¹ * p.2 j : ℝ) : ℂ))).im)⁻¹
  have hpair_meas : Measurable quadDiffPair ∧ Measurable diagInvPair := by
    have hinv : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
        symmRes (minorB p.1) (η r)) :=
      measurable_inv_matrix_complex_aux.comp ((measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr
        fun b ↦ Complex.continuous_ofReal.measurable.comp
          (((measurable_matrix_entry_aux a b).comp hminorB_meas).comp measurable_fst)).sub
        measurable_const)
    have hv : ∀ j : Fin d, Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
        (((Real.sqrt (n : ℝ))⁻¹ * p.2 j : ℝ) : ℂ)) := fun j ↦
      Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))
    have hdot : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
        star (fun j : Fin d ↦ (((Real.sqrt (n : ℝ))⁻¹ * p.2 j : ℝ) : ℂ)) ⬝ᵥ
          (symmRes (minorB p.1) (η r) *ᵥ
            fun j : Fin d ↦ (((Real.sqrt (n : ℝ))⁻¹ * p.2 j : ℝ) : ℂ))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      exact Finset.measurable_sum Finset.univ fun a _ ↦
        (continuous_star.measurable.comp (hv a)).mul
          (Finset.measurable_sum Finset.univ fun b _ ↦
            ((measurable_matrix_entry_aux a b).comp hinv).mul (hv b))
    have htr : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
        ((n : ℂ)⁻¹) * (symmRes (minorB p.1) (η r)).trace) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun a _ ↦
        (measurable_matrix_entry_aux a a).comp hinv)
    exact ⟨hdot.sub htr,
      measurable_inv.comp (measurable_const.add (Complex.continuous_im.measurable.comp hdot))⟩
  let E_bad : Fin n → Set Ω := fun k ↦
    {ω | (1 / 240000 : ℝ) < |(Real.sqrt (n : ℝ))⁻¹ * A ω k k|} ∪
      {ω | Y k ω ∈ minorGood ∧ (1 / 240000 : ℝ) < ‖quadDiffPair (Y k ω, Z k ω)‖}
  let E_diag : ℕ → Fin n → Set Ω := fun u k ↦
    {ω | Y k ω ∈ minorGood ∧ 128 * (η u / η r) < diagInvPair (Y k ω, Z k ω)}
  refine ⟨E_bad, E_diag, fun k ↦ ?_, fun k ↦ ?_, fun u k ↦ ?_, fun u hu k ↦ ?_,
    fun ω hω ↦ ⟨fun k hk ↦ ?_, fun u k hk ↦ ?_⟩⟩
  · obtain ⟨hY_l, hZ_l, _⟩ := hA.submatrix_principal k
    exact (measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (measurable_const.mul ((measurable_matrix_entry_aux k k).comp hA.measurable)))).union
      ((hminorGood_meas.preimage hY_l.measurable).inter
        ((measurableSet_lt measurable_const hpair_meas.1.norm).preimage
          (hY_l.measurable.prodMk hZ_l.measurable)))
  · obtain ⟨hY_l, hZ_l, hind⟩ := hA.submatrix_principal k
    have hdiag_prob : P.real {ω | (1 / 240000 : ℝ) < |(Real.sqrt (n : ℝ))⁻¹ * A ω k k|} ≤
        2 * Real.exp (-(dyadicStepRate B * Kr)) := by
      set K_mgf : ℝ≥0 := ⟨32 * B ^ 2, by positivity⟩
      have hsubg : HasSubgaussianMGF (fun ω ↦ A ω k k) K_mgf P :=
        ((HasLaw.isSubgaussianUnitVar_iff (hA.hasLaw k k)).mpr hμ).hasSubgaussianMGF
      have hsub : {ω | (1 / 240000 : ℝ) < |(Real.sqrt (n : ℝ))⁻¹ * A ω k k|} ⊆
          {ω | Real.sqrt (n : ℝ) / 240000 ≤ A ω k k} ∪
            {ω | Real.sqrt (n : ℝ) / 240000 ≤ -(A ω k k)} := by
        intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hω
        exact le_abs.mp (by linarith [(lt_inv_mul_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp hω])
      have h1 := hsubg.measure_ge_le (ε := Real.sqrt (n : ℝ) / 240000) (by positivity)
      have h2 : P.real {ω | Real.sqrt (n : ℝ) / 240000 ≤ -(A ω k k)} ≤
          Real.exp (-(Real.sqrt (n : ℝ) / 240000) ^ 2 / (2 * (K_mgf : ℝ))) :=
        hsubg.neg.measure_ge_le (ε := Real.sqrt (n : ℝ) / 240000) (by positivity)
      have hexp : Real.exp (-(Real.sqrt (n : ℝ) / 240000) ^ 2 / (2 * (K_mgf : ℝ))) ≤
          Real.exp (-(dyadicStepRate B * Kr)) := by
        refine Real.exp_le_exp.mpr ?_
        have hlhs : (Real.sqrt (n : ℝ) / 240000) ^ 2 / (2 * (K_mgf : ℝ)) =
            ((240000 : ℝ) ^ 2 * 64 * B ^ 2)⁻¹ * (n : ℝ) := by
          rw [div_pow, Real.sq_sqrt hn_pos.le, show (K_mgf : ℝ) = 32 * B ^ 2 from rfl]
          field_simp [hB_pos.ne']; ring
        have hprod := mul_le_mul hc_diag_bd hKr_le_n (by positivity) (by positivity)
        rw [neg_div, hlhs]; linarith
      exact (measureReal_mono hsub (measure_ne_top P _)).trans
        ((measureReal_union_le _ _).trans (by linarith))
    have hquad_prob : P.real {ω | Y k ω ∈ minorGood ∧
        (1 / 240000 : ℝ) < ‖quadDiffPair (Y k ω, Z k ω)‖} ≤
        4 * Real.exp (-(dyadicStepRate B * Kr)) := by
      refine hind.measureReal_inter_le hY_l.measurable hZ_l.measurable hminorGood_meas
        (measurableSet_lt measurable_const hpair_meas.1.norm) (by positivity) fun y hy ↦ ?_
      have hy_symm : (minorB y).IsSymm := by ext a b; simp [minorB, hy.1.apply a b]
      refine (HasColEntryLaw.measureReal_schurQuad_sub_minorTrace_gt_le (n := n) (by omega)
        hZ_l hμ hy_symm (hη_pos r) (by norm_num) (by norm_num) hy.2.1).trans_eq ?_
      congr 2; rw [dyadicStepRate]; dsimp only [Kr]; ring
    exact (measureReal_union_le _ _).trans (by linarith)
  · obtain ⟨hY_l, hZ_l, _⟩ := hA.submatrix_principal k
    exact (hminorGood_meas.preimage hY_l.measurable).inter
      ((measurableSet_lt measurable_const hpair_meas.2).preimage
        (hY_l.measurable.prodMk hZ_l.measurable))
  · obtain ⟨hY_l, hZ_l, hind⟩ := hA.submatrix_principal k
    have hrs : r ≤ u := by have := (Finset.mem_Icc.mp hu).1; omega
    have hη_le : η r ≤ η u := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hrs) hη₀.le
    have hKu_ge : 32 ≤ (n : ℝ) * η u := by
      linarith [mul_le_mul_of_nonneg_left hη_le hn_pos.le, hKr_ge]
    refine hind.measureReal_inter_le hY_l.measurable hZ_l.measurable hminorGood_meas
      (measurableSet_lt measurable_const hpair_meas.2) (by positivity) fun y hy ↦ ?_
    have hy_symm : (minorB y).IsSymm := by ext a b; simp [minorB, hy.1.apply a b]
    refine (HasColEntryLaw.measureReal_schurDiag_gt_le (n := n) (by omega) hZ_l hμ hy_symm
      (hη_pos r) hη_le hKu_ge (hy.2.2 u hu)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hm := mul_le_mul_of_nonneg_right hc_proj_bd (by positivity : 0 ≤ (n : ℝ) * η u)
    linarith
  · rcases hk with h1 | h2
    · exact Or.inl (by dsimp only [H, n] at h1 ⊢; rwa [Matrix.smul_apply, smul_eq_mul] at h1)
    · refine Or.inr ⟨hmem_minor ω hω k, ?_⟩
      have hcol : (fun j : Fin d ↦ (((Real.sqrt (n : ℝ))⁻¹ * Z k ω j : ℝ) : ℂ)) =
          fun j : Fin d ↦ (H ω (k.succAbove j) k : ℂ) := by ext j; simp [H, Z]
      have hmin : minorB (Y k ω) = (H ω).submatrix k.succAbove k.succAbove := by
        ext a b; simp [H, Y, minorB]
      dsimp only [quadDiffPair]; rw [hcol, hmin]; exact h2
  · refine ⟨hmem_minor ω hω k, ?_⟩
    have hcol : (fun j : Fin d ↦ (((Real.sqrt (n : ℝ))⁻¹ * Z k ω j : ℝ) : ℂ)) =
        fun j : Fin d ↦ (H ω (k.succAbove j) k : ℂ) := by ext j; simp [H, Z]
    have hmin : minorB (Y k ω) = (H ω).submatrix k.succAbove k.succAbove := by
      ext a b; simp [H, Y, minorB]
    dsimp only [diagInvPair]; rw [hcol, hmin]; exact hk

private lemma measureReal_backward_step_le {Ω : Type*} [MeasurableSpace Ω] {d r J : ℕ}
    (hrJ : r + 4 ≤ J) {A : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {μ : Measure ℝ}
    {P : Measure Ω} {B η₀ : ℝ} (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B)
    (hη₀ : 0 < η₀) (hηJ_le : (2 : ℝ) ^ J * η₀ ≤ 1 / 10)
    (hKr_ge : 120000 ≤ ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * η₀))
    (hcKr_ge : 1 ≤ dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * η₀)))
    (hKJ_log : 4 * max 1 (Real.log (d + 1 : ℕ)) ≤
      dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ J * η₀))) :
    P.real (dyadicInvEvent (fun ω ↦ (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ • A ω) η₀ J (r + 1) \
        dyadicInvEvent (fun ω ↦ (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ • A ω) η₀ J r) ≤
      1400000000 * Real.exp (-(dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * η₀)))) := by
  classical
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  have hc_pos : 0 < dyadicStepRate B := dyadicStepRate_pos hμ.pos_bound
  let H : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun ω ↦ (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ • A ω
  let η : ℕ → ℝ := fun s ↦ (2 : ℝ) ^ s * η₀; let Kr : ℝ := ((d + 1 : ℕ) : ℝ) * η r
  obtain ⟨E_bad, E_diag, hE_bad_meas, hE_bad_prob, hE_diag_meas, hE_diag_prob, himpl⟩ :=
    backward_step_fiber_events hrJ hA hμ hη₀ hηJ_le hKr_ge
  let setA : Set Ω := {ω | ((d + 1 : ℕ) : ℝ) * (1 / 200000000 : ℝ) <
    ((Finset.filter (fun k : Fin (d + 1) ↦ ω ∈ E_bad k) Finset.univ).card : ℝ)}
  let setB : Set Ω := ⋃ k : Fin (d + 1), E_diag J k
  let setC : Set Ω := ⋃ u ∈ Finset.Ico (r + 4) J,
    {ω | ((d + 1 : ℕ) : ℝ) * ((1 / 40000000 : ℝ) * (1 / 4 : ℝ) ^ (u - r)) <
      ((Finset.filter (fun k : Fin (d + 1) ↦ ω ∈ E_diag u k) Finset.univ).card : ℝ)}
  have hA_prob : P.real setA ≤ 1200000000 * Real.exp (-(dyadicStepRate B * Kr)) :=
    (measureReal_card_filter_gt_le (by omega) hE_bad_meas (α := 1 / 200000000)
      (b := 6 * Real.exp (-(dyadicStepRate B * Kr))) (by norm_num) hE_bad_prob).trans_eq (by ring)
  have hB_prob : P.real setB ≤ 2 * Real.exp (-(dyadicStepRate B * Kr)) := by
    have hJ_mem : J ∈ Finset.Icc (r + 4) J := Finset.mem_Icc.mpr ⟨hrJ, le_rfl⟩
    have hunion : P.real setB ≤ ((d + 1 : ℕ) : ℝ) *
        (2 * Real.exp (-(2 * dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * η J)))) := by
      dsimp only [η]
      exact (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun k _ ↦
        hE_diag_prob J hJ_mem k).trans_eq (by simp))
    have hlog_le : Real.log (d + 1 : ℕ) ≤ dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * η J) := by
      linarith [le_max_right (1 : ℝ) (Real.log (d + 1 : ℕ)),
        show (0 : ℝ) ≤ max 1 (Real.log (d + 1 : ℕ)) by positivity]
    have hKr_le_KJ : dyadicStepRate B * Kr ≤ dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * η J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega : r ≤ J)) hη₀.le)
        hn_pos.le) hc_pos.le
    have hexp_n : 2 * (((d + 1 : ℕ) : ℝ) *
          Real.exp (-(2 * dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * η J)))) =
        2 * Real.exp (Real.log (d + 1 : ℕ) -
          2 * dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * η J)) := by
      conv_lhs =>
        rw [show ((d + 1 : ℕ) : ℝ) *
          Real.exp (-(2 * dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * η J))) =
          Real.exp (Real.log (d + 1 : ℕ)) *
            Real.exp (-(2 * dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * η J))) by
          rw [Real.exp_log hn_pos]]
      rw [← Real.exp_add, sub_eq_add_neg]
    exact (hunion.trans_eq (by ring)).trans ((le_of_eq hexp_n).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two))
  have hC_prob : P.real setC ≤ 160000000 * Real.exp (-(dyadicStepRate B * Kr)) := by
    have hu_prob (u : ℕ) (hu : u ∈ Finset.Ico (r + 4) J) :
        P.real {ω | ((d + 1 : ℕ) : ℝ) * ((1 / 40000000 : ℝ) * (1 / 4 : ℝ) ^ (u - r)) <
          ((Finset.filter (fun k : Fin (d + 1) ↦ ω ∈ E_diag u k) Finset.univ).card : ℝ)} ≤
          80000000 * (1 / 2 : ℝ) ^ (u - r) * Real.exp (-(dyadicStepRate B * Kr)) := by
      have hu_icc : u ∈ Finset.Icc (r + 4) J :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hu).1, (Finset.mem_Ico.mp hu).2.le⟩
      have hm_ge4 : 4 ≤ u - r := by have := (Finset.mem_Ico.mp hu).1; omega
      let m : ℕ := u - r
      have hmarkov := measureReal_card_filter_gt_le (by omega) (hE_diag_meas u)
        (α := (1 / 40000000 : ℝ) * (1 / 4 : ℝ) ^ m)
        (b := 2 * Real.exp (-(2 * dyadicStepRate B * (((d + 1 : ℕ) : ℝ) * η u)))) (by positivity)
        (hE_diag_prob u hu_icc)
      have hinv_α : ((1 / 40000000 : ℝ) * (1 / 4 : ℝ) ^ m)⁻¹ = 40000000 * (4 : ℝ) ^ m := by
        rw [mul_inv, ← inv_pow]; norm_num
      have hηu_eq : ((d + 1 : ℕ) : ℝ) * η u = (2 : ℝ) ^ m * Kr := by
        dsimp only [η, Kr, m]
        rw [show (2 : ℝ) ^ u = (2 : ℝ) ^ (u - r) * (2 : ℝ) ^ r by
          rw [← pow_add, Nat.sub_add_cancel (by omega : r ≤ u)]]; ring
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4m : (4 : ℝ) ^ m ≤ Real.exp (2 * (m : ℝ)) := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
          exact (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ zero_le_two he2 2)
        exact (pow_le_pow_left₀ (by positivity) h4 m).trans_eq
          (by rw [← Real.exp_nat_mul]; ring_nf)
      have h2m_ge : (3 * (m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast two_pow_ge_three_mul_add_one hm_ge4
      have hexp_cmp : 2 * (m : ℝ) - 2 * dyadicStepRate B * ((2 : ℝ) ^ m * Kr) ≤
          -(m : ℝ) - dyadicStepRate B * Kr := by
        have h2 := mul_le_mul_of_nonneg_left hcKr_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
        have h3 : dyadicStepRate B * Kr ≤ (2 : ℝ) ^ m * (dyadicStepRate B * Kr) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
        linarith
      have hexp_half : Real.exp (-(m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
        rw [show Real.exp (-(m : ℝ)) = (Real.exp (-1)) ^ m by rw [← Real.exp_nat_mul]; ring_nf]
        refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ m
        rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos he2
      calc P.real {ω | ((d + 1 : ℕ) : ℝ) * ((1 / 40000000 : ℝ) * (1 / 4 : ℝ) ^ m) <
              ((Finset.filter (fun k : Fin (d + 1) ↦ ω ∈ E_diag u k) Finset.univ).card : ℝ)}
          ≤ (40000000 * (4 : ℝ) ^ m) *
              (2 * Real.exp (-(2 * dyadicStepRate B * ((2 : ℝ) ^ m * Kr)))) := by
            simpa only [hinv_α, hηu_eq] using hmarkov
        _ = 80000000 * ((4 : ℝ) ^ m *
              Real.exp (-(2 * dyadicStepRate B * ((2 : ℝ) ^ m * Kr)))) := by ring
        _ ≤ 80000000 * (Real.exp (2 * (m : ℝ)) *
              Real.exp (-(2 * dyadicStepRate B * ((2 : ℝ) ^ m * Kr)))) := by gcongr
        _ = 80000000 * Real.exp (2 * (m : ℝ) - 2 * dyadicStepRate B * ((2 : ℝ) ^ m * Kr)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ 80000000 * Real.exp (-(m : ℝ) - dyadicStepRate B * Kr) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_cmp) (by positivity)
        _ = 80000000 * Real.exp (-(m : ℝ)) * Real.exp (-(dyadicStepRate B * Kr)) := by
            rw [show -(m : ℝ) - dyadicStepRate B * Kr =
              -(m : ℝ) + -(dyadicStepRate B * Kr) by ring, Real.exp_add]; ring
        _ ≤ 80000000 * (1 / 2 : ℝ) ^ m * Real.exp (-(dyadicStepRate B * Kr)) := by gcongr
    have hgeom := sum_Ico_half_pow_le_two hrJ
    calc P.real setC
        ≤ 80000000 * (∑ u ∈ Finset.Ico (r + 4) J, (1 / 2 : ℝ) ^ (u - r)) *
            Real.exp (-(dyadicStepRate B * Kr)) :=
          ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hu_prob)).trans_eq
            (by simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul])
      _ ≤ 80000000 * 2 * Real.exp (-(dyadicStepRate B * Kr)) := by gcongr
      _ = 160000000 * Real.exp (-(dyadicStepRate B * Kr)) := by ring
  have hsub_step : dyadicInvEvent H η₀ J (r + 1) \ dyadicInvEvent H η₀ J r ⊆
      setA ∪ (setB ∪ setC) := by
    intro ω ⟨hω_r1, hω_not_r⟩; by_contra hnot
    obtain ⟨hnA, hnB, hnC⟩ : ω ∉ setA ∧ ω ∉ setB ∧ ω ∉ setC := by
      simpa only [Set.mem_union, not_or] using hnot
    apply hω_not_r
    obtain ⟨hbad_imp, hdiag_imp⟩ := himpl ω hω_r1
    have hH_symm : (H ω).IsSymm := by ext a b; simp [H, (hA.isSymm ω).apply a b]
    have hbad_le : ((Finset.filter (fun k : Fin (d + 1) ↦
        (1 / 240000 : ℝ) < |H ω k k| ∨ (1 / 240000 : ℝ) < ‖minorQuadAt (H ω) k (η r) -
          (((d + 1 : ℕ) : ℂ)⁻¹) *
            (symmRes ((H ω).submatrix k.succAbove k.succAbove) (η r)).trace‖)
        Finset.univ).card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / 200000000 := by
      have hsub_f : Finset.filter (fun k : Fin (d + 1) ↦
          (1 / 240000 : ℝ) < |H ω k k| ∨ (1 / 240000 : ℝ) < ‖minorQuadAt (H ω) k (η r) -
            (((d + 1 : ℕ) : ℂ)⁻¹) *
              (symmRes ((H ω).submatrix k.succAbove k.succAbove) (η r)).trace‖)
          Finset.univ ⊆ Finset.filter (fun k : Fin (d + 1) ↦ ω ∈ E_bad k) Finset.univ := fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_imp k (Finset.mem_filter.mp hk).2⟩
      have hcard : (_ : ℝ) ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub_f)
      have hnA' : ((Finset.filter (fun k : Fin (d + 1) ↦ ω ∈ E_bad k) Finset.univ).card : ℝ) ≤
          ((d + 1 : ℕ) : ℝ) * (1 / 200000000 : ℝ) := not_lt.mp hnA
      linarith
    have htop : ∀ k : Fin (d + 1), minorDiagInvAt (H ω) k (η r) ≤ 128 * (η J / η r) := fun k ↦ by
      by_contra hgt; exact hnB (Set.mem_iUnion.mpr ⟨k, hdiag_imp J k (not_le.mp hgt)⟩)
    have hmid : ∀ u ∈ Finset.Ico (r + 4) J,
        ((Finset.filter (fun k : Fin (d + 1) ↦ 128 * (η u / η r) < minorDiagInvAt (H ω) k (η r))
          Finset.univ).card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / 40000000 * (1 / 4 : ℝ) ^ (u - r) :=
      fun u hu ↦ by
        have hsub_u : Finset.filter (fun k : Fin (d + 1) ↦
            128 * (η u / η r) < minorDiagInvAt (H ω) k (η r)) Finset.univ ⊆
            Finset.filter (fun k : Fin (d + 1) ↦ ω ∈ E_diag u k) Finset.univ := fun k hk ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag_imp u k (Finset.mem_filter.mp hk).2⟩
        have hcard : (_ : ℝ) ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub_u)
        have hnCu : ((Finset.filter (fun k : Fin (d + 1) ↦ ω ∈ E_diag u k) Finset.univ).card : ℝ) ≤
            ((d + 1 : ℕ) : ℝ) * ((1 / 40000000 : ℝ) * (1 / 4 : ℝ) ^ (u - r)) :=
          not_lt.mp fun hlt ↦ hnC (Set.mem_biUnion hu hlt)
        linarith
    have hstep_r := backward_step_deterministic hrJ hH_symm hη₀ hηJ_le hKr_ge hbad_le htop hmid
    have hi_all : ∀ s ∈ Finset.Icc r J, ‖symmNormTr (H ω) (η s) -
        resolventTransform (semicircleReal 0 1) ((η s : ℂ) * Complex.I)‖ ≤ 1 / 10 := fun s hs ↦ by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hs).1 with rfl | hgt
      · exact hstep_r
      · exact hω_r1.1 s (Finset.mem_Icc.mpr ⟨hgt, (Finset.mem_Icc.mp hs).2⟩)
    refine ⟨hi_all, fun s hs ↦ ?_⟩
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hs).1 with rfl | hgt
    · have h8 : 8 * η r = η (r + 3) := by dsimp only [η]; rw [pow_add]; ring
      have h8_le : 8 * η r ≤ 1 / 10 := h8.trans_le
        ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega : r + 3 ≤ J))
          hη₀.le).trans hηJ_le)
      have hi_8 : ‖symmNormTr (H ω) (8 * η r) -
          resolventTransform (semicircleReal 0 1) (((8 * η r : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 10 := by
        rw [h8]; exact hi_all (r + 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hcnt8 := card_singularValues_ge_of_semicircle_approx (by omega) hH_symm
        (by dsimp only [η]; positivity) h8_le
        (hi_all r (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) hi_8
      rwa [h8] at hcnt8
    · exact hω_r1.2 s (Finset.mem_Icc.mpr ⟨hgt, (Finset.mem_Icc.mp hs).2⟩)
  refine (measureReal_mono hsub_step (measure_ne_top P _)).trans ?_
  have hu1 := measureReal_union_le setA (setB ∪ setC) (μ := P)
  have hu2 := measureReal_union_le setB setC (μ := P)
  have hexp_pos := Real.exp_pos (-(dyadicStepRate B * Kr))
  dsimp only [Kr, η] at hA_prob hB_prob hC_prob hexp_pos; linarith

private lemma compl_subset_compl_add_range_diff {Ω : Type*} (E : ℕ → Set Ω) (M : ℕ) :
    (E 0)ᶜ ⊆ (E M)ᶜ ∪ ⋃ r ∈ Finset.range M, (E (r + 1) \ E r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    intro ω hω
    rcases ih hω with hM | hr
    · by_cases hM1 : ω ∈ E (M + 1)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self M)) ⟨hM1, hM⟩)
      · exact Or.inl hM1
    · exact Or.inr (by
        obtain ⟨r, hr_mem, hr_ω⟩ := Set.mem_iUnion₂.mp hr
        exact Set.mem_biUnion
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr_mem))) hr_ω)

/-- **Unconditional microscopic singular-value undercrowding tail**: for every sub-Gaussian
parameter $B \in \mathbb{R}$, there exist constants $C > 0$, $C_0 > 0$, and $c > 0$ (depending
only on $B$) such that for every $1 \le k \le n$, $s \ge C$, $s k \le n$, and
$A \sim \mathrm{Sym}_n(\mu)$ with $\mu \in \Gamma_B$,
$\mathbb{P}(\sigma_{n-k}(A) \ge s k / \sqrt{n}) \le C_0 \exp(-c \sqrt{s k})$. -/
theorem HasSymmEntryLaw.measureReal_singularValues_sub_ge_le_uncond (B : ℝ) :
    ∃ C > 0, ∃ C₀ > 0, ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ},
      1 ≤ k → k ≤ n →
      ∀ {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      ∀ {s : ℝ}, C ≤ s → s * k ≤ n →
      P.real {ω | s * k / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)} ≤
        C₀ * Real.exp (-(c * Real.sqrt (s * k))) := by
  by_cases hB : 0 < B
  · let C_boot : ℝ := 300000 * 4 * 16416 * (32 * B ^ 2) ^ 2
    let c_step : ℝ := dyadicStepRate B
    have hC_boot_pos : 0 < C_boot := by dsimp only [C_boot]; positivity
    have hc_step_pos : 0 < c_step := dyadicStepRate_pos hB
    let C₁ : ℝ := max (80 * 480000000 * C_boot) (4 / c_step)
    have hC₁_pos : 0 < C₁ := by positivity
    let C_thr : ℝ := max 960000 (8 / c_step)
    have hC_thr_pos : 0 < C_thr := by positivity
    let c_out : ℝ := min ((2 * 480000000 * C_boot)⁻¹) (min ((800 * C_boot)⁻¹) (c_step / 8))
    have hc_out_pos : 0 < c_out := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    let C₀_out : ℝ := max (2800000008 : ℝ) (Real.exp (c_out * (40 * C₁) ^ 2))
    refine ⟨C_thr, hC_thr_pos, C₀_out, by positivity, c_out, hc_out_pos,
      fun {Ω} _ {n k} hk1 hkn {A μ P} hA hμ {s} hs_ge hsk_le ↦ ?_⟩
    have : IsProbabilityMeasure P := hA.isProbabilityMeasure
    have hn1 : 1 ≤ n := hk1.trans hkn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsk_ge : C_thr ≤ s * k :=
      hs_ge.trans (le_mul_of_one_le_right (hC_thr_pos.le.trans hs_ge) (Nat.one_le_cast.mpr hk1))
    have hsk_ge1 : (1 : ℝ) ≤ s * k := (by linarith [le_max_left 960000 (8 / c_step)] :
      (1 : ℝ) ≤ C_thr).trans hsk_ge
    have hsqrt_le_sk : Real.sqrt (s * k) ≤ s * k :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        simpa only [one_mul, sq] using mul_le_mul_of_nonneg_right hsk_ge1 (by positivity)⟩
    by_cases hhi : C₁ * max 1 (Real.log n) ≤ s * k
    · have hs4 : (4 : ℝ) ≤ s :=
        (by linarith [le_max_left 960000 (8 / c_step)] : (4 : ℝ) ≤ C_thr).trans hs_ge
      have hsk_boot : (80 * 480000000 * C_boot) * max 1 (Real.log n) ≤ s * k :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hhi
      have hbd := HasSymmEntryLaw.measureReal_singularValues_sub_ge_le hk1 hkn hA hμ hs4 hsk_boot
        hsk_le
      have hexp : c_out * Real.sqrt (s * k) ≤ (2 * 480000000 * C_boot)⁻¹ * s * k :=
        (mul_le_mul_of_nonneg_left hsqrt_le_sk hc_out_pos.le).trans
          ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
            (mul_assoc _ _ _).symm)
      refine hbd.trans (mul_le_mul ((by norm_num : (2 : ℝ) ≤ 2800000008).trans (le_max_left _ _))
        (Real.exp_le_exp.mpr (neg_le_neg hexp)) (Real.exp_pos _).le (by positivity))
    · push Not at hhi
      by_cases hn_small : (n : ℝ) < 20 * C₁ * max 1 (Real.log n)
      · have hlog_le_sqrt : max 1 (Real.log n) ≤ 2 * Real.sqrt n := by
          have hsqrt_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn1)
          refine max_le (by linarith) ?_
          rw [show Real.log n = 2 * Real.log (Real.sqrt n) by rw [Real.log_sqrt hn_pos.le]; ring]
          linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)]
        have hn_lt_mul : (n : ℝ) ≤ 40 * C₁ * Real.sqrt n := hn_small.le.trans
          ((mul_le_mul_of_nonneg_left hlog_le_sqrt (by positivity : 0 ≤ 20 * C₁)).trans_eq
            (by ring))
        have hsqrt_le_40 : Real.sqrt n ≤ 40 * C₁ :=
          le_of_mul_le_mul_right (by rwa [Real.mul_self_sqrt hn_pos.le]) (Real.sqrt_pos.mpr hn_pos)
        have hn_le_sq : (n : ℝ) ≤ (40 * C₁) ^ 2 := (Real.sq_sqrt hn_pos.le).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_40 2)
        have hsqrt_sk_le : Real.sqrt (s * k) ≤ (40 * C₁) ^ 2 :=
          hsqrt_le_sk.trans (hsk_le.trans hn_le_sq)
        calc P.real {ω | s * k / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)}
            ≤ 1 := (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
              (by simp [Measure.real, measure_univ])
          _ = Real.exp (c_out * Real.sqrt (s * k)) * Real.exp (-(c_out * Real.sqrt (s * k))) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ C₀_out * Real.exp (-(c_out * Real.sqrt (s * k))) :=
              mul_le_mul ((Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hsqrt_sk_le hc_out_pos.le)).trans (le_max_right _ _))
                le_rfl (Real.exp_pos _).le (by positivity)
      · push Not at hn_small
        obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn1).symm⟩
        let K : ℝ := s * k; have hK_pos : 0 < K := by positivity
        let η₀ : ℝ := K / (8 * ((d + 1 : ℕ) : ℝ)); have hη₀_pos : 0 < η₀ := by positivity
        let R : ℝ := 8 * C₁ * max 1 (Real.log (d + 1 : ℕ)) / K
        have hR_gt8 : 8 < R := by dsimp only [R]; rw [lt_div_iff₀ hK_pos]; linarith
        let m_fl : ℕ := Nat.floor R; have hm_fl_ge8 : 8 ≤ m_fl := Nat.le_floor hR_gt8.le
        let J : ℕ := Nat.log 2 m_fl + 1
        have hJ_ge4 : 4 ≤ J := by
          have : 3 ≤ Nat.log 2 m_fl := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 3 ≤ m_fl)
          omega
        have h2J_gt : R < (2 : ℝ) ^ J := (Nat.lt_floor_add_one R).trans_le
          (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two m_fl))
        have h2J_le : (2 : ℝ) ^ J ≤ 2 * R := by
          rw [show J = Nat.log 2 m_fl + 1 from rfl, pow_succ, mul_comm]
          have h1 : (2 : ℝ) ^ Nat.log 2 m_fl ≤ m_fl := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          linarith [Nat.floor_le (by positivity : 0 ≤ R)]
        have hKJ_gt : C₁ * max 1 (Real.log (d + 1 : ℕ)) ≤
            ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ J * η₀) := by
          have h1 : ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ J * η₀) = (2 : ℝ) ^ J * (K / 8) := by
            dsimp only [η₀]; field_simp [hn_pos.ne']
          have h2 : R * (K / 8) = C₁ * max 1 (Real.log (d + 1 : ℕ)) := by
            dsimp only [R]; field_simp [hK_pos.ne']
          rw [h1, ← h2]
          exact mul_le_mul_of_nonneg_right h2J_gt.le (by positivity)
        have hηJ_le10 : (2 : ℝ) ^ J * η₀ ≤ 1 / 10 := by
          have h1 : (2 : ℝ) ^ J * η₀ ≤ 2 * C₁ * max 1 (Real.log (d + 1 : ℕ)) /
              ((d + 1 : ℕ) : ℝ) := by
            dsimp only [η₀]
            calc (2 : ℝ) ^ J * (K / (8 * ((d + 1 : ℕ) : ℝ)))
                ≤ (2 * R) * (K / (8 * ((d + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_right h2J_le (by positivity)
              _ = 2 * C₁ * max 1 (Real.log (d + 1 : ℕ)) / ((d + 1 : ℕ) : ℝ) := by
                  dsimp only [R]; field_simp [hK_pos.ne', hn_pos.ne']
          exact h1.trans ((div_le_iff₀ hn_pos).mpr (by linarith))
        let H : Ω → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
          fun ω ↦ (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ • A ω
        have h2J_8 : (2 : ℝ) ^ J = 8 * (2 : ℝ) ^ (J - 3) := by
          have hJ_eq : J - 3 + 3 = J := by omega
          conv_lhs => rw [← hJ_eq]
          rw [pow_add]; ring
        have hbase_prob : P.real (dyadicInvEvent H η₀ J (J - 3))ᶜ ≤
            8 * Real.exp (-((800 * C_boot)⁻¹ * K)) := by
          have hsub_base : (dyadicInvEvent H η₀ J (J - 3))ᶜ ⊆
              ⋃ u ∈ Finset.Icc (J - 3) J,
                {ω | (1 / 10 : ℝ) < ‖symmNormTr (H ω) ((2 : ℝ) ^ u * η₀) -
                  resolventTransform (semicircleReal 0 1)
                    ((((2 : ℝ) ^ u * η₀ : ℝ) : ℂ) * Complex.I)‖} := by
            intro ω hω; by_contra hnot
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
            apply hω
            refine ⟨hnot, fun u hu ↦ ?_⟩
            have huJ : u = J := by have := Finset.mem_Icc.mp hu; omega
            subst huJ
            have h8 : 8 * ((2 : ℝ) ^ (J - 3) * η₀) = (2 : ℝ) ^ J * η₀ := by
              rw [h2J_8]; ring
            have hH_symm : (H ω).IsSymm := by ext a b; simp [H, (hA.isSymm ω).apply a b]
            have hJ_bd : ‖symmNormTr (H ω) (8 * ((2 : ℝ) ^ (J - 3) * η₀)) -
                resolventTransform (semicircleReal 0 1)
                  ((((8 * ((2 : ℝ) ^ (J - 3) * η₀)) : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 10 := by
              rw [h8]; exact hnot J (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
            have hcnt8 := card_singularValues_ge_of_semicircle_approx (by omega) hH_symm
              (by positivity) (h8.trans_le hηJ_le10)
              (hnot (J - 3) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) hJ_bd
            rwa [h8] at hcnt8
          have hu_bd (u : ℕ) (hu : u ∈ Finset.Icc (J - 3) J) :
              P.real {ω | (1 / 10 : ℝ) < ‖symmNormTr (H ω) ((2 : ℝ) ^ u * η₀) -
                resolventTransform (semicircleReal 0 1)
                  ((((2 : ℝ) ^ u * η₀ : ℝ) : ℂ) * Complex.I)‖} ≤
                2 * Real.exp (-((800 * C_boot)⁻¹ * K)) := by
            have hu_ge : J - 3 ≤ u := (Finset.mem_Icc.mp hu).1
            have hu_le : u ≤ J := (Finset.mem_Icc.mp hu).2
            have hηu_le2 : (2 : ℝ) ^ u * η₀ ≤ 2 :=
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hu_le) hη₀_pos.le).trans
                (hηJ_le10.trans (by norm_num))
            have hKu_ge_log : C_boot * max 1 (Real.log (d + 1 : ℕ)) ≤
                (1 / 10 : ℝ) ^ 2 * (((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ u * η₀)) := by
              have hC1_800 : 800 * C_boot ≤ C₁ :=
                (by linarith : 800 * C_boot ≤ 80 * 480000000 * C_boot).trans (le_max_left _ _)
              have hpow8 : (2 : ℝ) ^ J ≤ 8 * (2 : ℝ) ^ u :=
                h2J_8.trans_le
                  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hu_ge) (by norm_num))
              have hKu_ge_KJ8 : ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ J * η₀) ≤
                  8 * (((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ u * η₀)) := by
                have := mul_le_mul_of_nonneg_right hpow8 (mul_nonneg hn_pos.le hη₀_pos.le)
                linarith
              have h1 := mul_le_mul_of_nonneg_right hC1_800
                (by positivity : (0 : ℝ) ≤ max 1 (Real.log (d + 1 : ℕ)))
              linarith
            have hKu_ge_K8 : K / 8 ≤ ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ u * η₀) := by
              have h1 : K / 8 = ((d + 1 : ℕ) : ℝ) * η₀ := by
                dsimp only [η₀]; field_simp [hn_pos.ne']
              rw [h1]
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left hη₀_pos.le (one_le_pow₀ one_le_two)) hn_pos.le
            have hboot :=
              HasSymmEntryLaw.measureReal_normalized_trace_resolvent_sub_semicircleReal_gt_le
                (by omega) hA hμ (E := 0) (η := (2 : ℝ) ^ u * η₀) (δ := 1 / 10) (by norm_num)
                (by positivity) hηu_le2 (by norm_num) (by norm_num) hKu_ge_log
            simp only [Complex.ofReal_zero, zero_add] at hboot
            refine hboot.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
              zero_le_two)
            have hm := mul_le_mul_of_nonneg_left hKu_ge_K8
              (by positivity : 0 ≤ C_boot⁻¹ * (1 / 10 : ℝ) ^ 2)
            have hcoeff : (800 * C_boot)⁻¹ * K = C_boot⁻¹ * (1 / 10 : ℝ) ^ 2 * (K / 8) := by
              field_simp [hC_boot_pos.ne']; ring
            change (800 * C_boot)⁻¹ * K ≤ C_boot⁻¹ * (1 / 10 : ℝ) ^ 2 *
              (((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ u * η₀))
            linarith
          have hcard4 : (Finset.Icc (J - 3) J).card = 4 := by rw [Nat.card_Icc]; omega
          calc P.real (dyadicInvEvent H η₀ J (J - 3))ᶜ
              ≤ ∑ u ∈ Finset.Icc (J - 3) J, 2 * Real.exp (-((800 * C_boot)⁻¹ * K)) :=
                (measureReal_mono hsub_base (measure_ne_top P _)).trans
                  ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hu_bd))
            _ = 8 * Real.exp (-((800 * C_boot)⁻¹ * K)) := by simp [hcard4]; ring
        have hsteps_prob : ∑ r ∈ Finset.range (J - 3),
            P.real (dyadicInvEvent H η₀ J (r + 1) \ dyadicInvEvent H η₀ J r) ≤
            2800000000 * Real.exp (-(c_step / 8 * K)) := by
          have hr_bd (r : ℕ) (hr : r ∈ Finset.range (J - 3)) :
              P.real (dyadicInvEvent H η₀ J (r + 1) \ dyadicInvEvent H η₀ J r) ≤
                1400000000 * (1 / 2 : ℝ) ^ r * Real.exp (-(c_step / 8 * K)) := by
            have hrJ : r + 4 ≤ J := by have := Finset.mem_range.mp hr; omega
            have hK8_eq : ((d + 1 : ℕ) : ℝ) * η₀ = K / 8 := by
              dsimp only [η₀]; field_simp [hn_pos.ne']
            have hKr_eq : ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * η₀) = (2 : ℝ) ^ r * (K / 8) := by
              rw [← mul_left_comm, hK8_eq]
            have hK8_ge : 120000 ≤ K / 8 := by linarith [(le_max_left _ _).trans hsk_ge]
            have hcK8_ge : 1 ≤ c_step * (K / 8) := by
              linarith [(div_le_iff₀ hc_step_pos).mp ((le_max_right _ _).trans hsk_ge)]
            have hKr_ge : 120000 ≤ ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * η₀) :=
              hKr_eq ▸ hK8_ge.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))
            have hcKr_ge : 1 ≤ c_step * (((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * η₀)) := by
              rw [hKr_eq]; exact hcK8_ge.trans ((one_mul _).symm.trans_le
                ((mul_le_mul_of_nonneg_right (one_le_pow₀ one_le_two) (by positivity)).trans_eq
                  (by ring)))
            have hKJ_log : 4 * max 1 (Real.log (d + 1 : ℕ)) ≤
                c_step * (((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ J * η₀)) := by
              have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
                (le_max_right _ _ : 4 / c_step ≤ C₁) (by positivity)).trans hKJ_gt) hc_step_pos.le
              rwa [show c_step * (4 / c_step * max 1 (Real.log (d + 1 : ℕ))) =
                4 * max 1 (Real.log (d + 1 : ℕ)) by field_simp [hc_step_pos.ne']] at h2
            have hstep := measureReal_backward_step_le hrJ hA hμ hη₀_pos hηJ_le10 hKr_ge
              hcKr_ge hKJ_log
            have h2r_ge : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := by
              exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
            have hexp_r : (r : ℝ) + c_step / 8 * K ≤
                c_step * (((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * η₀)) := by
              rw [hKr_eq]
              linarith [mul_le_mul_of_nonneg_right h2r_ge (by positivity : 0 ≤ c_step * (K / 8)),
                mul_le_mul_of_nonneg_left hcK8_ge (Nat.cast_nonneg (α := ℝ) r)]
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hexp_half : Real.exp (-(r : ℝ)) ≤ (1 / 2 : ℝ) ^ r := by
              rw [show Real.exp (-(r : ℝ)) = (Real.exp (-1)) ^ r by
                rw [← Real.exp_nat_mul]; ring_nf]
              exact pow_le_pow_left₀ (Real.exp_pos _).le
                (by rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos he2) r
            calc P.real (dyadicInvEvent H η₀ J (r + 1) \ dyadicInvEvent H η₀ J r)
                ≤ 1400000000 * Real.exp (-((r : ℝ) + c_step / 8 * K)) := hstep.trans
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp_r))
                    (by positivity))
              _ = 1400000000 * Real.exp (-(r : ℝ)) * Real.exp (-(c_step / 8 * K)) := by
                  rw [neg_add, Real.exp_add]; ring
              _ ≤ 1400000000 * (1 / 2 : ℝ) ^ r * Real.exp (-(c_step / 8 * K)) := by gcongr
          have hgeom := sum_range_half_pow_le_two (J - 3)
          calc ∑ r ∈ Finset.range (J - 3),
                P.real (dyadicInvEvent H η₀ J (r + 1) \ dyadicInvEvent H η₀ J r)
              ≤ 1400000000 * (∑ r ∈ Finset.range (J - 3), (1 / 2 : ℝ) ^ r) *
                  Real.exp (-(c_step / 8 * K)) :=
                (Finset.sum_le_sum hr_bd).trans_eq
                  (by simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul])
            _ ≤ 1400000000 * 2 * Real.exp (-(c_step / 8 * K)) := by gcongr
            _ = 2800000000 * Real.exp (-(c_step / 8 * K)) := by ring
        have hsub_sing : {ω | K / Real.sqrt (d + 1 : ℕ) ≤
            (A ω).toEuclideanLin.singularValues ((d + 1) - k)} ⊆ (dyadicInvEvent H η₀ J 0)ᶜ := by
          intro ω hω hinv0
          have hcnt3 := hinv0.2 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          have hη3 : (2 : ℝ) ^ (3 : ℕ) * η₀ = K / ((d + 1 : ℕ) : ℝ) := by
            dsimp only [η₀]; field_simp [hn_pos.ne']; ring
          rw [hη3, mul_div_cancel₀ _ hn_pos.ne'] at hcnt3
          have hs16 : (16 : ℝ) ≤ s :=
            (by linarith [le_max_left 960000 (8 / c_step)] : (16 : ℝ) ≤ C_thr).trans hs_ge
          have hk_le_K16 : (k : ℝ) ≤ K / 16 := by
            dsimp only [K]; linarith [mul_le_mul_of_nonneg_right hs16 (Nat.cast_nonneg (α := ℝ) k)]
          have hfilt_eq : Finset.filter (fun i : Fin (d + 1) ↦
              (H ω).toEuclideanLin.singularValues i < K / ((d + 1 : ℕ) : ℝ)) Finset.univ =
              Finset.filter (fun i : Fin (d + 1) ↦
                (A ω).toEuclideanLin.singularValues i < K / Real.sqrt ((d + 1 : ℕ) : ℝ))
                Finset.univ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hsv_scale : (H ω).toEuclideanLin.singularValues i =
                (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ * (A ω).toEuclideanLin.singularValues i := by
              dsimp only [H]
              rw [show ((Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ • A ω).toEuclideanLin =
                (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ • (A ω).toEuclideanLin from map_smul _ _ _,
                LinearMap.singularValues_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]; rfl
            rw [hsv_scale]
            have hsqrt_pos : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
            have hrhs_eq : Real.sqrt ((d + 1 : ℕ) : ℝ) * (K / ((d + 1 : ℕ) : ℝ)) =
                K / Real.sqrt ((d + 1 : ℕ) : ℝ) := by
              rw [eq_div_iff hsqrt_pos.ne', mul_right_comm, ← mul_div_assoc,
                Real.mul_self_sqrt hn_pos.le, mul_div_cancel_left₀ K hn_pos.ne']
            refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
            · have hm := mul_lt_mul_of_pos_left hlt hsqrt_pos
              rwa [mul_inv_cancel_left₀ hsqrt_pos.ne', hrhs_eq] at hm
            · exact (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hsqrt_pos)).trans_eq
                (by rw [inv_mul_eq_div, div_div, Real.mul_self_sqrt hn_pos.le])
          rw [hfilt_eq] at hcnt3
          have hk_card : k ≤ (Finset.filter (fun i : Fin (d + 1) ↦
              (A ω).toEuclideanLin.singularValues i < K / Real.sqrt ((d + 1 : ℕ) : ℝ))
              Finset.univ).card := by exact_mod_cast hk_le_K16.trans hcnt3
          exact not_lt_of_ge hω ((Matrix.singularValues_sub_lt_iff_le_card hk1 hkn (A ω) _).mpr
            hk_card)
        have hinv0_prob : P.real (dyadicInvEvent H η₀ J 0)ᶜ ≤
            2800000008 * Real.exp (-(c_out * K)) := by
          have hexp1 : Real.exp (-((800 * C_boot)⁻¹ * K)) ≤ Real.exp (-(c_out * K)) :=
            Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
              ((min_le_right _ _).trans (min_le_left _ _)) hK_pos.le))
          have hexp2 : Real.exp (-(c_step / 8 * K)) ≤ Real.exp (-(c_out * K)) :=
            Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
              ((min_le_right _ _).trans (min_le_right _ _)) hK_pos.le))
          have hunion := (measureReal_mono
            (compl_subset_compl_add_range_diff (dyadicInvEvent H η₀ J) (J - 3))
            (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
              (add_le_add hbase_prob ((measureReal_biUnion_finset_le _ _).trans hsteps_prob)))
          linarith [mul_le_mul_of_nonneg_left hexp1 (by norm_num : (0 : ℝ) ≤ 8),
            mul_le_mul_of_nonneg_left hexp2 (by norm_num : (0 : ℝ) ≤ 2800000000)]
        have hexp_sq : Real.exp (-(c_out * K)) ≤ Real.exp (-(c_out * Real.sqrt K)) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsqrt_le_sk hc_out_pos.le))
        exact (measureReal_mono hsub_sing (measure_ne_top P _)).trans (hinv0_prob.trans
          (mul_le_mul (le_max_left _ _) hexp_sq (Real.exp_pos _).le (by positivity)))
  · exact ⟨4, by positivity, 1, one_pos, 1, one_pos,
      fun {_} _ {_ _} _ _ {_ _ _} _ hμ {_} _ _ ↦ absurd hμ.pos_bound hB⟩

/-- Positive `[Nontrivial]` witness: `symmMatrixOfUpperTri` on the Rademacher product space
satisfies the unconditional microscopic undercrowding tail across all dimensions $n$ and scales
$s \ge C$, $1 \le k \le n$, $s k \le n$. -/
theorem rademacher_symm_undercrowding_witness :
    ∃ C > 0, ∃ C₀ > 0, ∃ c > 0, ∀ {n k : ℕ}, 1 ≤ k → k ≤ n → ∀ {s : ℝ}, C ≤ s → s * k ≤ n →
      (Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ rademacherMeasure).real
        {u | s * k / Real.sqrt n ≤
          (symmMatrixOfUpperTri u).toEuclideanLin.singularValues (n - k)} ≤
        C₀ * Real.exp (-(c * Real.sqrt (s * k))) := by
  obtain ⟨C, hC, C₀, hC₀, c, hc, hbd⟩ :=
    HasSymmEntryLaw.measureReal_singularValues_sub_ge_le_uncond 1
  exact ⟨C, hC, C₀, hC₀, c, hc, fun {n k} hk1 hkn {s} hs hsk ↦
    hbd hk1 hkn (hasSymmEntryLaw_symmMatrixOfUpperTri_pi rademacherMeasure)
      isSubgaussianUnitVar_rademacherMeasure hs hsk⟩

end DyadicUndercrowding

end ProbabilityTheory
