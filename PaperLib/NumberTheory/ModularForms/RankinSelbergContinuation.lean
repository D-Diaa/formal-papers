/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LatticeTheta
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.Discriminant
import TauCeti.NumberTheory.ModularForms.CharacterDecomp

/-!
# Analytic Continuation of Coset Lattice-Theta Rankin–Selberg Transforms

Under standard Lean axioms, this module constructs the meromorphic continuation of the Möbius-sieved
coset lattice-theta Mellin transform attached to any cuspidal modular form
$f \in S_k(\Gamma_1(N))$ of positive integer weight $k \ge 1$ and level $N \ge 1$ across the entire
open right half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$ with at most a simple pole at
$s = 1$ (Rankin 1939; Selberg 1940; Shimura 1975):

1. **Mean-square abscissa bound**: `ModularForm.normSqCoeffLSeries` and
   `ModularForm.LSeriesSummable_norm_sq_qExpansion_coeff` establish absolute convergence of
   $\sum_{n \ge 1} \|a_n(f)\|^2 n^{-w}$ on $\mathrm{Re}(w) > k$ directly from Hecke's horizontal
   Parseval bound (`CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le`).
2. **Coset-integrated 2D lattice theta transforms and `WeakFEPair`**: For every positive integer
   $M \ge 1$, `ModularForm.scaledLatticeThetaIntegral` integrates $|f(\tau)|^2 y^k \theta(t; M\tau)$
   over the $\Gamma_0(N)$ coset tiling of $\mathcal{D}$. Using the modular inversion
   $\theta(t^{-1}; w) = t\,\theta(t; w)$ (`Real.latticeTheta_inv`) and uniform $O(e^{-c\sqrt{t}})$
   cusp-theta decay, we package each scale into `ModularForm.thetaWeakFEPair : WeakFEPair ℂ`.
3. **Möbius divisor combination and analytic continuation**: Forming the Möbius combination
   `ModularForm.completedRankinSelberg` across divisors $d \mid N$ yields a meromorphic completed
   function on $\mathbb{C} \setminus \{0, 1\}$ whose regularized partner
   `ModularForm.completedRankinSelbergReg` is holomorphic on $\mathbb{C} \setminus \{0\}$. Dividing
   by `ModularForm.rankinSelbergArchFactor` produces `ModularForm.rankinSelbergContinuation` and
   `ModularForm.rankinSelbergRegContinuation`, holomorphic on
   $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\} \setminus \{1\}$ and $\{s \in \mathbb{C} :
   \mathrm{Re}(s) > 0\}$ respectively, together with a concrete level-$1$, weight-$12$ nonvanishing
   witness on Ramanujan's modular discriminant $\Delta$.

## Main declarations

* `ModularForm.normSqCoeffLSeries`, `ModularForm.LSeriesSummable_norm_sq_qExpansion_coeff`,
  `ModularForm.abscissaOfAbsConv_norm_sq_qExpansion_coeff_le`,
  `ModularForm.differentiableAt_normSqCoeffLSeries`.
* `ModularForm.gamma0PeterssonSelf`, `ModularForm.scaledLatticeThetaIntegral`,
  `ModularForm.thetaWeakFEPair`.
* `ModularForm.completedRankinSelberg`, `ModularForm.completedRankinSelbergReg`,
  `ModularForm.rankinSelbergArchFactor`, `ModularForm.rankinSelbergContinuation`,
  `ModularForm.rankinSelbergRegContinuation`.
* `ModularForm.differentiableAt_rankinSelbergContinuation`,
  `ModularForm.differentiableOn_rankinSelbergRegContinuation`,
  `ModularForm.rankinSelbergRegContinuation_eq_sub_one_mul`,
  `ModularForm.exists_cuspForm_rankinSelbergRegContinuation_one_ne_zero`.
-/

public section

noncomputable section

open Asymptotics Complex CongruenceSubgroup Filter MeasureTheory Set UpperHalfPlane
open Matrix.SpecialLinearGroup ModularForm
open scoped ComplexConjugate MatrixGroups ModularForm NNReal ENNReal Pointwise Real Topology

namespace PaperLib.ModularForm

/-! ### 1. Mean-Square Coefficient Dirichlet Series and Convergence -/

section MeanSquareDirichletSeries

/-- The shifted squared-norm Fourier-coefficient Dirichlet series
$\sum_{n = 1}^{\infty} \|a_n(f)\|^2 n^{-(s + k - 1)}$ of a level-$N$, weight-$k$ cusp form $f$. -/
def normSqCoeffLSeries {N : ℕ} {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (s : ℂ) : ℂ :=
  LSeries (fun n : ℕ ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ)) (s + k - 1)

/-- Definitional unfolding of `ModularForm.normSqCoeffLSeries`. -/
theorem normSqCoeffLSeries_def {N : ℕ} {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (s : ℂ) :
    normSqCoeffLSeries f s =
      LSeries (fun n : ℕ ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ)) (s + k - 1) := by
  unfold normSqCoeffLSeries
  rfl

/-- Absolute summability of $\sum_{n = 1}^{\infty} \|a_n(f)\|^2 n^{-w}$ on $\mathrm{Re}(w) > k$,
proved directly from Hecke's mean-square cusp bound without Deligne's bound. -/
theorem LSeriesSummable_norm_sq_qExpansion_coeff {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {w : ℂ} (hw : (k : ℝ) < w.re) :
    LSeriesSummable (fun n : ℕ ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ)) w := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le f
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hC
  have hC_nn : 0 ≤ C := by
    have h1 := hC 1
    simp only [Nat.cast_one, one_pow, mul_one] at h1
    exact le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1
  have hbigO :
      (fun n : ℕ ↦
        ∑ m ∈ Finset.Icc 1 n, ‖((‖(qExpansion 1 f).coeff m‖ ^ 2 : ℝ) : ℂ)‖) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ) := by
    refine IsBigO.of_bound (C * (2 : ℝ) ^ k) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    have hnorm_sum :
        ∑ m ∈ Finset.Icc 1 n, ‖((‖(qExpansion 1 f).coeff m‖ ^ 2 : ℝ) : ℂ)‖ =
          ∑ m ∈ Finset.Icc 1 n, ‖(qExpansion 1 f).coeff m‖ ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hle1 :
        ∑ m ∈ Finset.Icc 1 n, ‖(qExpansion 1 f).coeff m‖ ^ 2 ≤ C * ((n + 1 : ℕ) : ℝ) ^ k :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans (hC (n + 1))
    have h2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast
      have hn' : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
      linarith
    have hpow : ((n + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * (n : ℝ) ^ k := by
      calc ((n + 1 : ℕ) : ℝ) ^ k
          ≤ (2 * (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h2n k
        _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow 2 (n : ℝ) k
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), hnorm_sum,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.rpow_natCast]
    calc ∑ m ∈ Finset.Icc 1 n, ‖(qExpansion 1 f).coeff m‖ ^ 2
        ≤ C * ((2 : ℝ) ^ k * (n : ℝ) ^ k) := hle1.trans (mul_le_mul_of_nonneg_left hpow hC_nn)
      _ = C * (2 : ℝ) ^ k * (n : ℝ) ^ k := by ring
  exact LSeriesSummable_of_sum_norm_bigO hbigO (Nat.cast_nonneg k) hw

/-- Abscissa bound `abscissaOfAbsConv ≤ k` for the squared-norm Fourier coefficients of $f$. -/
theorem abscissaOfAbsConv_norm_sq_qExpansion_coeff_le {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) :
    LSeries.abscissaOfAbsConv
      (fun n : ℕ ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ)) ≤ ((k : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    LSeriesSummable_norm_sq_qExpansion_coeff f (by simpa using hy)

/-- Complex differentiability of `normSqCoeffLSeries f` at every $s \in \mathbb{C}$ with
$1 < \mathrm{Re}(s)$. -/
theorem differentiableAt_normSqCoeffLSeries {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (normSqCoeffLSeries f) s := by
  let a : ℕ → ℂ := fun n ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ)
  have hopen : IsOpen {z : ℂ | (k : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : s + (k : ℂ) - 1 ∈ {z : ℂ | (k : ℝ) < z.re} := by
    simp only [Set.mem_ofPred_eq, sub_re, add_re, natCast_re, one_re]
    linarith
  have hdiffOn : DifferentiableOn ℂ (LSeries a) {z : ℂ | (k : ℝ) < z.re} :=
    (LSeries_differentiableOn a).mono fun z hz ↦
      (abscissaOfAbsConv_norm_sq_qExpansion_coeff_le f).trans_lt (EReal.coe_lt_coe_iff.mpr hz)
  exact (hdiffOn.differentiableAt (hopen.mem_nhds hmem)).comp s
    ((differentiableAt_id.add_const (k : ℂ)).sub_const 1)

end MeanSquareDirichletSeries

/-! ### 2. Coset-Integrated 2D Lattice Theta Transforms and `WeakFEPair` -/

section ThetaWeakFEPair

private def posScaleH (M : ℕ) (hM : 0 < M) (w : ℍ) : ℍ :=
  ⟨(M : ℂ) * (w : ℂ), by
    simpa [mul_im] using mul_pos (Nat.cast_pos.mpr hM) w.im_pos⟩

private lemma posScaleH_im (M : ℕ) (hM : 0 < M) (w : ℍ) :
    (posScaleH M hM w).im = (M : ℝ) * w.im := by
  simp [posScaleH, ← UpperHalfPlane.coe_im]

private lemma posScaleH_coe (M : ℕ) (hM : 0 < M) (w : ℍ) :
    ((posScaleH M hM w : ℍ) : ℂ) = (M : ℂ) * (w : ℂ) :=
  rfl

private lemma continuous_posScaleH (M : ℕ) (hM : 0 < M) :
    Continuous (posScaleH M hM) := by
  refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
  change Continuous fun w : ℍ ↦ (M : ℂ) * (w : ℂ)
  fun_prop

private lemma one_half_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    (1 / 2 : ℝ) ≤ τ.im := by
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  nlinarith [τ.im_pos]

private lemma jacobiTheta₃_anti_local {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hle : u₁ ≤ u₂) :
    Real.jacobiTheta₃ u₂ ≤ Real.jacobiTheta₃ u₁ := by
  rw [Real.jacobiTheta₃_def, Real.jacobiTheta₃_def]
  exact (Real.summable_exp_neg_pi_mul_sq_int (hu₁.trans_le hle)).tsum_le_tsum
    (fun n ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hle (by nlinarith [Real.pi_pos, sq_nonneg (n : ℝ)])))
    (Real.summable_exp_neg_pi_mul_sq_int hu₁)

private lemma riemannPsi_anti_local {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hle : u₁ ≤ u₂) :
    Real.riemannPsi u₂ ≤ Real.riemannPsi u₁ := by
  have h := jacobiTheta₃_anti_local hu₁ hle
  rw [Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hu₁,
    Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi (hu₁.trans_le hle)] at h
  linarith

private lemma sqrt_mul_jacobiTheta₂Cos_zero {X : ℝ} (hX : 0 < X) :
    Real.sqrt X * Real.jacobiTheta₂Cos X 0 = Real.jacobiTheta₃ (1 / X) := by
  have h := congrArg (Real.sqrt X * ·) (Real.jacobiTheta₂Cos_eq_inv_sqrt_mul_tsum hX 0)
  rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hX), one_mul] at h
  rw [h, Real.jacobiTheta₃_def]
  refine tsum_congr fun m ↦ ?_
  congr 1
  field_simp [hX.ne']
  ring

private lemma jacobiTheta₃_le_mul_one_add_sqrt_inv {u : ℝ} (hu : 0 < u) :
    Real.jacobiTheta₃ u ≤ Real.jacobiTheta₃ 1 * (1 + Real.sqrt (1 / u)) := by
  by_cases hu1 : 1 ≤ u
  · calc Real.jacobiTheta₃ u
        ≤ Real.jacobiTheta₃ 1 := jacobiTheta₃_anti_local zero_lt_one hu1
      _ ≤ Real.jacobiTheta₃ 1 * (1 + Real.sqrt (1 / u)) := by
          have h1 : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
          nlinarith [Real.sqrt_nonneg (1 / u)]
  · push Not at hu1
    have hinv1 : 1 ≤ 1 / u := (one_le_div hu).mpr hu1.le
    have htrans := Real.jacobiTheta₃_inv (one_div_pos.mpr hu)
    rw [one_div_one_div] at htrans
    rw [htrans]
    have hle := jacobiTheta₃_anti_local zero_lt_one hinv1
    have hnn : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
    nlinarith [mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (1 / u))]

private lemma latticeTheta_anti_fst {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) (w : ℍ) :
    Real.latticeTheta t₂ w ≤ Real.latticeTheta t₁ w := by
  rw [Real.latticeTheta_def, Real.latticeTheta_def]
  exact (Real.summable_latticeTheta_term (ht₁.trans_le hle) w).tsum_le_tsum
    (fun p ↦ Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr Real.pi_pos.le))
        (div_nonneg (sq_nonneg _) w.im_pos.le))
    (Real.summable_latticeTheta_term ht₁ w)

private lemma latticeTheta_sub_one_le_of_mem_fd {t : ℝ} (ht : 0 < t) {w : ℍ} :
    Real.latticeTheta t w - 1 ≤
      2 * Real.riemannPsi (t / w.im) +
        2 * Real.jacobiTheta₃ (t / w.im) * Real.riemannPsi (t * w.im) := by
  have hy : 0 < w.im := w.im_pos
  have hX : 0 < w.im / t := div_pos hy ht
  have hu : 0 < t / w.im := div_pos ht hy
  have h1d : 1 / (w.im / t) = t / w.im := one_div_div w.im t
  have hfirst : Real.sqrt (w.im / t) * Real.jacobiTheta₂Cos (w.im / t) 0 =
      1 + 2 * Real.riemannPsi (t / w.im) := by
    rw [sqrt_mul_jacobiTheta₂Cos_zero hX, h1d,
      Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hu]
  rw [Real.latticeTheta_eq_add_tsum_nat ht w, hfirst]
  have hinj : Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)) := fun n₁ n₂ h ↦
    Nat.succ_injective (Int.ofNat.inj h)
  have htail :
      ∑' n : ℕ, Real.exp (-t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (w.im / t) (((n + 1 : ℕ) : ℝ) * w.re) ≤
        Real.jacobiTheta₃ (w.im / t) * Real.riemannPsi (t * w.im) := by
    have hsum1 : Summable fun n : ℕ ↦
        Real.exp (-t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (w.im / t) (((n + 1 : ℕ) : ℝ) * w.re) :=
      ((Real.summable_exp_neg_pi_mul_sq_mul_jacobiTheta₂Cos ht w).comp_injective hinj).congr
        fun n ↦ by simp
    have hsum2 : Summable fun n : ℕ ↦
        Real.jacobiTheta₃ (w.im / t) *
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (t * w.im)) :=
      (Real.summable_exp_neg_pi_mul_sq_nat (mul_pos ht hy)).mul_left _
    rw [Real.riemannPsi_def, ← tsum_mul_left]
    refine hsum1.tsum_le_tsum (fun n ↦ ?_) hsum2
    have harg : -t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2 =
        -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (t * w.im) := by ring
    rw [harg, mul_comm (Real.jacobiTheta₃ (w.im / t))]
    exact mul_le_mul_of_nonneg_left (Real.jacobiTheta₂Cos_le_jacobiTheta₃ hX _) (Real.exp_pos _).le
  have hinv := Real.jacobiTheta₃_inv hX
  rw [h1d] at hinv
  have hmul :
      2 * Real.sqrt (w.im / t) *
          (∑' n : ℕ, Real.exp (-t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (w.im / t) (((n + 1 : ℕ) : ℝ) * w.re)) ≤
        2 * Real.jacobiTheta₃ (t / w.im) * Real.riemannPsi (t * w.im) := by
    calc 2 * Real.sqrt (w.im / t) * _
        ≤ 2 * Real.sqrt (w.im / t) * (Real.jacobiTheta₃ (w.im / t) * Real.riemannPsi (t * w.im)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 2 * (Real.sqrt (w.im / t) * Real.jacobiTheta₃ (w.im / t)) * Real.riemannPsi (t * w.im) :=
          by ring
      _ = 2 * Real.jacobiTheta₃ (t / w.im) * Real.riemannPsi (t * w.im) := by rw [← hinv]
  linarith

private lemma exists_im_smul_scale_le_mul_im (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ τ ∈ ModularGroup.fd, ∀ γ : SL(2, ℤ),
      (γ • posScaleH M hM (δ • τ)).im ≤ K * τ.im := by
  let c : ℝ := (δ 1 0 : ℝ)
  let d : ℝ := (δ 1 1 : ℝ)
  let Cδ : ℝ := 2 * c ^ 2 + 8 * d ^ 2 + 1
  have hCδ_ge1 : (1 : ℝ) ≤ Cδ := by
    dsimp only [Cδ]
    nlinarith [sq_nonneg c, sq_nonneg d]
  refine ⟨max (2 * (M : ℝ)) Cδ, hCδ_ge1.trans (le_max_right _ _), fun τ hτ γ ↦ ?_⟩
  have hy_half : (1 / 2 : ℝ) ≤ τ.im := one_half_le_im_of_mem_fd hτ
  have hy_pos : 0 < τ.im := τ.im_pos
  have hc2d2 : 1 ≤ c ^ 2 + d ^ 2 := by
    have hdet : δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 :=
      Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one δ
    have hne : δ 1 0 ≠ 0 ∨ δ 1 1 ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2] at hdet
      omega
    have hint : (1 : ℤ) ≤ (δ 1 0) ^ 2 + (δ 1 1) ^ 2 := by
      rcases hne with h1 | h2
      · nlinarith [sq_nonneg (δ 1 1), Int.one_le_abs h1, sq_abs (δ 1 0)]
      · nlinarith [sq_nonneg (δ 1 0), Int.one_le_abs h2, sq_abs (δ 1 1)]
    dsimp only [c, d]
    exact_mod_cast hint
  have hden_eq : Complex.normSq (denom δ τ) =
      c ^ 2 * Complex.normSq (τ : ℂ) + 2 * c * d * τ.re + d ^ 2 := by
    have h1 : denom δ τ = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      simp [denom, c, d]
    rw [h1, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, mul_re, ofReal_re, coe_re, ofReal_im, coe_im, zero_mul, sub_zero,
      add_im, mul_im, add_zero]
    ring
  have hre_bounds : -1 / 2 ≤ τ.re ∧ τ.re ≤ 1 / 2 := by
    have habs := abs_le.mp hτ.2
    exact ⟨by linarith, habs.2⟩
  have hden_lo : 1 / 2 ≤ Complex.normSq (denom δ τ) := by
    have :
        c ^ 2 * Complex.normSq (τ : ℂ) + 2 * c * d * τ.re + d ^ 2 - (c ^ 2 + d ^ 2) / 2 =
          c ^ 2 * (Complex.normSq (τ : ℂ) - 1) +
            (1 / 2) * (1 / 2 + τ.re) * (c + d) ^ 2 +
            (1 / 2) * (1 / 2 - τ.re) * (c - d) ^ 2 := by ring
    rw [hden_eq]
    nlinarith [hτ.1, hre_bounds.1, hre_bounds.2, sq_nonneg c, sq_nonneg (c + d), sq_nonneg (c - d)]
  have hden_hi : Complex.normSq (denom δ τ) ≤ Cδ * τ.im ^ 2 := by
    have hns : Complex.normSq (denom δ τ) = (c * τ.re + d) ^ 2 + c ^ 2 * τ.im ^ 2 := by
      rw [hden_eq, Complex.normSq_apply, coe_re, coe_im]
      ring
    have hre2 : τ.re ^ 2 ≤ 1 / 4 := by nlinarith [hre_bounds.1, hre_bounds.2]
    have him2 : 3 ≤ 4 * τ.im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    have hcd2 : (c * τ.re + d) ^ 2 ≤ 2 * c ^ 2 * τ.re ^ 2 + 2 * d ^ 2 := by
      nlinarith [sq_nonneg (c * τ.re - d)]
    have hc_im : 2 * c ^ 2 * τ.re ^ 2 ≤ c ^ 2 * τ.im ^ 2 := by
      have : 2 * τ.re ^ 2 ≤ 1 / 2 := by linarith
      have : (1 / 2 : ℝ) ≤ τ.im ^ 2 := by linarith
      nlinarith [sq_nonneg c]
    have hd_im : 2 * d ^ 2 ≤ 8 * d ^ 2 * τ.im ^ 2 := by
      nlinarith [sq_nonneg d, him2]
    rw [hns]
    dsimp only [Cδ]
    nlinarith [sq_nonneg τ.im]
  let w : ℍ := posScaleH M hM (δ • τ)
  have hw_im_eq : w.im = (M : ℝ) * (δ • τ).im := posScaleH_im M hM (δ • τ)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := mod_cast hM
  have hw_hi : w.im ≤ 2 * (M : ℝ) * τ.im := by
    rw [hw_im_eq, ModularGroup.im_smul_eq_div_normSq]
    have hdiv : τ.im / Complex.normSq (denom δ τ) ≤ 2 * τ.im := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  have hw_lo : 1 / (Cδ * τ.im) ≤ w.im := by
    rw [hw_im_eq, ModularGroup.im_smul_eq_div_normSq]
    have h1 : 1 / (Cδ * τ.im) ≤ τ.im / (Cδ * τ.im ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : τ.im / (Cδ * τ.im ^ 2) ≤ τ.im / Complex.normSq (denom δ τ) :=
      div_le_div_of_nonneg_left hy_pos.le (by linarith) hden_hi
    exact (h1.trans h2).trans (le_mul_of_one_le_left (by positivity) hM1)
  rw [ModularGroup.im_smul_eq_div_normSq]
  by_cases hγ10 : γ 1 0 = 0
  · have hdetγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
      Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
    rw [hγ10, mul_zero, sub_zero] at hdetγ
    have hd1 : (γ 1 1 : ℝ) ^ 2 = 1 := by
      have h0 : γ 0 0 ≠ 0 := fun h ↦ by simp [h] at hdetγ
      have h1 : γ 1 1 ≠ 0 := fun h ↦ by simp [h] at hdetγ
      have hsq : (γ 0 0) ^ 2 * (γ 1 1) ^ 2 = 1 := by
        linear_combination (γ 0 0 * γ 1 1 + 1) * hdetγ
      have hint : (γ 1 1) ^ 2 = 1 := by
        nlinarith [Int.one_le_abs h0, sq_abs (γ 0 0), Int.one_le_abs h1, sq_abs (γ 1 1)]
      exact_mod_cast hint
    have hdenγ : Complex.normSq (denom γ w) = 1 := by
      let dγ : ℝ := (γ 1 1 : ℝ)
      have h1 : denom γ w = (dγ : ℂ) := by
        simp [denom, hγ10, dγ]
      rw [h1, Complex.normSq_ofReal, ← sq]
      exact hd1
    rw [hdenγ, div_one]
    exact hw_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy_pos.le)
  · let cγ : ℝ := (γ 1 0 : ℝ)
    let dγ : ℝ := (γ 1 1 : ℝ)
    have hγ10_sq : (1 : ℝ) ≤ cγ ^ 2 := by
      have hint : (1 : ℤ) ≤ (γ 1 0) ^ 2 := by nlinarith [Int.one_le_abs hγ10, sq_abs (γ 1 0)]
      dsimp only [cγ]
      exact_mod_cast hint
    have hdenγ : w.im ^ 2 ≤ Complex.normSq (denom γ w) := by
      have h1 : denom γ w = (cγ : ℂ) * (w : ℂ) + (dγ : ℂ) := by
        simp [denom, cγ, dγ]
      have h1_im : (denom γ w).im = cγ * w.im := by
        rw [h1]
        simp
      rw [Complex.normSq_apply, h1_im]
      nlinarith [sq_nonneg (denom γ w).re, sq_nonneg w.im]
    have hw_pos : 0 < w.im := w.im_pos
    calc w.im / Complex.normSq (denom γ w)
        ≤ w.im / w.im ^ 2 := div_le_div_of_nonneg_left hw_pos.le (sq_pos_of_pos hw_pos) hdenγ
      _ = 1 / w.im := by field_simp [hw_pos.ne']
      _ ≤ Cδ * τ.im := by
          rw [div_le_iff₀ hw_pos]
          have hmul := (div_le_iff₀ (by positivity : 0 < Cδ * τ.im)).mp hw_lo
          linarith
      _ ≤ max (2 * (M : ℝ)) Cδ * τ.im := mul_le_mul_of_nonneg_right (le_max_right _ _) hy_pos.le

private lemma exists_petersson_self_exp_decay_on_fd {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) :
    ∃ (C a : ℝ), 0 < C ∧ 0 < a ∧ ∀ τ ∈ ModularGroup.fd,
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k ≤ C * Real.exp (-a * τ.im) := by
  let fN : CuspForm ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) k :=
    f.restrict (Subgroup.map_mono (Gamma_le_Gamma1 N))
  let g : CuspForm ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) k :=
    CuspForm.mcast rfl (CuspForm.translate fN (mapGL ℝ δ)) (Gamma_map_inv_conjAct_eq N δ).symm
  obtain ⟨a, ha, hbigO⟩ :=
    (CuspFormClass.zero_at_infty g).petersson_exp_decay_left k
      ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) g
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C₀, hC₀_ev⟩ := hbigO
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at hC₀_ev
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hC₀_ev
  obtain ⟨B, hB⟩ :=
    CuspFormClass.petersson_bounded_left k ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) g g
  let Y₁ : ℝ := max Y₀ 1
  let C₁ : ℝ := max (max C₀ 1) (max B 1 * Real.exp (a * Y₁))
  refine ⟨C₁, a, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _)), ha,
    fun τ _ ↦ ?_⟩
  have hg_eq : Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k = ‖petersson k g g τ‖ := by
    have hcoe : (⇑g : ℍ → ℂ) = ⇑f ∣[k] δ := by
      ext z
      exact (CuspForm.mcast_apply rfl (CuspForm.translate fN (mapGL ℝ δ))
        (Gamma_map_inv_conjAct_eq N δ).symm z).trans
        (congr_fun (CuspForm.coe_translate fN (mapGL ℝ δ)) z)
    rw [hcoe, petersson_self_eq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg τ.im_pos.le k))]
  rw [hg_eq]
  by_cases hy : Y₁ ≤ τ.im
  · have h1 : ‖petersson k g g τ‖ ≤ C₀ * Real.exp (-a * τ.im) := by
      have hspec := hY₀ τ.im ((le_max_left Y₀ 1).trans hy) τ rfl
      rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at hspec
    have hC₀_le : C₀ ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hC₀_le (Real.exp_pos _).le)
  · push Not at hy
    have hBτ : ‖petersson k g g τ‖ ≤ max B 1 := (hB τ).trans (le_max_left _ _)
    have hexp : 1 ≤ Real.exp (a * Y₁) * Real.exp (-a * τ.im) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc ‖petersson k g g τ‖
        ≤ max B 1 * (Real.exp (a * Y₁) * Real.exp (-a * τ.im)) :=
          hBτ.trans (le_mul_of_one_le_right (by positivity) hexp)
      _ = (max B 1 * Real.exp (a * Y₁)) * Real.exp (-a * τ.im) := by ring
      _ ≤ C₁ * Real.exp (-a * τ.im) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- The unnormalized Petersson self-pairing of $f$ over the $\Gamma_0(N)$ coset tiling of
$\mathcal{D}$. -/
def gamma0PeterssonSelf {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) : ℂ :=
  ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
    ∫ τ in ModularGroup.fd,
      Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k : ℝ) : ℂ)

/-- Definitional unfolding of `ModularForm.gamma0PeterssonSelf`. -/
theorem gamma0PeterssonSelf_def {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    gamma0PeterssonSelf f =
      ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k : ℝ) : ℂ) := by
  unfold gamma0PeterssonSelf
  rfl

/-- The coset-integrated 2D lattice theta transform
$\Phi_{f, M}(t) = \sum_{q \in \mathrm{SL}_2(\mathbb{Z}) / \Gamma_0(N)\cdot\{\pm I\}}
\int_{\mathcal{D}} |(f \mid_k q^{-1})(\tau)|^2 y^k \theta(t; M(q^{-1}\cdot\tau))\,d\mu(\tau)$
for $M \ge 1$ and $t > 0$ (extended by $0$ outside $t > 0$). -/
def scaledLatticeThetaIntegral {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (t : ℝ) : ℂ :=
  if hM : 0 < M then
    if 0 < t then
      ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ)) : ℝ) : ℂ)
    else 0
  else 0

/-- Value of `ModularForm.scaledLatticeThetaIntegral` for $M > 0$ and $t > 0$. -/
theorem scaledLatticeThetaIntegral_of_pos {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    scaledLatticeThetaIntegral f M t =
      ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            Real.latticeTheta t
              ⟨(M : ℂ) * (((q.out)⁻¹ • τ : ℍ) : ℂ),
                by simpa [mul_im] using
                  mul_pos (Nat.cast_pos.mpr hM) ((q.out)⁻¹ • τ).im_pos⟩ : ℝ) : ℂ) := by
  unfold scaledLatticeThetaIntegral posScaleH
  simp only [hM, ht, ↓reduceDIte, ↓reduceIte]

private lemma integrableOn_coset_theta_majorant {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ ModularGroup.fd, ∀ t ≥ t₀,
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
        Real.latticeTheta t (posScaleH M hM (δ • τ)) ≤ B := by
  obtain ⟨Cf, a, hCf, ha, hf_dec⟩ := exists_petersson_self_exp_decay_on_fd f δ
  obtain ⟨K, _, hK⟩ := exists_im_smul_scale_le_mul_im δ hM
  let Cθ : ℝ := Real.jacobiTheta₃ 1 * (1 + 2 * Real.riemannPsi (t₀ / 2))
  have hCθ_nn : 0 ≤ Cθ :=
    mul_nonneg (Real.jacobiTheta₃_nonneg 1)
      (by linarith [Real.riemannPsi_nonneg (t₀ / 2)])
  let B : ℝ := Cf * (1 + Cθ * (2 + K / (a * t₀)))
  refine ⟨B, by positivity, fun τ hτ t ht ↦ ?_⟩
  let w : ℍ := posScaleH M hM (δ • τ)
  obtain ⟨γ, hγfd⟩ := ModularGroup.exists_smul_mem_fd w
  let w' : ℍ := γ • w
  have hw'_im_lo : (1 / 2 : ℝ) ≤ w'.im := one_half_le_im_of_mem_fd hγfd
  have hw'_im_hi : w'.im ≤ K * τ.im := hK τ hτ γ
  have hθ_le : Real.latticeTheta t w ≤ Real.latticeTheta t₀ w' :=
    (latticeTheta_anti_fst ht₀ ht w).trans_eq (Real.latticeTheta_smul t₀ γ w).symm
  have hsub := latticeTheta_sub_one_le_of_mem_fd ht₀ (w := w')
  have h2psi : 1 + 2 * Real.riemannPsi (t₀ / w'.im) = Real.jacobiTheta₃ (t₀ / w'.im) :=
    (Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi (div_pos ht₀ w'.im_pos)).symm
  have hpsi_prod : Real.riemannPsi (t₀ * w'.im) ≤ Real.riemannPsi (t₀ / 2) :=
    riemannPsi_anti_local (half_pos ht₀) (by nlinarith)
  have hθ3_bound : Real.jacobiTheta₃ (t₀ / w'.im) ≤
      Real.jacobiTheta₃ 1 * (1 + Real.sqrt (w'.im / t₀)) := by
    simpa [one_div_div] using jacobiTheta₃_le_mul_one_add_sqrt_inv (div_pos ht₀ w'.im_pos)
  have hθ_w' : Real.latticeTheta t₀ w' ≤ Cθ * (1 + Real.sqrt (w'.im / t₀)) := by
    have h1 : Real.latticeTheta t₀ w' ≤
        Real.jacobiTheta₃ (t₀ / w'.im) * (1 + 2 * Real.riemannPsi (t₀ / 2)) := by
      nlinarith [Real.jacobiTheta₃_nonneg (t₀ / w'.im), hsub, h2psi, hpsi_prod]
    calc Real.latticeTheta t₀ w'
        ≤ (Real.jacobiTheta₃ 1 * (1 + Real.sqrt (w'.im / t₀))) *
            (1 + 2 * Real.riemannPsi (t₀ / 2)) :=
          h1.trans (mul_le_mul_of_nonneg_right hθ3_bound
            (by linarith [Real.riemannPsi_nonneg (t₀ / 2)]))
      _ = Cθ * (1 + Real.sqrt (w'.im / t₀)) := by ring
  have hsqrt_le : 1 + Real.sqrt (w'.im / t₀) ≤ 2 + K * τ.im / t₀ := by
    have h1 : Real.sqrt (w'.im / t₀) ≤ 1 + w'.im / t₀ := by
      nlinarith [Real.sq_sqrt (div_nonneg w'.im_pos.le ht₀.le),
        sq_nonneg (Real.sqrt (w'.im / t₀) - 1)]
    have h2 : w'.im / t₀ ≤ K * τ.im / t₀ := div_le_div_of_nonneg_right hw'_im_hi ht₀.le
    linarith
  have hexp_lin : (2 + K * τ.im / t₀) * Real.exp (-a * τ.im) ≤ 2 + K / (a * t₀) := by
    have ha_le : a * τ.im ≤ Real.exp (a * τ.im) := by
      linarith [Real.add_one_le_exp (a * τ.im)]
    have h1 : Real.exp (-a * τ.im) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [τ.im_pos])
    have h2 : (K * τ.im / t₀) * Real.exp (-a * τ.im) ≤ K / (a * t₀) := by
      rw [show -a * τ.im = -(a * τ.im) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      calc K * τ.im / t₀ = (K / (a * t₀)) * (a * τ.im) := by field_simp [ha.ne', ht₀.ne']
        _ ≤ (K / (a * t₀)) * Real.exp (a * τ.im) :=
            mul_le_mul_of_nonneg_left ha_le (by positivity)
    nlinarith
  calc Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k * Real.latticeTheta t w
      ≤ (Cf * Real.exp (-a * τ.im)) * (Cθ * (2 + K * τ.im / t₀)) :=
        mul_le_mul (hf_dec τ hτ) (hθ_le.trans (hθ_w'.trans
          (mul_le_mul_of_nonneg_left hsqrt_le hCθ_nn))) (Real.latticeTheta_nonneg t w)
          (by positivity)
    _ = Cf * (Cθ * ((2 + K * τ.im / t₀) * Real.exp (-a * τ.im))) := by ring
    _ ≤ Cf * (1 + Cθ * (2 + K / (a * t₀))) := by
        nlinarith [mul_le_mul_of_nonneg_left hexp_lin hCθ_nn]

private lemma measurable_coset_theta_integrand {N : ℕ} {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M)
    {t : ℝ} (ht : 0 < t) :
    Continuous fun τ : ℍ ↦
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
        Real.latticeTheta t (posScaleH M hM (δ • τ)) := by
  have hsmul : Continuous fun τ : ℍ ↦ δ • τ := by
    simp only [MulAction.compHom_smul_def]
    exact continuous_const_smul (mapGL ℝ δ)
  have hpet_cont : Continuous fun τ : ℍ ↦ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k := by
    have h1 : (fun τ : ℍ ↦ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k) =
        fun τ ↦ (petersson k (⇑f) (⇑f) (δ • τ)).re := by
      ext τ
      rw [← petersson_slash_SL, petersson_self_eq_ofReal, Complex.ofReal_re]
    rw [h1]
    exact Complex.continuous_re.comp
      ((petersson_continuous k (ModularFormClass.continuous f)
        (ModularFormClass.continuous f)).comp hsmul)
  let wMap : ℍ → ℍ := fun τ ↦ posScaleH M hM (δ • τ)
  have hwMap : Continuous wMap := (continuous_posScaleH M hM).comp hsmul
  have hcoord : Continuous fun τ : ℍ ↦ (t, (wMap τ).re, (wMap τ).im) :=
    continuous_const.prodMk ((UpperHalfPlane.continuous_re.comp hwMap).prodMk
      (UpperHalfPlane.continuous_im.comp hwMap))
  have hθ_cont : Continuous fun τ : ℍ ↦ Real.latticeTheta t (wMap τ) :=
    (Real.contDiffOn_latticeTheta.continuousOn.comp_continuous hcoord
      fun τ ↦ ⟨ht, mem_univ _, (wMap τ).im_pos⟩).congr fun τ ↦ by
      simp only [Function.comp_apply, UpperHalfPlane.re_add_im (wMap τ),
        UpperHalfPlane.ofComplex_apply]
  exact hpet_cont.mul hθ_cont

private lemma integrableOn_petersson_self_fd {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) :
    IntegrableOn (fun τ : ℍ ↦ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k)
      ModularGroup.fd volume := by
  have h := (integrableOn_petersson_slash_left k ((Gamma1 N).map (mapGL ℝ)) f f δ).re
  refine h.congr_fun (fun τ _ ↦ ?_) ModularGroup.isClosed_fd.measurableSet
  dsimp only
  rw [petersson_self_eq_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]

private lemma integrableOn_coset_theta_fd {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun τ : ℍ ↦
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
        Real.latticeTheta t (posScaleH M hM (δ • τ)))
      ModularGroup.fd volume := by
  obtain ⟨B, _, hB⟩ := integrableOn_coset_theta_majorant f δ hM ht
  exact IntegrableOn.of_bound ModularGroup.volume_fd_lt_top
    ((measurable_coset_theta_integrand f δ hM ht).aestronglyMeasurable.restrict) B
    ((ae_restrict_iff' ModularGroup.isClosed_fd.measurableSet).mpr (ae_of_all _ fun τ hτ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Complex.normSq_nonneg _)
        (zpow_nonneg τ.im_pos.le k)) (Real.latticeTheta_nonneg t _))]
      exact hB τ hτ t le_rfl))

/-- Integrability on $\mathcal{D}$ of `|(f ∣_k δ)(τ)|² y^k (θ(t; M(δ • τ)) - 1)` for $M > 0$ and
$t > 0$. -/
theorem integrableOn_coset_theta_sub_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun τ : ℍ ↦ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
        (Real.latticeTheta t
          ⟨(M : ℂ) * ((δ • τ : ℍ) : ℂ),
            by simpa [mul_im] using mul_pos (Nat.cast_pos.mpr hM) (δ • τ).im_pos⟩ - 1))
      ModularGroup.fd volume := by
  refine ((integrableOn_coset_theta_fd f δ hM ht).sub
    (integrableOn_petersson_self_fd f δ)).congr_fun
    (fun τ _ ↦ ?_) ModularGroup.isClosed_fd.measurableSet
  dsimp only [Pi.sub_apply, posScaleH]
  ring

/-- Difference `scaledLatticeThetaIntegral f M t - gamma0PeterssonSelf f` as a coset sum of
integrals of `|(f ∣_k q⁻¹)(τ)|² y^k (θ(t; M(q⁻¹ • τ)) - 1)` for $M > 0$ and $t > 0$. -/
theorem scaledLatticeThetaIntegral_sub_eq_sum_setIntegral {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    scaledLatticeThetaIntegral f M t - gamma0PeterssonSelf f =
      ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            (Real.latticeTheta t
              ⟨(M : ℂ) * (((q.out)⁻¹ • τ : ℍ) : ℂ),
                by simpa [mul_im] using
                  mul_pos (Nat.cast_pos.mpr hM) ((q.out)⁻¹ • τ).im_pos⟩ - 1) : ℝ) : ℂ) := by
  rw [scaledLatticeThetaIntegral_of_pos f hM ht, gamma0PeterssonSelf_def, ← Complex.ofReal_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let δ : SL(2, ℤ) := (q.out)⁻¹
  change (∫ τ in ModularGroup.fd,
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k * Real.latticeTheta t (posScaleH M hM (δ • τ))) -
    (∫ τ in ModularGroup.fd, Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k) =
    ∫ τ in ModularGroup.fd,
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k * (Real.latticeTheta t (posScaleH M hM (δ • τ)) - 1)
  rw [← MeasureTheory.integral_sub (integrableOn_coset_theta_fd f δ hM ht)
    (integrableOn_petersson_self_fd f δ)]
  refine setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ ?_
  ring

private lemma continuousOn_scaledLatticeThetaIntegral {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) :
    ContinuousOn (scaledLatticeThetaIntegral f M) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun t₀ (ht₀ : 0 < t₀) ↦ ?_
  have hev : scaledLatticeThetaIntegral f M =ᶠ[𝓝 t₀] fun t ↦
      ((∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ)) : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t (ht : 0 < t)
    simp only [scaledLatticeThetaIntegral, hM, ht, ↓reduceDIte, ↓reduceIte]
  refine ContinuousAt.congr ?_ hev.symm
  have hsum_cont : ContinuousAt
      (fun t : ℝ ↦ ∑ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter,
        ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ))) t₀ := by
    have hq_cont : ∀ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ContinuousAt
        (fun t : ℝ ↦ ∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
            Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ))) t₀ := fun q ↦ by
      obtain ⟨B, _, hB⟩ := integrableOn_coset_theta_majorant f (q.out)⁻¹ hM (half_pos ht₀)
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ B) ?_ ?_ ?_ ?_
      · filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self ht₀)] with t (ht : t₀ / 2 < t)
        exact (measurable_coset_theta_integrand f (q.out)⁻¹ hM
          ((half_pos ht₀).trans ht)).aestronglyMeasurable.restrict
      · filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self ht₀)] with t (ht : t₀ / 2 < t)
        refine (ae_restrict_iff' ModularGroup.isClosed_fd.measurableSet).mpr
          (ae_of_all _ fun τ hτ ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Complex.normSq_nonneg _)
          (zpow_nonneg τ.im_pos.le k)) (Real.latticeTheta_nonneg t _))]
        exact hB τ hτ t ht.le
      · exact integrableOn_const ModularGroup.volume_fd_lt_top.ne
      · refine (ae_restrict_iff' ModularGroup.isClosed_fd.measurableSet).mpr
          (ae_of_all _ fun τ _ ↦ ?_)
        exact continuousAt_const.mul
          ((Real.contDiffOn_latticeTheta_fst _).continuousOn.continuousAt
            (isOpen_Ioi.mem_nhds ht₀))
    classical
    let Fq : SL(2, ℤ) ⧸ (Gamma0 N).withCenter → ℝ → ℝ := fun q t ↦
      ∫ τ in ModularGroup.fd,
        Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
          Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ))
    refine Finset.induction_on (motive := fun s ↦ ContinuousAt (fun t : ℝ ↦ ∑ q ∈ s, Fq q t) t₀)
      Finset.univ (by simpa using continuousAt_const) fun q s hq ih ↦ ?_
    refine ((hq_cont q).add ih).congr (.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply, Fq]
    exact (Finset.sum_insert (f := fun x ↦ Fq x t) hq).symm
  exact Complex.continuous_ofReal.continuousAt.comp hsum_cont

private lemma scaledLatticeThetaIntegral_inv {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    scaledLatticeThetaIntegral f M (1 / t) =
      ((1 : ℂ) * ↑(t ^ (1 : ℝ))) • scaledLatticeThetaIntegral f M t := by
  have ht_inv : 0 < 1 / t := one_div_pos.mpr ht
  simp only [scaledLatticeThetaIntegral, hM, ht_inv, ht, ↓reduceDIte, ↓reduceIte,
    Real.rpow_one, one_mul, smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ ?_
  have hinv := Real.latticeTheta_inv ht (posScaleH M hM ((q.out)⁻¹ • τ))
  rw [one_div, hinv]
  ring

private lemma exp_neg_mul_sqrt_isBigO_rpow {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (fun t : ℝ ↦ Real.exp (-c * Real.sqrt t)) =O[atTop] fun t : ℝ ↦ t ^ r := by
  by_cases hr : 0 ≤ r
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le r),
      one_mul]
    exact (Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg t])).trans
      (Real.one_le_rpow ht hr)
  · push Not at hr
    let m : ℕ := Nat.ceil (-2 * r)
    have hm_ge : -2 * r ≤ (m : ℝ) := Nat.le_ceil (-2 * r)
    refine IsBigO.of_bound ((Nat.factorial m : ℝ) / c ^ m) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hpow_fac := Real.pow_div_factorial_le_exp (c * Real.sqrt t) (by positivity) m
    have hpos_den : 0 < c ^ m * (Real.sqrt t) ^ m := by positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h1 : (c ^ m * (Real.sqrt t) ^ m * Real.exp (-c * Real.sqrt t)) /
        (Nat.factorial m : ℝ) ≤ 1 := by
      calc (c ^ m * (Real.sqrt t) ^ m * Real.exp (-c * Real.sqrt t)) / (Nat.factorial m : ℝ)
          = (c * Real.sqrt t) ^ m / (Nat.factorial m : ℝ) * Real.exp (-c * Real.sqrt t) := by
            rw [mul_pow, div_mul_eq_mul_div]
        _ ≤ Real.exp (c * Real.sqrt t) * Real.exp (-c * Real.sqrt t) :=
            mul_le_mul_of_nonneg_right hpow_fac (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add, show c * Real.sqrt t + -c * Real.sqrt t = 0 by ring,
              Real.exp_zero]
    have h2 : Real.exp (-c * Real.sqrt t) ≤
        ((Nat.factorial m : ℝ) / c ^ m) * ((Real.sqrt t) ^ m)⁻¹ := by
      rw [← div_eq_mul_inv, div_div, le_div_iff₀ hpos_den]
      have hmul := (div_le_iff₀ hfac_pos).mp h1
      linarith
    have hpow_t : ((Real.sqrt t) ^ m)⁻¹ ≤ t ^ r := by
      have heq : ((Real.sqrt t) ^ m)⁻¹ = t ^ (-(m : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le,
          ← Real.rpow_neg ht0.le]
        congr 1
        ring
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le r)]
    exact h2.trans (mul_le_mul_of_nonneg_left hpow_t (by positivity))

private lemma coset_theta_sub_one_exp_sqrt_bound {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M) :
    ∃ (D c : ℝ), 0 ≤ D ∧ 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      |(∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
            Real.latticeTheta t (posScaleH M hM (δ • τ))) -
        (∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k)| ≤
        D * Real.exp (-c * Real.sqrt t) := by
  obtain ⟨Cf, a, hCf, ha, hf_dec⟩ := exists_petersson_self_exp_decay_on_fd f δ
  obtain ⟨K, hK1, hK⟩ := exists_im_smul_scale_le_mul_im δ hM
  obtain ⟨Cψ, hCψ, hψ_bound⟩ := Real.exists_riemannPsi_le_mul_exp (by norm_num : (0 : ℝ) < 1 / 2)
  let c₁ : ℝ := 2 * Real.sqrt (a * Real.pi / (2 * K))
  let c : ℝ := min c₁ (1 / 2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  let C₁ : ℝ := 2 * Cψ + 2 * Real.jacobiTheta₃ 1 * Real.exp (Real.pi / 2)
  have hC₁_pos : 0 < C₁ := by
    have hθ3 : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
    positivity
  let C₂ : ℝ := 2 * Real.jacobiTheta₃ 1 * Cψ * (2 + 2 / Real.pi)
  have hC₂_nn : 0 ≤ C₂ := by
    have hθ3 : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
    positivity
  let D₀ : ℝ := Cf * (C₁ * (1 + 2 * K / a) + C₂)
  let volFd : ℝ := (volume : Measure ℍ).real ModularGroup.fd
  refine ⟨volFd * D₀, c, by positivity, hc, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hint_pet := integrableOn_petersson_self_fd f δ
  have hint_θ := integrableOn_coset_theta_fd f δ hM ht0
  rw [← MeasureTheory.integral_sub hint_θ hint_pet]
  have hpt_nn : ∀ τ ∈ ModularGroup.fd,
      0 ≤ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
          Real.latticeTheta t (posScaleH M hM (δ • τ)) -
        Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k := fun τ _ ↦ by
    have h1 := Real.one_le_latticeTheta ht0 (posScaleH M hM (δ • τ))
    have hf_nn : 0 ≤ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k :=
      mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg τ.im_pos.le k)
    nlinarith
  have hpt_hi : ∀ τ ∈ ModularGroup.fd,
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
          Real.latticeTheta t (posScaleH M hM (δ • τ)) -
        Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k ≤
      D₀ * Real.exp (-c * Real.sqrt t) := fun τ hτ ↦ by
    let w : ℍ := posScaleH M hM (δ • τ)
    obtain ⟨γ, hγfd⟩ := ModularGroup.exists_smul_mem_fd w
    let w' : ℍ := γ • w
    have hw'_lo : (1 / 2 : ℝ) ≤ w'.im := one_half_le_im_of_mem_fd hγfd
    have hw'_hi : w'.im ≤ K * τ.im := hK τ hτ γ
    have hθ_eq : Real.latticeTheta t w = Real.latticeTheta t w' :=
      (Real.latticeTheta_smul t γ w).symm
    have hsub := latticeTheta_sub_one_le_of_mem_fd ht0 (w := w')
    have hterm1 : 2 * Real.riemannPsi (t / w'.im) ≤
        C₁ * (1 + K * τ.im) * Real.exp (-Real.pi * t / (K * τ.im)) := by
      have hexp_mono : Real.exp (-Real.pi * (t / w'.im)) ≤
          Real.exp (-Real.pi * t / (K * τ.im)) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv : t / (K * τ.im) ≤ t / w'.im :=
          div_le_div_of_nonneg_left ht0.le w'.im_pos hw'_hi
        have hmul := mul_le_mul_of_nonneg_left hdiv Real.pi_pos.le
        linarith [show -Real.pi * (t / w'.im) = -(Real.pi * (t / w'.im)) by ring,
          show -Real.pi * t / (K * τ.im) = -(Real.pi * (t / (K * τ.im))) by ring]
      by_cases hcase : 1 / 2 ≤ t / w'.im
      · have hψ1 := hψ_bound (t / w'.im) hcase
        have hC₁_ge : 2 * Cψ ≤ C₁ * (1 + K * τ.im) := by
          have hθ3 : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
          have hKy : 0 ≤ K * τ.im := mul_nonneg (zero_le_one.trans hK1) τ.im_pos.le
          dsimp only [C₁]
          nlinarith [Real.exp_pos (Real.pi / 2), mul_nonneg hC₁_pos.le hKy]
        calc 2 * Real.riemannPsi (t / w'.im)
            ≤ (2 * Cψ) * Real.exp (-Real.pi * (t / w'.im)) := by linarith
          _ ≤ (C₁ * (1 + K * τ.im)) * Real.exp (-Real.pi * t / (K * τ.im)) :=
              mul_le_mul hC₁_ge hexp_mono (Real.exp_pos _).le (by positivity)
      · push Not at hcase
        have hu_pos : 0 < t / w'.im := div_pos ht0 w'.im_pos
        have h2psi_le : 2 * Real.riemannPsi (t / w'.im) ≤ Real.jacobiTheta₃ (t / w'.im) := by
          linarith [Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hu_pos]
        have hθ3_le := jacobiTheta₃_le_mul_one_add_sqrt_inv hu_pos
        rw [one_div_div] at hθ3_le
        have hsqrt_le : 1 + Real.sqrt (w'.im / t) ≤ 2 * (1 + K * τ.im) := by
          have h1 : w'.im / t ≤ w'.im := div_le_self w'.im_pos.le ht
          have h2 : Real.sqrt (w'.im / t) ≤ 1 + w'.im / t := by
            nlinarith [Real.sq_sqrt (div_nonneg w'.im_pos.le ht0.le),
              sq_nonneg (Real.sqrt (w'.im / t) - 1)]
          linarith
        have hexp_ge1 : 1 ≤ Real.exp (Real.pi / 2) * Real.exp (-Real.pi * t / (K * τ.im)) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have hlt : t / (K * τ.im) < 1 / 2 :=
            (div_le_div_of_nonneg_left ht0.le w'.im_pos hw'_hi).trans_lt hcase
          rw [show Real.pi / 2 + -Real.pi * t / (K * τ.im) =
            Real.pi * (1 / 2 - t / (K * τ.im)) by ring]
          exact mul_nonneg Real.pi_pos.le (by linarith)
        have hθ3_nn : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
        calc 2 * Real.riemannPsi (t / w'.im)
            ≤ Real.jacobiTheta₃ 1 * (2 * (1 + K * τ.im)) :=
              (h2psi_le.trans hθ3_le).trans (mul_le_mul_of_nonneg_left hsqrt_le hθ3_nn)
          _ ≤ (Real.jacobiTheta₃ 1 * (2 * (1 + K * τ.im))) *
                (Real.exp (Real.pi / 2) * Real.exp (-Real.pi * t / (K * τ.im))) :=
              le_mul_of_one_le_right (by positivity) hexp_ge1
          _ = (2 * Real.jacobiTheta₃ 1 * Real.exp (Real.pi / 2)) * (1 + K * τ.im) *
                Real.exp (-Real.pi * t / (K * τ.im)) := by ring
          _ ≤ C₁ * (1 + K * τ.im) * Real.exp (-Real.pi * t / (K * τ.im)) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_)
                (Real.exp_pos _).le
              · dsimp only [C₁]
                linarith
              · have : 0 ≤ K * τ.im := mul_nonneg (zero_le_one.trans hK1) τ.im_pos.le
                linarith
    have hterm2 : 2 * Real.jacobiTheta₃ (t / w'.im) * Real.riemannPsi (t * w'.im) ≤
        C₂ * Real.exp (-c * Real.sqrt t) := by
      have hψ2 := hψ_bound (t * w'.im) (by nlinarith)
      have hθ3_le := jacobiTheta₃_le_mul_one_add_sqrt_inv (div_pos ht0 w'.im_pos)
      rw [one_div_div] at hθ3_le
      have hsqrt_w' : 1 + Real.sqrt (w'.im / t) ≤ 2 + w'.im := by
        have h1 : w'.im / t ≤ w'.im := div_le_self w'.im_pos.le ht
        have h2 : Real.sqrt (w'.im / t) ≤ 1 + w'.im / t := by
          nlinarith [Real.sq_sqrt (div_nonneg w'.im_pos.le ht0.le),
            sq_nonneg (Real.sqrt (w'.im / t) - 1)]
        linarith
      have hexp_split : Real.exp (-Real.pi * (t * w'.im)) ≤
          Real.exp (-Real.pi * w'.im / 2) * Real.exp (-c * Real.sqrt t) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        have hsqrt_le_t : Real.sqrt t ≤ t := by
          nlinarith [Real.sq_sqrt ht0.le, Real.one_le_sqrt.mpr ht]
        have hc_half : c ≤ 1 / 2 := min_le_right _ _
        have hcsqrt : c * Real.sqrt t ≤ t / 2 := by nlinarith [Real.sqrt_nonneg t]
        have hprod1 : Real.pi * (t - 1 / 2) * (1 / 2) ≤ Real.pi * (t - 1 / 2) * w'.im :=
          mul_le_mul_of_nonneg_left hw'_lo (mul_nonneg Real.pi_pos.le (by linarith))
        have hprod2 : (2 : ℝ) * (t - 1 / 2) * (1 / 2) ≤ Real.pi * (t - 1 / 2) * (1 / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpi2 (by linarith)) (by positivity)
        linarith
      have hw'_lin : (2 + w'.im) * Real.exp (-Real.pi * w'.im / 2) ≤ 2 + 2 / Real.pi := by
        have h1 : Real.exp (-Real.pi * w'.im / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, w'.im_pos])
        have h2 : w'.im * Real.exp (-Real.pi * w'.im / 2) ≤ 2 / Real.pi := by
          have hexp_pos_arg : Real.pi * w'.im / 2 ≤ Real.exp (Real.pi * w'.im / 2) := by
            linarith [Real.add_one_le_exp (Real.pi * w'.im / 2)]
          rw [show -Real.pi * w'.im / 2 = -(Real.pi * w'.im / 2) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          calc w'.im = (2 / Real.pi) * (Real.pi * w'.im / 2) := by field_simp [Real.pi_ne_zero]
            _ ≤ (2 / Real.pi) * Real.exp (Real.pi * w'.im / 2) :=
                mul_le_mul_of_nonneg_left hexp_pos_arg (by positivity)
        nlinarith
      have hθ3_nn : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
      calc 2 * Real.jacobiTheta₃ (t / w'.im) * Real.riemannPsi (t * w'.im)
          ≤ 2 * (Real.jacobiTheta₃ 1 * (2 + w'.im)) * (Cψ * Real.exp (-Real.pi * (t * w'.im))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (hθ3_le.trans (mul_le_mul_of_nonneg_left hsqrt_w' hθ3_nn)) zero_le_two)
              hψ2 (Real.riemannPsi_nonneg _) (by positivity)
        _ ≤ 2 * (Real.jacobiTheta₃ 1 * (2 + w'.im)) *
              (Cψ * (Real.exp (-Real.pi * w'.im / 2) * Real.exp (-c * Real.sqrt t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split hCψ.le)
              (by positivity)
        _ = (2 * Real.jacobiTheta₃ 1 * Cψ) *
              ((2 + w'.im) * Real.exp (-Real.pi * w'.im / 2)) * Real.exp (-c * Real.sqrt t) := by
            ring
        _ ≤ C₂ * Real.exp (-c * Real.sqrt t) := by
            dsimp only [C₂]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw'_lin (by positivity)) (Real.exp_pos _).le
    have hamgm : -(a / 2) * τ.im - Real.pi * t / (K * τ.im) ≤ -c * Real.sqrt t := by
      let u₁ : ℝ := Real.sqrt ((a / 2) * τ.im)
      let u₂ : ℝ := Real.sqrt (Real.pi * t / (K * τ.im))
      have hu₁2 : u₁ ^ 2 = (a / 2) * τ.im := Real.sq_sqrt (by positivity)
      have hu₂2 : u₂ ^ 2 = Real.pi * t / (K * τ.im) := Real.sq_sqrt (by positivity)
      have hprod : u₁ * u₂ = Real.sqrt (a * Real.pi / (2 * K)) * Real.sqrt t := by
        rw [← Real.sqrt_mul (by positivity),
          show ((a / 2) * τ.im) * (Real.pi * t / (K * τ.im)) =
            (a * Real.pi / (2 * K)) * t by field_simp [τ.im_ne_zero],
          Real.sqrt_mul (by positivity)]
      have hsq : 2 * (u₁ * u₂) ≤ u₁ ^ 2 + u₂ ^ 2 := by nlinarith [sq_nonneg (u₁ - u₂)]
      have hc_le : c * Real.sqrt t ≤ c₁ * Real.sqrt t :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg t)
      dsimp only [c₁] at hc_le
      linarith
    have hlin_y : (1 + K * τ.im) * Real.exp (-(a / 2) * τ.im) ≤ 1 + 2 * K / a := by
      have h1 : Real.exp (-(a / 2) * τ.im) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [τ.im_pos])
      have h2 : (K * τ.im) * Real.exp (-(a / 2) * τ.im) ≤ 2 * K / a := by
        have hexp_pos_arg : (a / 2) * τ.im ≤ Real.exp ((a / 2) * τ.im) := by
          linarith [Real.add_one_le_exp ((a / 2) * τ.im)]
        rw [show -(a / 2) * τ.im = -((a / 2) * τ.im) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)]
        calc K * τ.im = (2 * K / a) * ((a / 2) * τ.im) := by field_simp [ha.ne']
          _ ≤ (2 * K / a) * Real.exp ((a / 2) * τ.im) :=
              mul_le_mul_of_nonneg_left hexp_pos_arg (by positivity)
      nlinarith
    have hpet_le1 : Real.exp (-a * τ.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [τ.im_pos])
    have hθ_sub_nn : 0 ≤ Real.latticeTheta t w' - 1 := by
      linarith [Real.one_le_latticeTheta ht0 w']
    calc Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k * Real.latticeTheta t w -
          Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k
        = (Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k) * (Real.latticeTheta t w' - 1) := by
          rw [hθ_eq]
          ring
      _ ≤ (Cf * Real.exp (-a * τ.im)) *
            (C₁ * (1 + K * τ.im) * Real.exp (-Real.pi * t / (K * τ.im)) +
              C₂ * Real.exp (-c * Real.sqrt t)) :=
          mul_le_mul (hf_dec τ hτ) (hsub.trans (add_le_add hterm1 hterm2)) hθ_sub_nn
            (by positivity)
      _ = Cf * C₁ * ((1 + K * τ.im) * Real.exp (-(a / 2) * τ.im)) *
            Real.exp (-(a / 2) * τ.im - Real.pi * t / (K * τ.im)) +
          Cf * Real.exp (-a * τ.im) * (C₂ * Real.exp (-c * Real.sqrt t)) := by
          have hexp_split2 : Real.exp (-a * τ.im) * Real.exp (-Real.pi * t / (K * τ.im)) =
              Real.exp (-(a / 2) * τ.im) *
                Real.exp (-(a / 2) * τ.im - Real.pi * t / (K * τ.im)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          calc (Cf * Real.exp (-a * τ.im)) *
                (C₁ * (1 + K * τ.im) * Real.exp (-Real.pi * t / (K * τ.im)) +
                  C₂ * Real.exp (-c * Real.sqrt t))
              = Cf * C₁ * (1 + K * τ.im) *
                  (Real.exp (-a * τ.im) * Real.exp (-Real.pi * t / (K * τ.im))) +
                Cf * Real.exp (-a * τ.im) * (C₂ * Real.exp (-c * Real.sqrt t)) := by ring
            _ = _ := by
                rw [hexp_split2]
                ring
      _ ≤ Cf * C₁ * (1 + 2 * K / a) * Real.exp (-c * Real.sqrt t) +
            Cf * 1 * (C₂ * Real.exp (-c * Real.sqrt t)) :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hlin_y (by positivity))
              (Real.exp_le_exp.mpr hamgm) (Real.exp_pos _).le (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpet_le1 hCf.le)
              (by positivity))
      _ = D₀ * Real.exp (-c * Real.sqrt t) := by
          dsimp only [D₀]
          ring
  have hint_nn : 0 ≤ ∫ τ in ModularGroup.fd,
      (Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
          Real.latticeTheta t (posScaleH M hM (δ • τ)) -
        Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k) :=
    setIntegral_nonneg ModularGroup.isClosed_fd.measurableSet hpt_nn
  rw [abs_of_nonneg hint_nn]
  calc ∫ τ in ModularGroup.fd, _
      ≤ ∫ _ in ModularGroup.fd, D₀ * Real.exp (-c * Real.sqrt t) :=
        setIntegral_mono_on (hint_θ.sub hint_pet)
          (integrableOn_const ModularGroup.volume_fd_lt_top.ne)
          ModularGroup.isClosed_fd.measurableSet hpt_hi
    _ = (volFd * D₀) * Real.exp (-c * Real.sqrt t) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
        dsimp only [volFd]
        ring

private lemma scaledLatticeThetaIntegral_sub_isBigO_rpow {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) (r : ℝ) :
    (fun t : ℝ ↦ scaledLatticeThetaIntegral f M t - gamma0PeterssonSelf f) =O[atTop]
      fun t : ℝ ↦ t ^ r := by
  let term : SL(2, ℤ) ⧸ (Gamma0 N).withCenter → ℝ → ℝ := fun q t ↦
    (∫ τ in ModularGroup.fd,
        Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
          Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ))) -
      (∫ τ in ModularGroup.fd,
        Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k)
  have hsum_bigO : (∑ q ∈ Finset.univ, term q) =O[atTop] fun t : ℝ ↦ t ^ r := by
    refine Asymptotics.IsBigO.sum fun q _ ↦ ?_
    obtain ⟨D, c, _, hc, hbound⟩ := coset_theta_sub_one_exp_sqrt_bound f (q.out)⁻¹ hM
    refine (IsBigO.of_bound D ?_).trans (exp_neg_mul_sqrt_isBigO_rpow hc r)
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hbound t ht
  refine (Complex.isBigO_ofReal_left.mpr hsum_bigO).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Finset.sum_apply, term, scaledLatticeThetaIntegral, gamma0PeterssonSelf,
    hM, ht, ↓reduceDIte, ↓reduceIte, ← Complex.ofReal_sub, Finset.sum_sub_distrib]

/-- The weight-$1$ Mellin `WeakFEPair` attached to `scaledLatticeThetaIntegral f M` ($M > 0$),
with constant terms `f₀ = g₀ = gamma0PeterssonSelf f` and root number `ε = 1`. -/
def thetaWeakFEPair {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) : WeakFEPair ℂ where
  f := scaledLatticeThetaIntegral f M
  g := scaledLatticeThetaIntegral f M
  k := 1
  ε := 1
  f₀ := gamma0PeterssonSelf f
  g₀ := gamma0PeterssonSelf f
  hf_int := (continuousOn_scaledLatticeThetaIntegral f hM).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_scaledLatticeThetaIntegral f hM).locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq _ hx := scaledLatticeThetaIntegral_inv f hM hx
  hf_top := scaledLatticeThetaIntegral_sub_isBigO_rpow f hM
  hg_top := scaledLatticeThetaIntegral_sub_isBigO_rpow f hM

/-- Left component function of `ModularForm.thetaWeakFEPair`. -/
@[simp]
theorem thetaWeakFEPair_f {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) :
    (thetaWeakFEPair f M hM).f = scaledLatticeThetaIntegral f M := by
  unfold thetaWeakFEPair
  rfl

/-- Constant term of `ModularForm.thetaWeakFEPair`. -/
@[simp]
theorem thetaWeakFEPair_f₀ {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) :
    (thetaWeakFEPair f M hM).f₀ = gamma0PeterssonSelf f := by
  unfold thetaWeakFEPair
  rfl

/-- Functional-equation weight of `ModularForm.thetaWeakFEPair`. -/
@[simp]
theorem thetaWeakFEPair_k {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) :
    (thetaWeakFEPair f M hM).k = 1 := by
  unfold thetaWeakFEPair
  rfl

/-- Right constant term of `ModularForm.thetaWeakFEPair`. -/
@[simp]
theorem thetaWeakFEPair_g₀ {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) :
    (thetaWeakFEPair f M hM).g₀ = gamma0PeterssonSelf f := by
  unfold thetaWeakFEPair
  rfl

/-- Root number of `ModularForm.thetaWeakFEPair`. -/
@[simp]
theorem thetaWeakFEPair_ε {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) :
    (thetaWeakFEPair f M hM).ε = 1 := by
  unfold thetaWeakFEPair
  rfl

end ThetaWeakFEPair

/-! ### 3. Möbius Divisor Combination and Analytic Continuation -/

section CompletedAndRegContinuation

private lemma div_pos_of_mem_divisors {N : ℕ} [NeZero N] {d : ℕ} (hd : d ∈ N.divisors) :
    0 < N / d :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)

/-- The completed Möbius-filtered Rankin–Selberg function
$\widetilde{\Lambda}_f(s) = \frac{1}{2} N^{-s} \sum_{d \mid N} \mu(d)\,d^{-s}\,P_{N/d}.\Lambda(s)$,
holomorphic on $\mathbb{C} \setminus \{0, 1\}$. -/
def completedRankinSelberg {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (N : ℂ) ^ (-s) *
    ∑ d ∈ N.divisors.attach,
      (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (thetaWeakFEPair f (N / d.1)
          (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
            (Nat.pos_of_mem_divisors d.2))).Λ s

/-- Definitional unfolding of `ModularForm.completedRankinSelberg`. -/
theorem completedRankinSelberg_def {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) :
    completedRankinSelberg f s =
      (2 : ℂ)⁻¹ * (N : ℂ) ^ (-s) *
        ∑ d ∈ N.divisors.attach,
          (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
            (thetaWeakFEPair f (N / d.1)
              (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
                (Nat.pos_of_mem_divisors d.2))).Λ s := by
  unfold completedRankinSelberg
  rfl

/-- Regularized completed Rankin–Selberg function continuing $(s - 1) \widetilde{\Lambda}_f(s)$
holomorphically across $s = 1$ onto all of $\mathbb{C} \setminus \{0\}$. -/
def completedRankinSelbergReg {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (N : ℂ) ^ (-s) *
    ∑ d ∈ N.divisors.attach,
      (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        ((s - 1) * (thetaWeakFEPair f (N / d.1) (div_pos_of_mem_divisors d.2)).Λ₀ s -
          ((s - 1) / s) * gamma0PeterssonSelf f + gamma0PeterssonSelf f)

/-- The archimedean Gamma factor
$\gamma_k(s) = \pi^{-s} \Gamma(s) (4 \pi)^{-(s + k - 1)} \Gamma(s + k - 1)$ of the weight-$k$
Rankin–Selberg integral. -/
def rankinSelbergArchFactor (k : ℕ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
    (4 * Real.pi : ℂ) ^ (-(s + (k : ℂ) - 1)) * Complex.Gamma (s + (k : ℂ) - 1)

/-- Definitional unfolding of `ModularForm.rankinSelbergArchFactor`. -/
theorem rankinSelbergArchFactor_def (k : ℕ) (s : ℂ) :
    rankinSelbergArchFactor k s =
      (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
        (4 * Real.pi : ℂ) ^ (-(s + (k : ℂ) - 1)) * Complex.Gamma (s + (k : ℂ) - 1) := by
  unfold rankinSelbergArchFactor
  rfl

/-- Meromorphic continuation $R_f(s) = \widetilde{\Lambda}_f(s) / \gamma_k(s)$ of the diagonal
Rankin–Selberg $L$-function across $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\} \setminus \{1\}$. -/
def rankinSelbergContinuation {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) : ℂ :=
  completedRankinSelberg f s / rankinSelbergArchFactor k s

/-- Definitional unfolding of `ModularForm.rankinSelbergContinuation`. -/
theorem rankinSelbergContinuation_def {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) :
    rankinSelbergContinuation f s = completedRankinSelberg f s / rankinSelbergArchFactor k s := by
  unfold rankinSelbergContinuation
  rfl

/-- Holomorphic continuation of $(s - 1) R_f(s)$ across the entire open right half-plane
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$ (including $s = 1$). -/
def rankinSelbergRegContinuation {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) : ℂ :=
  completedRankinSelbergReg f s / rankinSelbergArchFactor k s

private lemma differentiableAt_nat_cpow_neg {m : ℕ} (hm : 0 < m) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (m : ℂ) ^ (-z)) s := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfn : (fun z : ℂ ↦ (m : ℂ) ^ (-z)) = fun z : ℂ ↦ Complex.exp (Complex.log m * (-z)) := by
    ext z
    exact Complex.cpow_def_of_ne_zero hm_ne (-z)
  rw [hfn]
  exact ((differentiableAt_const _).mul differentiableAt_id.neg).cexp

private lemma differentiableAt_pos_ofReal_cpow_neg {c : ℝ} (hc : 0 < c)
    {g : ℂ → ℂ} {s : ℂ} (hg : DifferentiableAt ℂ g s) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (c : ℂ) ^ (-g z)) s := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hfn : (fun z : ℂ ↦ (c : ℂ) ^ (-g z)) =
      fun z : ℂ ↦ Complex.exp (Complex.log c * (-g z)) := by
    ext z
    exact Complex.cpow_def_of_ne_zero hc_ne (-g z)
  rw [hfn]
  exact ((differentiableAt_const _).mul hg.neg).cexp

/-- For $1 \le k$ and $0 < \mathrm{Re}(s)$, `rankinSelbergArchFactor k s` is nonzero. -/
theorem rankinSelbergArchFactor_ne_zero {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    rankinSelbergArchFactor k s ≠ 0 := by
  have hπ : (Real.pi : ℂ) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  have h4π : (4 * Real.pi : ℂ) ^ (-(s + (k : ℂ) - 1)) ≠ 0 := by
    have h4 : (4 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
    rw [Complex.cpow_def_of_ne_zero h4]
    exact Complex.exp_ne_zero _
  have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hsk_pos : 0 < (s + (k : ℂ) - 1).re := by
    simp only [sub_re, add_re, natCast_re, one_re]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := mod_cast hk
    linarith
  have hGsk : Complex.Gamma (s + (k : ℂ) - 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hsk_pos
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hπ hGs) h4π) hGsk

/-- For $1 \le k$ and $0 < \mathrm{Re}(s)$, `rankinSelbergArchFactor k` is complex-differentiable
at $s$. -/
theorem differentiableAt_rankinSelbergArchFactor {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (rankinSelbergArchFactor k) s := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z)) s :=
    differentiableAt_pos_ofReal_cpow_neg Real.pi_pos differentiableAt_id
  have h2 : DifferentiableAt ℂ Complex.Gamma s :=
    Complex.differentiableAt_Gamma s fun m hm ↦ by
      have hm_re := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at hm_re
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ (4 * Real.pi : ℂ) ^ (-(z + (k : ℂ) - 1))) s := by
    have hcast : (fun z : ℂ ↦ (4 * Real.pi : ℂ) ^ (-(z + (k : ℂ) - 1))) =
        fun z : ℂ ↦ ((4 * Real.pi : ℝ) : ℂ) ^ (-(z + (k : ℂ) - 1)) := by
      push_cast
      rfl
    rw [hcast]
    exact differentiableAt_pos_ofReal_cpow_neg (by positivity)
      ((differentiableAt_id.add_const (k : ℂ)).sub_const 1)
  have hsk_pos : 0 < (s + (k : ℂ) - 1).re := by
    simp only [sub_re, add_re, natCast_re, one_re]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := mod_cast hk
    linarith
  have h4 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + (k : ℂ) - 1)) s :=
    (Complex.differentiableAt_Gamma (s + (k : ℂ) - 1) fun m hm ↦ by
      have hm_re := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at hm_re
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      ((differentiableAt_id.add_const (k : ℂ)).sub_const 1)
  exact ((h1.mul h2).mul h3).mul h4

/-- Complex differentiability of `completedRankinSelberg f` at every $s \notin \{0, 1\}$. -/
theorem differentiableAt_completedRankinSelberg {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (completedRankinSelberg f) s := by
  refine ((differentiableAt_const _).mul
    (differentiableAt_nat_cpow_neg (NeZero.pos N) s)).mul
    (DifferentiableAt.fun_sum (u := N.divisors.attach) fun d _ ↦ ?_)
  have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
  have hs1' : s ≠ ((1 : ℝ) : ℂ) := by simpa using hs1
  exact ((differentiableAt_const _).mul (differentiableAt_nat_cpow_neg hd_pos s)).mul
    ((thetaWeakFEPair f (N / d.1) (div_pos_of_mem_divisors d.2)).differentiableAt_Λ
      (Or.inl hs0) (Or.inl hs1'))

/-- Complex differentiability of `completedRankinSelbergReg f` at every $s \ne 0$ (including
$s = 1$). -/
theorem differentiableAt_completedRankinSelbergReg {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs0 : s ≠ 0) :
    DifferentiableAt ℂ (completedRankinSelbergReg f) s := by
  refine ((differentiableAt_const _).mul
    (differentiableAt_nat_cpow_neg (NeZero.pos N) s)).mul
    (DifferentiableAt.fun_sum (u := N.divisors.attach) fun d _ ↦ ?_)
  have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
  let P := thetaWeakFEPair f (N / d.1) (div_pos_of_mem_divisors d.2)
  have hP0 : DifferentiableAt ℂ P.Λ₀ s := P.differentiable_Λ₀ s
  have hinner : DifferentiableAt ℂ
      (fun z : ℂ ↦ (z - 1) * P.Λ₀ z - ((z - 1) / z) * gamma0PeterssonSelf f +
        gamma0PeterssonSelf f) s :=
    (((differentiableAt_id.sub_const 1).mul hP0).sub
      (((differentiableAt_id.sub_const 1).div differentiableAt_id hs0).mul_const _)).add_const _
  exact ((differentiableAt_const _).mul (differentiableAt_nat_cpow_neg hd_pos s)).mul hinner

/-- Away from $s = 1$, `completedRankinSelbergReg f s = (s - 1) * completedRankinSelberg f s`. -/
theorem completedRankinSelbergReg_eq_sub_one_mul {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs1 : s ≠ 1) :
    completedRankinSelbergReg f s = (s - 1) * completedRankinSelberg f s := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  simp only [completedRankinSelbergReg, completedRankinSelberg]
  rw [mul_left_comm (s - 1) ((2 : ℂ)⁻¹ * (N : ℂ) ^ (-s))]
  refine congrArg ((2 : ℂ)⁻¹ * (N : ℂ) ^ (-s) * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let P := thetaWeakFEPair f (N / d.1) (div_pos_of_mem_divisors d.2)
  have hΛ : P.Λ s = P.Λ₀ s - (1 / s) * gamma0PeterssonSelf f -
      (1 / (1 - s)) * gamma0PeterssonSelf f := by
    simp [WeakFEPair.Λ, P, thetaWeakFEPair]
  change (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
      ((s - 1) * P.Λ₀ s - ((s - 1) / s) * gamma0PeterssonSelf f + gamma0PeterssonSelf f) =
    (s - 1) * ((ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) * P.Λ s)
  rw [hΛ]
  have hcancel : (s - 1) * (1 / (1 - s)) = -1 := by
    field_simp [h1s]
    ring
  calc (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        ((s - 1) * P.Λ₀ s - ((s - 1) / s) * gamma0PeterssonSelf f + gamma0PeterssonSelf f)
      = (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
          ((s - 1) * P.Λ₀ s - (s - 1) * (1 / s) * gamma0PeterssonSelf f -
            ((s - 1) * (1 / (1 - s))) * gamma0PeterssonSelf f) := by
          rw [hcancel]
          ring
    _ = (s - 1) * ((ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
          (P.Λ₀ s - (1 / s) * gamma0PeterssonSelf f -
            (1 / (1 - s)) * gamma0PeterssonSelf f)) := by ring

/-- For $1 \le k$, `rankinSelbergContinuation f` is complex-differentiable at every
$s \in \mathbb{C}$ with $0 < \mathrm{Re}(s)$ and $s \ne 1$. -/
theorem differentiableAt_rankinSelbergContinuation {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (rankinSelbergContinuation f) s := by
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  exact (differentiableAt_completedRankinSelberg f hs0 hs1).div
    (differentiableAt_rankinSelbergArchFactor hk hs)
    (rankinSelbergArchFactor_ne_zero hk hs)

/-- For $1 \le k$, `rankinSelbergRegContinuation f` is holomorphic across the entire open right
half-plane $\{s \in \mathbb{C} : 0 < \mathrm{Re}(s)\}$ (including $s = 1$). -/
theorem differentiableOn_rankinSelbergRegContinuation {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) :
    DifferentiableOn ℂ (rankinSelbergRegContinuation f) {s : ℂ | 0 < s.re} := fun s hs ↦ by
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  exact ((differentiableAt_completedRankinSelbergReg f hs0).div
    (differentiableAt_rankinSelbergArchFactor hk hs)
    (rankinSelbergArchFactor_ne_zero hk hs)).differentiableWithinAt

/-- Away from $s = 1$, `rankinSelbergRegContinuation f s = (s - 1) * rankinSelbergContinuation f s`.
-/
theorem rankinSelbergRegContinuation_eq_sub_one_mul {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs1 : s ≠ 1) :
    rankinSelbergRegContinuation f s = (s - 1) * rankinSelbergContinuation f s := by
  rw [rankinSelbergRegContinuation, rankinSelbergContinuation,
    completedRankinSelbergReg_eq_sub_one_mul f hs1, mul_div_assoc]

/-- Concrete level-$1$, weight-$12$ non-vacuity witness: Ramanujan's modular discriminant $\Delta$
has a strictly nonzero regularized Rankin–Selberg value at $s = 1$. -/
theorem exists_cuspForm_rankinSelbergRegContinuation_one_ne_zero :
    ∃ f : CuspForm ((Gamma1 1).map (mapGL ℝ)) (12 : ℤ),
      f ≠ 0 ∧ rankinSelbergRegContinuation (N := 1) (k := 12) f 1 ≠ 0 := by
  let f : CuspForm ((Gamma1 1).map (mapGL ℝ)) (12 : ℤ) :=
    CuspForm.discriminant.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma1 1))
  have hf_ne : f ≠ 0 := by
    intro h0
    have hval :=
      congrArg (fun g : CuspForm ((Gamma1 1).map (mapGL ℝ)) (12 : ℤ) ↦ g UpperHalfPlane.I) h0
    have hdisc : ModularForm.discriminant UpperHalfPlane.I = 0 := by
      simpa [f] using hval
    exact ModularForm.discriminant_ne_zero UpperHalfPlane.I hdisc
  refine ⟨f, hf_ne, ?_⟩
  have hGamma0 : Gamma0 1 = Gamma1 1 := by
    ext γ
    simp [Gamma1_mem, Subsingleton.elim (γ 0 0 : ZMod 1) 1,
      Subsingleton.elim (γ 1 1 : ZMod 1) 1, Subsingleton.elim (γ 1 0 : ZMod 1) 0]
  have hpet_eq : gamma0PeterssonSelf f = CuspForm.peterssonInnerCosets f f := by
    rw [gamma0PeterssonSelf_def, CuspForm.peterssonInnerCosets_def, Complex.ofReal_sum]
    have hcongr : ∀ (Γ₁ Γ₂ : Subgroup SL(2, ℤ)) [Γ₁.FiniteIndex] [Γ₂.FiniteIndex] (_ : Γ₁ = Γ₂),
        (∑ q : SL(2, ℤ) ⧸ Γ₁.withCenter,
          ((∫ τ in ModularGroup.fd,
            Complex.normSq ((⇑f ∣[(12 : ℤ)] (q.out)⁻¹) τ) * τ.im ^ (12 : ℤ) : ℝ) : ℂ)) =
        ∑ q : SL(2, ℤ) ⧸ Γ₂.withCenter,
          UpperHalfPlane.peterssonInner (12 : ℤ) ModularGroup.fd
            (⇑f ∣[(12 : ℤ)] (q.out)⁻¹) (⇑f ∣[(12 : ℤ)] (q.out)⁻¹) := by
      rintro Γ₁ _ _ _ rfl
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact (UpperHalfPlane.peterssonInner_self_eq_ofReal (12 : ℤ) ModularGroup.fd _).symm
    exact hcongr (Gamma0 1) (Gamma1 1) hGamma0
  have hpet_ne : gamma0PeterssonSelf f ≠ 0 := by
    rw [hpet_eq]
    exact fun h0 ↦ hf_ne (CuspForm.peterssonInnerCosets_definite f h0)
  have hcomp : completedRankinSelbergReg (N := 1) (k := 12) f 1 =
      (2 : ℂ)⁻¹ * gamma0PeterssonSelf f := by
    have hsum :
        (∑ d ∈ (1 : ℕ).divisors.attach,
          (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-1 : ℂ) *
            ((1 - 1) * (thetaWeakFEPair f (1 / d.1) (div_pos_of_mem_divisors d.2)).Λ₀ 1 -
              ((1 - 1) / 1) * gamma0PeterssonSelf f + gamma0PeterssonSelf f)) =
          gamma0PeterssonSelf f := by
      have hatt : (1 : ℕ).divisors.attach = {⟨1, by simp⟩} := by
        ext x
        simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.ext_iff, true_iff]
        simpa [Nat.divisors_one] using x.2
      rw [hatt, Finset.sum_singleton]
      simp
    simp only [completedRankinSelbergReg, hsum, Nat.cast_one, Complex.one_cpow, mul_one]
  have hcomp_ne : completedRankinSelbergReg (N := 1) (k := 12) f 1 ≠ 0 := by
    rw [hcomp]
    exact mul_ne_zero (inv_ne_zero two_ne_zero) hpet_ne
  exact div_ne_zero hcomp_ne (rankinSelbergArchFactor_ne_zero (by omega) (by simp))

end CompletedAndRegContinuation

end PaperLib.ModularForm
