module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Single-Delay Characteristic Quasi-Polynomials and Krall's Asymptotic Root Chains

Entire complex calculus, asymptotic neutral root grids, Rouché perturbation theory, and Krall's
neutral and advanced-type root-chain theorems for $H(z) = P(z) - e^{-\tau z} Q(z)$ with
$P, Q \in \mathbb{R}[X]$ and $\tau > 0$.

## Main definitions

- `PaperLib.Polynomial.delayQuasiPoly`: single-delay characteristic quasi-polynomial
  $H(z) = P(z) - e^{-\tau z} Q(z)$.
- `PaperLib.Polynomial.neutralRootGrid`: asymptotic neutral root grid
  $w_k = \tau^{-1}(\log|\beta_1 / \alpha_1| + i(\arg(\beta_1 / \alpha_1) + 2\pi k))$.

## Main results

- `PaperLib.Polynomial.delayQuasiPoly_def`, `PaperLib.Polynomial.delayQuasiPoly_conj`,
  `PaperLib.Polynomial.neutralRootGrid_def`, `PaperLib.Polynomial.neutralRootGrid_re`,
  `PaperLib.Polynomial.neutralRootGrid_im`, `PaperLib.Polynomial.exp_mul_neutralRootGrid`
- `PaperLib.Polynomial.analyticOnNhd_delayQuasiPoly`,
  `PaperLib.Polynomial.hasDerivAt_delayQuasiPoly`,
  `PaperLib.Polynomial.differentiable_delayQuasiPoly`,
  `PaperLib.Polynomial.exists_delayQuasiPoly_ne_zero`
- `PaperLib.Polynomial.exists_neutral_root_chain_delayQuasiPoly`: Krall's neutral root-chain
  theorem ($\deg P = \deg Q$).
- `PaperLib.Polynomial.finite_re_le_roots_delayQuasiPoly_of_natDegree_lt`,
  `PaperLib.Polynomial.finite_re_neg_roots_delayQuasiPoly_of_natDegree_lt`,
  `PaperLib.Polynomial.exists_re_tendsto_atTop_roots_delayQuasiPoly_of_natDegree_lt`,
  `PaperLib.Polynomial.infinite_re_nonneg_roots_delayQuasiPoly_of_natDegree_lt`,
  `PaperLib.Polynomial.infinite_re_ge_max_roots_delayQuasiPoly_of_natDegree_lt`: Krall's
  advanced-type finiteness and unstable root-chain theorems ($\deg P < \deg Q$).
- `PaperLib.Polynomial.delayQuasiPoly_C_eq_zero_iff`,
  `PaperLib.Polynomial.delayQuasiPoly_X_add_C_two_ne_zero_of_re_nonneg`,
  `PaperLib.Polynomial.re_nonneg_roots_delayQuasiPoly_X_add_C_two_eq_empty`

## References

- Allan M. Krall, *On the real parts of zeros of exponential polynomials*,
  Bull. Amer. Math. Soc. 70 (1964), no. 2, 291–292,
  `doi:10.1090/s0002-9904-1964-11129-0`.
- Richard Bellman and Kenneth L. Cooke, *Differential-Difference Equations*,
  Mathematics in Science and Engineering, Elsevier, 1963,
  `doi:10.1016/s0076-5392(09)x6010-8`.
- Jack K. Hale and Sjoerd M. Verduyn Lunel, *Introduction to Functional Differential Equations*,
  Applied Mathematical Sciences, Springer, 1993,
  `doi:10.1007/978-1-4612-4342-7`.
- Odo Diekmann, Sjoerd M. Verduyn Lunel, Stephan A. van Gils, and Hanns-Otto Walther,
  *Delay Equations*, Applied Mathematical Sciences, Springer, 1995,
  `doi:10.1007/978-1-4612-4206-2`.
-/

public section

namespace PaperLib.Polynomial

open Complex Metric Set Filter _root_.Polynomial
open scoped Topology

section Helpers

private lemma cast_natAbs_eq_abs (k : ℤ) : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
  rcases Int.natAbs_eq k with hk | hk
  · conv_rhs => rw [hk]
    simp
  · conv_rhs => rw [hk]
    simp

private noncomputable def polyRelRem (P : ℝ[X]) (z : ℂ) : ℂ :=
  (∑ j ∈ Finset.range P.natDegree, (P.coeff j : ℂ) * z ^ j) /
    ((P.leadingCoeff : ℂ) * z ^ P.natDegree)

private noncomputable def polyTailConst (P : ℝ[X]) : ℝ :=
  (∑ j ∈ Finset.range P.natDegree, |P.coeff j|) / |P.leadingCoeff|

private lemma polyTailConst_nonneg (P : ℝ[X]) : 0 ≤ polyTailConst P :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)

private lemma aeval_eq_leadingCoeff_mul_one_add_polyRelRem {P : ℝ[X]} (hP : P ≠ 0) {z : ℂ}
    (hz : z ≠ 0) : aeval z P = (P.leadingCoeff : ℂ) * z ^ P.natDegree * (1 + polyRelRem P z) := by
  have hden : (P.leadingCoeff : ℂ) * z ^ P.natDegree ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)) (pow_ne_zero _ hz)
  have hsum : aeval z P = (P.leadingCoeff : ℂ) * z ^ P.natDegree +
      ∑ j ∈ Finset.range P.natDegree, (P.coeff j : ℂ) * z ^ j := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree]
    simp only [Complex.real_smul]; ring
  rw [hsum, polyRelRem, mul_add, mul_one, mul_div_cancel₀ _ hden]

private lemma norm_exp_neg_mul_sub_le {τ r : ℝ} (hτ : 0 < τ) {c z : ℂ} (hz : z ∈ closedBall c r) :
    ‖Complex.exp (-(τ : ℂ) * (z - c))‖ ≤ Real.exp (τ * r) := by
  rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr; refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) hτ.le

private lemma norm_polyRelRem_le {P : ℝ[X]} (hP : P ≠ 0) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖polyRelRem P z‖ ≤ polyTailConst P / ‖z‖ := by
  have hlc_pos : 0 < |P.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hP)
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz
  rw [polyRelRem, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have h1 := mul_le_mul_of_nonneg_right
    (norm_sum_le (Finset.range P.natDegree) fun j ↦ (P.coeff j : ℂ) * z ^ j) hz_pos.le
  have h2 : (∑ j ∈ Finset.range P.natDegree, ‖(P.coeff j : ℂ) * z ^ j‖) * ‖z‖ ≤
      (∑ j ∈ Finset.range P.natDegree, |P.coeff j|) * ‖z‖ ^ P.natDegree := by
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Finset.mem_range.mp hj)) (abs_nonneg _)
  rw [polyTailConst, div_div,
    div_le_div_iff₀ (mul_pos hlc_pos (pow_pos hz_pos _)) (mul_pos hlc_pos hz_pos)]
  nlinarith

private lemma norm_one_add_polyRelRem_bounds {P : ℝ[X]} (hP : P ≠ 0) {z : ℂ}
    (hz1 : 1 ≤ ‖z‖) (hz2 : 2 * polyTailConst P ≤ ‖z‖) :
    1 / 2 ≤ ‖1 + polyRelRem P z‖ ∧ ‖1 + polyRelRem P z‖ ≤ 3 / 2 := by
  have hrem : ‖polyRelRem P z‖ ≤ 1 / 2 :=
    (norm_polyRelRem_le hP hz1).trans ((div_le_iff₀ (zero_lt_one.trans_le hz1)).mpr (by linarith))
  have h1 := norm_sub_norm_le (1 : ℂ) (-polyRelRem P z)
  have h2 := norm_add_le (1 : ℂ) (polyRelRem P z)
  simp only [norm_one, norm_neg, sub_neg_eq_add] at h1; simp only [norm_one] at h2
  exact ⟨by linarith, by linarith⟩

private lemma norm_aeval_bounds_of_large {P : ℝ[X]} (hP : P ≠ 0) {z : ℂ}
    (hz1 : 1 ≤ ‖z‖) (hz2 : 2 * polyTailConst P ≤ ‖z‖) :
    (1 / 2) * |P.leadingCoeff| * ‖z‖ ^ P.natDegree ≤ ‖aeval z P‖ ∧
      ‖aeval z P‖ ≤ (3 / 2) * |P.leadingCoeff| * ‖z‖ ^ P.natDegree := by
  obtain ⟨hlo, hhi⟩ := norm_one_add_polyRelRem_bounds hP hz1 hz2
  rw [aeval_eq_leadingCoeff_mul_one_add_polyRelRem hP (norm_pos_iff.mp (zero_lt_one.trans_le hz1)),
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hnn : 0 ≤ |P.leadingCoeff| * ‖z‖ ^ P.natDegree := by positivity
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hlo hnn],
    by nlinarith [mul_le_mul_of_nonneg_left hhi hnn]⟩

private lemma exists_real_aeval_ne_zero {P : ℝ[X]} (hP : P ≠ 0) : ∃ x : ℝ, aeval (x : ℂ) P ≠ 0 := by
  let x : ℝ := max 1 (2 * polyTailConst P)
  have hnx : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (le_max_left _ _))]
  have hx1 : 1 ≤ ‖(x : ℂ)‖ := by rw [hnx]; exact le_max_left _ _
  have hlo := (norm_aeval_bounds_of_large hP hx1 (by rw [hnx]; exact le_max_right _ _)).1
  have hlc : 0 < |P.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hP)
  exact ⟨x, norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlo)⟩

private lemma injective_of_mem_ball_im_grid {ι : Type*} {z c : ι → ℂ} {k : ι → ℤ} {a τ r : ℝ}
    (hk : Function.Injective k) (hτ : 0 < τ) (hr : r ≤ Real.pi / (2 * τ))
    (hball : ∀ i, z i ∈ ball (c i) r)
    (him : ∀ i, (c i).im = (a + 2 * (k i : ℝ) * Real.pi) / τ) : Function.Injective z := by
  intro i₁ i₂ heq; by_contra hne
  have hk_ne : k i₁ - k i₂ ≠ 0 := sub_ne_zero.mpr (hk.ne hne)
  have hsep : 2 * (Real.pi / τ) ≤ ‖c i₁ - c i₂‖ := by
    refine (by ring : 2 * (Real.pi / τ) = 2 * Real.pi / τ).trans_le
      (le_trans ?_ (Complex.abs_im_le_norm _))
    rw [Complex.sub_im, him i₁, him i₂,
      show (a + 2 * (k i₁ : ℝ) * Real.pi) / τ - (a + 2 * (k i₂ : ℝ) * Real.pi) / τ =
        ((k i₁ - k i₂ : ℤ) : ℝ) * (2 * Real.pi / τ) by push_cast; ring,
      abs_mul, abs_div, abs_of_pos Real.two_pi_pos, abs_of_pos hτ, ← cast_natAbs_eq_abs]
    exact le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk_ne))
  have d1 := (mem_closedBall_iff_norm.mp (ball_subset_closedBall (hball i₁))).trans hr
  have d2 : ‖z i₁ - c i₂‖ ≤ Real.pi / (2 * τ) :=
    heq ▸ (mem_closedBall_iff_norm.mp (ball_subset_closedBall (hball i₂))).trans hr
  have htri := norm_add_le (c i₁ - z i₁) (z i₁ - c i₂)
  rw [sub_add_sub_cancel, norm_sub_rev (c i₁) (z i₁)] at htri
  have hsum : Real.pi / (2 * τ) + Real.pi / (2 * τ) = Real.pi / τ := by ring
  linarith [div_pos Real.pi_pos hτ]

end Helpers

section Basic

/-- Single-delay characteristic quasi-polynomial $H(z) = P(z) - e^{-\tau z} Q(z)$ associated with
real polynomials $P, Q \in \mathbb{R}[X]$ and delay parameter $\tau \in \mathbb{R}$. -/
noncomputable def delayQuasiPoly (P Q : ℝ[X]) (τ : ℝ) (z : ℂ) : ℂ :=
  aeval z P - Complex.exp (-(τ : ℂ) * z) * aeval z Q

/-- Definitional unfolding of `PaperLib.Polynomial.delayQuasiPoly`. -/
theorem delayQuasiPoly_def (P Q : ℝ[X]) (τ : ℝ) (z : ℂ) :
    delayQuasiPoly P Q τ z = aeval z P - Complex.exp (-(τ : ℂ) * z) * aeval z Q := by
  rw [delayQuasiPoly]

@[simp, grind =] theorem delayQuasiPoly_zero_left (Q : ℝ[X]) (τ : ℝ) (z : ℂ) :
    delayQuasiPoly 0 Q τ z = -Complex.exp (-(τ : ℂ) * z) * aeval z Q := by simp [delayQuasiPoly]

@[simp, grind =] theorem delayQuasiPoly_zero_right (P : ℝ[X]) (τ : ℝ) (z : ℂ) :
    delayQuasiPoly P 0 τ z = aeval z P := by simp [delayQuasiPoly]

@[simp, grind =] theorem delayQuasiPoly_zero_delay (P Q : ℝ[X]) (z : ℂ) :
    delayQuasiPoly P Q 0 z = aeval z P - aeval z Q := by simp [delayQuasiPoly]

/-- Real-coefficient conjugate symmetry $H(\overline{z}) = \overline{H(z)}$ of
`PaperLib.Polynomial.delayQuasiPoly`. -/
@[simp, grind =]
theorem delayQuasiPoly_conj (P Q : ℝ[X]) (τ : ℝ) (z : ℂ) :
    delayQuasiPoly P Q τ (starRingEnd ℂ z) = starRingEnd ℂ (delayQuasiPoly P Q τ z) := by
  have haeval : ∀ R : ℝ[X], aeval (starRingEnd ℂ z) R = starRingEnd ℂ (aeval z R) := fun R ↦ by
    simpa using aeval_algHom_apply Complex.conjAe.toAlgHom z R
  rw [delayQuasiPoly, delayQuasiPoly, haeval P, haeval Q, map_sub, map_mul, ← Complex.exp_conj]
  simp

/-- Asymptotic neutral root grid
$w_k = \tau^{-1} (\log |\beta_1 / \alpha_1| + i (\arg(\beta_1 / \alpha_1) + 2 \pi k))$ for
$\alpha_1, \beta_1, \tau \in \mathbb{R}$ and $k \in \mathbb{Z}$. -/
noncomputable def neutralRootGrid (α₁ β₁ τ : ℝ) (k : ℤ) : ℂ :=
  (1 / (τ : ℂ)) * ((Real.log |β₁ / α₁| : ℂ) +
    Complex.I * ((Complex.arg ((β₁ / α₁ : ℝ) : ℂ) : ℂ) + 2 * (k : ℂ) * (Real.pi : ℂ)))

/-- Definitional unfolding of `PaperLib.Polynomial.neutralRootGrid`. -/
theorem neutralRootGrid_def (α₁ β₁ τ : ℝ) (k : ℤ) :
    neutralRootGrid α₁ β₁ τ k = (1 / (τ : ℂ)) * ((Real.log |β₁ / α₁| : ℂ) +
      Complex.I * ((Complex.arg ((β₁ / α₁ : ℝ) : ℂ) : ℂ) + 2 * (k : ℂ) * (Real.pi : ℂ))) := by
  rw [neutralRootGrid]

private lemma mul_neutralRootGrid {α₁ β₁ τ : ℝ} (hτ : τ ≠ 0) (k : ℤ) :
    (τ : ℂ) * neutralRootGrid α₁ β₁ τ k = (Real.log |β₁ / α₁| : ℂ) +
      Complex.I * ((Complex.arg ((β₁ / α₁ : ℝ) : ℂ) : ℂ) + 2 * (k : ℂ) * (Real.pi : ℂ)) := by
  rw [neutralRootGrid_def, ← mul_assoc, mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hτ), one_mul]

/-- Real part $\mathrm{Re}(w_k) = \tau^{-1} \log |\beta_1 / \alpha_1|$ of
`PaperLib.Polynomial.neutralRootGrid` for $\tau > 0$. -/
theorem neutralRootGrid_re {α₁ β₁ τ : ℝ} (hτ : 0 < τ) (k : ℤ) :
    (neutralRootGrid α₁ β₁ τ k).re = Real.log |β₁ / α₁| / τ := by
  apply eq_div_of_mul_eq hτ.ne'
  simpa [mul_comm] using congrArg Complex.re (mul_neutralRootGrid (α₁ := α₁) (β₁ := β₁) hτ.ne' k)

/-- Imaginary part $\mathrm{Im}(w_k) = \tau^{-1} (\arg(\beta_1 / \alpha_1) + 2 \pi k)$ of
`PaperLib.Polynomial.neutralRootGrid` for $\tau > 0$. -/
theorem neutralRootGrid_im {α₁ β₁ τ : ℝ} (hτ : 0 < τ) (k : ℤ) :
    (neutralRootGrid α₁ β₁ τ k).im =
      (Complex.arg ((β₁ / α₁ : ℝ) : ℂ) + 2 * (k : ℝ) * Real.pi) / τ := by
  apply eq_div_of_mul_eq hτ.ne'
  simpa [mul_comm] using congrArg Complex.im (mul_neutralRootGrid (α₁ := α₁) (β₁ := β₁) hτ.ne' k)

/-- Exponential identity $e^{\tau w_k} = \beta_1 / \alpha_1$ along
`PaperLib.Polynomial.neutralRootGrid` for $\tau > 0$ and $\alpha_1 \beta_1 \neq 0$. -/
theorem exp_mul_neutralRootGrid {α₁ β₁ τ : ℝ} (hτ : 0 < τ) (hαβ : α₁ * β₁ ≠ 0) (k : ℤ) :
    Complex.exp ((τ : ℂ) * neutralRootGrid α₁ β₁ τ k) = ((β₁ / α₁ : ℝ) : ℂ) := by
  have hdiv : ((β₁ / α₁ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (right_ne_zero_of_mul hαβ) (left_ne_zero_of_mul hαβ))
  have hsplit : (τ : ℂ) * neutralRootGrid α₁ β₁ τ k =
      Complex.log ((β₁ / α₁ : ℝ) : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [mul_neutralRootGrid hτ.ne' k, Complex.log, Complex.norm_real, Real.norm_eq_abs]; ring
  rw [hsplit, Complex.exp_periodic.int_mul k, Complex.exp_log hdiv]

/-- `PaperLib.Polynomial.delayQuasiPoly P Q τ` is holomorphic on neighborhoods throughout
$\mathbb{C}$. -/
theorem analyticOnNhd_delayQuasiPoly (P Q : ℝ[X]) (τ : ℝ) :
    AnalyticOnNhd ℂ (delayQuasiPoly P Q τ) Set.univ := by
  have hexp : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.exp (-(τ : ℂ) * z)) Set.univ :=
    fun _ _ ↦ (analyticAt_const.mul analyticAt_id).cexp
  exact (analyticOnNhd_id.aeval_polynomial P).sub (hexp.mul (analyticOnNhd_id.aeval_polynomial Q))

/-- Explicit complex derivative $H'(z) = P'(z) - e^{-\tau z} (Q'(z) - \tau Q(z))$ of
`PaperLib.Polynomial.delayQuasiPoly P Q τ`. -/
theorem hasDerivAt_delayQuasiPoly (P Q : ℝ[X]) (τ : ℝ) (z : ℂ) :
    HasDerivAt (delayQuasiPoly P Q τ) (aeval z (derivative P) -
      Complex.exp (-(τ : ℂ) * z) * (aeval z (derivative Q) - (τ : ℂ) * aeval z Q)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ -(τ : ℂ) * w) (-(τ : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul (-(τ : ℂ))
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(τ : ℂ) * w))
      (Complex.exp (-(τ : ℂ) * z) * (-(τ : ℂ))) z :=
    (Complex.hasDerivAt_exp (-(τ : ℂ) * z)).comp z hlin
  exact (HasDerivAt.sub (P.hasDerivAt_aeval z)
    (hexp.mul (Q.hasDerivAt_aeval z))).congr_deriv (by ring)

/-- `PaperLib.Polynomial.delayQuasiPoly P Q τ` is complex differentiable on all of
$\mathbb{C}$. -/
theorem differentiable_delayQuasiPoly (P Q : ℝ[X]) (τ : ℝ) :
    Differentiable ℂ (delayQuasiPoly P Q τ) :=
  fun z ↦ (hasDerivAt_delayQuasiPoly P Q τ z).differentiableAt

/-- For $\tau > 0$ and $P \neq 0 \vee Q \neq 0$, `PaperLib.Polynomial.delayQuasiPoly P Q τ` does
not vanish identically on the real line. -/
theorem exists_delayQuasiPoly_ne_zero {P Q : ℝ[X]} {τ : ℝ} (hτ : 0 < τ) (hPQ : P ≠ 0 ∨ Q ≠ 0) :
    ∃ x : ℝ, delayQuasiPoly P Q τ (x : ℂ) ≠ 0 := by
  by_cases hP : P = 0
  · obtain ⟨x, hx⟩ := exists_real_aeval_ne_zero (hPQ.resolve_left (not_not.mpr hP))
    refine ⟨x, ?_⟩; rw [hP, delayQuasiPoly_zero_left]
    exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hx
  · by_cases hQ : Q = 0
    · obtain ⟨x, hx⟩ := exists_real_aeval_ne_zero hP
      refine ⟨x, ?_⟩; rw [hQ, delayQuasiPoly_zero_right]; exact hx
    · have hlcP : 0 < |P.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hP)
      have hdecay : Tendsto (fun x : ℝ ↦ (3 / 2) * |Q.leadingCoeff| * τ⁻¹ ^ Q.natDegree *
          ((τ * x) ^ Q.natDegree * Real.exp (-(τ * x)))) atTop (𝓝 0) := by
        simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero Q.natDegree).comp
          (tendsto_id.const_mul_atTop' hτ)).const_mul _
      have hev : ∀ᶠ x : ℝ in atTop, delayQuasiPoly P Q τ (x : ℂ) ≠ 0 := by
        filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * polyTailConst P),
          eventually_ge_atTop (2 * polyTailConst Q),
          (tendsto_order.mp hdecay).2 ((1 / 2) * |P.leadingCoeff|) (by positivity)]
          with x hx1 hxP hxQ hlt
        have hnx : ‖(x : ℂ)‖ = x := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hx1)]
        have hnx1 : 1 ≤ ‖(x : ℂ)‖ := by rwa [hnx]
        have hPlo : (1 / 2) * |P.leadingCoeff| ≤ ‖aeval (x : ℂ) P‖ := by
          have h1 := (norm_aeval_bounds_of_large hP hnx1 (by rwa [hnx])).1; rw [hnx] at h1
          exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx1)).trans h1
        have hQhi : ‖aeval (x : ℂ) Q‖ ≤ (3 / 2) * |Q.leadingCoeff| * x ^ Q.natDegree := by
          have h2 := (norm_aeval_bounds_of_large hQ hnx1 (by rwa [hnx])).2; rwa [hnx] at h2
        have hterm_le : ‖Complex.exp (-(τ : ℂ) * (x : ℂ)) * aeval (x : ℂ) Q‖ ≤
            (3 / 2) * |Q.leadingCoeff| * τ⁻¹ ^ Q.natDegree *
              ((τ * x) ^ Q.natDegree * Real.exp (-(τ * x))) := by
          rw [norm_mul, Complex.norm_exp, show (-(τ : ℂ) * (x : ℂ)).re = -(τ * x) by simp]
          refine (mul_le_mul_of_nonneg_left hQhi (Real.exp_pos _).le).trans_eq ?_
          rw [mul_pow, inv_pow]; field_simp [pow_ne_zero Q.natDegree hτ.ne']
        exact fun h0 ↦ by have := congrArg norm (sub_eq_zero.mp h0); linarith
      exact hev.exists

private lemma finite_zeros_in_closedBall (P Q : ℝ[X]) {τ : ℝ} (hτ : 0 < τ)
    (hPQ : P ≠ 0 ∨ Q ≠ 0) (R : ℝ) :
    {w : ℂ | delayQuasiPoly P Q τ w = 0 ∧ ‖w‖ < R}.Finite := by
  obtain ⟨x₀, hx₀⟩ := exists_delayQuasiPoly_ne_zero hτ hPQ
  let R₁ : ℝ := max R (|x₀| + 1)
  have hx₀_mem : (x₀ : ℂ) ∈ closedBall (0 : ℂ) R₁ := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (lt_add_one |x₀|).le.trans (le_max_right _ _)
  obtain ⟨S, hS, -⟩ := ((analyticOnNhd_delayQuasiPoly P Q τ).mono
    (subset_univ (closedBall (0 : ℂ) R₁))).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    hx₀_mem hx₀
  refine S.finite_toSet.subset fun w hw ↦ (hS w).mpr ?_
  rw [mem_ball_zero_iff]; exact ⟨lt_of_lt_of_le hw.2 (le_max_left _ _), hw.1⟩

end Basic

section RoucheEngine

private noncomputable def expModel (τ : ℝ) (c z : ℂ) : ℂ := 1 - Complex.exp (-(τ : ℂ) * (z - c))

private lemma analyticOnNhd_expModel (τ : ℝ) (c : ℂ) :
    AnalyticOnNhd ℂ (expModel τ c) Set.univ := by
  have h1 : AnalyticOnNhd ℂ (fun _ : ℂ ↦ (1 : ℂ)) Set.univ := fun _ _ ↦ analyticAt_const
  have h2 : AnalyticOnNhd ℂ (fun z ↦ Complex.exp (-(τ : ℂ) * (z - c))) Set.univ :=
    fun _ _ ↦ (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).cexp
  exact h1.sub h2

private lemma expModel_eq_zero_iff_of_mem_closedBall {τ ε : ℝ} (hτ : 0 < τ)
    (hε_le : ε ≤ Real.pi / (2 * τ)) {c z : ℂ} (hz : z ∈ closedBall c ε) :
    expModel τ c z = 0 ↔ z = c := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h, expModel]⟩
  have hexp : Complex.exp (-(τ : ℂ) * (z - c)) = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖-(τ : ℂ) * (z - c)‖ < Real.pi := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    have h1 := (mul_le_mul_of_nonneg_left ((mem_closedBall_iff_norm.mp hz).trans hε_le)
      hτ.le).trans_eq (by field_simp : τ * (Real.pi / (2 * τ)) = Real.pi / 2)
    linarith [Real.pi_pos]
  have him := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hnorm)
  have hlog := (Complex.log_exp him.1 him.2.le).symm
  rw [hexp, Complex.log_one, neg_mul, neg_eq_zero, mul_eq_zero] at hlog
  exact sub_eq_zero.mp (hlog.resolve_left (Complex.ofReal_ne_zero.mpr hτ.ne'))

private lemma exists_sphere_lower_bound_expModel {τ ε : ℝ} (hτ : 0 < τ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ Real.pi / (2 * τ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ℂ), ∀ z ∈ sphere c ε, δ ≤ ‖expModel τ c z‖ := by
  have hs_ne : (sphere (0 : ℂ) ε).Nonempty :=
    ⟨(ε : ℂ), by simp [Complex.norm_real, abs_of_pos hε_pos]⟩
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_min⟩ := (isCompact_sphere (0 : ℂ) ε).exists_isMinOn hs_ne
    ((analyticOnNhd_expModel τ 0).continuousOn.mono (subset_univ _)).norm
  have hmod_ne : expModel τ 0 ζ₀ ≠ 0 := fun h0 ↦ by
    have hζ0 := (expModel_eq_zero_iff_of_mem_closedBall hτ hε_le
      (sphere_subset_closedBall hζ₀_mem)).mp h0
    rw [hζ0, mem_sphere_zero_iff_norm, norm_zero] at hζ₀_mem; linarith
  refine ⟨‖expModel τ 0 ζ₀‖, norm_pos_iff.mpr hmod_ne, fun c z hz ↦ ?_⟩
  simpa [expModel] using hζ₀_min (by simpa [mem_sphere_iff_norm, mem_sphere_zero_iff_norm] using hz)

private lemma finsum_analyticOrderNatAt_expModel_eq_one {τ ε : ℝ} (hτ : 0 < τ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ Real.pi / (2 * τ)) (c : ℂ) :
    (∑ᶠ z ∈ ball c ε, analyticOrderNatAt (expModel τ c) z) = 1 := by
  have hA : AnalyticOnNhd ℂ (expModel τ c) (closedBall c ε) :=
    (analyticOnNhd_expModel τ c).mono (subset_univ _)
  have ha_sphere : c + (ε : ℂ) ∈ sphere c ε := by
    rw [mem_sphere_iff_norm]; simp [Complex.norm_real, abs_of_pos hε_pos]
  have ha_ne : expModel τ c (c + (ε : ℂ)) ≠ 0 := fun h0 ↦ by
    have heq := (expModel_eq_zero_iff_of_mem_closedBall hτ hε_le
      (sphere_subset_closedBall ha_sphere)).mp h0; simp [hε_pos.ne'] at heq
  obtain ⟨S, hS, hsum⟩ := hA.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    (sphere_subset_closedBall ha_sphere) ha_ne
  have hS_eq : S = {c} := by
    ext z; rw [hS, Finset.mem_singleton]
    exact ⟨fun hz ↦ (expModel_eq_zero_iff_of_mem_closedBall hτ hε_le
      (ball_subset_closedBall hz.1)).mp hz.2,
      fun h ↦ h ▸ ⟨mem_ball_self hε_pos, by simp [expModel]⟩⟩
  rw [hsum, hS_eq, Finset.sum_singleton]
  have h1 : HasDerivAt (fun z : ℂ ↦ -(τ : ℂ) * (z - c)) (-(τ : ℂ)) c := by
    simpa using ((hasDerivAt_id c).sub_const c).const_mul (-(τ : ℂ))
  have hderiv : HasDerivAt (expModel τ c) (τ : ℂ) c := ((hasDerivAt_const c (1 : ℂ)).sub
    ((Complex.hasDerivAt_exp (-(τ : ℂ) * (c - c))).comp c h1)).congr_deriv (by simp)
  have hord : analyticOrderAt (expModel τ c) c = 1 :=
    (analyticOnNhd_expModel τ c c (mem_univ c)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simp [expModel]) (by rw [hderiv.deriv]; exact Complex.ofReal_ne_zero.mpr hτ.ne')
  simp [analyticOrderNatAt, hord]

private lemma delayQuasiPoly_div_sub_expModel {P Q : ℝ[X]} {τ : ℝ} {c z w : ℂ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hdeg : P.natDegree ≤ Q.natDegree) (hz : z ≠ 0)
    (hc : Complex.exp ((τ : ℂ) * c) * w =
      ((Q.leadingCoeff / P.leadingCoeff : ℝ) : ℂ) * z ^ (Q.natDegree - P.natDegree)) :
    delayQuasiPoly P Q τ z / ((P.leadingCoeff : ℂ) * z ^ P.natDegree) - expModel τ c z =
      polyRelRem P z + Complex.exp (-(τ : ℂ) * (z - c)) * (1 - w * (1 + polyRelRem Q z)) := by
  have hlcP_c : (P.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
  have hden : (P.leadingCoeff : ℂ) * z ^ P.natDegree ≠ 0 := mul_ne_zero hlcP_c (pow_ne_zero _ hz)
  have hexp_w : Complex.exp (-(τ : ℂ) * (z - c)) * w = Complex.exp (-(τ : ℂ) * z) *
      ((Q.leadingCoeff / P.leadingCoeff : ℝ) : ℂ) * z ^ (Q.natDegree - P.natDegree) := by
    rw [show -(τ : ℂ) * (z - c) = -(τ : ℂ) * z + (τ : ℂ) * c by ring,
      Complex.exp_add, mul_assoc, hc, ← mul_assoc]
  rw [delayQuasiPoly, aeval_eq_leadingCoeff_mul_one_add_polyRelRem hP hz,
    aeval_eq_leadingCoeff_mul_one_add_polyRelRem hQ hz, show z ^ Q.natDegree = z ^ P.natDegree *
      z ^ (Q.natDegree - P.natDegree) by rw [← pow_add, Nat.add_sub_of_le hdeg], expModel]
  have hrhs : polyRelRem P z + Complex.exp (-(τ : ℂ) * (z - c)) * (1 - w * (1 + polyRelRem Q z)) =
      (1 + polyRelRem P z) - (Complex.exp (-(τ : ℂ) * (z - c)) * w) * (1 + polyRelRem Q z) -
        (1 - Complex.exp (-(τ : ℂ) * (z - c))) := by ring
  rw [hrhs, hexp_w]; push_cast; field_simp [hlcP_c, hden]

private lemma norm_rouche_err_lt {P Q : ℝ[X]} {τ r δ : ℝ} {c z w : ℂ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hτ : 0 < τ) (hz_cb : z ∈ closedBall c r) (hz1 : 1 ≤ ‖z‖)
    (hw : ‖w - 1‖ ≤ min 1 (δ / (3 * Real.exp (τ * r))))
    (htail : (polyTailConst P + 2 * Real.exp (τ * r) * polyTailConst Q) / ‖z‖ < (2 / 3) * δ) :
    ‖polyRelRem P z + Complex.exp (-(τ : ℂ) * (z - c)) * (1 - w * (1 + polyRelRem Q z))‖ < δ := by
  let E := Real.exp (τ * r)
  have hE_pos : 0 < E := Real.exp_pos _
  have hw_sub : ‖w - 1‖ ≤ δ / (3 * E) := hw.trans (min_le_right _ _)
  have hw_norm : ‖w‖ ≤ 2 := by
    have h1 : ‖w - 1‖ ≤ 1 := hw.trans (min_le_left _ _)
    have h2 := norm_add_le (w - 1) 1; rw [sub_add_cancel, norm_one] at h2; linarith
  have hinner : ‖1 - w * (1 + polyRelRem Q z)‖ ≤ ‖w - 1‖ + 2 * (polyTailConst Q / ‖z‖) := by
    rw [show 1 - w * (1 + polyRelRem Q z) = -(w - 1) - w * polyRelRem Q z by ring]
    exact ((norm_sub_le _ _).trans_eq (by rw [norm_neg, norm_mul])).trans
      (add_le_add le_rfl (mul_le_mul hw_norm (norm_polyRelRem_le hQ hz1)
        (norm_nonneg _) (by positivity)))
  have hle : ‖polyRelRem P z + Complex.exp (-(τ : ℂ) * (z - c)) * (1 - w * (1 + polyRelRem Q z))‖ ≤
      (polyTailConst P + 2 * E * polyTailConst Q) / ‖z‖ + E * ‖w - 1‖ :=
    (((norm_add_le _ _).trans_eq (by rw [norm_mul])).trans (add_le_add (norm_polyRelRem_le hP hz1)
      (mul_le_mul (norm_exp_neg_mul_sub_le hτ hz_cb) hinner (norm_nonneg _) hE_pos.le))).trans_eq
      (by ring)
  have hE_w : E * ‖w - 1‖ ≤ δ / 3 :=
    (mul_le_mul_of_nonneg_left hw_sub hE_pos.le).trans_eq (by field_simp [hE_pos.ne'])
  linarith

private lemma existsUnique_root_delayQuasiPoly_ball {P Q : ℝ[X]} {τ ε : ℝ} {c : ℂ}
    (hP : P ≠ 0) (hτ : 0 < τ) (hε_pos : 0 < ε) (hε_pi : ε ≤ Real.pi / (2 * τ))
    (hz_ne : ∀ z ∈ closedBall c ε, z ≠ 0)
    (hs : ∀ z ∈ sphere c ε,
      ‖delayQuasiPoly P Q τ z / ((P.leadingCoeff : ℂ) * z ^ P.natDegree) - expModel τ c z‖ <
        ‖expModel τ c z‖) :
    ∃! z : ℂ, z ∈ ball c ε ∧ delayQuasiPoly P Q τ z = 0 := by
  have hlcP_c : (P.leadingCoeff : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
  have hden_ne : ∀ z ∈ closedBall c ε, (P.leadingCoeff : ℂ) * z ^ P.natDegree ≠ 0 :=
    fun z hz ↦ mul_ne_zero hlcP_c (pow_ne_zero _ (hz_ne z hz))
  let g : ℂ → ℂ := fun z ↦ delayQuasiPoly P Q τ z / ((P.leadingCoeff : ℂ) * z ^ P.natDegree)
  have hfA : AnalyticOnNhd ℂ (expModel τ c) (closedBall c ε) :=
    (analyticOnNhd_expModel τ c).mono (subset_univ _)
  have hgA : AnalyticOnNhd ℂ g (closedBall c ε) := fun z hz ↦
    ((analyticOnNhd_delayQuasiPoly P Q τ) z (mem_univ z)).div
      (analyticAt_const.mul (analyticAt_id.pow P.natDegree)) (hden_ne z hz)
  have hs' : ∀ z ∈ sphere c ε, ‖expModel τ c z - g z‖ < ‖expModel τ c z‖ :=
    fun z hz ↦ norm_sub_rev (expModel τ c z) (g z) ▸ hs z hz
  have hcount : (∑ᶠ z ∈ ball c ε, analyticOrderNatAt g z) = 1 := by
    rw [← TauCeti.rouche hfA hgA hs', finsum_analyticOrderNatAt_expModel_eq_one hτ hε_pos hε_pi]
  have ha_sphere : c + (ε : ℂ) ∈ sphere c ε := by
    rw [mem_sphere_iff_norm]; simp [Complex.norm_real, abs_of_pos hε_pos]
  have ha_ne : g (c + (ε : ℂ)) ≠ 0 := fun h0 ↦ by
    have hlt := hs' (c + (ε : ℂ)) ha_sphere; rw [h0, sub_zero] at hlt; exact lt_irrefl _ hlt
  obtain ⟨S, hS, hsum⟩ := hgA.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    (sphere_subset_closedBall ha_sphere) ha_ne
  rw [hcount] at hsum
  have hpos_ord : ∀ z ∈ S, 1 ≤ analyticOrderNatAt g z := fun z hzS ↦ by
    obtain ⟨hz_ball, hz_zero⟩ := (hS z).mp hzS
    have htop : analyticOrderAt g z ≠ ⊤ :=
      hgA.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c ε).isPreconnected
        (sphere_subset_closedBall ha_sphere) (ball_subset_closedBall hz_ball)
        (by simp [(hgA _ (sphere_subset_closedBall ha_sphere)).analyticOrderAt_eq_zero.2 ha_ne])
    exact Nat.one_le_iff_ne_zero.mpr (by
      simp [analyticOrderNatAt, ENat.toNat_eq_zero, htop,
        (hgA z (ball_subset_closedBall hz_ball)).analyticOrderAt_eq_zero, hz_zero])
  have hcard_le : S.card ≤ 1 := by
    simpa [← hsum] using Finset.card_nsmul_le_sum S (fun z ↦ analyticOrderNatAt g z) 1 hpos_ord
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr (by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum; omega)
  obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  have hmem : ∀ w, w ∈ ball c ε ∧ delayQuasiPoly P Q τ w = 0 ↔ w = z₀ := fun w ↦ by
    rw [← Finset.mem_singleton (a := z₀), ← hz₀_eq, hS]
    exact and_congr_right fun hw ↦ by
      dsimp [g]; rw [div_eq_zero_iff, or_iff_left (hden_ne w (ball_subset_closedBall hw))]
  exact ⟨z₀, (hmem z₀).mpr rfl, fun z₁ hz₁ ↦ (hmem z₁).mp hz₁⟩

end RoucheEngine

section NeutralRootChain

private lemma norm_im_neutralRootGrid_ge {α₁ β₁ τ : ℝ} (hτ : 0 < τ) (k : ℤ) :
    (2 * |(k : ℝ)| - 1) * Real.pi / τ ≤ |(neutralRootGrid α₁ β₁ τ k).im| := by
  rw [neutralRootGrid_im hτ, abs_div, abs_of_pos hτ]
  have harg : |Complex.arg ((β₁ / α₁ : ℝ) : ℂ)| ≤ Real.pi := Complex.abs_arg_le_pi _
  have htri := abs_sub_abs_le_abs_sub (2 * (k : ℝ) * Real.pi) (-Complex.arg ((β₁ / α₁ : ℝ) : ℂ))
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos, abs_neg, sub_neg_eq_add, add_comm] at htri
  exact div_le_div_of_nonneg_right (by linarith) hτ.le

private lemma norm_neutralRootGrid_le {α₁ β₁ τ : ℝ} (hτ : 0 < τ) (k : ℤ) :
    ‖neutralRootGrid α₁ β₁ τ k‖ ≤
      (|Real.log (|β₁ / α₁|)| + Real.pi + 2 * |(k : ℝ)| * Real.pi) / τ := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (neutralRootGrid α₁ β₁ τ k)
  rw [neutralRootGrid_re hτ, neutralRootGrid_im hτ, abs_div _ τ, abs_div _ τ,
    abs_of_pos hτ, ← add_div] at h1
  have harg : |Complex.arg ((β₁ / α₁ : ℝ) : ℂ)| ≤ Real.pi := Complex.abs_arg_le_pi _
  have him : |Complex.arg ((β₁ / α₁ : ℝ) : ℂ) + 2 * (k : ℝ) * Real.pi| ≤
      Real.pi + 2 * |(k : ℝ)| * Real.pi := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    linarith
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) hτ.le)

private lemma exists_neutral_rouche_threshold {P Q : ℝ[X]} {τ ε : ℝ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdeg : P.natDegree = Q.natDegree) (hτ : 0 < τ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ min (Real.pi / (2 * τ)) 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℤ, K ≤ |(k : ℝ)| →
      ∃! u : ℂ, u ∈ ball (neutralRootGrid P.leadingCoeff Q.leadingCoeff τ k) ε ∧
        delayQuasiPoly P Q τ u = 0 := by
  have hε_pi : ε ≤ Real.pi / (2 * τ) := hε_le.trans (min_le_left _ _)
  have hε_one : ε ≤ 1 := hε_le.trans (min_le_right _ _)
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := exists_sphere_lower_bound_expModel hτ hε_pos hε_pi
  let C_rem : ℝ := polyTailConst P + 2 * Real.exp (τ * ε) * polyTailConst Q
  let R : ℝ := max 2 (3 * (C_rem + 1) / δ)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  refine ⟨max 1 ((R * τ / Real.pi + 1) / 2), le_max_left _ _, fun k hk ↦ ?_⟩
  let wk := neutralRootGrid P.leadingCoeff Q.leadingCoeff τ k
  have hwk_norm : R ≤ ‖wk‖ := by
    have hk_bd : (R * τ / Real.pi + 1) / 2 ≤ |(k : ℝ)| := (le_max_right _ _).trans hk
    exact ((le_div_iff₀ hτ).mpr ((div_le_iff₀ Real.pi_pos).mp (by linarith))).trans
      ((norm_im_neutralRootGrid_ge hτ k).trans (Complex.abs_im_le_norm wk))
  have hz_large : ∀ z ∈ closedBall wk ε, 1 ≤ ‖z‖ ∧ R / 2 ≤ ‖z‖ := fun z hz ↦ by
    have hdist : ‖z - wk‖ ≤ 1 := (mem_closedBall_iff_norm.mp hz).trans hε_one
    have htri := norm_sub_norm_le wk (wk - z)
    rw [sub_sub_cancel, norm_sub_rev] at htri; exact ⟨by linarith, by linarith⟩
  refine existsUnique_root_delayQuasiPoly_ball hP hτ hε_pos hε_pi
    (fun z hz ↦ norm_pos_iff.mp (zero_lt_one.trans_le (hz_large z hz).1)) fun z hz ↦ ?_
  have hzc : z ∈ closedBall wk ε := sphere_subset_closedBall hz
  obtain ⟨hz1, hzR⟩ := hz_large z hzc
  rw [delayQuasiPoly_div_sub_expModel hP hQ hdeg.le (norm_pos_iff.mp (zero_lt_one.trans_le hz1))
    (w := 1) (by rw [hdeg, Nat.sub_self, pow_zero, mul_one, mul_one,
      exp_mul_neutralRootGrid hτ (mul_ne_zero (leadingCoeff_ne_zero.mpr hP)
        (leadingCoeff_ne_zero.mpr hQ)) k])]
  have hmul := (div_le_iff₀ hδ_pos).mp (le_max_right 2 (3 * (C_rem + 1) / δ) : _ ≤ R)
  refine (norm_rouche_err_lt hP hQ hτ hzc hz1
    (by simp only [sub_self, norm_zero]; positivity) ?_).trans_le (hδ_bound wk z hz)
  exact (div_le_div_of_nonneg_left (add_nonneg (polyTailConst_nonneg P)
    (mul_nonneg (by positivity) (polyTailConst_nonneg Q))) (by linarith : 0 < R / 2) hzR).trans_lt
    ((div_lt_iff₀ (by linarith : 0 < R / 2)).mpr (by linarith))

private lemma exists_neutral_localization_radius {P Q : ℝ[X]} {τ ε : ℝ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdeg : P.natDegree = Q.natDegree) (hτ : 0 < τ) (hε_pos : 0 < ε) :
    ∃ R_loc : ℝ, 1 ≤ R_loc ∧ ∀ w : ℂ, R_loc ≤ ‖w‖ → delayQuasiPoly P Q τ w = 0 →
      ∃ k : ℤ, w ∈ ball (neutralRootGrid P.leadingCoeff Q.leadingCoeff τ k) ε := by
  obtain ⟨δ_log, hδ_pos, hδ_spec⟩ :=
    (Metric.continuousAt_iff.mp (continuousAt_clog Complex.one_mem_slitPlane))
      (τ * ε) (mul_pos hτ hε_pos)
  let C_sum : ℝ := polyTailConst Q + polyTailConst P
  let R_loc : ℝ := max 1 (max (2 * polyTailConst P) (2 * (C_sum + 1) / δ_log))
  refine ⟨R_loc, le_max_left _ _, fun w hw hzero ↦ ?_⟩
  have hw1 : 1 ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw1
  let w₀ := neutralRootGrid P.leadingCoeff Q.leadingCoeff τ 0
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos
    (((τ : ℂ) * (w - w₀)).im) (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hn
  let k : ℤ := -n; let wk := neutralRootGrid P.leadingCoeff Q.leadingCoeff τ k
  let ζ : ℂ := (τ : ℂ) * (w - wk)
  have hζ_im : ζ.im ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hζ_eq : ζ = (τ : ℂ) * (w - w₀) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [show ζ = (τ : ℂ) * (w - w₀) - ((τ : ℂ) * wk - (τ : ℂ) * w₀) by dsimp [ζ]; ring,
        mul_neutralRootGrid hτ.ne' k, mul_neutralRootGrid hτ.ne' 0]
      dsimp [k]; push_cast; ring
    rwa [show ζ.im = ((τ : ℂ) * (w - w₀)).im + n • (2 * Real.pi) by
      rw [hζ_eq]; simp [zsmul_eq_mul, mul_assoc]]
  have hwP : 2 * polyTailConst P ≤ ‖w‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have h1P_lo : 1 / 2 ≤ ‖1 + polyRelRem P w‖ := (norm_one_add_polyRelRem_bounds hP hw1 hwP).1
  have h1P_ne : 1 + polyRelRem P w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hexp_ζ : Complex.exp ζ = (1 + polyRelRem Q w) / (1 + polyRelRem P w) := by
    have hdecomp := delayQuasiPoly_div_sub_expModel (τ := τ) hP hQ hdeg.le
      (norm_pos_iff.mp hw_pos) (c := wk) (w := 1) (by
        rw [hdeg, Nat.sub_self, pow_zero, mul_one, mul_one,
          exp_mul_neutralRootGrid hτ (mul_ne_zero (leadingCoeff_ne_zero.mpr hP)
            (leadingCoeff_ne_zero.mpr hQ)) k])
    rw [hzero, zero_div, zero_sub, expModel, show -(τ : ℂ) * (w - wk) = -ζ by dsimp [ζ]; ring,
      Complex.exp_neg, one_mul] at hdecomp
    have hlin : (Complex.exp ζ)⁻¹ * (1 + polyRelRem Q w) = 1 + polyRelRem P w := by
      linear_combination hdecomp
    rw [inv_mul_eq_div, div_eq_iff (Complex.exp_ne_zero ζ)] at hlin
    exact eq_div_of_mul_eq h1P_ne (by linear_combination -hlin)
  have hexp_dist : dist (Complex.exp ζ) 1 < δ_log := by
    rw [dist_eq_norm, hexp_ζ, div_sub_one h1P_ne, norm_div]
    have hnum_le : ‖1 + polyRelRem Q w - (1 + polyRelRem P w)‖ ≤ C_sum / ‖w‖ := by
      rw [show 1 + polyRelRem Q w - (1 + polyRelRem P w) = polyRelRem Q w - polyRelRem P w by ring]
      exact ((norm_sub_le _ _).trans (add_le_add (norm_polyRelRem_le hQ hw1)
        (norm_polyRelRem_le hP hw1))).trans_eq (by dsimp [C_sum]; ring)
    have hmul := (div_le_iff₀ hδ_pos).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hw)
    exact ((div_le_div₀ (div_nonneg (add_nonneg (polyTailConst_nonneg Q)
      (polyTailConst_nonneg P)) hw_pos.le) hnum_le (by positivity) h1P_lo).trans_eq
      (by ring : (C_sum / ‖w‖) / (1 / 2) = 2 * C_sum / ‖w‖)).trans_lt
      ((div_lt_iff₀ hw_pos).mpr (by linarith))
  have hlog_dist := hδ_spec hexp_dist
  rw [Complex.log_exp hζ_im.1 hζ_im.2, Complex.log_one, dist_zero_right, show ‖ζ‖ = τ * ‖w - wk‖ by
    dsimp [ζ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]] at hlog_dist
  exact ⟨k, by rw [mem_ball, dist_eq_norm]; exact lt_of_mul_lt_mul_left hlog_dist hτ.le⟩

/-- **Krall's neutral root-chain theorem**: for nonzero $P, Q \in \mathbb{R}[X]$ with
$\deg P = \deg Q$ and $\tau > 0$, there exist $z, g : \mathbb{Z} \to \mathbb{C}$ with
$z_k = w_k + g_k$ along `PaperLib.Polynomial.neutralRootGrid`, $H(z_k) = 0$, infinite range,
$g_k \to 0$ as $|k| \to \infty$, and only finitely many roots of $H$ outside
$\{z_k : k \in \mathbb{Z}\}$. -/
theorem exists_neutral_root_chain_delayQuasiPoly {P Q : ℝ[X]} {τ : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hdeg : P.natDegree = Q.natDegree) (hτ : 0 < τ) :
    ∃ z g : ℤ → ℂ,
      (∀ k : ℤ, z k = neutralRootGrid P.leadingCoeff Q.leadingCoeff τ k + g k) ∧
      (∀ k : ℤ, delayQuasiPoly P Q τ (z k) = 0) ∧ (Set.range z).Infinite ∧
      (∀ c : ℝ, 0 < c → ∃ k_c : ℝ, 0 < k_c ∧ ∀ k : ℤ, k_c ≤ |(k : ℝ)| → ‖g k‖ ≤ c) ∧
      {w : ℂ | delayQuasiPoly P Q τ w = 0 ∧ w ∉ Set.range z}.Finite := by
  classical
  set α₁ := P.leadingCoeff; set β₁ := Q.leadingCoeff
  let ε₀ : ℝ := min (Real.pi / (2 * τ)) 1
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) zero_lt_one
  obtain ⟨K₀, -, hK₀_spec⟩ := exists_neutral_rouche_threshold hP hQ hdeg hτ hε₀_pos le_rfl
  let K₁ : ℕ := Nat.ceil K₀ + 1
  have hK₁_ge_K₀ : K₀ ≤ (K₁ : ℝ) := (Nat.le_ceil K₀).trans (by exact_mod_cast Nat.le_succ _)
  have hex_ge : ∀ k : ℤ, K₁ ≤ k.natAbs →
      ∃! u : ℂ, u ∈ ball (neutralRootGrid α₁ β₁ τ k) ε₀ ∧ delayQuasiPoly P Q τ u = 0 := fun k hk ↦
    hK₀_spec k (hK₁_ge_K₀.trans (by rw [← cast_natAbs_eq_abs]; exact_mod_cast hk))
  let z : ℤ → ℂ := fun k ↦ if hk : K₁ ≤ k.natAbs then (hex_ge k hk).exists.choose
    else (hex_ge (K₁ : ℤ) (by simp)).exists.choose
  let g : ℤ → ℂ := fun k ↦ z k - neutralRootGrid α₁ β₁ τ k
  have hz_ball : ∀ k : ℤ, K₁ ≤ k.natAbs → z k ∈ ball (neutralRootGrid α₁ β₁ τ k) ε₀ := by
    intro k hk; dsimp only [z]; split_ifs; exact ((hex_ge k hk).exists.choose_spec).1
  have hz_zero : ∀ k : ℤ, delayQuasiPoly P Q τ (z k) = 0 := by
    intro k; dsimp only [z]; split_ifs with hk
    · exact ((hex_ge k hk).exists.choose_spec).2
    · exact ((hex_ge (K₁ : ℤ) (by simp)).exists.choose_spec).2
  have hz_uniq : ∀ k : ℤ, K₁ ≤ k.natAbs → ∀ (w : ℂ),
      w ∈ ball (neutralRootGrid α₁ β₁ τ k) ε₀ → delayQuasiPoly P Q τ w = 0 → w = z k := by
    intro k hk w hw_ball hw_zero; dsimp only [z]; simp only [hk, ↓reduceDIte]
    exact (hex_ge k hk).unique ⟨hw_ball, hw_zero⟩ ((hex_ge k hk).exists.choose_spec)
  refine ⟨z, g, fun k ↦ by dsimp [g]; ring, hz_zero, ?_, ?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ z ((K₁ + n : ℕ) : ℤ)) ?_ (fun n ↦ ⟨((K₁ + n : ℕ) : ℤ), rfl⟩)
    exact injective_of_mem_ball_im_grid
      (c := fun n : ℕ ↦ neutralRootGrid α₁ β₁ τ ((K₁ + n : ℕ) : ℤ))
      (k := fun n : ℕ ↦ ((K₁ + n : ℕ) : ℤ))
      (fun n₁ n₂ h ↦ Nat.add_left_cancel (Int.ofNat.inj h)) hτ (min_le_left _ _)
      (fun n ↦ hz_ball _ (by omega)) (fun n ↦ neutralRootGrid_im hτ _)
  · intro c hc
    obtain ⟨K_ε, hK_ε_ge1, hK_ε_spec⟩ := exists_neutral_rouche_threshold hP hQ hdeg hτ
      (lt_min hc hε₀_pos) (min_le_right c ε₀)
    refine ⟨max (K₁ : ℝ) K_ε, lt_of_lt_of_le (zero_lt_one.trans_le hK_ε_ge1) (le_max_right _ _),
      fun k hk ↦ ?_⟩
    have hk_K₁ : K₁ ≤ k.natAbs :=
      Nat.cast_le.mp ((cast_natAbs_eq_abs k).symm ▸ (le_max_left _ _).trans hk)
    obtain ⟨u', ⟨hu'_ball, hu'_zero⟩, -⟩ := hK_ε_spec k ((le_max_right _ _).trans hk)
    have heq_u' : u' = z k :=
      hz_uniq k hk_K₁ u' (ball_subset_ball (min_le_right c ε₀) hu'_ball) hu'_zero
    have hdist : ‖g k‖ < min c ε₀ := by
      dsimp [g]; rw [← heq_u', ← dist_eq_norm, ← mem_ball]; exact hu'_ball
    exact hdist.le.trans (min_le_left c ε₀)
  · obtain ⟨R_loc, -, hR_loc⟩ := exists_neutral_localization_radius hP hQ hdeg hτ hε₀_pos
    let B₁ : ℝ := (|Real.log (|β₁ / α₁|)| + Real.pi + 2 * (K₁ : ℝ) * Real.pi) / τ
    let R_star : ℝ := max R_loc (B₁ + ε₀ + 1)
    refine (finite_zeros_in_closedBall P Q hτ (Or.inl hP) R_star).subset
      fun w ⟨hw_zero, hw_not⟩ ↦ ⟨hw_zero, ?_⟩
    by_contra! hw_ge
    obtain ⟨k, hk_ball⟩ := hR_loc w ((le_max_left _ _).trans hw_ge) hw_zero
    by_cases hk : K₁ ≤ k.natAbs
    · exact hw_not ⟨k, (hz_uniq k hk w hk_ball hw_zero).symm⟩
    · push Not at hk
      have hk_lt : |(k : ℝ)| ≤ (K₁ : ℝ) := by
        rw [← cast_natAbs_eq_abs]; exact_mod_cast hk.le
      have hwk_le : ‖neutralRootGrid α₁ β₁ τ k‖ ≤ B₁ := (norm_neutralRootGrid_le hτ k).trans
        (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hτ.le)
      rw [mem_ball, dist_eq_norm] at hk_ball
      have htri := norm_add_le (neutralRootGrid α₁ β₁ τ k) (w - neutralRootGrid α₁ β₁ τ k)
      rw [add_sub_cancel] at htri
      linarith [(le_max_right R_loc (B₁ + ε₀ + 1)).trans hw_ge]

end NeutralRootChain

section AdvancedRootChain

/-- **Krall's advanced-type left half-plane finiteness**: for nonzero $P, Q \in \mathbb{R}[X]$ with
$\deg P < \deg Q$ and $\tau > 0$, $\{w \in \mathbb{C} : H(w) = 0 \wedge \mathrm{Re}\, w \le M\}$ is
finite for every $M \in \mathbb{R}$. -/
theorem finite_re_le_roots_delayQuasiPoly_of_natDegree_lt {P Q : ℝ[X]} {τ : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hdeg : P.natDegree < Q.natDegree) (hτ : 0 < τ) (M : ℝ) :
    {w : ℂ | delayQuasiPoly P Q τ w = 0 ∧ w.re ≤ M}.Finite := by
  have hlcQ : 0 < |Q.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hQ)
  let c_lo : ℝ := Real.exp (-τ * M) * ((1 / 2) * |Q.leadingCoeff|)
  have hc_lo_pos : 0 < c_lo := by positivity
  let R : ℝ := max (max 1 (max (2 * polyTailConst P) (2 * polyTailConst Q)))
    (((3 / 2) * |P.leadingCoeff| + 1) / c_lo)
  refine (finite_zeros_in_closedBall P Q hτ (Or.inl hP) R).subset
    fun w ⟨hw_zero, hw_re⟩ ↦ ⟨hw_zero, ?_⟩
  by_contra! hw_ge
  have hw1 : 1 ≤ ‖w‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hw_ge
  have hPhi := (norm_aeval_bounds_of_large hP hw1
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hw_ge)).2
  have hQlo := (norm_aeval_bounds_of_large hQ hw1
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hw_ge)).1
  have hexp_lo : Real.exp (-τ * M) ≤ ‖Complex.exp (-(τ : ℂ) * w)‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    rw [show (-(τ : ℂ) * w).re = -τ * w.re by simp]; nlinarith
  have hmul_w := (div_le_iff₀ hc_lo_pos).mp ((le_max_right _ _).trans hw_ge)
  have hdom : (3 / 2) * |P.leadingCoeff| * ‖w‖ ^ P.natDegree <
      ‖Complex.exp (-(τ : ℂ) * w) * aeval w Q‖ := by
    rw [norm_mul]
    refine (mul_lt_mul_of_pos_right (by linarith : (3 / 2) * |P.leadingCoeff| < c_lo * ‖w‖)
      (pow_pos (zero_lt_one.trans_le hw1) _)).trans_le ?_
    rw [mul_assoc, ← pow_succ']
    exact ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 hdeg) hc_lo_pos.le).trans_eq
      (by dsimp [c_lo]; ring)).trans (mul_le_mul hexp_lo hQlo (by positivity) (norm_nonneg _))
  have heq := congrArg norm (sub_eq_zero.mp hw_zero); linarith

/-- Open left half-plane finiteness corollary of
`PaperLib.Polynomial.finite_re_le_roots_delayQuasiPoly_of_natDegree_lt`. -/
theorem finite_re_neg_roots_delayQuasiPoly_of_natDegree_lt {P Q : ℝ[X]} {τ : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hdeg : P.natDegree < Q.natDegree) (hτ : 0 < τ) :
    {w : ℂ | delayQuasiPoly P Q τ w = 0 ∧ w.re < 0}.Finite :=
  (finite_re_le_roots_delayQuasiPoly_of_natDegree_lt hP hQ hdeg hτ 0).subset
    fun _ hw ↦ ⟨hw.1, hw.2.le⟩

private noncomputable def advFreq (τ : ℝ) (k : ℕ) : ℝ := 2 * Real.pi * (k : ℝ) / τ

private noncomputable def advGrid (γ τ : ℝ) (m k : ℕ) : ℂ :=
  neutralRootGrid 1 (γ * advFreq τ k ^ m) τ (k : ℤ) +
    Complex.I * (((m : ℝ) * (Real.pi / 2) / τ : ℝ) : ℂ)

private lemma advGrid_re {γ τ : ℝ} (hτ : 0 < τ) (m k : ℕ) :
    (advGrid γ τ m k).re = Real.log (|γ| * advFreq τ k ^ m) / τ := by
  have hω_nn : 0 ≤ advFreq τ k ^ m := pow_nonneg (by dsimp [advFreq]; positivity) m
  simp [advGrid, neutralRootGrid_re hτ, abs_mul, abs_of_nonneg hω_nn]

private lemma advGrid_im {γ τ : ℝ} (hτ : 0 < τ) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (advGrid γ τ m k).im =
      (Complex.arg (γ : ℂ) + (m : ℝ) * (Real.pi / 2) + 2 * (k : ℝ) * Real.pi) / τ := by
  have hω_pos : 0 < advFreq τ k ^ m :=
    pow_pos (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hk)) hτ) m
  have harg : Complex.arg (((γ * advFreq τ k ^ m) / 1 : ℝ) : ℂ) = Complex.arg (γ : ℂ) := by
    rw [div_one, mul_comm, Complex.ofReal_mul, Complex.arg_real_mul _ hω_pos]
  simp only [advGrid, Complex.add_im, neutralRootGrid_im hτ, harg, Int.cast_natCast,
    Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im, Complex.ofReal_re,
    one_mul, zero_add]
  ring

private lemma exp_mul_advGrid {γ τ : ℝ} (hγ : γ ≠ 0) (hτ : 0 < τ) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Complex.exp ((τ : ℂ) * advGrid γ τ m k) = (γ : ℂ) * (Complex.I * (advFreq τ k : ℂ)) ^ m := by
  have hω_ne : advFreq τ k ^ m ≠ 0 :=
    (pow_pos (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hk)) hτ) m).ne'
  have hτ_c : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  rw [advGrid, mul_add, Complex.exp_add,
    exp_mul_neutralRootGrid hτ (by simp [hγ, hω_ne]) (k : ℤ),
    div_one, show (τ : ℂ) * (Complex.I * (((m : ℝ) * (Real.pi / 2) / τ : ℝ) : ℂ)) =
      (m : ℕ) * ((Real.pi / 2 : ℂ) * Complex.I) by push_cast; field_simp [hτ_c],
    Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  push_cast; rw [mul_pow]; ring

private lemma tendsto_advFreq_atTop {τ : ℝ} (hτ : 0 < τ) : Tendsto (advFreq τ) atTop atTop := by
  rw [show advFreq τ = fun k : ℕ ↦ (2 * Real.pi / τ) * (k : ℝ) by ext k; dsimp [advFreq]; ring]
  exact tendsto_natCast_atTop_atTop.const_mul_atTop' (by positivity)

private lemma tendsto_advGrid_re_atTop {γ τ : ℝ} (hγ : γ ≠ 0) (hτ : 0 < τ) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦ (advGrid γ τ m k).re) atTop atTop := by
  have hpow : Tendsto (fun k : ℕ ↦ |γ| * advFreq τ k ^ m) atTop atTop :=
    ((tendsto_pow_atTop (by omega : m ≠ 0)).comp (tendsto_advFreq_atTop hτ)).const_mul_atTop'
      (abs_pos.mpr hγ)
  exact ((Real.tendsto_log_atTop.comp hpow).atTop_div_const hτ).congr
    fun k ↦ (advGrid_re hτ m k).symm

private lemma tendsto_advGrid_div {γ τ : ℝ} (hγ : γ ≠ 0) (hτ : 0 < τ) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ advGrid γ τ m k / (Complex.I * (advFreq τ k : ℂ))) atTop (𝓝 1) := by
  let c_im : ℝ := (Complex.arg (γ : ℂ) + (m : ℝ) * (Real.pi / 2)) / τ
  have hω_top := tendsto_advFreq_atTop hτ
  have hre0 : Tendsto (fun k : ℕ ↦ (advGrid γ τ m k).re / advFreq τ k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (Real.log (|γ|) / τ) / advFreq τ k +
        ((m : ℝ) / τ) * (Real.log (advFreq τ k) / advFreq τ k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hω_top).add
        ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hω_top).const_mul ((m : ℝ) / τ))
    refine h1.congr' ?_; filter_upwards [hω_top.eventually_gt_atTop 0] with k hω_pos
    rw [advGrid_re hτ, Real.log_mul (abs_ne_zero.mpr hγ) (pow_ne_zero m hω_pos.ne'), Real.log_pow]
    ring
  have him0 : Tendsto (fun k : ℕ ↦ (1 : ℂ) + ((c_im / advFreq τ k : ℝ) : ℂ) -
      Complex.I * (((advGrid γ τ m k).re / advFreq τ k : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_const_nhds.div_atTop hω_top))).sub
      (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 0).comp hre0))
  refine him0.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hω_top.eventually_gt_atTop 0] with k hk1 hω_pos
  have hω_c : (advFreq τ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have hsplit : advGrid γ τ m k = ((advGrid γ τ m k).re : ℂ) +
      ((advFreq τ k + c_im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im (advGrid γ τ m k), advGrid_im hτ m hk1]
    dsimp [c_im, advFreq]; push_cast; ring
  conv_rhs => rw [hsplit]
  push_cast; field_simp [Complex.I_ne_zero, hω_c]
  linear_combination -((advGrid γ τ m k).re : ℂ) * Complex.I_sq

private lemma exists_adv_rouche_threshold {P Q : ℝ[X]} {τ : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hdeg : P.natDegree < Q.natDegree) (hτ : 0 < τ) :
    let γ := Q.leadingCoeff / P.leadingCoeff
    let m := Q.natDegree - P.natDegree
    let r₀ := Real.pi / (4 * τ)
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → r₀ ≤ (advGrid γ τ m k).re ∧
      ∃ u : ℂ, u ∈ ball (advGrid γ τ m k) r₀ ∧ delayQuasiPoly P Q τ u = 0 := by
  intro γ m r₀
  have hm : 1 ≤ m := Nat.sub_pos_of_lt hdeg
  have hγ : γ ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hQ) (leadingCoeff_ne_zero.mpr hP)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀_pi : r₀ ≤ Real.pi / (2 * τ) := by
    dsimp [r₀]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := exists_sphere_lower_bound_expModel hτ hr₀_pos hr₀_pi
  let E₀ : ℝ := Real.exp (τ * r₀)
  obtain ⟨η, hη_pos, hη_pow⟩ := (Metric.continuousAt_iff.mp ((continuous_pow m).continuousAt :
    ContinuousAt (fun w : ℂ ↦ w ^ m) 1)) (min 1 (δ / (3 * E₀))) (lt_min zero_lt_one (by positivity))
  let c_im : ℝ := (Complex.arg (γ : ℂ) + (m : ℝ) * (Real.pi / 2)) / τ
  have hω_top := tendsto_advFreq_atTop hτ
  have herr_zero : Tendsto (fun k : ℕ ↦
      ‖advGrid γ τ m k / (Complex.I * (advFreq τ k : ℂ)) - 1‖ + r₀ / advFreq τ k) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_advGrid_div hγ hτ m)).add
      (tendsto_const_nhds.div_atTop hω_top))
  have htail_zero : Tendsto (fun k : ℕ ↦
      (2 * (polyTailConst P + 2 * E₀ * polyTailConst Q)) / advFreq τ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hω_top
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ r₀ ≤ (advGrid γ τ m k).re ∧
      ∃ u : ℂ, u ∈ ball (advGrid γ τ m k) r₀ ∧ delayQuasiPoly P Q τ u = 0 := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_advGrid_re_atTop hγ hτ hm).eventually_ge_atTop r₀, hω_top.eventually_ge_atTop 2,
      hω_top.eventually_ge_atTop (2 * (|c_im| + r₀ + 1)), (tendsto_order.mp herr_zero).2 η hη_pos,
      (tendsto_order.mp htail_zero).2 ((2 / 3) * δ) (by positivity)]
      with k hk1 hk_re hω2 hω_im hω_η hω_tail
    refine ⟨hk1, hk_re, ?_⟩
    let uk := advGrid γ τ m k; let ωk := advFreq τ k
    have hωk_pos : 0 < ωk := by dsimp [ωk]; linarith
    have hz_norm_ge : ∀ z ∈ closedBall uk r₀, ωk / 2 ≤ ‖z‖ ∧ 1 ≤ ‖z‖ := fun z hz ↦ by
      have h1 : |(z - uk).im| ≤ r₀ :=
        (Complex.abs_im_le_norm (z - uk)).trans (mem_closedBall_iff_norm.mp hz)
      have him_uk : uk.im = ωk + c_im := by
        dsimp [uk, ωk, c_im]; rw [advGrid_im hτ m hk1]; dsimp [advFreq]; ring
      rw [Complex.sub_im] at h1
      have hnorm : ωk / 2 ≤ ‖z‖ :=
        (by linarith [(abs_le.mp h1).1, neg_abs_le c_im] : ωk / 2 ≤ z.im).trans
          (Complex.im_le_norm z)
      exact ⟨hnorm, by dsimp [ωk] at *; linarith⟩
    refine (existsUnique_root_delayQuasiPoly_ball hP hτ hr₀_pos hr₀_pi
      (fun z hz ↦ norm_pos_iff.mp (zero_lt_one.trans_le (hz_norm_ge z hz).2)) fun z hz ↦ ?_).exists
    have hzc : z ∈ closedBall uk r₀ := sphere_subset_closedBall hz
    obtain ⟨hz_half, hz1⟩ := hz_norm_ge z hzc
    have hiω_ne : Complex.I * (ωk : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hωk_pos.ne')
    rw [delayQuasiPoly_div_sub_expModel hP hQ hdeg.le (norm_pos_iff.mp (zero_lt_one.trans_le hz1))
      (w := (z / (Complex.I * (ωk : ℂ))) ^ m) (by
        dsimp [uk, ωk, γ, m] at *
        rw [exp_mul_advGrid hγ hτ (Q.natDegree - P.natDegree) hk1, div_pow]
        field_simp [pow_ne_zero (Q.natDegree - P.natDegree) hiω_ne])]
    have hwz_dist : dist (z / (Complex.I * (ωk : ℂ))) 1 < η := by
      rw [dist_eq_norm, show z / (Complex.I * (ωk : ℂ)) - 1 =
          (uk / (Complex.I * (ωk : ℂ)) - 1) + (z - uk) / (Complex.I * (ωk : ℂ)) by ring]
      refine ((norm_add_le _ _).trans ?_).trans_lt hω_η
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hωk_pos]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (mem_closedBall_iff_norm.mp hzc)
        hωk_pos.le)
    have hw_pow : ‖(z / (Complex.I * (ωk : ℂ))) ^ m - 1‖ ≤ min 1 (δ / (3 * E₀)) := by
      have h := hη_pow hwz_dist; rw [one_pow, dist_eq_norm] at h; exact h.le
    refine (norm_rouche_err_lt hP hQ hτ hzc hz1 hw_pow ?_).trans_le (hδ_bound uk z hz)
    exact ((div_le_div_of_nonneg_left (add_nonneg (polyTailConst_nonneg P)
      (mul_nonneg (by positivity) (polyTailConst_nonneg Q))) (by positivity : 0 < ωk / 2)
      hz_half).trans_eq (by ring)).trans_lt hω_tail
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  exact ⟨K₀, (hK₀ K₀ le_rfl).1, fun k hk ↦ (hK₀ k hk).2⟩

/-- **Krall's advanced-type right half-plane root chain**: for nonzero $P, Q \in \mathbb{R}[X]$
with $\deg P < \deg Q$ and $\tau > 0$, there exists an injective sequence $z : \mathbb{N} \to
\mathbb{C}$ of roots of `PaperLib.Polynomial.delayQuasiPoly P Q τ` with $\mathrm{Re}(z_n) \ge 0$
and $\mathrm{Re}(z_n) \to +\infty$. -/
theorem exists_re_tendsto_atTop_roots_delayQuasiPoly_of_natDegree_lt {P Q : ℝ[X]} {τ : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hdeg : P.natDegree < Q.natDegree) (hτ : 0 < τ) :
    ∃ z : ℕ → ℂ, Function.Injective z ∧ (∀ n : ℕ, delayQuasiPoly P Q τ (z n) = 0) ∧
      (∀ n : ℕ, 0 ≤ (z n).re) ∧ Tendsto (fun n : ℕ ↦ (z n).re) atTop atTop := by
  classical
  let γ : ℝ := Q.leadingCoeff / P.leadingCoeff; let m : ℕ := Q.natDegree - P.natDegree
  let r₀ : ℝ := Real.pi / (4 * τ)
  have hr₀_pi : r₀ ≤ Real.pi / (2 * τ) := by
    dsimp [r₀]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  obtain ⟨K₀, hK₀_ge1, hK₀⟩ := exists_adv_rouche_threshold hP hQ hdeg hτ
  let z : ℕ → ℂ := fun n ↦ (hK₀ (n + K₀) (Nat.le_add_left K₀ n)).2.choose
  have hz_spec : ∀ n : ℕ,
      z n ∈ ball (advGrid γ τ m (n + K₀)) r₀ ∧ delayQuasiPoly P Q τ (z n) = 0 :=
    fun n ↦ (hK₀ (n + K₀) (Nat.le_add_left K₀ n)).2.choose_spec
  have hz_re_ge : ∀ n : ℕ, (advGrid γ τ m (n + K₀)).re - r₀ ≤ (z n).re := fun n ↦ by
    have hball := (hz_spec n).1; rw [mem_ball, dist_eq_norm] at hball
    have hre := (Complex.abs_re_le_norm (z n - advGrid γ τ m (n + K₀))).trans_lt hball
    rw [Complex.sub_re] at hre; linarith [(abs_lt.mp hre).1]
  refine ⟨z, ?_, fun n ↦ (hz_spec n).2,
    fun n ↦ by linarith [(hK₀ (n + K₀) (Nat.le_add_left K₀ n)).1, hz_re_ge n], ?_⟩
  · exact injective_of_mem_ball_im_grid (a := Complex.arg (γ : ℂ) + (m : ℝ) * (Real.pi / 2))
      (c := fun n : ℕ ↦ advGrid γ τ m (n + K₀)) (k := fun n : ℕ ↦ ((n + K₀ : ℕ) : ℤ))
      (fun n₁ n₂ h ↦ Nat.add_right_cancel (Int.ofNat.inj h)) hτ hr₀_pi (fun n ↦ (hz_spec n).1)
      (fun n ↦ by rw [advGrid_im hτ m (by omega)]; push_cast; ring)
  · have hγ : γ ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hQ) (leadingCoeff_ne_zero.mpr hP)
    exact tendsto_atTop_mono hz_re_ge (((tendsto_advGrid_re_atTop hγ hτ
      (Nat.sub_pos_of_lt hdeg)).comp (tendsto_add_atTop_nat K₀)).atTop_add tendsto_const_nhds)

/-- When $\deg P < \deg Q$ and $\tau > 0$, `PaperLib.Polynomial.delayQuasiPoly P Q τ` has
infinitely many roots with real part $\ge \max(0, M)$ for every $M \in \mathbb{R}$. -/
theorem infinite_re_ge_max_roots_delayQuasiPoly_of_natDegree_lt {P Q : ℝ[X]} {τ : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hdeg : P.natDegree < Q.natDegree) (hτ : 0 < τ) (M : ℝ) :
    {w : ℂ | delayQuasiPoly P Q τ w = 0 ∧ max 0 M ≤ w.re}.Infinite := by
  obtain ⟨z, hz_inj, hz_zero, -, hz_top⟩ :=
    exists_re_tendsto_atTop_roots_delayQuasiPoly_of_natDegree_lt hP hQ hdeg hτ
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hz_top) (max 0 M)
  exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ z (n + N))
    (hz_inj.comp (add_left_injective N))
    fun n ↦ ⟨hz_zero (n + N), hN (n + N) (Nat.le_add_left N n)⟩

/-- Closed right half-plane corollary of
`PaperLib.Polynomial.infinite_re_ge_max_roots_delayQuasiPoly_of_natDegree_lt`. -/
theorem infinite_re_nonneg_roots_delayQuasiPoly_of_natDegree_lt {P Q : ℝ[X]} {τ : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hdeg : P.natDegree < Q.natDegree) (hτ : 0 < τ) :
    {w : ℂ | delayQuasiPoly P Q τ w = 0 ∧ 0 ≤ w.re}.Infinite := by
  simpa using infinite_re_ge_max_roots_delayQuasiPoly_of_natDegree_lt hP hQ hdeg hτ 0

end AdvancedRootChain

section Witnesses

/-- Exact zero-degree root characterization: for $\alpha_1 \beta_1 \neq 0$ and $\tau > 0$, the
roots of $\alpha_1 - e^{-\tau z} \beta_1$ are precisely
`PaperLib.Polynomial.neutralRootGrid α₁ β₁ τ`. -/
theorem delayQuasiPoly_C_eq_zero_iff {α₁ β₁ τ : ℝ} (hαβ : α₁ * β₁ ≠ 0) (hτ : 0 < τ) (z : ℂ) :
    delayQuasiPoly (C α₁) (C β₁) τ z = 0 ↔ ∃ k : ℤ, z = neutralRootGrid α₁ β₁ τ k := by
  have hα_c : (α₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul hαβ)
  have hβ_c : (β₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul hαβ)
  have hτ_c : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  rw [delayQuasiPoly, aeval_C, aeval_C]
  change (α₁ : ℂ) - Complex.exp (-(τ : ℂ) * z) * (β₁ : ℂ) = 0 ↔ _
  have hexp_iff : (α₁ : ℂ) - Complex.exp (-(τ : ℂ) * z) * (β₁ : ℂ) = 0 ↔
      Complex.exp ((τ : ℂ) * z) = ((β₁ / α₁ : ℝ) : ℂ) := by
    have hexp_ne : Complex.exp ((τ : ℂ) * z) ≠ 0 := Complex.exp_ne_zero _
    rw [show -(τ : ℂ) * z = -((τ : ℂ) * z) by ring, Complex.exp_neg]; push_cast
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inv_mul_eq_div]; field_simp [hα_c, hβ_c]; ring⟩
    have h1 : (Complex.exp ((τ : ℂ) * z))⁻¹ * (β₁ : ℂ) = (α₁ : ℂ) := (sub_eq_zero.mp h).symm
    rw [inv_mul_eq_div, div_eq_iff hexp_ne] at h1
    exact eq_div_of_mul_eq hα_c (by linear_combination -h1)
  rw [hexp_iff, ← exp_mul_neutralRootGrid hτ hαβ 0, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, mul_left_cancel₀ hτ_c ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩ <;>
    · rw [hk, mul_neutralRootGrid hτ.ne' 0, mul_neutralRootGrid hτ.ne' k]
      simp only [Int.cast_zero]; ring

/-- Pointwise nonvanishing of $(w + 2) - e^{-w}$ on $\{\mathrm{Re}\, w \ge 0\}$. -/
theorem delayQuasiPoly_X_add_C_two_ne_zero_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) :
    delayQuasiPoly (X + C 2) 1 1 w ≠ 0 := by
  intro h0; rw [delayQuasiPoly] at h0
  simp only [map_add, aeval_X, aeval_C, map_one, Complex.ofReal_one, neg_one_mul, mul_one,
    sub_eq_zero] at h0
  have h2 : 2 ≤ ‖w + (2 : ℝ)‖ := (by simp only [Complex.add_re, Complex.ofReal_re]; linarith :
    2 ≤ (w + (2 : ℝ)).re).trans (Complex.re_le_norm _)
  have hexp : ‖Complex.exp (-w)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]; linarith
  linarith [show ‖w + (2 : ℝ)‖ = ‖Complex.exp (-w)‖ by simpa using congrArg norm h0]

/-- Sharpness witness: `PaperLib.Polynomial.delayQuasiPoly (X + C 2) 1 1` has no roots with
$\mathrm{Re}\, w \ge 0$. -/
theorem re_nonneg_roots_delayQuasiPoly_X_add_C_two_eq_empty :
    {w : ℂ | delayQuasiPoly (X + C 2) 1 1 w = 0 ∧ 0 ≤ w.re} = ∅ := by
  ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun h0 hw ↦ delayQuasiPoly_X_add_C_two_ne_zero_of_re_nonneg hw h0
end Witnesses
end PaperLib.Polynomial
