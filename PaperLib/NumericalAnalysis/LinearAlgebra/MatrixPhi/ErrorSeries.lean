module

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPhi.OneNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPhi.PatersonStockmeyer
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.PowerSeries.Exp
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import Mathlib.Algebra.Polynomial.Coeff

/-!
# $\alpha_p$ Power Bounds, Truncated Exponential Error Series, and Logarithmic Inversion

This module establishes the spectral and power-norm prerequisites for backward error analysis of
truncated-Taylor $\varphi_1$ and exponential integrators:

1. **Sylvester coin lemma and $\alpha_p$-norm parameter**: every $k \ge p(p-1)$ ($p \ge 1$) is
   a nonnegative integer combination $i p + j (p + 1)$, yielding
   $\alpha_p(a) = \max(\|a^p\|^{1/p}, \|a^{p+1}\|^{1/(p+1)})$, power bounds
   $\|a^k\| \le \alpha_p(a)^k \le \|a\| \alpha_p(a)^{k-1}$, and the Gelfand spectral-radius bound
   $\rho_{\mathrm{G}}(a) \le \alpha_p(a)$.
2. **Exact backward-error remainder series and majorant $W_m$**: exact rational coefficients
   $d_{m,j} = (-1)^{j-m-1} / ((m+1)!(j-m-2)! j)$ ($j \ge m + 2$) of
   $\exp(-x)\tilde{T}_m(x) - 1$, Banach-algebra convergence, and the entire nonnegative majorant
   $W_m(r) = \sum_{j=m+2}^\infty |d_{m,j}| r^j \le r^{m+2} e^r$.
3. **Analytic inversion on $\rho_{\mathrm{G}}(y - 1) < 1$ and $h_{m+2}$**: analytic continuation
   proving $\exp(\log y) = y$ whenever $\mathrm{gelfandRadius}(y - 1) < 1$ in any real Banach
   algebra, yielding $\tilde{T}_m(x) = \exp(x + h_{m+2}(x))$ on $\Omega_m$ (including spectral
   radius $< 1$ on complex matrices).

## Main definitions

- `PaperLib.NumericalAnalysis.alphaParam`: Al-Mohy--Higham norm-power parameter $\alpha_p(a)$.
- `PaperLib.NumericalAnalysis.expTaylorErrPoly`,
  `PaperLib.NumericalAnalysis.expTaylorErrSeries`,
  `PaperLib.NumericalAnalysis.expTaylorErrCoeff`,
  `PaperLib.NumericalAnalysis.expTaylorErrMajorant`: truncated exponential remainder polynomial,
  formal power series $\exp(-X)\tilde{T}_m(X) - 1$, rational coefficients $d_{m,j}$, and entire
  scalar majorant $W_m(r)$.
- `PaperLib.NumericalAnalysis.phiBackwardError`: logarithmic backward-error perturbation
  $h_{m+2}(x) = \log(\exp(-x)\tilde{T}_m(x))$.

## Main results

- `PaperLib.NumericalAnalysis.exists_mul_add_mul_succ_eq`,
  `PaperLib.NumericalAnalysis.alphaParam_def`, `PaperLib.NumericalAnalysis.alphaParam_zero`,
  `PaperLib.NumericalAnalysis.alphaParam_of_pos`, `PaperLib.NumericalAnalysis.alphaParam_nonneg`,
  `PaperLib.NumericalAnalysis.alphaParam_le_norm`, `PaperLib.NumericalAnalysis.alphaParam_one`,
  `PaperLib.NumericalAnalysis.alphaParam_smul`,
  `PaperLib.NumericalAnalysis.norm_pow_le_alphaParam_pow`,
  `PaperLib.NumericalAnalysis.norm_pow_le_norm_mul_alphaParam_pow_pred`,
  `PaperLib.NumericalAnalysis.gelfandRadius_le_alphaParam`.
- `PaperLib.NumericalAnalysis.expTaylorErrCoeff_def`,
  `PaperLib.NumericalAnalysis.expTaylorErrCoeff_zero`,
  `PaperLib.NumericalAnalysis.expTaylorErrCoeff_eq_zero_of_le`,
  `PaperLib.NumericalAnalysis.expTaylorErrCoeff_of_ge`,
  `PaperLib.NumericalAnalysis.abs_expTaylorErrCoeff_le`,
  `PaperLib.NumericalAnalysis.hasSum_exp_neg_mul_expTaylor_sub_one`,
  `PaperLib.NumericalAnalysis.expTaylorErrMajorant_def`,
  `PaperLib.NumericalAnalysis.expTaylorErrMajorant_zero`,
  `PaperLib.NumericalAnalysis.summable_expTaylorErrMajorant`,
  `PaperLib.NumericalAnalysis.expTaylorErrMajorant_nonneg`,
  `PaperLib.NumericalAnalysis.expTaylorErrMajorant_mono`,
  `PaperLib.NumericalAnalysis.expTaylorErrMajorant_le_pow_mul_exp`,
  `PaperLib.NumericalAnalysis.norm_exp_neg_mul_expTaylor_sub_one_le_majorant`,
  `PaperLib.NumericalAnalysis.gelfandRadius_exp_neg_mul_expTaylor_sub_one_lt_one`.
- `PaperLib.NumericalAnalysis.exp_log_of_gelfandRadius_sub_one_lt_one`,
  `PaperLib.NumericalAnalysis.phiBackwardError_def`,
  `PaperLib.NumericalAnalysis.phiBackwardError_zero`,
  `PaperLib.NumericalAnalysis.commute_phiBackwardError_self`,
  `PaperLib.NumericalAnalysis.exp_add_phiBackwardError`,
  `PaperLib.NumericalAnalysis.gelfandRadius_lt_one_iff_spectralRadius_lt_one`,
  `PaperLib.NumericalAnalysis.matrix_exp_add_phiBackwardError_of_spectralRadius_lt_one`,
  `PaperLib.NumericalAnalysis.exp_add_phiBackwardError_of_majorant_lt_one`.

## References

* A. H. Al-Mohy and N. J. Higham, *A New Scaling and Squaring Algorithm for the Matrix
  Exponential*, SIAM Journal on Matrix Analysis and Applications **31** (2009), no. 3,
  970–989, `doi:10.1137/09074721x`.
* A. H. Al-Mohy and N. J. Higham, *Computing the Action of the Matrix Exponential, with an
  Application to Exponential Integrators*, SIAM Journal on Scientific Computing **33** (2011),
  no. 2, 488–511, `doi:10.1137/100788860`.
* N. J. Higham, *Functions of Matrices*, Society for Industrial and Applied Mathematics,
  Philadelphia, PA, 2008, `doi:10.1137/1.9780898717778`.
-/

public section

open scoped ENNReal NNReal Topology

namespace PaperLib.NumericalAnalysis

open _root_.NumericalAnalysis

/-! ### Sylvester Coin Lemma and Al-Mohy--Higham $\alpha_p$ Parameter -/

section AlphaParam

/-- **Sylvester Frobenius coin lemma** for $(p, p+1)$: for every $p \ge 1$ and every
$k \ge p(p - 1)$, there exist $i, j \in \mathbb{N}$ such that $k = i p + j (p + 1)$. -/
theorem exists_mul_add_mul_succ_eq {p k : ℕ} (hp : 1 ≤ p) (hk : p * (p - 1) ≤ k) :
    ∃ i j : ℕ, k = i * p + j * (p + 1) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · exact ⟨k, 0, by simp⟩
  · have hr_lt : k % p < p := Nat.mod_lt k hp
    have hdiv_mod : p * (k / p) + k % p = k := Nat.div_add_mod k p
    have hle : k % p ≤ k / p := by
      by_contra hlt
      have _h1 : k / p + 1 ≤ k % p := Nat.lt_of_not_ge hlt
      have _h2 : k % p ≤ p - 1 := by omega
      have h3 : k / p ≤ p - 2 := by omega
      have h4 : p * (k / p) ≤ p * (p - 2) := Nat.mul_le_mul_left p h3
      have hp2' : p * (p - 1) = p * (p - 2) + p := by
        rw [show p - 1 = (p - 2) + 1 by omega, mul_add, mul_one]
      have h5 : k < p * (p - 1) := by omega
      exact absurd hk (not_le_of_gt h5)
    refine ⟨k / p - k % p, k % p, ?_⟩
    have hmul : k % p * p ≤ k / p * p := Nat.mul_le_mul_right p hle
    calc k = p * (k / p) + k % p := hdiv_mod.symm
      _ = k / p * p + k % p := by rw [mul_comm]
      _ = (k / p * p - k % p * p) + (k % p * p + k % p) := by omega
      _ = (k / p - k % p) * p + k % p * (p + 1) := by
        rw [Nat.sub_mul, mul_add, mul_one]

/-- Al-Mohy--Higham norm-power parameter
$\alpha_p(a) = \max(\|a^p\|^{1/p}, \|a^{p+1}\|^{1/(p+1)})$ for $p \ge 1$ (and $\|a\|$ when
$p = 0$). -/
noncomputable def alphaParam {A : Type*} [Pow A ℕ] [Norm A] (p : ℕ) (a : A) : ℝ :=
  if p = 0 then ‖a‖
  else max (‖a ^ p‖ ^ (p : ℝ)⁻¹) (‖a ^ (p + 1)‖ ^ ((p + 1 : ℕ) : ℝ)⁻¹)

/-- Definitional unfolding of `alphaParam`. -/
theorem alphaParam_def {A : Type*} [Pow A ℕ] [Norm A] (p : ℕ) (a : A) :
    alphaParam p a =
      if p = 0 then ‖a‖
      else max (‖a ^ p‖ ^ (p : ℝ)⁻¹) (‖a ^ (p + 1)‖ ^ ((p + 1 : ℕ) : ℝ)⁻¹) := by rfl

@[simp, grind =]
theorem alphaParam_zero {A : Type*} [Pow A ℕ] [Norm A] (a : A) :
    alphaParam 0 a = ‖a‖ := by
  simp [alphaParam_def]

/-- Positive-index formula for `alphaParam`. -/
theorem alphaParam_of_pos {A : Type*} [Pow A ℕ] [Norm A] {p : ℕ} (hp : 1 ≤ p) (a : A) :
    alphaParam p a = max (‖a ^ p‖ ^ (p : ℝ)⁻¹) (‖a ^ (p + 1)‖ ^ ((p + 1 : ℕ) : ℝ)⁻¹) := by
  rw [alphaParam_def, ite_eq_right fun h ↦ by omega]

section AlphaSeminormed

variable {A : Type*} [SeminormedRing A]

/-- Nonnegativity of `alphaParam p a`. -/
theorem alphaParam_nonneg (p : ℕ) (a : A) : 0 ≤ alphaParam p a := by
  by_cases hp : p = 0
  · subst hp; simp [norm_nonneg]
  · rw [alphaParam_of_pos (Nat.pos_of_ne_zero hp)]
    exact le_max_of_le_left (Real.rpow_nonneg (norm_nonneg _) _)

/-- `alphaParam p a ≤ ‖a‖` for all $p \in \mathbb{N}$ in any seminormed ring. -/
theorem alphaParam_le_norm (p : ℕ) (a : A) : alphaParam p a ≤ ‖a‖ := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    rw [alphaParam_of_pos hp1]
    refine max_le ?_ ?_
    · rw [Real.rpow_inv_le_iff_of_pos (norm_nonneg _) (norm_nonneg _) (by positivity),
        Real.rpow_natCast]
      exact norm_pow_le' a hp1
    · rw [Real.rpow_inv_le_iff_of_pos (norm_nonneg _) (norm_nonneg _) (by positivity),
        Real.rpow_natCast]
      exact norm_pow_le' a (Nat.succ_pos p)

/-- At `p = 1`, `alphaParam 1 a = ‖a‖`. -/
@[simp, grind =]
theorem alphaParam_one (a : A) : alphaParam 1 a = ‖a‖ := by
  refine le_antisymm (alphaParam_le_norm 1 a) ?_
  rw [alphaParam_of_pos le_rfl]
  simp only [pow_one, Nat.cast_one, inv_one, Real.rpow_one]
  exact le_max_left _ _

/-- Positive homogeneity of `alphaParam` under scalar multiplication. -/
theorem alphaParam_smul {𝕜 : Type*} [NormedField 𝕜] [Module 𝕜 A] [IsScalarTower 𝕜 A A]
    [SMulCommClass 𝕜 A A] [NormSMulClass 𝕜 A] (p : ℕ) (c : 𝕜) (a : A) :
    alphaParam p (c • a) = ‖c‖ * alphaParam p a := by
  by_cases hp : p = 0
  · subst hp; simp [norm_smul]
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    rw [alphaParam_of_pos hp1, alphaParam_of_pos hp1, smul_pow, smul_pow, norm_smul, norm_smul,
      norm_pow c p, norm_pow c (p + 1), Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_natCast_mul (norm_nonneg c), ← Real.rpow_natCast_mul (norm_nonneg c),
      mul_inv_cancel₀ (by positivity), mul_inv_cancel₀ (by positivity)]
    simp only [Real.rpow_one]
    rw [mul_max_of_nonneg _ _ (norm_nonneg c)]

private theorem norm_pow_base_le_alphaParam_pow {p : ℕ} (hp : 1 ≤ p) (a : A) :
    ‖a ^ p‖ ≤ alphaParam p a ^ p := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : ‖a ^ p‖ ^ (p : ℝ)⁻¹ ≤ alphaParam p a := by
    rw [alphaParam_of_pos hp]; exact le_max_left _ _
  calc ‖a ^ p‖ = (‖a ^ p‖ ^ (p : ℝ)⁻¹) ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hp0,
          Real.rpow_one]
    _ ≤ alphaParam p a ^ p :=
        pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hle p

private theorem norm_pow_succ_le_alphaParam_pow {p : ℕ} (hp : 1 ≤ p) (a : A) :
    ‖a ^ (p + 1)‖ ≤ alphaParam p a ^ (p + 1) := by
  have hp0 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hle : ‖a ^ (p + 1)‖ ^ ((p + 1 : ℕ) : ℝ)⁻¹ ≤ alphaParam p a := by
    rw [alphaParam_of_pos hp]; exact le_max_right _ _
  calc ‖a ^ (p + 1)‖ = (‖a ^ (p + 1)‖ ^ ((p + 1 : ℕ) : ℝ)⁻¹) ^ (p + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hp0,
          Real.rpow_one]
    _ ≤ alphaParam p a ^ (p + 1) :=
        pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hle (p + 1)

/-- **Power norm bound via $\alpha_p$**: for every $p \ge 1$ and $k \ge \max(1, p(p - 1))$,
$\|a^k\| \le \alpha_p(a)^k$ in any seminormed ring. -/
theorem norm_pow_le_alphaParam_pow {p k : ℕ} (hp : 1 ≤ p) (hk : max 1 (p * (p - 1)) ≤ k)
    (a : A) : ‖a ^ k‖ ≤ alphaParam p a ^ k := by
  have hk_ge : p * (p - 1) ≤ k := (le_max_right 1 _).trans hk
  obtain ⟨i, j, hij⟩ := exists_mul_add_mul_succ_eq hp hk_ge
  have hij_ne : i ≠ 0 ∨ j ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    simp at hij
    have : 1 ≤ k := (le_max_left 1 _).trans hk
    omega
  have ha_nn : 0 ≤ alphaParam p a := alphaParam_nonneg p a
  have hpi : ∀ r : ℕ, 1 ≤ r → ‖a ^ (r * p)‖ ≤ alphaParam p a ^ (r * p) := by
    intro r hr
    rw [mul_comm r p, pow_mul, pow_mul]
    refine (norm_pow_le' (a ^ p) hr).trans ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_pow_base_le_alphaParam_pow hp a) r
  have hpj : ∀ s : ℕ, 1 ≤ s → ‖a ^ (s * (p + 1))‖ ≤ alphaParam p a ^ (s * (p + 1)) := by
    intro s hs
    rw [mul_comm s (p + 1), pow_mul, pow_mul]
    refine (norm_pow_le' (a ^ (p + 1)) hs).trans ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_pow_succ_le_alphaParam_pow hp a) s
  rw [hij, pow_add]
  rcases hij_ne with hi | hj
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi
    by_cases hj0 : j = 0
    · subst hj0; simpa using hpi i hi1
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      refine (norm_mul_le _ _).trans ?_
      rw [pow_add]
      exact mul_le_mul (hpi i hi1) (hpj j hj1) (norm_nonneg _) (pow_nonneg ha_nn _)
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
    by_cases hi0 : i = 0
    · subst hi0; simpa using hpj j hj1
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      refine (norm_mul_le _ _).trans ?_
      rw [pow_add]
      exact mul_le_mul (hpi i hi1) (hpj j hj1) (norm_nonneg _) (pow_nonneg ha_nn _)

/-- **Al-Mohy--Higham sharpened power bound**: for every $p \ge 1$ and $k \ge \max(1, p(p - 1))$,
$\|a^k\| \le \|a\| \cdot \alpha_p(a)^{k - 1}$. -/
theorem norm_pow_le_norm_mul_alphaParam_pow_pred {p k : ℕ} (hp : 1 ≤ p)
    (hk : max 1 (p * (p - 1)) ≤ k) (a : A) :
    ‖a ^ k‖ ≤ ‖a‖ * alphaParam p a ^ (k - 1) := by
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
  calc ‖a ^ k‖ ≤ alphaParam p a ^ k := norm_pow_le_alphaParam_pow hp hk a
    _ = alphaParam p a * alphaParam p a ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    _ ≤ ‖a‖ * alphaParam p a ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (alphaParam_le_norm p a)
          (pow_nonneg (alphaParam_nonneg p a) _)

/-- Gelfand spectral-radius upper bound $\rho_{\mathrm{G}}(a) \le \alpha_p(a)$ for all $p \ge 1$. -/
theorem gelfandRadius_le_alphaParam {p : ℕ} (hp : 1 ≤ p) (a : A) :
    gelfandRadius a ≤ alphaParam p a := by
  refine le_of_tendsto (tendsto_gelfandRadius a) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (p * (p - 1)), fun k hk ↦ ?_⟩
  have hk0 : k ≠ 0 := by have := (le_max_left 1 _).trans hk; omega
  have ha_nn : 0 ≤ alphaParam p a := alphaParam_nonneg p a
  calc ‖a ^ k‖ ^ (k : ℝ)⁻¹
      ≤ (alphaParam p a ^ k) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_pow_le_alphaParam_pow hp hk a) (by positivity)
    _ = alphaParam p a := Real.pow_rpow_inv_natCast ha_nn hk0

end AlphaSeminormed

end AlphaParam

/-! ### Exact Backward-Error Remainder Series $\exp(-x)\tilde{T}_m(x) - 1$ and Majorant $W_m$ -/

section ExpTaylorErrSeries

private lemma binomial_alt_partial_sum (n r : ℕ) (hr : r ≤ n) :
    ∑ k ∈ Finset.range (r + 1), ((-1 : ℚ) ^ (n + 1 - k) * (Nat.choose (n + 1) k : ℚ)) =
      (-1 : ℚ) ^ (n + 1 - r) * (Nat.choose n r : ℚ) := by
  induction r with
  | zero => simp [pow_succ]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (by omega), Nat.choose_succ_succ, Nat.cast_add]
    have hpow : (-1 : ℚ) ^ (n + 1 - r) = -((-1 : ℚ) ^ (n + 1 - (r + 1))) := by
      rw [show n + 1 - r = (n + 1 - (r + 1)) + 1 by omega, pow_succ]; ring
    rw [hpow]
    ring

/-- Truncated exponential polynomial $\tilde{T}_m(X) = \sum_{k=0}^{m+1} \frac{1}{k!} X^k$ in
`Polynomial ℚ`. -/
noncomputable def expTaylorErrPoly (m : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (m + 2), Polynomial.monomial k ((k.factorial : ℚ)⁻¹)

/-- Formal power series $\exp(-X) \tilde{T}_m(X) - 1$ in `PowerSeries ℚ`. -/
noncomputable def expTaylorErrSeries (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) * (expTaylorErrPoly m : PowerSeries ℚ) - 1

/-- $j$-th rational coefficient $d_{m,j}$ of $\exp(-X)\tilde{T}_m(X) - 1$. -/
noncomputable def expTaylorErrCoeff (m j : ℕ) : ℚ :=
  PowerSeries.coeff j (expTaylorErrSeries m)

/-- Definitional unfolding of `expTaylorErrCoeff`. -/
theorem expTaylorErrCoeff_def (m j : ℕ) :
    expTaylorErrCoeff m j = PowerSeries.coeff j (expTaylorErrSeries m) := by rfl

private theorem coeff_expTaylorErrPoly (m k : ℕ) :
    (expTaylorErrPoly m).coeff k =
      if k < m + 2 then (k.factorial : ℚ)⁻¹ else 0 := by
  classical
  change (Polynomial.lcoeff ℚ k) (expTaylorErrPoly m) = _
  rw [expTaylorErrPoly, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; exact ite_eq_right (fun h ↦ hbk h)
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  · exact Finset.sum_eq_zero fun b hb ↦ by
      have hb' : b < m + 2 := Finset.mem_range.mp hb
      exact ite_eq_right fun (h : b = k) ↦ hk (h ▸ hb')

private theorem expTaylorErrCoeff_eq_sum (m j : ℕ) :
    expTaylorErrCoeff m j =
      (∑ k ∈ Finset.range (min (j + 1) (m + 2)),
        (-1 : ℚ) ^ (j - k) * ((j - k).factorial : ℚ)⁻¹ * (k.factorial : ℚ)⁻¹) -
      if j = 0 then 1 else 0 := by
  rw [expTaylorErrCoeff_def, expTaylorErrSeries, map_sub, PowerSeries.coeff_mul,
    PowerSeries.coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  rw [← Finset.sum_flip]
  have hflip : (∑ x ∈ Finset.range (j + 1),
      PowerSeries.coeff (j - x) (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) *
        PowerSeries.coeff (j - (j - x)) (expTaylorErrPoly m : PowerSeries ℚ)) =
      ∑ k ∈ Finset.range (j + 1),
        PowerSeries.coeff (j - k) (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) *
          PowerSeries.coeff k (expTaylorErrPoly m : PowerSeries ℚ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  dsimp only
  rw [hflip]
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, one_div, Polynomial.coeff_coe, coeff_expTaylorErrPoly]
  have hterm (k : ℕ) :
      (-1 : ℚ) ^ (j - k) * ((j - k).factorial : ℚ)⁻¹ *
          (if k < m + 2 then (k.factorial : ℚ)⁻¹ else 0) =
        if k < m + 2 then
          (-1 : ℚ) ^ (j - k) * ((j - k).factorial : ℚ)⁻¹ * (k.factorial : ℚ)⁻¹
        else 0 := by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- All coefficients of order $j \le m + 1$ in $\exp(-X)\tilde{T}_m(X) - 1$ vanish identically. -/
theorem expTaylorErrCoeff_eq_zero_of_le (m : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    expTaylorErrCoeff m j = 0 := by
  rw [expTaylorErrCoeff_eq_sum, Nat.min_eq_left (by omega)]
  have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hsum : ∑ k ∈ Finset.range (j + 1),
      (-1 : ℚ) ^ (j - k) * ((j - k).factorial : ℚ)⁻¹ * (k.factorial : ℚ)⁻¹ =
      (j.factorial : ℚ)⁻¹ *
        ∑ k ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - k) * (Nat.choose j k : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_choose ℚ hk']
    have h1 : ((j - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [hsum]
  rcases j with _ | j
  · simp
  · have hzero : ∑ k ∈ Finset.range (j + 2), (-1 : ℚ) ^ (j + 1 - k) *
        (Nat.choose (j + 1) k : ℚ) = 0 := by
      have h := add_pow (1 : ℚ) (-1 : ℚ) (j + 1)
      rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero j)] at h
      simpa [one_pow, one_mul, mul_comm] using h.symm
    rw [hzero, mul_zero, ite_eq_right (fun h ↦ by omega), sub_zero]

/-- Exact closed form of the $j$-th coefficient of $\exp(-X)\tilde{T}_m(X) - 1$ for $j \ge m + 2$:
$d_{m,j} = \frac{(-1)^{j - m - 1}}{(m + 1)!\,(j - m - 2)!\,j}$. -/
theorem expTaylorErrCoeff_of_ge (m : ℕ) {j : ℕ} (hj : m + 2 ≤ j) :
    expTaylorErrCoeff m j =
      (-1 : ℚ) ^ (j - m - 1) /
        (((m + 1).factorial : ℚ) * ((j - m - 2).factorial : ℚ) * j) := by
  rw [expTaylorErrCoeff_eq_sum, Nat.min_eq_right (by omega),
    ite_eq_right (fun h ↦ by omega), sub_zero]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨j - 1, by omega⟩
  have hsum : ∑ k ∈ Finset.range (m + 2),
      (-1 : ℚ) ^ (n + 1 - k) * ((n + 1 - k).factorial : ℚ)⁻¹ * (k.factorial : ℚ)⁻¹ =
      ((n + 1).factorial : ℚ)⁻¹ *
        ∑ k ∈ Finset.range (m + 2), (-1 : ℚ) ^ (n + 1 - k) * (Nat.choose (n + 1) k : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n + 1 := by have := Finset.mem_range.mp hk; omega
    rw [Nat.cast_choose ℚ hk']
    have h0 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : ((n + 1 - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [hsum, binomial_alt_partial_sum n (m + 1) (by omega),
    Nat.cast_choose ℚ (by omega : m + 1 ≤ n)]
  have hsub1 : n + 1 - m - 1 = n + 1 - (m + 1) := by omega
  have hsub2 : n - (m + 1) = n + 1 - m - 2 := by omega
  rw [hsub1, hsub2, Nat.factorial_succ n, Nat.cast_mul]
  have h0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : (((m + 1).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (((n + 1 - m - 2).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

/-- Constant coefficient of `expTaylorErrSeries m` is `0`. -/
@[simp, grind =]
theorem expTaylorErrCoeff_zero (m : ℕ) : expTaylorErrCoeff m 0 = 0 :=
  expTaylorErrCoeff_eq_zero_of_le m (Nat.zero_le _)

/-- Factorial bound on the coefficients of `expTaylorErrSeries m`:
`|(expTaylorErrCoeff m (j + (m + 2)) : ℝ)| ≤ 1 / (j.factorial : ℝ)`. -/
theorem abs_expTaylorErrCoeff_le (m j : ℕ) :
    |(expTaylorErrCoeff m (j + (m + 2)) : ℝ)| ≤ 1 / (j.factorial : ℝ) := by
  rw [expTaylorErrCoeff_of_ge m (by omega)]
  have hsub1 : j + (m + 2) - m - 2 = j := by omega
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_mul, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast, hsub1, abs_div, abs_pow, abs_neg,
    abs_one, one_pow, abs_of_pos (by positivity)]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  have hm1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast (m + 1).factorial_pos
  have hj1 : (1 : ℝ) ≤ ((j + (m + 2) : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ j + (m + 2) by omega)
  calc (j.factorial : ℝ) = 1 * (j.factorial : ℝ) * 1 := by ring
    _ ≤ ((m + 1).factorial : ℝ) * (j.factorial : ℝ) * ((j + (m + 2) : ℕ) : ℝ) := by
      gcongr

section ExpNegMulExpTaylor

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- Exact series expansion of $\exp(-x) \tilde{T}_m(x) - 1$ over any complete normed
$\mathbb{Q}$-algebra. -/
theorem hasSum_exp_neg_mul_expTaylor_sub_one (m : ℕ) (x : A) :
    HasSum (fun k : ℕ ↦ expTaylorErrCoeff m (k + (m + 2)) • x ^ (k + (m + 2)))
      (NormedSpace.exp (-x) * expTaylor m x - 1) := by
  let f : ℕ → A := fun i ↦ ((-1 : ℚ) ^ i * (i.factorial : ℚ)⁻¹) • x ^ i
  let g : ℕ → A := fun k ↦ if k < m + 2 then ((k.factorial : ℚ)⁻¹) • x ^ k else 0
  have hf_eq (i : ℕ) : f i = ((i.factorial : ℚ)⁻¹) • (-x) ^ i := by
    dsimp only [f]
    rw [show -x = (-1 : ℚ) • x by simp, smul_pow, smul_smul, mul_comm]
  have hf_sum : HasSum f (NormedSpace.exp (-x)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (-x)).congr_fun (hf_eq ·)
  have hf_norm : Summable fun i : ℕ ↦ ‖f i‖ :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) (-x)).congr fun i ↦ by rw [hf_eq]
  have hg_sum : HasSum g (expTaylor m x) := by
    rw [expTaylor_eq_sum]
    have hfg : ∑ k ∈ Finset.range (m + 2), g k =
        ∑ k ∈ Finset.range (m + 2), ((k.factorial : ℚ)⁻¹) • x ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [g, Finset.mem_range.mp hk]
    rw [← hfg]
    exact hasSum_sum_of_ne_finset_zero (s := Finset.range (m + 2)) fun k hk ↦ by
      simp [g, Finset.mem_range.not.mp hk]
  have hg_norm : Summable fun k : ℕ ↦ ‖g k‖ :=
    summable_of_ne_finset_zero (s := Finset.range (m + 2)) fun k hk ↦ by
      simp [g, Finset.mem_range.not.mp hk]
  have hprod : HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), f (n - k) * g k)
      (NormedSpace.exp (-x) * expTaylor m x) := by
    have hmul := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [hf_sum.tsum_eq, hg_sum.tsum_eq] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [Nat.sub_sub_self hk']
  have hone : HasSum (fun n : ℕ ↦ if n = 0 then (1 : A) else 0) 1 := by
    refine (hasSum_ite_eq (0 : ℕ) (1 : A)).congr_fun fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [hn]
  have hdiff := hprod.sub hone
  have hdiff_eq :
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), f (n - k) * g k) -
          if n = 0 then (1 : A) else 0) =
        fun n : ℕ ↦ expTaylorErrCoeff m n • x ^ n := by
    funext n
    rw [expTaylorErrCoeff_eq_sum, sub_smul]
    congr 1
    · have hfg : (∑ k ∈ Finset.range (n + 1), f (n - k) * g k) =
          ∑ k ∈ Finset.range (n + 1),
            if k < m + 2 then
              ((-1 : ℚ) ^ (n - k) * ((n - k).factorial : ℚ)⁻¹ * (k.factorial : ℚ)⁻¹) • x ^ n
            else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [f, g]
        split_ifs
        · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add,
            Nat.sub_add_cancel hk']
        · simp
      rw [hfg, ← Finset.sum_filter, Finset.sum_smul]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · by_cases hn : n = 0 <;> simp [hn]
  rw [hdiff_eq] at hdiff
  have hshift := (hasSum_nat_add_iff' (m + 2)).mpr hdiff
  have hinit : ∑ i ∈ Finset.range (m + 2), expTaylorErrCoeff m i • x ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [expTaylorErrCoeff_eq_zero_of_le m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
        zero_smul]
  simpa only [hinit, sub_zero] using hshift

end ExpNegMulExpTaylor

/-- Nonnegative entire majorant $W_m(r) = \sum_{j=0}^\infty |d_{m, j+m+2}| r^{j+m+2}$ of
$\exp(-x)\tilde{T}_m(x) - 1$. -/
noncomputable def expTaylorErrMajorant (m : ℕ) (r : ℝ) : ℝ :=
  ∑' j : ℕ, |(expTaylorErrCoeff m (j + (m + 2)) : ℝ)| * r ^ (j + (m + 2))

/-- Definitional unfolding of `expTaylorErrMajorant`. -/
theorem expTaylorErrMajorant_def (m : ℕ) (r : ℝ) :
    expTaylorErrMajorant m r =
      ∑' j : ℕ, |(expTaylorErrCoeff m (j + (m + 2)) : ℝ)| * r ^ (j + (m + 2)) := by rfl

/-- At `r = 0`, `expTaylorErrMajorant m 0 = 0`. -/
@[simp, grind =]
theorem expTaylorErrMajorant_zero (m : ℕ) : expTaylorErrMajorant m 0 = 0 := by
  simp [expTaylorErrMajorant_def]

/-- The defining series of `expTaylorErrMajorant` is absolutely summable for every `r : ℝ`. -/
theorem summable_expTaylorErrMajorant (m : ℕ) (r : ℝ) :
    Summable fun j : ℕ ↦ |(expTaylorErrCoeff m (j + (m + 2)) : ℝ)| * r ^ (j + (m + 2)) := by
  refine .of_norm_bounded (g := fun j : ℕ ↦ |r| ^ (m + 2) * (|r| ^ j / (j.factorial : ℝ)))
    ((Real.summable_pow_div_factorial |r|).mul_left _) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_pow, pow_add, mul_comm (|r| ^ j) (|r| ^ (m + 2)),
    ← mul_assoc, mul_comm (|(expTaylorErrCoeff m (j + (m + 2)) : ℝ)|) (|r| ^ (m + 2)),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg r) _)
  rw [mul_comm, div_eq_mul_inv]
  calc |r| ^ j * |(expTaylorErrCoeff m (j + (m + 2)) : ℝ)|
      ≤ |r| ^ j * (1 / (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_expTaylorErrCoeff_le m j) (pow_nonneg (abs_nonneg r) _)
    _ = |r| ^ j * (j.factorial : ℝ)⁻¹ := by rw [one_div]

/-- Nonnegativity of `expTaylorErrMajorant m r` when `0 ≤ r`. -/
theorem expTaylorErrMajorant_nonneg (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ expTaylorErrMajorant m r :=
  tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr _)

/-- Monotonicity of `expTaylorErrMajorant` on `[0, ∞)`. -/
theorem expTaylorErrMajorant_mono (m : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    expTaylorErrMajorant m r₁ ≤ expTaylorErrMajorant m r₂ :=
  (summable_expTaylorErrMajorant m r₁).tsum_le_tsum
    (fun _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ h _) (abs_nonneg _))
    (summable_expTaylorErrMajorant m r₂)

/-- Explicit upper bound `expTaylorErrMajorant m r ≤ r ^ (m + 2) * Real.exp r` for `r ≥ 0`. -/
theorem expTaylorErrMajorant_le_pow_mul_exp (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    expTaylorErrMajorant m r ≤ r ^ (m + 2) * Real.exp r := by
  have hdom : Summable fun j : ℕ ↦ r ^ (m + 2) * (r ^ j / (j.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial r).mul_left _
  calc expTaylorErrMajorant m r
      ≤ ∑' j : ℕ, r ^ (m + 2) * (r ^ j / (j.factorial : ℝ)) := by
        refine (summable_expTaylorErrMajorant m r).tsum_le_tsum (fun j ↦ ?_) hdom
        rw [pow_add, mul_comm (r ^ j) (r ^ (m + 2)), ← mul_assoc,
          mul_comm |(expTaylorErrCoeff m (j + (m + 2)) : ℝ)| (r ^ (m + 2)), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _)
        rw [div_eq_mul_inv, ← one_div, mul_comm (r ^ j)]
        exact mul_le_mul_of_nonneg_right (abs_expTaylorErrCoeff_le m j) (pow_nonneg hr j)
    _ = r ^ (m + 2) * ∑' j : ℕ, r ^ j / (j.factorial : ℝ) := tsum_mul_left
    _ = r ^ (m + 2) * Real.exp r := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Banach-algebra norm bound on $\exp(-x)\tilde{T}_m(x) - 1$ via `expTaylorErrMajorant` when
$p \ge 1$ and $p(p - 1) \le m + 2$. -/
theorem norm_exp_neg_mul_expTaylor_sub_one_le_majorant {A : Type*}
    [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    {m p : ℕ} (hp : 1 ≤ p) (hpm : p * (p - 1) ≤ m + 2) (x : A) :
    ‖NormedSpace.exp (-x) * expTaylor m x - 1‖ ≤ expTaylorErrMajorant m (alphaParam p x) := by
  have hhas := hasSum_exp_neg_mul_expTaylor_sub_one m x
  have hdom : Summable fun j : ℕ ↦
      |(expTaylorErrCoeff m (j + (m + 2)) : ℝ)| * alphaParam p x ^ (j + (m + 2)) :=
    summable_expTaylorErrMajorant m (alphaParam p x)
  have hterm (j : ℕ) :
      ‖expTaylorErrCoeff m (j + (m + 2)) • x ^ (j + (m + 2))‖ ≤
        |(expTaylorErrCoeff m (j + (m + 2)) : ℝ)| * alphaParam p x ^ (j + (m + 2)) := by
    rw [norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact norm_pow_le_alphaParam_pow hp (max_le (by omega) (hpm.trans (by omega))) x
  have hnsum : Summable fun j : ℕ ↦ ‖expTaylorErrCoeff m (j + (m + 2)) • x ^ (j + (m + 2))‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖NormedSpace.exp (-x) * expTaylor m x - 1‖
      = ‖∑' j : ℕ, expTaylorErrCoeff m (j + (m + 2)) • x ^ (j + (m + 2))‖ := by
        rw [hhas.tsum_eq]
    _ ≤ ∑' j : ℕ, ‖expTaylorErrCoeff m (j + (m + 2)) • x ^ (j + (m + 2))‖ :=
        norm_tsum_le_tsum_norm hnsum
    _ ≤ expTaylorErrMajorant m (alphaParam p x) :=
        hnsum.tsum_le_tsum hterm hdom

/-- If `expTaylorErrMajorant m (alphaParam p x) < 1` with $p \ge 1$ and $p(p - 1) \le m + 2$,
then `gelfandRadius (NormedSpace.exp (-x) * expTaylor m x - 1) < 1`. -/
theorem gelfandRadius_exp_neg_mul_expTaylor_sub_one_lt_one {A : Type*}
    [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    {m p : ℕ} (hp : 1 ≤ p) (hpm : p * (p - 1) ≤ m + 2) {x : A}
    (hmaj : expTaylorErrMajorant m (alphaParam p x) < 1) :
    gelfandRadius (NormedSpace.exp (-x) * expTaylor m x - 1) < 1 :=
  (gelfandRadius_le_norm _).trans_lt
    ((norm_exp_neg_mul_expTaylor_sub_one_le_majorant hp hpm x).trans_lt hmaj)

end ExpTaylorErrSeries

/-! ### Analytic Inversion on `gelfandRadius (y - 1) < 1` and Backward Error $h_{m+2}$ -/

section AnalyticInversion

/-- **Spectral-radius logarithm inversion**: in any real Banach algebra `A`, whenever
`gelfandRadius (y - 1) < 1`, the logarithm power series `NormedSpace.log y` converges and
satisfies `NormedSpace.exp (NormedSpace.log y) = y`. -/
theorem exp_log_of_gelfandRadius_sub_one_lt_one {A : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {y : A}
    (hy : gelfandRadius (y - 1) < 1) :
    NormedSpace.exp (NormedSpace.log y) = y := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let u : A := y - 1
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_between hy
  have hr_pos : 0 < r := (gelfandRadius_nonneg u).trans_lt hr_lo
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt u hr_lo
  let R : ℝ := (1 + r⁻¹) / 2
  have h1r : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr_hi
  have h1R : 1 < R := by dsimp [R]; linarith
  have hRr : R < r⁻¹ := by dsimp [R]; linarith
  have hR_pos : 0 < R := zero_lt_one.trans h1R
  let ρ : ℝ≥0 := ⟨R, hR_pos.le⟩
  let a : ℕ → A := fun n ↦ ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • u ^ n
  let p : FormalMultilinearSeries ℝ ℝ A :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)
  have ha_le (n : ℕ) : ‖a n‖ ≤ C * r ^ n := by
    have hc : |(-1 : ℝ) ^ (n + 1) / (n : ℝ)| ≤ 1 := by
      rcases n with _ | n
      · simp
      · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
    calc ‖a n‖ = |(-1 : ℝ) ^ (n + 1) / (n : ℝ)| * ‖u ^ n‖ := by
          dsimp only [a]; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (C * r ^ n) := mul_le_mul hc (hC n) (norm_nonneg _) zero_le_one
      _ = C * r ^ n := one_mul _
  have hrR_lt : r * R < 1 := by
    calc r * R < r * r⁻¹ := mul_lt_mul_of_pos_left hRr hr_pos
      _ = 1 := mul_inv_cancel₀ hr_pos.ne'
  have hrad : (ρ : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_summable_norm ?_
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (mul_nonneg hr_pos.le hR_pos.le) hrR_lt).mul_left C)
    rw [ContinuousMultilinearMap.norm_mkPiRing, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha_le n) (pow_nonneg hR_pos.le n)
  have hfps_p : HasFPowerSeriesOnBall p.sum p 0 ρ :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.coe_pos.mpr hR_pos) hrad)).mono
      (ENNReal.coe_pos.mpr hR_pos) hrad
  have hlog_eq : Set.EqOn p.sum (fun t : ℝ ↦ NormedSpace.log (1 + t • u))
      (Metric.eball (0 : ℝ) ρ) := by
    intro t _
    dsimp only
    rw [NormedSpace.log_eq_tsum ℝ]
    dsimp only
    rw [add_sub_cancel_left]
    change (∑' n : ℕ, p n fun _ ↦ t) = _
    refine tsum_congr fun n ↦ ?_
    dsimp only [p, a]
    rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
      smul_pow, smul_comm]
  have hfps_log : HasFPowerSeriesOnBall (fun t : ℝ ↦ NormedSpace.log (1 + t • u)) p 0 ρ :=
    hfps_p.congr hlog_eq
  have hF_an : AnalyticOnNhd ℝ (fun t : ℝ ↦ NormedSpace.log (1 + t • u))
      (Metric.ball (0 : ℝ) R) := by
    intro t ht
    change t ∈ Metric.ball (0 : ℝ) (ρ : ℝ) at ht
    rw [← Metric.eball_coe] at ht
    exact hfps_log.analyticAt_of_mem ht
  have hF_exp_an : AnalyticOnNhd ℝ
      (fun t : ℝ ↦ NormedSpace.exp (NormedSpace.log (1 + t • u)))
      (Metric.ball (0 : ℝ) R) := fun t ht ↦
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (hF_an t ht)
  have hγ_an : AnalyticOnNhd ℝ (fun t : ℝ ↦ (1 : A) + t • u) (Metric.ball (0 : ℝ) R) :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hev : (fun t : ℝ ↦ NormedSpace.exp (NormedSpace.log (1 + t • u))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ 1 + t • u := by
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ (1 : A) + t • u) (𝓝 (0 : ℝ)) (𝓝 (1 : A)) := by
      have hcont : Continuous fun t : ℝ ↦ (1 : A) + t • u :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using hcont.tendsto 0
    exact ht0.eventually (NormedSpace.eventually_exp_log A)
  have heq := hF_exp_an.eqOn_of_preconnected_of_eventuallyEq hγ_an
    (convex_ball (0 : ℝ) R).isPreconnected (Metric.mem_ball_self hR_pos) hev
  have h1 : (1 : ℝ) ∈ Metric.ball (0 : ℝ) R := by
    simpa [Metric.mem_ball, dist_zero_right] using h1R
  simpa [u] using heq h1

/-- Backward error perturbation $h_{m+2}(x) = \log(\exp(-x)\tilde{T}_m(x))$. -/
noncomputable def phiBackwardError {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [Algebra ℚ A] (x : A) (m : ℕ) : A :=
  NormedSpace.log (NormedSpace.exp (-x) * expTaylor m x)

/-- Definitional unfolding of `phiBackwardError`. -/
theorem phiBackwardError_def {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [Algebra ℚ A] (x : A) (m : ℕ) :
    phiBackwardError x m = NormedSpace.log (NormedSpace.exp (-x) * expTaylor m x) := by rfl

@[simp, grind =]
theorem phiBackwardError_zero {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [Algebra ℚ A] (m : ℕ) :
    phiBackwardError (0 : A) m = 0 := by
  simp [phiBackwardError_def]

/-- Commutation of `x` with `phiBackwardError x m` in any Hausdorff topological `ℚ`-algebra. -/
theorem commute_phiBackwardError_self {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] [Algebra ℚ A] (x : A) (m : ℕ) :
    Commute (phiBackwardError x m) x := by
  rw [phiBackwardError_def]
  exact (((Commute.refl x).neg_left.exp_left).mul_left (commute_expTaylor_self m x)).log_left

/-- **Equation `(2.9)` ($\tilde{T}_m(x) = \exp(x + h_{m+2}(x))$)** on $\Omega_m = \{x :
\mathrm{gelfandRadius}(\exp(-x)\tilde{T}_m(x) - 1) < 1\}$ in any real Banach algebra. -/
theorem exp_add_phiBackwardError {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A]
    [CompleteSpace A] {x : A} {m : ℕ}
    (hx : gelfandRadius (NormedSpace.exp (-x) * expTaylor m x - 1) < 1) :
    NormedSpace.exp (x + phiBackwardError x m) = expTaylor m x := by
  have hcomm : Commute x (phiBackwardError x m) := (commute_phiBackwardError_self x m).symm
  rw [NormedSpace.exp_add_of_commute hcomm, phiBackwardError_def,
    exp_log_of_gelfandRadius_sub_one_lt_one hx, ← mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel,
    NormedSpace.exp_zero, one_mul]

/-- Spectral-radius equivalence for complex matrices:
`spectralRadius ℂ M < 1` if and only if `gelfandRadius M < 1` (under any matrix norm). -/
theorem gelfandRadius_lt_one_iff_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    open scoped PaperLib.Matrix.Norms.L1Operator in
    gelfandRadius M < 1 ↔ spectralRadius ℂ M < 1 := by
  open scoped PaperLib.Matrix.Norms.L1Operator in
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  simp

/-- **Complex matrix Equation `(2.9)`** on the exact spectral-radius domain
$\Omega_m = \{X \in \mathbb{C}^{n \times n} : \rho(\exp(-X)\tilde{T}_m(X) - I) < 1\}$. -/
theorem matrix_exp_add_phiBackwardError_of_spectralRadius_lt_one {n : Type*} [Fintype n]
    [DecidableEq n] {X : Matrix n n ℂ} {m : ℕ}
    (hX : spectralRadius ℂ (NormedSpace.exp (-X) * expTaylor m X - 1) < 1) :
    NormedSpace.exp (X + phiBackwardError X m) = expTaylor m X := by
  open scoped PaperLib.Matrix.Norms.L1Operator in
  exact exp_add_phiBackwardError ((gelfandRadius_lt_one_iff_spectralRadius_lt_one _).mpr hX)

/-- Specialization of Equation `(2.9)` when `expTaylorErrMajorant m (alphaParam p x) < 1`. -/
theorem exp_add_phiBackwardError_of_majorant_lt_one {A : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A] {x : A} {m p : ℕ}
    (hp : 1 ≤ p) (hpm : p * (p - 1) ≤ m + 2)
    (hmaj : expTaylorErrMajorant m (alphaParam p x) < 1) :
    NormedSpace.exp (x + phiBackwardError x m) = expTaylor m x :=
  exp_add_phiBackwardError (gelfandRadius_exp_neg_mul_expTaylor_sub_one_lt_one hp hpm hmaj)

end AnalyticInversion

end PaperLib.NumericalAnalysis
