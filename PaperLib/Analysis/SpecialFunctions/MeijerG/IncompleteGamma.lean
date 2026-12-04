module

public import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGamma
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.ComplexOrder
public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import PaperLib.Analysis.SpecialFunctions.MeijerG

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.IncompleteGammaDeriv
import PaperLib.Analysis.SpecialFunctions.GammaRatio
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Meijer $G$-Function Representations of the Complex Incomplete Gamma Function

This module establishes the Meijer $G$-function integral representations of the complex upper
incomplete Gamma function `Complex.incompleteGamma` and its order derivative on the right
half-plane $\mathrm{Re}(z) > 0$, together with their real specializations and concrete evaluations:

- **Kernel identities and real specialization**: the contour-inversion identity
  $G^{2,0}_{1,2}(z \mid 1 ; 0, a) = -G^{1,1}_{1,2}(z \mid 1 ; a, 0)$ along $\mathrm{Re}(s) = c$
  ($c \ne 0$), and the parameter-permutation specialization
  `Real.meijerG 2 0 ![1] ![0, α] w = Real.upperIncompleteGamma α w`.
- **Complex Meijer $G$ representations**: analytic continuation from positive real variables via
  uniform Stirling sector decay on vertical strips and Cauchy derivative bounds gives
  $$\Gamma(a, z) = \Gamma(a) - G^{1,1}_{1,2}\left(z \,\middle|\,
  \begin{matrix} 1 \\ a, 0 \end{matrix}\right)
  \qquad (0 < c < \mathrm{Re}(a),\ \mathrm{Re}(z) > 0)$$
  and
  $$\Gamma(a, z) = G^{2,0}_{1,2}\left(z \,\middle|\,
  \begin{matrix} 1 \\ 0, a \end{matrix}\right)
  \qquad (c < 0,\ \mathrm{Re}(a) > 0,\ \mathrm{Re}(z) > 0).$$
- **Order-derivative representation**: Fubini--Mellin inversion and two-variable analytic
  continuation yield
  $$\frac{\partial}{\partial a}\Gamma(a, z) = \Gamma(a, z)\log z +
  G^{3,0}_{2,3}\left(z \,\middle|\, \begin{matrix} 1, 1 \\ 0, 0, a \end{matrix}\right)
  \qquad (c < 0,\ \mathrm{Re}(a) > 0,\ \mathrm{Re}(z) > 0).$$
- **Concrete evaluations**: exact values at $a = 1$, $z = 1$ recovering $1 - e^{-1}$, $e^{-1}$, and
  $E_1(1)$.

All results in this module are proved under standard Lean axioms with zero external axioms or
placeholders.

## Main declarations

* `Complex.meijerG_one_two_two_zero_eq_neg_one_one`: pointwise contour kernel identity relating
  `meijerG 1 2 2 0 ![1] ![0, a] c z` and `-meijerG 1 2 1 1 ![1] ![a, 0] c z`.
* `Real.meijerG_one_two_two_zero_eq_upperIncompleteGamma`: real specialization
  `Real.meijerG 2 0 ![1] ![0, α] w = Real.upperIncompleteGamma α w`.
* `Complex.meijerG_one_two_one_one_eq_gamma_sub_incompleteGamma`: complex representation
  $\Gamma(a, z) = \Gamma(a) - G^{1,1}_{1,2}(z \mid 1 ; a, 0)$ for `0 < c < a.re`, `0 < z.re`.
* `Complex.meijerG_one_two_two_zero_eq_incompleteGamma`: complex representation
  $\Gamma(a, z) = G^{2,0}_{1,2}(z \mid 1 ; 0, a)$ for `c < 0`, `0 < a.re`, `0 < z.re`.
* `Complex.deriv_incompleteGamma_left_eq_log_mul_add_meijerG`: order-derivative representation
  involving $G^{3,0}_{2,3}(z \mid 1, 1 ; 0, 0, a)$ for `c < 0`, `0 < a.re`, `0 < z.re`.
* `Complex.meijerG_one_two_one_one_one_one_half`, `Complex.meijerG_one_two_two_zero_one_one`,
  `Complex.meijerG_two_three_three_zero_one_one`: concrete evaluations at $a = 1$, $z = 1$.
-/

public section

noncomputable section

open Real Filter MeasureTheory Set
open scoped Topology Interval

namespace Complex

/-! ### Kernel identities and unified parametric contour integral -/

private lemma mellinBarnesKernel_one_two_two_zero (a s : ℂ) :
    mellinBarnesKernel 1 2 2 0 (fun i ↦ ((![1] : Fin 1 → ℂ) i, 1))
      (fun j ↦ ((![0, a] : Fin 2 → ℂ) j, 1)) s =
      Gamma (-s) * Gamma (a - s) / Gamma (1 - s) := by
  rw [mellinBarnesKernel_def,
    show Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < 2) = {0, 1} by ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 1 ↦ (i : ℕ) < 0) = ∅ by ext i; fin_cases i; simp,
    show Finset.univ.filter (fun j : Fin 2 ↦ 2 ≤ (j : ℕ)) = ∅ by ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ (i : ℕ)) = {0} by ext i; fin_cases i; simp]
  simp

private lemma mellinBarnesKernel_two_three_three_zero (a s : ℂ) :
    mellinBarnesKernel 2 3 3 0 (fun i ↦ ((![1, 1] : Fin 2 → ℂ) i, 1))
      (fun j ↦ ((![0, 0, a] : Fin 3 → ℂ) j, 1)) s =
      Gamma (-s) * Gamma (-s) * Gamma (a - s) / (Gamma (1 - s) * Gamma (1 - s)) := by
  rw [mellinBarnesKernel_def,
    show Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 3) = {0, 1, 2} by
      ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 0) = ∅ by ext i; fin_cases i <;> simp,
    show Finset.univ.filter (fun j : Fin 3 ↦ 3 ≤ (j : ℕ)) = ∅ by ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 2 ↦ 0 ≤ (i : ℕ)) = {0, 1} by
      ext i; fin_cases i <;> simp]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_empty, Finset.prod_empty, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp [mul_assoc]

private lemma vertical_ne_neg_nat {c t : ℝ} (ht : t ≠ 0) :
    ∀ n : ℕ, (c : ℂ) + t * I ≠ -(n : ℂ) := fun _ h ↦ ht (by simpa using congrArg im h)

private lemma vertical_neg_ne_neg_nat {c t : ℝ} (ht : t ≠ 0) :
    ∀ n : ℕ, -((c : ℂ) + t * I) ≠ -(n : ℂ) := fun _ h ↦
  ht (neg_eq_zero.1 (by simpa using congrArg im h))

private lemma mellinBarnesKernel_one_two_one_one_vertical (a : ℂ) {c t : ℝ} (ht : t ≠ 0) :
    mellinBarnesKernel 1 2 1 1 (fun i ↦ ((![1] : Fin 1 → ℂ) i, 1))
      (fun j ↦ ((![a, 0] : Fin 2 → ℂ) j, 1)) ((c : ℂ) + t * I) =
      Gamma (a - ((c : ℂ) + t * I)) / ((c : ℂ) + t * I) := by
  set s : ℂ := (c : ℂ) + t * I
  have hs0 : s ≠ 0 := by simpa using vertical_ne_neg_nat ht 0
  have hGs : Gamma s ≠ 0 := Gamma_ne_zero (vertical_ne_neg_nat ht)
  have hG1 : Gamma (1 + s) = s * Gamma s := by rw [add_comm]; exact Gamma_add_one s hs0
  simp only [mellinBarnesKernel_one_two_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    ofReal_one, one_mul, sub_self, zero_add, sub_zero]
  rw [hG1]
  field_simp [hs0, hGs]

private lemma mellinBarnesKernel_one_two_two_zero_vertical (a : ℂ) {c t : ℝ} (ht : t ≠ 0) :
    mellinBarnesKernel 1 2 2 0 (fun i ↦ ((![1] : Fin 1 → ℂ) i, 1))
      (fun j ↦ ((![0, a] : Fin 2 → ℂ) j, 1)) ((c : ℂ) + t * I) =
      -(Gamma (a - ((c : ℂ) + t * I)) / ((c : ℂ) + t * I)) := by
  set s : ℂ := (c : ℂ) + t * I
  have hs0 : s ≠ 0 := by simpa using vertical_ne_neg_nat ht 0
  have hns0 : -s ≠ 0 := neg_ne_zero.2 hs0
  have hGns : Gamma (-s) ≠ 0 := Gamma_ne_zero (vertical_neg_ne_neg_nat ht)
  have hG1 : Gamma (1 - s) = (-s) * Gamma (-s) := by
    rw [sub_eq_add_neg, add_comm]; exact Gamma_add_one (-s) hns0
  rw [mellinBarnesKernel_one_two_two_zero, hG1]
  field_simp [hs0, hGns]

private lemma mellinBarnesKernel_two_three_three_zero_vertical (a : ℂ) {c t : ℝ} (ht : t ≠ 0) :
    mellinBarnesKernel 2 3 3 0 (fun i ↦ ((![1, 1] : Fin 2 → ℂ) i, 1))
      (fun j ↦ ((![0, 0, a] : Fin 3 → ℂ) j, 1)) ((c : ℂ) + t * I) =
      Gamma (a - ((c : ℂ) + t * I)) / ((c : ℂ) + t * I) ^ 2 := by
  set s : ℂ := (c : ℂ) + t * I
  have hs0 : s ≠ 0 := by simpa using vertical_ne_neg_nat ht 0
  have hns0 : -s ≠ 0 := neg_ne_zero.2 hs0
  have hGns : Gamma (-s) ≠ 0 := Gamma_ne_zero (vertical_neg_ne_neg_nat ht)
  have hG1 : Gamma (1 - s) = (-s) * Gamma (-s) := by
    rw [sub_eq_add_neg, add_comm]; exact Gamma_add_one (-s) hns0
  rw [mellinBarnesKernel_two_three_three_zero, hG1]
  field_simp [hs0, hGns]

private def gParam (k : ℕ) (a : ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (Gamma (a - ((c : ℂ) + t * I)) / ((c : ℂ) + t * I) ^ k) * z ^ ((c : ℂ) + t * I)

private lemma ae_ne_zero_real : ∀ᵐ t : ℝ ∂volume, t ≠ 0 :=
  ae_iff.2 (by simp : volume {t : ℝ | ¬ t ≠ 0} = 0)

private lemma meijerG_one_two_one_one_eq_gParam (a z : ℂ) (c : ℝ) :
    meijerG 1 2 1 1 ![1] ![a, 0] c z = (2 * (π : ℂ))⁻¹ * gParam 1 a c z := by
  rw [meijerG_eq_integral, gParam]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with t ht
  rw [mellinBarnesKernel_one_two_one_one_vertical a ht, pow_one]

private lemma meijerG_one_two_two_zero_eq_neg_gParam (a z : ℂ) (c : ℝ) :
    meijerG 1 2 2 0 ![1] ![0, a] c z = -(2 * (π : ℂ))⁻¹ * gParam 1 a c z := by
  rw [meijerG_eq_integral, gParam, neg_mul, ← mul_neg, ← integral_neg]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with t ht
  rw [mellinBarnesKernel_one_two_two_zero_vertical a ht, pow_one, neg_mul]

private lemma meijerG_two_three_three_zero_eq_gParam (a z : ℂ) (c : ℝ) :
    meijerG 2 3 3 0 ![1, 1] ![0, 0, a] c z = (2 * (π : ℂ))⁻¹ * gParam 2 a c z := by
  rw [meijerG_eq_integral, gParam]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with t ht
  rw [mellinBarnesKernel_two_three_three_zero_vertical a ht]

/-- Pointwise Mellin--Barnes kernel inversion relating $G^{2,0}_{1,2}(z \mid 1 ; 0, a)$ and
$-G^{1,1}_{1,2}(z \mid 1 ; a, 0)$ along any nonzero vertical contour $\mathrm{Re}(s) = c$. -/
theorem meijerG_one_two_two_zero_eq_neg_one_one (a z : ℂ) {c : ℝ} (_hc : c ≠ 0) :
    meijerG 1 2 2 0 ![1] ![0, a] c z = -meijerG 1 2 1 1 ![1] ![a, 0] c z := by
  rw [meijerG_one_two_two_zero_eq_neg_gParam, meijerG_one_two_one_one_eq_gParam]; ring

/-! ### Uniform Stirling and Cauchy derivative bounds on vertical strips -/

private lemma abs_re_sub_le_norm (u w : ℂ) : |u.re - w.re| ≤ ‖u - w‖ := by
  simpa [sub_re] using abs_re_le_norm (u - w)

private lemma abs_im_sub_le_norm (u w : ℂ) : |u.im - w.im| ≤ ‖u - w‖ := by
  simpa [sub_im] using abs_im_le_norm (u - w)

private lemma exp_neg_mul_abs_sub_le {α b B t : ℝ} (hα : 0 ≤ α) (hb : |b| ≤ B) :
    Real.exp (-α * |b - t|) ≤ Real.exp (α * B) * Real.exp (-α * |t|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have htri : |t| ≤ |b| + |b - t| := by
    calc |t| = |b - (b - t)| := by ring_nf
      _ ≤ |b| + |b - t| := abs_sub _ _
  nlinarith

private lemma integrable_one_add_abs_mul_exp_neg_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ (1 + |t|) * Real.exp (-(η * |t|))) := by
  have hη2 : 0 < η / 2 := half_pos hη
  let m : ℝ := min 1 ((η / 2) ^ 2 / 2)
  have hm : 0 < m := lt_min zero_lt_one (by positivity)
  have hcont : Continuous fun t : ℝ ↦ (1 + |t|) * Real.exp (-(η * |t|)) :=
    (continuous_const.add continuous_abs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg)
  refine (integrable_inv_one_add_sq.const_mul ((1 + 2 / η) * m⁻¹)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have ht0 : 0 ≤ (1 + |t|) * Real.exp (-(η * |t|)) := by positivity
  rw [Real.norm_of_nonneg ht0]
  have hu : 0 ≤ (η / 2) * |t| := by positivity
  have hexp1 : 1 + (η / 2) * |t| ≤ Real.exp ((η / 2) * |t|) := by
    linarith [Real.add_one_le_exp ((η / 2) * |t|)]
  have hlin : 1 + |t| ≤ (1 + 2 / η) * Real.exp ((η / 2) * |t|) := by
    have h1 : (1 : ℝ) ≤ Real.exp ((η / 2) * |t|) := Real.one_le_exp hu
    have h2 : |t| ≤ (2 / η) * Real.exp ((η / 2) * |t|) := by
      have hmul : (η / 2) * |t| ≤ Real.exp ((η / 2) * |t|) := by linarith
      calc |t| = (2 / η) * ((η / 2) * |t|) := by field_simp [hη.ne']
        _ ≤ (2 / η) * Real.exp ((η / 2) * |t|) := by gcongr
    linarith
  have hexp_split : Real.exp ((η / 2) * |t|) * Real.exp (-(η * |t|)) =
      Real.exp (-((η / 2) * |t|)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsum := Real.sum_le_exp_of_nonneg hu 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hquad : m * (1 + t ^ 2) ≤ Real.exp ((η / 2) * |t|) := by
    calc m * (1 + t ^ 2) = m + m * |t| ^ 2 := by rw [sq_abs]; ring
      _ ≤ 1 + ((η / 2) ^ 2 / 2) * |t| ^ 2 := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
      _ = 1 + ((η / 2) * |t|) ^ 2 / 2 := by ring
      _ ≤ 1 + (η / 2) * |t| + ((η / 2) * |t|) ^ 2 / 2 := by linarith
      _ ≤ Real.exp ((η / 2) * |t|) := hsum
  have hinv_exp : Real.exp (-((η / 2) * |t|)) ≤ m⁻¹ * (1 + t ^ 2)⁻¹ := by
    rw [Real.exp_neg]
    calc (Real.exp ((η / 2) * |t|))⁻¹ ≤ (m * (1 + t ^ 2))⁻¹ :=
        inv_anti₀ (by positivity) hquad
      _ = m⁻¹ * (1 + t ^ 2)⁻¹ := mul_inv _ _
  calc (1 + |t|) * Real.exp (-(η * |t|))
      ≤ ((1 + 2 / η) * Real.exp ((η / 2) * |t|)) * Real.exp (-(η * |t|)) := by gcongr
    _ = (1 + 2 / η) * Real.exp (-((η / 2) * |t|)) := by rw [mul_assoc, hexp_split]
    _ ≤ (1 + 2 / η) * (m⁻¹ * (1 + t ^ 2)⁻¹) := by gcongr
    _ = (1 + 2 / η) * m⁻¹ * (1 + t ^ 2)⁻¹ := by ring

private lemma norm_Gamma_strip_le {σ₀ σ₁ δ : ℝ} (hσ₀ : 0 < σ₀) (_hσ : σ₀ ≤ σ₁)
    (hδ : 0 < δ) (hδπ : δ < π / 2) :
    ∃ C > 0, ∀ w : ℂ, σ₀ ≤ w.re → w.re ≤ σ₁ →
      ‖Gamma w‖ ≤ C * Real.exp (-(π / 2 - δ) * |w.im|) := by
  let M : ℝ := max |σ₀ - 1 / 2| |σ₁ - 1 / 2|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  let η : ℝ := δ / (M + 1)
  have hη : 0 < η := div_pos hδ (by linarith)
  let K : ℝ :=
    M * (|Real.log σ₀| + |Real.log η| + η * σ₁) + (π / 2) * σ₁ - σ₀ + Real.log (2 * π) / 2 +
      2 / σ₀
  refine ⟨Real.exp K, Real.exp_pos K, fun w hw0 hw1 ↦ ?_⟩
  have hw_re : 0 < w.re := by linarith
  have hw0_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0_ne
  have hw_norm_re : σ₀ ≤ ‖w‖ := hw0.trans (le_trans (le_abs_self w.re) (abs_re_le_norm w))
  have hw_arg_lt : |w.arg| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hw_re)
  have hSt := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := w) (δ := π / 2) Real.pi_div_two_pos
    (by linarith [Real.pi_pos]) (by linarith) hw0_ne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hSt
  have hSt_le :
      Real.log ‖Gamma w‖ ≤
        (w.re - 1 / 2) * Real.log ‖w‖ - w.im * w.arg - w.re + Real.log (2 * π) / 2 + 2 / σ₀ := by
    have h1 := (abs_le.1 hSt).2
    have h2 : 2 / ‖w‖ ≤ 2 / σ₀ := div_le_div_of_nonneg_left (by norm_num) hσ₀ hw_norm_re
    linarith
  have hre_M : |w.re - 1 / 2| ≤ M := abs_le.2
    ⟨by linarith [le_max_left |σ₀ - 1 / 2| |σ₁ - 1 / 2|, neg_abs_le (σ₀ - 1 / 2)],
     by linarith [le_max_right |σ₀ - 1 / 2| |σ₁ - 1 / 2|, le_abs_self (σ₁ - 1 / 2)]⟩
  have hlog_bound : |Real.log ‖w‖| ≤ |Real.log σ₀| + |Real.log η| + η * ‖w‖ := by
    rcases le_or_gt ‖w‖ 1 with hle1 | hgt1
    · have hlog_np : Real.log ‖w‖ ≤ 0 := Real.log_nonpos hwnorm_pos.le hle1
      have hlog_ge : Real.log σ₀ ≤ Real.log ‖w‖ := Real.log_le_log hσ₀ hw_norm_re
      rw [abs_of_nonpos hlog_np]
      have h1 : -Real.log ‖w‖ ≤ |Real.log σ₀| := by linarith [neg_abs_le (Real.log σ₀)]
      linarith [abs_nonneg (Real.log η), mul_nonneg hη.le hwnorm_pos.le]
    · have hlog_pos : 0 ≤ Real.log ‖w‖ := (Real.log_pos hgt1).le
      rw [abs_of_nonneg hlog_pos]
      have h1 : Real.log ‖w‖ = Real.log (η * ‖w‖) - Real.log η := by
        rw [Real.log_mul hη.ne' hwnorm_pos.ne']; ring
      have h2 : Real.log (η * ‖w‖) ≤ η * ‖w‖ - 1 :=
        Real.log_le_sub_one_of_pos (mul_pos hη hwnorm_pos)
      have h3 : -Real.log η ≤ |Real.log η| := neg_le_abs _
      linarith [abs_nonneg (Real.log σ₀)]
  have hnorm_le : ‖w‖ ≤ σ₁ + |w.im| :=
    (norm_le_abs_re_add_abs_im w).trans (by rw [abs_of_pos hw_re]; linarith)
  have hlog_bound' : |Real.log ‖w‖| ≤ |Real.log σ₀| + |Real.log η| + η * (σ₁ + |w.im|) :=
    hlog_bound.trans (by gcongr)
  have hMη : M * η ≤ δ := by
    dsimp only [η]
    rw [← mul_div_assoc, mul_comm M δ, mul_div_assoc]
    exact mul_le_of_le_one_right hδ.le ((div_le_one (by linarith)).2 (by linarith))
  have hterm1 : (w.re - 1 / 2) * Real.log ‖w‖ ≤
      M * (|Real.log σ₀| + |Real.log η| + η * σ₁) + δ * |w.im| := by
    calc (w.re - 1 / 2) * Real.log ‖w‖
        ≤ |w.re - 1 / 2| * |Real.log ‖w‖| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ M * (|Real.log σ₀| + |Real.log η| + η * (σ₁ + |w.im|)) := by gcongr
      _ = M * (|Real.log σ₀| + |Real.log η| + η * σ₁) + (M * η) * |w.im| := by ring
      _ ≤ M * (|Real.log σ₀| + |Real.log η| + η * σ₁) + δ * |w.im| := by gcongr
  have him_arg_nn : 0 ≤ w.im * w.arg := by
    rw [arg_of_re_nonneg hw_re.le]
    rcases le_or_gt 0 w.im with him | him
    · exact mul_nonneg him (Real.arcsin_nonneg.2 (div_nonneg him hwnorm_pos.le))
    · exact mul_nonneg_of_nonpos_of_nonpos him.le
        (Real.arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg him.le hwnorm_pos.le))
  have him_arg_eq : w.im * w.arg = |w.im| * |w.arg| := by
    rw [← abs_mul, abs_of_nonneg him_arg_nn]
  have hθ_nn : 0 ≤ π / 2 - |w.arg| := by linarith
  have hθ_le : π / 2 - |w.arg| ≤ π / 2 := by linarith [abs_nonneg w.arg]
  have hjordan : 2 / π * (π / 2 - |w.arg|) ≤ w.re / ‖w‖ := by
    have hsin := Real.mul_le_sin hθ_nn hθ_le
    rwa [Real.sin_pi_div_two_sub, Real.cos_abs, cos_arg hw0_ne] at hsin
  have him_gap : |w.im| * (π / 2 - |w.arg|) ≤ (π / 2) * σ₁ := by
    have h1 : |w.im| * (2 / π * (π / 2 - |w.arg|)) ≤ |w.im| * (w.re / ‖w‖) :=
      mul_le_mul_of_nonneg_left hjordan (abs_nonneg _)
    have h2 : |w.im| * (w.re / ‖w‖) ≤ ‖w‖ * (σ₁ / ‖w‖) := by
      gcongr; exact abs_im_le_norm w
    have h3 : ‖w‖ * (σ₁ / ‖w‖) = σ₁ := mul_div_cancel₀ σ₁ hwnorm_pos.ne'
    have h4 : (2 / π) * (|w.im| * (π / 2 - |w.arg|)) ≤ σ₁ := by linarith
    calc |w.im| * (π / 2 - |w.arg|) = (π / 2) * ((2 / π) * (|w.im| * (π / 2 - |w.arg|))) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (π / 2) * σ₁ := by gcongr
  have hterm2 : -w.im * w.arg ≤ -(π / 2) * |w.im| + (π / 2) * σ₁ := by
    have hrew : -w.im * w.arg = -(π / 2) * |w.im| + |w.im| * (π / 2 - |w.arg|) := by
      rw [neg_mul, him_arg_eq]; ring
    linarith
  have hlog_fin : Real.log ‖Gamma w‖ ≤ K - (π / 2 - δ) * |w.im| := by
    dsimp only [K]
    linarith
  have hG_pos : 0 < ‖Gamma w‖ := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos hw_re)
  calc ‖Gamma w‖ = Real.exp (Real.log ‖Gamma w‖) := (Real.exp_log hG_pos).symm
    _ ≤ Real.exp (K - (π / 2 - δ) * |w.im|) := Real.exp_le_exp.2 hlog_fin
    _ = Real.exp K * Real.exp (-(π / 2 - δ) * |w.im|) := by
      rw [sub_eq_add_neg, Real.exp_add, neg_mul]

private lemma norm_deriv_Gamma_strip_le {σ₀ σ₁ δ : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ₁)
    (hδ : 0 < δ) (hδπ : δ < π / 2) :
    ∃ C > 0, ∀ w : ℂ, σ₀ ≤ w.re → w.re ≤ σ₁ →
      ‖deriv Gamma w‖ ≤ C * Real.exp (-(π / 2 - δ) * |w.im|) := by
  let r : ℝ := σ₀ / 2
  have hr : 0 < r := half_pos hσ₀
  obtain ⟨C₀, hC₀, hΓ⟩ :=
    norm_Gamma_strip_le (σ₀ := σ₀ / 2) (σ₁ := σ₁ + σ₀ / 2) hr (by linarith) hδ hδπ
  let C : ℝ := r⁻¹ * C₀ * Real.exp ((π / 2 - δ) * r)
  refine ⟨C, by positivity, fun w hw0 hw1 ↦ ?_⟩
  have hdiff : DifferentiableOn ℂ Gamma (Metric.closedBall w r) := by
    intro u hu
    have hdist : ‖u - w‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hu
    have hre_diff : |u.re - w.re| ≤ r := (abs_re_sub_le_norm u w).trans hdist
    have hu_re : 0 < u.re := by dsimp only [r] at hre_diff; linarith [(abs_le.1 hre_diff).1]
    exact (differentiableAt_Gamma u fun m hm ↦ by
      have hmre := congrArg re hm; simp at hmre
      linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  have hcirc := DifferentiableOn.deriv_eq_smul_circleIntegral hr hdiff
  have hsphere_bound : ∀ u ∈ Metric.sphere w r,
      ‖(1 / (u - w) ^ 2) • Gamma u‖ ≤
        (r ^ 2)⁻¹ * C₀ * Real.exp ((π / 2 - δ) * r) * Real.exp (-(π / 2 - δ) * |w.im|) := by
    intro u hu
    have hu_norm : ‖u - w‖ = r := by simpa [dist_eq_norm] using Metric.mem_sphere.1 hu
    have hre_diff : |u.re - w.re| ≤ r := (abs_re_sub_le_norm u w).trans hu_norm.le
    have him_diff : |u.im - w.im| ≤ r := (abs_im_sub_le_norm u w).trans hu_norm.le
    have hu_re0 : σ₀ / 2 ≤ u.re := by dsimp only [r] at hre_diff; linarith [(abs_le.1 hre_diff).1]
    have hu_re1 : u.re ≤ σ₁ + σ₀ / 2 := by
      dsimp only [r] at hre_diff; linarith [(abs_le.1 hre_diff).2]
    have him_le : |w.im| - r ≤ |u.im| := by
      have htri : |w.im| ≤ |u.im| + |u.im - w.im| := by
        calc |w.im| = |u.im - (u.im - w.im)| := by ring_nf
          _ ≤ |u.im| + |u.im - w.im| := abs_sub _ _
      linarith
    have hexp_le : Real.exp (-(π / 2 - δ) * |u.im|) ≤
        Real.exp ((π / 2 - δ) * r) * Real.exp (-(π / 2 - δ) * |w.im|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hpos : 0 ≤ π / 2 - δ := by linarith
      nlinarith
    have hnorm_G := hΓ u hu_re0 hu_re1
    rw [smul_eq_mul, norm_mul, one_div, norm_inv, norm_pow, hu_norm]
    calc (r ^ 2)⁻¹ * ‖Gamma u‖
        ≤ (r ^ 2)⁻¹ * (C₀ * Real.exp (-(π / 2 - δ) * |u.im|)) := by gcongr
      _ ≤ (r ^ 2)⁻¹ * (C₀ * (Real.exp ((π / 2 - δ) * r) * Real.exp (-(π / 2 - δ) * |w.im|))) := by
          gcongr
      _ = (r ^ 2)⁻¹ * C₀ * Real.exp ((π / 2 - δ) * r) * Real.exp (-(π / 2 - δ) * |w.im|) := by
          ring
  have hnorm_circ := circleIntegral.norm_integral_le_of_norm_le_const hr.le hsphere_bound
  rw [hcirc, norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one] at hnorm_circ
  have hpi : 0 < 2 * π := by positivity
  calc ‖deriv Gamma w‖
      = (2 * π)⁻¹ * (2 * π * ‖deriv Gamma w‖) := by field_simp [hpi.ne']
    _ ≤ (2 * π)⁻¹ * (2 * π * r *
        ((r ^ 2)⁻¹ * C₀ * Real.exp ((π / 2 - δ) * r) * Real.exp (-(π / 2 - δ) * |w.im|))) := by
        gcongr
    _ = C * Real.exp (-(π / 2 - δ) * |w.im|) := by
        dsimp only [C]
        rw [sq]
        field_simp [hpi.ne', hr.ne']

private lemma cpow_ball_bounds {z₀ : ℂ} (hz₀ : 0 < z₀.re) (c : ℝ) :
    ∃ (r R η M M' : ℝ), 0 < r ∧ r ≤ R ∧ 0 < η ∧ η < π / 2 ∧ 0 < M ∧ 0 < M' ∧
      ∀ z ∈ Metric.ball z₀ r,
        0 < z.re ∧ z ∈ slitPlane ∧ z ≠ 0 ∧ r ≤ ‖z‖ ∧ ‖z‖ ≤ R ∧ |z.arg| ≤ π / 2 - η ∧
          (∀ t : ℝ, ‖z ^ ((c : ℂ) + t * I)‖ ≤ M * Real.exp ((π / 2 - η) * |t|)) ∧
          (∀ t : ℝ, ‖z ^ ((c : ℂ) + t * I - 1)‖ ≤ M' * Real.exp ((π / 2 - η) * |t|)) := by
  let r : ℝ := z₀.re / 2
  let R : ℝ := ‖z₀‖ + r
  have hr : 0 < r := half_pos hz₀
  have hR : r ≤ R := by
    have hz0_norm : r ≤ ‖z₀‖ := by
      have h := le_trans (le_abs_self z₀.re) (abs_re_le_norm z₀)
      dsimp only [r]
      linarith
    dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  let η : ℝ := r / R
  have hη : 0 < η := div_pos hr hR_pos
  have hη_le1 : η ≤ 1 := (div_le_one hR_pos).2 hR
  have hη_pi : η < π / 2 := lt_of_le_of_lt hη_le1 (by linarith [Real.pi_gt_three])
  let M : ℝ := max (r ^ c) (R ^ c)
  let M' : ℝ := max (r ^ (c - 1)) (R ^ (c - 1))
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hr c) (le_max_left _ _)
  have hM' : 0 < M' := lt_of_lt_of_le (Real.rpow_pos_of_pos hr (c - 1)) (le_max_left _ _)
  refine ⟨r, R, η, M, M', hr, hR, hη, hη_pi, hM, hM', fun z hz ↦ ?_⟩
  have hdist : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.1 hz
  have hre_diff : |z.re - z₀.re| ≤ r := (abs_re_sub_le_norm z z₀).trans hdist.le
  have hz_re : r ≤ z.re := by dsimp only [r] at hre_diff ⊢; linarith [(abs_le.1 hre_diff).1]
  have hz_re_pos : 0 < z.re := lt_of_lt_of_le hr hz_re
  have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hz_re_pos)
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz_slit
  have hz_norm_lo : r ≤ ‖z‖ := hz_re.trans (le_trans (le_abs_self z.re) (abs_re_le_norm z))
  have hz_norm_hi : ‖z‖ ≤ R := by
    calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
      _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + r := by gcongr
  have hz_arg_lt : |z.arg| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hz_re_pos)
  have hz_arg : |z.arg| ≤ π / 2 - η := by
    have hθ_nn : 0 ≤ π / 2 - |z.arg| := by linarith
    have hsin_le := Real.sin_le hθ_nn
    rw [Real.sin_pi_div_two_sub, Real.cos_abs, cos_arg hz0] at hsin_le
    have hfrac : η ≤ z.re / ‖z‖ :=
      div_le_div₀ hz_re_pos.le hz_re (lt_of_lt_of_le hr hz_norm_lo) hz_norm_hi
    linarith
  have hrpow_bound : ∀ d : ℝ, ‖z‖ ^ d ≤ max (r ^ d) (R ^ d) := fun d ↦ by
    rcases le_total 0 d with hd | hd
    · exact (Real.rpow_le_rpow (hr.le.trans hz_norm_lo) hz_norm_hi hd).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hr hz_norm_lo hd).trans (le_max_left _ _)
  have hexp_bound : ∀ t : ℝ, Real.exp (-z.arg * t) ≤ Real.exp ((π / 2 - η) * |t|) := fun t ↦ by
    refine Real.exp_le_exp.2 ?_
    calc -z.arg * t ≤ |-z.arg * t| := le_abs_self _
      _ = |z.arg| * |t| := by rw [abs_mul, abs_neg]
      _ ≤ (π / 2 - η) * |t| := mul_le_mul_of_nonneg_right hz_arg (abs_nonneg _)
  refine ⟨hz_re_pos, hz_slit, hz0, hz_norm_lo, hz_norm_hi, hz_arg, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [norm_cpow_of_ne_zero hz0, div_eq_mul_inv, ← Real.exp_neg]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, ofReal_im, mul_im, zero_add]
    rw [show -(z.arg * t) = -z.arg * t by ring]
    exact mul_le_mul (hrpow_bound c) (hexp_bound t) (Real.exp_pos _).le (le_max_of_le_left
      (Real.rpow_pos_of_pos hr c).le)
  · rw [norm_cpow_of_ne_zero hz0, div_eq_mul_inv, ← Real.exp_neg]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, one_re, sub_im, add_im, mul_im, zero_add, one_im, sub_zero]
    rw [show -(z.arg * t) = -z.arg * t by ring]
    exact mul_le_mul (hrpow_bound (c - 1)) (hexp_bound t) (Real.exp_pos _).le
      (le_max_of_le_left (Real.rpow_pos_of_pos hr (c - 1)).le)

private lemma continuous_Gamma_sub_vertical {a : ℂ} {c : ℝ} (hca : c < a.re) :
    Continuous fun t : ℝ ↦ Gamma (a - ((c : ℂ) + t * I)) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  refine (differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hre := congrArg re hm
  simp at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma continuous_gParam_integrand (k : ℕ) {a z : ℂ} {c : ℝ}
    (hc : c ≠ 0) (hca : c < a.re) (hz : 0 < z.re) :
    Continuous fun t : ℝ ↦
      (Gamma (a - ((c : ℂ) + t * I)) / ((c : ℂ) + t * I) ^ k) * z ^ ((c : ℂ) + t * I) := by
  have hs_ne : ∀ t : ℝ, ((c : ℂ) + t * I) ^ k ≠ 0 := fun t ↦ pow_ne_zero k fun h ↦
    hc (by simpa using congrArg re h)
  have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hz)
  refine ((continuous_Gamma_sub_vertical hca).div (by fun_prop) hs_ne).mul ?_
  exact continuous_iff_continuousAt.2 fun t ↦
    (continuousAt_const_cpow (slitPlane_ne_zero hz_slit)).comp (by fun_prop)

private lemma inv_pow_vertical_le (k : ℕ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ‖((c : ℂ) + t * I) ^ k‖⁻¹ ≤ (|c|⁻¹) ^ k := by
  have hnorm_ge : |c| ≤ ‖(c : ℂ) + t * I‖ := by
    simpa using abs_re_le_norm ((c : ℂ) + t * I)
  have hc_pos : 0 < |c| := abs_pos.2 hc
  rw [norm_pow, ← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (inv_anti₀ hc_pos hnorm_ge) k

private lemma integrable_gParam (k : ℕ) {a z : ℂ} {c : ℝ}
    (hc : c ≠ 0) (hca : c < a.re) (hz : 0 < z.re) :
    Integrable fun t : ℝ ↦
      (Gamma (a - ((c : ℂ) + t * I)) / ((c : ℂ) + t * I) ^ k) * z ^ ((c : ℂ) + t * I) := by
  obtain ⟨r, R, η, M, _, hr, _, hη, hη_pi, hM, _, hball⟩ := cpow_ball_bounds hz c
  obtain ⟨_, _, _, _, _, _, hcpow, _⟩ := hball z (Metric.mem_ball_self hr)
  obtain ⟨CΓ, hCΓ, hΓ⟩ := norm_Gamma_strip_le (σ₀ := a.re - c) (σ₁ := a.re - c)
    (by linarith) le_rfl (half_pos hη) (by linarith)
  let C1 : ℝ := CΓ * Real.exp ((π / 2 - η / 2) * |a.im|)
  refine ((integrable_one_add_abs_mul_exp_neg_abs (half_pos hη)).const_mul
    (C1 * (|c|⁻¹) ^ k * M)).mono'
    (continuous_gParam_integrand k hc hca hz).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have hΓt : ‖Gamma (a - ((c : ℂ) + t * I))‖ ≤
      C1 * Real.exp (-(π / 2 - η / 2) * |t|) := by
    have h := hΓ (a - ((c : ℂ) + t * I)) (by simp) (by simp)
    have him : (a - ((c : ℂ) + t * I)).im = a.im - t := by simp
    rw [him] at h
    have hexp := exp_neg_mul_abs_sub_le (α := π / 2 - η / 2) (b := a.im) (B := |a.im|) (t := t)
      (by linarith) le_rfl
    calc ‖Gamma (a - ((c : ℂ) + t * I))‖
        ≤ CΓ * Real.exp (-(π / 2 - η / 2) * |a.im - t|) := h
      _ ≤ CΓ * (Real.exp ((π / 2 - η / 2) * |a.im|) * Real.exp (-(π / 2 - η / 2) * |t|)) := by
          gcongr
      _ = C1 * Real.exp (-(π / 2 - η / 2) * |t|) := by dsimp only [C1]; ring
  have hexp : Real.exp (-(π / 2 - η / 2) * |t|) * Real.exp ((π / 2 - η) * |t|) =
      Real.exp (-((η / 2) * |t|)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hC1 : 0 ≤ C1 := by positivity
  rw [norm_mul, norm_div]
  calc ‖Gamma (a - ((c : ℂ) + t * I))‖ / ‖((c : ℂ) + t * I) ^ k‖ * ‖z ^ ((c : ℂ) + t * I)‖
      = ‖Gamma (a - ((c : ℂ) + t * I))‖ * ‖((c : ℂ) + t * I) ^ k‖⁻¹ *
          ‖z ^ ((c : ℂ) + t * I)‖ := by rw [div_eq_mul_inv]
    _ ≤ (C1 * Real.exp (-(π / 2 - η / 2) * |t|)) * (|c|⁻¹) ^ k *
          (M * Real.exp ((π / 2 - η) * |t|)) := by
        gcongr
        · exact inv_pow_vertical_le k hc t
        · exact hcpow t
    _ = C1 * (|c|⁻¹) ^ k * M * Real.exp (-((η / 2) * |t|)) := by
        calc _ = C1 * (|c|⁻¹) ^ k * M *
              (Real.exp (-(π / 2 - η / 2) * |t|) * Real.exp ((π / 2 - η) * |t|)) := by ring
          _ = C1 * (|c|⁻¹) ^ k * M * Real.exp (-((η / 2) * |t|)) := by rw [hexp]
    _ ≤ C1 * (|c|⁻¹) ^ k * M * ((1 + |t|) * Real.exp (-((η / 2) * |t|))) := by
        have h1 : Real.exp (-((η / 2) * |t|)) ≤ (1 + |t|) * Real.exp (-((η / 2) * |t|)) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg t])
        exact mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma differentiableOn_gParam_right (k : ℕ) {a : ℂ} {c : ℝ}
    (hc : c ≠ 0) (hca : c < a.re) :
    DifferentiableOn ℂ (fun z ↦ gParam k a c z) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  obtain ⟨r, R, η, _, M', hr, _, hη, hη_pi, _, hM', hball⟩ := cpow_ball_bounds hz₀_re c
  obtain ⟨CΓ, hCΓ, hΓ⟩ := norm_Gamma_strip_le (σ₀ := a.re - c) (σ₁ := a.re - c)
    (by linarith) le_rfl (half_pos hη) (by linarith)
  let C1 : ℝ := CΓ * Real.exp ((π / 2 - η / 2) * |a.im|)
  let F : ℂ → ℝ → ℂ := fun w t ↦
    (Gamma (a - ((c : ℂ) + t * I)) / ((c : ℂ) + t * I) ^ k) * w ^ ((c : ℂ) + t * I)
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    (Gamma (a - ((c : ℂ) + t * I)) / ((c : ℂ) + t * I) ^ k) *
      (((c : ℂ) + t * I) * w ^ ((c : ℂ) + t * I - 1))
  let C_tot : ℝ := C1 * (|c|⁻¹) ^ k * (|c| + 1) * M'
  have hF_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (F w) volume := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with w hw
    exact (continuous_gParam_integrand k hc hca (hball w hw).1).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    have hz₀_slit : z₀ ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hz₀_re)
    have hs_ne : ∀ t : ℝ, ((c : ℂ) + t * I) ^ k ≠ 0 := fun t ↦ pow_ne_zero k fun h ↦
      hc (by simpa using congrArg re h)
    have hcont : Continuous (F' z₀) := by
      refine ((continuous_Gamma_sub_vertical hca).div (by fun_prop) hs_ne).mul ?_
      refine (by fun_prop : Continuous fun t : ℝ ↦ (c : ℂ) + t * I).mul ?_
      exact continuous_iff_continuousAt.2 fun t ↦
        (continuousAt_const_cpow (slitPlane_ne_zero hz₀_slit)).comp (by fun_prop)
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ ∂volume, ∀ w ∈ Metric.ball z₀ r,
      ‖F' w t‖ ≤ C_tot * ((1 + |t|) * Real.exp (-((η / 2) * |t|))) := by
    filter_upwards with t w hw
    obtain ⟨_, _, _, _, _, _, _, hcpow'⟩ := hball w hw
    have hΓt : ‖Gamma (a - ((c : ℂ) + t * I))‖ ≤
        C1 * Real.exp (-(π / 2 - η / 2) * |t|) := by
      have h := hΓ (a - ((c : ℂ) + t * I)) (by simp) (by simp)
      have him : (a - ((c : ℂ) + t * I)).im = a.im - t := by simp
      rw [him] at h
      have hexp := exp_neg_mul_abs_sub_le (α := π / 2 - η / 2) (b := a.im) (B := |a.im|) (t := t)
        (by linarith) le_rfl
      calc ‖Gamma (a - ((c : ℂ) + t * I))‖
          ≤ CΓ * Real.exp (-(π / 2 - η / 2) * |a.im - t|) := h
        _ ≤ CΓ * (Real.exp ((π / 2 - η / 2) * |a.im|) * Real.exp (-(π / 2 - η / 2) * |t|)) := by
            gcongr
        _ = C1 * Real.exp (-(π / 2 - η / 2) * |t|) := by dsimp only [C1]; ring
    have hs_norm : ‖(c : ℂ) + t * I‖ ≤ (|c| + 1) * (1 + |t|) := by
      have h1 : ‖(c : ℂ) + t * I‖ ≤ |c| + |t| := by
        calc ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
          _ = |c| + |t| := by simp
      nlinarith [abs_nonneg c, abs_nonneg t]
    have hexp : Real.exp (-(π / 2 - η / 2) * |t|) * Real.exp ((π / 2 - η) * |t|) =
        Real.exp (-((η / 2) * |t|)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hC1 : 0 ≤ C1 := by positivity
    dsimp only [F', C_tot]
    rw [norm_mul, norm_mul, norm_div, div_eq_mul_inv]
    calc ‖Gamma (a - ((c : ℂ) + t * I))‖ * ‖((c : ℂ) + t * I) ^ k‖⁻¹ *
          (‖(c : ℂ) + t * I‖ * ‖w ^ ((c : ℂ) + t * I - 1)‖)
        ≤ (C1 * Real.exp (-(π / 2 - η / 2) * |t|)) * (|c|⁻¹) ^ k *
            (((|c| + 1) * (1 + |t|)) * (M' * Real.exp ((π / 2 - η) * |t|))) := by
          gcongr
          · exact inv_pow_vertical_le k hc t
          · exact hcpow' t
      _ = C1 * (|c|⁻¹) ^ k * (|c| + 1) * M' * ((1 + |t|) * Real.exp (-((η / 2) * |t|))) := by
          calc _ = C1 * (|c|⁻¹) ^ k * (|c| + 1) * M' * ((1 + |t|) *
                (Real.exp (-(π / 2 - η / 2) * |t|) * Real.exp ((π / 2 - η) * |t|))) := by ring
            _ = _ := by rw [hexp]
  have hdiff : ∀ᵐ t : ℝ ∂volume, ∀ w ∈ Metric.ball z₀ r, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards with t w hw
    obtain ⟨_, hw_slit, _, _, _, _, _, _⟩ := hball w hw
    have hd : HasDerivAt (fun w : ℂ ↦ w ^ ((c : ℂ) + t * I))
        (((c : ℂ) + t * I) * w ^ ((c : ℂ) + t * I - 1)) w := by
      simpa using (hasDerivAt_id w).cpow_const hw_slit
    exact hd.const_mul _
  have hdom : Integrable (fun t : ℝ ↦ C_tot * ((1 + |t|) * Real.exp (-((η / 2) * |t|)))) :=
    (integrable_one_add_abs_mul_exp_neg_abs (half_pos hη)).const_mul C_tot
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    hF_meas (integrable_gParam k hc hca hz₀_re) hF'_meas hbound hdom hdiff).2
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma differentiableOn_gParam_left (k : ℕ) {z : ℂ} {c : ℝ}
    (hc : c ≠ 0) (hz : 0 < z.re) :
    DifferentiableOn ℂ (fun a ↦ gParam k a c z) {a : ℂ | c < a.re} := by
  intro a₀ ha₀
  have ha₀_re : c < a₀.re := ha₀
  let ρ : ℝ := (a₀.re - c) / 2
  have hρ : 0 < ρ := half_pos (by linarith)
  obtain ⟨r, R, η, M, _, hr, _, hη, hη_pi, hM, _, hball⟩ := cpow_ball_bounds hz c
  obtain ⟨_, _, _, _, _, _, hcpow, _⟩ := hball z (Metric.mem_ball_self hr)
  obtain ⟨CdΓ, hCdΓ, hdΓ⟩ := norm_deriv_Gamma_strip_le (σ₀ := ρ) (σ₁ := a₀.re - c + ρ)
    hρ (by dsimp only [ρ]; linarith) (half_pos hη) (by linarith)
  let C1 : ℝ := CdΓ * Real.exp ((π / 2 - η / 2) * (|a₀.im| + ρ))
  let F : ℂ → ℝ → ℂ := fun w t ↦
    (Gamma (w - ((c : ℂ) + t * I)) / ((c : ℂ) + t * I) ^ k) * z ^ ((c : ℂ) + t * I)
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    (deriv Gamma (w - ((c : ℂ) + t * I)) / ((c : ℂ) + t * I) ^ k) * z ^ ((c : ℂ) + t * I)
  let C_tot : ℝ := C1 * (|c|⁻¹) ^ k * M
  have hball_re : ∀ w ∈ Metric.ball a₀ ρ,
      ρ ≤ w.re - c ∧ w.re - c ≤ a₀.re - c + ρ ∧ |w.im| ≤ |a₀.im| + ρ := by
    intro w hw
    have hdist : ‖w - a₀‖ < ρ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hw
    have hre_diff : |w.re - a₀.re| ≤ ρ := (abs_re_sub_le_norm w a₀).trans hdist.le
    have him_diff : |w.im - a₀.im| ≤ ρ := (abs_im_sub_le_norm w a₀).trans hdist.le
    have him_le : |w.im| ≤ |a₀.im| + ρ := by
      have htri : |w.im| ≤ |a₀.im| + |w.im - a₀.im| := by
        calc |w.im| = |a₀.im + (w.im - a₀.im)| := by ring_nf
          _ ≤ |a₀.im| + |w.im - a₀.im| := abs_add_le _ _
      linarith
    exact ⟨by dsimp only [ρ] at hre_diff ⊢; linarith [(abs_le.1 hre_diff).1],
      by linarith [(abs_le.1 hre_diff).2], him_le⟩
  have hF_meas : ∀ᶠ w in 𝓝 a₀, AEStronglyMeasurable (F w) volume := by
    filter_upwards [Metric.ball_mem_nhds a₀ hρ] with w hw
    have hcw : c < w.re := by linarith [(hball_re w hw).1]
    exact (continuous_gParam_integrand k hc hcw hz).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' a₀) volume := by
    have hs_ne : ∀ t : ℝ, ((c : ℂ) + t * I) ^ k ≠ 0 := fun t ↦ pow_ne_zero k fun h ↦
      hc (by simpa using congrArg re h)
    have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hz)
    have hG_diff : DifferentiableOn ℂ Gamma {w : ℂ | 0 < w.re} := fun w (hw : 0 < w.re) ↦
      (differentiableAt_Gamma w fun m hm ↦ by
        have hmre := congrArg re hm; simp at hmre
        linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
    have hdG_diff : DifferentiableOn ℂ (deriv Gamma) {w : ℂ | 0 < w.re} :=
      hG_diff.deriv (isOpen_lt continuous_const continuous_re)
    have hdG_cont : Continuous fun t : ℝ ↦ deriv Gamma (a₀ - ((c : ℂ) + t * I)) :=
      continuous_iff_continuousAt.2 fun t ↦
        (hdG_diff.continuousOn.continuousAt
          ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp; linarith))).comp
          (by fun_prop)
    have hcont : Continuous (F' a₀) :=
      (hdG_cont.div (by fun_prop) hs_ne).mul
        (continuous_iff_continuousAt.2 fun t ↦
          (continuousAt_const_cpow (slitPlane_ne_zero hz_slit)).comp (by fun_prop))
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ ∂volume, ∀ w ∈ Metric.ball a₀ ρ,
      ‖F' w t‖ ≤ C_tot * ((1 + |t|) * Real.exp (-((η / 2) * |t|))) := by
    filter_upwards with t w hw
    obtain ⟨hw0, hw1, hwim⟩ := hball_re w hw
    have hdΓt : ‖deriv Gamma (w - ((c : ℂ) + t * I))‖ ≤
        C1 * Real.exp (-(π / 2 - η / 2) * |t|) := by
      have h := hdΓ (w - ((c : ℂ) + t * I)) (by simpa using hw0) (by simpa using hw1)
      have him : (w - ((c : ℂ) + t * I)).im = w.im - t := by simp
      rw [him] at h
      have hexp := exp_neg_mul_abs_sub_le (α := π / 2 - η / 2) (b := w.im)
        (B := |a₀.im| + ρ) (t := t) (by linarith) hwim
      calc ‖deriv Gamma (w - ((c : ℂ) + t * I))‖
          ≤ CdΓ * Real.exp (-(π / 2 - η / 2) * |w.im - t|) := h
        _ ≤ CdΓ * (Real.exp ((π / 2 - η / 2) * (|a₀.im| + ρ)) *
              Real.exp (-(π / 2 - η / 2) * |t|)) := by gcongr
        _ = C1 * Real.exp (-(π / 2 - η / 2) * |t|) := by dsimp only [C1]; ring
    have hexp : Real.exp (-(π / 2 - η / 2) * |t|) * Real.exp ((π / 2 - η) * |t|) =
        Real.exp (-((η / 2) * |t|)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hC1 : 0 ≤ C1 := by positivity
    dsimp only [F', C_tot]
    rw [norm_mul, norm_div, div_eq_mul_inv]
    calc ‖deriv Gamma (w - ((c : ℂ) + t * I))‖ * ‖((c : ℂ) + t * I) ^ k‖⁻¹ *
          ‖z ^ ((c : ℂ) + t * I)‖
        ≤ (C1 * Real.exp (-(π / 2 - η / 2) * |t|)) * (|c|⁻¹) ^ k *
            (M * Real.exp ((π / 2 - η) * |t|)) := by
          gcongr
          · exact inv_pow_vertical_le k hc t
          · exact hcpow t
      _ = C1 * (|c|⁻¹) ^ k * M * Real.exp (-((η / 2) * |t|)) := by
          calc _ = C1 * (|c|⁻¹) ^ k * M *
                (Real.exp (-(π / 2 - η / 2) * |t|) * Real.exp ((π / 2 - η) * |t|)) := by ring
            _ = _ := by rw [hexp]
      _ ≤ C1 * (|c|⁻¹) ^ k * M * ((1 + |t|) * Real.exp (-((η / 2) * |t|))) := by
          have h1 : Real.exp (-((η / 2) * |t|)) ≤ (1 + |t|) * Real.exp (-((η / 2) * |t|)) :=
            le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg t])
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hdiff : ∀ᵐ t : ℝ ∂volume, ∀ w ∈ Metric.ball a₀ ρ, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards with t w hw
    have hw_re : 0 < (w - ((c : ℂ) + t * I)).re := by
      have h0 := (hball_re w hw).1
      simp; linarith
    have hΓ_diff : DifferentiableAt ℂ Gamma (w - ((c : ℂ) + t * I)) :=
      differentiableAt_Gamma _ fun m hm ↦ by
        have hmre : (w - ((c : ℂ) + t * I)).re = (-(m : ℂ)).re := congrArg re hm
        have h1 : (w - ((c : ℂ) + t * I)).re = w.re - c := by simp
        have h2 : (-(m : ℂ)).re = -(m : ℝ) := by simp
        rw [h1, h2] at hmre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcomp : HasDerivAt (fun y : ℂ ↦ Gamma (y - ((c : ℂ) + t * I)))
        (deriv Gamma (w - ((c : ℂ) + t * I))) w := by
      have hsub : HasDerivAt (fun y : ℂ ↦ y - ((c : ℂ) + t * I)) 1 w :=
        (hasDerivAt_id w).sub_const ((c : ℂ) + t * I)
      have hc := hΓ_diff.hasDerivAt.comp w hsub
      rw [mul_one] at hc
      exact hc
    exact (hcomp.div_const (((c : ℂ) + t * I) ^ k)).mul_const _
  have hdom : Integrable (fun t : ℝ ↦ C_tot * ((1 + |t|) * Real.exp (-((η / 2) * |t|)))) :=
    (integrable_one_add_abs_mul_exp_neg_abs (half_pos hη)).const_mul C_tot
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a₀ hρ)
    hF_meas (integrable_gParam k hc ha₀_re hz) hF'_meas hbound hdom hdiff).2
  exact hderiv.differentiableAt.differentiableWithinAt

/-! ### Analytic continuation helper and complex Meijer $G$ representations -/

private lemma eqOn_re_gt_of_ofReal {r : ℝ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {w : ℂ | r < w.re})
    (hg : DifferentiableOn ℂ g {w : ℂ | r < w.re})
    (hreal : ∀ x : ℝ, r < x → f (x : ℂ) = g (x : ℂ)) :
    EqOn f g {w : ℂ | r < w.re} := by
  let U : Set ℂ := {w : ℂ | r < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt r).isPreconnected
  have hf_an : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU_open
  let z₀ : ℂ := ((r + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ U := by change r < ((r + 1 : ℝ) : ℂ).re; simp
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀, f w = g w := by
    rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
    intro V hz₀V hV_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV_open z₀ hz₀V
    let x : ℝ := r + 1 + ε / 2
    have hrx : r < x := by dsimp only [x]; linarith
    refine ⟨(x : ℂ), hball ?_, hreal x hrx, fun h ↦ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show (x : ℂ) - z₀ = (((ε / 2 : ℝ) : ℂ)) by dsimp only [x, z₀]; push_cast; ring,
        norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · have hre := congrArg re h
      simp [x, z₀] at hre
      linarith
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_conn hz₀ hfreq

private lemma meijerG_one_two_one_one_eq_gamma_sub_incompleteGamma_real {a x c : ℝ}
    (hc : 0 < c) (hca : c < a) (hx : 0 < x) :
    incompleteGamma (a : ℂ) (x : ℂ) = Gamma (a : ℂ) - meijerG 1 2 1 1 ![1] ![a, 0] c x := by
  have ha : 0 < a := hc.trans hca
  have hlow := lowerIncompleteGamma_eq_meijerG hx hc hca
  have hadd := Real.lowerIncompleteGamma_add_upperIncompleteGamma ha x
  rw [incompleteGamma_ofReal_eq a hx.le, Gamma_ofReal, ← hlow]
  have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hadd
  push_cast at hC
  exact eq_sub_of_add_eq' hC

/-- Complex Meijer $G_{1,2}^{1,1}$ representation of the upper incomplete Gamma function:
for all $a, z \in \mathbb{C}$ and $c \in \mathbb{R}$ with $0 < c < \mathrm{Re}(a)$ and
$\mathrm{Re}(z) > 0$,
$$\Gamma(a, z) = \Gamma(a) - G_{1,2}^{1,1}\left( z \,\middle|\,
\begin{matrix} 1 \\ a, 0 \end{matrix} \right).$$ -/
theorem meijerG_one_two_one_one_eq_gamma_sub_incompleteGamma {a z : ℂ} {c : ℝ}
    (hc : 0 < c) (hca : c < a.re) (hz : 0 < z.re) :
    incompleteGamma a z = Gamma a - meijerG 1 2 1 1 ![1] ![a, 0] c z := by
  have hreal_a : ∀ (r : ℝ), c < r → ∀ w : ℂ, 0 < w.re →
      incompleteGamma (r : ℂ) w =
        Gamma (r : ℂ) - meijerG 1 2 1 1 ![1] ![r, 0] c w := fun r hcr w hw ↦ by
    have hdiff_lhs : DifferentiableOn ℂ (incompleteGamma (r : ℂ)) {w : ℂ | 0 < w.re} :=
      (differentiableOn_incompleteGamma_right (r : ℂ)).mono fun u (hu : 0 < u.re) ↦
        mem_slitPlane_iff.2 (Or.inl hu)
    have hdiff_rhs : DifferentiableOn ℂ
        (fun u ↦ Gamma (r : ℂ) - (2 * (π : ℂ))⁻¹ * gParam 1 (r : ℂ) c u) {w : ℂ | 0 < w.re} :=
      (differentiableOn_const _).sub
        ((differentiableOn_gParam_right 1 hc.ne' (by simpa using hcr)).const_mul _)
    have heq : incompleteGamma (r : ℂ) w =
        Gamma (r : ℂ) - (2 * (π : ℂ))⁻¹ * gParam 1 (r : ℂ) c w :=
      eqOn_re_gt_of_ofReal hdiff_lhs hdiff_rhs (fun x hx ↦ by
        rw [← meijerG_one_two_one_one_eq_gParam]
        exact meijerG_one_two_one_one_eq_gamma_sub_incompleteGamma_real hc hcr hx) hw
    rwa [← meijerG_one_two_one_one_eq_gParam] at heq
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hdiff_lhs : DifferentiableOn ℂ (fun w ↦ incompleteGamma w z) {w : ℂ | c < w.re} :=
    (differentiable_incompleteGamma_left hz0).differentiableOn
  have hdiff_G : DifferentiableOn ℂ Gamma {w : ℂ | c < w.re} := fun w (hw : c < w.re) ↦
    (differentiableAt_Gamma w fun m hm ↦ by
      have hmre := congrArg re hm; simp at hmre
      linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  have hdiff_rhs : DifferentiableOn ℂ
      (fun w ↦ Gamma w - (2 * (π : ℂ))⁻¹ * gParam 1 w c z) {w : ℂ | c < w.re} :=
    hdiff_G.sub ((differentiableOn_gParam_left 1 hc.ne' hz).const_mul _)
  have heq : incompleteGamma a z = Gamma a - (2 * (π : ℂ))⁻¹ * gParam 1 a c z :=
    eqOn_re_gt_of_ofReal hdiff_lhs hdiff_rhs (fun r hcr ↦ by
      rw [← meijerG_one_two_one_one_eq_gParam]
      exact hreal_a r hcr z hz) hca
  rwa [← meijerG_one_two_one_one_eq_gParam] at heq

/-- Complex Meijer $G_{1,2}^{2,0}$ representation of the upper incomplete Gamma function:
for all $a, z \in \mathbb{C}$ and $c \in \mathbb{R}$ with $c < 0$, $\mathrm{Re}(a) > 0$, and
$\mathrm{Re}(z) > 0$,
$$\Gamma(a, z) = G_{1,2}^{2,0}\left( z \,\middle|\,
\begin{matrix} 1 \\ 0, a \end{matrix} \right).$$ -/
theorem meijerG_one_two_two_zero_eq_incompleteGamma {a z : ℂ} {c : ℝ}
    (hc : c < 0) (ha : 0 < a.re) (hz : 0 < z.re) :
    incompleteGamma a z = meijerG 1 2 2 0 ![1] ![0, a] c z := by
  have hreal_a : ∀ (r : ℝ), 0 < r → ∀ w : ℂ, 0 < w.re →
      incompleteGamma (r : ℂ) w = meijerG 1 2 2 0 ![1] ![0, r] c w := fun r hr w hw ↦ by
    have hdiff_lhs : DifferentiableOn ℂ (incompleteGamma (r : ℂ)) {w : ℂ | 0 < w.re} :=
      (differentiableOn_incompleteGamma_right (r : ℂ)).mono fun u (hu : 0 < u.re) ↦
        mem_slitPlane_iff.2 (Or.inl hu)
    have hdiff_rhs : DifferentiableOn ℂ
        (fun u ↦ -(2 * (π : ℂ))⁻¹ * gParam 1 (r : ℂ) c u) {w : ℂ | 0 < w.re} :=
      (differentiableOn_gParam_right 1 hc.ne (by simpa using hc.trans hr)).const_mul _
    have heq : incompleteGamma (r : ℂ) w = -(2 * (π : ℂ))⁻¹ * gParam 1 (r : ℂ) c w :=
      eqOn_re_gt_of_ofReal hdiff_lhs hdiff_rhs (fun x hx ↦ by
        rw [← meijerG_one_two_two_zero_eq_neg_gParam,
          meijerG_one_two_two_zero_eq_neg_one_one (r : ℂ) (x : ℂ) hc.ne,
          ← upperIncompleteGamma_eq_neg_meijerG hr hx hc, neg_neg,
          incompleteGamma_ofReal_eq r hx.le]) hw
    rwa [← meijerG_one_two_two_zero_eq_neg_gParam] at heq
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hdiff_lhs : DifferentiableOn ℂ (fun w ↦ incompleteGamma w z) {w : ℂ | 0 < w.re} :=
    (differentiable_incompleteGamma_left hz0).differentiableOn
  have hsub : {w : ℂ | 0 < w.re} ⊆ {w : ℂ | c < w.re} := fun w (hw : 0 < w.re) ↦ by
    change c < w.re; linarith
  have hdiff_rhs : DifferentiableOn ℂ
      (fun w ↦ -(2 * (π : ℂ))⁻¹ * gParam 1 w c z) {w : ℂ | 0 < w.re} :=
    ((differentiableOn_gParam_left 1 hc.ne hz).mono hsub).const_mul _
  have heq : incompleteGamma a z = -(2 * (π : ℂ))⁻¹ * gParam 1 a c z :=
    eqOn_re_gt_of_ofReal hdiff_lhs hdiff_rhs (fun r hr ↦ by
      rw [← meijerG_one_two_two_zero_eq_neg_gParam]
      exact hreal_a r hr z hz) ha
  rwa [← meijerG_one_two_two_zero_eq_neg_gParam] at heq

/-! ### Meijer $G_{2,3}^{3,0}$ representation of the order derivative -/

private def derivSubLogTail (a u : ℝ) : ℝ :=
  if 0 < u then ∫ t in Ioi u, Real.log (t / u) * t ^ (a - 1) * Real.exp (-t) else 0

private def logLaplaceTail (a z : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) * (t : ℂ) ^ (a - 1) * exp (-z * (t : ℂ))

private lemma differentiableOn_logLaplaceTail_right (a : ℂ) :
    DifferentiableOn ℂ (logLaplaceTail a) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  let ε : ℝ := z₀.re / 2
  have hε : 0 < ε := half_pos hz₀_re
  let F : ℂ → ℝ → ℂ :=
    fun w t ↦ (Real.log t : ℂ) * (t : ℂ) ^ (a - 1) * exp (-w * (t : ℂ))
  let F' : ℂ → ℝ → ℂ :=
    fun w t ↦ -((Real.log t : ℂ) * (t : ℂ) ^ a * exp (-w * (t : ℂ)))
  have hF_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (F w) (volume.restrict (Ioi (1 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hε] with w hw
    have hw_re : 0 < w.re := by
      have hdist : ‖w - z₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.1 hw
      have hre : |w.re - z₀.re| ≤ ε := (abs_re_sub_le_norm w z₀).trans hdist.le
      dsimp only [ε] at hre
      linarith [(abs_le.1 hre).1]
    exact (integrableOn_log_mul_cpow_mul_exp_neg_Ioi a hw_re).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (((continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
      (continuous_ofReal.continuousAt.comp (Real.continuousAt_log (zero_lt_one.trans ht).ne'))).mul
      (continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
        (continuousAt_cpow_const (ofReal_mem_slitPlane.2 (zero_lt_one.trans ht))).comp
          continuous_ofReal.continuousAt)).mul
      (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn).neg
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball z₀ ε, ‖F' w t‖ ≤ t ^ ((a.re + 2) - 1) * Real.exp (-(ε * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w hw
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hdist : ‖w - z₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.1 hw
    have hre : |w.re - z₀.re| ≤ ε := (abs_re_sub_le_norm w z₀).trans hdist.le
    have hw_re : ε ≤ w.re := by dsimp only [ε] at hre ⊢; linarith [(abs_le.1 hre).1]
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
    have hmul : t * t ^ a.re = t ^ (a.re + 2 - 1) := by
      have h1 := (Real.rpow_add ht0 1 a.re).symm
      rw [Real.rpow_one] at h1
      rw [h1]
      congr 1
      ring
    dsimp only [F']
    rw [norm_neg, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hlog_nn,
      norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp, mul_re, neg_re, neg_im, ofReal_re,
      ofReal_im, mul_zero, sub_zero]
    calc Real.log t * t ^ a.re * Real.exp (-w.re * t)
        ≤ (t * t ^ a.re) * Real.exp (-ε * t) := by
          gcongr
      _ = t ^ (a.re + 2 - 1) * Real.exp (-(ε * t)) := by rw [hmul, neg_mul]
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball z₀ ε, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w _
    have ht0 : 0 < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    have hlin : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) w := by
      simpa using ((hasDerivAt_id w).neg).mul_const (t : ℂ)
    refine ((hlin.cexp).const_mul ((Real.log t : ℂ) * (t : ℂ) ^ (a - 1))).congr_deriv ?_
    have hpow : (t : ℂ) ^ (a - 1) * (t : ℂ) = (t : ℂ) ^ a := by
      conv_rhs => rw [show a = (a - 1) + 1 by ring, cpow_add (a - 1) 1 htC, cpow_one]
    dsimp only [F']
    rw [← hpow]
    ring
  have hdom : Integrable (fun t : ℝ ↦ t ^ ((a.re + 2) - 1) * Real.exp (-(ε * t)))
      (volume.restrict (Ioi (1 : ℝ))) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re + 2) hε zero_lt_one
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε)
    hF_meas (integrableOn_log_mul_cpow_mul_exp_neg_Ioi a hz₀_re) hF'_meas hbound hdom hdiff).2
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma derivSubLogTail_eq_ofReal {a x : ℝ} (hx : 0 < x) :
    (derivSubLogTail a x : ℂ) =
      (x : ℂ) ^ (a : ℂ) * logLaplaceTail (a : ℂ) (x : ℂ) := by
  rw [derivSubLogTail, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
    ← Real.deriv_upperIncompleteGamma_sub_log_mul_eq_integral a hx]
  push_cast
  rw [← deriv_incompleteGamma_left_ofReal_eq a hx, ← incompleteGamma_ofReal_eq a hx.le,
    deriv_incompleteGamma_left_eq_integral (a : ℂ) (by simpa using hx), ← ofReal_log hx.le]
  dsimp only [logLaplaceTail]
  ring

private lemma continuousAt_derivSubLogTail (a : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun u : ℝ ↦ (derivSubLogTail a u : ℂ)) x := by
  have hev : (fun u : ℝ ↦ (derivSubLogTail a u : ℂ)) =ᶠ[𝓝 x]
      fun u : ℝ ↦ (u : ℂ) ^ (a : ℂ) * logLaplaceTail (a : ℂ) (u : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
    exact derivSubLogTail_eq_ofReal hu
  have hcont_pow : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ (a : ℂ)) x :=
    (continuousAt_cpow_const (ofReal_mem_slitPlane.2 hx)).comp continuous_ofReal.continuousAt
  have hcont_tail : ContinuousAt (fun u : ℝ ↦ logLaplaceTail (a : ℂ) (u : ℂ)) x :=
    ((differentiableOn_logLaplaceTail_right (a : ℂ)).continuousOn.continuousAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using hx))).comp
      continuous_ofReal.continuousAt
  exact (hcont_pow.mul hcont_tail).congr hev.symm

private lemma measurable_cpow_const_ofReal (c : ℂ) :
    Measurable fun x : ℝ ↦ (x : ℂ) ^ c := by
  simp_rw [cpow_def]
  exact Measurable.ite (continuous_ofReal.measurable (measurableSet_singleton 0))
    (if c = 0 then measurable_const else measurable_const)
    (continuous_exp.measurable.comp
      ((measurable_log.comp continuous_ofReal.measurable).mul_const c))

private lemma Ioo_mul_left_image {t : ℝ} (ht : 0 < t) : (fun y : ℝ ↦ t * y) '' Ioo 0 1 =
    Ioo 0 t := by
  ext u
  simp only [mem_image, mem_Ioo]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    exact ⟨mul_pos ht hy0, by nlinarith⟩
  · rintro ⟨hu0, hut⟩
    refine ⟨u / t, ⟨div_pos hu0 ht, (div_lt_one ht).2 hut⟩, mul_div_cancel₀ u ht.ne'⟩

private lemma real_log_mellin_Ioo {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun y : ℝ ↦ y ^ (σ - 1) * (-Real.log y)) (Ioo 0 1) ∧
      (∫ y in Ioo (0 : ℝ) 1, y ^ (σ - 1) * (-Real.log y)) = σ⁻¹ ^ 2 := by
  have hC_int := integrableOn_cpow_mul_neg_log_cpow_Ioc (z := (σ : ℂ)) (α := (2 : ℂ))
    (by simpa using hσ) (by norm_num)
  have hC_val := integral_Ioc_cpow_mul_neg_log_cpow (z := (σ : ℂ)) (α := (2 : ℂ))
    (by simpa using hσ) (by norm_num)
  have heq : EqOn (fun y : ℝ ↦ ((y ^ (σ - 1) * (-Real.log y) : ℝ) : ℂ))
      (fun y : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) - 1) * ((-Real.log y : ℝ) : ℂ) ^ ((2 : ℂ) - 1))
      (Ioc 0 1) := by
    intro y hy
    have hpow : (y : ℂ) ^ ((σ : ℂ) - 1) = ((y ^ (σ - 1) : ℝ) : ℂ) := by
      rw [ofReal_cpow hy.1.le]; push_cast; rfl
    have h2 : ((-Real.log y : ℝ) : ℂ) ^ ((2 : ℂ) - 1) = ((-Real.log y : ℝ) : ℂ) := by
      rw [show (2 : ℂ) - 1 = 1 by ring, cpow_one]
    change ((y ^ (σ - 1) * (-Real.log y) : ℝ) : ℂ) =
      (y : ℂ) ^ ((σ : ℂ) - 1) * ((-Real.log y : ℝ) : ℂ) ^ ((2 : ℂ) - 1)
    rw [hpow, h2, ofReal_mul]
  have hC_int' : IntegrableOn (fun y : ℝ ↦ ((y ^ (σ - 1) * (-Real.log y) : ℝ) : ℂ)) (Ioc 0 1) :=
    hC_int.congr_fun (fun y hy ↦ (heq hy).symm) measurableSet_Ioc
  have hR_int : IntegrableOn (fun y : ℝ ↦ y ^ (σ - 1) * (-Real.log y)) (Ioc 0 1) :=
    reCLM.integrable_comp hC_int'
  have hR_int_Ioo : IntegrableOn (fun y : ℝ ↦ y ^ (σ - 1) * (-Real.log y)) (Ioo 0 1) :=
    hR_int.congr_set_ae Ioo_ae_eq_Ioc
  have hC_val' : ∫ y in Ioc (0 : ℝ) 1, ((y ^ (σ - 1) * (-Real.log y) : ℝ) : ℂ) =
      Gamma 2 * (σ : ℂ) ^ (-2 : ℂ) := by
    rw [← hC_val]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ heq hy
  have hR_val : ∫ y in Ioc (0 : ℝ) 1, y ^ (σ - 1) * (-Real.log y) = σ⁻¹ ^ 2 := by
    have hcomm := reCLM.integral_comp_comm hC_int'
    have hcomm' : (∫ y in Ioc (0 : ℝ) 1, y ^ (σ - 1) * (-Real.log y)) =
        (∫ y in Ioc (0 : ℝ) 1, ((y ^ (σ - 1) * (-Real.log y) : ℝ) : ℂ)).re := by
      simpa [reCLM_apply] using congrArg re (integral_ofReal (f := fun y : ℝ ↦
        y ^ (σ - 1) * (-Real.log y)) (μ := volume.restrict (Ioc (0 : ℝ) 1))).symm
    have hG2 : Gamma (2 : ℂ) = 1 := by
      rw [show (2 : ℂ) = (1 : ℂ) + 1 by ring, Gamma_add_one 1 one_ne_zero, Gamma_one, mul_one]
    rw [hcomm', hC_val', hG2, one_mul, show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg,
      cpow_natCast, ← ofReal_pow, ← ofReal_inv, ofReal_re, inv_pow]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact ⟨hR_int_Ioo, hR_val⟩

private lemma integrable_cone_derivSubLogTail {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : 0 < s.re) :
    Integrable (({q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}).indicator fun q ↦
      (q.1 : ℂ) ^ (s - 1) *
        ((Real.log (q.2 / q.1) * q.2 ^ (a - 1) * Real.exp (-q.2) : ℝ) : ℂ))
      (volume.prod volume) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
  have hS : MeasurableSet S := ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_snd)).measurableSet
  let F : ℝ × ℝ → ℂ := S.indicator fun q ↦
    (q.1 : ℂ) ^ (s - 1) * ((Real.log (q.2 / q.1) * q.2 ^ (a - 1) * Real.exp (-q.2) : ℝ) : ℂ)
  have hmeas : Measurable F := Measurable.indicator
    (((measurable_cpow_const_ofReal (s - 1)).comp measurable_fst).mul
      (continuous_ofReal.measurable.comp
        (((Real.measurable_log.comp (measurable_snd.div measurable_fst)).mul
          (measurable_snd.pow_const (a - 1))).mul (Real.measurable_exp.comp measurable_snd.neg))))
    hS
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  obtain ⟨hlog_int, hlog_val⟩ := real_log_mellin_Ioo hs
  have hslice : ∀ t : ℝ, Integrable (fun u : ℝ ↦ F (u, t)) volume ∧
      (∫ u : ℝ, ‖F (u, t)‖) = (Ioi (0 : ℝ)).indicator
        (fun y : ℝ ↦ (s.re)⁻¹ ^ 2 * (y ^ (a + s.re - 1) * Real.exp (-y))) t := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · have h0 : ∀ u : ℝ, F (u, t) = 0 := fun u ↦
        indicator_of_notMem (fun h : 0 < u ∧ u < t ↦ not_lt.2 ht (h.1.trans h.2)) _
      exact ⟨by simp [h0], by
        simp only [h0, norm_zero, integral_zero]
        exact (indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt.2 ht) _).symm⟩
    · have hF_eq : (fun u : ℝ ↦ F (u, t)) = (Ioo (0 : ℝ) t).indicator (fun u : ℝ ↦
          (u : ℂ) ^ (s - 1) * ((Real.log (t / u) * t ^ (a - 1) * Real.exp (-t) : ℝ) : ℂ)) := by
        ext u; dsimp only [F]
        by_cases hu : u ∈ Ioo (0 : ℝ) t
        · rw [indicator_of_mem (show (u, t) ∈ S from hu), indicator_of_mem hu]
        · rw [indicator_of_notMem (show (u, t) ∉ S from hu), indicator_of_notMem hu]
      have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1,
          HasDerivWithinAt (fun y : ℝ ↦ t * y) t (Ioo (0 : ℝ) 1) y := fun y _ ↦ by
        simpa using ((hasDerivAt_id y).const_mul t).hasDerivWithinAt
      have hinj : InjOn (fun y : ℝ ↦ t * y) (Ioo (0 : ℝ) 1) :=
        fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h
      have hnorm_on : ∀ u ∈ Ioo (0 : ℝ) t, ‖(u : ℂ) ^ (s - 1) *
          ((Real.log (t / u) * t ^ (a - 1) * Real.exp (-t) : ℝ) : ℂ)‖ =
          u ^ (s.re - 1) * Real.log (t / u) * t ^ (a - 1) * Real.exp (-t) := fun u hu ↦ by
        have hlog_nn : 0 ≤ Real.log (t / u) := Real.log_nonneg ((one_le_div hu.1).2 hu.2.le)
        have hpos_prod : 0 ≤ Real.log (t / u) * t ^ (a - 1) * Real.exp (-t) :=
          mul_nonneg (mul_nonneg hlog_nn (rpow_nonneg ht.le _)) (exp_nonneg _)
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, one_re, Complex.norm_real,
          Real.norm_of_nonneg hpos_prod]
        ring
      have hpull : (fun y : ℝ ↦ |t| • ((t * y) ^ (s.re - 1) * Real.log (t / (t * y)) *
          t ^ (a - 1) * Real.exp (-t))) =ᶠ[ae (volume.restrict (Ioo (0 : ℝ) 1))]
          fun y : ℝ ↦ (t ^ (a + s.re - 1) * Real.exp (-t)) * (y ^ (s.re - 1) * (-Real.log y)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        rw [smul_eq_mul, abs_of_pos ht, Real.mul_rpow ht.le hy.1.le,
          show t / (t * y) = y⁻¹ by field_simp [ht.ne', hy.1.ne'], Real.log_inv]
        have htpow : t * t ^ (s.re - 1) * t ^ (a - 1) = t ^ (a + s.re - 1) := by
          have h1 := Real.rpow_add ht 1 (s.re - 1)
          rw [Real.rpow_one] at h1
          rw [← h1, ← Real.rpow_add ht]
          congr 1; ring
        calc t * (t ^ (s.re - 1) * y ^ (s.re - 1) * (-Real.log y) * t ^ (a - 1) * Real.exp (-t))
            = (t * t ^ (s.re - 1) * t ^ (a - 1)) * Real.exp (-t) *
                (y ^ (s.re - 1) * (-Real.log y)) := by ring
          _ = _ := by rw [htpow]
      have hint_real : IntegrableOn (fun u : ℝ ↦
          u ^ (s.re - 1) * Real.log (t / u) * t ^ (a - 1) * Real.exp (-t)) (Ioo (0 : ℝ) t) := by
        rw [← Ioo_mul_left_image ht, integrableOn_image_iff_integrableOn_abs_deriv_smul
          measurableSet_Ioo hderiv hinj]
        exact (hlog_int.const_mul (t ^ (a + s.re - 1) * Real.exp (-t))).congr hpull.symm
      have hint_c : IntegrableOn (fun u : ℝ ↦
          (u : ℂ) ^ (s - 1) * ((Real.log (t / u) * t ^ (a - 1) * Real.exp (-t) : ℝ) : ℂ))
          (Ioo (0 : ℝ) t) := by
        refine hint_real.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
          refine (continuousOn_of_forall_continuousAt fun u (hu : u ∈ Ioo 0 t) ↦
            (continuousAt_cpow_const (ofReal_mem_slitPlane.2 hu.1)).comp
              continuous_ofReal.continuousAt).mul ?_
          have hcont_re : ContinuousOn
              (fun u : ℝ ↦ Real.log (t / u) * t ^ (a - 1) * Real.exp (-t)) (Ioo 0 t) :=
            ((continuousOn_of_forall_continuousAt fun u (hu : u ∈ Ioo 0 t) ↦
              (Real.continuousAt_log (div_pos ht hu.1).ne').comp
                (continuousAt_const.div continuousAt_id hu.1.ne')).mul
              continuousOn_const).mul continuousOn_const
          exact continuous_ofReal.continuousOn.comp hcont_re (mapsTo_univ _ _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          rw [hnorm_on u hu]
      refine ⟨by rw [hF_eq, integrable_indicator_iff measurableSet_Ioo]; exact hint_c, ?_⟩
      have hnorm_eq : (fun u : ℝ ↦ ‖F (u, t)‖) = (Ioo (0 : ℝ) t).indicator (fun u : ℝ ↦
          u ^ (s.re - 1) * Real.log (t / u) * t ^ (a - 1) * Real.exp (-t)) := by
        ext u; rw [congrFun hF_eq u]; by_cases hu : u ∈ Ioo (0 : ℝ) t
        · rw [indicator_of_mem hu, indicator_of_mem hu, hnorm_on u hu]
        · rw [indicator_of_notMem hu, indicator_of_notMem hu, norm_zero]
      rw [hnorm_eq, integral_indicator measurableSet_Ioo, indicator_of_mem ht,
        ← Ioo_mul_left_image ht, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
          hinj, setIntegral_congr_ae measurableSet_Ioo (ae_imp_of_ae_restrict hpull),
        integral_const_mul, hlog_val, mul_comm]
  refine ⟨Eventually.of_forall fun t ↦ (hslice t).1, ?_⟩
  simp_rw [(hslice _).2]
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_rpow_mul_exp_neg_Ioi_of_pos (by linarith) le_rfl).const_mul _

private lemma cone_slice_indicator_eq (a : ℝ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    (fun t : ℝ ↦ ({q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}).indicator (fun q ↦
      (q.1 : ℂ) ^ (s - 1) *
        ((Real.log (q.2 / q.1) * q.2 ^ (a - 1) * Real.exp (-q.2) : ℝ) : ℂ)) (u, t)) =
    (Ioi u).indicator (fun t : ℝ ↦ (u : ℂ) ^ (s - 1) *
      ((Real.log (t / u) * t ^ (a - 1) * Real.exp (-t) : ℝ) : ℂ)) := by
  ext t
  by_cases hut : t ∈ Ioi u
  · rw [indicator_of_mem (show (u, t) ∈ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} from ⟨hu, hut⟩),
      indicator_of_mem hut]
  · rw [indicator_of_notMem (show (u, t) ∉ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} from
      fun h ↦ hut h.2), indicator_of_notMem hut]

private lemma mellin_derivSubLogTail_eq {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : 0 < s.re) :
    mellin (fun u : ℝ ↦ (derivSubLogTail a u : ℂ)) s = Gamma (a + s) / s ^ 2 := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
  let F : ℝ × ℝ → ℂ := S.indicator fun q ↦
    (q.1 : ℂ) ^ (s - 1) * ((Real.log (q.2 / q.1) * q.2 ^ (a - 1) * Real.exp (-q.2) : ℝ) : ℂ)
  have hint : Integrable F (volume.prod volume) := integrable_cone_derivSubLogTail ha hs
  have hswap := integral_integral_swap (f := fun u t : ℝ ↦ F (u, t)) hint
  have hlhs : (∫ u : ℝ, ∫ t : ℝ, F (u, t)) = mellin (fun u : ℝ ↦ (derivSubLogTail a u : ℂ)) s := by
    rw [mellin, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    rcases le_or_gt u 0 with hu | hu
    · have h0 : ∀ t : ℝ, F (u, t) = 0 := fun t ↦
        indicator_of_notMem (fun h : 0 < u ∧ u < t ↦ not_lt.2 hu h.1) _
      rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from not_lt.2 hu)]
      simp [h0]
    · have huIoi : u ∈ Ioi (0 : ℝ) := hu
      rw [indicator_of_mem huIoi, smul_eq_mul, derivSubLogTail,
        ite_eq_left_iff.mpr (fun h ↦ absurd hu h),
        ← integral_ofReal_set (s := Ioi u), ← integral_const_mul,
        ← integral_indicator measurableSet_Ioi]
      dsimp only [F]
      exact integral_congr_ae (Eventually.of_forall (congrFun (cone_slice_indicator_eq a s hu)))
  have hrhs : (∫ t : ℝ, ∫ u : ℝ, F (u, t)) = Gamma (a + s) / s ^ 2 := by
    have hlogC : (∫ y in Ioo (0 : ℝ) 1, (y : ℂ) ^ (s - 1) * ((-Real.log y : ℝ) : ℂ)) = s⁻¹ ^ 2 := by
      have hC_val := integral_Ioc_cpow_mul_neg_log_cpow (z := s) (α := (2 : ℂ)) hs (by norm_num)
      have hsub : (∫ y in Ioc (0 : ℝ) 1, (y : ℂ) ^ (s - 1) * ((-Real.log y : ℝ) : ℂ)) =
          ∫ y in Ioc (0 : ℝ) 1, (y : ℂ) ^ (s - 1) * ((-Real.log y : ℝ) : ℂ) ^ ((2 : ℂ) - 1) :=
        setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
          rw [show (2 : ℂ) - 1 = 1 by ring, cpow_one]
      have hG2 : Gamma (2 : ℂ) = 1 := by
        rw [show (2 : ℂ) = (1 : ℂ) + 1 by ring, Gamma_add_one 1 one_ne_zero, Gamma_one, mul_one]
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, hsub, hC_val, hG2, one_mul,
        show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast, inv_pow]
    have hslice_eq : (fun t : ℝ ↦ ∫ u : ℝ, F (u, t)) = (Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ s⁻¹ ^ 2 * ((t : ℂ) ^ ((a : ℂ) + s - 1) * (Real.exp (-t) : ℂ))) := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · have h0 : ∀ u : ℝ, F (u, t) = 0 := fun u ↦
          indicator_of_notMem (fun h : 0 < u ∧ u < t ↦ not_lt.2 ht (h.1.trans h.2)) _
        rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt.2 ht)]
        simp [h0]
      · have hF_eq : (fun u : ℝ ↦ F (u, t)) = (Ioo (0 : ℝ) t).indicator (fun u : ℝ ↦
            (u : ℂ) ^ (s - 1) * ((Real.log (t / u) * t ^ (a - 1) * Real.exp (-t) : ℝ) : ℂ)) := by
          ext u; dsimp only [F]
          by_cases hu : u ∈ Ioo (0 : ℝ) t
          · rw [indicator_of_mem (show (u, t) ∈ S from hu), indicator_of_mem hu]
          · rw [indicator_of_notMem (show (u, t) ∉ S from hu), indicator_of_notMem hu]
        have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1,
            HasDerivWithinAt (fun y : ℝ ↦ t * y) t (Ioo (0 : ℝ) 1) y := fun y _ ↦ by
          simpa using ((hasDerivAt_id y).const_mul t).hasDerivWithinAt
        have hinj : InjOn (fun y : ℝ ↦ t * y) (Ioo (0 : ℝ) 1) :=
          fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h
        have hpull : (fun y : ℝ ↦ |t| • (((t * y : ℝ) : ℂ) ^ (s - 1) *
            ((Real.log (t / (t * y)) * t ^ (a - 1) * Real.exp (-t) : ℝ) : ℂ))) =ᶠ[ae
              (volume.restrict (Ioo (0 : ℝ) 1))]
            fun y : ℝ ↦ ((t : ℂ) ^ ((a : ℂ) + s - 1) * (Real.exp (-t) : ℂ)) *
              ((y : ℂ) ^ (s - 1) * ((-Real.log y : ℝ) : ℂ)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [abs_of_pos ht, Complex.real_smul, ofReal_mul t y,
            mul_cpow_ofReal_nonneg ht.le hy.1.le,
            show t / (t * y) = y⁻¹ by field_simp [ht.ne', hy.1.ne'], Real.log_inv,
            ofReal_mul (-Real.log y * t ^ (a - 1)) (Real.exp (-t)),
            ofReal_mul (-Real.log y) (t ^ (a - 1)), ofReal_cpow ht.le]
          have htpow : (t : ℂ) * (t : ℂ) ^ (s - 1) * (t : ℂ) ^ ((a - 1 : ℝ) : ℂ) =
              (t : ℂ) ^ ((a : ℂ) + s - 1) := by
            have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
            calc (t : ℂ) * (t : ℂ) ^ (s - 1) * (t : ℂ) ^ ((a - 1 : ℝ) : ℂ)
                = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (s - 1) * (t : ℂ) ^ ((a - 1 : ℝ) : ℂ) := by
                  rw [cpow_one]
              _ = (t : ℂ) ^ ((1 : ℂ) + (s - 1)) * (t : ℂ) ^ ((a - 1 : ℝ) : ℂ) := by
                  rw [← cpow_add _ _ htC]
              _ = (t : ℂ) ^ (((1 : ℂ) + (s - 1)) + ((a - 1 : ℝ) : ℂ)) := by
                  rw [← cpow_add _ _ htC]
              _ = (t : ℂ) ^ ((a : ℂ) + s - 1) := by congr 1; push_cast; ring
          calc (t : ℂ) * ((t : ℂ) ^ (s - 1) * (y : ℂ) ^ (s - 1) *
                (((-Real.log y : ℝ) : ℂ) * (t : ℂ) ^ ((a - 1 : ℝ) : ℂ) * (Real.exp (-t) : ℂ)))
              = ((t : ℂ) * (t : ℂ) ^ (s - 1) * (t : ℂ) ^ ((a - 1 : ℝ) : ℂ)) *
                  (Real.exp (-t) : ℂ) * ((y : ℂ) ^ (s - 1) * ((-Real.log y : ℝ) : ℂ)) := by ring
            _ = _ := by rw [htpow]
        rw [hF_eq, integral_indicator measurableSet_Ioo, indicator_of_mem ht,
          ← Ioo_mul_left_image ht,
          integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
          setIntegral_congr_ae measurableSet_Ioo (ae_imp_of_ae_restrict hpull),
          integral_const_mul, hlogC, mul_comm]
    rw [hslice_eq, integral_indicator measurableSet_Ioi, integral_const_mul]
    have hG : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) + s - 1) * (Real.exp (-t) : ℂ)) =
        Gamma ((a : ℂ) + s) := by
      have hre : 0 < ((a : ℂ) + s).re := by simp only [add_re, ofReal_re]; linarith
      rw [Gamma_eq_integral hre, GammaIntegral]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [ofReal_exp, mul_comm]
    rw [hG, div_eq_mul_inv, inv_pow, mul_comm]
  exact hlhs.symm.trans (hswap.trans hrhs)

private lemma mellinConvergent_derivSubLogTail {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : 0 < s.re) :
    MellinConvergent (fun u : ℝ ↦ (derivSubLogTail a u : ℂ)) s := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
  let F : ℝ × ℝ → ℂ := S.indicator fun q ↦
    (q.1 : ℂ) ^ (s - 1) * ((Real.log (q.2 / q.1) * q.2 ^ (a - 1) * Real.exp (-q.2) : ℝ) : ℂ)
  have hint : Integrable F (volume.prod volume) := integrable_cone_derivSubLogTail ha hs
  have hint_u := hint.integral_prod_left
  rw [MellinConvergent, ← integrable_indicator_iff measurableSet_Ioi]
  refine hint_u.congr (Eventually.of_forall fun u ↦ ?_)
  rcases le_or_gt u 0 with hu | hu
  · have h0 : ∀ t : ℝ, F (u, t) = 0 := fun t ↦
      indicator_of_notMem (fun h : 0 < u ∧ u < t ↦ not_lt.2 hu h.1) _
    rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from not_lt.2 hu)]
    simp [h0]
  · have huIoi : u ∈ Ioi (0 : ℝ) := hu
    rw [indicator_of_mem huIoi, smul_eq_mul, derivSubLogTail,
      ite_eq_left_iff.mpr (fun h ↦ absurd hu h),
      ← integral_ofReal_set (s := Ioi u), ← integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    dsimp only [F]
    exact integral_congr_ae (Eventually.of_forall (congrFun (cone_slice_indicator_eq a s hu)))

private lemma derivSubLogTail_eq_meijerG_real {a x c : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hc : c < 0) :
    (derivSubLogTail a x : ℂ) = meijerG 2 3 3 0 ![1, 1] ![0, 0, a] c x := by
  let σ : ℝ := -c
  have hσ : 0 < σ := neg_pos.2 hc
  have hconv : MellinConvergent (fun u : ℝ ↦ (derivSubLogTail a u : ℂ)) σ :=
    mellinConvergent_derivSubLogTail ha (by simpa using hσ)
  have hvert : VerticalIntegrable (mellin (fun u : ℝ ↦ (derivSubLogTail a u : ℂ))) σ := by
    have heq : (fun t : ℝ ↦ mellin (fun u : ℝ ↦ (derivSubLogTail a u : ℂ)) ((σ : ℂ) + t * I)) =
        fun t : ℝ ↦ Gamma ((a : ℂ) + ((σ : ℂ) + t * I)) / ((σ : ℂ) + t * I) ^ 2 := by
      ext t
      exact mellin_derivSubLogTail_eq ha (by simp [hσ])
    rw [VerticalIntegrable, Integrable, heq]
    have hΓ_int : Integrable (fun t : ℝ ↦ Gamma (((a + σ : ℝ) : ℂ) + t * I)) volume :=
      verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdenom : Continuous (fun t : ℝ ↦ ((σ : ℂ) + t * I) ^ 2) :=
      (continuous_const.add (continuous_ofReal.mul continuous_const)).pow 2
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Gamma ((a : ℂ) + ((σ : ℂ) + t * I)) / ((σ : ℂ) + t * I) ^ 2) volume := by
      simp_rw [div_eq_mul_inv]
      refine AEStronglyMeasurable.mul ?_ hdenom.measurable.inv.aestronglyMeasurable
      simpa [ofReal_add, add_assoc] using hΓ_int.aestronglyMeasurable
    refine (hΓ_int.norm.const_mul (σ⁻¹ ^ 2)).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
    have hnorm_u : σ ≤ ‖(σ : ℂ) + t * I‖ := by
      simpa [abs_of_pos hσ] using abs_re_le_norm ((σ : ℂ) + t * I)
    rw [norm_div, norm_pow, show (a : ℂ) + ((σ : ℂ) + t * I) =
        ((a + σ : ℝ) : ℂ) + t * I by push_cast; ring, div_eq_inv_mul]
    have hinv : (‖(σ : ℂ) + t * I‖ ^ 2)⁻¹ ≤ σ⁻¹ ^ 2 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (inv_anti₀ hσ hnorm_u) 2
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  have hinv := mellinInv_mellin_eq σ (fun u : ℝ ↦ (derivSubLogTail a u : ℂ)) hx hconv hvert
    (continuousAt_derivSubLogTail a hx)
  rw [← hinv, mellinInv, one_div, meijerG_eq_integral]
  simp_rw [Complex.real_smul, smul_eq_mul, ofReal_inv, ofReal_mul, ofReal_ofNat]
  let G : ℝ → ℂ := fun t ↦
    (x : ℂ) ^ (-((σ : ℂ) + t * I)) *
      mellin (fun u : ℝ ↦ (derivSubLogTail a u : ℂ)) ((σ : ℂ) + t * I)
  change (2 * (π : ℂ))⁻¹ * (∫ t : ℝ, G t) = _
  congr 1
  rw [← integral_neg_eq_self G volume]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with t ht
  dsimp only [G]
  rw [mellin_derivSubLogTail_eq ha (by simp [hσ]),
    mellinBarnesKernel_two_three_three_zero_vertical (a : ℂ) ht]
  have hs1 : -((σ : ℂ) + (-t : ℝ) * I) = (c : ℂ) + t * I := by dsimp only [σ]; push_cast; ring
  have hs2 : (σ : ℂ) + (-t : ℝ) * I = -((c : ℂ) + t * I) := by dsimp only [σ]; push_cast; ring
  rw [hs1, hs2, neg_sq, show (a : ℂ) + -((c : ℂ) + t * I) = (a : ℂ) - ((c : ℂ) + t * I) by ring,
    mul_comm]

/-- Complex Meijer $G_{2,3}^{3,0}$ representation for the order derivative of the upper
incomplete Gamma function: for all $a, z \in \mathbb{C}$ and $c \in \mathbb{R}$ with
$c < 0$, $\mathrm{Re}(a) > 0$, and $\mathrm{Re}(z) > 0$,
$$\frac{\partial}{\partial a}\Gamma(a, z) = \Gamma(a, z)\log z +
G_{2,3}^{3,0}\left( z \,\middle|\, \begin{matrix} 1, 1 \\ 0, 0, a \end{matrix} \right).$$ -/
theorem deriv_incompleteGamma_left_eq_log_mul_add_meijerG {a z : ℂ} {c : ℝ}
    (hc : c < 0) (ha : 0 < a.re) (hz : 0 < z.re) :
    deriv (fun w : ℂ ↦ incompleteGamma w z) a =
      incompleteGamma a z * Complex.log z + meijerG 2 3 3 0 ![1, 1] ![0, 0, a] c z := by
  have hreal_a : ∀ (r : ℝ), 0 < r → ∀ w : ℂ, 0 < w.re →
      deriv (fun u : ℂ ↦ incompleteGamma u w) (r : ℂ) =
        incompleteGamma (r : ℂ) w * Complex.log w +
          meijerG 2 3 3 0 ![1, 1] ![0, 0, r] c w := fun r hr w hw ↦ by
    have hdiff_lhs : DifferentiableOn ℂ (fun u ↦ deriv (fun y : ℂ ↦ incompleteGamma y u) (r : ℂ))
        {u : ℂ | 0 < u.re} := by
      have heq_fn : EqOn (fun u ↦ deriv (fun y : ℂ ↦ incompleteGamma y u) (r : ℂ))
          (fun u ↦ Complex.log u * incompleteGamma (r : ℂ) u +
            u ^ (r : ℂ) * logLaplaceTail (r : ℂ) u) {u : ℂ | 0 < u.re} := fun u hu ↦
        deriv_incompleteGamma_left_eq_integral (r : ℂ) hu
      refine DifferentiableOn.congr ?_ heq_fn
      have hlog : DifferentiableOn ℂ Complex.log {u : ℂ | 0 < u.re} := fun u (hu : 0 < u.re) ↦
        (differentiableAt_id.clog (mem_slitPlane_iff.2 (Or.inl hu))).differentiableWithinAt
      have hinc : DifferentiableOn ℂ (incompleteGamma (r : ℂ)) {u : ℂ | 0 < u.re} :=
        (differentiableOn_incompleteGamma_right (r : ℂ)).mono fun u (hu : 0 < u.re) ↦
          mem_slitPlane_iff.2 (Or.inl hu)
      have hpow : DifferentiableOn ℂ (fun u : ℂ ↦ u ^ (r : ℂ)) {u : ℂ | 0 < u.re} :=
        fun u (hu : 0 < u.re) ↦
          ((hasDerivAt_id u).cpow_const
            (mem_slitPlane_iff.2 (Or.inl hu))).differentiableAt.differentiableWithinAt
      exact (hlog.mul hinc).add (hpow.mul (differentiableOn_logLaplaceTail_right (r : ℂ)))
    have hdiff_rhs : DifferentiableOn ℂ
        (fun u ↦ incompleteGamma (r : ℂ) u * Complex.log u +
          (2 * (π : ℂ))⁻¹ * gParam 2 (r : ℂ) c u) {u : ℂ | 0 < u.re} := by
      have hlog : DifferentiableOn ℂ Complex.log {u : ℂ | 0 < u.re} := fun u (hu : 0 < u.re) ↦
        (differentiableAt_id.clog (mem_slitPlane_iff.2 (Or.inl hu))).differentiableWithinAt
      have hinc : DifferentiableOn ℂ (incompleteGamma (r : ℂ)) {u : ℂ | 0 < u.re} :=
        (differentiableOn_incompleteGamma_right (r : ℂ)).mono fun u (hu : 0 < u.re) ↦
          mem_slitPlane_iff.2 (Or.inl hu)
      exact (hinc.mul hlog).add
        ((differentiableOn_gParam_right 2 hc.ne (by simpa using hc.trans hr)).const_mul _)
    have heq : deriv (fun u : ℂ ↦ incompleteGamma u w) (r : ℂ) =
        incompleteGamma (r : ℂ) w * Complex.log w + (2 * (π : ℂ))⁻¹ * gParam 2 (r : ℂ) c w :=
      eqOn_re_gt_of_ofReal hdiff_lhs hdiff_rhs (fun x hx ↦ by
        have hxC : 0 < (x : ℂ).re := by simpa using hx
        rw [← meijerG_two_three_three_zero_eq_gParam,
          deriv_incompleteGamma_left_eq_integral (r : ℂ) hxC]
        have htail : (x : ℂ) ^ (r : ℂ) *
            ∫ (t : ℝ) in Ioi 1, (Real.log t : ℂ) * (t : ℂ) ^ ((r : ℂ) - 1) *
              Complex.exp (-(x : ℂ) * (t : ℂ)) =
            meijerG 2 3 3 0 ![1, 1] ![0, 0, r] c x := by
          rw [← derivSubLogTail_eq_meijerG_real hr hx hc]
          exact (derivSubLogTail_eq_ofReal hx).symm
        rw [htail]
        ring) hw
    rwa [← meijerG_two_three_three_zero_eq_gParam] at heq
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hdiff_lhs : DifferentiableOn ℂ
      (fun w ↦ deriv (fun u : ℂ ↦ incompleteGamma u z) w) {w : ℂ | 0 < w.re} :=
    ((differentiable_incompleteGamma_left hz0).differentiableOn.deriv
      (isOpen_lt continuous_const continuous_re))
  have hsub : {w : ℂ | 0 < w.re} ⊆ {w : ℂ | c < w.re} := fun w (hw : 0 < w.re) ↦ by
    change c < w.re; linarith
  have hdiff_rhs : DifferentiableOn ℂ
      (fun w ↦ incompleteGamma w z * Complex.log z + (2 * (π : ℂ))⁻¹ * gParam 2 w c z)
      {w : ℂ | 0 < w.re} :=
    (((differentiable_incompleteGamma_left hz0).differentiableOn.mul_const _)).add
      (((differentiableOn_gParam_left 2 hc.ne hz).mono hsub).const_mul _)
  have heq : deriv (fun w : ℂ ↦ incompleteGamma w z) a =
      incompleteGamma a z * Complex.log z + (2 * (π : ℂ))⁻¹ * gParam 2 a c z :=
    eqOn_re_gt_of_ofReal hdiff_lhs hdiff_rhs (fun r hr ↦ by
      rw [← meijerG_two_three_three_zero_eq_gParam]
      exact hreal_a r hr z hz) ha
  rwa [← meijerG_two_three_three_zero_eq_gParam] at heq

/-! ### Concrete evaluations -/

/-- Concrete evaluation at $a = 1$, $z = 1$, $c = 1 / 2$:
$$G_{1,2}^{1,1}\left( 1 \,\middle|\, \begin{matrix} 1 \\ 1, 0 \end{matrix} \right)
= 1 - e^{-1}.$$ -/
theorem meijerG_one_two_one_one_one_one_half :
    meijerG 1 2 1 1 ![1] ![1, 0] (1 / 2) 1 = 1 - exp (-1) := by
  have h := meijerG_one_two_one_one_eq_gamma_sub_incompleteGamma (a := (1 : ℂ)) (z := (1 : ℂ))
    (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [Gamma_one, incompleteGamma_one_one] at h
  exact eq_sub_of_add_eq' (add_eq_of_eq_sub h)

/-- Concrete evaluation at $a = 1$, $z = 1$, $c = -1 / 2$:
$$G_{1,2}^{2,0}\left( 1 \,\middle|\, \begin{matrix} 1 \\ 0, 1 \end{matrix} \right)
= e^{-1}.$$ -/
theorem meijerG_one_two_two_zero_one_one :
    meijerG 1 2 2 0 ![1] ![0, 1] (-1 / 2) 1 = exp (-1) := by
  have h := meijerG_one_two_two_zero_eq_incompleteGamma (a := (1 : ℂ)) (z := (1 : ℂ))
    (c := -1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [incompleteGamma_one_one] at h
  exact h.symm

/-- Concrete evaluation at $a = 1$, $z = 1$, $c = -1 / 2$:
$$G_{2,3}^{3,0}\left( 1 \,\middle|\, \begin{matrix} 1, 1 \\ 0, 0, 1 \end{matrix} \right)
= E_1(1).$$ -/
theorem meijerG_two_three_three_zero_one_one :
    meijerG 2 3 3 0 ![1, 1] ![0, 0, 1] (-1 / 2) 1 = expIntegralE1 1 := by
  have h := deriv_incompleteGamma_left_eq_log_mul_add_meijerG (a := (1 : ℂ)) (z := (1 : ℂ))
    (c := -1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [Complex.log_one, mul_zero, zero_add, deriv_incompleteGamma_left_one_one] at h
  exact h.symm

end Complex

namespace Real

open Complex

private lemma meijerGAbscissa_two_zero_one (b : Fin 2 → ℝ) :
    meijerGAbscissa 2 0 ![1] b = max (-b 0) (-b 1) + 1 := by
  have hsm : (Finset.univ.filter (fun k : Fin 2 ↦ k.val < 2)).Nonempty := ⟨0, by decide⟩
  have hsn : ¬ (Finset.univ.filter (fun j : Fin 1 ↦ j.val < 0)).Nonempty := by decide
  rw [meijerGAbscissa_def]
  change (if h1 : (Finset.univ.filter (fun k : Fin 2 ↦ k.val < 2)).Nonempty then
      if h2 : (Finset.univ.filter (fun j : Fin 1 ↦ j.val < 0)).Nonempty then
        ((Finset.univ.filter (fun k : Fin 2 ↦ k.val < 2)).sup' h1 (fun k ↦ -b k) +
          (Finset.univ.filter (fun j : Fin 1 ↦ j.val < 0)).inf' h2 (fun j ↦ 1 - ![1] j)) / 2
      else (Finset.univ.filter (fun k : Fin 2 ↦ k.val < 2)).sup' h1 (fun k ↦ -b k) + 1
    else if h2 : (Finset.univ.filter (fun j : Fin 1 ↦ j.val < 0)).Nonempty then
      (Finset.univ.filter (fun j : Fin 1 ↦ j.val < 0)).inf' h2 (fun j ↦ 1 - ![1] j) - 1
    else 0) = max (-b 0) (-b 1) + 1
  simp only [hsm, ↓reduceDIte, hsn]
  refine congrArg (· + 1) (le_antisymm
    ((Finset.sup'_le_iff hsm (fun k : Fin 2 ↦ -b k)).2 fun k _ ↦ ?_)
    (max_le (Finset.le_sup' (fun k : Fin 2 ↦ -b k) (by simp))
      (Finset.le_sup' (fun k : Fin 2 ↦ -b k) (by simp))))
  fin_cases k <;> simp

/-- Real Meijer $G_{1,2}^{2,0}$ specialization with parameter permutation $(0, \alpha)$:
for all $\alpha > 0$ and $w > 0$,
$$G_{1,2}^{2,0}\left( w \,\middle|\, \begin{matrix} 1 \\ 0, \alpha \end{matrix} \right)
= \Gamma(\alpha, w).$$ -/
theorem meijerG_one_two_two_zero_eq_upperIncompleteGamma {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    Real.meijerG 2 0 ![1] ![0, α] w = Real.upperIncompleteGamma α w := by
  have hsep : MeijerGSeparated 2 0 ![1] ![0, α] :=
    meijerGSeparated_iff.2 ⟨le_rfl, Nat.zero_le _, fun _ _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
  have hsep' : MeijerGSeparated 2 0 ![1] ![α, 0] :=
    meijerGSeparated_iff.2 ⟨le_rfl, Nat.zero_le _, fun _ _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
  have hσ : meijerGAbscissa 2 0 ![1] ![0, α] = meijerGAbscissa 2 0 ![1] ![α, 0] := by
    rw [meijerGAbscissa_two_zero_one, meijerGAbscissa_two_zero_one]
    simp [max_comm]
  rw [← meijerG_upperIncompleteGamma hα hw, meijerG_eq_vertical_integral hw hsep,
    meijerG_eq_vertical_integral hw hsep', hσ]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Complex.meijerGKernel_def, Fin.prod_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
    Nat.ofNat_pos, Nat.one_lt_ofNat, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, zero_add]
  ring

end Real

end
