module

public import PaperLib.Analysis.MellinTransform.Inversion

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Fox's $H$-Function: Mellin--Barnes Kernel, Symmetries, and Sectorial Analyticity

This module develops Fox's $H$-function $H_{p,q}^{m,n}(z)$ directly from its Mellin--Barnes Gamma
quotient kernel `FoxH.foxHKernel` and the principal-branch complex inverse Mellin integral
`MeasureTheory.holomorphicMellinInv`:

1. **Mellin--Barnes kernel, principal-branch $H$-function, and sector parameter**:
   `FoxH.foxHKernel m n a A b B s` forms the classical four-product Gamma ratio indexed by
   `Fin p` and `Fin q` via `Finset.univ.filter`, `FoxH.foxH m n a A b B w z` evaluates its
   principal-branch inverse Mellin integral along $\mathrm{Re}\,s = w$, coinciding with
   `mellinInv w (foxHKernel m n a A b B) x` on $x > 0$, and `FoxH.foxHSectorParam m n A B`
   records the exponential decay balance
   $\alpha^* = \sum_{j < m}|B_j| + \sum_{j < n}|A_j| - \sum_{j \ge m}|B_j| - \sum_{j \ge n}|A_j|$.
2. **Reciprocal, translation, power-dilation, and conjugation symmetries**:
   `FoxH.foxH_inv` ($z \mapsto z^{-1}$ off the negative real ray $\arg z = \pi$),
   `FoxH.exp_mul_log_mul_foxH` (abscissa translation / power prefactor),
   `FoxH.foxH_rpow_ofReal` (positive real power dilation $x \mapsto x^c$), and
   `FoxH.foxH_conj_of_im_eq_zero` / `FoxH.foxH_im_ofReal_eq_zero_of_nonneg` (Schwarz
   reflection and reality on $[0, \infty)$ under real parameters $a_j, b_j$).
3. **Vertical Stirling exponential decay, sectorial analyticity, and contour shifting**:
   combining two-sided vertical-strip Stirling bounds (`Complex.exists_vertical_strip_Gamma_bounds`)
   with entirety of $s \mapsto \Gamma(s)^{-1}$ (`Complex.differentiable_one_div_Gamma`) yields
   uniform vertical exponential bounds $|\Theta(\sigma + it)| \le M e^{-\theta_0 |t|}$ for every
   $\theta_0 < \frac{\pi}{2}\alpha^*$ whenever numerator Gamma poles are avoided, establishing
   holomorphic continuation on $\{z \in \mathrm{slitPlane} : |\arg z| < \frac{\pi}{2}\alpha^*\}$,
   real analyticity on $(0, \infty)$, vertical-strip Cauchy contour-shift invariance, and forward
   Mellin transform recovery.
4. **Decaying exponential benchmark**:
   `FoxH.foxH_exp_neg` proves $H_{0,1}^{1,0}[z \mid - ; (0, 1)] = e^{-z}$ across the entire open
   right half-plane $\mathrm{Re}\,z > 0$ for every contour abscissa $w > 0$.

## Main declarations

* `FoxH.foxHKernel`, `FoxH.foxHKernel_def`, `FoxH.foxHKernel_apply`: Mellin--Barnes Gamma
  ratio kernel $\Theta(s)$ of $H_{p,q}^{m,n}$.
* `FoxH.foxH`, `FoxH.foxH_def`, `FoxH.foxH_apply`, `FoxH.foxH_zero`,
  `FoxH.foxH_ofReal_eq_mellinInv`: principal-branch Fox $H$-function along $\mathrm{Re}\,s = w$.
* `FoxH.foxHSectorParam`, `FoxH.foxHSectorParam_def`, `FoxH.foxHSectorParam_of_nonneg`:
  characteristic sector parameter $\alpha^*$.
* `FoxH.foxHKernel_zero_zero`, `FoxH.foxHKernel_neg`, `FoxH.foxH_inv`,
  `FoxH.foxHKernel_add`, `FoxH.exp_mul_log_mul_foxH`, `FoxH.foxHKernel_div_ofReal`,
  `FoxH.foxH_rpow_ofReal`, `FoxH.foxHKernel_conj_of_im_eq_zero`,
  `FoxH.foxH_conj_of_im_eq_zero`, `FoxH.foxH_im_ofReal_eq_zero_of_nonneg`,
  `FoxH.ofReal_re_foxH_ofReal_of_nonneg`: algebraic symmetries and real-axis reality.
* `FoxH.analyticAt_foxHKernel`, `FoxH.differentiableAt_foxHKernel`,
  `FoxH.exists_norm_foxHKernel_strip_le_exp`, `FoxH.exists_norm_foxHKernel_le_exp`,
  `FoxH.verticalIntegrable_foxHKernel`: holomorphicity and vertical Stirling decay of
  `foxHKernel`.
* `FoxH.analyticOnNhd_foxH`, `FoxH.analyticOnNhd_foxH_of_le_two`,
  `FoxH.analyticOnNhd_real_foxH`, `FoxH.foxH_ofReal_eq_of_strip`,
  `FoxH.hasMellin_foxH_ofReal_of_strip`, `FoxH.mellin_foxH_ofReal_eq_of_strip`: sectorial
  analyticity, contour-shift invariance, and forward Mellin transform of `foxH`.
* `FoxH.foxHKernel_exp_neg`, `FoxH.foxHSectorParam_exp_neg`, `FoxH.foxH_exp_neg`:
  concrete evaluation $H_{0,1}^{1,0}[z \mid - ; (0, 1)] = e^{-z}$ for $w > 0$ and
  $\mathrm{Re}\,z > 0$.
-/

public section

open Filter MeasureTheory Set
open Complex
open scoped Topology ComplexConjugate

namespace FoxH

/-! ### Mellin--Barnes kernel, Fox's $H$-function, and sector parameter -/

section Defs

/-- The Mellin--Barnes Gamma quotient kernel $\Theta(s)$ of Fox's $H$-function $H_{p,q}^{m,n}$,
defined by
$$
\frac{\left(\prod_{j < m} \Gamma(b_j + B_j s)\right)
  \left(\prod_{j < n} \Gamma(1 - a_j - A_j s)\right)}
{\left(\prod_{m \le j} \Gamma(1 - b_j - B_j s)\right)
  \left(\prod_{n \le j} \Gamma(a_j + A_j s)\right)}.
$$ -/
noncomputable def foxHKernel {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℂ) : ℂ :=
  ((∏ j ∈ Finset.univ.filter (·.1 < m), Gamma (b j + B j * s)) *
    (∏ j ∈ Finset.univ.filter (·.1 < n), Gamma (1 - a j - A j * s))) /
  ((∏ j ∈ Finset.univ.filter (m ≤ ·.1), Gamma (1 - b j - B j * s)) *
    (∏ j ∈ Finset.univ.filter (n ≤ ·.1), Gamma (a j + A j * s)))

/-- Function-level unfolding equation for `FoxH.foxHKernel`. -/
theorem foxHKernel_def {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) :
    foxHKernel m n a A b B = fun s ↦
      ((∏ j ∈ Finset.univ.filter (·.1 < m), Gamma (b j + B j * s)) *
        (∏ j ∈ Finset.univ.filter (·.1 < n), Gamma (1 - a j - A j * s))) /
      ((∏ j ∈ Finset.univ.filter (m ≤ ·.1), Gamma (1 - b j - B j * s)) *
        (∏ j ∈ Finset.univ.filter (n ≤ ·.1), Gamma (a j + A j * s))) := by
  rfl

/-- Pointwise evaluation of `FoxH.foxHKernel`. -/
@[simp, grind =]
theorem foxHKernel_apply {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℂ) :
    foxHKernel m n a A b B s =
      ((∏ j ∈ Finset.univ.filter (·.1 < m), Gamma (b j + B j * s)) *
        (∏ j ∈ Finset.univ.filter (·.1 < n), Gamma (1 - a j - A j * s))) /
      ((∏ j ∈ Finset.univ.filter (m ≤ ·.1), Gamma (1 - b j - B j * s)) *
        (∏ j ∈ Finset.univ.filter (n ≤ ·.1), Gamma (a j + A j * s))) := by
  rfl

/-- Fox's $H$-function $H_{p,q}^{m,n}(z)$ integrated along the vertical Mellin--Barnes line
$\mathrm{Re}\,s = w$, defined via the principal-branch complex inverse Mellin integral
`MeasureTheory.holomorphicMellinInv w (foxHKernel m n a A b B) z`. When the vertical integrand is
not Bochner-integrable, the integral vanishes under Bochner totalization. -/
noncomputable def foxH {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (w : ℝ) (z : ℂ) : ℂ :=
  MeasureTheory.holomorphicMellinInv w (foxHKernel m n a A b B) z

/-- Function-level unfolding equation for `FoxH.foxH`. -/
theorem foxH_def {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (w : ℝ) :
    foxH m n a A b B w = MeasureTheory.holomorphicMellinInv w (foxHKernel m n a A b B) := by
  rfl

/-- Pointwise evaluation of `FoxH.foxH` via `MeasureTheory.holomorphicMellinInv`. -/
@[simp, grind =]
theorem foxH_apply {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (w : ℝ) (z : ℂ) :
    foxH m n a A b B w z = MeasureTheory.holomorphicMellinInv w (foxHKernel m n a A b B) z := by
  rfl

/-- Evaluation of `FoxH.foxH` at `z = 0`, where `Complex.log 0 = 0` reduces the principal-branch
exponential factor to `1`. -/
theorem foxH_zero {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (w : ℝ) :
    foxH m n a A b B w 0 =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, foxHKernel m n a A b B ((w : ℂ) + (t : ℂ) * I) := by
  rw [foxH_apply, MeasureTheory.holomorphicMellinInv_apply]
  simp

/-- On the positive real half-line `0 < x`, `FoxH.foxH m n a A b B w (x : ℂ)` coincides with
Mathlib's inverse Mellin transform `mellinInv w (foxHKernel m n a A b B) x`. -/
theorem foxH_ofReal_eq_mellinInv {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (w : ℝ) {x : ℝ} (hx : 0 < x) :
    foxH m n a A b B w (x : ℂ) = mellinInv w (foxHKernel m n a A b B) x :=
  MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv w (foxHKernel m n a A b B) hx

/-- Characteristic exponential-decay sector parameter $\alpha^*$ of $H_{p,q}^{m,n}$, governing the
vertical Stirling decay $|\Theta(\sigma + it)| \lesssim |t|^\mu e^{-\frac{\pi}{2}\alpha^* |t|}$ and
the sector $|\arg z| < \frac{\pi}{2}\alpha^*$ of holomorphic continuation. -/
noncomputable def foxHSectorParam {p q : ℕ} (m n : ℕ) (A : Fin p → ℝ) (B : Fin q → ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (·.1 < m), |B j|) +
    (∑ j ∈ Finset.univ.filter (·.1 < n), |A j|) -
    (∑ j ∈ Finset.univ.filter (m ≤ ·.1), |B j|) -
    (∑ j ∈ Finset.univ.filter (n ≤ ·.1), |A j|)

/-- Definitional unfolding of `FoxH.foxHSectorParam`. -/
theorem foxHSectorParam_def {p q : ℕ} (m n : ℕ) (A : Fin p → ℝ) (B : Fin q → ℝ) :
    foxHSectorParam m n A B =
      (∑ j ∈ Finset.univ.filter (·.1 < m), |B j|) +
        (∑ j ∈ Finset.univ.filter (·.1 < n), |A j|) -
        (∑ j ∈ Finset.univ.filter (m ≤ ·.1), |B j|) -
        (∑ j ∈ Finset.univ.filter (n ≤ ·.1), |A j|) := by
  rfl

/-- Under the classical nonnegativity hypotheses `0 ≤ A j` and `0 ≤ B j`, `FoxH.foxHSectorParam`
drops the absolute values on the scaling parameters. -/
theorem foxHSectorParam_of_nonneg {p q : ℕ} (m n : ℕ) {A : Fin p → ℝ} {B : Fin q → ℝ}
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j) :
    foxHSectorParam m n A B =
      (∑ j ∈ Finset.univ.filter (·.1 < m), B j) +
        (∑ j ∈ Finset.univ.filter (·.1 < n), A j) -
        (∑ j ∈ Finset.univ.filter (m ≤ ·.1), B j) -
        (∑ j ∈ Finset.univ.filter (n ≤ ·.1), A j) := by
  rw [foxHSectorParam_def]
  rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hB j),
    Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hA j),
    Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hB j),
    Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hA j)]

end Defs

/-! ### Algebraic, scaling, and conjugation symmetries -/

section Symmetries

/-- Empty-parameter base case: for `p = q = 0`, `foxHKernel m n ![] ![] ![] ![] s = 1`. -/
theorem foxHKernel_zero_zero (m n : ℕ) (s : ℂ) :
    foxHKernel m n ![] ![] ![] ![] s = 1 := by
  simp [foxHKernel_apply]

/-- Reflection of the Mellin variable $s \mapsto -s$ exchanges $(m, n, p, q)$ with $(n, m, q, p)$
and sends $(a_j, b_j)$ to $(1 - b_j, 1 - a_j)$. -/
theorem foxHKernel_neg {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℂ) :
    foxHKernel m n a A b B (-s) =
      foxHKernel n m (fun j ↦ 1 - b j) B (fun j ↦ 1 - a j) A s := by
  simp only [foxHKernel_apply]
  have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m), Gamma (b j + B j * (-s))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m), Gamma (1 - (1 - b j) - B j * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < n), Gamma (1 - a j - A j * (-s))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < n), Gamma (1 - a j + A j * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have h3 : (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1), Gamma (1 - b j - B j * (-s))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1), Gamma (1 - b j + B j * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have h4 : (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.1), Gamma (a j + A j * (-s))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.1), Gamma (1 - (1 - a j) - A j * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  rw [h1, h2, h3, h4, mul_comm (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m), _),
    mul_comm (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1), _)]

/-- **Fox $H$ reciprocal identity**: for every $z \in \mathbb{C}$ with $\arg z \ne \pi$ (including
all of `Complex.slitPlane` and $z = 0$), evaluating $H_{p,q}^{m,n}$ at $z^{-1}$ along
$\mathrm{Re}\,s = w$ equals $H_{q,p}^{n,m}$ at $z$ along $\mathrm{Re}\,s = -w$ with reflected
parameters $(1 - b_j, B_j)$ and $(1 - a_j, A_j)$. -/
theorem foxH_inv {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (w : ℝ) {z : ℂ} (hz : z.arg ≠ Real.pi) :
    foxH m n a A b B w z⁻¹ =
      foxH n m (fun j ↦ 1 - b j) B (fun j ↦ 1 - a j) A (-w) z := by
  rw [foxH_apply, foxH_apply, MeasureTheory.holomorphicMellinInv_apply,
    MeasureTheory.holomorphicMellinInv_apply, log_inv z hz]
  simp only [smul_eq_mul]
  congr 1
  rw [← integral_neg_eq_self (f := fun t : ℝ ↦
    exp (-((w : ℂ) + (t : ℂ) * I) * -log z) *
      foxHKernel m n a A b B ((w : ℂ) + (t : ℂ) * I))]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hs : (w : ℂ) + ((-t : ℝ) : ℂ) * I = -(((-w : ℝ) : ℂ) + (t : ℂ) * I) := by
    push_cast; ring
  have hexp : -(((w : ℂ) + ((-t : ℝ) : ℂ) * I)) * -log z =
      -((((-w : ℝ) : ℂ) + (t : ℂ) * I)) * log z := by
    push_cast; ring
  rw [hexp, hs, foxHKernel_neg]

/-- Translation of the Mellin variable $s \mapsto s + c$ shifts $(a_j, b_j)$ to
$(a_j + A_j c, b_j + B_j c)$. -/
theorem foxHKernel_add {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (s c : ℂ) :
    foxHKernel m n a A b B (s + c) =
      foxHKernel m n (fun j ↦ a j + A j * c) A (fun j ↦ b j + B j * c) B s := by
  simp only [foxHKernel_apply]
  have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m), Gamma (b j + B j * (s + c))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m), Gamma ((b j + B j * c) + B j * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have h2 :
      (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < n), Gamma (1 - a j - A j * (s + c))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < n),
        Gamma (1 - (a j + A j * c) - A j * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have h3 :
      (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1), Gamma (1 - b j - B j * (s + c))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1),
        Gamma (1 - (b j + B j * c) - B j * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have h4 : (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.1), Gamma (a j + A j * (s + c))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.1), Gamma ((a j + A j * c) + A j * s) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  rw [h1, h2, h3, h4]

/-- **Abscissa-shift and power-prefactor identity**: for any real shift `c : ℝ` and `z : ℂ`,
multiplying by $\exp(-c \log z)$ shifts the parameters by $(c A_j, c B_j)$ and translates the
vertical integration line from $w$ to $w + c$. -/
theorem exp_mul_log_mul_foxH {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (w c : ℝ) (z : ℂ) :
    exp (-(c : ℂ) * log z) *
        foxH m n (fun j ↦ a j + A j * c) A (fun j ↦ b j + B j * c) B w z =
      foxH m n a A b B (w + c) z := by
  rw [foxH_apply, foxH_apply, MeasureTheory.holomorphicMellinInv_apply,
    MeasureTheory.holomorphicMellinInv_apply]
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_comm (exp (-(c : ℂ) * log z)) (2 * Real.pi : ℂ)⁻¹, mul_assoc,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hexp : exp (-(c : ℂ) * log z) * exp (-((w : ℂ) + (t : ℂ) * I) * log z) =
      exp (-(((w + c : ℝ) : ℂ) + (t : ℂ) * I) * log z) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have hs : (((w + c : ℝ) : ℂ) + (t : ℂ) * I) = ((w : ℂ) + (t : ℂ) * I) + (c : ℂ) := by
    push_cast; ring
  rw [← mul_assoc, hexp, hs, foxHKernel_add m n a A b B ((w : ℂ) + (t : ℂ) * I) (c : ℂ)]

/-- Scaling the Mellin variable by $1 / c$ ($c \in \mathbb{R}$) divides the real scaling vectors
$(A_j, B_j)$ by $c$. -/
theorem foxHKernel_div_ofReal {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℂ) (c : ℝ) :
    foxHKernel m n a A b B (s / c) =
      foxHKernel m n a (fun j ↦ A j / c) b (fun j ↦ B j / c) s := by
  simp only [foxHKernel_apply, ofReal_div]
  have hB : ∀ j : Fin q, (B j : ℂ) * (s / (c : ℂ)) = (B j : ℂ) / (c : ℂ) * s :=
    fun _ ↦ by ring
  have hA : ∀ j : Fin p, (A j : ℂ) * (s / (c : ℂ)) = (A j : ℂ) / (c : ℂ) * s :=
    fun _ ↦ by ring
  simp only [hA, hB]

/-- **Positive power-dilation identity on $(0, \infty)$**: for $0 < c$ and $0 < x$,
$H_{p,q}^{m,n}(x^c)$ at abscissa $w$ equals $c^{-1} H_{p,q}^{m,n}(x)$ at abscissa $c w$ with
rescaled parameter weights $(A_j / c, B_j / c)$. -/
theorem foxH_rpow_ofReal {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (w : ℝ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    foxH m n a A b B w ((x ^ c : ℝ) : ℂ) =
      (c : ℂ)⁻¹ *
        foxH m n a (fun j ↦ A j / c) b (fun j ↦ B j / c) (c * w) (x : ℂ) := by
  have hx_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have hlog : log ((x ^ c : ℝ) : ℂ) = (c : ℂ) * log (x : ℂ) := by
    rw [← ofReal_log hx_pos.le, Real.log_rpow hx, ofReal_mul, ofReal_log hx.le]
  rw [foxH_apply, foxH_apply, MeasureTheory.holomorphicMellinInv_apply,
    MeasureTheory.holomorphicMellinInv_apply, hlog]
  simp only [smul_eq_mul]
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hsub := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ exp (-(((c * w : ℝ) : ℂ) + (u : ℂ) * I) * log (x : ℂ)) *
      foxHKernel m n a (fun j ↦ A j / c) b (fun j ↦ B j / c)
        (((c * w : ℝ) : ℂ) + (u : ℂ) * I)) c
  rw [abs_inv, abs_of_pos hc, real_smul, ofReal_inv] at hsub
  have hint_eq :
      (∫ t : ℝ, exp (-((w : ℂ) + (t : ℂ) * I) * ((c : ℂ) * log (x : ℂ))) *
        foxHKernel m n a A b B ((w : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, exp (-(((c * w : ℝ) : ℂ) + ((c * t : ℝ) : ℂ) * I) * log (x : ℂ)) *
        foxHKernel m n a (fun j ↦ A j / c) b (fun j ↦ B j / c)
          (((c * w : ℝ) : ℂ) + ((c * t : ℝ) : ℂ) * I) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have hs : (w : ℂ) + (t : ℂ) * I =
        (((c * w : ℝ) : ℂ) + ((c * t : ℝ) : ℂ) * I) / (c : ℂ) := by
      push_cast; field_simp [hc0]
    have hexp : -((w : ℂ) + (t : ℂ) * I) * ((c : ℂ) * log (x : ℂ)) =
        -(((c * w : ℝ) : ℂ) + ((c * t : ℝ) : ℂ) * I) * log (x : ℂ) := by
      push_cast; ring
    rw [hexp, hs, foxHKernel_div_ofReal]
  rw [hint_eq, hsub]
  ring

/-- Schwarz conjugation symmetry of `FoxH.foxHKernel` when all complex shift parameters
$a_j, b_j$ have zero imaginary part: $\Theta(\bar{s}) = \overline{\Theta(s)}$. -/
theorem foxHKernel_conj_of_im_eq_zero {p q : ℕ} (m n : ℕ) {a : Fin p → ℂ} (A : Fin p → ℝ)
    {b : Fin q → ℂ} (B : Fin q → ℝ) (ha : ∀ j, (a j).im = 0) (hb : ∀ j, (b j).im = 0)
    (s : ℂ) :
    foxHKernel m n a A b B (conj s) = conj (foxHKernel m n a A b B s) := by
  simp only [foxHKernel_apply, map_div₀, map_mul, map_prod, ← Gamma_conj]
  have hca : ∀ j, conj (a j) = a j := fun j ↦ conj_eq_iff_im.mpr (ha j)
  have hcb : ∀ j, conj (b j) = b j := fun j ↦ conj_eq_iff_im.mpr (hb j)
  simp only [map_add, map_sub, map_one, map_mul, conj_ofReal, hca, hcb]

/-- Schwarz conjugation symmetry of `FoxH.foxH`: when all $a_j, b_j$ are real and
$\arg z \ne \pi$, $H_{p,q}^{m,n}(\bar{z}) = \overline{H_{p,q}^{m,n}(z)}$. -/
theorem foxH_conj_of_im_eq_zero {p q : ℕ} (m n : ℕ) {a : Fin p → ℂ} (A : Fin p → ℝ)
    {b : Fin q → ℂ} (B : Fin q → ℝ) (ha : ∀ j, (a j).im = 0) (hb : ∀ j, (b j).im = 0)
    (w : ℝ) {z : ℂ} (hz : z.arg ≠ Real.pi) :
    foxH m n a A b B w (conj z) = conj (foxH m n a A b B w z) := by
  rw [foxH_apply, foxH_apply, MeasureTheory.holomorphicMellinInv_apply,
    MeasureTheory.holomorphicMellinInv_apply, log_conj z hz]
  simp only [smul_eq_mul, map_mul, map_inv₀, conj_ofReal, map_ofNat]
  rw [← integral_conj]
  congr 1
  rw [← integral_neg_eq_self (f := fun t : ℝ ↦
    exp (-((w : ℂ) + (t : ℂ) * I) * conj (log z)) *
      foxHKernel m n a A b B ((w : ℂ) + (t : ℂ) * I))]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hs : (w : ℂ) + ((-t : ℝ) : ℂ) * I = conj ((w : ℂ) + (t : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [hs, foxHKernel_conj_of_im_eq_zero m n A B ha hb]
  simp [← exp_conj]

/-- When all parameters $a_j, b_j$ are real, `FoxH.foxH` takes real values (zero imaginary part)
along the nonnegative real axis $x \ge 0$. -/
theorem foxH_im_ofReal_eq_zero_of_nonneg {p q : ℕ} (m n : ℕ) {a : Fin p → ℂ} (A : Fin p → ℝ)
    {b : Fin q → ℂ} (B : Fin q → ℝ) (ha : ∀ j, (a j).im = 0) (hb : ∀ j, (b j).im = 0)
    (w : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (foxH m n a A b B w (x : ℂ)).im = 0 := by
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hx]
    exact Real.pi_pos.ne
  have hconj := foxH_conj_of_im_eq_zero m n A B ha hb w harg
  rw [conj_ofReal] at hconj
  exact conj_eq_iff_im.mp hconj.symm

/-- Real-cast reconstruction of `FoxH.foxH` on $x \ge 0$ when all $a_j, b_j$ have zero imaginary
part: `((foxH m n a A b B w (x : ℂ)).re : ℂ) = foxH m n a A b B w (x : ℂ)`. -/
theorem ofReal_re_foxH_ofReal_of_nonneg {p q : ℕ} (m n : ℕ) {a : Fin p → ℂ} (A : Fin p → ℝ)
    {b : Fin q → ℂ} (B : Fin q → ℝ) (ha : ∀ j, (a j).im = 0) (hb : ∀ j, (b j).im = 0)
    (w : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ((foxH m n a A b B w (x : ℂ)).re : ℂ) = foxH m n a A b B w (x : ℂ) := by
  apply Complex.ext
  · simp only [ofReal_re]
  · rw [ofReal_im, foxH_im_ofReal_eq_zero_of_nonneg m n A B ha hb w hx]

end Symmetries

/-! ### Holomorphicity and vertical Stirling decay of `foxHKernel` -/

section KernelDecay

private lemma foxHKernel_eq_mul_inv_prod {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℂ) :
    foxHKernel m n a A b B s =
      (∏ j ∈ Finset.univ.filter (·.1 < m), Gamma (b j + B j * s)) *
        (∏ j ∈ Finset.univ.filter (·.1 < n), Gamma (1 - a j - A j * s)) *
        (∏ j ∈ Finset.univ.filter (m ≤ ·.1), (Gamma (1 - b j - B j * s))⁻¹) *
        (∏ j ∈ Finset.univ.filter (n ≤ ·.1), (Gamma (a j + A j * s))⁻¹) := by
  rw [foxHKernel_apply, div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  ring

private lemma analyticAt_finset_prod {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) {s : ℂ}
    (hF : ∀ j ∈ S, AnalyticAt ℂ (F j) s) :
    AnalyticAt ℂ (fun z ↦ ∏ j ∈ S, F j z) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) s)
  | @insert i S hi ih =>
    have hmul := (hF i (Finset.mem_insert_self i S)).fun_mul
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
    exact hmul.congr (.of_forall fun z ↦ by dsimp only; rw [Finset.prod_insert hi])

/-- `FoxH.foxHKernel` is complex-analytic at `s` whenever none of the numerator Gamma arguments
$b_j + B_j s$ ($j < m$) or $1 - a_j - A_j s$ ($j < n$) is a nonpositive integer; no pole condition
is needed on the denominator factors because $z \mapsto \Gamma(z)^{-1}$ is entire. -/
theorem analyticAt_foxHKernel {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {s : ℂ}
    (hbm : ∀ j : Fin q, j.1 < m → ∀ k : ℕ, b j + B j * s ≠ -(k : ℂ))
    (han : ∀ j : Fin p, j.1 < n → ∀ k : ℕ, 1 - a j - A j * s ≠ -(k : ℂ)) :
    AnalyticAt ℂ (foxHKernel m n a A b B) s := by
  have heq : foxHKernel m n a A b B = fun z ↦
      (∏ j ∈ Finset.univ.filter (·.1 < m), Gamma (b j + B j * z)) *
        (∏ j ∈ Finset.univ.filter (·.1 < n), Gamma (1 - a j - A j * z)) *
        (∏ j ∈ Finset.univ.filter (m ≤ ·.1), (Gamma (1 - b j - B j * z))⁻¹) *
        (∏ j ∈ Finset.univ.filter (n ≤ ·.1), (Gamma (a j + A j * z))⁻¹) :=
    funext (foxHKernel_eq_mul_inv_prod m n a A b B)
  rw [heq]
  have hinv_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ (Gamma w)⁻¹) univ :=
    differentiable_one_div_Gamma.differentiableOn.analyticOnNhd isOpen_univ
  have hGamma_an : ∀ {w : ℂ}, (∀ k : ℕ, w ≠ -(k : ℂ)) → AnalyticAt ℂ Gamma w := fun {w} hw ↦
    ((hinv_an w (mem_univ w)).inv (inv_ne_zero (Gamma_ne_zero hw))).congr
      (.of_forall fun z ↦ inv_inv (Gamma z))
  have hlin_an : ∀ (c d : ℂ), AnalyticAt ℂ (fun z : ℂ ↦ c + d * z) s := fun c d ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hsub_an : ∀ (c d : ℂ), AnalyticAt ℂ (fun z : ℂ ↦ 1 - c - d * z) s := fun c d ↦
    (analyticAt_const.sub analyticAt_const).sub (analyticAt_const.mul analyticAt_id)
  refine (((analyticAt_finset_prod _ _ fun j hj ↦ ?_).fun_mul
    (analyticAt_finset_prod _ _ fun j hj ↦ ?_)).fun_mul
    (analyticAt_finset_prod _ _ fun j _ ↦ ?_)).fun_mul
    (analyticAt_finset_prod _ _ fun j _ ↦ ?_)
  · exact AnalyticAt.comp (g := Gamma)
      (hGamma_an (hbm j (Finset.mem_filter.mp hj).2)) (hlin_an (b j) (B j))
  · exact AnalyticAt.comp (g := Gamma)
      (hGamma_an (han j (Finset.mem_filter.mp hj).2)) (hsub_an (a j) (A j))
  · exact AnalyticAt.comp (g := fun w : ℂ ↦ (Gamma w)⁻¹)
      (hinv_an _ (mem_univ _)) (hsub_an (b j) (B j))
  · exact AnalyticAt.comp (g := fun w : ℂ ↦ (Gamma w)⁻¹)
      (hinv_an _ (mem_univ _)) (hlin_an (a j) (A j))

/-- `FoxH.foxHKernel` is complex-differentiable at `s` whenever none of the numerator Gamma
arguments $b_j + B_j s$ ($j < m$) or $1 - a_j - A_j s$ ($j < n$) is a nonpositive integer. -/
theorem differentiableAt_foxHKernel {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {s : ℂ}
    (hbm : ∀ j : Fin q, j.1 < m → ∀ k : ℕ, b j + B j * s ≠ -(k : ℂ))
    (han : ∀ j : Fin p, j.1 < n → ∀ k : ℕ, 1 - a j - A j * s ≠ -(k : ℂ)) :
    DifferentiableAt ℂ (foxHKernel m n a A b B) s :=
  (analyticAt_foxHKernel m n a A b B hbm han).differentiableAt

private lemma pow_le_const_mul_exp_of_nonneg (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ N ≤ C * Real.exp (ε * r) := by
  let δ : ℝ := ε / (N + 1 : ℝ)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let K : ℝ := 2 * max 1 δ⁻¹
  have hK : 0 < K := by positivity
  refine ⟨K ^ N, pow_pos hK N, fun r hr ↦ ?_⟩
  have h1 : 1 + r ≤ K * Real.exp (δ * r) := by
    have hle : 1 + r ≤ max 1 δ⁻¹ * (1 + δ * r) := by
      have hm1 : 1 ≤ max 1 δ⁻¹ := le_max_left _ _
      have hm2 : r ≤ max 1 δ⁻¹ * (δ * r) := by
        calc r = δ⁻¹ * (δ * r) := by field_simp [hδ.ne']
          _ ≤ max 1 δ⁻¹ * (δ * r) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith
    have hexp1 : 1 + δ * r ≤ 2 * Real.exp (δ * r) := by
      have ha := Real.add_one_le_exp (δ * r)
      have hb : (1 : ℝ) ≤ Real.exp (δ * r) := Real.one_le_exp (by positivity)
      linarith
    calc 1 + r ≤ max 1 δ⁻¹ * (1 + δ * r) := hle
      _ ≤ max 1 δ⁻¹ * (2 * Real.exp (δ * r)) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = K * Real.exp (δ * r) := by dsimp only [K]; ring
  calc (1 + r) ^ N
      ≤ (K * Real.exp (δ * r)) ^ N := pow_le_pow_left₀ (by positivity) h1 N
    _ = K ^ N * Real.exp ((N : ℝ) * (δ * r)) := by rw [mul_pow, ← Real.exp_nat_mul]
    _ ≤ K ^ N * Real.exp (ε * r) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hN : (N : ℝ) * δ ≤ ε := by
          dsimp only [δ]
          rw [← mul_div_assoc]
          exact div_le_of_le_mul₀ (by positivity) hε.le (by linarith)
        calc (N : ℝ) * (δ * r) = ((N : ℝ) * δ) * r := by ring
          _ ≤ ε * r := mul_le_mul_of_nonneg_right hN hr

private lemma affine_re_mem_Icc {a₀ a₁ : ℝ} (c : ℂ) (k : ℝ) {σ : ℝ} (hσ : σ ∈ Icc a₀ a₁) :
    c.re + k * σ ∈ Icc (min (c.re + k * a₀) (c.re + k * a₁))
      (max (c.re + k * a₀) (c.re + k * a₁)) := by
  rcases le_total 0 k with hk | hk
  · have hlo : c.re + k * a₀ ≤ c.re + k * σ := by nlinarith [hσ.1]
    have hhi : c.re + k * σ ≤ c.re + k * a₁ := by nlinarith [hσ.2]
    exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_right _ _)⟩
  · have hlo : c.re + k * a₁ ≤ c.re + k * σ := by nlinarith [hσ.2]
    have hhi : c.re + k * σ ≤ c.re + k * a₀ := by nlinarith [hσ.1]
    exact ⟨(min_le_right _ _).trans hlo, hhi.trans (le_max_left _ _)⟩

private lemma exists_strip_bound_of_compact_and_tail {a₀ a₁ T₀ rate C_tail : ℝ}
    {f : ℝ × ℝ → ℝ} (hle : a₀ ≤ a₁) (hT₀ : 0 ≤ T₀) (hCt : 0 < C_tail)
    (hf_cont : ContinuousOn f (Icc a₀ a₁ ×ˢ Icc (-T₀) T₀))
    (htail : ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ, T₀ < |t| →
      f (σ, t) ≤ C_tail * Real.exp (rate * |t|)) :
    ∃ C > 0, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ, f (σ, t) ≤ C * Real.exp (rate * |t|) := by
  let K : Set (ℝ × ℝ) := Icc a₀ a₁ ×ˢ Icc (-T₀) T₀
  have hK_ne : K.Nonempty := ⟨(a₀, 0), ⟨le_rfl, hle⟩, ⟨by linarith, hT₀⟩⟩
  let q : ℝ × ℝ → ℝ := fun p ↦ f p / Real.exp (rate * |p.2|)
  have hq_cont : ContinuousOn q K := hf_cont.div
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd.abs)).continuousOn
    (fun _ _ ↦ (Real.exp_pos _).ne')
  obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne hq_cont
  refine ⟨max C_tail (q p_max), lt_max_of_lt_left hCt, fun σ hσ t ↦ ?_⟩
  rcases le_or_gt |t| T₀ with ht_le | ht_gt
  · have hhi : q (σ, t) ≤ q p_max := hp_max ⟨hσ, abs_le.mp ht_le⟩
    exact ((div_le_iff₀ (Real.exp_pos _)).mp hhi).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · exact (htail σ hσ t ht_gt).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

private lemma affine_im_tail_est (c : ℂ) {k t : ℝ} (hk : k ≠ 0)
    (ht : (|c.im| + 1) / |k| < |t|) :
    1 ≤ |c.im + k * t| ∧ |c.im + k * t| ≤ max 1 (|k| + |c.im|) * (1 + |t|) ∧
      |k| * |t| - |c.im| ≤ |c.im + k * t| ∧ |c.im + k * t| ≤ |k| * |t| + |c.im| := by
  have hk_abs : 0 < |k| := abs_pos.mpr hk
  have hkt : |c.im| + 1 < |k| * |t| := by
    have := (div_lt_iff₀ hk_abs).mp ht
    linarith
  have htri_lo : |k| * |t| - |c.im| ≤ |c.im + k * t| := by
    have htri := abs_sub_abs_le_abs_sub (k * t) (-c.im)
    rwa [abs_mul, abs_neg, sub_neg_eq_add, add_comm (k * t) c.im] at htri
  have htri_hi : |c.im + k * t| ≤ |k| * |t| + |c.im| := by
    have htri := abs_add_le c.im (k * t)
    rw [abs_mul] at htri
    linarith
  have hv_hi : |c.im + k * t| ≤ max 1 (|k| + |c.im|) * (1 + |t|) := by
    have h1 : |k| * |t| + |c.im| ≤ (|k| + |c.im|) * (1 + |t|) := by
      nlinarith [abs_nonneg c.im, abs_nonneg k, abs_nonneg t]
    exact htri_hi.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  exact ⟨by linarith, hv_hi, htri_lo, htri_hi⟩

private lemma exists_norm_Gamma_affine_strip_le {a₀ a₁ : ℝ} (hle : a₀ ≤ a₁) (c : ℂ) (k : ℝ)
    (hpole : ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ, ∀ m : ℕ,
      c + (k : ℂ) * ((σ : ℂ) + (t : ℂ) * I) ≠ -(m : ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ,
      ‖Gamma (c + (k : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        C * Real.exp ((-Real.pi / 2 * |k| + ε) * |t|) := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨‖Gamma c‖ + 1, by positivity, fun _ _ t ↦ ?_⟩
    simp only [ofReal_zero, zero_mul, add_zero, abs_zero, mul_zero, zero_add]
    exact (by linarith : ‖Gamma c‖ ≤ (‖Gamma c‖ + 1) * 1).trans
      (mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity))
  let α₀ : ℝ := min (c.re + k * a₀) (c.re + k * a₁)
  let α₁ : ℝ := max (c.re + k * a₀) (c.re + k * a₁)
  obtain ⟨_, c₂, _, hc₂, hstrip⟩ := exists_vertical_strip_Gamma_bounds α₀ α₁
  let N : ℕ := ⌈max 0 (α₁ - 1 / 2)⌉₊
  obtain ⟨Cp, hCp_pos, hCp⟩ := pow_le_const_mul_exp_of_nonneg N hε
  let T₀ : ℝ := (|c.im| + 1) / |k|
  let S_scale : ℝ := max 1 (|k| + |c.im|)
  have hS_pos : 0 < S_scale := lt_max_of_lt_left zero_lt_one
  let C_tail : ℝ := c₂ * S_scale ^ N * Cp * Real.exp (Real.pi / 2 * |c.im|)
  have hf_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ ‖Gamma (c + (k : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * I))‖)
      (Icc a₀ a₁ ×ˢ Icc (-T₀) T₀) := by
    refine ContinuousOn.norm (fun p hp ↦ ?_)
    have hd : DifferentiableAt ℂ Gamma (c + (k : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * I)) :=
      differentiableAt_Gamma _ (hpole p.1 hp.1 p.2)
    have harg_c : Continuous fun r : ℝ × ℝ ↦ c + (k : ℂ) * ((r.1 : ℂ) + (r.2 : ℂ) * I) := by
      fun_prop
    exact (ContinuousAt.comp (g := Gamma)
      (f := fun r : ℝ × ℝ ↦ c + (k : ℂ) * ((r.1 : ℂ) + (r.2 : ℂ) * I))
      hd.continuousAt harg_c.continuousAt).continuousWithinAt
  have hhk : 0 < |k| := abs_pos.mpr hk
  refine exists_strip_bound_of_compact_and_tail (C_tail := C_tail) hle (by positivity)
    (by positivity) hf_cont fun σ hσ t ht_gt ↦ ?_
  obtain ⟨hv_lo, hv_hi, htri_lo, _⟩ := affine_im_tail_est c hk ht_gt
  have hsplit : c + (k : ℂ) * ((σ : ℂ) + (t : ℂ) * I) =
      ((c.re + k * σ : ℝ) : ℂ) + ((c.im + k * t : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hu_mem := affine_re_mem_Icc c k hσ
  have hst := (hstrip (c.re + k * σ) hu_mem (c.im + k * t) hv_lo).2
  have hrpow : |c.im + k * t| ^ (c.re + k * σ - 1 / 2) ≤ (S_scale * (1 + |t|)) ^ N := by
    have hexp_le : c.re + k * σ - 1 / 2 ≤ (N : ℝ) :=
      ((sub_le_sub_right hu_mem.2 _).trans (le_max_right _ _)).trans (Nat.le_ceil _)
    calc |c.im + k * t| ^ (c.re + k * σ - 1 / 2)
        ≤ |c.im + k * t| ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hv_lo hexp_le
      _ = |c.im + k * t| ^ N := Real.rpow_natCast _ N
      _ ≤ (S_scale * (1 + |t|)) ^ N := pow_le_pow_left₀ (abs_nonneg _) hv_hi N
  have hexp_v : Real.exp (-Real.pi * |c.im + k * t| / 2) ≤
      Real.exp (Real.pi / 2 * |c.im|) * Real.exp (-Real.pi / 2 * |k| * |t|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  rw [hsplit]
  calc ‖Gamma (((c.re + k * σ : ℝ) : ℂ) + ((c.im + k * t : ℝ) : ℂ) * I)‖
      ≤ c₂ * (S_scale * (1 + |t|)) ^ N *
          (Real.exp (Real.pi / 2 * |c.im|) * Real.exp (-Real.pi / 2 * |k| * |t|)) :=
        hst.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrpow hc₂.le) hexp_v
          (Real.exp_pos _).le (by positivity))
    _ = (c₂ * S_scale ^ N * Real.exp (Real.pi / 2 * |c.im|)) *
          (1 + |t|) ^ N * Real.exp (-Real.pi / 2 * |k| * |t|) := by rw [mul_pow]; ring
    _ ≤ (c₂ * S_scale ^ N * Real.exp (Real.pi / 2 * |c.im|)) *
          (Cp * Real.exp (ε * |t|)) * Real.exp (-Real.pi / 2 * |k| * |t|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hCp |t| (abs_nonneg t)) (by positivity))
          (Real.exp_pos _).le
    _ = C_tail * Real.exp ((-Real.pi / 2 * |k| + ε) * |t|) := by
        have : C_tail * (Real.exp (ε * |t|) * Real.exp (-Real.pi / 2 * |k| * |t|)) =
            C_tail * Real.exp ((-Real.pi / 2 * |k| + ε) * |t|) := by
          rw [← Real.exp_add]; congr 2; ring
        rw [← this]; dsimp only [C_tail]; ring

private lemma exists_norm_inv_Gamma_affine_strip_le {a₀ a₁ : ℝ} (hle : a₀ ≤ a₁) (c : ℂ) (k : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ,
      ‖(Gamma (c + (k : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ ≤
        C * Real.exp ((Real.pi / 2 * |k| + ε) * |t|) := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨‖(Gamma c)⁻¹‖ + 1, by positivity, fun _ _ t ↦ ?_⟩
    simp only [ofReal_zero, zero_mul, add_zero, abs_zero, mul_zero, zero_add]
    exact (by linarith : ‖(Gamma c)⁻¹‖ ≤ (‖(Gamma c)⁻¹‖ + 1) * 1).trans
      (mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity))
  let α₀ : ℝ := min (c.re + k * a₀) (c.re + k * a₁)
  let α₁ : ℝ := max (c.re + k * a₀) (c.re + k * a₁)
  obtain ⟨c₁, _, hc₁, _, hstrip⟩ := exists_vertical_strip_Gamma_bounds α₀ α₁
  let N : ℕ := ⌈max 0 (1 / 2 - α₀)⌉₊
  obtain ⟨Cp, hCp_pos, hCp⟩ := pow_le_const_mul_exp_of_nonneg N hε
  let T₀ : ℝ := (|c.im| + 1) / |k|
  let S_scale : ℝ := max 1 (|k| + |c.im|)
  have hS_pos : 0 < S_scale := lt_max_of_lt_left zero_lt_one
  let C_tail : ℝ := c₁⁻¹ * S_scale ^ N * Cp * Real.exp (Real.pi / 2 * |c.im|)
  have hf_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ ‖(Gamma (c + (k : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * I)))⁻¹‖)
      (Icc a₀ a₁ ×ˢ Icc (-T₀) T₀) :=
    (differentiable_one_div_Gamma.continuous.comp (by fun_prop)).norm.continuousOn
  have hhk : 0 < |k| := abs_pos.mpr hk
  refine exists_strip_bound_of_compact_and_tail (C_tail := C_tail) hle (by positivity)
    (by positivity) hf_cont fun σ hσ t ht_gt ↦ ?_
  obtain ⟨hv_lo, hv_hi, _, htri_hi⟩ := affine_im_tail_est c hk ht_gt
  have hsplit : c + (k : ℂ) * ((σ : ℂ) + (t : ℂ) * I) =
      ((c.re + k * σ : ℝ) : ℂ) + ((c.im + k * t : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hu_mem := affine_re_mem_Icc c k hσ
  have hst := (hstrip (c.re + k * σ) hu_mem (c.im + k * t) hv_lo).1
  have hv_pos : 0 < |c.im + k * t| := by linarith
  have hinv_le : ‖(Gamma (((c.re + k * σ : ℝ) : ℂ) + ((c.im + k * t : ℝ) : ℂ) * I))⁻¹‖ ≤
      c₁⁻¹ * |c.im + k * t| ^ (1 / 2 - (c.re + k * σ)) *
        Real.exp (Real.pi * |c.im + k * t| / 2) := by
    rw [norm_inv]
    have hpos_lo : 0 < c₁ * |c.im + k * t| ^ (c.re + k * σ - 1 / 2) *
        Real.exp (-Real.pi * |c.im + k * t| / 2) :=
      mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hv_pos _)) (Real.exp_pos _)
    refine (inv_anti₀ hpos_lo hst).trans_eq ?_
    rw [mul_inv, mul_inv, ← Real.rpow_neg hv_pos.le,
      show -(c.re + k * σ - 1 / 2) = 1 / 2 - (c.re + k * σ) by ring,
      ← Real.exp_neg, show -(-Real.pi * |c.im + k * t| / 2) =
        Real.pi * |c.im + k * t| / 2 by ring]
  have hrpow : |c.im + k * t| ^ (1 / 2 - (c.re + k * σ)) ≤ (S_scale * (1 + |t|)) ^ N := by
    have hexp_le : 1 / 2 - (c.re + k * σ) ≤ (N : ℝ) :=
      ((sub_le_sub_left hu_mem.1 _).trans (le_max_right _ _)).trans (Nat.le_ceil _)
    calc |c.im + k * t| ^ (1 / 2 - (c.re + k * σ))
        ≤ |c.im + k * t| ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hv_lo hexp_le
      _ = |c.im + k * t| ^ N := Real.rpow_natCast _ N
      _ ≤ (S_scale * (1 + |t|)) ^ N := pow_le_pow_left₀ (abs_nonneg _) hv_hi N
  have hexp_v : Real.exp (Real.pi * |c.im + k * t| / 2) ≤
      Real.exp (Real.pi / 2 * |c.im|) * Real.exp (Real.pi / 2 * |k| * |t|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  rw [hsplit]
  calc ‖(Gamma (((c.re + k * σ : ℝ) : ℂ) + ((c.im + k * t : ℝ) : ℂ) * I))⁻¹‖
      ≤ c₁⁻¹ * (S_scale * (1 + |t|)) ^ N *
          (Real.exp (Real.pi / 2 * |c.im|) * Real.exp (Real.pi / 2 * |k| * |t|)) :=
        hinv_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrpow (by positivity)) hexp_v
          (Real.exp_pos _).le (by positivity))
    _ = (c₁⁻¹ * S_scale ^ N * Real.exp (Real.pi / 2 * |c.im|)) *
          (1 + |t|) ^ N * Real.exp (Real.pi / 2 * |k| * |t|) := by rw [mul_pow]; ring
    _ ≤ (c₁⁻¹ * S_scale ^ N * Real.exp (Real.pi / 2 * |c.im|)) *
          (Cp * Real.exp (ε * |t|)) * Real.exp (Real.pi / 2 * |k| * |t|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hCp |t| (abs_nonneg t)) (by positivity))
          (Real.exp_pos _).le
    _ = C_tail * Real.exp ((Real.pi / 2 * |k| + ε) * |t|) := by
        have : C_tail * (Real.exp (ε * |t|) * Real.exp (Real.pi / 2 * |k| * |t|)) =
            C_tail * Real.exp ((Real.pi / 2 * |k| + ε) * |t|) := by
          rw [← Real.exp_add]; congr 2; ring
        rw [← this]; dsimp only [C_tail]; ring

private lemma prod_norm_le_exp_sum {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ → ℂ)
    (r : ι → ℝ) {a₀ a₁ : ℝ}
    (hF : ∀ j ∈ S, ∃ C > 0, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ,
      ‖F j σ t‖ ≤ C * Real.exp (r j * |t|)) :
    ∃ C > 0, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ,
      ‖∏ j ∈ S, F j σ t‖ ≤ C * Real.exp ((∑ j ∈ S, r j) * |t|) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, fun _ _ _ ↦ by simp⟩
  | @insert i S hi ih =>
    obtain ⟨Ci, hCi, hbi⟩ := hF i (Finset.mem_insert_self i S)
    obtain ⟨CS, hCS, hbS⟩ := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    refine ⟨Ci * CS, mul_pos hCi hCS, fun σ hσ t ↦ ?_⟩
    rw [Finset.prod_insert hi, norm_mul, Finset.sum_insert hi]
    calc ‖F i σ t‖ * ‖∏ j ∈ S, F j σ t‖
        ≤ (Ci * Real.exp (r i * |t|)) * (CS * Real.exp ((∑ j ∈ S, r j) * |t|)) :=
          mul_le_mul (hbi σ hσ t) (hbS σ hσ t) (norm_nonneg _) (by positivity)
      _ = (Ci * CS) * (Real.exp (r i * |t|) * Real.exp ((∑ j ∈ S, r j) * |t|)) := by ring
      _ = (Ci * CS) * Real.exp ((r i + ∑ j ∈ S, r j) * |t|) := by
          rw [← Real.exp_add, add_mul]

/-- **Uniform vertical-strip Stirling exponential bound for `FoxH.foxHKernel`**: on any compact
abscissa interval $[a_0, a_1]$ where the numerator Gamma factors avoid nonpositive integers, for
every angle $\theta_0 < \frac{\pi}{2}\alpha^*$ ($\alpha^* = \mathrm{foxHSectorParam}\,m\,n\,A\,B$),
there exists $M > 0$ such that
$\|\Theta(\sigma + it)\| \le M \exp(-\theta_0 |t|)$ for all $\sigma \in [a_0, a_1]$ and
$t \in \mathbb{R}$. -/
theorem exists_norm_foxHKernel_strip_le_exp {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {a₀ a₁ θ₀ : ℝ}
    (hθ : θ₀ < Real.pi / 2 * foxHSectorParam m n A B)
    (hbm : ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ, ∀ j : Fin q, j.1 < m → ∀ k : ℕ,
      b j + B j * ((σ : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ))
    (han : ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ, ∀ j : Fin p, j.1 < n → ∀ k : ℕ,
      1 - a j - A j * ((σ : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ)) :
    ∃ M > 0, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ,
      ‖foxHKernel m n a A b B ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  rcases lt_or_ge a₁ a₀ with hlt | hle
  · exact ⟨1, one_pos, fun _ hσ _ ↦ absurd (hσ.1.trans hσ.2) (not_le.mpr hlt)⟩
  let Δ : ℝ := Real.pi / 2 * foxHSectorParam m n A B - θ₀
  have hΔ : 0 < Δ := sub_pos.mpr hθ
  let ε : ℝ := Δ / (p + q + 1 : ℝ)
  have hε : 0 < ε := div_pos hΔ (by positivity)
  let S₁ := Finset.univ.filter (fun j : Fin q ↦ j.1 < m)
  let S₂ := Finset.univ.filter (fun j : Fin p ↦ j.1 < n)
  let S₃ := Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1)
  let S₄ := Finset.univ.filter (fun j : Fin p ↦ n ≤ j.1)
  obtain ⟨C₁, hC₁, hb₁⟩ := prod_norm_le_exp_sum S₁
    (fun j σ t ↦ Gamma (b j + B j * ((σ : ℂ) + (t : ℂ) * I)))
    (fun j ↦ -Real.pi / 2 * |B j| + ε) (a₀ := a₀) (a₁ := a₁)
    (fun j hj ↦ exists_norm_Gamma_affine_strip_le hle (b j) (B j)
      (fun σ hσ t k ↦ hbm σ hσ t j (Finset.mem_filter.mp hj).2 k) hε)
  obtain ⟨C₂, hC₂, hb₂⟩ := prod_norm_le_exp_sum S₂
    (fun j σ t ↦ Gamma (1 - a j - A j * ((σ : ℂ) + (t : ℂ) * I)))
    (fun j ↦ -Real.pi / 2 * |A j| + ε) (a₀ := a₀) (a₁ := a₁)
    (fun j hj ↦ by
      obtain ⟨C, hC, hb⟩ := exists_norm_Gamma_affine_strip_le hle (1 - a j) (-A j)
        (fun σ hσ t k ↦ by
          have heq : (1 - a j) + ((-A j : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * I) =
              1 - a j - A j * ((σ : ℂ) + (t : ℂ) * I) := by push_cast; ring
          rw [heq]
          exact han σ hσ t j (Finset.mem_filter.mp hj).2 k) hε
      refine ⟨C, hC, fun σ hσ t ↦ ?_⟩
      have heq : (1 - a j) + ((-A j : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * I) =
          1 - a j - A j * ((σ : ℂ) + (t : ℂ) * I) := by push_cast; ring
      simpa only [heq, abs_neg] using hb σ hσ t)
  obtain ⟨C₃, hC₃, hb₃⟩ := prod_norm_le_exp_sum S₃
    (fun j σ t ↦ (Gamma (1 - b j - B j * ((σ : ℂ) + (t : ℂ) * I)))⁻¹)
    (fun j ↦ Real.pi / 2 * |B j| + ε) (a₀ := a₀) (a₁ := a₁)
    (fun j _ ↦ by
      obtain ⟨C, hC, hb⟩ := exists_norm_inv_Gamma_affine_strip_le hle (1 - b j) (-B j) hε
      refine ⟨C, hC, fun σ hσ t ↦ ?_⟩
      have heq : (1 - b j) + ((-B j : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * I) =
          1 - b j - B j * ((σ : ℂ) + (t : ℂ) * I) := by push_cast; ring
      simpa only [heq, abs_neg] using hb σ hσ t)
  obtain ⟨C₄, hC₄, hb₄⟩ := prod_norm_le_exp_sum S₄
    (fun j σ t ↦ (Gamma (a j + A j * ((σ : ℂ) + (t : ℂ) * I)))⁻¹)
    (fun j ↦ Real.pi / 2 * |A j| + ε) (a₀ := a₀) (a₁ := a₁)
    (fun j _ ↦ exists_norm_inv_Gamma_affine_strip_le hle (a j) (A j) hε)
  refine ⟨C₁ * C₂ * C₃ * C₄, by positivity, fun σ hσ t ↦ ?_⟩
  rw [foxHKernel_eq_mul_inv_prod, norm_mul, norm_mul, norm_mul]
  have hcard_q : S₁.card + S₃.card = q := by
    have hdisj : Disjoint S₁ S₃ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le.mpr h1 h2
    have hunion : S₁ ∪ S₃ = Finset.univ := by
      ext j
      simp only [S₁, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge j.1 m
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hcard_p : S₂.card + S₄.card = p := by
    have hdisj : Disjoint S₂ S₄ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le.mpr h1 h2
    have hunion : S₂ ∪ S₄ = Finset.univ := by
      ext j
      simp only [S₂, S₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge j.1 n
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hsum_rate :
      (∑ j ∈ S₁, (-Real.pi / 2 * |B j| + ε)) +
        (∑ j ∈ S₂, (-Real.pi / 2 * |A j| + ε)) +
        (∑ j ∈ S₃, (Real.pi / 2 * |B j| + ε)) +
        (∑ j ∈ S₄, (Real.pi / 2 * |A j| + ε)) ≤ -θ₀ := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hcards : ((S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) + (S₄.card : ℝ)) * ε ≤ Δ := by
      have hcq : (S₁.card : ℝ) + (S₃.card : ℝ) = q := by exact_mod_cast hcard_q
      have hcp : (S₂.card : ℝ) + (S₄.card : ℝ) = p := by exact_mod_cast hcard_p
      have htot : (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) + (S₄.card : ℝ) = p + q := by
        linarith
      rw [htot]
      dsimp only [ε]
      rw [← mul_div_assoc]
      exact div_le_of_le_mul₀ (by positivity) hΔ.le (by linarith)
    have hsec := foxHSectorParam_def m n A B
    dsimp only [S₁, S₂, S₃, S₄, Δ] at hcards ⊢
    rw [hsec] at hcards
    linarith
  calc ‖∏ j ∈ S₁, Gamma (b j + B j * ((σ : ℂ) + (t : ℂ) * I))‖ *
        ‖∏ j ∈ S₂, Gamma (1 - a j - A j * ((σ : ℂ) + (t : ℂ) * I))‖ *
        ‖∏ j ∈ S₃, (Gamma (1 - b j - B j * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ *
        ‖∏ j ∈ S₄, (Gamma (a j + A j * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖
      ≤ (C₁ * Real.exp ((∑ j ∈ S₁, (-Real.pi / 2 * |B j| + ε)) * |t|)) *
          (C₂ * Real.exp ((∑ j ∈ S₂, (-Real.pi / 2 * |A j| + ε)) * |t|)) *
          (C₃ * Real.exp ((∑ j ∈ S₃, (Real.pi / 2 * |B j| + ε)) * |t|)) *
          (C₄ * Real.exp ((∑ j ∈ S₄, (Real.pi / 2 * |A j| + ε)) * |t|)) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul (hb₁ σ hσ t) (hb₂ σ hσ t)
          (norm_nonneg _) (by positivity)) (hb₃ σ hσ t) (norm_nonneg _) (by positivity))
          (hb₄ σ hσ t) (norm_nonneg _) (by positivity)
    _ = (C₁ * C₂ * C₃ * C₄) * Real.exp (((∑ j ∈ S₁, (-Real.pi / 2 * |B j| + ε)) +
          (∑ j ∈ S₂, (-Real.pi / 2 * |A j| + ε)) +
          (∑ j ∈ S₃, (Real.pi / 2 * |B j| + ε)) +
          (∑ j ∈ S₄, (Real.pi / 2 * |A j| + ε))) * |t|) := by
        have hmul : Real.exp ((∑ j ∈ S₁, (-Real.pi / 2 * |B j| + ε)) * |t|) *
            Real.exp ((∑ j ∈ S₂, (-Real.pi / 2 * |A j| + ε)) * |t|) *
            Real.exp ((∑ j ∈ S₃, (Real.pi / 2 * |B j| + ε)) * |t|) *
            Real.exp ((∑ j ∈ S₄, (Real.pi / 2 * |A j| + ε)) * |t|) =
            Real.exp (((∑ j ∈ S₁, (-Real.pi / 2 * |B j| + ε)) +
              (∑ j ∈ S₂, (-Real.pi / 2 * |A j| + ε)) +
              (∑ j ∈ S₃, (Real.pi / 2 * |B j| + ε)) +
              (∑ j ∈ S₄, (Real.pi / 2 * |A j| + ε))) * |t|) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc _ = (C₁ * C₂ * C₃ * C₄) *
            (Real.exp ((∑ j ∈ S₁, (-Real.pi / 2 * |B j| + ε)) * |t|) *
              Real.exp ((∑ j ∈ S₂, (-Real.pi / 2 * |A j| + ε)) * |t|) *
              Real.exp ((∑ j ∈ S₃, (Real.pi / 2 * |B j| + ε)) * |t|) *
              Real.exp ((∑ j ∈ S₄, (Real.pi / 2 * |A j| + ε)) * |t|)) := by ring
          _ = _ := by rw [hmul]
    _ ≤ (C₁ * C₂ * C₃ * C₄) * Real.exp (-θ₀ * |t|) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum_rate (abs_nonneg t)))
          (by positivity)

/-- Single-line specialization of `FoxH.exists_norm_foxHKernel_strip_le_exp` at abscissa `w`. -/
theorem exists_norm_foxHKernel_le_exp {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {w θ₀ : ℝ}
    (hθ : θ₀ < Real.pi / 2 * foxHSectorParam m n A B)
    (hbm : ∀ t : ℝ, ∀ j : Fin q, j.1 < m → ∀ k : ℕ,
      b j + B j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ))
    (han : ∀ t : ℝ, ∀ j : Fin p, j.1 < n → ∀ k : ℕ,
      1 - a j - A j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ)) :
    ∃ M > 0, ∀ t : ℝ,
      ‖foxHKernel m n a A b B ((w : ℂ) + (t : ℂ) * I)‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  obtain ⟨M, hM, h⟩ := exists_norm_foxHKernel_strip_le_exp m n a A b B hθ
    (a₀ := w) (a₁ := w)
    (fun σ hσ t j hj k ↦ by rw [le_antisymm hσ.2 hσ.1]; exact hbm t j hj k)
    (fun σ hσ t j hj k ↦ by rw [le_antisymm hσ.2 hσ.1]; exact han t j hj k)
  exact ⟨M, hM, h w (left_mem_Icc.mpr le_rfl)⟩

private lemma continuous_foxHKernel_vertical {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {w : ℝ}
    (hbm : ∀ t : ℝ, ∀ j : Fin q, j.1 < m → ∀ k : ℕ,
      b j + B j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ))
    (han : ∀ t : ℝ, ∀ j : Fin p, j.1 < n → ∀ k : ℕ,
      1 - a j - A j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ)) :
    Continuous (fun t : ℝ ↦ foxHKernel m n a A b B ((w : ℂ) + (t : ℂ) * I)) :=
  continuous_iff_continuousAt.mpr fun t ↦ by
    have harg : Continuous (fun u : ℝ ↦ (w : ℂ) + (u : ℂ) * I) := by fun_prop
    exact ContinuousAt.comp (g := foxHKernel m n a A b B)
      (f := fun u : ℝ ↦ (w : ℂ) + (u : ℂ) * I)
      (differentiableAt_foxHKernel m n a A b B (hbm t) (han t)).continuousAt harg.continuousAt

/-- **Vertical integrability of `FoxH.foxHKernel`**: when `0 < foxHSectorParam m n A B` and
the vertical line $\mathrm{Re}\,s = w$ avoids numerator Gamma poles, `foxHKernel m n a A b B` is
vertically integrable at `w`. -/
theorem verticalIntegrable_foxHKernel {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {w : ℝ}
    (hsec : 0 < foxHSectorParam m n A B)
    (hbm : ∀ t : ℝ, ∀ j : Fin q, j.1 < m → ∀ k : ℕ,
      b j + B j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ))
    (han : ∀ t : ℝ, ∀ j : Fin p, j.1 < n → ∀ k : ℕ,
      1 - a j - A j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ)) :
    VerticalIntegrable (foxHKernel m n a A b B) w := by
  let θ₀ : ℝ := Real.pi / 4 * foxHSectorParam m n A B
  have hθ₀_pos : 0 < θ₀ := mul_pos (div_pos Real.pi_pos (by norm_num)) hsec
  have hθ₀_lt : θ₀ < Real.pi / 2 * foxHSectorParam m n A B := by
    dsimp only [θ₀]; nlinarith [Real.pi_pos]
  obtain ⟨M, _, hM⟩ := exists_norm_foxHKernel_le_exp m n a A b B hθ₀_lt hbm han
  have hint1 : Integrable (fun t : ℝ ↦ foxHKernel m n a A b B ((w : ℂ) + (t : ℂ) * I)) volume := by
    simpa only [log_one, mul_zero, exp_zero, one_smul] using
      MeasureTheory.integrable_holomorphicMellinInv_integrand_of_exp_decay
        (c := w) (M := M) (θ₀ := θ₀) (φ := foxHKernel m n a A b B) (z := 1)
        (continuous_foxHKernel_vertical m n a A b B hbm han).aestronglyMeasurable hM
        one_ne_zero (by simpa using hθ₀_pos)
  exact hint1

end KernelDecay

/-! ### Sectorial holomorphic continuation, contour shifting, and Mellin transform -/

section SectorAndContour

/-- **Sectorial holomorphic continuation of `FoxH.foxH`**: when the vertical line
$\mathrm{Re}\,s = w$ avoids numerator Gamma poles, `foxH m n a A b B w` is complex-analytic on the
principal-branch sector
$\{z \in \mathrm{slitPlane} : |\arg z| < \frac{\pi}{2}\mathrm{foxHSectorParam}\,m\,n\,A\,B\}$. -/
theorem analyticOnNhd_foxH {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {w : ℝ}
    (hbm : ∀ t : ℝ, ∀ j : Fin q, j.1 < m → ∀ k : ℕ,
      b j + B j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ))
    (han : ∀ t : ℝ, ∀ j : Fin p, j.1 < n → ∀ k : ℕ,
      1 - a j - A j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ)) :
    AnalyticOnNhd ℂ (foxH m n a A b B w)
      {z : ℂ | z ∈ slitPlane ∧ |z.arg| < Real.pi / 2 * foxHSectorParam m n A B} := by
  rintro z₀ ⟨hz₀_slit, hz₀_arg⟩
  let θ₀ : ℝ := (|z₀.arg| + Real.pi / 2 * foxHSectorParam m n A B) / 2
  have hθ₀_lt : θ₀ < Real.pi / 2 * foxHSectorParam m n A B := by dsimp only [θ₀]; linarith
  have hz₀_θ₀ : |z₀.arg| < θ₀ := by dsimp only [θ₀]; linarith
  obtain ⟨M, _, hM⟩ := exists_norm_foxHKernel_le_exp m n a A b B hθ₀_lt hbm han
  rw [foxH_def]
  exact MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay
    (continuous_foxHKernel_vertical m n a A b B hbm han).aestronglyMeasurable hM
    z₀ ⟨hz₀_slit, hz₀_θ₀⟩

/-- When `foxHSectorParam m n A B ≤ 2`, the open sector
$\{z \ne 0 : |\arg z| < \frac{\pi}{2}\mathrm{foxHSectorParam}\,m\,n\,A\,B\}$ automatically lies in
`Complex.slitPlane`, so `foxH m n a A b B w` is complex-analytic there. -/
theorem analyticOnNhd_foxH_of_le_two {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {w : ℝ}
    (hsec : foxHSectorParam m n A B ≤ 2)
    (hbm : ∀ t : ℝ, ∀ j : Fin q, j.1 < m → ∀ k : ℕ,
      b j + B j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ))
    (han : ∀ t : ℝ, ∀ j : Fin p, j.1 < n → ∀ k : ℕ,
      1 - a j - A j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ)) :
    AnalyticOnNhd ℂ (foxH m n a A b B w)
      {z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi / 2 * foxHSectorParam m n A B} := by
  refine (analyticOnNhd_foxH m n a A b B hbm han).mono fun z ⟨hz0, harg⟩ ↦ ⟨?_, harg⟩
  exact mem_slitPlane_iff_arg.mpr
    ⟨((le_abs_self z.arg).trans_lt (harg.trans_le (by nlinarith [Real.pi_pos]))).ne, hz0⟩

/-- Real analyticity of $x \mapsto H_{p,q}^{m,n}(x)$ on $(0, \infty)$ when
`0 < foxHSectorParam m n A B` and the vertical line $\mathrm{Re}\,s = w$ avoids numerator Gamma
poles. -/
theorem analyticOnNhd_real_foxH {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {w : ℝ}
    (hsec : 0 < foxHSectorParam m n A B)
    (hbm : ∀ t : ℝ, ∀ j : Fin q, j.1 < m → ∀ k : ℕ,
      b j + B j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ))
    (han : ∀ t : ℝ, ∀ j : Fin p, j.1 < n → ∀ k : ℕ,
      1 - a j - A j * ((w : ℂ) + (t : ℂ) * I) ≠ -(k : ℂ)) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ foxH m n a A b B w (x : ℂ)) (Ioi 0) :=
  MeasureTheory.analyticOnNhd_real_of_analyticOnNhd_complex
    (analyticOnNhd_foxH m n a A b B hbm han)
    (fun x hx ↦ ⟨ofReal_mem_slitPlane.mpr hx, by
      rw [arg_ofReal_of_nonneg hx.le, abs_zero]
      exact mul_pos (div_pos Real.pi_pos two_pos) hsec⟩)
    (fun _ _ ↦ rfl)

private lemma strip_horiz_decay_foxHKernel {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {α₀ α₁ σ₁ σ₂ : ℝ}
    (hsec : 0 < foxHSectorParam m n A B)
    (hσ₁ : α₀ < σ₁) (hσ₂ : σ₂ < α₁)
    (hbm : ∀ s : ℂ, α₀ < s.re → s.re < α₁ → ∀ j : Fin q, j.1 < m → ∀ k : ℕ,
      b j + B j * s ≠ -(k : ℂ))
    (han : ∀ s : ℂ, α₀ < s.re → s.re < α₁ → ∀ j : Fin p, j.1 < n → ∀ k : ℕ,
      1 - a j - A j * s ≠ -(k : ℂ)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Icc σ₁ σ₂,
      ‖foxHKernel m n a A b B ((σ : ℂ) + (t : ℂ) * I)‖ ≤ ε := by
  intro ε hε
  let θ₀ : ℝ := Real.pi / 4 * foxHSectorParam m n A B
  have hθ₀_pos : 0 < θ₀ := mul_pos (div_pos Real.pi_pos (by norm_num)) hsec
  have hθ₀_lt : θ₀ < Real.pi / 2 * foxHSectorParam m n A B := by
    dsimp only [θ₀]; nlinarith [Real.pi_pos]
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_foxHKernel_strip_le_exp m n a A b B hθ₀_lt
    (a₀ := σ₁) (a₁ := σ₂)
    (fun σ hσ t j hj k ↦ hbm ((σ : ℂ) + (t : ℂ) * I)
      (by simpa using hσ₁.trans_le hσ.1) (by simpa using hσ.2.trans_lt hσ₂) j hj k)
    (fun σ hσ t j hj k ↦ han ((σ : ℂ) + (t : ℂ) * I)
      (by simpa using hσ₁.trans_le hσ.1) (by simpa using hσ.2.trans_lt hσ₂) j hj k)
  refine ⟨max 0 (Real.log (M / ε) / θ₀), fun t ht σ hσ ↦ ?_⟩
  have ht_log : Real.log (M / ε) ≤ θ₀ * |t| := by
    have := (div_le_iff₀ hθ₀_pos).mp ((le_max_right 0 _).trans ht)
    linarith
  have hexp_le : M * Real.exp (-θ₀ * |t|) ≤ ε := by
    have h1 := Real.exp_le_exp.mpr (show -θ₀ * |t| ≤ -Real.log (M / ε) by linarith)
    rw [Real.exp_neg, Real.exp_log (div_pos hM_pos hε), inv_div] at h1
    calc M * Real.exp (-θ₀ * |t|) ≤ M * (ε / M) := mul_le_mul_of_nonneg_left h1 hM_pos.le
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  exact (hM σ hσ t).trans hexp_le

/-- **Contour-shift invariance of `FoxH.foxH` on $(0, \infty)$**: if
`0 < foxHSectorParam m n A B` and numerator Gamma poles are avoided throughout the open vertical
strip $\{\alpha_0 < \mathrm{Re}\,s < \alpha_1\}$, then `foxH m n a A b B w₁ (x : ℂ)` and
`foxH m n a A b B w₂ (x : ℂ)` coincide for all $w_1, w_2 \in (\alpha_0, \alpha_1)$ and $x > 0$. -/
theorem foxH_ofReal_eq_of_strip {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {α₀ α₁ w₁ w₂ x : ℝ}
    (hsec : 0 < foxHSectorParam m n A B)
    (hw₁ : w₁ ∈ Ioo α₀ α₁) (hw₂ : w₂ ∈ Ioo α₀ α₁) (hx : 0 < x)
    (hbm : ∀ s : ℂ, α₀ < s.re → s.re < α₁ → ∀ j : Fin q, j.1 < m → ∀ k : ℕ,
      b j + B j * s ≠ -(k : ℂ))
    (han : ∀ s : ℂ, α₀ < s.re → s.re < α₁ → ∀ j : Fin p, j.1 < n → ∀ k : ℕ,
      1 - a j - A j * s ≠ -(k : ℂ)) :
    foxH m n a A b B w₁ (x : ℂ) = foxH m n a A b B w₂ (x : ℂ) := by
  rw [foxH_ofReal_eq_mellinInv _ _ _ _ _ _ _ hx, foxH_ofReal_eq_mellinInv _ _ _ _ _ _ _ hx]
  refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip hw₁ hw₂ hx
    (fun s hs ↦ (differentiableAt_foxHKernel m n a A b B
      (hbm s hs.1 hs.2) (han s hs.1 hs.2)).differentiableWithinAt)
    (verticalIntegrable_foxHKernel m n a A b B hsec
      (fun t ↦ hbm _ (by simpa using hw₁.1) (by simpa using hw₁.2))
      (fun t ↦ han _ (by simpa using hw₁.1) (by simpa using hw₁.2)))
    (verticalIntegrable_foxHKernel m n a A b B hsec
      (fun t ↦ hbm _ (by simpa using hw₂.1) (by simpa using hw₂.2))
      (fun t ↦ han _ (by simpa using hw₂.1) (by simpa using hw₂.2)))
    (strip_horiz_decay_foxHKernel m n a A b B hsec
      (lt_min hw₁.1 hw₂.1) (max_lt hw₁.2 hw₂.2) hbm han)

/-- **Forward Mellin transform of `FoxH.foxH`**: if `0 < foxHSectorParam m n A B` and numerator
Gamma poles are avoided on $\{\alpha_0 < \mathrm{Re}\,s < \alpha_1\}$, then for every
$w \in (\alpha_0, \alpha_1)$ and every $s$ in the open strip, the positive-real restriction
$x \mapsto H_{p,q}^{m,n}(x)$ has Mellin transform
$\Theta(s) = \mathrm{foxHKernel}\,m\,n\,a\,A\,b\,B\,s$. -/
theorem hasMellin_foxH_ofReal_of_strip {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {α₀ α₁ w : ℝ} {s : ℂ}
    (hsec : 0 < foxHSectorParam m n A B)
    (hw : w ∈ Ioo α₀ α₁) (hs_lo : α₀ < s.re) (hs_hi : s.re < α₁)
    (hbm : ∀ z : ℂ, α₀ < z.re → z.re < α₁ → ∀ j : Fin q, j.1 < m → ∀ k : ℕ,
      b j + B j * z ≠ -(k : ℂ))
    (han : ∀ z : ℂ, α₀ < z.re → z.re < α₁ → ∀ j : Fin p, j.1 < n → ∀ k : ℕ,
      1 - a j - A j * z ≠ -(k : ℂ)) :
    HasMellin (fun x : ℝ ↦ foxH m n a A b B w (x : ℂ)) s (foxHKernel m n a A b B s) := by
  have hm := MeasureTheory.hasMellin_mellinInv_of_strip hw hs_lo hs_hi
    (fun z hz ↦ (differentiableAt_foxHKernel m n a A b B
      (hbm z hz.1 hz.2) (han z hz.1 hz.2)).differentiableWithinAt)
    (fun σ hσ ↦ verticalIntegrable_foxHKernel m n a A b B hsec
      (fun t ↦ hbm _ (by simpa using hσ.1) (by simpa using hσ.2))
      (fun t ↦ han _ (by simpa using hσ.1) (by simpa using hσ.2)))
    (fun σ₁ σ₂ hσ₁ hσ₂ ↦ strip_horiz_decay_foxHKernel m n a A b B hsec hσ₁ hσ₂ hbm han)
  refine ⟨hm.1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi, ?_⟩
  · dsimp only
    rw [foxH_ofReal_eq_mellinInv _ _ _ _ _ _ _ hx]
  · rw [← hm.2]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      dsimp only
      rw [foxH_ofReal_eq_mellinInv _ _ _ _ _ _ _ hx]

/-- Equality form of `FoxH.hasMellin_foxH_ofReal_of_strip`. -/
theorem mellin_foxH_ofReal_eq_of_strip {p q : ℕ} (m n : ℕ) (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) {α₀ α₁ w : ℝ} {s : ℂ}
    (hsec : 0 < foxHSectorParam m n A B)
    (hw : w ∈ Ioo α₀ α₁) (hs_lo : α₀ < s.re) (hs_hi : s.re < α₁)
    (hbm : ∀ z : ℂ, α₀ < z.re → z.re < α₁ → ∀ j : Fin q, j.1 < m → ∀ k : ℕ,
      b j + B j * z ≠ -(k : ℂ))
    (han : ∀ z : ℂ, α₀ < z.re → z.re < α₁ → ∀ j : Fin p, j.1 < n → ∀ k : ℕ,
      1 - a j - A j * z ≠ -(k : ℂ)) :
    mellin (fun x : ℝ ↦ foxH m n a A b B w (x : ℂ)) s = foxHKernel m n a A b B s :=
  (hasMellin_foxH_ofReal_of_strip m n a A b B hsec hw hs_lo hs_hi hbm han).2

end SectorAndContour

/-! ### Concrete benchmark: $H_{0,1}^{1,0}[z \mid - ; (0, 1)] = e^{-z}$ -/

section ExpNegBenchmark

/-- The Mellin--Barnes kernel of $H_{0,1}^{1,0}[z \mid - ; (0, 1)]$ is Euler's Gamma function
$\Gamma(s)$. -/
theorem foxHKernel_exp_neg :
    foxHKernel 1 0 ![] ![] ![0] ![1] = Gamma := by
  ext s
  simp [foxHKernel_apply]

/-- The characteristic sector parameter of $H_{0,1}^{1,0}[z \mid - ; (0, 1)]$ is $\alpha^* = 1$. -/
theorem foxHSectorParam_exp_neg :
    foxHSectorParam 1 0 ![] ![1] = 1 := by
  simp [foxHSectorParam_def]

/-- **Decaying exponential Fox $H$-benchmark**: for every contour abscissa $w > 0$ and every
$z \in \mathbb{C}$ in the open right half-plane $\mathrm{Re}\,z > 0$,
$H_{0,1}^{1,0}[z \mid - ; (0, 1)]_w = e^{-z}$. -/
theorem foxH_exp_neg {w : ℝ} (hw : 0 < w) {z : ℂ} (hz : 0 < z.re) :
    foxH 1 0 ![] ![] ![0] ![1] w z = exp (-z) := by
  let U : Set ℂ := {ζ : ℂ | 0 < ζ.re}
  have hU_pre : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage reCLM.toLinearMap).isPreconnected
  have hU_sub : U ⊆ {ζ : ℂ | ζ ≠ 0 ∧ |ζ.arg| < Real.pi / 2 * foxHSectorParam 1 0 ![] ![1]} := by
    intro ζ hζ
    have hre : 0 < ζ.re := hζ
    rw [foxHSectorParam_exp_neg, mul_one]
    exact ⟨ne_zero_of_re_pos hre, abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩
  have hF_an : AnalyticOnNhd ℂ (foxH 1 0 ![] ![] ![0] ![1] w) U :=
    (analyticOnNhd_foxH_of_le_two 1 0 ![] ![] ![0] ![1]
      (by rw [foxHSectorParam_exp_neg]; norm_num)
      (fun t j _ k h ↦ by
        fin_cases j
        have hre := congrArg re h
        simp at hre
        linarith [show (0 : ℝ) ≤ k from k.cast_nonneg])
      (fun _ j ↦ Fin.elim0 j)).mono hU_sub
  have hG_an : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ exp (-ζ)) U :=
    fun ζ _ ↦ differentiable_id.neg.cexp.analyticAt ζ
  have h_real : ∀ x : ℝ, 0 < x →
      foxH 1 0 ![] ![] ![0] ![1] w (x : ℂ) = exp (-(x : ℂ)) := fun x hx ↦ by
    rw [foxH_ofReal_eq_mellinInv _ _ _ _ _ _ _ hx, foxHKernel_exp_neg, mellinInv_Gamma hw hx,
      ← ofReal_neg, ofReal_exp]
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (1 : ℂ),
      foxH 1 0 ![] ![] ![0] ![1] w ζ = exp (-ζ) := by
    have htend : Tendsto (fun n : ℕ ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n h ↦ ?_⟩
      · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div, Nat.cast_add, Nat.cast_one] using
            (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_atTop_nhds_zero_nat :
              Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0))
        have h0 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
          simpa only [add_zero] using tendsto_const_nhds.add hinv
        simpa only [Function.comp_def, ofReal_one] using (continuous_ofReal.tendsto 1).comp h0
      · rw [Set.mem_singleton_iff] at h
        have hr : 1 + ((n : ℝ) + 1)⁻¹ = 1 := by exact_mod_cast h
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    exact (Filter.Tendsto.frequently htend)
      ((Filter.Frequently.of_forall fun _ ↦ trivial).mono fun n _ ↦ h_real _ (by positivity))
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_pre
    (show (1 : ℂ) ∈ U by simp [U]) hfreq hz

end ExpNegBenchmark

end FoxH
