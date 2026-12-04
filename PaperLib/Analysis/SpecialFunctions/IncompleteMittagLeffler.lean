module

public import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaPochhammer
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Incomplete Prabhakar and Mittag-Leffler Functions and Their Laplace Transforms

This module develops the complex upper and lower incomplete Prabhakar (generalized
Mittag-Leffler) functions $E_{\alpha, \beta}^{[\delta, x]}(z)$ and
$E_{\alpha, \beta}^{(\delta, x)}(z)$ built on `Complex.upperIncompletePochhammer` and
`Complex.lowerIncompletePochhammer`, together with the associated causal kernel
$e_{\rho, \mu}^{[\delta, x]}(\omega; t)$ and the $k$-fold Cauchy-convolution power series
$E_{\rho, \beta}^{[\delta; x]\star k}(z)$ governing powers of the incomplete Laplace
multiplier.

## Main declarations

* `Complex.upperIncompleteMittagLeffler`, `Complex.lowerIncompleteMittagLeffler`,
  `Complex.upperIncompletePrabhakarKernel`, `Complex.incompletePochhammerTerm`,
  `Complex.cauchyConvPow`, `Complex.cauchyConvPrabhakar`: definitions with untagged `_def`
  unfolding lemmas.
* `Complex.upperIncompleteMittagLeffler_zero`, `Complex.lowerIncompleteMittagLeffler_zero`,
  `Complex.upperIncompleteMittagLeffler_of_nonpos_right`,
  `Complex.upperIncompleteMittagLeffler_zero_right`,
  `Complex.lowerIncompleteMittagLeffler_zero_right`, `Complex.cauchyConvPow_multichoose`,
  `Complex.cauchyConvPrabhakar_zero_order`, `Complex.cauchyConvPrabhakar_one_order`,
  `Complex.cauchyConvPrabhakar_zero`, `Complex.cauchyConvPrabhakar_zero_right`:
  origin evaluations, threshold reductions, and multichoose convolution laws.
* `Complex.norm_incompletePochhammerTerm_le`,
  `Complex.norm_cauchyConvPow_incompletePochhammerTerm_le`,
  `Complex.summable_norm_upperIncompleteMittagLeffler_term`,
  `Complex.summable_norm_lowerIncompleteMittagLeffler_term`,
  `Complex.summable_norm_cauchyConvPrabhakar_term`,
  `Complex.hasSum_upperIncompleteMittagLeffler`,
  `Complex.hasSum_lowerIncompleteMittagLeffler`, `Complex.hasSum_cauchyConvPrabhakar`,
  `Complex.analyticOnNhd_upperIncompleteMittagLeffler`,
  `Complex.analyticOnNhd_lowerIncompleteMittagLeffler`,
  `Complex.analyticOnNhd_cauchyConvPrabhakar`,
  `Complex.differentiable_upperIncompleteMittagLeffler`,
  `Complex.differentiable_lowerIncompleteMittagLeffler`,
  `Complex.differentiable_cauchyConvPrabhakar`,
  `Complex.lowerIncompleteMittagLeffler_add_upperIncompleteMittagLeffler`:
  majorant bounds, entireness on $\mathbb{C}$, and decomposition into `Complex.prabhakar`.
* `Complex.contDiffOn_upperIncompletePrabhakarKernel_Ioi`,
  `Complex.continuousOn_upperIncompletePrabhakarKernel_Ioi`: regularity of the causal kernel on
  $(0, \infty)$.
* `Complex.summable_incompletePochhammerTerm_mul_pow`,
  `Complex.hasSum_cauchyConvPow_mul_pow`,
  `Complex.integrableOn_cexp_neg_mul_upperIncompletePrabhakarKernel`,
  `Complex.integrableOn_cexp_neg_mul_cauchyConvKernel`,
  `PaleyWiener.oneSidedLaplace_upperIncompletePrabhakarKernel`,
  `PaleyWiener.oneSidedLaplace_upperIncompletePrabhakarKernel_zero_right`,
  `PaleyWiener.oneSidedLaplace_cauchyConvKernel`:
  half-line integrability and complex unilateral Laplace transforms on the sector
  $\|\omega\|\,\mathrm{e}^{\pi |\mathrm{Im}\,\rho|/2} < (\mathrm{Re}\,s)^{\mathrm{Re}\,\rho}$.
* `Complex.upperIncompleteMittagLeffler_one_one_one_one_zero`,
  `Complex.lowerIncompleteMittagLeffler_one_one_one_one_zero`,
  `Complex.lowerIncompleteMittagLeffler_add_upperIncompleteMittagLeffler_witness`,
  `Complex.cauchyConvPow_incompletePochhammer_one_zero_lt`,
  `Complex.cauchyConvPrabhakar_one_zero_lt`,
  `Complex.cauchyConvPow_incompletePochhammer_one_two_one_lt`:
  concrete evaluation witnesses and strict separation between Cauchy convolution and naive
  parameter scaling.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Nat Real Topology

namespace Complex

/-! ### Core definitions and boundary reductions -/

/-- Upper incomplete Prabhakar (generalized Mittag-Leffler) function
$E_{\alpha, \beta}^{[\delta, x]}(z) =
\sum_{m=0}^\infty \frac{[\delta; x]_m}{m!\,\Gamma(\alpha m + \beta)} z^m$. -/
def upperIncompleteMittagLeffler (α β δ : ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  ∑' m : ℕ,
    upperIncompletePochhammer δ x m / ((m.factorial : ℂ) * Complex.Gamma (α * m + β)) * z ^ m

/-- Unfolding lemma for `Complex.upperIncompleteMittagLeffler`. -/
theorem upperIncompleteMittagLeffler_def (α β δ : ℂ) (x : ℝ) (z : ℂ) :
    upperIncompleteMittagLeffler α β δ x z = ∑' m : ℕ,
      upperIncompletePochhammer δ x m /
        ((m.factorial : ℂ) * Complex.Gamma (α * m + β)) * z ^ m := by
  rfl

/-- Lower incomplete Prabhakar (generalized Mittag-Leffler) function
$E_{\alpha, \beta}^{(\delta, x)}(z) =
\sum_{m=0}^\infty \frac{(\delta; x)_m}{m!\,\Gamma(\alpha m + \beta)} z^m$. -/
def lowerIncompleteMittagLeffler (α β δ : ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  ∑' m : ℕ,
    lowerIncompletePochhammer δ x m / ((m.factorial : ℂ) * Complex.Gamma (α * m + β)) * z ^ m

/-- Unfolding lemma for `Complex.lowerIncompleteMittagLeffler`. -/
theorem lowerIncompleteMittagLeffler_def (α β δ : ℂ) (x : ℝ) (z : ℂ) :
    lowerIncompleteMittagLeffler α β δ x z = ∑' m : ℕ,
      lowerIncompletePochhammer δ x m /
        ((m.factorial : ℂ) * Complex.Gamma (α * m + β)) * z ^ m := by
  rfl

/-- Causal upper incomplete Prabhakar kernel
$e_{\rho, \mu}^{[\delta, x]}(\omega; t) = t^{\mu - 1} E_{\rho, \mu}^{[\delta, x]}(\omega t^\rho)$
for $t > 0$, and $0$ for $t \le 0$. -/
def upperIncompletePrabhakarKernel (ρ μ ω δ : ℂ) (x : ℝ) (t : ℝ) : ℂ :=
  if 0 < t then
    (t : ℂ) ^ (μ - 1) * upperIncompleteMittagLeffler ρ μ δ x (ω * (t : ℂ) ^ ρ)
  else 0

/-- Unfolding lemma for `Complex.upperIncompletePrabhakarKernel`. -/
theorem upperIncompletePrabhakarKernel_def (ρ μ ω δ : ℂ) (x : ℝ) (t : ℝ) :
    upperIncompletePrabhakarKernel ρ μ ω δ x t =
      if 0 < t then
        (t : ℂ) ^ (μ - 1) * upperIncompleteMittagLeffler ρ μ δ x (ω * (t : ℂ) ^ ρ)
      else 0 := by
  rfl

/-- Normalized upper incomplete Pochhammer coefficient $[\delta; x]_m / m!$. -/
def incompletePochhammerTerm (δ : ℂ) (x : ℝ) (m : ℕ) : ℂ :=
  upperIncompletePochhammer δ x m / (m.factorial : ℂ)

/-- Unfolding lemma for `Complex.incompletePochhammerTerm`. -/
theorem incompletePochhammerTerm_def (δ : ℂ) (x : ℝ) (m : ℕ) :
    incompletePochhammerTerm δ x m = upperIncompletePochhammer δ x m / (m.factorial : ℂ) := by
  rfl

/-- Iterated $k$-fold Cauchy convolution of a complex sequence $a : \mathbb{N} \to \mathbb{C}$,
defined recursively by `cauchyConvPow a 0 m = if m = 0 then 1 else 0` and
`cauchyConvPow a (k + 1) m = ∑ j ∈ Finset.range (m + 1), cauchyConvPow a k j * a (m - j)`. -/
def cauchyConvPow (a : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, m => if m = 0 then 1 else 0
  | k + 1, m => ∑ j ∈ Finset.range (m + 1), cauchyConvPow a k j * a (m - j)

/-- Unfolding lemma for `Complex.cauchyConvPow`. -/
theorem cauchyConvPow_def (a : ℕ → ℂ) (k m : ℕ) :
    cauchyConvPow a k m = match k with
      | 0 => if m = 0 then 1 else 0
      | k' + 1 => ∑ j ∈ Finset.range (m + 1), cauchyConvPow a k' j * a (m - j) := by
  cases k <;> rfl

/-- Zero-fold Cauchy convolution is the Kronecker delta at $0$. -/
@[simp, grind =]
theorem cauchyConvPow_zero (a : ℕ → ℂ) (m : ℕ) :
    cauchyConvPow a 0 m = if m = 0 then 1 else 0 := by
  rfl

/-- Inductive step for `Complex.cauchyConvPow`. -/
theorem cauchyConvPow_succ (a : ℕ → ℂ) (k m : ℕ) :
    cauchyConvPow a (k + 1) m = ∑ j ∈ Finset.range (m + 1), cauchyConvPow a k j * a (m - j) := by
  rfl

/-- One-fold Cauchy convolution recovers the sequence `a`. -/
@[simp, grind =]
theorem cauchyConvPow_one (a : ℕ → ℂ) (m : ℕ) : cauchyConvPow a 1 m = a m := by
  rw [cauchyConvPow_succ]
  simp [cauchyConvPow_zero]

/-- Constant-index value of `cauchyConvPow` at $m = 0$: `cauchyConvPow a k 0 = a 0 ^ k`. -/
@[simp, grind =]
theorem cauchyConvPow_zero_right (a : ℕ → ℂ) (k : ℕ) :
    cauchyConvPow a k 0 = a 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [cauchyConvPow_succ, ih, pow_succ]

/-- The $k$-fold Cauchy-convolution incomplete Prabhakar function
$E_{\rho, \beta}^{[\delta; x]\star k}(z) =
\sum_{m=0}^\infty \frac{c^{(k)}_m}{\Gamma(\rho m + \beta)} z^m$, where $c^{(k)}$ is the
$k$-fold Cauchy convolution of $m \mapsto [\delta; x]_m / m!$. -/
def cauchyConvPrabhakar (ρ β δ : ℂ) (x : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, cauchyConvPow (incompletePochhammerTerm δ x) k m / Complex.Gamma (ρ * m + β) * z ^ m

/-- Unfolding lemma for `Complex.cauchyConvPrabhakar`. -/
theorem cauchyConvPrabhakar_def (ρ β δ : ℂ) (x : ℝ) (k : ℕ) (z : ℂ) :
    cauchyConvPrabhakar ρ β δ x k z = ∑' m : ℕ,
      cauchyConvPow (incompletePochhammerTerm δ x) k m / Complex.Gamma (ρ * m + β) * z ^ m := by
  rfl

/-- Origin value $E_{\alpha, \beta}^{[\delta, x]}(0) = [\delta; x]_0 / \Gamma(\beta)$. -/
@[simp, grind =]
theorem upperIncompleteMittagLeffler_zero (α β δ : ℂ) (x : ℝ) :
    upperIncompleteMittagLeffler α β δ x 0 = upperIncompletePochhammer δ x 0 / Complex.Gamma β := by
  rw [upperIncompleteMittagLeffler_def, tsum_eq_single 0]
  · simp
  · exact fun m hm ↦ by simp [zero_pow hm]

/-- Origin value $E_{\alpha, \beta}^{(\delta, x)}(0) = (\delta; x)_0 / \Gamma(\beta)$. -/
@[simp, grind =]
theorem lowerIncompleteMittagLeffler_zero (α β δ : ℂ) (x : ℝ) :
    lowerIncompleteMittagLeffler α β δ x 0 = lowerIncompletePochhammer δ x 0 / Complex.Gamma β := by
  rw [lowerIncompleteMittagLeffler_def, tsum_eq_single 0]
  · simp
  · exact fun m hm ↦ by simp [zero_pow hm]

private lemma re_add_nat_pos {c : ℂ} (hc : 0 < c.re) (m : ℕ) : 0 < (c + m).re := by
  rw [add_re, natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma complex_ne_neg_nat_of_re_pos {c : ℂ} (hc : 0 < c.re) (k : ℕ) : c ≠ -(k : ℂ) := by
  intro h
  have hre := congrArg re h
  rw [neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma upperIncompletePochhammer_of_nonpos_right_nat {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ}
    (hx : x ≤ 0) (m : ℕ) :
    upperIncompletePochhammer δ x m = (ascPochhammer ℂ m).eval δ := by
  have hm : 0 < δ.re + (m : ℂ).re := by
    simpa [add_re] using re_add_nat_pos hδ m
  rw [upperIncompletePochhammer_of_nonpos_right hm hx,
    Complex.Gamma_add_nat_div_Gamma_eq δ (complex_ne_neg_nat_of_re_pos hδ)]

/-- For $\mathrm{Re}(\delta) > 0$ and $x \le 0$, the upper incomplete Prabhakar function reduces to
`Complex.prabhakar`. -/
@[simp, grind =]
theorem upperIncompleteMittagLeffler_of_nonpos_right (α β : ℂ) {δ : ℂ} (hδ : 0 < δ.re)
    {x : ℝ} (hx : x ≤ 0) (z : ℂ) :
    upperIncompleteMittagLeffler α β δ x z = prabhakar α β δ z := by
  rw [upperIncompleteMittagLeffler_def, prabhakar_def]
  congr 1
  ext m
  rw [upperIncompletePochhammer_of_nonpos_right_nat hδ hx m]

/-- At $x = 0$ with $\mathrm{Re}(\delta) > 0$,
$E_{\alpha, \beta}^{[\delta, 0]}(z) = E_{\alpha, \beta}^\delta(z)$. -/
@[grind =]
theorem upperIncompleteMittagLeffler_zero_right (α β : ℂ) {δ : ℂ} (hδ : 0 < δ.re) (z : ℂ) :
    upperIncompleteMittagLeffler α β δ 0 z = prabhakar α β δ z :=
  upperIncompleteMittagLeffler_of_nonpos_right α β hδ le_rfl z

/-- For $x \le 0$, the lower incomplete Prabhakar function vanishes identically. -/
@[simp, grind =]
theorem lowerIncompleteMittagLeffler_zero_right (α β δ : ℂ) {x : ℝ} (hx : x ≤ 0) (z : ℂ) :
    lowerIncompleteMittagLeffler α β δ x z = 0 := by
  rw [lowerIncompleteMittagLeffler_def]
  simp [lowerIncompletePochhammer_zero_right δ hx]

/-- Below the causal support ($t \le 0$), `upperIncompletePrabhakarKernel` vanishes. -/
@[simp, grind =]
theorem upperIncompletePrabhakarKernel_of_nonpos (ρ μ ω δ : ℂ) (x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    upperIncompletePrabhakarKernel ρ μ ω δ x t = 0 := by
  rw [upperIncompletePrabhakarKernel_def, ite_eq_right (not_lt.2 ht)]

/-- For $t > 0$, `upperIncompletePrabhakarKernel` evaluates to
$t^{\mu - 1} E_{\rho, \mu}^{[\delta, x]}(\omega t^\rho)$. -/
@[grind =]
theorem upperIncompletePrabhakarKernel_of_pos (ρ μ ω δ : ℂ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    upperIncompletePrabhakarKernel ρ μ ω δ x t =
      (t : ℂ) ^ (μ - 1) * upperIncompleteMittagLeffler ρ μ δ x (ω * (t : ℂ) ^ ρ) := by
  rw [upperIncompletePrabhakarKernel_def, ite_eq_left ht]

private lemma multichoose_add {R : Type*} [CommRing R] [BinomialRing R] (r s : R) (m : ℕ) :
    Ring.multichoose (r + s) m =
      ∑ j ∈ Finset.range (m + 1), Ring.multichoose r j * Ring.multichoose s (m - j) := by
  have hneg : ∀ (n : ℕ) (a : R), Int.negOnePow n • (Int.negOnePow n • a) = a := by
    intro n a
    rw [smul_smul, Int.units_mul_self, one_smul]
  rw [← hneg m (Ring.multichoose (r + s) m), ← Ring.choose_neg', neg_add,
    Ring.add_choose_eq m (Commute.all (-r) (-s)), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j l ↦ Ring.choose (-r) j * Ring.choose (-s) l), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Ring.choose_neg', Ring.choose_neg', smul_mul_smul_comm, smul_smul, ← Int.negOnePow_add,
    ← Nat.cast_add, Nat.add_sub_cancel' hjm, Int.units_mul_self, one_smul]

/-- The $k$-fold Cauchy convolution of $m \mapsto \mathrm{multichoose}(\gamma, m)$ equals
$m \mapsto \mathrm{multichoose}(k\gamma, m)$. -/
theorem cauchyConvPow_multichoose (γ : ℂ) (k m : ℕ) :
    cauchyConvPow (Ring.multichoose γ) k m = Ring.multichoose ((k : ℂ) * γ) m := by
  induction k generalizing m with
  | zero =>
    rw [cauchyConvPow_zero, Nat.cast_zero, zero_mul]
    cases m with
    | zero => simp
    | succ m => simp [Ring.multichoose_zero_succ]
  | succ k ih =>
    rw [cauchyConvPow_succ]
    simp_rw [ih]
    rw [← multichoose_add ((k : ℂ) * γ) γ m]
    congr 1
    push_cast
    ring

private lemma multichoose_complex_eq_ascPochhammer_div_factorial (γ : ℂ) (m : ℕ) :
    Ring.multichoose γ m = (ascPochhammer ℂ m).eval γ / (m.factorial : ℂ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [← h]
  field_simp [hfac]

/-- For $\mathrm{Re}(\delta) > 0$ and $x \le 0$, `incompletePochhammerTerm δ x m` equals
`Ring.multichoose δ m`. -/
theorem incompletePochhammerTerm_of_nonpos_right {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : x ≤ 0)
    (m : ℕ) : incompletePochhammerTerm δ x m = Ring.multichoose δ m := by
  rw [incompletePochhammerTerm_def, upperIncompletePochhammer_of_nonpos_right_nat hδ hx m,
    ← multichoose_complex_eq_ascPochhammer_div_factorial]

/-- Zero-order Cauchy-convolution Prabhakar function:
$E_{\rho, \beta}^{[\delta; x]\star 0}(z) = \Gamma(\beta)^{-1}$. -/
@[simp, grind =]
theorem cauchyConvPrabhakar_zero_order (ρ β δ : ℂ) (x : ℝ) (z : ℂ) :
    cauchyConvPrabhakar ρ β δ x 0 z = (Complex.Gamma β)⁻¹ := by
  rw [cauchyConvPrabhakar_def, tsum_eq_single 0]
  · simp [one_div]
  · exact fun m hm ↦ by simp [cauchyConvPow_zero, hm]

/-- First-order Cauchy-convolution Prabhakar function recovers `upperIncompleteMittagLeffler`. -/
@[simp, grind =]
theorem cauchyConvPrabhakar_one_order (ρ β δ : ℂ) (x : ℝ) (z : ℂ) :
    cauchyConvPrabhakar ρ β δ x 1 z = upperIncompleteMittagLeffler ρ β δ x z := by
  rw [cauchyConvPrabhakar_def, upperIncompleteMittagLeffler_def]
  congr 1
  ext m
  rw [cauchyConvPow_one, incompletePochhammerTerm_def, div_div]

/-- Origin evaluation $E_{\rho, \beta}^{[\delta; x]\star k}(0) =
([\delta; x]_0)^k / \Gamma(\beta)$. -/
@[simp, grind =]
theorem cauchyConvPrabhakar_zero (ρ β δ : ℂ) (x : ℝ) (k : ℕ) :
    cauchyConvPrabhakar ρ β δ x k 0 = (incompletePochhammerTerm δ x 0) ^ k / Complex.Gamma β := by
  rw [cauchyConvPrabhakar_def, tsum_eq_single 0]
  · simp
  · exact fun m hm ↦ by simp [zero_pow hm]

/-- For $\mathrm{Re}(\delta) > 0$ and $x \le 0$, the $k$-fold Cauchy-convolution incomplete
Prabhakar function reduces to `Complex.prabhakar ρ β (k * δ) z` (which equals
`(Complex.Gamma β)⁻¹` when $k = 0$). -/
@[simp, grind =]
theorem cauchyConvPrabhakar_zero_right (ρ β : ℂ) {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ}
    (hx : x ≤ 0) (k : ℕ) (z : ℂ) :
    cauchyConvPrabhakar ρ β δ x k z = prabhakar ρ β ((k : ℂ) * δ) z := by
  rw [cauchyConvPrabhakar_def, prabhakar_def]
  congr 1
  ext m
  have hterm : incompletePochhammerTerm δ x = Ring.multichoose δ :=
    funext (incompletePochhammerTerm_of_nonpos_right hδ hx)
  rw [hterm, cauchyConvPow_multichoose, multichoose_complex_eq_ascPochhammer_div_factorial, div_div]

/-! ### Majorants, absolute convergence, entireness, and regularity -/

private lemma multichoose_real_eq_ascPochhammer_div_factorial (r : ℝ) (m : ℕ) :
    Ring.multichoose r m = (ascPochhammer ℝ m).eval r / (m.factorial : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [← h]
  field_simp [hfac]

private lemma ofReal_multichoose (r : ℝ) (m : ℕ) :
    ((Ring.multichoose r m : ℝ) : ℂ) = Ring.multichoose (r : ℂ) m := by
  rw [multichoose_real_eq_ascPochhammer_div_factorial,
    multichoose_complex_eq_ascPochhammer_div_factorial, Complex.ofReal_div, Complex.ofReal_natCast]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih,
      Complex.ofReal_add, Complex.ofReal_natCast]

private lemma multichoose_le_add_one_pow {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    Ring.multichoose r m ≤ (r + 1) ^ m := by
  rw [multichoose_real_eq_ascPochhammer_div_factorial]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h1 : (r + (m : ℝ)) / ((m : ℝ) + 1) ≤ r + 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : (ascPochhammer ℝ m).eval r * (r + m) / (((m + 1 : ℕ) : ℝ) * m.factorial) =
        ((ascPochhammer ℝ m).eval r / m.factorial) * ((r + (m : ℝ)) / ((m : ℝ) + 1)) := by
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      field_simp [hm1, hfac]
    rw [h2]
    exact mul_le_mul ih h1
      (div_nonneg (by positivity) (by positivity)) (pow_nonneg (by positivity) m)

/-- Modulus bound on `incompletePochhammerTerm` for $\mathrm{Re}(\delta) > 0$ and $x \ge 0$:
$\|[\delta; x]_m / m!\| \le (\Gamma(\mathrm{Re}\,\delta) / \|\Gamma(\delta)\|) \cdot
\mathrm{multichoose}(\mathrm{Re}\,\delta, m)$. -/
theorem norm_incompletePochhammerTerm_le {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x)
    (m : ℕ) :
    ‖incompletePochhammerTerm δ x m‖ ≤
      (Real.Gamma δ.re / ‖Complex.Gamma δ‖) * Ring.multichoose δ.re m := by
  rw [incompletePochhammerTerm_def, norm_div, Complex.norm_natCast,
    multichoose_real_eq_ascPochhammer_div_factorial]
  have hle := norm_upperIncompletePochhammer_nat_le_ascPochhammer hδ hx m
  calc ‖upperIncompletePochhammer δ x m‖ / (m.factorial : ℝ)
      ≤ ((ascPochhammer ℝ m).eval δ.re * Real.Gamma δ.re / ‖Complex.Gamma δ‖) /
          (m.factorial : ℝ) := by gcongr
    _ = (Real.Gamma δ.re / ‖Complex.Gamma δ‖) * ((ascPochhammer ℝ m).eval δ.re / m.factorial) := by
        ring

private lemma cauchyConvPow_const_mul (c : ℂ) (b : ℕ → ℂ) (k m : ℕ) :
    cauchyConvPow (fun n ↦ c * b n) k m = c ^ k * cauchyConvPow b k m := by
  induction k generalizing m with
  | zero => simp [cauchyConvPow_zero]
  | succ k ih =>
    rw [cauchyConvPow_succ, cauchyConvPow_succ, pow_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j]
    ring

private lemma norm_cauchyConvPow_le {a : ℕ → ℂ} {b : ℕ → ℝ} (h : ∀ n : ℕ, ‖a n‖ ≤ b n)
    (k m : ℕ) :
    ‖cauchyConvPow a k m‖ ≤ (cauchyConvPow (fun n ↦ (b n : ℂ)) k m).re := by
  induction k generalizing m with
  | zero =>
    rw [cauchyConvPow_zero, cauchyConvPow_zero]
    split_ifs <;> simp
  | succ k ih =>
    have hre : (cauchyConvPow (fun n ↦ (b n : ℂ)) (k + 1) m).re =
        ∑ j ∈ Finset.range (m + 1), (cauchyConvPow (fun n ↦ (b n : ℂ)) k j).re * b (m - j) := by
      rw [cauchyConvPow_succ, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [cauchyConvPow_succ, hre]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (ih j) (h (m - j)) (norm_nonneg _)
      (le_trans (norm_nonneg _) (ih j))

/-- Exact majorant bound for the $k$-fold Cauchy convolution of $m \mapsto [\delta; x]_m / m!$:
for $\mathrm{Re}(\delta) > 0$ and $x \ge 0$,
$\|c^{(k)}_m\| \le (\Gamma(\mathrm{Re}\,\delta) / \|\Gamma(\delta)\|)^k \cdot
\mathrm{multichoose}(k\,\mathrm{Re}\,\delta, m)$. -/
theorem norm_cauchyConvPow_incompletePochhammerTerm_le {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ}
    (hx : 0 ≤ x) (k m : ℕ) :
    ‖cauchyConvPow (incompletePochhammerTerm δ x) k m‖ ≤
      (Real.Gamma δ.re / ‖Complex.Gamma δ‖) ^ k * Ring.multichoose ((k : ℝ) * δ.re) m := by
  let C : ℝ := Real.Gamma δ.re / ‖Complex.Gamma δ‖
  have hbound : ∀ n : ℕ, ‖incompletePochhammerTerm δ x n‖ ≤ C * Ring.multichoose δ.re n :=
    norm_incompletePochhammerTerm_le hδ hx
  have hle := norm_cauchyConvPow_le hbound k m
  have hcast_eq : (fun n : ℕ ↦ ((C * Ring.multichoose δ.re n : ℝ) : ℂ)) =
      fun n : ℕ ↦ (C : ℂ) * Ring.multichoose (δ.re : ℂ) n := by
    ext n
    rw [Complex.ofReal_mul, ofReal_multichoose]
  rw [hcast_eq, cauchyConvPow_const_mul, cauchyConvPow_multichoose] at hle
  have hmap : ((C : ℂ) ^ k * Ring.multichoose ((k : ℂ) * (δ.re : ℂ)) m).re =
      C ^ k * Ring.multichoose ((k : ℝ) * δ.re) m := by
    have hm : Ring.multichoose ((k : ℂ) * (δ.re : ℂ)) m =
        ((Ring.multichoose ((k : ℝ) * δ.re) m : ℝ) : ℂ) := by
      rw [show (k : ℂ) * (δ.re : ℂ) = (((k : ℝ) * δ.re : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_multichoose]
    rw [hm, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rwa [hmap] at hle

/-- For $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\delta) > 0$, and $x \ge 0$, the power series
defining `Complex.upperIncompleteMittagLeffler` is norm-summable everywhere on $\mathbb{C}$. -/
theorem summable_norm_upperIncompleteMittagLeffler_term {α : ℂ} (hα : 0 < α.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) (z : ℂ) :
    Summable fun m : ℕ ↦
      ‖upperIncompletePochhammer δ x m / ((m.factorial : ℂ) * Complex.Gamma (α * m + β)) *
        z ^ m‖ := by
  let C : ℝ := Real.Gamma δ.re / ‖Complex.Gamma δ‖
  have hC : 0 ≤ C := div_nonneg (Real.Gamma_pos_of_pos hδ).le (norm_nonneg _)
  have hmaj : Summable fun m : ℕ ↦
      C * (((δ.re + 1) * ‖z‖) ^ m / ‖Complex.Gamma (α * m + β)‖) :=
    (summable_pow_div_norm_Gamma hα β (R := (δ.re + 1) * ‖z‖) (by positivity)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj
  have hmc : ‖incompletePochhammerTerm δ x m‖ ≤ C * (δ.re + 1) ^ m :=
    (norm_incompletePochhammerTerm_le hδ hx m).trans
      (mul_le_mul_of_nonneg_left (multichoose_le_add_one_pow hδ.le m) hC)
  calc ‖upperIncompletePochhammer δ x m / ((m.factorial : ℂ) * Complex.Gamma (α * m + β)) *
          z ^ m‖
      = ‖incompletePochhammerTerm δ x m‖ * (‖z‖ ^ m / ‖Complex.Gamma (α * m + β)‖) := by
          rw [incompletePochhammerTerm_def, norm_mul, norm_div, norm_div, norm_mul,
            Complex.norm_natCast, norm_pow]
          ring
    _ ≤ (C * (δ.re + 1) ^ m) * (‖z‖ ^ m / ‖Complex.Gamma (α * m + β)‖) :=
          mul_le_mul_of_nonneg_right hmc (by positivity)
    _ = C * (((δ.re + 1) * ‖z‖) ^ m / ‖Complex.Gamma (α * m + β)‖) := by
          rw [mul_pow]
          ring

/-- For $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\delta) > 0$, and arbitrary $x \in \mathbb{R}$, the
power series defining `Complex.lowerIncompleteMittagLeffler` is norm-summable everywhere on
$\mathbb{C}$. -/
theorem summable_norm_lowerIncompleteMittagLeffler_term {α : ℂ} (hα : 0 < α.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) (x : ℝ) (z : ℂ) :
    Summable fun m : ℕ ↦
      ‖lowerIncompletePochhammer δ x m / ((m.factorial : ℂ) * Complex.Gamma (α * m + β)) *
        z ^ m‖ := by
  let C : ℝ := Real.Gamma δ.re / ‖Complex.Gamma δ‖
  have hC : 0 ≤ C := div_nonneg (Real.Gamma_pos_of_pos hδ).le (norm_nonneg _)
  have hmaj : Summable fun m : ℕ ↦
      C * (((δ.re + 1) * ‖z‖) ^ m / ‖Complex.Gamma (α * m + β)‖) :=
    (summable_pow_div_norm_Gamma hα β (R := (δ.re + 1) * ‖z‖) (by positivity)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj
  have hratio : Real.Gamma (δ.re + m) = (ascPochhammer ℝ m).eval δ.re * Real.Gamma δ.re := by
    have h := Real.Gamma_add_nat_div_Gamma_eq δ.re (n := m) fun k ↦ by
      intro hk
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rwa [div_eq_iff (Real.Gamma_pos_of_pos hδ).ne'] at h
  have hlow : ‖lowerIncompletePochhammer δ x m‖ / (m.factorial : ℝ) ≤ C * (δ.re + 1) ^ m := by
    calc ‖lowerIncompletePochhammer δ x m‖ / (m.factorial : ℝ)
        ≤ (Real.Gamma (δ.re + m) / ‖Complex.Gamma δ‖) / (m.factorial : ℝ) := by
          gcongr
          exact norm_lowerIncompletePochhammer_nat_le hδ x m
      _ = C * ((ascPochhammer ℝ m).eval δ.re / (m.factorial : ℝ)) := by
          rw [hratio]; dsimp only [C]; ring
      _ = C * Ring.multichoose δ.re m := by
          rw [multichoose_real_eq_ascPochhammer_div_factorial]
      _ ≤ C * (δ.re + 1) ^ m :=
          mul_le_mul_of_nonneg_left (multichoose_le_add_one_pow hδ.le m) hC
  calc ‖lowerIncompletePochhammer δ x m / ((m.factorial : ℂ) * Complex.Gamma (α * m + β)) *
          z ^ m‖
      = (‖lowerIncompletePochhammer δ x m‖ / (m.factorial : ℝ)) *
          (‖z‖ ^ m / ‖Complex.Gamma (α * m + β)‖) := by
          rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow]
          ring
    _ ≤ (C * (δ.re + 1) ^ m) * (‖z‖ ^ m / ‖Complex.Gamma (α * m + β)‖) :=
          mul_le_mul_of_nonneg_right hlow (by positivity)
    _ = C * (((δ.re + 1) * ‖z‖) ^ m / ‖Complex.Gamma (α * m + β)‖) := by
          rw [mul_pow]
          ring

/-- For $\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\delta) > 0$, $x \ge 0$, and $k \in \mathbb{N}$, the
power series defining `Complex.cauchyConvPrabhakar` is norm-summable everywhere on $\mathbb{C}$. -/
theorem summable_norm_cauchyConvPrabhakar_term {ρ : ℂ} (hρ : 0 < ρ.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (z : ℂ) :
    Summable fun m : ℕ ↦
      ‖cauchyConvPow (incompletePochhammerTerm δ x) k m / Complex.Gamma (ρ * m + β) * z ^ m‖ := by
  let C : ℝ := (Real.Gamma δ.re / ‖Complex.Gamma δ‖) ^ k
  have hC : 0 ≤ C := pow_nonneg (div_nonneg (Real.Gamma_pos_of_pos hδ).le (norm_nonneg _)) k
  have hkδ : 0 ≤ (k : ℝ) * δ.re := mul_nonneg (Nat.cast_nonneg k) hδ.le
  have hmaj : Summable fun m : ℕ ↦
      C * ((((k : ℝ) * δ.re + 1) * ‖z‖) ^ m / ‖Complex.Gamma (ρ * m + β)‖) :=
    (summable_pow_div_norm_Gamma hρ β (R := ((k : ℝ) * δ.re + 1) * ‖z‖)
      (by positivity)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj
  have hle : ‖cauchyConvPow (incompletePochhammerTerm δ x) k m‖ ≤
      C * ((k : ℝ) * δ.re + 1) ^ m :=
    (norm_cauchyConvPow_incompletePochhammerTerm_le hδ hx k m).trans
      (mul_le_mul_of_nonneg_left (multichoose_le_add_one_pow hkδ m) hC)
  calc ‖cauchyConvPow (incompletePochhammerTerm δ x) k m / Complex.Gamma (ρ * m + β) * z ^ m‖
      = ‖cauchyConvPow (incompletePochhammerTerm δ x) k m‖ *
          (‖z‖ ^ m / ‖Complex.Gamma (ρ * m + β)‖) := by
          rw [norm_mul, norm_div, norm_pow]
          ring
    _ ≤ (C * ((k : ℝ) * δ.re + 1) ^ m) * (‖z‖ ^ m / ‖Complex.Gamma (ρ * m + β)‖) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
    _ = C * ((((k : ℝ) * δ.re + 1) * ‖z‖) ^ m / ‖Complex.Gamma (ρ * m + β)‖) := by
          rw [mul_pow]
          ring

/-- For $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\delta) > 0$, and $x \ge 0$, the upper incomplete
Prabhakar series sums to `Complex.upperIncompleteMittagLeffler α β δ x z`. -/
theorem hasSum_upperIncompleteMittagLeffler {α : ℂ} (hα : 0 < α.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) (z : ℂ) :
    HasSum (fun m : ℕ ↦
        upperIncompletePochhammer δ x m / ((m.factorial : ℂ) * Complex.Gamma (α * m + β)) * z ^ m)
      (upperIncompleteMittagLeffler α β δ x z) :=
  (summable_norm_upperIncompleteMittagLeffler_term hα β hδ hx z).of_norm.hasSum

/-- For $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\delta) > 0$, and $x \in \mathbb{R}$, the lower
incomplete Prabhakar series sums to `Complex.lowerIncompleteMittagLeffler α β δ x z`. -/
theorem hasSum_lowerIncompleteMittagLeffler {α : ℂ} (hα : 0 < α.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) (x : ℝ) (z : ℂ) :
    HasSum (fun m : ℕ ↦
        lowerIncompletePochhammer δ x m / ((m.factorial : ℂ) * Complex.Gamma (α * m + β)) * z ^ m)
      (lowerIncompleteMittagLeffler α β δ x z) :=
  (summable_norm_lowerIncompleteMittagLeffler_term hα β hδ x z).of_norm.hasSum

/-- For $\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\delta) > 0$, $x \ge 0$, and $k \in \mathbb{N}$, the
Cauchy-convolution incomplete Prabhakar series sums to
`Complex.cauchyConvPrabhakar ρ β δ x k z`. -/
theorem hasSum_cauchyConvPrabhakar {ρ : ℂ} (hρ : 0 < ρ.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (z : ℂ) :
    HasSum (fun m : ℕ ↦
        cauchyConvPow (incompletePochhammerTerm δ x) k m / Complex.Gamma (ρ * m + β) * z ^ m)
      (cauchyConvPrabhakar ρ β δ x k z) :=
  (summable_norm_cauchyConvPrabhakar_term hρ β hδ hx k z).of_norm.hasSum

private lemma analyticOnNhd_tsum_pow (c : ℕ → ℂ)
    (hc : ∀ z : ℂ, Summable fun n : ℕ ↦ ‖c n * z ^ n‖) :
    AnalyticOnNhd ℂ (fun z ↦ ∑' n : ℕ, c n * z ^ n) Set.univ := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_summable_norm ?_
    refine (hc (Complex.ofReal r.1)).congr fun n ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.2]
    rfl
  have hp : HasFPowerSeriesOnBall (fun z ↦ ∑' n : ℕ, c n * z ^ n) p 0 ⊤ := by
    have h0 := p.hasFPowerSeriesOnBall (by simp [hrad])
    rw [hrad] at h0
    refine h0.congr fun z _ ↦ ?_
    rw [FormalMultilinearSeries.sum]
    congr 1
    ext n
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  exact fun _ _ ↦ hp.analyticAt_of_mem (by simp)

/-- For $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\delta) > 0$, and $x \ge 0$,
`Complex.upperIncompleteMittagLeffler α β δ x` is entire analytic on $\mathbb{C}$. -/
theorem analyticOnNhd_upperIncompleteMittagLeffler {α : ℂ} (hα : 0 < α.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) :
    AnalyticOnNhd ℂ (upperIncompleteMittagLeffler α β δ x) Set.univ := by
  rw [show upperIncompleteMittagLeffler α β δ x = fun z ↦ ∑' m : ℕ,
      (upperIncompletePochhammer δ x m / ((m.factorial : ℂ) * Complex.Gamma (α * m + β))) *
        z ^ m from funext (upperIncompleteMittagLeffler_def α β δ x)]
  exact analyticOnNhd_tsum_pow _ (summable_norm_upperIncompleteMittagLeffler_term hα β hδ hx)

/-- For $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\delta) > 0$, and $x \ge 0$,
`Complex.upperIncompleteMittagLeffler α β δ x` is entire on $\mathbb{C}$. -/
theorem differentiable_upperIncompleteMittagLeffler {α : ℂ} (hα : 0 < α.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) :
    Differentiable ℂ (upperIncompleteMittagLeffler α β δ x) :=
  fun z ↦ (analyticOnNhd_upperIncompleteMittagLeffler hα β hδ hx z (mem_univ z)).differentiableAt

/-- For $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\delta) > 0$, and $x \in \mathbb{R}$,
`Complex.lowerIncompleteMittagLeffler α β δ x` is entire analytic on $\mathbb{C}$. -/
theorem analyticOnNhd_lowerIncompleteMittagLeffler {α : ℂ} (hα : 0 < α.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) (x : ℝ) :
    AnalyticOnNhd ℂ (lowerIncompleteMittagLeffler α β δ x) Set.univ := by
  rw [show lowerIncompleteMittagLeffler α β δ x = fun z ↦ ∑' m : ℕ,
      (lowerIncompletePochhammer δ x m / ((m.factorial : ℂ) * Complex.Gamma (α * m + β))) *
        z ^ m from funext (lowerIncompleteMittagLeffler_def α β δ x)]
  exact analyticOnNhd_tsum_pow _ (summable_norm_lowerIncompleteMittagLeffler_term hα β hδ x)

/-- For $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\delta) > 0$, and $x \in \mathbb{R}$,
`Complex.lowerIncompleteMittagLeffler α β δ x` is entire on $\mathbb{C}$. -/
theorem differentiable_lowerIncompleteMittagLeffler {α : ℂ} (hα : 0 < α.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) (x : ℝ) :
    Differentiable ℂ (lowerIncompleteMittagLeffler α β δ x) :=
  fun z ↦ (analyticOnNhd_lowerIncompleteMittagLeffler hα β hδ x z (mem_univ z)).differentiableAt

/-- For $\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\delta) > 0$, $x \ge 0$, and $k \in \mathbb{N}$,
`Complex.cauchyConvPrabhakar ρ β δ x k` is entire analytic on $\mathbb{C}$. -/
theorem analyticOnNhd_cauchyConvPrabhakar {ρ : ℂ} (hρ : 0 < ρ.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    AnalyticOnNhd ℂ (cauchyConvPrabhakar ρ β δ x k) Set.univ := by
  rw [show cauchyConvPrabhakar ρ β δ x k = fun z ↦ ∑' m : ℕ,
      (cauchyConvPow (incompletePochhammerTerm δ x) k m / Complex.Gamma (ρ * m + β)) * z ^ m
      from funext (cauchyConvPrabhakar_def ρ β δ x k)]
  exact analyticOnNhd_tsum_pow _ (summable_norm_cauchyConvPrabhakar_term hρ β hδ hx k)

/-- For $\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\delta) > 0$, $x \ge 0$, and $k \in \mathbb{N}$,
`Complex.cauchyConvPrabhakar ρ β δ x k` is entire on $\mathbb{C}$. -/
theorem differentiable_cauchyConvPrabhakar {ρ : ℂ} (hρ : 0 < ρ.re) (β : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Differentiable ℂ (cauchyConvPrabhakar ρ β δ x k) :=
  fun z ↦ (analyticOnNhd_cauchyConvPrabhakar hρ β hδ hx k z (mem_univ z)).differentiableAt

/-- Complement identity for incomplete Prabhakar functions: for $\mathrm{Re}(\alpha) > 0$,
$\mathrm{Re}(\delta) > 0$, $x \ge 0$, and $\beta, z \in \mathbb{C}$,
$E_{\alpha, \beta}^{(\delta, x)}(z) + E_{\alpha, \beta}^{[\delta, x]}(z) =
E_{\alpha, \beta}^\delta(z)$. -/
theorem lowerIncompleteMittagLeffler_add_upperIncompleteMittagLeffler {α : ℂ} (hα : 0 < α.re)
    (β : ℂ) {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) (z : ℂ) :
    lowerIncompleteMittagLeffler α β δ x z + upperIncompleteMittagLeffler α β δ x z =
      prabhakar α β δ z := by
  have hs_low := (summable_norm_lowerIncompleteMittagLeffler_term hα β hδ x z).of_norm
  have hs_up := (summable_norm_upperIncompleteMittagLeffler_term hα β hδ hx z).of_norm
  rw [lowerIncompleteMittagLeffler_def, upperIncompleteMittagLeffler_def, prabhakar_def,
    ← hs_low.tsum_add hs_up]
  congr 1
  ext m
  rw [← add_mul, ← add_div,
    lowerIncompletePochhammer_add_upperIncompletePochhammer_nat hδ hx m]

private lemma contDiffOn_ofReal_cpow_Ioi (c : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (t : ℂ) ^ c) (Ioi (0 : ℝ)) := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.log t) (Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono fun t (ht : 0 < t) ↦ ht.ne'
  have hexp_c : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have hexp :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Complex.exp ((Real.log t : ℂ) * c)) (Ioi (0 : ℝ)) :=
    hexp_c.comp_contDiffOn ((Complex.ofRealCLM.contDiff.comp_contDiffOn hlog).mul contDiffOn_const)
  refine hexp.congr fun t (ht : 0 < t) ↦ ?_
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]

/-- For $\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\delta) > 0$, and $x \ge 0$, the causal upper
incomplete Prabhakar kernel `Complex.upperIncompletePrabhakarKernel ρ μ ω δ x` is $C^\infty$-smooth
on $(0, \infty)$. -/
theorem contDiffOn_upperIncompletePrabhakarKernel_Ioi {ρ : ℂ} (hρ : 0 < ρ.re) (μ ω : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (upperIncompletePrabhakarKernel ρ μ ω δ x) (Ioi (0 : ℝ)) := by
  have hent : ContDiff ℝ (⊤ : ℕ∞) (upperIncompleteMittagLeffler ρ μ δ x) :=
    (contDiff_iff_contDiffAt.mpr fun z ↦
      (analyticOnNhd_upperIncompleteMittagLeffler hρ μ hδ hx z
        (mem_univ z)).contDiffAt).restrict_scalars ℝ
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ upperIncompleteMittagLeffler ρ μ δ x (ω * (t : ℂ) ^ ρ)) (Ioi (0 : ℝ)) :=
    hent.comp_contDiffOn (contDiffOn_const.mul (contDiffOn_ofReal_cpow_Ioi ρ))
  refine ((contDiffOn_ofReal_cpow_Ioi (μ - 1)).mul hcomp).congr fun t (ht : 0 < t) ↦ ?_
  exact upperIncompletePrabhakarKernel_of_pos ρ μ ω δ x ht

/-- For $\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\delta) > 0$, and $x \ge 0$, the causal upper
incomplete Prabhakar kernel `Complex.upperIncompletePrabhakarKernel ρ μ ω δ x` is continuous on
$(0, \infty)$. -/
theorem continuousOn_upperIncompletePrabhakarKernel_Ioi {ρ : ℂ} (hρ : 0 < ρ.re) (μ ω : ℂ)
    {δ : ℂ} (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (upperIncompletePrabhakarKernel ρ μ ω δ x) (Ioi (0 : ℝ)) :=
  (contDiffOn_upperIncompletePrabhakarKernel_Ioi hρ μ ω hδ hx).continuousOn

/-! ### Cauchy convolution series and complex Laplace transforms -/

/-- Absolute convergence of $\sum_{m=0}^\infty \frac{[\delta; x]_m}{m!} w^m$ on the open unit
disk $\|w\| < 1$ when $\mathrm{Re}(\delta) > 0$ and $x \ge 0$. -/
theorem summable_incompletePochhammerTerm_mul_pow {δ w : ℂ} (hδ : 0 < δ.re) {x : ℝ}
    (hx : 0 ≤ x) (hw : ‖w‖ < 1) :
    Summable fun m : ℕ ↦ ‖(upperIncompletePochhammer δ x m / (m.factorial : ℂ)) * w ^ m‖ := by
  let C : ℝ := Real.Gamma δ.re / ‖Complex.Gamma δ‖
  have hC : 0 ≤ C := div_nonneg (Real.Gamma_pos_of_pos hδ).le (norm_nonneg _)
  have hmaj : Summable fun m : ℕ ↦ C * (Ring.multichoose δ.re m * ‖w‖ ^ m) := by
    have hnorm : |‖w‖| < 1 := by rwa [abs_of_nonneg (norm_nonneg w)]
    exact (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := δ.re)
      hnorm).summable.mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj
  rw [norm_mul, norm_pow, ← incompletePochhammerTerm_def, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_incompletePochhammerTerm_le hδ hx m) (by positivity)

/-- Iterated Mertens Cauchy product: if $\sum_{m=0}^\infty \|a_m w^m\| < \infty$, then for every
$k \in \mathbb{N}$ the $k$-fold Cauchy convolution series $\sum_{m=0}^\infty c^{(k)}_m w^m$ is
absolutely convergent and sums to $(\sum_{m=0}^\infty a_m w^m)^k$. -/
theorem hasSum_cauchyConvPow_mul_pow {a : ℕ → ℂ} {w : ℂ}
    (ha : Summable fun m : ℕ ↦ ‖a m * w ^ m‖) (k : ℕ) :
    Summable (fun m : ℕ ↦ ‖cauchyConvPow a k m * w ^ m‖) ∧
      HasSum (fun m : ℕ ↦ cauchyConvPow a k m * w ^ m) ((∑' m : ℕ, a m * w ^ m) ^ k) := by
  induction k with
  | zero =>
    constructor
    · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by simpa using hm
      simp [cauchyConvPow_zero, hm0]
    · rw [pow_zero]
      refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun m ↦ ?_
      rw [cauchyConvPow_zero]
      split_ifs with hm
      · subst hm; simp
      · simp
  | succ k ih =>
    have heq : ∀ m : ℕ,
        (∑ j ∈ Finset.range (m + 1), (cauchyConvPow a k j * w ^ j) * (a (m - j) * w ^ (m - j))) =
          cauchyConvPow a (k + 1) m * w ^ m := by
      intro m
      rw [cauchyConvPow_succ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc (cauchyConvPow a k j * w ^ j) * (a (m - j) * w ^ (m - j))
          = cauchyConvPow a k j * a (m - j) * (w ^ j * w ^ (m - j)) := by ring
        _ = cauchyConvPow a k j * a (m - j) * w ^ m := by
            rw [← pow_add, Nat.add_sub_cancel' hjm]
    have hsum_norm := summable_norm_sum_mul_range_of_summable_norm ih.1 ha
    have hhas := hasSum_sum_range_mul_of_summable_norm ih.1 ha
    rw [ih.2.tsum_eq, ← pow_succ] at hhas
    exact ⟨hsum_norm.congr fun m ↦ by rw [heq m], hhas.congr_fun fun m ↦ (heq m).symm⟩

private lemma realGamma_re_div_norm_Gamma_le {z : ℂ} (hz : 1 ≤ z.re) :
    Real.Gamma z.re / ‖Complex.Gamma z‖ ≤ Real.exp 4 * Real.exp (π * |z.im| / 2) := by
  have hz_pos : 0 < z.re := by linarith
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
  have hzre_ne : (z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
  have harg_z : |z.arg| ≤ π - π / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)]
  have harg_re : |(z.re : ℂ).arg| ≤ π - π / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hz_pos.le, abs_zero]
    linarith [Real.pi_pos]
  have hst_z := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := π / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg_z hz_ne
  have hst_re := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := π / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg_re hzre_ne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst_z hst_re
  have hz_norm_ge : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hz_norm_ge1 : 1 ≤ ‖z‖ := hz.trans hz_norm_ge
  have herr_z : 2 / ‖z‖ ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
  have herr_re : 2 / z.re ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
  have hlog_re : Real.log ‖Complex.Gamma (z.re : ℂ)‖ = Real.log (Real.Gamma z.re) := by
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hz_pos).le]
  have hlow_z := (abs_le.mp hst_z).1
  have hhigh_re := (abs_le.mp hst_re).2
  rw [hlog_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.norm_real,
    Real.norm_of_nonneg hz_pos.le] at hhigh_re
  have hlog_mono : (z.re - 1 / 2) * Real.log z.re ≤ (z.re - 1 / 2) * Real.log ‖z‖ :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hz_pos hz_norm_ge) (by linarith)
  have him_arg : z.im * z.arg ≤ π * |z.im| / 2 := by
    calc z.im * z.arg ≤ |z.im * z.arg| := le_abs_self _
      _ = |z.im| * |z.arg| := abs_mul _ _
      _ ≤ |z.im| * (π / 2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = π * |z.im| / 2 := by ring
  have hG_pos : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz_pos)
  have hlog_diff : Real.log (Real.Gamma z.re / ‖Complex.Gamma z‖) ≤ 4 + π * |z.im| / 2 := by
    rw [Real.log_div (Real.Gamma_pos_of_pos hz_pos).ne' hG_pos.ne']
    linarith
  rw [← Real.exp_add, ← Real.exp_log (div_pos (Real.Gamma_pos_of_pos hz_pos) hG_pos)]
  exact Real.exp_le_exp.mpr hlog_diff

private lemma norm_mul_cpow_neg_lt_one {ρ ω s : ℂ} (hρ : 0 < ρ.re) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    ‖ω * s ^ (-ρ)‖ < 1 := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hs_norm : s.re ≤ ‖s‖ := Complex.re_le_norm s
  have harg : |s.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  have hsρ_pos : 0 < s.re ^ ρ.re := Real.rpow_pos_of_pos hs ρ.re
  have h1 : ‖s‖ ^ (-ρ.re) ≤ (s.re ^ ρ.re)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg s)]
    exact inv_anti₀ hsρ_pos (Real.rpow_le_rpow hs.le hs_norm hρ.le)
  have h2 : Real.exp (s.arg * ρ.im) ≤ Real.exp (π * |ρ.im| / 2) := by
    refine Real.exp_le_exp.mpr ?_
    calc s.arg * ρ.im ≤ |s.arg * ρ.im| := le_abs_self _
      _ = |s.arg| * |ρ.im| := abs_mul _ _
      _ ≤ (π / 2) * |ρ.im| := mul_le_mul_of_nonneg_right harg.le (abs_nonneg _)
      _ = π * |ρ.im| / 2 := by ring
  have hcpow : ‖s ^ (-ρ)‖ ≤ (s.re ^ ρ.re)⁻¹ * Real.exp (π * |ρ.im| / 2) := by
    rw [Complex.norm_cpow_of_ne_zero hs_ne, Complex.neg_re, Complex.neg_im, mul_neg, Real.exp_neg,
      div_inv_eq_mul]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (inv_nonneg.mpr hsρ_pos.le)
  calc ‖ω * s ^ (-ρ)‖ = ‖ω‖ * ‖s ^ (-ρ)‖ := norm_mul _ _
    _ ≤ ‖ω‖ * ((s.re ^ ρ.re)⁻¹ * Real.exp (π * |ρ.im| / 2)) :=
        mul_le_mul_of_nonneg_left hcpow (norm_nonneg ω)
    _ = ‖ω‖ * Real.exp (π * |ρ.im| / 2) / s.re ^ ρ.re := by ring
    _ < 1 := (div_lt_one hsρ_pos).mpr hdom

private noncomputable def cauchyConvLaplaceTerm
    (ρ β ω δ : ℂ) (x : ℝ) (k : ℕ) (s : ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-s * (t : ℂ)) * ((t : ℂ) ^ (β - 1) *
    (cauchyConvPow (incompletePochhammerTerm δ x) k m / Complex.Gamma (ρ * m + β) *
      (ω * (t : ℂ) ^ ρ) ^ m))

private lemma cauchyConvLaplaceTerm_eq_on {ρ β ω δ : ℂ} {x : ℝ} {k : ℕ} {s : ℂ}
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) (m : ℕ) :
    cauchyConvLaplaceTerm ρ β ω δ x k s m t =
      (cauchyConvPow (incompletePochhammerTerm δ x) k m / Complex.Gamma (ρ * m + β) * ω ^ m) *
        (Complex.exp (-s * (t : ℂ)) * (t : ℂ) ^ (ρ * m + β - 1)) := by
  have ht0 : 0 < t := mem_Ioi.mp ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  dsimp only [cauchyConvLaplaceTerm]
  have hpow : ((t : ℂ) ^ ρ) ^ m = (t : ℂ) ^ (ρ * (m : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.exp_nat_mul,
      Complex.cpow_def_of_ne_zero ht_ne]
    congr 1
    ring
  have hmul :
      (t : ℂ) ^ (β - 1) * (t : ℂ) ^ (ρ * (m : ℂ)) = (t : ℂ) ^ (ρ * (m : ℂ) + β - 1) := by
    rw [← Complex.cpow_add _ _ ht_ne]
    congr 1
    ring
  rw [mul_pow, hpow]
  linear_combination (cauchyConvPow (incompletePochhammerTerm δ x) k m /
    Complex.Gamma (ρ * m + β) * ω ^ m) * Complex.exp (-s * (t : ℂ)) * hmul

private lemma integrableOn_cauchyConvLaplaceTerm {ρ β s : ℂ} (hρ : 0 < ρ.re) (hβ : 0 < β.re)
    (ω δ : ℂ) (x : ℝ) (k m : ℕ) (hs : 0 < s.re) :
    IntegrableOn (cauchyConvLaplaceTerm ρ β ω δ x k s m) (Ioi (0 : ℝ)) := by
  have hpos : 0 < (ρ * (m : ℂ) + β).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero]
    positivity
  exact IntegrableOn.congr_fun ((integrableOn_cexp_neg_mul_cpow_Ioi hpos hs).const_mul _)
    (fun t ht ↦ (cauchyConvLaplaceTerm_eq_on ht m).symm) measurableSet_Ioi

private lemma integral_norm_cauchyConvLaplaceTerm {ρ β s : ℂ} (hρ : 0 < ρ.re) (hβ : 0 < β.re)
    (ω δ : ℂ) (x : ℝ) (k m : ℕ) (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), ‖cauchyConvLaplaceTerm ρ β ω δ x k s m t‖) =
      ‖cauchyConvPow (incompletePochhammerTerm δ x) k m‖ / ‖Complex.Gamma (ρ * m + β)‖ *
        ‖ω‖ ^ m * ((1 / s.re) ^ (ρ.re * m + β.re) * Real.Gamma (ρ.re * m + β.re)) := by
  have hpos : 0 < ρ.re * (m : ℝ) + β.re := by positivity
  have hcongr : (∫ t in Ioi (0 : ℝ), ‖cauchyConvLaplaceTerm ρ β ω δ x k s m t‖) =
      ∫ t in Ioi (0 : ℝ),
        (‖cauchyConvPow (incompletePochhammerTerm δ x) k m‖ /
          ‖Complex.Gamma (ρ * m + β)‖ * ‖ω‖ ^ m) *
          (t ^ (ρ.re * m + β.re - 1) * Real.exp (-(s.re * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [cauchyConvLaplaceTerm_eq_on ht m, norm_mul, norm_mul, norm_div, norm_pow, norm_mul,
      Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre1 : (-s * (t : ℂ)).re = -(s.re * t) := by simp
    have hre2 : (ρ * (m : ℂ) + β - 1).re = ρ.re * (m : ℝ) + β.re - 1 := by simp
    rw [hre1, hre2, mul_comm (Real.exp _)]
  rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hs]

private lemma summable_integral_norm_cauchyConvLaplaceTerm {ρ β ω δ s : ℂ} (hρ : 0 < ρ.re)
    (hβ : 0 < β.re) (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    Summable fun m : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖cauchyConvLaplaceTerm ρ β ω δ x k s m t‖ := by
  have hsρ_pos : 0 < s.re ^ ρ.re := Real.rpow_pos_of_pos hs ρ.re
  let q : ℝ := ‖ω‖ * Real.exp (π * |ρ.im| / 2) / s.re ^ ρ.re
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : |q| < 1 := by rwa [abs_of_nonneg hq_nn, div_lt_one hsρ_pos]
  let A : ℝ := (Real.Gamma δ.re / ‖Complex.Gamma δ‖) ^ k
  let C : ℝ := A * (Real.exp 4 * Real.exp (π * |β.im| / 2) * s.re ^ (-β.re))
  have hmaj : Summable fun m : ℕ ↦ C * (Ring.multichoose ((k : ℝ) * δ.re) m * q ^ m) :=
    (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
      (r := (k : ℝ) * δ.re) hq_lt).summable.mul_left C
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 ≤ ρ.re * (N : ℝ) + β.re := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - β.re) / ρ.re)
    refine ⟨N, ?_⟩
    have := (div_lt_iff₀ hρ).mp hN
    linarith
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun j ↦ ?_) (hmaj.comp_injective (add_left_injective N))
  set m : ℕ := j + N
  have hm_re : 1 ≤ (ρ * (m : ℂ) + β).re := by
    have hjN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_left N j
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero]
    nlinarith
  have hgam : Real.Gamma (ρ.re * m + β.re) / ‖Complex.Gamma (ρ * m + β)‖ ≤
      Real.exp 4 * Real.exp (π * |β.im| / 2) * (Real.exp (π * |ρ.im| / 2)) ^ m := by
    have hst := realGamma_re_div_norm_Gamma_le hm_re
    have hre : (ρ * (m : ℂ) + β).re = ρ.re * (m : ℝ) + β.re := by simp
    have him : |(ρ * (m : ℂ) + β).im| ≤ |ρ.im| * (m : ℝ) + |β.im| := by
      have him_eq : (ρ * (m : ℂ) + β).im = ρ.im * (m : ℝ) + β.im := by simp
      rw [him_eq]
      calc |ρ.im * (m : ℝ) + β.im| ≤ |ρ.im * (m : ℝ)| + |β.im| := abs_add_le _ _
        _ = |ρ.im| * (m : ℝ) + |β.im| := by rw [abs_mul, Nat.abs_cast]
    rw [hre] at hst
    refine hst.trans ?_
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add (π * |β.im| / 2)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos 4).le
    nlinarith [Real.pi_pos]
  have hspow : (1 / s.re) ^ (ρ.re * (m : ℝ) + β.re) = s.re ^ (-β.re) / (s.re ^ ρ.re) ^ m := by
    rw [one_div, Real.inv_rpow hs.le, Real.rpow_add hs, Real.rpow_mul hs.le, Real.rpow_natCast,
      Real.rpow_neg hs.le]
    field_simp [(pow_pos hsρ_pos m).ne']
  have hc_le : ‖cauchyConvPow (incompletePochhammerTerm δ x) k m‖ ≤
      A * Ring.multichoose ((k : ℝ) * δ.re) m :=
    norm_cauchyConvPow_incompletePochhammerTerm_le hδ hx k m
  rw [integral_norm_cauchyConvLaplaceTerm hρ hβ ω δ x k m hs, hspow]
  calc ‖cauchyConvPow (incompletePochhammerTerm δ x) k m‖ / ‖Complex.Gamma (ρ * m + β)‖ *
          ‖ω‖ ^ m * (s.re ^ (-β.re) / (s.re ^ ρ.re) ^ m * Real.Gamma (ρ.re * m + β.re))
      = ‖cauchyConvPow (incompletePochhammerTerm δ x) k m‖ *
          (Real.Gamma (ρ.re * m + β.re) / ‖Complex.Gamma (ρ * m + β)‖) *
          (s.re ^ (-β.re) * (‖ω‖ ^ m / (s.re ^ ρ.re) ^ m)) := by ring
    _ ≤ (A * Ring.multichoose ((k : ℝ) * δ.re) m) *
          (Real.exp 4 * Real.exp (π * |β.im| / 2) * (Real.exp (π * |ρ.im| / 2)) ^ m) *
          (s.re ^ (-β.re) * (‖ω‖ ^ m / (s.re ^ ρ.re) ^ m)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hc_le hgam (by positivity) (le_trans (by positivity) hc_le)
    _ = C * (Ring.multichoose ((k : ℝ) * δ.re) m * q ^ m) := by
        dsimp only [C, q]
        rw [div_pow, mul_pow]
        ring

/-- Half-line integrability of the damped $k$-fold Cauchy-convolution incomplete Prabhakar kernel
$t \mapsto \mathrm{e}^{-st} t^{\beta - 1} E_{\rho, \beta}^{[\delta; x]\star k}(\omega t^\rho)$ on
$(0, \infty)$ under $\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\beta) > 0$, $\mathrm{Re}(\delta) > 0$,
$x \ge 0$, $\mathrm{Re}(s) > 0$, and
$\|\omega\| \mathrm{e}^{\pi |\mathrm{Im}(\rho)| / 2} < (\mathrm{Re}\,s)^{\mathrm{Re}(\rho)}$. -/
theorem integrableOn_cexp_neg_mul_cauchyConvKernel {ρ β ω δ s : ℂ} (hρ : 0 < ρ.re)
    (hβ : 0 < β.re) (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) *
        ((t : ℂ) ^ (β - 1) * cauchyConvPrabhakar ρ β δ x k (ω * (t : ℂ) ^ ρ)))
      (Ioi (0 : ℝ)) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := cauchyConvLaplaceTerm ρ β ω δ x k s
  have hF_int : ∀ m : ℕ, Integrable (F m) ν :=
    fun m ↦ integrableOn_cauchyConvLaplaceTerm hρ hβ ω δ x k m hs
  have hsum_norm : Summable fun m : ℕ ↦ ∫ t, ‖F m t‖ ∂ν :=
    summable_integral_norm_cauchyConvLaplaceTerm hρ hβ hδ hx k hs hdom
  have hent : ContDiff ℝ (⊤ : ℕ∞) (cauchyConvPrabhakar ρ β δ x k) :=
    (contDiff_iff_contDiffAt.mpr fun z ↦
      (analyticOnNhd_cauchyConvPrabhakar hρ β hδ hx k z (mem_univ z)).contDiffAt).restrict_scalars
      ℝ
  have hcont_kern : ContinuousOn
      (fun t : ℝ ↦ (t : ℂ) ^ (β - 1) * cauchyConvPrabhakar ρ β δ x k (ω * (t : ℂ) ^ ρ))
      (Ioi (0 : ℝ)) :=
    ((contDiffOn_ofReal_cpow_Ioi (β - 1)).mul
      (hent.comp_contDiffOn (contDiffOn_const.mul (contDiffOn_ofReal_cpow_Ioi ρ)))).continuousOn
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      ((t : ℂ) ^ (β - 1) * cauchyConvPrabhakar ρ β δ x k (ω * (t : ℂ) ^ ρ))) ν :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))).continuousOn.mul
      hcont_kern).aestronglyMeasurable measurableSet_Ioi
  refine ⟨hmeas, ?_⟩
  have hae : (fun t : ℝ ↦ ‖Complex.exp (-s * (t : ℂ)) *
        ((t : ℂ) ^ (β - 1) * cauchyConvPrabhakar ρ β δ x k (ω * (t : ℂ) ^ ρ))‖ₑ) ≤ᵐ[ν]
      fun t : ℝ ↦ ∑' m : ℕ, ‖F m t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [F, cauchyConvLaplaceTerm]
    rw [← (hasSum_cauchyConvPrabhakar hρ β hδ hx k (ω * (t : ℂ) ^ ρ)).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_left]
    exact eNorm_tsum_le_tsum_eNorm (f := fun m ↦ F m t)
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_tsum fun m ↦ (hF_int m).1.eNorm]
  have hl (m : ℕ) : ∫⁻ t, ‖F m t‖ₑ ∂ν = ‖∫ t, ‖F m t‖ ∂ν‖ₑ := by
    dsimp only [eNorm]
    rw [lintegral_coe_eq_integral _ (hF_int m).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [coe_nnNorm]
  simp_rw [hl]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top

/-- Half-line integrability of the damped causal upper incomplete Prabhakar kernel
$t \mapsto \mathrm{e}^{-st} e_{\rho, \mu}^{[\delta, x]}(\omega; t)$ on $(0, \infty)$ under
$\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\mu) > 0$, $\mathrm{Re}(\delta) > 0$, $x \ge 0$,
$\mathrm{Re}(s) > 0$, and
$\|\omega\| \mathrm{e}^{\pi |\mathrm{Im}(\rho)| / 2} < (\mathrm{Re}\,s)^{\mathrm{Re}(\rho)}$. -/
theorem integrableOn_cexp_neg_mul_upperIncompletePrabhakarKernel {ρ μ ω δ s : ℂ}
    (hρ : 0 < ρ.re) (hμ : 0 < μ.re) (hδ : 0 < δ.re) {x : ℝ} (hx : 0 ≤ x)
    (hs : 0 < s.re) (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * upperIncompletePrabhakarKernel ρ μ ω δ x t)
      (Ioi (0 : ℝ)) := by
  refine (integrableOn_cexp_neg_mul_cauchyConvKernel hρ hμ hδ hx 1 hs hdom).congr_fun
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [upperIncompletePrabhakarKernel_of_pos ρ μ ω δ x ht, cauchyConvPrabhakar_one_order]

end Complex

namespace PaleyWiener

/-- Unilateral complex Laplace transform of the $k$-fold Cauchy-convolution incomplete Prabhakar
kernel: for $\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\beta) > 0$, $\mathrm{Re}(\delta) > 0$,
$x \ge 0$, $k \in \mathbb{N}$, $\mathrm{Re}(s) > 0$, and
$\|\omega\| \mathrm{e}^{\pi |\mathrm{Im}(\rho)| / 2} < (\mathrm{Re}\,s)^{\mathrm{Re}(\rho)}$,
$(\mathcal{L}(t \mapsto t^{\beta - 1} E_{\rho, \beta}^{[\delta; x]\star k}(\omega t^\rho)))(s)
= s^{-\beta} \left(\sum_{m=0}^\infty \frac{[\delta; x]_m}{m!} (\omega s^{-\rho})^m\right)^k$. -/
theorem oneSidedLaplace_cauchyConvKernel {ρ β ω δ s : ℂ} {x : ℝ} {k : ℕ}
    (hρ : 0 < ρ.re) (hβ : 0 < β.re) (hδ : 0 < δ.re) (hx : 0 ≤ x) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    oneSidedLaplace
        (fun t : ℝ ↦ (t : ℂ) ^ (β - 1) *
          Complex.cauchyConvPrabhakar ρ β δ x k (ω * (t : ℂ) ^ ρ)) s =
      s ^ (-β) * (∑' m : ℕ,
        (Complex.upperIncompletePochhammer δ x m / (m.factorial : ℂ)) *
          (ω * s ^ (-ρ)) ^ m) ^ k := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := Complex.cauchyConvLaplaceTerm ρ β ω δ x k s
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun m ↦ Complex.integrableOn_cauchyConvLaplaceTerm hρ hβ ω δ x k m hs)
    (Complex.summable_integral_norm_cauchyConvLaplaceTerm hρ hβ hδ hx k hs hdom)
  have hint_eq : oneSidedLaplace
      (fun t : ℝ ↦ (t : ℂ) ^ (β - 1) *
        Complex.cauchyConvPrabhakar ρ β δ x k (ω * (t : ℂ) ^ ρ)) s =
      ∫ t, (∑' m : ℕ, F m t) ∂ν := by
    rw [oneSidedLaplace_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [F, Complex.cauchyConvLaplaceTerm]
    rw [← (Complex.hasSum_cauchyConvPrabhakar hρ β hδ hx k (ω * (t : ℂ) ^ ρ)).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_left]
  have hterm : ∀ m : ℕ, (∫ t, F m t ∂ν) =
      s ^ (-β) * (Complex.cauchyConvPow (Complex.incompletePochhammerTerm δ x) k m *
        (ω * s ^ (-ρ)) ^ m) := fun m ↦ by
    have hpos : 0 < (ρ * (m : ℂ) + β).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
        sub_zero]
      positivity
    have hG_ne : Complex.Gamma (ρ * (m : ℂ) + β) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hpos
    have hspow : s ^ (-(ρ * (m : ℂ) + β)) = s ^ (-β) * (s ^ (-ρ)) ^ m := by
      rw [neg_add, add_comm, Complex.cpow_add _ _ hs_ne]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.cpow_def_of_ne_zero hs_ne,
        ← Complex.exp_nat_mul]
      congr 1
      ring
    dsimp only [F, ν]
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        Complex.cauchyConvLaplaceTerm_eq_on ht m,
      integral_const_mul, Complex.integral_cexp_neg_mul_cpow_Ioi hpos hs, hspow, mul_pow]
    field_simp [hG_ne]
  have hq : ‖ω * s ^ (-ρ)‖ < 1 := Complex.norm_mul_cpow_neg_lt_one hρ hs hdom
  have ha := Complex.summable_incompletePochhammerTerm_mul_pow hδ hx hq
  have hpow := (Complex.hasSum_cauchyConvPow_mul_pow ha k).2.mul_left (s ^ (-β))
  rw [funext hterm] at htsum
  rw [hint_eq, htsum.unique hpow]

/-- Unilateral complex Laplace transform of the causal upper incomplete Prabhakar kernel: for
$\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\mu) > 0$, $\mathrm{Re}(\delta) > 0$, $x \ge 0$,
$\mathrm{Re}(s) > 0$, and
$\|\omega\| \mathrm{e}^{\pi |\mathrm{Im}(\rho)| / 2} < (\mathrm{Re}\,s)^{\mathrm{Re}(\rho)}$,
$(\mathcal{L} e_{\rho, \mu}^{[\delta, x]}(\omega; \cdot))(s) =
s^{-\mu} \sum_{m=0}^\infty \frac{[\delta; x]_m}{m!} (\omega s^{-\rho})^m$. -/
theorem oneSidedLaplace_upperIncompletePrabhakarKernel {ρ μ ω δ s : ℂ} {x : ℝ}
    (hρ : 0 < ρ.re) (hμ : 0 < μ.re) (hδ : 0 < δ.re) (hx : 0 ≤ x) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    oneSidedLaplace (Complex.upperIncompletePrabhakarKernel ρ μ ω δ x) s =
      s ^ (-μ) * ∑' m : ℕ,
        (Complex.upperIncompletePochhammer δ x m / (m.factorial : ℂ)) *
          (ω * s ^ (-ρ)) ^ m := by
  have hlap := oneSidedLaplace_cauchyConvKernel (k := 1) hρ hμ hδ hx hs hdom
  have hcongr : oneSidedLaplace (Complex.upperIncompletePrabhakarKernel ρ μ ω δ x) s =
      oneSidedLaplace (fun t : ℝ ↦ (t : ℂ) ^ (μ - 1) *
        Complex.cauchyConvPrabhakar ρ μ δ x 1 (ω * (t : ℂ) ^ ρ)) s := by
    rw [oneSidedLaplace_def, oneSidedLaplace_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Complex.upperIncompletePrabhakarKernel_of_pos ρ μ ω δ x ht,
      Complex.cauchyConvPrabhakar_one_order]
  rw [hcongr, hlap, pow_one]

/-- Closed-form reduction at $x = 0$ of `oneSidedLaplace_upperIncompletePrabhakarKernel`: for
$\mathrm{Re}(\rho) > 0$, $\mathrm{Re}(\mu) > 0$, $\mathrm{Re}(\delta) > 0$, $\mathrm{Re}(s) > 0$,
and $\|\omega\| \mathrm{e}^{\pi |\mathrm{Im}(\rho)| / 2} < (\mathrm{Re}\,s)^{\mathrm{Re}(\rho)}$,
$(\mathcal{L} e_{\rho, \mu}^{[\delta, 0]}(\omega; \cdot))(s) =
s^{-\mu} (1 - \omega s^{-\rho})^{-\delta}$. -/
theorem oneSidedLaplace_upperIncompletePrabhakarKernel_zero_right {ρ μ ω δ s : ℂ}
    (hρ : 0 < ρ.re) (hμ : 0 < μ.re) (hδ : 0 < δ.re) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    oneSidedLaplace (Complex.upperIncompletePrabhakarKernel ρ μ ω δ 0) s =
      s ^ (-μ) * (1 - ω * s ^ (-ρ)) ^ (-δ) := by
  have hcongr : oneSidedLaplace (Complex.upperIncompletePrabhakarKernel ρ μ ω δ 0) s =
      oneSidedLaplace (Complex.prabhakarKernel ρ μ ω δ) s := by
    rw [oneSidedLaplace_def, oneSidedLaplace_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Complex.upperIncompletePrabhakarKernel_of_pos ρ μ ω δ 0 ht,
      Complex.upperIncompleteMittagLeffler_zero_right ρ μ hδ, Complex.prabhakarKernel_def]
  rw [hcongr]
  exact oneSidedLaplace_prabhakarKernel hρ hμ hs hdom

end PaleyWiener

namespace Complex

/-! ### Concrete evaluations and separation witnesses -/

/-- Origin evaluation witness $E_{1, 1}^{[1, 1]}(0) = \mathrm{e}^{-1}$. -/
theorem upperIncompleteMittagLeffler_one_one_one_one_zero :
    upperIncompleteMittagLeffler 1 1 1 1 0 = Complex.exp (-1) := by
  rw [upperIncompleteMittagLeffler_zero, Complex.Gamma_one, div_one,
    upperIncompletePochhammer_def, add_zero, Complex.Gamma_one, div_one,
    upperIncompleteGamma_one_left zero_le_one, Complex.ofReal_one]

/-- Origin evaluation witness $E_{1, 1}^{(1, 1)}(0) = 1 - \mathrm{e}^{-1}$. -/
theorem lowerIncompleteMittagLeffler_one_one_one_one_zero :
    lowerIncompleteMittagLeffler 1 1 1 1 0 = 1 - Complex.exp (-1) := by
  rw [lowerIncompleteMittagLeffler_zero, Complex.Gamma_one, div_one,
    lowerIncompletePochhammer_def, add_zero, Complex.Gamma_one, div_one,
    lowerIncompleteGamma_one_left zero_le_one, Complex.ofReal_one]

/-- Complement witness $E_{1, 1}^{(1, 1)}(0) + E_{1, 1}^{[1, 1]}(0) = 1 = E_{1, 1}^1(0)$. -/
theorem lowerIncompleteMittagLeffler_add_upperIncompleteMittagLeffler_witness :
    lowerIncompleteMittagLeffler 1 1 1 1 0 + upperIncompleteMittagLeffler 1 1 1 1 0 = 1 := by
  have h := lowerIncompleteMittagLeffler_add_upperIncompleteMittagLeffler
    (α := 1) (by simp) 1 (δ := 1) (by simp) zero_le_one 0
  simpa [prabhakar_zero, Complex.Gamma_one] using h

/-- Exact value of the $m = 0$ coefficient of the $k$-fold Cauchy convolution at $\delta = 1$:
for $x \ge 0$ and $k \in \mathbb{N}$,
`cauchyConvPow (incompletePochhammerTerm 1 x) k 0 = Complex.exp (-k * x)`. -/
theorem cauchyConvPow_incompletePochhammerTerm_one_zero {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    cauchyConvPow (incompletePochhammerTerm 1 x) k 0 = Complex.exp (-(k : ℂ) * (x : ℂ)) := by
  rw [cauchyConvPow_zero_right, incompletePochhammerTerm_def, Nat.factorial_zero, Nat.cast_one,
    div_one, upperIncompletePochhammer_one_nat 0 hx, Nat.factorial_zero, Nat.cast_one, one_mul,
    Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Erlang closed form for $[k; x]_0$ when $k \ge 1$ and $x \ge 0$:
$[k; x]_0 = \mathrm{e}^{-x} \sum_{j=0}^{k-1} x^j / j!$. -/
theorem upperIncompletePochhammer_nat_zero_eq {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    upperIncompletePochhammer (k : ℂ) x 0 =
      Complex.exp (-x) * ∑ j ∈ Finset.range k, (x : ℂ) ^ j / j ! := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hgam : Complex.Gamma ((n + 1 : ℕ) : ℂ) = (n.factorial : ℂ) := by
    push_cast
    exact Complex.Gamma_nat_eq_factorial n
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [upperIncompletePochhammer_def, add_zero, show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by
      push_cast; ring,
    upperIncompleteGamma_nat_add_one n hx, ← show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by
      push_cast; ring,
    hgam, mul_assoc, mul_div_cancel_left₀ _ hfac]

/-- Strict separation of the $k$-fold Cauchy convolution coefficient from naive parameter scaling
for $k \ge 2$ and $x > 0$:
$\mathrm{Re}\bigl(([1; x]/\cdot!)^{\star k}_0\bigr) < \mathrm{Re}([k; x]_0)$. -/
theorem cauchyConvPow_incompletePochhammer_one_zero_lt {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : 0 < x) :
    (cauchyConvPow (incompletePochhammerTerm 1 x) k 0).re <
      (upperIncompletePochhammer (k : ℂ) x 0).re := by
  rw [cauchyConvPow_incompletePochhammerTerm_one_zero hx.le k,
    upperIncompletePochhammer_nat_zero_eq (by omega) hx.le]
  have hre_lhs : (Complex.exp (-(k : ℂ) * (x : ℂ))).re = Real.exp (-(k : ℝ) * x) := by
    rw [show -(k : ℂ) * (x : ℂ) = ((-(k : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_ofReal_re]
  have hre_rhs : (Complex.exp (-x) * ∑ j ∈ Finset.range k, (x : ℂ) ^ j / j !).re =
      Real.exp (-x) * ∑ j ∈ Finset.range k, x ^ j / j ! := by
    have hsum : (∑ j ∈ Finset.range k, (x : ℂ) ^ j / j !) =
        ((∑ j ∈ Finset.range k, x ^ j / j ! : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, hsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre_lhs, hre_rhs]
  have hsum_gt : 1 < ∑ j ∈ Finset.range k, x ^ j / j ! := by
    have h2 : Finset.range 2 ⊆ Finset.range k := Finset.range_mono hk
    have hle : ∑ j ∈ Finset.range 2, x ^ j / j ! ≤ ∑ j ∈ Finset.range k, x ^ j / j ! :=
      Finset.sum_le_sum_of_subset_of_nonneg h2 fun j _ _ ↦
        div_nonneg (pow_nonneg hx.le j) (Nat.cast_nonneg _)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hle
    linarith
  have hexp_lt : Real.exp (-(k : ℝ) * x) < Real.exp (-x) := by
    refine Real.exp_lt_exp.mpr ?_
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  calc Real.exp (-(k : ℝ) * x) < Real.exp (-x) := hexp_lt
    _ = Real.exp (-x) * 1 := (mul_one _).symm
    _ < Real.exp (-x) * ∑ j ∈ Finset.range k, x ^ j / j ! :=
        mul_lt_mul_of_pos_left hsum_gt (Real.exp_pos (-x))

/-- Origin separation witness between the $k$-fold Cauchy-convolution incomplete Prabhakar function
and naive parameter scaling: for every $\rho \in \mathbb{C}$, $\beta > 0$, integer $k \ge 2$, and
$x > 0$,
$\mathrm{Re}\bigl(E_{\rho, \beta}^{[1; x]\star k}(0)\bigr) <
\mathrm{Re}\bigl(E_{\rho, \beta}^{[k, x]}(0)\bigr)$. -/
theorem cauchyConvPrabhakar_one_zero_lt (ρ : ℂ) {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : 2 ≤ k)
    {x : ℝ} (hx : 0 < x) :
    (cauchyConvPrabhakar ρ (β : ℂ) 1 x k 0).re <
      (upperIncompleteMittagLeffler ρ (β : ℂ) (k : ℂ) x 0).re := by
  rw [cauchyConvPrabhakar_zero, upperIncompleteMittagLeffler_zero,
    ← cauchyConvPow_zero_right (incompletePochhammerTerm 1 x) k,
    Complex.Gamma_ofReal, div_ofReal_re, div_ofReal_re]
  exact div_lt_div_of_pos_right (cauchyConvPow_incompletePochhammer_one_zero_lt hk hx)
    (Real.Gamma_pos_of_pos hβ)

/-- Specific $k = 2$, $x = 1$, $m = 0$ evaluation:
`cauchyConvPow (incompletePochhammerTerm 1 1) 2 0 = Complex.exp (-2)`. -/
theorem cauchyConvPow_incompletePochhammerTerm_one_two_zero_eq :
    cauchyConvPow (incompletePochhammerTerm 1 1) 2 0 = Complex.exp (-2) := by
  simpa using cauchyConvPow_incompletePochhammerTerm_one_zero zero_le_one 2

/-- Specific $k = 2$, $x = 1$, $m = 1$ evaluation:
`cauchyConvPow (incompletePochhammerTerm 1 1) 2 1 = 4 * Complex.exp (-2)`. -/
theorem cauchyConvPow_incompletePochhammerTerm_one_two_one_eq :
    cauchyConvPow (incompletePochhammerTerm 1 1) 2 1 = 4 * Complex.exp (-2) := by
  have h0 : upperIncompletePochhammer 1 1 0 = Complex.exp (-1) := by
    simpa using upperIncompletePochhammer_one_nat 0 zero_le_one
  have h1 : upperIncompletePochhammer 1 1 1 = 2 * Complex.exp (-1) := by
    have h := upperIncompletePochhammer_one_nat 1 zero_le_one
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    simpa [mul_comm] using h
  rw [cauchyConvPow_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [cauchyConvPow_one, incompletePochhammerTerm_def, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_zero, Nat.cast_one, div_one]
  norm_num
  rw [h0, h1, show (-2 : ℂ) = (-1 : ℂ) + (-1 : ℂ) by ring, Complex.exp_add]
  ring

/-- Specific $k = 2$, $x = 1$, $m = 1$ evaluation of $[2; 1]_1 / 1! = 5\,\mathrm{e}^{-1}$. -/
theorem incompletePochhammerTerm_two_one_one_eq :
    incompletePochhammerTerm 2 1 1 = 5 * Complex.exp (-1) := by
  have h3 : (2 : ℂ) + 1 = ((2 : ℕ) : ℂ) + 1 := by norm_num
  have h2 : (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 := by norm_num
  rw [incompletePochhammerTerm_def, Nat.factorial_one, Nat.cast_one, div_one,
    upperIncompletePochhammer_def, h3, upperIncompleteGamma_nat_add_one 2 zero_le_one, h2,
    Complex.Gamma_nat_eq_factorial]
  norm_num [Finset.sum_range_succ, Nat.factorial]
  ring

/-- Strict separation witness at $k = 2$, $x = 1$, $m = 1$:
$4\mathrm{e}^{-2} < 5\mathrm{e}^{-1}$, so
$\mathrm{Re}\bigl(([1; 1]/\cdot!)^{\star 2}_1\bigr) < \mathrm{Re}([2; 1]_1 / 1!)$. -/
theorem cauchyConvPow_incompletePochhammer_one_two_one_lt :
    (cauchyConvPow (incompletePochhammerTerm 1 1) 2 1).re <
      (incompletePochhammerTerm 2 1 1).re := by
  rw [cauchyConvPow_incompletePochhammerTerm_one_two_one_eq,
    incompletePochhammerTerm_two_one_one_eq]
  have h1 : (4 * Complex.exp (-2)).re = 4 * Real.exp (-2) := by
    rw [← Complex.ofReal_re (4 * Real.exp (-2)), Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg]
    norm_num
  have h2 : (5 * Complex.exp (-1)).re = 5 * Real.exp (-1) := by
    rw [← Complex.ofReal_re (5 * Real.exp (-1)), Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg]
    norm_num
  rw [h1, h2, show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by ring, Real.exp_add]
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  nlinarith

end Complex

end
