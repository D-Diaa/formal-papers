module

public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.Analysis.Fourier.DuffinSchaeffer

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Sine-Type Entire Functions, Lagrange Kernels, and Separated Sampling Bounds

An entire function $F : \mathbb{C} \to \mathbb{C}$ is of *sine type* $\delta > 0$ with real zero
sequence $\lambda : \mathbb{Z} \to \mathbb{R}$ (`Complex.IsSineType δ F lam`) if its zeros are
uniformly separated ($|\lambda_i - \lambda_j| \ge \mu > 0$ for $i \ne j$), $\{\lambda_j : j \in
\mathbb{Z}\}$ is the exact zero set of $F$ in $\mathbb{C}$, $|F(z)| \le C_1 e^{\delta |\mathrm{Im}
z|}$ globally, and for every $\eta > 0$ there exists $c_\eta > 0$ such that $|F(z)| \ge c_\eta
e^{\delta |\mathrm{Im} z|}$ whenever $\inf_{j \in \mathbb{Z}} |z - \lambda_j| \ge \eta$. When all
zeros are simple ($F'(\lambda_j) \ne 0$), $F$ is of *simple sine type*
(`Complex.IsSimpleSineType δ F lam`), and the associated Lagrange interpolating kernels
$$L_j(z) = \frac{F(z)}{F'(\lambda_j)(z - \lambda_j)} = \frac{\mathrm{dslope}\,F\,\lambda_j\,z}{
  F'(\lambda_j)}$$
are entire functions satisfying $L_j(\lambda_k) = \delta_{jk}$.

Building on complex Cauchy integral estimates, `MeasureTheory.IsBandLimited`, and the separated
exponential Bessel inequality `Fourier.isBesselFamily_expIccPiLp_of_separated`, this module
establishes:
1. Basic structure, injectivity, and entire Lagrange kernel APIs (`Complex.IsSineType`,
   `Complex.IsSimpleSineType`, `Complex.lagrangeKernel`).
2. Canonical positive witness $z \mapsto \sin(\pi z)$ (`Complex.isSimpleSineType_sin_pi_mul`) and
   double-root sharpness witness $z \mapsto \sin^2(\pi z / 2)$
   (`Complex.isSineType_sin_half_pi_sq`, `Complex.deriv_sin_half_pi_sq_eq_zero`,
   `Complex.not_isSimpleSineType_sin_half_pi_sq`).
3. Uniform Cauchy lower derivative bounds $|F'(\lambda_j)|^{-1} \le K$, uniform local divided
   difference bounds $|\mathrm{dslope}\,F\,\lambda_j\,x| \le K$ for $|x - \lambda_j| \le 1$, and
   uniform pointwise $\ell^2$ summability $\sum_{j \in \mathbb{Z}} |L_j(x)|^2 \le C$ on
   $\mathbb{R}$.
4. The Plancherel–Pólya / Bessel separated sampling inequality
   (`MeasureTheory.IsBandLimited.exists_tsum_norm_eval_sq_le_of_separated` and
   `Complex.IsSimpleSineType.exists_tsum_norm_eval_sq_le`) controlling $\sum_j |f(\lambda_j)|^2$ by
   $C \|f\|_{L^2(\mathbb{R})}^2$ for continuous $\delta$-band-limited functions.

## Main declarations

* `Complex.IsSineType`, `Complex.isSineType_def`, `Complex.isSineType_iff`: sine-type entire
  function predicate and basic projections (`.pos`, `.differentiable`, `.separated`, `.injective`,
  `.zero_iff`, `.apply_eq_zero`, `.upper_bound`, `.lower_bound`).
* `Complex.IsSimpleSineType`, `Complex.isSimpleSineType_def`, `Complex.isSimpleSineType_iff`,
  `Complex.IsSimpleSineType.toIsSineType`, `Complex.IsSimpleSineType.deriv_ne_zero`: simple-zero
  refinement of `Complex.IsSineType`.
* `Complex.lagrangeKernel`, `Complex.lagrangeKernel_def`, `Complex.lagrangeKernel_of_ne`,
  `Complex.lagrangeKernel_self`, `Complex.lagrangeKernel_zero_of_ne`,
  `Complex.differentiable_lagrangeKernel`, `Complex.continuous_lagrangeKernel`: entire Lagrange
  cardinal kernels via `dslope`.
* `Complex.isSimpleSineType_sin_pi_mul`, `Complex.isSineType_sin_half_pi_sq`,
  `Complex.deriv_sin_half_pi_sq_eq_zero`, `Complex.not_isSimpleSineType_sin_half_pi_sq`: canonical
  witnesses and simple-zero sharpness.
* `Complex.IsSimpleSineType.exists_norm_inv_deriv_le`,
  `Complex.IsSimpleSineType.exists_norm_dslope_le`,
  `Complex.IsSimpleSineType.exists_tsum_norm_lagrangeKernel_sq_le`: Cauchy derivative, local slope,
  and uniform $\ell^2$ Lagrange kernel bounds.
* `MeasureTheory.IsBandLimited.exists_tsum_norm_eval_sq_le_of_separated`,
  `Complex.IsSimpleSineType.exists_tsum_norm_eval_sq_le`: separated Plancherel–Pólya / Bessel $L^2$
  sampling inequalities.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace Topology

namespace Complex

/-! ### Sine-type predicates and Lagrange interpolating kernels -/

section Defs

/-- An entire function `F : ℂ → ℂ` is of sine type `δ > 0` with real zero sequence `lam : ℤ → ℝ` if
`lam` is uniformly separated, `{lam j | j : ℤ}` is the exact zero locus of `F` in `ℂ`, `‖F z‖` is
globally bounded above by `C₁ * exp (δ * |z.im|)`, and `‖F z‖` is bounded below by
`c * exp (δ * |z.im|)` uniformly away from `{lam j | j : ℤ}`. -/
def IsSineType (δ : ℝ) (F : ℂ → ℂ) (lam : ℤ → ℝ) : Prop :=
  0 < δ ∧ Differentiable ℂ F ∧
    (∃ μ > 0, ∀ i j : ℤ, i ≠ j → μ ≤ |lam i - lam j|) ∧
    (∀ z : ℂ, F z = 0 ↔ ∃ j : ℤ, z = (lam j : ℂ)) ∧
    (∃ C₁ > 0, ∀ z : ℂ, ‖F z‖ ≤ C₁ * Real.exp (δ * |z.im|)) ∧
    (∀ η > 0, ∃ c > 0, ∀ z : ℂ,
      (∀ j : ℤ, η ≤ ‖z - (lam j : ℂ)‖) → c * Real.exp (δ * |z.im|) ≤ ‖F z‖)

/-- Definitional unfolding of `Complex.IsSineType`. -/
theorem isSineType_def (δ : ℝ) (F : ℂ → ℂ) (lam : ℤ → ℝ) :
    IsSineType δ F lam =
      (0 < δ ∧ Differentiable ℂ F ∧
        (∃ μ > 0, ∀ i j : ℤ, i ≠ j → μ ≤ |lam i - lam j|) ∧
        (∀ z : ℂ, F z = 0 ↔ ∃ j : ℤ, z = (lam j : ℂ)) ∧
        (∃ C₁ > 0, ∀ z : ℂ, ‖F z‖ ≤ C₁ * Real.exp (δ * |z.im|)) ∧
        (∀ η > 0, ∃ c > 0, ∀ z : ℂ,
          (∀ j : ℤ, η ≤ ‖z - (lam j : ℂ)‖) → c * Real.exp (δ * |z.im|) ≤ ‖F z‖)) := by
  rfl

/-- Logical characterization of `Complex.IsSineType`. -/
@[simp, grind =]
theorem isSineType_iff {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ} :
    IsSineType δ F lam ↔
      0 < δ ∧ Differentiable ℂ F ∧
        (∃ μ > 0, ∀ i j : ℤ, i ≠ j → μ ≤ |lam i - lam j|) ∧
        (∀ z : ℂ, F z = 0 ↔ ∃ j : ℤ, z = (lam j : ℂ)) ∧
        (∃ C₁ > 0, ∀ z : ℂ, ‖F z‖ ≤ C₁ * Real.exp (δ * |z.im|)) ∧
        (∀ η > 0, ∃ c > 0, ∀ z : ℂ,
          (∀ j : ℤ, η ≤ ‖z - (lam j : ℂ)‖) → c * Real.exp (δ * |z.im|) ≤ ‖F z‖) :=
  Iff.rfl

/-- Exponential type positivity `0 < δ` for `Complex.IsSineType`. -/
theorem IsSineType.pos {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ} (hF : IsSineType δ F lam) : 0 < δ :=
  hF.1

/-- Entireness (`Differentiable ℂ F`) for `Complex.IsSineType`. -/
theorem IsSineType.differentiable {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSineType δ F lam) : Differentiable ℂ F :=
  hF.2.1

/-- Uniform separation of the real zero sequence `lam` for `Complex.IsSineType`. -/
theorem IsSineType.separated {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ} (hF : IsSineType δ F lam) :
    ∃ μ > 0, ∀ i j : ℤ, i ≠ j → μ ≤ |lam i - lam j| :=
  hF.2.2.1

/-- Injectivity of the zero sequence `lam` of a sine-type entire function. -/
theorem IsSineType.injective {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ} (hF : IsSineType δ F lam) :
    Function.Injective lam := by
  obtain ⟨μ, hμ, hsep⟩ := hF.separated
  intro i j hij
  by_contra hne
  have hle := hsep i j hne
  rw [hij, sub_self, abs_zero] at hle
  linarith

/-- Characterization of the zeros of `F` in `ℂ` as `{lam j | j : ℤ}`. -/
theorem IsSineType.zero_iff {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ} (hF : IsSineType δ F lam)
    (z : ℂ) : F z = 0 ↔ ∃ j : ℤ, z = (lam j : ℂ) :=
  hF.2.2.2.1 z

/-- Every node `lam j` is a zero of `F`. -/
theorem IsSineType.apply_eq_zero {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ} (hF : IsSineType δ F lam)
    (j : ℤ) : F (lam j : ℂ) = 0 :=
  (hF.zero_iff (lam j : ℂ)).mpr ⟨j, rfl⟩

/-- Global exponential-type upper bound `‖F z‖ ≤ C₁ * exp (δ * |z.im|)`. -/
theorem IsSineType.upper_bound {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ} (hF : IsSineType δ F lam) :
    ∃ C₁ > 0, ∀ z : ℂ, ‖F z‖ ≤ C₁ * Real.exp (δ * |z.im|) :=
  hF.2.2.2.2.1

/-- Exponential-type lower bound `c * exp (δ * |z.im|) ≤ ‖F z‖` at distance at least `η > 0` from
every zero `lam j`. -/
theorem IsSineType.lower_bound {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ} (hF : IsSineType δ F lam)
    {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ z : ℂ, (∀ j : ℤ, η ≤ ‖z - (lam j : ℂ)‖) →
      c * Real.exp (δ * |z.im|) ≤ ‖F z‖ :=
  hF.2.2.2.2.2 η hη

/-- An entire function `F : ℂ → ℂ` is of simple sine type `δ` with zero sequence `lam : ℤ → ℝ` if
it satisfies `IsSineType δ F lam` and every zero `lam j` is simple (`deriv F (lam j) ≠ 0`). -/
def IsSimpleSineType (δ : ℝ) (F : ℂ → ℂ) (lam : ℤ → ℝ) : Prop :=
  IsSineType δ F lam ∧ ∀ j : ℤ, deriv F (lam j : ℂ) ≠ 0

/-- Definitional unfolding of `Complex.IsSimpleSineType`. -/
theorem isSimpleSineType_def (δ : ℝ) (F : ℂ → ℂ) (lam : ℤ → ℝ) :
    IsSimpleSineType δ F lam = (IsSineType δ F lam ∧ ∀ j : ℤ, deriv F (lam j : ℂ) ≠ 0) := by
  rfl

/-- Logical characterization of `Complex.IsSimpleSineType`. -/
@[simp, grind =]
theorem isSimpleSineType_iff {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ} :
    IsSimpleSineType δ F lam ↔ IsSineType δ F lam ∧ ∀ j : ℤ, deriv F (lam j : ℂ) ≠ 0 :=
  Iff.rfl

/-- Underlying `IsSineType` structure of a simple sine-type function. -/
theorem IsSimpleSineType.toIsSineType {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSimpleSineType δ F lam) : IsSineType δ F lam :=
  hF.1

/-- Nonvanishing of `deriv F` at every node `lam j` for `Complex.IsSimpleSineType`. -/
theorem IsSimpleSineType.deriv_ne_zero {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSimpleSineType δ F lam) (j : ℤ) : deriv F (lam j : ℂ) ≠ 0 :=
  hF.2 j

private lemma differentiable_dslope_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (μ : ℂ) : Differentiable ℂ (dslope F μ) :=
  analyticOnNhd_univ_iff_differentiable.mp
    ((analyticOnNhd_univ_iff_differentiable.mpr hF).dslope μ)

/-- The Lagrange interpolating kernel associated to `F : ℂ → ℂ` at node `μ : ℂ`, defined globally
via `dslope` as `dslope F μ z / deriv F μ`. -/
def lagrangeKernel (F : ℂ → ℂ) (μ z : ℂ) : ℂ :=
  dslope F μ z / deriv F μ

/-- Definitional unfolding of `Complex.lagrangeKernel`. -/
theorem lagrangeKernel_def (F : ℂ → ℂ) (μ z : ℂ) :
    lagrangeKernel F μ z = dslope F μ z / deriv F μ := by
  rfl

/-- Away from a zero `μ` of `F`, `lagrangeKernel F μ z` equals `F z / (deriv F μ * (z - μ))`. -/
theorem lagrangeKernel_of_ne {F : ℂ → ℂ} {μ z : ℂ} (hFμ : F μ = 0) (hz : z ≠ μ) :
    lagrangeKernel F μ z = F z / (deriv F μ * (z - μ)) := by
  rw [lagrangeKernel_def, dslope_of_ne F hz, slope_def_field, hFμ, sub_zero, div_div,
    mul_comm (z - μ)]

/-- At `z = μ`, `lagrangeKernel F μ μ = 1` whenever `deriv F μ ≠ 0`. -/
@[simp]
theorem lagrangeKernel_self {F : ℂ → ℂ} {μ : ℂ} (hderiv : deriv F μ ≠ 0) :
    lagrangeKernel F μ μ = 1 := by
  rw [lagrangeKernel_def, dslope_same, div_self hderiv]

/-- Kronecker vanishing `lagrangeKernel F (lam j) (lam k) = 0` for distinct nodes `k ≠ j` of a
simple sine-type entire function. -/
theorem lagrangeKernel_zero_of_ne {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSimpleSineType δ F lam) {j k : ℤ} (hkj : k ≠ j) :
    lagrangeKernel F (lam j : ℂ) (lam k : ℂ) = 0 := by
  have hne : (lam k : ℂ) ≠ (lam j : ℂ) :=
    ofReal_injective.ne (hF.toIsSineType.injective.ne hkj)
  rw [lagrangeKernel_of_ne (hF.toIsSineType.apply_eq_zero j) hne,
    hF.toIsSineType.apply_eq_zero k, zero_div]

/-- If `F : ℂ → ℂ` is entire, then `lagrangeKernel F μ` is entire for every `μ : ℂ`. -/
@[fun_prop]
theorem differentiable_lagrangeKernel {F : ℂ → ℂ} (hF : Differentiable ℂ F) (μ : ℂ) :
    Differentiable ℂ (lagrangeKernel F μ) :=
  (differentiable_dslope_of_differentiable hF μ).div_const (deriv F μ)

/-- If `F : ℂ → ℂ` is entire, then `lagrangeKernel F μ` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_lagrangeKernel {F : ℂ → ℂ} (hF : Differentiable ℂ F) (μ : ℂ) :
    Continuous (lagrangeKernel F μ) :=
  (differentiable_lagrangeKernel hF μ).continuous

end Defs

/-! ### Trigonometric positive witness and double-root sharpness counterexample -/

section Witnesses

private lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  refine (PaperLib.Complex.norm_sin_le_cosh_im w).trans ?_
  rw [Real.cosh_eq]
  have h1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have h2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

private lemma abs_sinh_im_le_norm_sin (w : ℂ) : |Real.sinh w.im| ≤ ‖Complex.sin w‖ := by
  have hsq : Real.sinh w.im ^ 2 ≤ ‖Complex.sin w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sin_eq, Complex.normSq_apply]
    have hre : (sin (w.re : ℂ) * cosh (w.im : ℂ) +
        cos (w.re : ℂ) * sinh (w.im : ℂ) * I).re = Real.sin w.re * Real.cosh w.im := by
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh]
    have him : (sin (w.re : ℂ) * cosh (w.im : ℂ) +
        cos (w.re : ℂ) * sinh (w.im : ℂ) * I).im = Real.cos w.re * Real.sinh w.im := by
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh]
    rw [hre, him]
    have htrig := Real.sin_sq_add_cos_sq w.re
    have hhyp := Real.cosh_sq_sub_sinh_sq w.im
    nlinarith [sq_nonneg (Real.sin w.re)]
  simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq

private lemma exists_lower_bound_sin {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ c₀ > 0, ∀ w : ℂ, (∀ j : ℤ, η₀ ≤ ‖w - (j : ℂ) * Real.pi‖) →
      c₀ * Real.exp |w.im| ≤ ‖Complex.sin w‖ := by
  set δ₀ : ℝ := min (η₀ / 2) 1
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hη₀) zero_lt_one
  set c₁ : ℝ := (1 - Real.exp (-2 * δ₀)) / 2
  have hc₁_pos : 0 < c₁ := by
    have hexp_lt : Real.exp (-2 * δ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [c₁]; linarith
  set c₂ : ℝ := 2 * δ₀ / (Real.pi * Real.exp 1)
  have hc₂_pos : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂, lt_min hc₁_pos hc₂_pos, fun w hw ↦ ?_⟩
  rcases le_or_gt δ₀ |w.im| with him | him
  · have hsinh : c₁ * Real.exp |w.im| ≤ |Real.sinh w.im| := by
      have hsq_eq : abs (Real.sinh |w.im|) = |Real.sinh w.im| := by
        rcases abs_choice w.im with h | h <;> simp [h]
      have hexp_le : Real.exp (-2 * |w.im|) ≤ Real.exp (-2 * δ₀) :=
        Real.exp_le_exp.mpr (by linarith)
      have hid : ((1 - Real.exp (-2 * |w.im|)) / 2) * Real.exp |w.im| =
          Real.sinh |w.im| := by
        rw [Real.sinh_eq]
        calc ((1 - Real.exp (-2 * |w.im|)) / 2) * Real.exp |w.im|
            = (Real.exp |w.im| - Real.exp (-2 * |w.im|) * Real.exp |w.im|) / 2 := by ring
          _ = (Real.exp |w.im| - Real.exp (-|w.im|)) / 2 := by
              rw [← Real.exp_add, show -2 * |w.im| + |w.im| = -|w.im| by ring]
      have hle_raw : c₁ * Real.exp |w.im| ≤ Real.sinh |w.im| := by
        rw [← hid]
        exact mul_le_mul_of_nonneg_right (by dsimp only [c₁]; linarith) (Real.exp_pos _).le
      exact hle_raw.trans ((le_abs_self _).trans_eq hsq_eq)
    exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (Real.exp_pos _).le).trans
      (hsinh.trans (abs_sinh_im_le_norm_sin w))
  · let j : ℤ := ⌊w.re / Real.pi + 1 / 2⌋
    have hj_le : (j : ℝ) ≤ w.re / Real.pi + 1 / 2 := Int.floor_le _
    have hj_gt : w.re / Real.pi + 1 / 2 - 1 < (j : ℝ) := Int.sub_one_lt_floor _
    have hre_le : |w.re - (j : ℝ) * Real.pi| ≤ Real.pi / 2 := by
      rw [abs_le]
      have h1 := (le_div_iff₀ Real.pi_pos).mp (by linarith : (j : ℝ) - 1 / 2 ≤ w.re / Real.pi)
      have h2 := (div_le_iff₀ Real.pi_pos).mp (by linarith : w.re / Real.pi ≤ (j : ℝ) + 1 / 2)
      exact ⟨by linarith, by linarith⟩
    have hnorm_le : ‖w - (j : ℂ) * Real.pi‖ ≤ |w.re - (j : ℝ) * Real.pi| + |w.im| := by
      have h := Complex.norm_le_abs_re_add_abs_im (w - (j : ℂ) * Real.pi)
      simpa using h
    have hre_ge : δ₀ ≤ |w.re - (j : ℝ) * Real.pi| := by
      have h1 := hw j
      have h2 : δ₀ ≤ η₀ / 2 := min_le_left _ _
      linarith
    have hsin_eq : |Real.sin w.re| = Real.sin |w.re - (j : ℝ) * Real.pi| := by
      have hshift : Real.sin w.re = (-1 : ℝ) ^ j * Real.sin (w.re - (j : ℝ) * Real.pi) := by
        have h := Real.sin_add_int_mul_pi (w.re - (j : ℝ) * Real.pi) j
        rwa [sub_add_cancel] at h
      rw [hshift, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      have habs_pi : |w.re - (j : ℝ) * Real.pi| ≤ Real.pi :=
        hre_le.trans (by linarith [Real.pi_pos])
      rcases le_total 0 (w.re - (j : ℝ) * Real.pi) with h0 | h0
      · have hle_pi : w.re - (j : ℝ) * Real.pi ≤ Real.pi := (abs_le.mp habs_pi).2
        rw [abs_of_nonneg h0,
          abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨h0, hle_pi⟩)]
      · have hle_pi : -(w.re - (j : ℝ) * Real.pi) ≤ Real.pi := by
          linarith [(abs_le.mp habs_pi).1]
        rw [abs_of_nonpos h0, ← neg_neg (w.re - (j : ℝ) * Real.pi), Real.sin_neg, abs_neg,
          neg_neg, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨neg_nonneg.mpr h0, hle_pi⟩)]
    have hjordan : 2 / Real.pi * δ₀ ≤ |Real.sin w.re| := by
      rw [hsin_eq]
      calc 2 / Real.pi * δ₀
          ≤ 2 / Real.pi * |w.re - (j : ℝ) * Real.pi| := by gcongr
        _ ≤ Real.sin |w.re - (j : ℝ) * Real.pi| :=
            Real.mul_le_sin (abs_nonneg _) hre_le
    have hexp_le : Real.exp |w.im| ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (him.le.trans (min_le_right _ _))
    calc min c₁ c₂ * Real.exp |w.im|
        ≤ c₂ * Real.exp 1 := mul_le_mul (min_le_right _ _) hexp_le (Real.exp_pos _).le hc₂_pos.le
      _ = 2 / Real.pi * δ₀ := by
          dsimp only [c₂]; field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']
      _ ≤ |Real.sin w.re| := hjordan
      _ ≤ ‖Complex.sin w‖ := PaperLib.Complex.abs_sin_re_le_norm_sin w

/-- Canonical positive witness: `z ↦ Complex.sin (π * z)` is a simple sine-type entire function of
exponential type `π` with integer zeros `j ↦ (j : ℝ)`. -/
theorem isSimpleSineType_sin_pi_mul :
    IsSimpleSineType Real.pi (fun z ↦ Complex.sin (Real.pi * z)) (fun j : ℤ ↦ (j : ℝ)) := by
  have hpi_c : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  refine ⟨⟨Real.pi_pos, by fun_prop, ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩, fun z ↦ ?_,
    ⟨1, zero_lt_one, fun z ↦ ?_⟩, fun η hη ↦ ?_⟩, fun j ↦ ?_⟩
  · dsimp only
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
  · rw [Complex.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, mul_left_cancel₀ hpi_c (by simpa [mul_comm] using hk)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by simp [mul_comm]⟩
  · have him : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
      simp [abs_of_pos Real.pi_pos]
    simpa [one_mul, him] using norm_sin_le_exp_abs_im ((Real.pi : ℂ) * z)
  · obtain ⟨c₀, hc₀, hlow⟩ := exists_lower_bound_sin (mul_pos Real.pi_pos hη)
    refine ⟨c₀, hc₀, fun z hz ↦ ?_⟩
    have him : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
      simp [abs_of_pos Real.pi_pos]
    rw [← him]
    refine hlow ((Real.pi : ℂ) * z) fun j ↦ ?_
    have hdist : ‖(Real.pi : ℂ) * z - (j : ℂ) * Real.pi‖ = Real.pi * ‖z - (j : ℂ)‖ := by
      rw [show (Real.pi : ℂ) * z - (j : ℂ) * Real.pi = (Real.pi : ℂ) * (z - (j : ℂ)) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [hdist]
    exact mul_le_mul_of_nonneg_left (by simpa using hz j) Real.pi_pos.le
  · dsimp only
    have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z) (Real.pi : ℂ) (j : ℂ) := by
      simpa using (hasDerivAt_id (j : ℂ)).const_mul (Real.pi : ℂ)
    have hd : HasDerivAt (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z))
        (Complex.cos ((Real.pi : ℂ) * (j : ℂ)) * (Real.pi : ℂ)) (j : ℂ) := by
      simpa only [Function.comp_def] using
        (Complex.hasDerivAt_sin ((Real.pi : ℂ) * (j : ℂ))).comp (j : ℂ) hlin
    rw [Complex.ofReal_intCast, hd.deriv]
    have hsin0 : Complex.sin ((Real.pi : ℂ) * (j : ℂ)) = 0 :=
      Complex.sin_eq_zero_iff.mpr ⟨j, by ring⟩
    have hcos_ne : Complex.cos ((Real.pi : ℂ) * (j : ℂ)) ≠ 0 := by
      rcases Complex.sin_eq_zero_iff_cos_eq.mp hsin0 with hc | hc <;> simp [hc]
    exact mul_ne_zero hcos_ne hpi_c

/-- Sharpness witness: `z ↦ (Complex.sin (π * z / 2)) ^ 2` satisfies `IsSineType π` with
even-integer zeros `j ↦ 2 * (j : ℝ)`. -/
theorem isSineType_sin_half_pi_sq :
    IsSineType Real.pi (fun z ↦ (Complex.sin (Real.pi * z / 2)) ^ 2)
      (fun j : ℤ ↦ 2 * (j : ℝ)) := by
  have hpi_c : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  refine ⟨Real.pi_pos, by fun_prop, ⟨2, zero_lt_two, fun i j hij ↦ ?_⟩, fun z ↦ ?_,
    ⟨1, zero_lt_one, fun z ↦ ?_⟩, fun η hη ↦ ?_⟩
  · dsimp only
    have habs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
    calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * |(i : ℝ) - (j : ℝ)| := by gcongr
      _ = |2 * (i : ℝ) - 2 * (j : ℝ)| := by rw [← mul_sub, abs_mul, abs_two]
  · rw [sq_eq_zero_iff, Complex.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      push_cast
      have h1 : (Real.pi : ℂ) * z = (Real.pi : ℂ) * (2 * (k : ℂ)) := by
        calc (Real.pi : ℂ) * z = 2 * ((Real.pi : ℂ) * z / 2) := by ring
          _ = 2 * ((k : ℂ) * Real.pi) := by rw [hk]
          _ = (Real.pi : ℂ) * (2 * (k : ℂ)) := by ring
      exact mul_left_cancel₀ hpi_c h1
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
  · have him : |((Real.pi : ℂ) * z / 2).im| = (Real.pi / 2) * |z.im| := by
      rw [show (Real.pi : ℂ) * z / 2 = ((Real.pi / 2 : ℝ) : ℂ) * z by push_cast; ring]
      simp [abs_of_pos (half_pos Real.pi_pos)]
    have h1 := norm_sin_le_exp_abs_im ((Real.pi : ℂ) * z / 2)
    rw [him] at h1
    calc ‖Complex.sin ((Real.pi : ℂ) * z / 2) ^ 2‖
        = ‖Complex.sin ((Real.pi : ℂ) * z / 2)‖ ^ 2 := norm_pow _ 2
      _ ≤ (Real.exp ((Real.pi / 2) * |z.im|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 1 * Real.exp (Real.pi * |z.im|) := by
          rw [one_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  · obtain ⟨c₀, hc₀, hlow⟩ := exists_lower_bound_sin (mul_pos (half_pos Real.pi_pos) hη)
    refine ⟨c₀ ^ 2, sq_pos_of_pos hc₀, fun z hz ↦ ?_⟩
    have him : |((Real.pi : ℂ) * z / 2).im| = (Real.pi / 2) * |z.im| := by
      rw [show (Real.pi : ℂ) * z / 2 = ((Real.pi / 2 : ℝ) : ℂ) * z by push_cast; ring]
      simp [abs_of_pos (half_pos Real.pi_pos)]
    have h1 : c₀ * Real.exp ((Real.pi / 2) * |z.im|) ≤
        ‖Complex.sin ((Real.pi : ℂ) * z / 2)‖ := by
      rw [← him]
      refine hlow ((Real.pi : ℂ) * z / 2) fun j ↦ ?_
      have hdist : ‖(Real.pi : ℂ) * z / 2 - (j : ℂ) * Real.pi‖ =
          (Real.pi / 2) * ‖z - ((2 * (j : ℝ) : ℝ) : ℂ)‖ := by
        rw [show (Real.pi : ℂ) * z / 2 - (j : ℂ) * Real.pi =
            ((Real.pi / 2 : ℝ) : ℂ) * (z - ((2 * (j : ℝ) : ℝ) : ℂ)) by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos Real.pi_pos).le]
      rw [hdist]
      exact mul_le_mul_of_nonneg_left (hz j) (half_pos Real.pi_pos).le
    calc c₀ ^ 2 * Real.exp (Real.pi * |z.im|)
        = (c₀ * Real.exp ((Real.pi / 2) * |z.im|)) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ ‖Complex.sin ((Real.pi : ℂ) * z / 2)‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = ‖Complex.sin ((Real.pi : ℂ) * z / 2) ^ 2‖ := (norm_pow _ 2).symm

/-- Every node `2 * j` of `z ↦ (Complex.sin (π * z / 2)) ^ 2` is a critical zero with vanishing
derivative, demonstrating that `IsSineType` does not imply `IsSimpleSineType`. -/
theorem deriv_sin_half_pi_sq_eq_zero (j : ℤ) :
    deriv (fun z ↦ (Complex.sin (Real.pi * z / 2)) ^ 2) ((2 * (j : ℝ) : ℝ) : ℂ) = 0 := by
  set z₀ : ℂ := ((2 * (j : ℝ) : ℝ) : ℂ)
  have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) z₀ := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm] using
      ((hasDerivAt_id z₀).const_mul (Real.pi : ℂ)).div_const (2 : ℂ)
  have hsin_deriv : HasDerivAt (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z / 2))
      (Complex.cos ((Real.pi : ℂ) * z₀ / 2) * ((Real.pi : ℂ) / 2)) z₀ := by
    simpa only [Function.comp_def] using
      (Complex.hasDerivAt_sin ((Real.pi : ℂ) * z₀ / 2)).comp z₀ hlin
  have hd : HasDerivAt (fun z : ℂ ↦ (Complex.sin ((Real.pi : ℂ) * z / 2)) ^ 2)
      ((2 : ℕ) * Complex.sin ((Real.pi : ℂ) * z₀ / 2) ^ (2 - 1) *
        (Complex.cos ((Real.pi : ℂ) * z₀ / 2) * ((Real.pi : ℂ) / 2))) z₀ :=
    hsin_deriv.pow 2
  rw [hd.deriv]
  have hsin0 : Complex.sin ((Real.pi : ℂ) * z₀ / 2) = 0 :=
    Complex.sin_eq_zero_iff.mpr ⟨j, by dsimp only [z₀]; push_cast; ring⟩
  simp [hsin0]

/-- `z ↦ (Complex.sin (π * z / 2)) ^ 2` is a sine-type function that is not of simple sine type. -/
theorem not_isSimpleSineType_sin_half_pi_sq :
    ¬ IsSimpleSineType Real.pi (fun z ↦ (Complex.sin (Real.pi * z / 2)) ^ 2)
      (fun j : ℤ ↦ 2 * (j : ℝ)) :=
  fun h ↦ h.deriv_ne_zero 0 (deriv_sin_half_pi_sq_eq_zero 0)

end Witnesses

/-! ### Cauchy derivative and slope bounds and uniform `ℓ²` Lagrange kernel sum -/

section CauchyAndKernelBounds

private lemma norm_le_of_differentiableOn_closedBall {g : ℂ → ℂ} {c w : ℂ} {R M : ℝ}
    (hg : DifferentiableOn ℂ g (closedBall c R)) (hw : w ∈ ball c R)
    (hM : ∀ z ∈ sphere c R, ‖(z - w)⁻¹ • g z‖ ≤ M) :
    ‖g w‖ ≤ R * M := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hcauchy := hg.circleIntegral_sub_inv_smul hw
  have hbd := circleIntegral.norm_integral_le_of_norm_le_const hR.le hM
  rw [hcauchy, norm_smul, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hbd
  exact le_of_mul_le_mul_left (by simpa [mul_assoc] using hbd) (by positivity : 0 < 2 * Real.pi)

/-- **Uniform lower derivative bound at simple sine-type nodes**: for any simple sine-type function
`F`, there exists `K > 0` such that `‖(deriv F (lam j))⁻¹‖ ≤ K` for all `j : ℤ`. -/
theorem IsSimpleSineType.exists_norm_inv_deriv_le {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSimpleSineType δ F lam) :
    ∃ K > 0, ∀ j : ℤ, ‖(deriv F (lam j : ℂ))⁻¹‖ ≤ K := by
  obtain ⟨μ, hμ, hsep⟩ := hF.toIsSineType.separated
  obtain ⟨c, hc_pos, hlow⟩ := hF.toIsSineType.lower_bound (half_pos hμ)
  refine ⟨μ / (2 * c), by positivity, fun j ↦ ?_⟩
  let D : ℂ → ℂ := dslope F (lam j : ℂ)
  have hD_diff : Differentiable ℂ D :=
    differentiable_dslope_of_differentiable hF.toIsSineType.differentiable (lam j : ℂ)
  have hD_ne : ∀ z ∈ closedBall (lam j : ℂ) (μ / 2), D z ≠ 0 := fun z hz hDz ↦ by
    rcases eq_or_ne z (lam j : ℂ) with rfl | hne
    · exact hF.deriv_ne_zero j (by simpa [D] using hDz)
    · have hFz : F z = 0 := by
        have h := sub_smul_dslope_of_zero (hF.toIsSineType.apply_eq_zero j) z
        simpa [D, hDz] using h.symm
      obtain ⟨k, rfl⟩ := (hF.toIsSineType.zero_iff z).mp hFz
      have hkj : k ≠ j := fun h ↦ hne (by rw [h])
      have hdist : |lam k - lam j| ≤ μ / 2 := by
        simpa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using mem_closedBall.mp hz
      linarith [hsep k j hkj]
  have hinv_diffOn : DifferentiableOn ℂ (fun z ↦ (D z)⁻¹) (closedBall (lam j : ℂ) (μ / 2)) :=
    fun z hz ↦ ((hD_diff z).inv (hD_ne z hz)).differentiableWithinAt
  have hbd := norm_le_of_differentiableOn_closedBall hinv_diffOn
    (mem_ball_self (half_pos hμ)) (M := 1 / c) fun z hz ↦ by
      have hnorm_sub : ‖z - (lam j : ℂ)‖ = μ / 2 := by simpa [dist_eq_norm] using hz
      have hne : z ≠ (lam j : ℂ) := fun h ↦ by
        rw [h, sub_self, norm_zero] at hnorm_sub
        linarith
      have hall_sep : ∀ k : ℤ, μ / 2 ≤ ‖z - (lam k : ℂ)‖ := fun k ↦ by
        rcases eq_or_ne k j with rfl | hkj
        · exact hnorm_sub.ge
        · have hkj_norm : μ ≤ ‖(lam j : ℂ) - (lam k : ℂ)‖ := by
            simpa [← Complex.ofReal_sub, Complex.norm_real, abs_sub_comm] using hsep k j hkj
          have htri := norm_sub_le_norm_sub_add_norm_sub (lam j : ℂ) z (lam k : ℂ)
          rw [norm_sub_rev (lam j : ℂ) z, hnorm_sub] at htri
          linarith
      have hFz_ge : c ≤ ‖F z‖ := by
        calc c = c * 1 := (mul_one c).symm
          _ ≤ c * Real.exp (δ * |z.im|) :=
              mul_le_mul_of_nonneg_left
                (Real.one_le_exp (mul_nonneg hF.toIsSineType.pos.le (abs_nonneg _))) hc_pos.le
          _ ≤ ‖F z‖ := hlow z hall_sep
      have hFz_pos : 0 < ‖F z‖ := lt_of_lt_of_le hc_pos hFz_ge
      have hDz_norm : ‖D z‖ = ‖F z‖ / (μ / 2) := by
        rw [show D z = slope F (lam j : ℂ) z from dslope_of_ne F hne, slope_def_field,
          hF.toIsSineType.apply_eq_zero j, sub_zero, norm_div, hnorm_sub]
      rw [smul_eq_mul, norm_mul, norm_inv, norm_inv, hnorm_sub, hDz_norm]
      have hsimp : (μ / 2)⁻¹ * (‖F z‖ / (μ / 2))⁻¹ = 1 / ‖F z‖ := by
        field_simp [hμ.ne', hFz_pos.ne']
      rw [hsimp]
      exact one_div_le_one_div_of_le hc_pos hFz_ge
  have hbd0 : ‖(deriv F (lam j : ℂ))⁻¹‖ ≤ (μ / 2) * (1 / c) := by simpa [D] using hbd
  exact hbd0.trans_eq (by ring)

/-- **Uniform local divided-difference bound**: for any simple sine-type function `F`, there exists
`K > 0` such that `‖dslope F (lam j) x‖ ≤ K` for all `j : ℤ` and `x : ℝ` with `|x - lam j| ≤ 1`. -/
theorem IsSimpleSineType.exists_norm_dslope_le {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSimpleSineType δ F lam) :
    ∃ K > 0, ∀ (j : ℤ) (x : ℝ), |x - lam j| ≤ 1 → ‖dslope F (lam j : ℂ) (x : ℂ)‖ ≤ K := by
  obtain ⟨C₁, hC₁_pos, hup⟩ := hF.toIsSineType.upper_bound
  refine ⟨C₁ * Real.exp (2 * δ), by positivity, fun j x hx ↦ ?_⟩
  let D : ℂ → ℂ := dslope F (lam j : ℂ)
  have hD_diffOn : DifferentiableOn ℂ D (closedBall (lam j : ℂ) 2) :=
    (differentiable_dslope_of_differentiable hF.toIsSineType.differentiable
      (lam j : ℂ)).differentiableOn
  have hx_norm : ‖(x : ℂ) - (lam j : ℂ)‖ ≤ 1 := by
    simpa [← Complex.ofReal_sub, Complex.norm_real] using hx
  have hx_ball : (x : ℂ) ∈ ball (lam j : ℂ) 2 := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hbd := norm_le_of_differentiableOn_closedBall hD_diffOn hx_ball
    (M := C₁ * Real.exp (2 * δ) / 2) fun z hz ↦ by
      have hz_norm : ‖z - (lam j : ℂ)‖ = 2 := by simpa [dist_eq_norm] using hz
      have hne : z ≠ (lam j : ℂ) := fun h ↦ by simp [h] at hz_norm
      have hz_im : |z.im| ≤ 2 := by
        calc |z.im| = |(z - (lam j : ℂ)).im| := by simp
          _ ≤ ‖z - (lam j : ℂ)‖ := Complex.abs_im_le_norm _
          _ = 2 := hz_norm
      have hFz_le : ‖F z‖ ≤ C₁ * Real.exp (2 * δ) :=
        (hup z).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hF.toIsSineType.pos])) hC₁_pos.le)
      have hDz_le : ‖D z‖ ≤ C₁ * Real.exp (2 * δ) / 2 := by
        rw [show D z = slope F (lam j : ℂ) z from dslope_of_ne F hne, slope_def_field,
          hF.toIsSineType.apply_eq_zero j, sub_zero, norm_div, hz_norm]
        exact div_le_div_of_nonneg_right hFz_le zero_le_two
      have hzx_ge : 1 ≤ ‖z - (x : ℂ)‖ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub z (x : ℂ) (lam j : ℂ)
        linarith
      rw [smul_eq_mul, norm_mul, norm_inv]
      calc ‖z - (x : ℂ)‖⁻¹ * ‖D z‖
          ≤ 1 * (C₁ * Real.exp (2 * δ) / 2) :=
            mul_le_mul (inv_le_one_of_one_le₀ hzx_ge) hDz_le (norm_nonneg _) zero_le_one
        _ = C₁ * Real.exp (2 * δ) / 2 := one_mul _
  simpa [D, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hbd

/-- **Uniform `ℓ²` bound for Lagrange interpolating kernels**: for any simple sine-type function
`F`, there exists `C > 0` such that `∑' j : ℤ, ‖lagrangeKernel F (lam j) x‖ ^ 2 ≤ C` uniformly for
all `x : ℝ`. -/
theorem IsSimpleSineType.exists_tsum_norm_lagrangeKernel_sq_le {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSimpleSineType δ F lam) :
    ∃ C > 0, ∀ x : ℝ,
      Summable (fun j : ℤ ↦ ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2) ∧
        ∑' j : ℤ, ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2 ≤ C := by
  obtain ⟨μ, hμ, hsep⟩ := hF.toIsSineType.separated
  obtain ⟨C₁, hC₁_pos, hup⟩ := hF.toIsSineType.upper_bound
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := hF.exists_norm_inv_deriv_le
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := hF.exists_norm_dslope_le
  set r : ℝ := min (μ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hμ) (by norm_num)
  have hr_mu : r ≤ μ / 2 := min_le_left _ _
  have hr_half : r ≤ 1 / 2 := min_le_right _ _
  set M : ℝ := (13 / 4 : ℝ) * max ((K₂ * K₁) ^ 2) ((C₁ * K₁) ^ 2)
  have hM_pos : 0 < M := mul_pos (by norm_num) (lt_max_of_lt_left (by positivity))
  refine ⟨M * Real.pi / (2 * r), by positivity, fun x ↦ ?_⟩
  have hFx_le : ‖F (x : ℂ)‖ ≤ C₁ := by simpa using hup (x : ℂ)
  let I : ℤ → Set ℝ := fun j ↦ Set.Ioc (lam j - r) (lam j + r)
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set ℤ) I := fun j _ k _ hjk ↦
    Set.disjoint_left.mpr fun t htj htk ↦ by
      rw [Set.mem_Ioc] at htj htk
      exact not_lt_of_ge (hsep j k hjk)
        (abs_lt.mpr ⟨by linarith [htj.1, htk.2], by linarith [htj.2, htk.1]⟩)
  let w : ℝ → ℝ := fun t ↦ (1 + (t - x) ^ 2)⁻¹
  have hw_int : Integrable w volume := integrable_inv_one_add_sq.comp_sub_right x
  have hw_eval : ∫ t : ℝ, w t = Real.pi := by
    dsimp only [w]
    rw [integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) x, integral_univ_inv_one_add_sq]
  have hpt_int : ∀ j : ℤ,
      ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2 ≤ (M / (2 * r)) * ∫ t in I j, w t := fun j ↦ by
    have hpt_on : ∀ t ∈ I j, ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2 ≤ M * w t := fun t ht ↦ by
      have ht_abs : |t - lam j| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [ht.1, hr_half], by linarith [ht.2, hr_half]⟩
      rcases le_or_gt |x - lam j| 1 with hnear | hfar
      · have hker : ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ≤ K₂ * K₁ := by
          rw [lagrangeKernel_def, div_eq_mul_inv, norm_mul]
          exact mul_le_mul (hK₂ j x hnear) (hK₁ j) (norm_nonneg _) hK₂_pos.le
        have htx : |t - x| ≤ 3 / 2 := by
          calc |t - x| = |(t - lam j) - (x - lam j)| := by ring_nf
            _ ≤ |t - lam j| + |x - lam j| := abs_sub _ _
            _ ≤ 3 / 2 := by linarith
        have hdenom : 1 + (t - x) ^ 2 ≤ 13 / 4 := by
          have hsq : (t - x) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htx 2
          linarith
        have hw_ge : (4 / 13 : ℝ) ≤ w t := by
          dsimp only [w]
          rw [show (4 / 13 : ℝ) = (13 / 4 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (by positivity) hdenom
        calc ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2
            ≤ (K₂ * K₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hker 2
          _ ≤ max ((K₂ * K₁) ^ 2) ((C₁ * K₁) ^ 2) := le_max_left _ _
          _ = M * (4 / 13) := by dsimp only [M]; ring
          _ ≤ M * w t := mul_le_mul_of_nonneg_left hw_ge hM_pos.le
      · have hne_c : (x : ℂ) ≠ (lam j : ℂ) := fun h ↦ by
          have heq : x = lam j := ofReal_injective h
          rw [heq, sub_self, abs_zero] at hfar
          linarith
        have hker : ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ≤ C₁ * K₁ / |x - lam j| := by
          rw [lagrangeKernel_of_ne (hF.toIsSineType.apply_eq_zero j) hne_c,
            div_mul_eq_div_div, div_eq_mul_inv (F (x : ℂ)), norm_div, norm_mul,
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact div_le_div_of_nonneg_right
            (mul_le_mul hFx_le (hK₁ j) (norm_nonneg _) hC₁_pos.le) (abs_nonneg _)
        have htx : |t - x| ≤ (3 / 2) * |x - lam j| := by
          calc |t - x| = |(t - lam j) - (x - lam j)| := by ring_nf
            _ ≤ |t - lam j| + |x - lam j| := abs_sub _ _
            _ ≤ (3 / 2) * |x - lam j| := by linarith
        have hdenom : 1 + (t - x) ^ 2 ≤ (13 / 4) * |x - lam j| ^ 2 := by
          have h1 : 1 ≤ |x - lam j| ^ 2 := by nlinarith
          have h2 : (t - x) ^ 2 ≤ ((3 / 2) * |x - lam j|) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htx 2
          nlinarith
        have hw_ge : 1 / |x - lam j| ^ 2 ≤ (13 / 4) * w t := by
          dsimp only [w]
          have hinv := inv_anti₀ (by positivity : 0 < 1 + (t - x) ^ 2) hdenom
          rw [mul_inv, show ((13 / 4 : ℝ))⁻¹ = 4 / 13 by norm_num] at hinv
          rw [one_div]
          linarith
        calc ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2
            ≤ (C₁ * K₁ / |x - lam j|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hker 2
          _ = (C₁ * K₁) ^ 2 * (1 / |x - lam j| ^ 2) := by ring
          _ ≤ max ((K₂ * K₁) ^ 2) ((C₁ * K₁) ^ 2) * ((13 / 4) * w t) :=
              mul_le_mul (le_max_right _ _) hw_ge (by positivity) (by positivity)
          _ = M * w t := by dsimp only [M]; ring
    have hmeas_I : MeasurableSet (I j) := measurableSet_Ioc
    have hfin_I : volume (I j) ≠ ⊤ := by simp [I]
    have hmono : ∫ _ in I j, ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2 ≤
        ∫ t in I j, M * w t :=
      setIntegral_mono_on (integrableOn_const hfin_I) (hw_int.const_mul M).integrableOn hmeas_I
        hpt_on
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul,
      integral_const_mul, show lam j + r - (lam j - r) = 2 * r by ring] at hmono
    calc ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2
        = ((2 * r) * ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2) / (2 * r) := by
          field_simp [hr_pos.ne']
      _ ≤ (M * ∫ t in I j, w t) / (2 * r) :=
          div_le_div_of_nonneg_right hmono (by positivity)
      _ = (M / (2 * r)) * ∫ t in I j, w t := by ring
  have hfin : ∀ S : Finset ℤ,
      ∑ j ∈ S, ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2 ≤ M * Real.pi / (2 * r) := fun S ↦ by
    calc ∑ j ∈ S, ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2
        ≤ ∑ j ∈ S, (M / (2 * r)) * ∫ t in I j, w t := Finset.sum_le_sum fun j _ ↦ hpt_int j
      _ = (M / (2 * r)) * ∑ j ∈ S, ∫ t in I j, w t := (Finset.mul_sum _ _ _).symm
      _ = (M / (2 * r)) * ∫ t in ⋃ j ∈ S, I j, w t := by
          rw [integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioc)
            (hdisj.subset (Set.subset_univ _)) (fun _ _ ↦ hw_int.integrableOn)]
      _ ≤ (M / (2 * r)) * ∫ t : ℝ, w t :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hw_int (.of_forall fun _ ↦ by dsimp only [w]; positivity))
            (by positivity)
      _ = M * Real.pi / (2 * r) := by rw [hw_eval]; ring
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end CauchyAndKernelBounds

end Complex

namespace MeasureTheory

/-! ### Separated Plancherel–Pólya / Bessel `L²` sampling bound -/

/-- **Separated Plancherel–Pólya / Bessel `L²` sampling bound**: for any bandwidth `δ > 0`,
separation `μ > 0`, and `μ`-separated real sequence `lam : ℤ → ℝ`, there exists `C > 0` depending
only on `δ` and `μ` such that every continuous `δ`-band-limited function `f : ℝ → ℂ` satisfies
`∑' j : ℤ, ‖f (lam j)‖ ^ 2 ≤ C * ‖hf.memLp_two.toLp f‖ ^ 2`. -/
theorem IsBandLimited.exists_tsum_norm_eval_sq_le_of_separated
    {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) {lam : ℤ → ℝ}
    (hsep : ∀ i j : ℤ, i ≠ j → μ ≤ |lam i - lam j|) :
    ∃ C > 0, ∀ (f : ℝ → ℂ), Continuous f → ∀ (hf : IsBandLimited δ f),
      Summable (fun j : ℤ ↦ ‖f (lam j)‖ ^ 2) ∧
        ∑' j : ℤ, ‖f (lam j)‖ ^ 2 ≤ C * ‖hf.memLp_two.toLp f‖ ^ 2 := by
  set a : ℝ := δ / Real.pi
  have ha_pos : 0 < a := div_pos hδ Real.pi_pos
  have ha_ne : a ≠ 0 := ha_pos.ne'
  set α : ℝ := a * μ
  have hα_pos : 0 < α := mul_pos ha_pos hμ
  let lamScaled : ℤ → ℝ := fun j ↦ -(a * lam j)
  have hsep_scaled : ∀ i j : ℤ, i ≠ j → α ≤ |lamScaled i - lamScaled j| := fun i j hij ↦ by
    dsimp only [lamScaled, α]
    rw [show -(a * lam i) - -(a * lam j) = -(a * (lam i - lam j)) by ring,
      abs_neg, abs_mul, abs_of_pos ha_pos]
    exact mul_le_mul_of_nonneg_left (hsep i j hij) ha_pos.le
  have hbes := Fourier.isBesselFamily_expIccPiLp_of_separated hα_pos hsep_scaled
  set B : ℝ := 4 * Real.pi * (1 / α + α * Real.pi ^ 2)
  have hB_pos : 0 < B := by positivity
  set sDil : ℝ := |a| ^ ((Module.finrank ℝ ℝ : ℝ) / 2)
  have hsDil_pos : 0 < sDil := Real.rpow_pos_of_pos (abs_pos.mpr ha_ne) _
  set κ : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) * a * sDil⁻¹
  have hκ_pos : 0 < κ := by positivity
  refine ⟨κ ^ 2 * B, by positivity, fun f hf_cont hf ↦ ?_⟩
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf.memLp_two.toLp f
  let fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.bochnerPlancherelEquiv ℝ ℂ fLp
  have hfHat_van : ∀ᵐ ξ ∂(volume : Measure ℝ), δ < ‖ξ‖ → fHat ξ = 0 :=
    Lp.isBandLimited_iff.mp hf.lp_isBandLimited
  have hfHat_int : Integrable (fHat : ℝ → ℂ) volume :=
    hf.lp_isBandLimited.integrable_bochnerPlancherelEquiv
  have hcont_inv : Continuous (bochnerFourierInv (fHat : ℝ → ℂ)) := by
    rw [funext (bochnerFourierInv_eq_smul_fourierInv (fHat : ℝ → ℂ))]
    exact (hfHat_int.continuous_fourierInv.comp (continuous_const_smul _)).const_smul _
  have hf_eq_inv : f = bochnerFourierInv (fHat : ℝ → ℂ) := by
    refine (Continuous.ae_eq_iff_eq volume hf_cont hcont_inv).mp ?_
    exact hf.memLp_two.coeFn_toLp.symm.trans hf.lp_isBandLimited.coeFn_ae_eq_bochnerFourierInv
  let gHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.dilateLinearIsometryEquiv ℝ ℂ a ha_ne fHat
  have hgHat_coe : (gHat : ℝ → ℂ) =ᵐ[volume] fun η : ℝ ↦ sDil • (fHat : ℝ → ℂ) (a • η) :=
    Lp.coeFn_dilateLinearIsometryEquiv a ha_ne fHat
  have hmem_Icc : MemLp (gHat : ℝ → ℂ) 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    (Lp.memLp gHat).restrict (Set.Icc (-Real.pi) Real.pi)
  let u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := hmem_Icc.toLp (gHat : ℝ → ℂ)
  have hfHat_comp_van : ∀ᵐ η ∂(volume : Measure ℝ), δ < ‖a • η‖ → (fHat : ℝ → ℂ) (a • η) = 0 :=
    (Measure.quasiMeasurePreserving_smul volume ha_ne).tendsto_ae.eventually hfHat_van
  have hpt_eval : ∀ x : ℝ,
      f x = κ • ⟪Fourier.expIccPiLp (-(a * x)), u⟫_ℂ := fun x ↦ by
    have hfx := congrFun hf_eq_inv x
    rw [hfx, bochnerFourierInv_def]
    let ψ : ℝ → ℂ := fun ξ ↦ Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) • (fHat : ℝ → ℂ) ξ
    have hchg := Measure.integral_comp_mul_left ψ a
    rw [abs_inv, abs_of_pos ha_pos] at hchg
    have hint_eq : ∫ ξ : ℝ, ψ ξ = a • ∫ η : ℝ, ψ (a * η) := by
      have hmul := congrArg (a • ·) hchg
      rw [smul_smul, mul_inv_cancel₀ ha_ne, one_smul] at hmul
      exact hmul.symm
    have hind_ae : (fun η : ℝ ↦ ψ (a * η)) =ᵐ[volume]
        (Set.Icc (-Real.pi) Real.pi).indicator (fun η : ℝ ↦ ψ (a * η)) := by
      filter_upwards [hfHat_comp_van] with η hη
      by_cases hmem : η ∈ Set.Icc (-Real.pi) Real.pi
      · exact (Set.indicator_of_mem hmem (fun η : ℝ ↦ ψ (a * η))).symm
      · rw [Set.indicator_of_notMem hmem]
        have hgt : Real.pi < |η| := lt_of_not_ge fun hle ↦ hmem (abs_le.mp hle)
        have hlt_norm : δ < ‖a • η‖ := by
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos]
          calc δ = a * Real.pi := by dsimp only [a]; exact (div_mul_cancel₀ δ Real.pi_pos.ne').symm
            _ < a * |η| := mul_lt_mul_of_pos_left hgt ha_pos
        dsimp only [ψ]
        rw [← smul_eq_mul a η, hη hlt_norm, smul_zero]
    have hrest_eq : ∫ η in Set.Icc (-Real.pi) Real.pi, ψ (a * η) =
        sDil⁻¹ • ⟪Fourier.expIccPiLp (-(a * x)), u⟫_ℂ := by
      rw [Fourier.inner_expIccPiLp_eq_integral, ← integral_smul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hgHat_coe, hmem_Icc.coeFn_toLp] with η hη1 hη2
      have hu_eq : u η = sDil • (fHat : ℝ → ℂ) (a * η) := by
        simpa [u, smul_eq_mul] using hη2.trans hη1
      have hfHat_eq : (fHat : ℝ → ℂ) (a * η) = sDil⁻¹ • u η := by
        have h := congrArg (sDil⁻¹ • ·) hu_eq
        rw [smul_smul, inv_mul_cancel₀ hsDil_pos.ne', one_smul] at h
        exact h.symm
      dsimp only [ψ]
      rw [hfHat_eq, Complex.real_smul, Complex.real_smul, RCLike.inner_apply, conj_trivial]
      simp only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul]
      rw [show (x : ℂ) * ((a : ℂ) * (η : ℂ)) * Complex.I =
          -Complex.I * -((a : ℂ) * (x : ℂ)) * (η : ℂ) by ring]
      ring
    change ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) • ∫ ξ : ℝ, ψ ξ = _
    rw [hint_eq, integral_congr_ae hind_ae, integral_indicator measurableSet_Icc, hrest_eq,
      smul_smul, smul_smul]
  have hnorm_sq_term : ∀ j : ℤ,
      ‖f (lam j)‖ ^ 2 = κ ^ 2 * ‖⟪Fourier.expIccPiLp (lamScaled j), u⟫_ℂ‖ ^ 2 := fun j ↦ by
    rw [hpt_eval (lam j), norm_smul, Real.norm_of_nonneg hκ_pos.le, mul_pow]
  have hu_norm_sq : ‖u‖ ^ 2 ≤ ‖fLp‖ ^ 2 := by
    have hnorm_lp : ∀ {μ' : Measure ℝ} (v : Lp ℂ 2 μ'), ‖v‖ ^ 2 = ∫ t : ℝ, ‖v t‖ ^ 2 ∂μ' :=
      fun v ↦ by
        rw [(inner_self_eq_norm_sq (𝕜 := ℂ) v).symm, L2.inner_def,
          ← integral_re (L2.integrable_inner v v)]
        exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (v t))
    have hgHat_sq_int : Integrable (fun t : ℝ ↦ ‖gHat t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable gHat)).mp (Lp.memLp gHat)
    have hu_eq : ‖u‖ ^ 2 = ∫ t in Set.Icc (-Real.pi) Real.pi, ‖gHat t‖ ^ 2 := by
      rw [hnorm_lp u]
      exact integral_congr_ae (hmem_Icc.coeFn_toLp.mono fun t ht ↦ by dsimp only [u]; rw [ht])
    calc ‖u‖ ^ 2
        = ∫ t in Set.Icc (-Real.pi) Real.pi, ‖gHat t‖ ^ 2 := hu_eq
      _ ≤ ∫ t : ℝ, ‖gHat t‖ ^ 2 :=
          setIntegral_le_integral hgHat_sq_int (.of_forall fun _ ↦ sq_nonneg _)
      _ = ‖gHat‖ ^ 2 := (hnorm_lp gHat).symm
      _ = ‖fLp‖ ^ 2 := by
          rw [(Lp.dilateLinearIsometryEquiv ℝ ℂ a ha_ne).norm_map, Lp.norm_bochnerPlancherelEquiv]
  simp_rw [hnorm_sq_term]
  refine ⟨(hbes.summable u).mul_left (κ ^ 2), ?_⟩
  rw [tsum_mul_left]
  calc κ ^ 2 * ∑' j : ℤ, ‖⟪Fourier.expIccPiLp (lamScaled j), u⟫_ℂ‖ ^ 2
      ≤ κ ^ 2 * (B * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hbes.tsum_le u) (sq_nonneg κ)
    _ ≤ κ ^ 2 * (B * ‖fLp‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu_norm_sq hB_pos.le) (sq_nonneg κ)
    _ = (κ ^ 2 * B) * ‖fLp‖ ^ 2 := by ring

end MeasureTheory

namespace Complex

/-- **Separated `L²` sampling bound at simple sine-type nodes**: for any simple sine-type function
`F` of exponential type `δ` with zero sequence `lam : ℤ → ℝ`, there exists `C > 0` such that every
continuous `δ`-band-limited function `f : ℝ → ℂ` satisfies
`∑' j : ℤ, ‖f (lam j)‖ ^ 2 ≤ C * ‖hf.memLp_two.toLp f‖ ^ 2`. -/
theorem IsSimpleSineType.exists_tsum_norm_eval_sq_le {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSimpleSineType δ F lam) :
    ∃ C > 0, ∀ (f : ℝ → ℂ), Continuous f → ∀ (hf : MeasureTheory.IsBandLimited δ f),
      Summable (fun j : ℤ ↦ ‖f (lam j)‖ ^ 2) ∧
        ∑' j : ℤ, ‖f (lam j)‖ ^ 2 ≤ C * ‖hf.memLp_two.toLp f‖ ^ 2 := by
  obtain ⟨μ, hμ, hsep⟩ := hF.toIsSineType.separated
  exact MeasureTheory.IsBandLimited.exists_tsum_norm_eval_sq_le_of_separated
    hF.toIsSineType.pos hμ hsep

end Complex
