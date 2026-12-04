module

public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import PaperLib.Probability.Malliavin.HermiteIBP
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Iterated Univariate Gaussian–Hermite Integration by Parts under Sub-Quadratic Growth

This module develops iterated univariate Gaussian–Hermite integration by parts under sub-quadratic
exponential growth $\mathcal{O}(\exp(C |y|^\alpha))$ with $\alpha \in [0, 2)$, together with
specializations to polynomial growth (`ProbabilityTheory.HasPolynomialGrowth`) and centered
general-variance Gaussian measures `gaussianReal 0 v` ($v > 0$), as well as concrete examples and
sharpness at $\alpha = 2$.

## Main declarations

All declarations below are in `namespace ProbabilityTheory`.

- `HasSubquadraticExpGrowth`, `hasSubquadraticExpGrowth_def`,
  `hasSubquadraticExpGrowth_iff`, `hasSubquadraticExpGrowth_mono_const`,
  `HasSubquadraticExpGrowth.of_le_exp_abs_rpow`,
  `HasPolynomialGrowth.hasSubquadraticExpGrowth_of_pos`,
  `HasPolynomialGrowth.hasSubquadraticExpGrowth_one`: stretched-exponential growth predicate,
  algebraic and rescaling closure, and bridge from polynomial growth.
- `const_mul_abs_rpow_le_quarter_sq_add`,
  `integrable_pow_mul_exp_mul_abs_rpow_gaussianReal`,
  `integrable_exp_mul_abs_rpow_gaussianReal`,
  `integrable_poly_mul_exp_mul_abs_rpow_gaussianReal`,
  `integrable_gaussianReal_of_hasSubquadraticExpGrowth`,
  `integrable_hermite_mul_gaussianReal_of_hasSubquadraticExpGrowth`: sub-quadratic
  exponential integrability under `gaussianReal 0 1`.
- `integral_mul_eq_integral_deriv_gaussianReal_of_rpow`,
  `integral_hermite_succ_mul_eq_integral_hermite_mul_deriv_of_rpow`,
  `integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal_of_rpow`,
  `integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal_of_exp_abs_rpow`,
  `integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal_of_hasPolynomialGrowth`,
  `integral_hermite_div_sqrt_mul_gaussianReal`,
  `integral_hermite_div_sqrt_mul_gaussianReal_of_hasPolynomialGrowth`: 1-step and $k$-fold
  Gaussian–Hermite integration by parts under sub-quadratic exponential growth and polynomial
  growth, for standard and centered positive-variance Gaussian laws.
- `integrable_exp_abs_three_halves_gaussianReal`,
  `hasSubquadraticExpGrowth_exp_one_add_sq_three_fourths`,
  `not_hasSubquadraticExpGrowth_exp_one_add_sq_three_fourths_one`,
  `integral_hermite_one_mul_exp_one_add_sq_three_fourths_gaussianReal`,
  `integral_hermite_two_mul_sq_gaussianReal`,
  `integral_hermite_two_div_sqrt_mul_sq_gaussianReal`,
  `hasSubquadraticExpGrowth_exp_half_sq_two_and_not_integrable`: concrete examples at
  $\alpha = 3 / 2$ and $k = 2$, and sharpness at $\alpha = 2$.
-/

public section

open MeasureTheory Polynomial
open scoped NNReal ContDiff

namespace ProbabilityTheory

/-! ### Sub-quadratic exponential growth predicate and closure properties -/

section SubquadraticExpGrowth

/-- Stretched-exponential growth bound $|f(x)| \le C \exp(C |x|^\alpha)$ for
$f : \mathbb{R} \to \mathbb{R}$ and exponent $\alpha \in \mathbb{R}$. The predicate does not
constrain $\alpha$; the sub-quadratic range $0 \le \alpha < 2$ is assumed explicitly by the
integrability and integration-by-parts theorems below. -/
def HasSubquadraticExpGrowth (f : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (C * |x| ^ α)

/-- Definitional characterization of `ProbabilityTheory.HasSubquadraticExpGrowth`. -/
theorem hasSubquadraticExpGrowth_iff (f : ℝ → ℝ) (α : ℝ) :
    HasSubquadraticExpGrowth f α ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (C * |x| ^ α) := Iff.rfl

/-- Function-level definitional equation for `ProbabilityTheory.HasSubquadraticExpGrowth`. -/
theorem hasSubquadraticExpGrowth_def :
    HasSubquadraticExpGrowth = fun f α ↦
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (C * |x| ^ α) := by
  funext f α
  exact propext (hasSubquadraticExpGrowth_iff f α)

/-- Unifying two constants $C_0 \ge 0$ and $C_1 \in \mathbb{R}$ in an exponential growth bound
$|f(x)| \le C_0 \exp(C_1 |x|^\alpha)$ yields `ProbabilityTheory.HasSubquadraticExpGrowth`. -/
theorem hasSubquadraticExpGrowth_mono_const {f : ℝ → ℝ} {α C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀)
    (h : ∀ x : ℝ, |f x| ≤ C₀ * Real.exp (C₁ * |x| ^ α)) : HasSubquadraticExpGrowth f α := by
  refine ⟨max C₀ C₁, le_trans hC₀ (le_max_left _ _), fun x ↦ ?_⟩
  refine (h x).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
    (le_trans hC₀ (le_max_left _ _)))
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg x) α)

/-- The $\mathcal{O}(\exp(|x|^\alpha))$ growth condition implies
`ProbabilityTheory.HasSubquadraticExpGrowth`. -/
theorem HasSubquadraticExpGrowth.of_le_exp_abs_rpow {f : ℝ → ℝ} {α : ℝ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (|x| ^ α)) :
    HasSubquadraticExpGrowth f α := by
  obtain ⟨C, hC, hb⟩ := h
  exact hasSubquadraticExpGrowth_mono_const (C₁ := 1) hC fun x ↦ by simpa only [one_mul] using hb x

/-- Pointwise domination closure for `ProbabilityTheory.HasSubquadraticExpGrowth`. -/
theorem HasSubquadraticExpGrowth.of_le {f g : ℝ → ℝ} {α : ℝ}
    (hg : HasSubquadraticExpGrowth g α) (hle : ∀ x : ℝ, |f x| ≤ |g x|) :
    HasSubquadraticExpGrowth f α := by
  rw [hasSubquadraticExpGrowth_iff] at hg ⊢
  obtain ⟨C, hC, hb⟩ := hg
  exact ⟨C, hC, fun x ↦ (hle x).trans (hb x)⟩

/-- Every constant function $x \mapsto c$ satisfies `ProbabilityTheory.HasSubquadraticExpGrowth`
for every exponent $\alpha \in \mathbb{R}$. -/
@[simp]
theorem hasSubquadraticExpGrowth_const (c α : ℝ) :
    HasSubquadraticExpGrowth (fun _ : ℝ ↦ c) α := by
  rw [hasSubquadraticExpGrowth_iff]
  refine ⟨|c|, abs_nonneg c, fun x ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (|c| * |x| ^ α) :=
    Real.one_le_exp (mul_nonneg (abs_nonneg c) (Real.rpow_nonneg (abs_nonneg x) α))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (abs_nonneg c)

/-- Closure of `ProbabilityTheory.HasSubquadraticExpGrowth` under pointwise addition. -/
theorem HasSubquadraticExpGrowth.add {f g : ℝ → ℝ} {α : ℝ}
    (hf : HasSubquadraticExpGrowth f α) (hg : HasSubquadraticExpGrowth g α) :
    HasSubquadraticExpGrowth (fun x ↦ f x + g x) α := by
  rw [hasSubquadraticExpGrowth_iff] at hf hg ⊢
  obtain ⟨C₁, hC₁, hb₁⟩ := hf
  obtain ⟨C₂, hC₂, hb₂⟩ := hg
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
  have hxa : 0 ≤ |x| ^ α := Real.rpow_nonneg (abs_nonneg x) α
  have h1 : |f x| ≤ C₁ * Real.exp ((C₁ + C₂) * |x| ^ α) :=
    (hb₁ x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hxa)) hC₁)
  have h2 : |g x| ≤ C₂ * Real.exp ((C₁ + C₂) * |x| ^ α) :=
    (hb₂ x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hxa)) hC₂)
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ C₁ * Real.exp ((C₁ + C₂) * |x| ^ α) + C₂ * Real.exp ((C₁ + C₂) * |x| ^ α) :=
        add_le_add h1 h2
    _ = (C₁ + C₂) * Real.exp ((C₁ + C₂) * |x| ^ α) := by ring

/-- Closure of `ProbabilityTheory.HasSubquadraticExpGrowth` under pointwise negation. -/
theorem HasSubquadraticExpGrowth.neg {f : ℝ → ℝ} {α : ℝ}
    (hf : HasSubquadraticExpGrowth f α) : HasSubquadraticExpGrowth (fun x ↦ -f x) α :=
  hf.of_le fun x ↦ (abs_neg (f x)).le

/-- Closure of `ProbabilityTheory.HasSubquadraticExpGrowth` under pointwise subtraction. -/
theorem HasSubquadraticExpGrowth.sub {f g : ℝ → ℝ} {α : ℝ}
    (hf : HasSubquadraticExpGrowth f α) (hg : HasSubquadraticExpGrowth g α) :
    HasSubquadraticExpGrowth (fun x ↦ f x - g x) α := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `ProbabilityTheory.HasSubquadraticExpGrowth` under scalar multiplication. -/
theorem HasSubquadraticExpGrowth.const_mul {f : ℝ → ℝ} {α : ℝ} (c : ℝ)
    (hf : HasSubquadraticExpGrowth f α) : HasSubquadraticExpGrowth (fun x ↦ c * f x) α := by
  rw [hasSubquadraticExpGrowth_iff] at hf
  obtain ⟨C, hC, hb⟩ := hf
  refine hasSubquadraticExpGrowth_mono_const (C₀ := |c| * C) (C₁ := C)
    (mul_nonneg (abs_nonneg c) hC) fun x ↦ ?_
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)

/-- Closure of `ProbabilityTheory.HasSubquadraticExpGrowth` under linear argument scaling
$x \mapsto f(c x)$. -/
theorem HasSubquadraticExpGrowth.comp_const_mul {f : ℝ → ℝ} {α : ℝ} (c : ℝ)
    (hf : HasSubquadraticExpGrowth f α) : HasSubquadraticExpGrowth (fun x ↦ f (c * x)) α := by
  rw [hasSubquadraticExpGrowth_iff] at hf
  obtain ⟨C, hC, hb⟩ := hf
  refine hasSubquadraticExpGrowth_mono_const (C₁ := C * |c| ^ α) hC fun x ↦ ?_
  have hmul : |c * x| ^ α = |c| ^ α * |x| ^ α := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg x)]
  simpa only [hmul, mul_assoc] using hb (c * x)

/-- Monotonicity of `ProbabilityTheory.HasSubquadraticExpGrowth` in the exponent
$0 \le \alpha \le \beta$. -/
theorem HasSubquadraticExpGrowth.mono_rpow {f : ℝ → ℝ} {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β)
    (hf : HasSubquadraticExpGrowth f α) : HasSubquadraticExpGrowth f β := by
  rw [hasSubquadraticExpGrowth_iff] at hf
  obtain ⟨C, hC, hb⟩ := hf
  refine hasSubquadraticExpGrowth_mono_const (C₀ := C * Real.exp C) (C₁ := C)
    (mul_nonneg hC (Real.exp_nonneg C)) fun x ↦ ?_
  have hpow : |x| ^ α ≤ 1 + |x| ^ β := by
    by_cases hx : |x| ≤ 1
    · have h1 : |x| ^ α ≤ 1 := Real.rpow_le_one (abs_nonneg x) hx hα0
      linarith [Real.rpow_nonneg (abs_nonneg x) β]
    · have hx1 : 1 ≤ |x| := le_of_not_ge hx
      have h1 : |x| ^ α ≤ |x| ^ β := Real.rpow_le_rpow_of_exponent_le hx1 hαβ
      linarith
  calc |f x| ≤ C * Real.exp (C * |x| ^ α) := hb x
    _ ≤ C * Real.exp (C * (1 + |x| ^ β)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow hC)) hC
    _ = (C * Real.exp C) * Real.exp (C * |x| ^ β) := by
        rw [mul_add, mul_one, Real.exp_add]; ring

/-- Any real function with polynomial growth satisfies
`ProbabilityTheory.HasSubquadraticExpGrowth` for every positive exponent $\alpha > 0$. -/
theorem HasPolynomialGrowth.hasSubquadraticExpGrowth_of_pos {f : ℝ → ℝ}
    (hf : HasPolynomialGrowth f) {α : ℝ} (hα : 0 < α) : HasSubquadraticExpGrowth f α := by
  rw [hasPolynomialGrowth_real_iff] at hf
  obtain ⟨C₀, k, hC₀, hb⟩ := hf
  obtain ⟨m, hm⟩ := exists_nat_ge ((k : ℝ) / α)
  have hkm : (k : ℝ) ≤ (m : ℝ) * α := (div_le_iff₀ hα).mp hm
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfac_one : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hbound : ∀ x : ℝ, 1 + |x| ^ k ≤ (1 + (m.factorial : ℝ)) * Real.exp (|x| ^ α) := by
    intro x
    have hxa : 0 ≤ |x| ^ α := Real.rpow_nonneg (abs_nonneg x) α
    have hexp1 : 1 ≤ Real.exp (|x| ^ α) := Real.one_le_exp hxa
    have hpow : |x| ^ k ≤ (m.factorial : ℝ) * Real.exp (|x| ^ α) := by
      by_cases hx : |x| ≤ 1
      · have hk1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
        calc |x| ^ k ≤ 1 := hk1
          _ ≤ (m.factorial : ℝ) * Real.exp (|x| ^ α) := by nlinarith
      · have hx1 : 1 ≤ |x| := le_of_not_ge hx
        have h1 : |x| ^ k ≤ (|x| ^ α) ^ m := by
          rw [← Real.rpow_natCast |x| k, ← Real.rpow_natCast (|x| ^ α) m,
            ← Real.rpow_mul (abs_nonneg x), mul_comm α (m : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hx1 hkm
        have h2 : (|x| ^ α) ^ m ≤ (m.factorial : ℝ) * Real.exp (|x| ^ α) := by
          have hdiv := Real.pow_div_factorial_le_exp (|x| ^ α) hxa m
          rwa [div_le_iff₀ hfac_pos, mul_comm] at hdiv
        exact h1.trans h2
    calc 1 + |x| ^ k ≤ Real.exp (|x| ^ α) + (m.factorial : ℝ) * Real.exp (|x| ^ α) :=
          add_le_add hexp1 hpow
      _ = (1 + (m.factorial : ℝ)) * Real.exp (|x| ^ α) := by ring
  refine hasSubquadraticExpGrowth_mono_const (C₀ := C₀ * (1 + (m.factorial : ℝ))) (C₁ := 1)
    (by positivity) fun x ↦ ?_
  calc |f x| ≤ C₀ * (1 + |x| ^ k) := hb x
    _ ≤ C₀ * ((1 + (m.factorial : ℝ)) * Real.exp (|x| ^ α)) :=
        mul_le_mul_of_nonneg_left (hbound x) hC₀
    _ = C₀ * (1 + (m.factorial : ℝ)) * Real.exp (1 * |x| ^ α) := by rw [one_mul, mul_assoc]

/-- Any real function with polynomial growth satisfies
`ProbabilityTheory.HasSubquadraticExpGrowth` at exponent $\alpha = 1$. -/
theorem HasPolynomialGrowth.hasSubquadraticExpGrowth_one {f : ℝ → ℝ}
    (hf : HasPolynomialGrowth f) : HasSubquadraticExpGrowth f 1 :=
  hf.hasSubquadraticExpGrowth_of_pos one_pos

end SubquadraticExpGrowth

/-! ### Sub-quadratic exponential integrability under the standard Gaussian measure -/

section SubquadraticIntegrability

/-- Elementary domination inequality: for $0 \le \alpha < 2$ and $C \ge 0$,
$C |x|^\alpha \le \frac{1}{4} x^2 + C R^\alpha$ with
$R = \max(1, (4 C)^{1 / (2 - \alpha)})$. -/
theorem const_mul_abs_rpow_le_quarter_sq_add {α C : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2)
    (hC : 0 ≤ C) (x : ℝ) :
    C * |x| ^ α ≤ (1 / 4 : ℝ) * x ^ 2 + C * (max 1 ((4 * C) ^ (1 / (2 - α)))) ^ α := by
  let R : ℝ := max 1 ((4 * C) ^ (1 / (2 - α)))
  change C * |x| ^ α ≤ (1 / 4 : ℝ) * x ^ 2 + C * R ^ α
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have h2α : 0 < 2 - α := sub_pos.mpr hα2
  have hxa : 0 ≤ |x| ^ α := Real.rpow_nonneg (abs_nonneg x) α
  by_cases hx : |x| ≤ R
  · have hrpow : |x| ^ α ≤ R ^ α := Real.rpow_le_rpow (abs_nonneg x) hx hα0
    have hmul : C * |x| ^ α ≤ C * R ^ α := mul_le_mul_of_nonneg_left hrpow hC
    linarith [sq_nonneg x]
  · have hRx : R < |x| := lt_of_not_ge hx
    have hxpos : 0 < |x| := lt_of_lt_of_le (zero_lt_one.trans_le hR1) hRx.le
    have h4C : 4 * C ≤ R ^ (2 - α) := by
      have hpow : ((4 * C) ^ (1 / (2 - α))) ^ (2 - α) = 4 * C := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2α.ne', Real.rpow_one]
      have hle : ((4 * C) ^ (1 / (2 - α))) ^ (2 - α) ≤ R ^ (2 - α) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) (le_max_right _ _) h2α.le
      rwa [hpow] at hle
    have hx2α : R ^ (2 - α) ≤ |x| ^ (2 - α) := Real.rpow_le_rpow hR0 hRx.le h2α.le
    have hprod : |x| ^ (2 - α) * |x| ^ α = x ^ 2 := by
      rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_two, sq_abs]
    have hmain : 4 * C * |x| ^ α ≤ x ^ 2 := by
      calc 4 * C * |x| ^ α ≤ |x| ^ (2 - α) * |x| ^ α :=
            mul_le_mul_of_nonneg_right (h4C.trans hx2α) hxa
        _ = x ^ 2 := hprod
    have hM0 : 0 ≤ C * R ^ α := mul_nonneg hC (Real.rpow_nonneg hR0 α)
    linarith

/-- For every $m \in \mathbb{N}$, $\alpha \in [0, 2)$, and $C \in \mathbb{R}$,
$x \mapsto |x|^m \exp(C |x|^\alpha)$ is integrable under `gaussianReal 0 1`. -/
theorem integrable_pow_mul_exp_mul_abs_rpow_gaussianReal (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα2 : α < 2) (C : ℝ) :
    Integrable (fun x : ℝ ↦ |x| ^ m * Real.exp (C * |x| ^ α)) (gaussianReal 0 1) := by
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  let M : ℝ := C' * (max 1 ((4 * C') ^ (1 / (2 - α)))) ^ α
  let K : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (m.factorial : ℝ) * Real.exp (M + 2)
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have hmeas : Continuous (fun x : ℝ ↦
      gaussianPDFReal 0 1 x • (|x| ^ m * Real.exp (C * |x| ^ α))) := by
    have hrpow : Continuous (fun x : ℝ ↦ |x| ^ α) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hα0
    have hpdf : Continuous (gaussianPDFReal 0 1) := by
      rw [gaussianPDFReal_def]
      fun_prop
    exact hpdf.smul
      ((continuous_abs.pow m).mul (Real.continuous_exp.comp (continuous_const.mul hrpow)))
  have hdom : Integrable (fun x : ℝ ↦ K * Real.exp (-(1 / 8 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul K
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow : |x| ^ m ≤ (m.factorial : ℝ) * Real.exp |x| := by
    have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m
    rwa [div_le_iff₀ hfac_pos, mul_comm] at h1
  have hlin : |x| ≤ (1 / 8 : ℝ) * x ^ 2 + 2 := by
    nlinarith [sq_nonneg (|x| - 4), sq_abs x]
  have hrpow_le : C * |x| ^ α ≤ (1 / 4 : ℝ) * x ^ 2 + M := by
    have h1 : C * |x| ^ α ≤ C' * |x| ^ α :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg x) α)
    exact h1.trans (const_mul_abs_rpow_le_quarter_sq_add hα0 hα2 hC' x)
  have hnonneg : 0 ≤ gaussianPDFReal 0 1 x • (|x| ^ m * Real.exp (C * |x| ^ α)) := by
    rw [smul_eq_mul]
    exact mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (mul_nonneg (pow_nonneg (abs_nonneg x) m) (Real.exp_nonneg _))
  rw [Real.norm_of_nonneg hnonneg, smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
          (|x| ^ m * Real.exp (C * |x| ^ α))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
          (((m.factorial : ℝ) * Real.exp |x|) * Real.exp (C * |x| ^ α)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (m.factorial : ℝ) *
          Real.exp (-(x ^ 2 / 2) + |x| + C * |x| ^ α) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (m.factorial : ℝ) *
          Real.exp (-(1 / 8 : ℝ) * x ^ 2 + (M + 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = K * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
        simp only [K]; rw [Real.exp_add]; ring

/-- For every $\alpha \in [0, 2)$ and $C \in \mathbb{R}$, $x \mapsto \exp(C |x|^\alpha)$ is
integrable under `gaussianReal 0 1`. -/
theorem integrable_exp_mul_abs_rpow_gaussianReal {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2) (C : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (C * |x| ^ α)) (gaussianReal 0 1) := by
  simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_mul_abs_rpow_gaussianReal 0 hα0 hα2 C

/-- For every real polynomial $p \in \mathbb{R}[X]$, $\alpha \in [0, 2)$, and $C \in \mathbb{R}$,
$x \mapsto |p(x)| \exp(C |x|^\alpha)$ is integrable under `gaussianReal 0 1`. -/
theorem integrable_poly_mul_exp_mul_abs_rpow_gaussianReal (p : Polynomial ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α < 2) (C : ℝ) :
    Integrable (fun x : ℝ ↦ |p.eval x| * Real.exp (C * |x| ^ α)) (gaussianReal 0 1) := by
  have hsum : Integrable (fun x : ℝ ↦
      ∑ k ∈ p.support, |p.coeff k| * (|x| ^ k * Real.exp (C * |x| ^ α))) (gaussianReal 0 1) :=
    integrable_finsetSum p.support fun k _ ↦
      (integrable_pow_mul_exp_mul_abs_rpow_gaussianReal k hα0 hα2 C).const_mul |p.coeff k|
  have hcont : Continuous (fun x : ℝ ↦ |p.eval x| * Real.exp (C * |x| ^ α)) :=
    p.continuous.abs.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα0)))
  refine hsum.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)), Polynomial.eval_eq_sum]
  calc |p.sum fun e a ↦ a * x ^ e| * Real.exp (C * |x| ^ α)
      ≤ (∑ k ∈ p.support, |p.coeff k * x ^ k|) * Real.exp (C * |x| ^ α) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        simpa only [Polynomial.sum_def] using Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ p.support, |p.coeff k| * (|x| ^ k * Real.exp (C * |x| ^ α)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_pow, mul_assoc]

/-- Any a.e.-strongly measurable function with sub-quadratic exponential growth
($\alpha \in [0, 2)$) is integrable under `gaussianReal 0 1`. -/
theorem integrable_gaussianReal_of_hasSubquadraticExpGrowth {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (gaussianReal 0 1))
    (hf_grow : HasSubquadraticExpGrowth f α) : Integrable f (gaussianReal 0 1) := by
  rw [hasSubquadraticExpGrowth_iff] at hf_grow
  obtain ⟨C, _, hb⟩ := hf_grow
  refine ((integrable_exp_mul_abs_rpow_gaussianReal hα0 hα2 C).const_mul C).mono' hf_meas
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact hb x

/-- For any polynomial $p \in \mathbb{R}[X]$ and any a.e.-strongly measurable function $f$ with
sub-quadratic exponential growth ($\alpha \in [0, 2)$), $p \cdot f$ is integrable under
`gaussianReal 0 1`. -/
theorem integrable_poly_mul_gaussianReal_of_hasSubquadraticExpGrowth (p : Polynomial ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α < 2) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (gaussianReal 0 1))
    (hf_grow : HasSubquadraticExpGrowth f α) :
    Integrable (fun x : ℝ ↦ p.eval x * f x) (gaussianReal 0 1) := by
  rw [hasSubquadraticExpGrowth_iff] at hf_grow
  obtain ⟨C, _, hb⟩ := hf_grow
  refine ((integrable_poly_mul_exp_mul_abs_rpow_gaussianReal p hα0 hα2 C).const_mul C).mono'
    (p.continuous.aestronglyMeasurable.mul hf_meas) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |p.eval x| * |f x| ≤ |p.eval x| * (C * Real.exp (C * |x| ^ α)) :=
        mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
    _ = C * (|p.eval x| * Real.exp (C * |x| ^ α)) := by ring

/-- For any $k \in \mathbb{N}$ and any a.e.-strongly measurable function $f$ with sub-quadratic
exponential growth ($\alpha \in [0, 2)$), $H_k \cdot f$ is integrable under `gaussianReal 0 1`. -/
theorem integrable_hermite_mul_gaussianReal_of_hasSubquadraticExpGrowth (k : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α < 2) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (gaussianReal 0 1))
    (hf_grow : HasSubquadraticExpGrowth f α) :
    Integrable (fun x : ℝ ↦ aeval x (hermite k) * f x) (gaussianReal 0 1) := by
  have heq : (fun x : ℝ ↦ aeval x (hermite k) * f x) =
      fun x : ℝ ↦ ((hermite k).map (algebraMap ℤ ℝ)).eval x * f x := by
    ext x; rw [Polynomial.eval_map_algebraMap]
  rw [heq]
  exact integrable_poly_mul_gaussianReal_of_hasSubquadraticExpGrowth _ hα0 hα2 hf_meas hf_grow

end SubquadraticIntegrability

/-! ### One-step and iterated Gaussian–Hermite integration by parts -/

section SubquadraticHermiteIBP

/-- **One-step Hermite lowering under sub-quadratic exponential growth.** If $f : \mathbb{R} \to
\mathbb{R}$ is differentiable and both $f$ and $f'$ satisfy
`ProbabilityTheory.HasSubquadraticExpGrowth` with $\alpha \in [0, 2)$, then
$\int_{\mathbb{R}} H_{k+1}(x) f(x)\,d\gamma(x) = \int_{\mathbb{R}} H_k(x) f'(x)\,d\gamma(x)$. -/
theorem integral_hermite_succ_mul_eq_integral_hermite_mul_deriv_of_rpow (k : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α < 2) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf0 : HasSubquadraticExpGrowth f α) (hf1 : HasSubquadraticExpGrowth (deriv f) α) :
    ∫ x, aeval x (hermite (k + 1)) * f x ∂(gaussianReal 0 1) =
      ∫ x, aeval x (hermite k) * deriv f x ∂(gaussianReal 0 1) := by
  let g : ℝ → ℝ := fun x ↦ aeval x (hermite k) * f x
  have hg_diff : Differentiable ℝ g := fun x ↦ ((hermite k).differentiableAt_aeval).mul (hf x)
  have hg_deriv : deriv g =
      fun x ↦ aeval x (derivative (hermite k)) * f x + aeval x (hermite k) * deriv f x := by
    ext x; exact (((hermite k).hasDerivAt_aeval x).mul (hf x).hasDerivAt).deriv
  have hf_meas : AEStronglyMeasurable f (gaussianReal 0 1) := hf.continuous.aestronglyMeasurable
  have hdf_meas : AEStronglyMeasurable (deriv f) (gaussianReal 0 1) :=
    (measurable_deriv f).aestronglyMeasurable
  have h1_int : Integrable (fun x ↦ aeval x (derivative (hermite k)) * f x)
      (gaussianReal 0 1) := by
    have heq : (fun x : ℝ ↦ aeval x (derivative (hermite k)) * f x) =
        fun x : ℝ ↦ ((derivative (hermite k)).map (algebraMap ℤ ℝ)).eval x * f x := by
      ext x; rw [Polynomial.eval_map_algebraMap]
    rw [heq]
    exact integrable_poly_mul_gaussianReal_of_hasSubquadraticExpGrowth _ hα0 hα2 hf_meas hf0
  have h2_int : Integrable (fun x ↦ aeval x (hermite k) * deriv f x) (gaussianReal 0 1) :=
    integrable_hermite_mul_gaussianReal_of_hasSubquadraticExpGrowth k hα0 hα2 hdf_meas hf1
  have hxg_int : Integrable (fun x ↦ x * g x) (gaussianReal 0 1) := by
    have heq : (fun x : ℝ ↦ x * g x) =
        fun x : ℝ ↦ ((Polynomial.X * hermite k).map (algebraMap ℤ ℝ)).eval x * f x := by
      ext x; rw [Polynomial.eval_map_algebraMap, map_mul, aeval_X]; simp only [g, mul_assoc]
    rw [heq]
    exact integrable_poly_mul_gaussianReal_of_hasSubquadraticExpGrowth _ hα0 hα2 hf_meas hf0
  have hdg_int : Integrable (deriv g) (gaussianReal 0 1) := by
    rw [hg_deriv]; exact h1_int.add h2_int
  have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g
    hg_diff hxg_int hdg_int
  have hrec : (fun x : ℝ ↦ aeval x (hermite (k + 1)) * f x) =
      fun x : ℝ ↦ x * g x - aeval x (derivative (hermite k)) * f x := by
    ext x; simp only [g, hermite_succ, map_sub, map_mul, aeval_X]; ring
  rw [hrec, integral_sub hxg_int h1_int, hstein, hg_deriv, integral_add h1_int h2_int]; ring

/-- **Stein identity under sub-quadratic exponential growth.** If $f : \mathbb{R} \to \mathbb{R}$
is differentiable and both $f$ and $f'$ satisfy `ProbabilityTheory.HasSubquadraticExpGrowth` with
$\alpha \in [0, 2)$, then $\int_{\mathbb{R}} x f(x)\,d\gamma(x) = \int_{\mathbb{R}} f'(x)\,
d\gamma(x)$. -/
theorem integral_mul_eq_integral_deriv_gaussianReal_of_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf0 : HasSubquadraticExpGrowth f α)
    (hf1 : HasSubquadraticExpGrowth (deriv f) α) :
    ∫ x, x * f x ∂(gaussianReal 0 1) = ∫ x, deriv f x ∂(gaussianReal 0 1) := by
  simpa using integral_hermite_succ_mul_eq_integral_hermite_mul_deriv_of_rpow 0 hα0 hα2 hf hf0 hf1

/-- **Iterated Gaussian–Hermite integration by parts under sub-quadratic exponential growth.** For
$k \in \mathbb{N}$, $\alpha \in [0, 2)$, and $f \in C^k(\mathbb{R})$ whose derivatives $f^{(j)}$
($0 \le j \le k$) satisfy `ProbabilityTheory.HasSubquadraticExpGrowth (iteratedDeriv j f) α`,
$$\int_{\mathbb{R}} H_k(x)\,f(x)\,d\gamma(x) = \int_{\mathbb{R}} f^{(k)}(x)\,d\gamma(x).$$ -/
theorem integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal_of_rpow (k : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α < 2) {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hgrow : ∀ j ≤ k, HasSubquadraticExpGrowth (iteratedDeriv j f) α) :
    ∫ x, aeval x (hermite k) * f x ∂(gaussianReal 0 1) =
      ∫ x, iteratedDeriv k f x ∂(gaussianReal 0 1) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos k)
    have hdiff : Differentiable ℝ f := hf1.differentiable one_ne_zero
    have hcd_deriv : ContDiff ℝ k (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hf0 := hgrow 0 (Nat.zero_le _)
    have hf1b := hgrow 1 (Nat.succ_le_succ (Nat.zero_le k))
    simp only [iteratedDeriv_zero] at hf0
    simp only [iteratedDeriv_one] at hf1b
    have hstep := integral_hermite_succ_mul_eq_integral_hermite_mul_deriv_of_rpow k hα0 hα2 hdiff
      hf0 hf1b
    have hih := ih hcd_deriv fun j hj ↦ by
      have hjb := hgrow (j + 1) (Nat.succ_le_succ hj)
      simpa only [← iteratedDeriv_succ'] using hjb
    simpa only [iteratedDeriv_succ'] using hstep.trans hih

/-- **Iterated Gaussian–Hermite integration by parts under unit-rate exponential growth.** If
$f \in C^k(\mathbb{R})$ satisfies $|f^{(j)}(x)| \le C_j \exp(|x|^\alpha)$ for all $0 \le j \le k$
and some $\alpha \in [0, 2)$, then
$\int_{\mathbb{R}} H_k(x)\,f(x)\,d\gamma(x) = \int_{\mathbb{R}} f^{(k)}(x)\,d\gamma(x)$. -/
theorem integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal_of_exp_abs_rpow (k : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α < 2) {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hgrow : ∀ j ≤ k, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (|x| ^ α)) :
    ∫ x, aeval x (hermite k) * f x ∂(gaussianReal 0 1) =
      ∫ x, iteratedDeriv k f x ∂(gaussianReal 0 1) :=
  integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal_of_rpow k hα0 hα2 hf
    fun j hj ↦ HasSubquadraticExpGrowth.of_le_exp_abs_rpow (hgrow j hj)

/-- **Iterated Gaussian–Hermite integration by parts under polynomial growth.** If
$f \in C^k(\mathbb{R})$ and every derivative $f^{(j)}$ ($0 \le j \le k$) has polynomial growth
`ProbabilityTheory.HasPolynomialGrowth`, then
$\int_{\mathbb{R}} H_k(x)\,f(x)\,d\gamma(x) = \int_{\mathbb{R}} f^{(k)}(x)\,d\gamma(x)$. -/
theorem integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal_of_hasPolynomialGrowth (k : ℕ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hgrow : ∀ j ≤ k, HasPolynomialGrowth (iteratedDeriv j f)) :
    ∫ x, aeval x (hermite k) * f x ∂(gaussianReal 0 1) =
      ∫ x, iteratedDeriv k f x ∂(gaussianReal 0 1) :=
  integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal_of_rpow k zero_le_one one_lt_two hf
    fun j hj ↦ (hgrow j hj).hasSubquadraticExpGrowth_one

/-- **Centered positive-variance Gaussian–Hermite integration by parts.** For $v > 0$,
$\alpha \in [0, 2)$, and $f \in C^k(\mathbb{R})$ whose derivatives $f^{(j)}$ ($0 \le j \le k$)
satisfy `ProbabilityTheory.HasSubquadraticExpGrowth (iteratedDeriv j f) α`,
$$\int_{\mathbb{R}} H_k\Bigl(\frac{y}{\sqrt{v}}\Bigr) f(y)\,d\mathcal{N}(0, v)(y)
  = (\sqrt{v})^k \int_{\mathbb{R}} f^{(k)}(y)\,d\mathcal{N}(0, v)(y).$$ -/
theorem integral_hermite_div_sqrt_mul_gaussianReal (k : ℕ) {v : ℝ≥0} (hv : 0 < v) {α : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α < 2) {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hgrow : ∀ j ≤ k, HasSubquadraticExpGrowth (iteratedDeriv j f) α) :
    ∫ y, aeval (y / Real.sqrt (v : ℝ)) (hermite k) * f y ∂(gaussianReal 0 v) =
      (Real.sqrt (v : ℝ)) ^ k * ∫ y, iteratedDeriv k f y ∂(gaussianReal 0 v) := by
  let σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hmap : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul σ, mul_zero]
    congr 1
    ext
    simp [σ, Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hpoly_cont : Continuous (fun y : ℝ ↦ aeval (y / σ) (hermite k)) := by
    have heq : (fun y : ℝ ↦ aeval (y / σ) (hermite k)) =
        fun y : ℝ ↦ ((hermite k).map (algebraMap ℤ ℝ)).eval (y / σ) := by
      ext y; rw [Polynomial.eval_map_algebraMap]
    rw [heq]
    exact (Polynomial.continuous _).comp (continuous_id.div_const σ)
  have hLHS : ∫ y, aeval (y / σ) (hermite k) * f y ∂(gaussianReal 0 v) =
      ∫ x, aeval x (hermite k) * f (σ * x) ∂(gaussianReal 0 1) := by
    rw [← hmap, integral_map (φ := (σ * ·)) (f := fun y : ℝ ↦ aeval (y / σ) (hermite k) * f y)
      (by fun_prop) (hpoly_cont.mul hf.continuous).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mul_div_cancel_left₀ x hσ_ne]
  have hRHS : ∫ y, iteratedDeriv k f y ∂(gaussianReal 0 v) =
      ∫ x, iteratedDeriv k f (σ * x) ∂(gaussianReal 0 1) := by
    rw [← hmap, integral_map (φ := (σ * ·)) (f := iteratedDeriv k f)
      (by fun_prop) (hf.continuous_iteratedDeriv' k).aestronglyMeasurable]
  let g : ℝ → ℝ := fun x ↦ f (σ * x)
  have hg_cd : ContDiff ℝ k g := hf.comp (contDiff_const.mul contDiff_id)
  have hderiv_scale : ∀ j ≤ k, iteratedDeriv j g = fun x ↦ σ ^ j * iteratedDeriv j f (σ * x) :=
    fun j hj ↦ iteratedDeriv_comp_const_mul (hf.of_le (by exact_mod_cast hj)) σ
  have hg_grow : ∀ j ≤ k, HasSubquadraticExpGrowth (iteratedDeriv j g) α := fun j hj ↦ by
    rw [hderiv_scale j hj]
    exact ((hgrow j hj).comp_const_mul σ).const_mul (σ ^ j)
  rw [hLHS, integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal_of_rpow k hα0 hα2 hg_cd
      hg_grow,
    hderiv_scale k le_rfl, integral_const_mul, hRHS]

/-- **Centered positive-variance Gaussian–Hermite integration by parts under polynomial growth.**
For $v > 0$ and $f \in C^k(\mathbb{R})$ with polynomial-growth derivatives $f^{(j)}$
($0 \le j \le k$),
$$\int_{\mathbb{R}} H_k\Bigl(\frac{y}{\sqrt{v}}\Bigr) f(y)\,d\mathcal{N}(0, v)(y)
  = (\sqrt{v})^k \int_{\mathbb{R}} f^{(k)}(y)\,d\mathcal{N}(0, v)(y).$$ -/
theorem integral_hermite_div_sqrt_mul_gaussianReal_of_hasPolynomialGrowth (k : ℕ) {v : ℝ≥0}
    (hv : 0 < v) {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hgrow : ∀ j ≤ k, HasPolynomialGrowth (iteratedDeriv j f)) :
    ∫ y, aeval (y / Real.sqrt (v : ℝ)) (hermite k) * f y ∂(gaussianReal 0 v) =
      (Real.sqrt (v : ℝ)) ^ k * ∫ y, iteratedDeriv k f y ∂(gaussianReal 0 v) :=
  integral_hermite_div_sqrt_mul_gaussianReal k hv zero_le_one one_lt_two hf
    fun j hj ↦ (hgrow j hj).hasSubquadraticExpGrowth_one

end SubquadraticHermiteIBP

/-! ### Examples and sharpness -/

section Witnesses

/-- Integrability of $x \mapsto \exp(|x|^{3/2})$ under `gaussianReal 0 1`. -/
theorem integrable_exp_abs_three_halves_gaussianReal :
    Integrable (fun x : ℝ ↦ Real.exp (|x| ^ (3 / 2 : ℝ))) (gaussianReal 0 1) := by
  simpa only [one_mul] using
    integrable_exp_mul_abs_rpow_gaussianReal (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 2) 1

/-- The smooth super-exponential function $f(x) = \exp((1 + x^2)^{3/4})$ satisfies
`ProbabilityTheory.HasSubquadraticExpGrowth` at exponent $\alpha = 3 / 2$. -/
theorem hasSubquadraticExpGrowth_exp_one_add_sq_three_fourths :
    HasSubquadraticExpGrowth (fun x : ℝ ↦ Real.exp ((1 + x ^ 2) ^ (3 / 4 : ℝ))) (3 / 2) := by
  refine hasSubquadraticExpGrowth_mono_const (C₀ := Real.exp 1) (C₁ := 1) (Real.exp_pos 1).le
    fun x ↦ ?_
  have hrpow : (1 + x ^ 2) ^ (3 / 4 : ℝ) ≤ 1 + |x| ^ (3 / 2 : ℝ) := by
    have hadd := Real.rpow_add_le_add_rpow (zero_le_one : (0 : ℝ) ≤ 1) (sq_nonneg x)
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have hsq : (x ^ 2) ^ (3 / 4 : ℝ) = |x| ^ (3 / 2 : ℝ) := by
      rw [← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]
      norm_num
    simpa only [Real.one_rpow, hsq] using hadd
  rw [abs_of_pos (Real.exp_pos _), one_mul]
  calc Real.exp ((1 + x ^ 2) ^ (3 / 4 : ℝ)) ≤ Real.exp (1 + |x| ^ (3 / 2 : ℝ)) :=
        Real.exp_le_exp.mpr hrpow
    _ = Real.exp 1 * Real.exp (|x| ^ (3 / 2 : ℝ)) := Real.exp_add _ _

/-- The function $f(x) = \exp((1 + x^2)^{3/4})$ fails
`ProbabilityTheory.HasSubquadraticExpGrowth` at exponent $\alpha = 1$. -/
theorem not_hasSubquadraticExpGrowth_exp_one_add_sq_three_fourths_one :
    ¬ HasSubquadraticExpGrowth (fun x : ℝ ↦ Real.exp ((1 + x ^ 2) ^ (3 / 4 : ℝ))) 1 := by
  rw [hasSubquadraticExpGrowth_iff]
  rintro ⟨C, hC, hb⟩
  let u : ℝ := max 1 (C + 1)
  have hu1 : 1 ≤ u := le_max_left _ _
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  have huC : C + 1 ≤ u := le_max_right _ _
  let x : ℝ := u ^ 2
  have hx0 : 0 ≤ x := sq_nonneg u
  have hlow : u ^ 3 ≤ (1 + x ^ 2) ^ (3 / 4 : ℝ) := by
    have h1 : x ^ 2 ≤ 1 + x ^ 2 := by linarith
    have h2 : (x ^ 2) ^ (3 / 4 : ℝ) ≤ (1 + x ^ 2) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg x) h1 (by norm_num)
    have h3 : (x ^ 2) ^ (3 / 4 : ℝ) = u ^ 3 := by
      simp only [x]
      rw [← pow_mul, ← Real.rpow_natCast u (2 * 2), ← Real.rpow_mul hu0]
      norm_num
    linarith
  have hbx := hb x
  rw [abs_of_pos (Real.exp_pos _), Real.rpow_one, abs_of_nonneg hx0] at hbx
  have hdiff : C + 1 ≤ u ^ 3 - C * u ^ 2 := by
    have hu2 : u ≤ u ^ 2 := by nlinarith
    have huc : 1 ≤ u - C := by linarith
    have hmul : 1 * u ≤ (u - C) * u ^ 2 := mul_le_mul huc hu2 hu0 (by linarith)
    nlinarith
  have hexp : C + 2 ≤ Real.exp (u ^ 3 - C * u ^ 2) := by
    calc C + 2 = (C + 1) + 1 := by ring
      _ ≤ (u ^ 3 - C * u ^ 2) + 1 := by linarith
      _ ≤ Real.exp (u ^ 3 - C * u ^ 2) := Real.add_one_le_exp _
  have hcontra : (C + 2) * Real.exp (C * u ^ 2) ≤ C * Real.exp (C * u ^ 2) := by
    calc (C + 2) * Real.exp (C * u ^ 2)
        ≤ Real.exp (u ^ 3 - C * u ^ 2) * Real.exp (C * u ^ 2) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
      _ = Real.exp (u ^ 3) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((1 + x ^ 2) ^ (3 / 4 : ℝ)) := Real.exp_le_exp.mpr hlow
      _ ≤ C * Real.exp (C * u ^ 2) := hbx
  have hlt : C * Real.exp (C * u ^ 2) < (C + 2) * Real.exp (C * u ^ 2) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  linarith

/-- One-step Gaussian–Hermite IBP for $f(x) = \exp((1 + x^2)^{3/4})$, which satisfies
`HasSubquadraticExpGrowth` at $\alpha = 3 / 2$ despite failing it at $\alpha = 1$. -/
theorem integral_hermite_one_mul_exp_one_add_sq_three_fourths_gaussianReal :
    ∫ x, aeval x (hermite 1) * Real.exp ((1 + x ^ 2) ^ (3 / 4 : ℝ)) ∂(gaussianReal 0 1) =
      ∫ x, deriv (fun t : ℝ ↦ Real.exp ((1 + t ^ 2) ^ (3 / 4 : ℝ))) x
        ∂(gaussianReal 0 1) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp ((1 + x ^ 2) ^ (3 / 4 : ℝ))
  have hbase : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hcd_base : ContDiff ℝ 1 (fun x : ℝ ↦ (1 + x ^ 2) ^ (3 / 4 : ℝ)) :=
    (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun x ↦ (hbase x).ne'
  have hcd : ContDiff ℝ 1 f := Real.contDiff_exp.comp hcd_base
  have hf_deriv : ∀ x : ℝ,
      deriv f x = (3 / 2 : ℝ) * x * (1 + x ^ 2) ^ (-1 / 4 : ℝ) * f x := fun x ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have hd2 := (hd1.rpow_const (p := (3 / 4 : ℝ)) (Or.inl (hbase x).ne')).exp
    rw [hd2.deriv]
    norm_num [f]
    ring
  have hf0 : HasSubquadraticExpGrowth f (3 / 2) :=
    hasSubquadraticExpGrowth_exp_one_add_sq_three_fourths
  have hf1 : HasSubquadraticExpGrowth (deriv f) (3 / 2) := by
    obtain ⟨C, hC, hb⟩ := hf0
    refine hasSubquadraticExpGrowth_mono_const (C₀ := (3 / 2 : ℝ) * C) (C₁ := C + 1)
      (by positivity) fun x ↦ ?_
    have hpow_le : (1 + x ^ 2) ^ (-1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg x]) (by norm_num)
    have hpow_nonneg : 0 ≤ (1 + x ^ 2) ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (hbase x).le _
    have hx_le : |x| ≤ Real.exp (|x| ^ (3 / 2 : ℝ)) := by
      by_cases hx : |x| ≤ 1
      · exact hx.trans (Real.one_le_exp (Real.rpow_nonneg (abs_nonneg x) _))
      · have hx1 : 1 ≤ |x| := le_of_not_ge hx
        have h1 : |x| ≤ |x| ^ (3 / 2 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
        have h2 : |x| ^ (3 / 2 : ℝ) ≤ Real.exp (|x| ^ (3 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (|x| ^ (3 / 2 : ℝ))]
        exact h1.trans h2
    rw [hf_deriv x, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_nonneg hpow_nonneg]
    calc (3 / 2 : ℝ) * |x| * (1 + x ^ 2) ^ (-1 / 4 : ℝ) * |f x|
        ≤ (3 / 2 : ℝ) * Real.exp (|x| ^ (3 / 2 : ℝ)) * 1 *
            (C * Real.exp (C * |x| ^ (3 / 2 : ℝ))) := by
          gcongr
          exact hb x
      _ = (3 / 2 : ℝ) * C * (Real.exp (|x| ^ (3 / 2 : ℝ)) * Real.exp (C * |x| ^ (3 / 2 : ℝ))) :=
          by ring
      _ = (3 / 2 : ℝ) * C * Real.exp ((C + 1) * |x| ^ (3 / 2 : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hres := integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal_of_rpow 1
    (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2) hcd
    fun j hj ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · simpa only [iteratedDeriv_zero] using hf0
      · simpa only [iteratedDeriv_one] using hf1
  simpa only [iteratedDeriv_one] using hres

private lemma iteratedDeriv_one_sq :
    iteratedDeriv 1 (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by
  rw [iteratedDeriv_one]; ext x; simp [(hasDerivAt_pow 2 x).deriv]

private lemma iteratedDeriv_two_sq :
    iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) = fun _ ↦ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one_sq]; ext x
  simp

private lemma hasPolynomialGrowth_iteratedDeriv_sq :
    ∀ j ≤ 2, HasPolynomialGrowth (iteratedDeriv j (fun x : ℝ ↦ x ^ 2)) := by
  intro j hj
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
  · refine ⟨1, 2, zero_le_one, fun x ↦ ?_⟩
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, one_mul]
    linarith
  · rw [iteratedDeriv_one_sq]
    refine ⟨2, 1, by norm_num, fun x ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, Real.norm_eq_abs, pow_one]
    linarith
  · rw [iteratedDeriv_two_sq]; exact hasPolynomialGrowth_const 2

/-- Second-order Gaussian–Hermite IBP for $x \mapsto x^2$:
$\int_{\mathbb{R}} H_2(x) x^2\,d\gamma(x) = 2$. -/
theorem integral_hermite_two_mul_sq_gaussianReal :
    ∫ x, aeval x (hermite 2) * x ^ 2 ∂(gaussianReal 0 1) = 2 := by
  have hcd : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  rw [integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal_of_hasPolynomialGrowth 2 hcd
    hasPolynomialGrowth_iteratedDeriv_sq, iteratedDeriv_two_sq]
  simp

/-- Second-order centered positive-variance Gaussian–Hermite IBP for $y \mapsto y^2$: for $v > 0$,
$\int_{\mathbb{R}} H_2(y / \sqrt{v}) y^2\,d\mathcal{N}(0, v)(y) = 2 v$. -/
theorem integral_hermite_two_div_sqrt_mul_sq_gaussianReal {v : ℝ≥0} (hv : 0 < v) :
    ∫ y, aeval (y / Real.sqrt (v : ℝ)) (hermite 2) * y ^ 2 ∂(gaussianReal 0 v) =
      2 * (v : ℝ) := by
  have hcd : ContDiff ℝ 2 (fun y : ℝ ↦ y ^ 2) := contDiff_id.pow 2
  rw [integral_hermite_div_sqrt_mul_gaussianReal_of_hasPolynomialGrowth 2 hv hcd
      hasPolynomialGrowth_iteratedDeriv_sq,
    iteratedDeriv_two_sq]
  simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  ring

/-- **Sharpness at $\alpha = 2$.** The smooth function $x \mapsto \exp(x^2 / 2)$ belongs
to `ProbabilityTheory.HasSubquadraticExpGrowth · 2` yet fails to be integrable under
`gaussianReal 0 1`, showing that the strict threshold $\alpha < 2$ cannot be relaxed to
$\alpha = 2$. -/
theorem hasSubquadraticExpGrowth_exp_half_sq_two_and_not_integrable :
    HasSubquadraticExpGrowth (fun x : ℝ ↦ Real.exp (x ^ 2 / 2)) 2 ∧
      ¬ Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 2)) (gaussianReal 0 1) := by
  refine ⟨⟨1, zero_le_one, fun x ↦ ?_⟩, not_integrable_exp_half_sq_gaussianReal.2⟩
  rw [abs_of_pos (Real.exp_pos _), one_mul, one_mul, Real.rpow_two, sq_abs]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])

end Witnesses

end ProbabilityTheory
