module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.NumberTheory.LSeries.AbstractFuncEq

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# Rectangular Epstein Zeta Functions

This module develops the analytic theory of the Epstein zeta function associated to the unimodular
rectangular binary quadratic form
$$Q_a(\xi_1, \xi_2) = a^2 \xi_1^2 + a^{-2} \xi_2^2 \quad (a > 0, (\xi_1, \xi_2) \in \mathbb{Z}^2),$$
following
(`\label{sec:epstein-zeta}`):

1. **Quadratic form and rectangular theta kernel**: `rectQuadForm` and its positivity, symmetry,
   and uniform Euclidean lower bound; the rectangular theta kernel
   $\Theta_a(t) = \theta(i a^2 t)\,\theta(i a^{-2} t)$ (`rectTheta`), its Poisson inversion law
   $\Theta_a(1/t) = t\,\Theta_a(t)$, continuity on $(0, \infty)$, rapid decay of $\Theta_a(t) - 1$
   at $+\infty$, lattice exponential series, and packaging as a self-dual `WeakFEPair ℂ`
   (`rectFEPair`).
2. **Meromorphic continuation, Dirichlet series, and functional equation**: the completed Epstein
   zeta function `completedRectEpstein` (defined via `WeakFEPair.Λ`), the branch-free uncompleted
   function `rectEpsteinZeta` (defined via `WeakFEPair.Λ₀` and `Complex.Gamma⁻¹` so that it is
   directly holomorphic on $\mathbb{C} \setminus \{1\}$, including at $s = 0$ where
   $Z_a(0) = -1$), the functional-equation factor `epsteinFuncEqFactor`, absolute convergence of
   the lattice Dirichlet series for $\mathrm{Re}(s) > 1$, Mellin and Dirichlet series identities,
   meromorphicity, simple pole of residue $\pi$ at $s = 1$, trivial zeros at negative integers,
   and the pointwise functional equation with explicit totalization guards.
3. **Real-axis behavior and negative-axis witnesses**: real-valuedness, strict positivity, and
   termwise differentiation of $Z_a(\sigma)$ on $(1, \infty)$, together with the concrete values
   $\chi(5/2) = \frac{16}{9}\pi^4 > 1$, $Z_a(-3/2) > 0$, $Z_a(0) = -1$, and non-differentiability
   at $s = 1$.

## Main declarations

- `EpsteinZeta.rectQuadForm`, `EpsteinZeta.rectQuadForm_pos`, `EpsteinZeta.rectQuadForm_inv_swap`,
  `EpsteinZeta.min_sq_inv_sq_mul_le_rectQuadForm`: unimodular rectangular binary quadratic form.
- `EpsteinZeta.rectTheta`, `EpsteinZeta.rectTheta_inv`, `EpsteinZeta.rectTheta_continuousOn_Ioi`,
  `EpsteinZeta.rectTheta_sub_one_isBigO_atTop`, `EpsteinZeta.hasSum_rectTheta_sub_one`,
  `EpsteinZeta.rectFEPair`: rectangular theta kernel and self-dual `WeakFEPair`.
- `EpsteinZeta.completedRectEpstein`, `EpsteinZeta.rectEpsteinZeta`,
  `EpsteinZeta.epsteinFuncEqFactor`, `EpsteinZeta.rectEpsteinZeta_inv`: completed and uncompleted
  rectangular Epstein zeta functions and functional-equation factor.
- `EpsteinZeta.summable_rectEpsteinZeta_real`, `EpsteinZeta.summable_rectEpsteinZeta_term`,
  `EpsteinZeta.completedRectEpstein_eq_mellin`, `EpsteinZeta.rectEpsteinZeta_eq_tsum`:
  convergence, Mellin transform, and Dirichlet series representation for $\mathrm{Re}(s) > 1$.
- `EpsteinZeta.completedRectEpstein_one_sub`, `EpsteinZeta.rectEpsteinZeta_functional_equation`,
  `EpsteinZeta.epsteinFuncEqFactor_mul_one_sub`: functional equations and reflection involution.
- `EpsteinZeta.meromorphic_rectEpsteinZeta`, `EpsteinZeta.differentiableAt_rectEpsteinZeta`,
  `EpsteinZeta.rectEpsteinZeta_zero`, `EpsteinZeta.rectEpsteinZeta_neg_nat_succ`,
  `EpsteinZeta.tendsto_sub_one_mul_rectEpsteinZeta`,
  `EpsteinZeta.not_differentiableAt_rectEpsteinZeta_one`: analytic structure, pole, and zeros.
- `EpsteinZeta.rectEpsteinZeta_ofReal_eq_tsum`, `EpsteinZeta.rectEpsteinZeta_ofReal_im_zero`,
  `EpsteinZeta.rectEpsteinZeta_re_pos`, `EpsteinZeta.summable_log_mul_rectQuadForm_rpow`,
  `EpsteinZeta.hasDerivAt_rectEpsteinZeta_ofReal`: real-axis positivity and derivative.
- `EpsteinZeta.epsteinFuncEqFactor_five_halves`,
  `EpsteinZeta.one_lt_re_epsteinFuncEqFactor_five_halves`,
  `EpsteinZeta.rectEpsteinZeta_neg_three_halves_pos`,
  `EpsteinZeta.rectEpsteinZeta_neg_three_halves_im_zero`: concrete special-value witnesses.
-/

@[expose] public section

open Complex Real Asymptotics Filter Set MeasureTheory
open scoped Topology UpperHalfPlane

namespace EpsteinZeta

/-! ### Rectangular unimodular quadratic form -/

section QuadForm

/-- The unimodular rectangular binary quadratic form $Q_a(\xi_1, \xi_2) = a^2 \xi_1^2 +
a^{-2} \xi_2^2$ on $\mathbb{Z}^2$ for real parameter $a$. -/
noncomputable def rectQuadForm (a : ℝ) (ξ : ℤ × ℤ) : ℝ :=
  a ^ 2 * (ξ.1 : ℝ) ^ 2 + a⁻¹ ^ 2 * (ξ.2 : ℝ) ^ 2

/-- Definitional expansion of `rectQuadForm`. -/
theorem rectQuadForm_def (a : ℝ) (ξ : ℤ × ℤ) :
    rectQuadForm a ξ = a ^ 2 * (ξ.1 : ℝ) ^ 2 + a⁻¹ ^ 2 * (ξ.2 : ℝ) ^ 2 :=
  rfl

@[simp, grind =]
lemma rectQuadForm_zero (a : ℝ) : rectQuadForm a 0 = 0 := by
  simp [rectQuadForm]

@[simp, grind =]
lemma rectQuadForm_neg (a : ℝ) (ξ : ℤ × ℤ) : rectQuadForm a (-ξ) = rectQuadForm a ξ := by
  simp [rectQuadForm]

/-- The rectangular quadratic form is everywhere nonnegative. -/
lemma rectQuadForm_nonneg (a : ℝ) (ξ : ℤ × ℤ) : 0 ≤ rectQuadForm a ξ := by
  rw [rectQuadForm_def]
  positivity

/-- For $a > 0$ and $\xi \neq 0$, the rectangular quadratic form is strictly positive. -/
lemma rectQuadForm_pos {a : ℝ} (ha : 0 < a) {ξ : ℤ × ℤ} (hξ : ξ ≠ 0) :
    0 < rectQuadForm a ξ := by
  rw [rectQuadForm_def]
  rcases ξ with ⟨x, y⟩
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hξ (Prod.ext h.1 h.2)
  rcases hxy with hx | hy
  · have hx' : (0 : ℝ) < (x : ℝ) ^ 2 := by positivity
    have h1 : 0 < a ^ 2 * (x : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ a⁻¹ ^ 2 * (y : ℝ) ^ 2 := by positivity
    linarith
  · have hy' : (0 : ℝ) < (y : ℝ) ^ 2 := by positivity
    have h1 : 0 ≤ a ^ 2 * (x : ℝ) ^ 2 := by positivity
    have h2 : 0 < a⁻¹ ^ 2 * (y : ℝ) ^ 2 := by positivity
    linarith

/-- For $a > 0$ and $\xi \neq 0$, `rectQuadForm a ξ` is nonzero. -/
lemma rectQuadForm_ne_zero {a : ℝ} (ha : 0 < a) {ξ : ℤ × ℤ} (hξ : ξ ≠ 0) :
    rectQuadForm a ξ ≠ 0 :=
  (rectQuadForm_pos ha hξ).ne'

/-- For $a > 0$, `rectQuadForm a ξ` vanishes if and only if $\xi = 0$. -/
@[simp, grind =]
lemma rectQuadForm_eq_zero_iff {a : ℝ} (ha : 0 < a) {ξ : ℤ × ℤ} :
    rectQuadForm a ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h
    by_contra hξ
    exact rectQuadForm_ne_zero ha hξ h
  · rintro rfl
    exact rectQuadForm_zero a

@[simp, grind =]
lemma rectQuadForm_one (ξ : ℤ × ℤ) :
    rectQuadForm 1 ξ = (ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2 := by
  simp [rectQuadForm]

@[simp, grind =]
lemma rectQuadForm_inv_swap (a : ℝ) (ξ : ℤ × ℤ) :
    rectQuadForm a⁻¹ (ξ.2, ξ.1) = rectQuadForm a ξ := by
  simp [rectQuadForm, add_comm]

/-- Uniform Euclidean lower bound for the rectangular quadratic form. -/
lemma min_sq_inv_sq_mul_le_rectQuadForm (a : ℝ) (ξ : ℤ × ℤ) :
    min (a ^ 2) (a⁻¹ ^ 2) * ((ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2) ≤ rectQuadForm a ξ := by
  rw [rectQuadForm_def, mul_add]
  gcongr
  · exact min_le_left _ _
  · exact min_le_right _ _

private lemma one_le_sq_add_sq_of_ne_zero {ξ : ℤ × ℤ} (hξ : ξ ≠ 0) :
    (1 : ℝ) ≤ (ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2 := by
  rcases ξ with ⟨x, y⟩
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hξ (Prod.ext h.1 h.2)
  rcases hxy with hx | hy
  · have h1x : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by
      have hx1 : (1 : ℤ) ≤ x ^ 2 := by
        have habs : (1 : ℤ) ≤ |x| := Int.one_le_abs hx
        have hsq : (1 : ℤ) ≤ |x| ^ 2 := one_le_pow₀ habs
        simpa [sq_abs] using hsq
      exact_mod_cast hx1
    nlinarith [sq_nonneg (y : ℝ)]
  · have h1y : (1 : ℝ) ≤ (y : ℝ) ^ 2 := by
      have hy1 : (1 : ℤ) ≤ y ^ 2 := by
        have habs : (1 : ℤ) ≤ |y| := Int.one_le_abs hy
        have hsq : (1 : ℤ) ≤ |y| ^ 2 := one_le_pow₀ habs
        simpa [sq_abs] using hsq
      exact_mod_cast hy1
    nlinarith [sq_nonneg (x : ℝ)]

/-- Positive uniform lower bound on all nonzero lattice points. -/
lemma min_sq_inv_sq_le_rectQuadForm (a : ℝ) {ξ : ℤ × ℤ} (hξ : ξ ≠ 0) :
    min (a ^ 2) (a⁻¹ ^ 2) ≤ rectQuadForm a ξ := by
  have h1 : (1 : ℝ) ≤ (ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2 := one_le_sq_add_sq_of_ne_zero hξ
  calc
    min (a ^ 2) (a⁻¹ ^ 2) = min (a ^ 2) (a⁻¹ ^ 2) * 1 := (mul_one _).symm
    _ ≤ min (a ^ 2) (a⁻¹ ^ 2) * ((ξ.1 : ℝ) ^ 2 + (ξ.2 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (le_min (sq_nonneg a) (sq_nonneg a⁻¹))
    _ ≤ rectQuadForm a ξ := min_sq_inv_sq_mul_le_rectQuadForm a ξ

end QuadForm

/-! ### Rectangular theta kernel and self-dual `WeakFEPair` -/

section ThetaKernel

/-- The rectangular theta kernel $\Theta_a(t) = \theta(i a^2 t)\,\theta(i a^{-2} t)$ associated
to `rectQuadForm a`. -/
noncomputable def rectTheta (a : ℝ) (t : ℝ) : ℂ :=
  jacobiTheta (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
    jacobiTheta (Complex.I * ((a⁻¹ ^ 2 * t : ℝ) : ℂ))

/-- Definitional expansion of `rectTheta`. -/
theorem rectTheta_def (a t : ℝ) :
    rectTheta a t =
      jacobiTheta (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        jacobiTheta (Complex.I * ((a⁻¹ ^ 2 * t : ℝ) : ℂ)) :=
  rfl

@[simp, grind =]
lemma rectTheta_inv_param (a t : ℝ) : rectTheta a⁻¹ t = rectTheta a t := by
  simp only [rectTheta, inv_inv, mul_comm]

private lemma jacobiTheta_I_mul_inv {y : ℝ} (hy : 0 < y) :
    jacobiTheta (Complex.I * ((1 / y : ℝ) : ℂ)) =
      ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ) * jacobiTheta (Complex.I * (y : ℂ)) := by
  let τ : ℍ := ⟨Complex.I * (y : ℂ), by simp [hy]⟩
  have hS := jacobiTheta_S_smul τ
  have hS_eq : ((ModularGroup.S • τ : ℍ) : ℂ) = Complex.I * ((1 / y : ℝ) : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp only [τ, one_div, ofReal_inv]
    rw [inv_neg, mul_inv, inv_I, neg_mul, neg_neg]
  have hpow : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) = ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    change (-Complex.I * (Complex.I * (y : ℂ))) ^ (1 / 2 : ℂ) = _
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul, ofReal_cpow hy.le]
    norm_num
  simpa only [hS_eq, hpow] using hS

/-- Poisson inversion law for the rectangular theta kernel: for $a > 0$ and $t > 0$,
$\Theta_a(1/t) = t\,\Theta_a(t)$. -/
theorem rectTheta_inv {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    rectTheta a (1 / t) = (t : ℂ) * rectTheta a t := by
  have h1 : a ^ 2 * (1 / t) = 1 / (a⁻¹ ^ 2 * t) := by
    field_simp [ha.ne', ht.ne']
  have h2 : a⁻¹ ^ 2 * (1 / t) = 1 / (a ^ 2 * t) := by
    field_simp [ha.ne', ht.ne']
  have hy1 : 0 < a⁻¹ ^ 2 * t := by positivity
  have hy2 : 0 < a ^ 2 * t := by positivity
  rw [rectTheta_def, h1, h2, jacobiTheta_I_mul_inv hy1, jacobiTheta_I_mul_inv hy2]
  have hprod : ((a⁻¹ ^ 2 * t) ^ (1 / 2 : ℝ)) * ((a ^ 2 * t) ^ (1 / 2 : ℝ)) = t := by
    rw [← Real.mul_rpow hy1.le hy2.le]
    have hmul : a⁻¹ ^ 2 * t * (a ^ 2 * t) = t ^ 2 := by
      field_simp [ha.ne']
    rw [hmul, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    norm_num
  have hprodC :
      (((a⁻¹ ^ 2 * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((a ^ 2 * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
        (t : ℂ) := by
    exact_mod_cast hprod
  rw [rectTheta_def]
  calc
    (((a⁻¹ ^ 2 * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * jacobiTheta (Complex.I * ((a⁻¹ ^ 2 * t : ℝ) : ℂ)) *
        ((((a ^ 2 * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          jacobiTheta (Complex.I * ((a ^ 2 * t : ℝ) : ℂ))) =
        ((((a⁻¹ ^ 2 * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((a ^ 2 * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          (jacobiTheta (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
            jacobiTheta (Complex.I * ((a⁻¹ ^ 2 * t : ℝ) : ℂ))) := by ring
    _ = (t : ℂ) *
          (jacobiTheta (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
            jacobiTheta (Complex.I * ((a⁻¹ ^ 2 * t : ℝ) : ℂ))) := by rw [hprodC]

/-- For $a > 0$, the rectangular theta kernel is continuous on $(0, \infty)$. -/
theorem rectTheta_continuousOn_Ioi {a : ℝ} (ha : 0 < a) :
    ContinuousOn (rectTheta a) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
  have ht' : 0 < t := ht
  have hc1 : ContinuousAt (fun u : ℝ ↦ jacobiTheta (Complex.I * ((a ^ 2 * u : ℝ) : ℂ))) t := by
    refine (continuousAt_jacobiTheta ?_).comp (f := fun u : ℝ ↦ Complex.I * ((a ^ 2 * u : ℝ) : ℂ))
      (by fun_prop)
    simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    positivity
  have hc2 : ContinuousAt (fun u : ℝ ↦ jacobiTheta (Complex.I * ((a⁻¹ ^ 2 * u : ℝ) : ℂ))) t := by
    refine (continuousAt_jacobiTheta ?_).comp (f := fun u : ℝ ↦ Complex.I * ((a⁻¹ ^ 2 * u : ℝ) : ℂ))
      (by fun_prop)
    simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    positivity
  exact hc1.mul hc2

private lemma jacobiTheta_I_mul_sub_one_isBigO_atTop {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (fun t : ℝ ↦ jacobiTheta (Complex.I * ((c * t : ℝ) : ℂ)) - 1) =O[atTop] (· ^ r) := by
  have htend : Tendsto (fun t : ℝ ↦ Complex.I * ((c * t : ℝ) : ℂ)) atTop (comap Complex.im atTop) :=
    Filter.tendsto_comap_iff.mpr <| by
      simpa only [Function.comp_def, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul,
        zero_add, id_eq] using Filter.Tendsto.const_mul_atTop hc tendsto_id
  have h1 := isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto htend
  have h2 : (fun t : ℝ ↦ Real.exp (-(Real.pi * c) * t)) =O[atTop] (· ^ r) :=
    (isLittleO_exp_neg_mul_rpow_atTop (mul_pos Real.pi_pos hc) r).isBigO
  refine h1.trans ?_
  convert h2 using 2 with t
  simp only [Function.comp_apply, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul,
    zero_add]
  ring_nf

/-- For $a > 0$, $\Theta_a(t) - 1$ decays faster than any real power $t^r$ as $t \to +\infty$. -/
theorem rectTheta_sub_one_isBigO_atTop {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (fun t : ℝ ↦ rectTheta a t - 1) =O[atTop] (· ^ r) := by
  let u : ℝ → ℂ := fun t ↦ jacobiTheta (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) - 1
  let v : ℝ → ℂ := fun t ↦ jacobiTheta (Complex.I * ((a⁻¹ ^ 2 * t : ℝ) : ℂ)) - 1
  have hu : u =O[atTop] (· ^ r) := jacobiTheta_I_mul_sub_one_isBigO_atTop (by positivity) r
  have hv : v =O[atTop] (· ^ r) := jacobiTheta_I_mul_sub_one_isBigO_atTop (by positivity) r
  have hv0 : v =O[atTop] (· ^ (0 : ℝ)) :=
    jacobiTheta_I_mul_sub_one_isBigO_atTop (by positivity) 0
  have huv : (fun t ↦ u t * v t) =O[atTop] (· ^ r) := by
    have hmul := hu.mul hv0
    refine hmul.congr' EventuallyEq.rfl ?_
    filter_upwards with t
    simp [Real.rpow_zero]
  have hsum : (fun t ↦ u t + v t + u t * v t) =O[atTop] (· ^ r) := (hu.add hv).add huv
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  simp only [u, v, rectTheta_def]
  ring

private lemma hasSum_jacobiTheta_I_mul {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasSum (fun n : ℤ ↦ Complex.exp (-(Real.pi * (c * (n : ℝ) ^ 2) * t : ℝ)))
      (jacobiTheta (Complex.I * ((c * t : ℝ) : ℂ))) := by
  have hτ : 0 < (Complex.I * ((c * t : ℝ) : ℂ)).im := by
    simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    positivity
  have h := hasSum_jacobiTheta₂_term 0 hτ
  simp only [jacobiTheta₂_term, mul_zero, zero_add, ← jacobiTheta_eq_jacobiTheta₂] at h
  refine h.congr_fun fun n ↦ ?_
  congr 1
  push_cast
  calc
    -((Real.pi : ℂ) * ((c : ℂ) * (n : ℂ) ^ 2) * (t : ℂ)) =
        (Real.pi : ℂ) * ((c : ℂ) * (n : ℂ) ^ 2) * (t : ℂ) * (Complex.I * Complex.I) := by
      rw [I_mul_I]; ring
    _ = (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * ((c : ℂ) * (t : ℂ))) := by ring

private lemma summable_norm_exp_neg_sq {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Summable fun n : ℤ ↦ ‖Complex.exp (-(Real.pi * (c * (n : ℝ) ^ 2) * t : ℝ))‖ := by
  have hτ : 0 < (Complex.I * ((c * t : ℝ) : ℂ)).im := by
    simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    positivity
  have hgeom : Summable fun n : ℕ ↦ Real.exp (-Real.pi * (c * t)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le <|
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, mul_pos hc ht])
  have hgeomZ : Summable fun n : ℤ ↦ Real.exp (-Real.pi * (c * t)) ^ n.natAbs := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using hgeom
    · simpa using hgeom
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeomZ
  have hle := norm_exp_mul_sq_le hτ n
  have him : (Complex.I * ((c * t : ℝ) : ℂ)).im = c * t := by simp
  rw [him] at hle
  have harg : -(((Real.pi * (c * (n : ℝ) ^ 2) * t : ℝ) : ℂ)) =
      (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * ((c * t : ℝ) : ℂ)) := by
    push_cast
    calc
      -((Real.pi : ℂ) * ((c : ℂ) * (n : ℂ) ^ 2) * (t : ℂ)) =
          (Real.pi : ℂ) * ((c : ℂ) * (n : ℂ) ^ 2) * (t : ℂ) * (Complex.I * Complex.I) := by
        rw [I_mul_I]; ring
      _ = (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * ((c : ℂ) * (t : ℂ))) := by ring
  rw [harg]
  exact hle

/-- Full lattice exponential series for the rectangular theta kernel on $\mathbb{Z}^2$. -/
theorem hasSum_rectTheta {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasSum (fun ξ : ℤ × ℤ ↦ Complex.exp (-Real.pi * rectQuadForm a ξ * t)) (rectTheta a t) := by
  have h1 := hasSum_jacobiTheta_I_mul (c := a ^ 2) (by positivity) ht
  have h2 := hasSum_jacobiTheta_I_mul (c := a⁻¹ ^ 2) (by positivity) ht
  have hs1 := summable_norm_exp_neg_sq (c := a ^ 2) (by positivity) ht
  have hs2 := summable_norm_exp_neg_sq (c := a⁻¹ ^ 2) (by positivity) ht
  have hprod_sum :
      Summable fun ξ : ℤ × ℤ ↦
        Complex.exp (-(Real.pi * (a ^ 2 * (ξ.1 : ℝ) ^ 2) * t : ℝ)) *
          Complex.exp (-(Real.pi * (a⁻¹ ^ 2 * (ξ.2 : ℝ) ^ 2) * t : ℝ)) :=
    summable_mul_of_summable_norm hs1 hs2
  have hprod_eq :
      (∑' ξ : ℤ × ℤ,
        Complex.exp (-(Real.pi * (a ^ 2 * (ξ.1 : ℝ) ^ 2) * t : ℝ)) *
          Complex.exp (-(Real.pi * (a⁻¹ ^ 2 * (ξ.2 : ℝ) ^ 2) * t : ℝ))) =
        rectTheta a t := by
    rw [← tsum_mul_tsum_of_summable_norm hs1 hs2, h1.tsum_eq, h2.tsum_eq, ← rectTheta_def]
  have hhas : HasSum (fun ξ : ℤ × ℤ ↦
      Complex.exp (-(Real.pi * (a ^ 2 * (ξ.1 : ℝ) ^ 2) * t : ℝ)) *
        Complex.exp (-(Real.pi * (a⁻¹ ^ 2 * (ξ.2 : ℝ) ^ 2) * t : ℝ))) (rectTheta a t) :=
    hprod_eq ▸ hprod_sum.hasSum
  refine hhas.congr_fun fun ξ ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  rw [rectQuadForm_def]
  push_cast
  ring

/-- Nonzero-lattice exponential series for $\Theta_a(t) - 1$. -/
theorem hasSum_rectTheta_sub_one {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasSum (fun ξ : {ξ : ℤ × ℤ // ξ ≠ 0} ↦ Complex.exp (-Real.pi * rectQuadForm a ξ.1 * t))
      (rectTheta a t - 1) := by
  have h0 := hasSum_ite_sub_hasSum (hasSum_rectTheta ha ht) (0 : ℤ × ℤ)
  simp only [rectQuadForm_zero, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero] at h0
  have hind : HasSum (Set.indicator {ξ : ℤ × ℤ | ξ ≠ 0}
      (fun ξ : ℤ × ℤ ↦ Complex.exp (-Real.pi * rectQuadForm a ξ * t))) (rectTheta a t - 1) := by
    refine h0.congr_fun fun ξ ↦ ?_
    by_cases hξ : ξ = 0
    · simp [hξ]
    · simp [Set.indicator_of_mem, hξ]
  exact (hasSum_subtype_iff_indicator (s := {ξ : ℤ × ℤ | ξ ≠ 0})).mpr hind

/-- The self-dual `WeakFEPair` associated to `rectTheta a` for $a > 0$, with weight $k = 1$,
root number $\varepsilon = 1$, and constant terms $f_0 = g_0 = 1$. -/
@[simps]
noncomputable def rectFEPair (a : ℝ) (ha : 0 < a) : WeakFEPair ℂ where
  f := rectTheta a
  g := rectTheta a
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (rectTheta_continuousOn_Ioi ha).locallyIntegrableOn measurableSet_Ioi
  hg_int := (rectTheta_continuousOn_Ioi ha).locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq x hx := by
    simpa [Real.rpow_one, one_mul, smul_eq_mul] using rectTheta_inv ha hx
  hf_top := rectTheta_sub_one_isBigO_atTop ha
  hg_top := rectTheta_sub_one_isBigO_atTop ha

@[simp, grind =]
lemma rectFEPair_symm (a : ℝ) (ha : 0 < a) : (rectFEPair a ha).symm = rectFEPair a ha := by
  unfold rectFEPair WeakFEPair.symm
  simp

@[simp, grind =]
lemma rectFEPair_inv (a : ℝ) (ha : 0 < a) :
    rectFEPair a⁻¹ (inv_pos.mpr ha) = rectFEPair a ha := by
  have hfun : rectTheta a⁻¹ = rectTheta a := funext (rectTheta_inv_param a)
  unfold rectFEPair
  congr 1

end ThetaKernel

/-! ### Completed and uncompleted rectangular Epstein zeta functions -/

section ZetaDefs

/-- The completed rectangular Epstein zeta function $\Lambda_a(s)$, defined for $a > 0$ as the
continued Mellin transform `(rectFEPair a ha).Λ s` and extended by $0$ for $a \le 0$. -/
noncomputable def completedRectEpstein (a : ℝ) (s : ℂ) : ℂ :=
  if h : 0 < a then (rectFEPair a h).Λ s else 0

/-- Definitional expansion of `completedRectEpstein`. -/
theorem completedRectEpstein_def (a : ℝ) (s : ℂ) :
    completedRectEpstein a s = if h : 0 < a then (rectFEPair a h).Λ s else 0 :=
  rfl

@[simp, grind =]
lemma completedRectEpstein_of_pos {a : ℝ} (ha : 0 < a) (s : ℂ) :
    completedRectEpstein a s = (rectFEPair a ha).Λ s := by
  simp [completedRectEpstein, ha]

@[simp, grind =]
lemma completedRectEpstein_of_nonpos {a : ℝ} (ha : a ≤ 0) (s : ℂ) :
    completedRectEpstein a s = 0 := by
  simp [completedRectEpstein, ha.not_gt]

@[grind =]
lemma completedRectEpstein_inv {a : ℝ} (ha : 0 < a) (s : ℂ) :
    completedRectEpstein a⁻¹ s = completedRectEpstein a s := by
  rw [completedRectEpstein_of_pos (inv_pos.mpr ha), completedRectEpstein_of_pos ha, rectFEPair_inv]

/-- The uncompleted rectangular Epstein zeta function $Z_a(s)$, written via the entire function
`(rectFEPair a ha).Λ₀` and `Complex.Gamma⁻¹` so that it is holomorphic on $\mathbb{C} \setminus
\{1\}$ (including $s = 0$, where $Z_a(0) = -1$) and agrees with $\pi^s \Gamma(s)^{-1} \Lambda_a(s)$
for all $s \neq 0$. Extended by $0$ for $a \le 0$. -/
noncomputable def rectEpsteinZeta (a : ℝ) (s : ℂ) : ℂ :=
  if h : 0 < a then
    (Real.pi : ℂ) ^ s *
      ((Complex.Gamma s)⁻¹ * (rectFEPair a h).Λ₀ s -
        (Complex.Gamma (s + 1))⁻¹ -
        (Complex.Gamma s)⁻¹ / (1 - s))
  else 0

/-- Definitional expansion of `rectEpsteinZeta`. -/
theorem rectEpsteinZeta_def (a : ℝ) (s : ℂ) :
    rectEpsteinZeta a s =
      if h : 0 < a then
        (Real.pi : ℂ) ^ s *
          ((Complex.Gamma s)⁻¹ * (rectFEPair a h).Λ₀ s -
            (Complex.Gamma (s + 1))⁻¹ -
            (Complex.Gamma s)⁻¹ / (1 - s))
      else 0 :=
  rfl

@[simp, grind =]
lemma rectEpsteinZeta_of_nonpos {a : ℝ} (ha : a ≤ 0) (s : ℂ) :
    rectEpsteinZeta a s = 0 := by
  simp [rectEpsteinZeta, ha.not_gt]

private lemma rectEpsteinZeta_of_pos {a : ℝ} (ha : 0 < a) (s : ℂ) :
    rectEpsteinZeta a s =
      (Real.pi : ℂ) ^ s *
        ((Complex.Gamma s)⁻¹ * (rectFEPair a ha).Λ₀ s -
          (Complex.Gamma (s + 1))⁻¹ -
          (Complex.Gamma s)⁻¹ / (1 - s)) := by
  simp [rectEpsteinZeta, ha]

/-- Away from $s = 0$, `rectEpsteinZeta a s` equals $\pi^s \Gamma(s)^{-1} \Lambda_a(s)$. -/
theorem rectEpsteinZeta_eq_of_ne_zero (a : ℝ) {s : ℂ} (hs : s ≠ 0) :
    rectEpsteinZeta a s =
      (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * completedRectEpstein a s := by
  by_cases ha : 0 < a
  · rw [rectEpsteinZeta_of_pos ha, completedRectEpstein_of_pos ha, WeakFEPair.Λ]
    simp only [rectFEPair_k, rectFEPair_ε, rectFEPair_f₀, rectFEPair_g₀, ofReal_one, smul_eq_mul,
      mul_one]
    have hgam : (Complex.Gamma s)⁻¹ * (1 / s) = (Complex.Gamma (s + 1))⁻¹ := by
      rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s]
      field_simp [hs]
    rw [mul_assoc]
    congr 1
    rw [mul_sub, mul_sub, hgam, mul_one_div]
  · have hle : a ≤ 0 := not_lt.mp ha
    rw [rectEpsteinZeta_of_nonpos hle, completedRectEpstein_of_nonpos hle, mul_zero]

@[simp, grind =]
lemma rectEpsteinZeta_inv {a : ℝ} (ha : 0 < a) (s : ℂ) :
    rectEpsteinZeta a⁻¹ s = rectEpsteinZeta a s := by
  rw [rectEpsteinZeta_of_pos (inv_pos.mpr ha), rectEpsteinZeta_of_pos ha, rectFEPair_inv]

/-- The functional-equation factor $\chi(s) = \pi^{2s - 1} \Gamma(1 - s) / \Gamma(s)$ for
two-dimensional unimodular Epstein zeta functions. -/
noncomputable def epsteinFuncEqFactor (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (2 * s - 1) * (Complex.Gamma (1 - s) / Complex.Gamma s)

/-- Definitional expansion of `epsteinFuncEqFactor`. -/
theorem epsteinFuncEqFactor_def (s : ℂ) :
    epsteinFuncEqFactor s =
      (Real.pi : ℂ) ^ (2 * s - 1) * (Complex.Gamma (1 - s) / Complex.Gamma s) :=
  rfl

end ZetaDefs

/-! ### Absolute convergence, Mellin transform, Dirichlet series, and functional equation -/

section AnalyticTheory

private lemma summable_one_add_sq_rpow_int {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (-σ / 2) := by
  have hnat : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-σ / 2) := by
    rw [← summable_nat_add_iff 1]
    have hp : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ σ :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hσ)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hbase : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
    have hpow : (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-σ / 2) ≤ (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-σ / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
    refine hpow.trans_eq ?_
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
    have hexp : (2 : ℝ) * (-σ / 2) = -σ := by ring
    rw [Nat.cast_ofNat, hexp, Real.rpow_neg hn_pos.le, one_div]
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa using hnat

/-- For $a > 0$ and real $\sigma > 1$, the real lattice Epstein series converges. -/
theorem summable_rectEpsteinZeta_real {a σ : ℝ} (ha : 0 < a) (hσ : 1 < σ) :
    Summable fun ξ : {ξ : ℤ × ℤ // ξ ≠ 0} ↦ (rectQuadForm a ξ.1) ^ (-σ) := by
  let c : ℝ := min (a ^ 2) (a⁻¹ ^ 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have h1d := summable_one_add_sq_rpow_int hσ
  have h2d : Summable fun ξ : ℤ × ℤ ↦
      (1 + (ξ.1 : ℝ) ^ 2) ^ (-σ / 2) * (1 + (ξ.2 : ℝ) ^ 2) ^ (-σ / 2) :=
    h1d.mul_of_nonneg h1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hsub : Summable fun ξ : {ξ : ℤ × ℤ // ξ ≠ 0} ↦
      (c ^ (-σ) * (4 : ℝ) ^ (σ / 2)) *
        ((1 + (ξ.1.1 : ℝ) ^ 2) ^ (-σ / 2) * (1 + (ξ.1.2 : ℝ) ^ 2) ^ (-σ / 2)) :=
    (h2d.subtype (fun ξ : ℤ × ℤ ↦ ξ ≠ 0)).mul_left (c ^ (-σ) * (4 : ℝ) ^ (σ / 2))
  refine Summable.of_nonneg_of_le (fun ξ ↦ Real.rpow_nonneg (rectQuadForm_nonneg a ξ.1) _)
    (fun ξ ↦ ?_) hsub
  have hnorm_ge_one : (1 : ℝ) ≤ (ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2 :=
    one_le_sq_add_sq_of_ne_zero ξ.2
  have hnorm_pos : (0 : ℝ) < (ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2 := by linarith
  have hq1 : (rectQuadForm a ξ.1) ^ (-σ) ≤
      c ^ (-σ) * ((ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2) ^ (-σ) := by
    rw [← Real.mul_rpow hc.le hnorm_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hc hnorm_pos)
      (min_sq_inv_sq_mul_le_rectQuadForm a ξ.1) (by linarith)
  have hprod_le : (1 + (ξ.1.1 : ℝ) ^ 2) * (1 + (ξ.1.2 : ℝ) ^ 2) ≤
      4 * ((ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2) ^ 2 := by
    have hx : 1 + (ξ.1.1 : ℝ) ^ 2 ≤ 2 * ((ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2) := by
      nlinarith [sq_nonneg (ξ.1.2 : ℝ)]
    have hy : 1 + (ξ.1.2 : ℝ) ^ 2 ≤ 2 * ((ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2) := by
      nlinarith [sq_nonneg (ξ.1.1 : ℝ)]
    have hmul := mul_le_mul hx hy (by positivity) (by positivity)
    linarith
  have hrpow_le : (4 * ((ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2) ^ 2) ^ (-σ / 2) ≤
      ((1 + (ξ.1.1 : ℝ) ^ 2) * (1 + (ξ.1.2 : ℝ) ^ 2)) ^ (-σ / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hprod_le (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast ((ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2) 2,
    ← Real.rpow_mul hnorm_pos.le] at hrpow_le
  have hexp2 : (2 : ℝ) * (-σ / 2) = -σ := by ring
  rw [Nat.cast_ofNat, hexp2] at hrpow_le
  have hnorm_bound : ((ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2) ^ (-σ) ≤
      (4 : ℝ) ^ (σ / 2) *
        ((1 + (ξ.1.1 : ℝ) ^ 2) ^ (-σ / 2) * (1 + (ξ.1.2 : ℝ) ^ 2) ^ (-σ / 2)) := by
    have h4 : (4 : ℝ) ^ (σ / 2) * (4 : ℝ) ^ (-σ / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
        show σ / 2 + -σ / 2 = 0 by ring, Real.rpow_zero]
    calc
      ((ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2) ^ (-σ) =
          (4 : ℝ) ^ (σ / 2) * ((4 : ℝ) ^ (-σ / 2) *
            ((ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2) ^ (-σ)) := by
        rw [← mul_assoc, h4, one_mul]
      _ ≤ (4 : ℝ) ^ (σ / 2) *
            ((1 + (ξ.1.1 : ℝ) ^ 2) ^ (-σ / 2) * (1 + (ξ.1.2 : ℝ) ^ 2) ^ (-σ / 2)) := by
        gcongr
  calc
    (rectQuadForm a ξ.1) ^ (-σ) ≤ c ^ (-σ) * ((ξ.1.1 : ℝ) ^ 2 + (ξ.1.2 : ℝ) ^ 2) ^ (-σ) := hq1
    _ ≤ c ^ (-σ) * ((4 : ℝ) ^ (σ / 2) *
          ((1 + (ξ.1.1 : ℝ) ^ 2) ^ (-σ / 2) * (1 + (ξ.1.2 : ℝ) ^ 2) ^ (-σ / 2))) := by
      gcongr
    _ = (c ^ (-σ) * (4 : ℝ) ^ (σ / 2)) *
          ((1 + (ξ.1.1 : ℝ) ^ 2) ^ (-σ / 2) * (1 + (ξ.1.2 : ℝ) ^ 2) ^ (-σ / 2)) := by
      ring

/-- For $a > 0$ and $\mathrm{Re}(s) > 1$, the complex rectangular Epstein series is summable. -/
theorem summable_rectEpsteinZeta_term {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : 1 < s.re) :
    Summable fun ξ : {ξ : ℤ × ℤ // ξ ≠ 0} ↦ (rectQuadForm a ξ.1 : ℂ) ^ (-s) := by
  refine (summable_rectEpsteinZeta_real ha hs).of_norm_bounded fun ξ ↦ ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (rectQuadForm_pos ha ξ.2), neg_re]

/-- For $a > 0$ and $\mathrm{Re}(s) > 1$, `completedRectEpstein a s` is the Mellin transform of
$t \mapsto \Theta_a(t) - 1$. -/
theorem hasMellin_completedRectEpstein {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : 1 < s.re) :
    HasMellin (fun t ↦ rectTheta a t - 1) s (completedRectEpstein a s) := by
  rw [completedRectEpstein_of_pos ha]
  simpa using (rectFEPair a ha).hasMellin (by simpa using hs)

/-- For $a > 0$ and $\mathrm{Re}(s) > 1$, `completedRectEpstein a s` equals
`mellin (fun t ↦ rectTheta a t - 1) s`. -/
theorem completedRectEpstein_eq_mellin {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : 1 < s.re) :
    completedRectEpstein a s = mellin (fun t ↦ rectTheta a t - 1) s :=
  (hasMellin_completedRectEpstein ha hs).2.symm

/-- Termwise series representation for `completedRectEpstein a s` when $\mathrm{Re}(s) > 1$. -/
theorem hasSum_completedRectEpstein {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : 1 < s.re) :
    HasSum (fun ξ : {ξ : ℤ × ℤ // ξ ≠ 0} ↦
      (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * (rectQuadForm a ξ.1 : ℂ) ^ (-s))
      (completedRectEpstein a s) := by
  rw [completedRectEpstein_eq_mellin ha hs]
  have hF : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun ξ : {ξ : ℤ × ℤ // ξ ≠ 0} ↦
        (1 : ℂ) * (Real.exp (-Real.pi * rectQuadForm a ξ.1 * t) : ℂ)) (rectTheta a t - 1) := by
    intro t ht
    refine (hasSum_rectTheta_sub_one ha ht).congr_fun fun ξ ↦ ?_
    rw [one_mul, Complex.ofReal_exp]
    push_cast
    rfl
  have hsum : Summable fun ξ : {ξ : ℤ × ℤ // ξ ≠ 0} ↦
      ‖(1 : ℂ)‖ / (rectQuadForm a ξ.1) ^ s.re := by
    refine (summable_rectEpsteinZeta_real ha hs).congr fun ξ ↦ ?_
    rw [norm_one, one_div, Real.rpow_neg (rectQuadForm_nonneg a ξ.1)]
  have hm := hasSum_mellin_pi_mul (a := fun _ : {ξ : ℤ × ℤ // ξ ≠ 0} ↦ (1 : ℂ))
    (q := fun ξ ↦ rectQuadForm a ξ.1) (F := fun t ↦ rectTheta a t - 1)
    (fun ξ ↦ Or.inr (rectQuadForm_pos ha ξ.2)) (zero_lt_one.trans hs) hF hsum
  refine hm.congr_fun fun ξ ↦ ?_
  rw [mul_one, div_eq_mul_inv, ← cpow_neg]

/-- `HasSum` representation of `rectEpsteinZeta a s` for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_rectEpsteinZeta {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : 1 < s.re) :
    HasSum (fun ξ : {ξ : ℤ × ℤ // ξ ≠ 0} ↦ (rectQuadForm a ξ.1 : ℂ) ^ (-s))
      (rectEpsteinZeta a s) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    linarith
  have hgam : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [rectEpsteinZeta_eq_of_ne_zero a hs0]
  refine ((hasSum_completedRectEpstein ha hs).mul_left
    ((Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹)).congr_fun fun ξ ↦ ?_
  have hpi_cancel : (Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-s) = 1 := by
    rw [← cpow_add _ _ hpi, add_neg_cancel, cpow_zero]
  symm
  calc
    (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
        ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * (rectQuadForm a ξ.1 : ℂ) ^ (-s)) =
        ((Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-s)) *
          ((Complex.Gamma s)⁻¹ * Complex.Gamma s) * (rectQuadForm a ξ.1 : ℂ) ^ (-s) := by ring
    _ = (rectQuadForm a ξ.1 : ℂ) ^ (-s) := by
      rw [hpi_cancel, inv_mul_cancel₀ hgam, one_mul, one_mul]

/-- For $a > 0$ and $\mathrm{Re}(s) > 1$, `rectEpsteinZeta a s` equals the Dirichlet series over
$\mathbb{Z}^2 \setminus \{0\}$. -/
theorem rectEpsteinZeta_eq_tsum {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : 1 < s.re) :
    rectEpsteinZeta a s = ∑' ξ : {ξ : ℤ × ℤ // ξ ≠ 0}, (rectQuadForm a ξ.1 : ℂ) ^ (-s) :=
  (hasSum_rectEpsteinZeta ha hs).tsum_eq.symm

/-- Functional equation for the completed rectangular Epstein zeta function: for $a > 0$ and all
$s \in \mathbb{C}$, $\Lambda_a(1 - s) = \Lambda_a(s)$. -/
theorem completedRectEpstein_one_sub {a : ℝ} (ha : 0 < a) (s : ℂ) :
    completedRectEpstein a (1 - s) = completedRectEpstein a s := by
  rw [completedRectEpstein_of_pos ha, completedRectEpstein_of_pos ha]
  have hfe := (rectFEPair a ha).functional_equation s
  simpa [rectFEPair_symm] using hfe

/-- Involution identity for `epsteinFuncEqFactor` away from all integer poles of $\Gamma(s)$ and
$\Gamma(1 - s)$. -/
theorem epsteinFuncEqFactor_mul_one_sub {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ))
    (h1s : ∀ n : ℕ, 1 - s ≠ -(n : ℂ)) :
    epsteinFuncEqFactor s * epsteinFuncEqFactor (1 - s) = 1 := by
  have hgs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  have hg1s : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero h1s
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [epsteinFuncEqFactor_def, epsteinFuncEqFactor_def, sub_sub_cancel]
  have hpi_prod : (Real.pi : ℂ) ^ (2 * s - 1) * (Real.pi : ℂ) ^ (2 * (1 - s) - 1) = 1 := by
    rw [← cpow_add _ _ hpi]
    have hexp : 2 * s - 1 + (2 * (1 - s) - 1) = 0 := by ring
    rw [hexp, cpow_zero]
  calc
    (Real.pi : ℂ) ^ (2 * s - 1) * (Complex.Gamma (1 - s) / Complex.Gamma s) *
        ((Real.pi : ℂ) ^ (2 * (1 - s) - 1) * (Complex.Gamma s / Complex.Gamma (1 - s))) =
        ((Real.pi : ℂ) ^ (2 * s - 1) * (Real.pi : ℂ) ^ (2 * (1 - s) - 1)) *
          ((Complex.Gamma (1 - s) / Complex.Gamma s) *
            (Complex.Gamma s / Complex.Gamma (1 - s))) := by ring
    _ = 1 := by
      rw [hpi_prod, one_mul]
      field_simp [hgs, hg1s]

/-- Pointwise functional equation for the rectangular Epstein zeta function: for $a > 0$,
$s \neq 0$, and $1 - s \notin -\mathbb{N}$, $Z_a(s) = \chi(s)\,Z_a(1 - s)$. The hypotheses
$s \neq 0$ and $1 - s \notin -\mathbb{N}$ guard Mathlib's totalized zero value of $\Gamma$ at
nonpositive integers (at $s = 0$, $Z_a(0) = -1$ whereas $\chi(0)\,Z_a(1) = 0$). -/
theorem rectEpsteinZeta_functional_equation {a : ℝ} {s : ℂ} (ha : 0 < a) (hs0 : s ≠ 0)
    (hs : ∀ n : ℕ, 1 - s ≠ -(n : ℂ)) :
    rectEpsteinZeta a s = epsteinFuncEqFactor s * rectEpsteinZeta a (1 - s) := by
  have h1s0 : 1 - s ≠ 0 := by simpa using hs 0
  have hg1s : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hs
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [rectEpsteinZeta_eq_of_ne_zero a hs0, rectEpsteinZeta_eq_of_ne_zero a h1s0,
    completedRectEpstein_one_sub ha s, epsteinFuncEqFactor_def]
  have hpi_mul : (Real.pi : ℂ) ^ (2 * s - 1) * (Real.pi : ℂ) ^ (1 - s) = (Real.pi : ℂ) ^ s := by
    rw [← cpow_add _ _ hpi]
    congr 1
    ring
  have hgam_mul :
      (Complex.Gamma (1 - s) / Complex.Gamma s) * (Complex.Gamma (1 - s))⁻¹ =
        (Complex.Gamma s)⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hg1s, one_mul]
  calc
    (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * completedRectEpstein a s =
        ((Real.pi : ℂ) ^ (2 * s - 1) * (Real.pi : ℂ) ^ (1 - s)) *
          ((Complex.Gamma (1 - s) / Complex.Gamma s) * (Complex.Gamma (1 - s))⁻¹) *
          completedRectEpstein a s := by rw [hpi_mul, hgam_mul]
    _ = (Real.pi : ℂ) ^ (2 * s - 1) * (Complex.Gamma (1 - s) / Complex.Gamma s) *
          ((Real.pi : ℂ) ^ (1 - s) * (Complex.Gamma (1 - s))⁻¹ *
            completedRectEpstein a s) := by ring

end AnalyticTheory

/-! ### Meromorphic continuation, differentiability, residue, and trivial zeros -/

section MeromorphicStructure

/-- For $a > 0$, `completedRectEpstein a` is meromorphic on $\mathbb{C}$. -/
theorem meromorphic_completedRectEpstein {a : ℝ} (ha : 0 < a) :
    Meromorphic (completedRectEpstein a) := by
  have heq : completedRectEpstein a = (rectFEPair a ha).Λ :=
    funext (completedRectEpstein_of_pos ha)
  rw [heq]
  exact (rectFEPair a ha).meromorphic_Λ

/-- For $a > 0$, `completedRectEpstein a` has a simple pole at $s = 1$. -/
theorem meromorphicOrderAt_completedRectEpstein_one {a : ℝ} (ha : 0 < a) :
    meromorphicOrderAt (completedRectEpstein a) 1 = (-1 : ℤ) := by
  have heq : completedRectEpstein a = (rectFEPair a ha).Λ :=
    funext (completedRectEpstein_of_pos ha)
  rw [heq]
  simpa using (rectFEPair a ha).meromorphicOrderAt_Λ_k one_ne_zero

/-- For $a > 0$, `rectEpsteinZeta a` is meromorphic on $\mathbb{C}$. -/
theorem meromorphic_rectEpsteinZeta {a : ℝ} (ha : 0 < a) :
    Meromorphic (rectEpsteinZeta a) := by
  have heq : rectEpsteinZeta a = fun s : ℂ ↦
      (Real.pi : ℂ) ^ s *
        ((Complex.Gamma s)⁻¹ * (rectFEPair a ha).Λ₀ s -
          (Complex.Gamma (s + 1))⁻¹ -
          (Complex.Gamma s)⁻¹ / (1 - s)) :=
    funext (rectEpsteinZeta_of_pos ha)
  rw [heq]
  intro s
  have hpi : AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ z) s :=
    (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).analyticAt s
  have hgam : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) s :=
    Complex.differentiable_one_div_Gamma.analyticAt s
  have hgam1 : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add
      (differentiable_const 1))).analyticAt s
  have hΛ₀ : AnalyticAt ℂ (rectFEPair a ha).Λ₀ s :=
    (rectFEPair a ha).differentiable_Λ₀.analyticAt s
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) s :=
    ((differentiable_const (1 : ℂ)).sub differentiable_id).analyticAt s
  exact hpi.meromorphicAt.mul
    (((hgam.meromorphicAt.mul hΛ₀.meromorphicAt).sub hgam1.meromorphicAt).sub
      (hgam.meromorphicAt.div hlin.meromorphicAt))

/-- For $a > 0$, `rectEpsteinZeta a` is complex-differentiable at every $s \neq 1$, including
$s = 0$ and all negative integers. -/
theorem differentiableAt_rectEpsteinZeta {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : s ≠ 1) :
    DifferentiableAt ℂ (rectEpsteinZeta a) s := by
  have heq : rectEpsteinZeta a = fun z : ℂ ↦
      (Real.pi : ℂ) ^ z *
        ((Complex.Gamma z)⁻¹ * (rectFEPair a ha).Λ₀ z -
          (Complex.Gamma (z + 1))⁻¹ -
          (Complex.Gamma z)⁻¹ / (1 - z)) :=
    funext (rectEpsteinZeta_of_pos ha)
  rw [heq]
  have hpi : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ z) s :=
    (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))) s
  have hgam : DifferentiableAt ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) s :=
    Complex.differentiable_one_div_Gamma s
  have hgam1 : DifferentiableAt ℂ (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add (differentiable_const 1))) s
  have hΛ₀ : DifferentiableAt ℂ (rectFEPair a ha).Λ₀ s :=
    (rectFEPair a ha).differentiable_Λ₀ s
  have hdiv : DifferentiableAt ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹ / (1 - z)) s :=
    hgam.div ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) (sub_ne_zero.mpr hs.symm)
  exact hpi.mul (((hgam.mul hΛ₀).sub hgam1).sub hdiv)

/-- For $a > 0$, the rectangular Epstein zeta function satisfies $Z_a(0) = -1$. -/
@[simp, grind =]
theorem rectEpsteinZeta_zero {a : ℝ} (ha : 0 < a) : rectEpsteinZeta a 0 = -1 := by
  rw [rectEpsteinZeta_of_pos ha]
  simp [Complex.Gamma_zero, Complex.Gamma_one]

/-- Trivial zeros of the rectangular Epstein zeta function at every negative integer
$-(n + 1)$ ($n \in \mathbb{N}$). -/
@[grind =]
theorem rectEpsteinZeta_neg_nat_succ (a : ℝ) (n : ℕ) :
    rectEpsteinZeta a (-((n : ℂ) + 1)) = 0 := by
  by_cases ha : 0 < a
  · rw [rectEpsteinZeta_of_pos ha]
    have h1 : Complex.Gamma (-((n : ℂ) + 1)) = 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using Complex.Gamma_neg_nat_eq_zero (n + 1)
    have h2 : Complex.Gamma (-((n : ℂ) + 1) + 1) = 0 := by
      have harg : -((n : ℂ) + 1) + 1 = -(n : ℂ) := by ring
      rw [harg]
      exact Complex.Gamma_neg_nat_eq_zero n
    rw [h1, h2]
    simp
  · exact rectEpsteinZeta_of_nonpos (not_lt.mp ha) _

/-- For $a > 0$, the residue of `rectEpsteinZeta a` at $s = 1$ equals $\pi$:
$(s - 1) Z_a(s) \to \pi$ as $s \to 1$, $s \neq 1$. -/
theorem tendsto_sub_one_mul_rectEpsteinZeta {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℂ ↦ (s - 1) * rectEpsteinZeta a s) (𝓝[≠] 1) (𝓝 (Real.pi : ℂ)) := by
  have hΛ : Tendsto (fun s : ℂ ↦ (s - 1) * completedRectEpstein a s) (𝓝[≠] 1) (𝓝 1) := by
    have hres := (rectFEPair a ha).Λ_residue_k
    simp only [rectFEPair_k, rectFEPair_ε, rectFEPair_g₀, ofReal_one, smul_eq_mul, mul_one] at hres
    exact hres.congr fun s ↦ by rw [completedRectEpstein_of_pos ha]
  have hpi : Tendsto (fun s : ℂ ↦ (Real.pi : ℂ) ^ s) (𝓝[≠] 1) (𝓝 (Real.pi : ℂ)) := by
    have hc : ContinuousAt (fun s : ℂ ↦ (Real.pi : ℂ) ^ s) 1 :=
      ((differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))) 1).continuousAt
    simpa [cpow_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hgam : Tendsto (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) (𝓝[≠] 1) (𝓝 1) := by
    have hc : Tendsto (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) (𝓝[≠] 1) (𝓝 (Complex.Gamma 1)⁻¹) :=
      (Complex.differentiable_one_div_Gamma.continuous.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa [Complex.Gamma_one] using hc
  have hprod : Tendsto (fun s : ℂ ↦
      (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * ((s - 1) * completedRectEpstein a s))
      (𝓝[≠] 1) (𝓝 ((Real.pi : ℂ) * 1 * 1)) := (hpi.mul hgam).mul hΛ
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℂ), s ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds one_ne_zero)
  filter_upwards [hne0] with s hs0
  rw [rectEpsteinZeta_eq_of_ne_zero a hs0]
  ring

/-- For $a > 0$, `rectEpsteinZeta a` has an exact simple pole at $s = 1$. -/
theorem meromorphicOrderAt_rectEpsteinZeta_one {a : ℝ} (ha : 0 < a) :
    meromorphicOrderAt (rectEpsteinZeta a) 1 = (-1 : ℤ) := by
  refine (meromorphic_rectEpsteinZeta ha 1).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    (ofReal_ne_zero.mpr Real.pi_ne_zero) ?_
  simpa [smul_eq_mul] using tendsto_sub_one_mul_rectEpsteinZeta ha

/-- For $a > 0$, `rectEpsteinZeta a` is not complex-differentiable at $s = 1$. -/
theorem not_differentiableAt_rectEpsteinZeta_one {a : ℝ} (ha : 0 < a) :
    ¬ DifferentiableAt ℂ (rectEpsteinZeta a) 1 := by
  intro hd
  have h0 : Tendsto (fun s : ℂ ↦ (s - 1) * rectEpsteinZeta a s) (𝓝[≠] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℂ ↦ (s - 1) * rectEpsteinZeta a s) 1 :=
      (continuousAt_id.sub continuousAt_const).mul hd.continuousAt
    simpa [sub_self, zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique (tendsto_sub_one_mul_rectEpsteinZeta ha) h0
  exact (ofReal_ne_zero.mpr Real.pi_ne_zero) heq

/-- Sharpness witness for the $s \neq 0$ totalization guard in
`rectEpsteinZeta_functional_equation`: at $s = 0$, $Z_a(0) = -1$ whereas
$\chi(0)\,Z_a(1) = 0$. -/
theorem rectEpsteinZeta_zero_ne_epsteinFuncEqFactor_mul {a : ℝ} (ha : 0 < a) :
    rectEpsteinZeta a 0 ≠ epsteinFuncEqFactor 0 * rectEpsteinZeta a (1 - 0) := by
  rw [rectEpsteinZeta_zero ha, epsteinFuncEqFactor_def, Complex.Gamma_zero, div_zero, mul_zero,
    zero_mul]
  norm_num

end MeromorphicStructure

/-! ### Real-axis reality, positivity, and termwise derivative on `(1, ∞)` -/

section RealAxis

/-- For $a > 0$ and real $\sigma > 1$, `rectEpsteinZeta a σ` is the coerced real lattice sum. -/
theorem rectEpsteinZeta_ofReal_eq_tsum {a σ : ℝ} (ha : 0 < a) (hσ : 1 < σ) :
    rectEpsteinZeta a (σ : ℂ) =
      ((∑' ξ : {ξ : ℤ × ℤ // ξ ≠ 0}, (rectQuadForm a ξ.1) ^ (-σ) : ℝ) : ℂ) := by
  rw [rectEpsteinZeta_eq_tsum ha (by simpa using hσ), Complex.ofReal_tsum]
  refine tsum_congr fun ξ ↦ ?_
  rw [← Complex.ofReal_neg, Complex.ofReal_cpow (rectQuadForm_nonneg a ξ.1)]

/-- Real-part lattice series representation of `rectEpsteinZeta a σ` for real $\sigma > 1$. -/
theorem rectEpsteinZeta_ofReal_re_eq_tsum {a σ : ℝ} (ha : 0 < a) (hσ : 1 < σ) :
    (rectEpsteinZeta a (σ : ℂ)).re =
      ∑' ξ : {ξ : ℤ × ℤ // ξ ≠ 0}, (rectQuadForm a ξ.1) ^ (-σ) := by
  rw [rectEpsteinZeta_ofReal_eq_tsum ha hσ, Complex.ofReal_re]

/-- For $a > 0$ and real $\sigma > 1$, `rectEpsteinZeta a σ` has zero imaginary part. -/
theorem rectEpsteinZeta_ofReal_im_zero {a σ : ℝ} (ha : 0 < a) (hσ : 1 < σ) :
    (rectEpsteinZeta a (σ : ℂ)).im = 0 := by
  rw [rectEpsteinZeta_ofReal_eq_tsum ha hσ, Complex.ofReal_im]

/-- For $a > 0$ and real $\sigma > 1$, `rectEpsteinZeta a σ` has strictly positive real part. -/
theorem rectEpsteinZeta_re_pos {a σ : ℝ} (ha : 0 < a) (hσ : 1 < σ) :
    0 < (rectEpsteinZeta a (σ : ℂ)).re := by
  rw [rectEpsteinZeta_ofReal_re_eq_tsum ha hσ]
  have h10 : ((1 : ℤ), (0 : ℤ)) ≠ 0 := by decide
  exact (summable_rectEpsteinZeta_real ha hσ).tsum_pos
    (fun ξ ↦ (Real.rpow_pos_of_pos (rectQuadForm_pos ha ξ.2) _).le)
    ⟨(1, 0), h10⟩ (Real.rpow_pos_of_pos (rectQuadForm_pos ha h10) _)

private lemma abs_log_le_const_mul_rpow {c δ q : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hq : c ≤ q) :
    |Real.log q| ≤ max δ⁻¹ (|Real.log c| * c ^ (-δ)) * q ^ δ := by
  have hq_pos : 0 < q := lt_of_lt_of_le hc hq
  by_cases h1 : 1 ≤ q
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hlog : Real.log (q ^ δ) ≤ q ^ δ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_rpow hq_pos] at hlog
    have hle : Real.log q ≤ δ⁻¹ * q ^ δ := by
      rw [inv_mul_eq_div, le_div_iff₀' hδ]
      linarith
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at h1
    rw [abs_of_neg (Real.log_neg hq_pos h1)]
    have hlog_le : -Real.log q ≤ -Real.log c := neg_le_neg (Real.log_le_log hc hq)
    have hlog_abs : -Real.log q ≤ |Real.log c| := hlog_le.trans (neg_le_abs _)
    have hc_pow : (1 : ℝ) ≤ c ^ (-δ) * q ^ δ := by
      have hcd : c ^ δ ≤ q ^ δ := Real.rpow_le_rpow hc.le hq hδ.le
      calc
        (1 : ℝ) = c ^ (-δ) * c ^ δ := by
          rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
        _ ≤ c ^ (-δ) * q ^ δ := by gcongr
    have hle : -Real.log q ≤ (|Real.log c| * c ^ (-δ)) * q ^ δ := by
      calc
        -Real.log q ≤ |Real.log c| := hlog_abs
        _ = |Real.log c| * 1 := (mul_one _).symm
        _ ≤ |Real.log c| * (c ^ (-δ) * q ^ δ) := by gcongr
        _ = (|Real.log c| * c ^ (-δ)) * q ^ δ := by ring
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- For $a > 0$ and real $\sigma > 1$, the termwise-differentiated series
$\sum_{\xi \neq 0} \log(Q_a(\xi))\,Q_a(\xi)^{-\sigma}$ is summable. -/
theorem summable_log_mul_rectQuadForm_rpow {a σ : ℝ} (ha : 0 < a) (hσ : 1 < σ) :
    Summable fun ξ : {ξ : ℤ × ℤ // ξ ≠ 0} ↦
      Real.log (rectQuadForm a ξ.1) * (rectQuadForm a ξ.1) ^ (-σ) := by
  let c : ℝ := min (a ^ 2) (a⁻¹ ^ 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let δ : ℝ := (σ - 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hσ' : 1 < σ - δ := by simp only [δ]; linarith
  let C : ℝ := max δ⁻¹ (|Real.log c| * c ^ (-δ))
  refine ((summable_rectEpsteinZeta_real ha hσ').mul_left C).of_norm_bounded fun ξ ↦ ?_
  have hq_pos : 0 < rectQuadForm a ξ.1 := rectQuadForm_pos ha ξ.2
  have hq_ge : c ≤ rectQuadForm a ξ.1 := min_sq_inv_sq_le_rectQuadForm a ξ.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
  calc
    |Real.log (rectQuadForm a ξ.1)| * (rectQuadForm a ξ.1) ^ (-σ) ≤
        (C * (rectQuadForm a ξ.1) ^ δ) * (rectQuadForm a ξ.1) ^ (-σ) := by
      gcongr
      exact abs_log_le_const_mul_rpow hc hδ hq_ge
    _ = C * ((rectQuadForm a ξ.1) ^ δ * (rectQuadForm a ξ.1) ^ (-σ)) := by ring
    _ = C * (rectQuadForm a ξ.1) ^ (-(σ - δ)) := by
      rw [← Real.rpow_add hq_pos]
      congr 2
      ring

/-- Termwise real-axis derivative of `fun x : ℝ ↦ (rectEpsteinZeta a x).re` on $(1, \infty)$. -/
theorem hasDerivAt_rectEpsteinZeta_ofReal {a σ : ℝ} (ha : 0 < a) (hσ : 1 < σ) :
    HasDerivAt (fun x : ℝ ↦ (rectEpsteinZeta a x).re)
      (-(∑' ξ : {ξ : ℤ × ℤ // ξ ≠ 0},
        Real.log (rectQuadForm a ξ.1) * (rectQuadForm a ξ.1) ^ (-σ))) σ := by
  let σ₁ : ℝ := (1 + σ) / 2
  let σ₂ : ℝ := σ + 1
  have h1σ₁ : 1 < σ₁ := by simp only [σ₁]; linarith
  have hσ₁σ : σ₁ < σ := by simp only [σ₁]; linarith
  have hσσ₂ : σ < σ₂ := by simp only [σ₂]; linarith
  let c : ℝ := min (a ^ 2) (a⁻¹ ^ 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let δ : ℝ := (σ₁ - 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hσ₁' : 1 < σ₁ - δ := by simp only [δ]; linarith
  let C : ℝ := max δ⁻¹ (|Real.log c| * c ^ (-δ))
  let M : ℝ := max 1 (c ^ (σ₁ - σ₂))
  have hC_nonneg : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  let u : {ξ : ℤ × ℤ // ξ ≠ 0} → ℝ :=
    fun ξ ↦ (C * M) * (rectQuadForm a ξ.1) ^ (-(σ₁ - δ))
  have hu : Summable u := (summable_rectEpsteinZeta_real ha hσ₁').mul_left (C * M)
  have hg : ∀ (ξ : {ξ : ℤ × ℤ // ξ ≠ 0}) (y : ℝ), y ∈ Ioo σ₁ σ₂ →
      HasDerivAt (fun x : ℝ ↦ (rectQuadForm a ξ.1) ^ (-x))
        (-(Real.log (rectQuadForm a ξ.1) * (rectQuadForm a ξ.1) ^ (-y))) y := by
    intro ξ y _
    have hq : 0 < rectQuadForm a ξ.1 := rectQuadForm_pos ha ξ.2
    have hd : HasDerivAt (fun x : ℝ ↦ (rectQuadForm a ξ.1) ^ (-x))
        (Real.log (rectQuadForm a ξ.1) * (-1) * (rectQuadForm a ξ.1) ^ (-y)) y :=
      (hasDerivAt_neg y).const_rpow hq
    convert hd using 1
    ring
  have hg' : ∀ (ξ : {ξ : ℤ × ℤ // ξ ≠ 0}) (y : ℝ), y ∈ Ioo σ₁ σ₂ →
      ‖-(Real.log (rectQuadForm a ξ.1) * (rectQuadForm a ξ.1) ^ (-y))‖ ≤ u ξ := by
    intro ξ y hy
    have hq_pos : 0 < rectQuadForm a ξ.1 := rectQuadForm_pos ha ξ.2
    have hq_ge : c ≤ rectQuadForm a ξ.1 := min_sq_inv_sq_le_rectQuadForm a ξ.2
    have hpow_y : (rectQuadForm a ξ.1) ^ (-y) ≤ M * (rectQuadForm a ξ.1) ^ (-σ₁) := by
      by_cases hq1 : 1 ≤ rectQuadForm a ξ.1
      · have hle : (rectQuadForm a ξ.1) ^ (-y) ≤ (rectQuadForm a ξ.1) ^ (-σ₁) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by linarith [hy.1])
        calc
          (rectQuadForm a ξ.1) ^ (-y) ≤ 1 * (rectQuadForm a ξ.1) ^ (-σ₁) := by
            simpa using hle
          _ ≤ M * (rectQuadForm a ξ.1) ^ (-σ₁) := by
            gcongr
            exact le_max_left _ _
      · push Not at hq1
        have hc1 : c ≤ 1 := hq_ge.trans hq1.le
        have hstep1 : (rectQuadForm a ξ.1) ^ (σ₁ - y) ≤ c ^ (σ₁ - y) :=
          Real.rpow_le_rpow_of_nonpos hc hq_ge (by linarith [hy.1])
        have hstep2 : c ^ (σ₁ - y) ≤ c ^ (σ₁ - σ₂) :=
          Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith [hy.2])
        calc
          (rectQuadForm a ξ.1) ^ (-y) =
              (rectQuadForm a ξ.1) ^ (σ₁ - y) * (rectQuadForm a ξ.1) ^ (-σ₁) := by
            rw [← Real.rpow_add hq_pos]
            congr 1
            ring
          _ ≤ c ^ (σ₁ - σ₂) * (rectQuadForm a ξ.1) ^ (-σ₁) := by
            gcongr
            exact hstep1.trans hstep2
          _ ≤ M * (rectQuadForm a ξ.1) ^ (-σ₁) := by
            gcongr
            exact le_max_right _ _
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
    calc
      |Real.log (rectQuadForm a ξ.1)| * (rectQuadForm a ξ.1) ^ (-y) ≤
          (C * (rectQuadForm a ξ.1) ^ δ) * (M * (rectQuadForm a ξ.1) ^ (-σ₁)) := by
        exact mul_le_mul (abs_log_le_const_mul_rpow hc hδ hq_ge) hpow_y (by positivity)
          (mul_nonneg hC_nonneg (by positivity))
      _ = (C * M) * ((rectQuadForm a ξ.1) ^ δ * (rectQuadForm a ξ.1) ^ (-σ₁)) := by ring
      _ = u ξ := by
        simp only [u]
        rw [← Real.rpow_add hq_pos]
        congr 3
        ring
  have hderiv_tsum :
      HasDerivAt (fun x : ℝ ↦ ∑' ξ : {ξ : ℤ × ℤ // ξ ≠ 0}, (rectQuadForm a ξ.1) ^ (-x))
        (∑' ξ : {ξ : ℤ × ℤ // ξ ≠ 0},
          -(Real.log (rectQuadForm a ξ.1) * (rectQuadForm a ξ.1) ^ (-σ))) σ :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
      ⟨hσ₁σ, hσσ₂⟩ (summable_rectEpsteinZeta_real ha hσ) ⟨hσ₁σ, hσσ₂⟩
  rw [tsum_neg] at hderiv_tsum
  refine hderiv_tsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hσ₁σ, hσσ₂⟩] with x hx
  exact rectEpsteinZeta_ofReal_re_eq_tsum ha (h1σ₁.trans hx.1)

end RealAxis

/-! ### Concrete special values and negative-axis witnesses -/

section ConcreteWitnesses

/-- Exact evaluation of `epsteinFuncEqFactor` at $s = 5/2$:
$\chi(5/2) = \frac{16}{9}\pi^4$. -/
theorem epsteinFuncEqFactor_five_halves :
    epsteinFuncEqFactor (5 / 2 : ℂ) = (((16 / 9 : ℝ) * Real.pi ^ 4 : ℝ) : ℂ) := by
  have hsqrt_ne : (Real.pi : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hG_half : Complex.Gamma (1 / 2 : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) :=
    Complex.Gamma_one_half_eq
  have hG_three_halves : Complex.Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    have h := Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
    rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, hG_half] at h
    exact h
  have hG_five_halves : Complex.Gamma (5 / 2 : ℂ) = (3 / 4 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    have h := Complex.Gamma_add_one (3 / 2 : ℂ) (by norm_num)
    rw [show (3 / 2 : ℂ) + 1 = 5 / 2 by norm_num, hG_three_halves] at h
    rw [h]
    ring
  have hG_neg_half : Complex.Gamma (-1 / 2 : ℂ) = (-2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    have h := Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, hG_half] at h
    linear_combination 2 * h
  have hG_neg_three_halves :
      Complex.Gamma (-3 / 2 : ℂ) = (4 / 3 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    have h := Complex.Gamma_add_one (-3 / 2 : ℂ) (by norm_num)
    rw [show (-3 / 2 : ℂ) + 1 = -1 / 2 by norm_num, hG_neg_half] at h
    linear_combination (2 / 3 : ℂ) * h
  rw [epsteinFuncEqFactor_def]
  have hsub : (1 : ℂ) - 5 / 2 = -3 / 2 := by norm_num
  have hexp : (2 : ℂ) * (5 / 2 : ℂ) - 1 = (4 : ℕ) := by norm_num
  rw [hsub, hexp, cpow_natCast, hG_neg_three_halves, hG_five_halves]
  push_cast
  field_simp [hsqrt_ne]
  ring

/-- The functional-equation factor at $s = 5/2$ exceeds $1$. -/
theorem one_lt_re_epsteinFuncEqFactor_five_halves :
    1 < (epsteinFuncEqFactor (5 / 2 : ℂ)).re := by
  rw [epsteinFuncEqFactor_five_halves, Complex.ofReal_re]
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hpi4 : (1 : ℝ) < Real.pi ^ 4 := one_lt_pow₀ hpi (by norm_num)
  nlinarith

private lemma epsteinFuncEqFactor_neg_three_halves :
    epsteinFuncEqFactor (-3 / 2 : ℂ) = ((((16 / 9 : ℝ) * Real.pi ^ 4)⁻¹ : ℝ) : ℂ) := by
  have hs : ∀ n : ℕ, (5 / 2 : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have hre := congr_arg Complex.re h
    simp only [div_ofNat_re, re_ofNat, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1s : ∀ n : ℕ, (1 : ℂ) - 5 / 2 ≠ -(n : ℂ) := by
    intro n h
    have hre := congr_arg Complex.re h
    simp only [sub_re, one_re, div_ofNat_re, re_ofNat, neg_re, natCast_re] at hre
    have h2 : (2 : ℝ) * (n : ℝ) = 3 := by linarith
    have hn : 2 * n = 3 := by exact_mod_cast h2
    omega
  have hmul := epsteinFuncEqFactor_mul_one_sub hs h1s
  rw [show (1 : ℂ) - 5 / 2 = -3 / 2 by norm_num, epsteinFuncEqFactor_five_halves] at hmul
  have hne : (((16 / 9 : ℝ) * Real.pi ^ 4 : ℝ) : ℂ) ≠ 0 := by
    exact ofReal_ne_zero.mpr (by positivity)
  rw [ofReal_inv]
  exact eq_inv_of_mul_eq_one_right hmul

/-- For $a > 0$, `rectEpsteinZeta a (-3 / 2)` is real-valued ($\mathrm{Im} = 0$). -/
theorem rectEpsteinZeta_neg_three_halves_im_zero {a : ℝ} (ha : 0 < a) :
    (rectEpsteinZeta a (-3 / 2 : ℝ)).im = 0 := by
  have hfe : rectEpsteinZeta a (-3 / 2 : ℂ) =
      epsteinFuncEqFactor (-3 / 2 : ℂ) * rectEpsteinZeta a (5 / 2 : ℂ) := by
    have h := rectEpsteinZeta_functional_equation ha (s := (-3 / 2 : ℂ)) (by norm_num) (by
      intro n hn
      have hre := congr_arg Complex.re hn
      simp only [sub_re, one_re, div_ofNat_re, neg_re, re_ofNat, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa only [show (1 : ℂ) - (-3 / 2 : ℂ) = (5 / 2 : ℂ) by norm_num] using h
  have hcast1 : ((-3 / 2 : ℝ) : ℂ) = (-3 / 2 : ℂ) := by push_cast; rfl
  have hcast2 : ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) := by push_cast; rfl
  rw [hcast1, hfe, epsteinFuncEqFactor_neg_three_halves, ← hcast2, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    rectEpsteinZeta_ofReal_im_zero ha (by norm_num), mul_zero]

/-- For $a > 0$, `rectEpsteinZeta a (-3 / 2)` has strictly positive real part (exhibiting a sign
change relative to $Z_a(0) = -1$). -/
theorem rectEpsteinZeta_neg_three_halves_pos {a : ℝ} (ha : 0 < a) :
    0 < (rectEpsteinZeta a (-3 / 2 : ℝ)).re := by
  have hfe : rectEpsteinZeta a (-3 / 2 : ℂ) =
      epsteinFuncEqFactor (-3 / 2 : ℂ) * rectEpsteinZeta a (5 / 2 : ℂ) := by
    have h := rectEpsteinZeta_functional_equation ha (s := (-3 / 2 : ℂ)) (by norm_num) (by
      intro n hn
      have hre := congr_arg Complex.re hn
      simp only [sub_re, one_re, div_ofNat_re, neg_re, re_ofNat, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa only [show (1 : ℂ) - (-3 / 2 : ℂ) = (5 / 2 : ℂ) by norm_num] using h
  have hcast1 : ((-3 / 2 : ℝ) : ℂ) = (-3 / 2 : ℂ) := by push_cast; rfl
  have hcast2 : ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) := by push_cast; rfl
  rw [hcast1, hfe, epsteinFuncEqFactor_neg_three_halves, ← hcast2, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (by positivity) (rectEpsteinZeta_re_pos ha (by norm_num))

end ConcreteWitnesses

end EpsteinZeta
