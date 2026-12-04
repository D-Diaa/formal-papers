module

public import PaperLib.Analysis.Polynomial.Norm

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Shifted-Circle Polynomial Supremum Norms, Quotient Bounds, and Multiplicity Estimates

This module develops reusable complex and polynomial analysis on shifted circles
$\partial B(z_0; r) = \mathrm{Metric.sphere}\, z_0\, r \subset \mathbb{C}$, with particular
attention to the internally tangent circle $\partial B(p; 1 - p)$ ($0 < p < 1$) passing through
$1$:
1. The shifted-circle supremum norm `Polynomial.shiftedCircleSupNorm`, its affine composition
   bridge `(p.comp (C z₀ + C (r : ℂ) * X)).circleSupNorm = p.shiftedCircleSupNorm z₀ r` for
   $r \ge 0$, compact attainment, seminorm and submultiplicativity laws, and closed-disk maximum
   modulus principle.
2. Telescoping identities, degree-drop vanishing, binomial coefficient bounds, the
   Borwein--Erdélyi--Kós $\ell^1$ inequality $\|g\|_1 \le (n + 1)(e n / k)^k M$, and the iterated
   degree-power $\ell^1$ inequality $\|g\|_1 \le n^{k + 1} M$ for $(X - 1)^k$ quotients.
3. Exact differentiation and angular derivative bounds for
   $t \mapsto \mathrm{Re}\,f(z_0 + q e^{i t})$ along shifted circles.
4. The concave quadratic cosine bound $|\cos x| \le 1 - (2x / \pi)^2$ on $[-\pi / 2, \pi / 2]$
   (`Real.abs_cos_le_one_sub_sq_div_pi_sq`).

## Main declarations

- `Polynomial.shiftedCircleSupNorm`, `Polynomial.shiftedCircleSupNorm_def`,
  `Polynomial.circleSupNorm_comp_C_add_C_mul_X`, `Polynomial.shiftedCircleSupNorm_eq_sSup_exp`,
  `Polynomial.exists_mem_sphere_norm_eval_eq_shiftedCircleSupNorm`,
  `Polynomial.norm_eval_le_shiftedCircleSupNorm`, `Polynomial.shiftedCircleSupNorm_le_iff`,
  `Polynomial.shiftedCircleSupNorm_le_of_forall_le`, `Polynomial.shiftedCircleSupNorm_zero`,
  `Polynomial.shiftedCircleSupNorm_neg`, `Polynomial.shiftedCircleSupNorm_C`,
  `Polynomial.shiftedCircleSupNorm_zero_one`, `Polynomial.shiftedCircleSupNorm_nonneg`,
  `Polynomial.sSup_norm_eval_closedBall_eq_shiftedCircleSupNorm`.
- `Polynomial.coeff_eq_neg_sum_range_of_eq_X_sub_one_mul`,
  `Polynomial.coeff_eq_sum_Ico_of_eq_X_sub_one_mul`,
  `Polynomial.norm_coeff_le_mul_min_of_eq_X_sub_one_mul`,
  `Polynomial.l1Norm_le_half_mul_of_eq_X_sub_one_mul`,
  `Polynomial.l1Norm_le_sq_mul_of_eq_X_sub_one_mul`,
  `Polynomial.norm_coeff_le_choose_mul_of_eq_X_sub_one_pow_mul`,
  `Polynomial.l1Norm_le_choose_mul_of_eq_X_sub_one_pow_mul`,
  `Polynomial.l1Norm_le_borwein_erdelyi_of_eq_X_sub_one_pow_mul`,
  `Polynomial.l1Norm_le_borwein_erdelyi_of_norm_coeff_le_one`,
  `Polynomial.l1Norm_le_pow_succ_mul_of_eq_X_sub_one_pow_mul`.
- `Polynomial.hasDerivAt_re_eval_add_mul_exp`, `Polynomial.abs_deriv_re_eval_add_mul_exp_le`,
  `Polynomial.abs_deriv_re_eval_add_mul_exp_le_sum_support`,
  `Polynomial.abs_deriv_re_eval_add_mul_exp_le_mul_l1Norm`.
- `Real.abs_cos_le_one_sub_sq_div_pi_sq`.
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real

/-! ### Shifted-Circle Supremum Norm and Affine Composition Bridge -/

namespace Polynomial

section ShiftedCircleSupNorm

/-- The supremum norm $\sup_{|w - z_0| = r} |p(w)|$ of a complex polynomial $p \in \mathbb{C}[X]$
over the shifted circle $\partial B(z_0; r) = \mathrm{Metric.sphere}\, z_0\, r$. -/
def shiftedCircleSupNorm (p : ℂ[X]) (z₀ : ℂ) (r : ℝ) : ℝ :=
  sSup ((fun w : ℂ ↦ ‖p.eval w‖) '' Metric.sphere z₀ r)

/-- Unfolding equation for `Polynomial.shiftedCircleSupNorm`. -/
theorem shiftedCircleSupNorm_def (p : ℂ[X]) (z₀ : ℂ) (r : ℝ) :
    p.shiftedCircleSupNorm z₀ r = sSup ((fun w : ℂ ↦ ‖p.eval w‖) '' Metric.sphere z₀ r) := rfl

private lemma sphere_nonempty_of_nonneg (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (Metric.sphere z₀ r).Nonempty :=
  ⟨z₀ + (r : ℂ), by simp [Complex.norm_real, abs_of_nonneg hr]⟩

/-- At center `0` and radius `1`, `Polynomial.shiftedCircleSupNorm` equals
`Polynomial.circleSupNorm`. -/
@[simp, grind =]
theorem shiftedCircleSupNorm_zero_one (p : ℂ[X]) :
    p.shiftedCircleSupNorm 0 1 = p.circleSupNorm := by
  rw [shiftedCircleSupNorm_def, circleSupNorm_def]

/-- The shifted-circle supremum norm of the zero polynomial is zero. -/
@[simp, grind =]
theorem shiftedCircleSupNorm_zero (z₀ : ℂ) (r : ℝ) :
    (0 : ℂ[X]).shiftedCircleSupNorm z₀ r = 0 := by
  rw [shiftedCircleSupNorm_def]
  rcases lt_or_ge r 0 with hr | hr
  · simp [Metric.sphere_eq_empty_of_neg hr]
  · have hne := sphere_nonempty_of_nonneg z₀ hr
    have himg : ((fun _ : ℂ ↦ (0 : ℝ)) '' Metric.sphere z₀ r) = {0} :=
      Set.Nonempty.image_const hne 0
    simpa [eval_zero, norm_zero] using congrArg sSup himg

/-- Negating a polynomial preserves its shifted-circle supremum norm. -/
@[simp, grind =]
theorem shiftedCircleSupNorm_neg (p : ℂ[X]) (z₀ : ℂ) (r : ℝ) :
    (-p).shiftedCircleSupNorm z₀ r = p.shiftedCircleSupNorm z₀ r := by
  simp [shiftedCircleSupNorm_def]

/-- The shifted-circle supremum norm is nonnegative for all centers and radii. -/
theorem shiftedCircleSupNorm_nonneg (p : ℂ[X]) (z₀ : ℂ) (r : ℝ) :
    0 ≤ p.shiftedCircleSupNorm z₀ r := by
  rw [shiftedCircleSupNorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨w, _, rfl⟩
  exact norm_nonneg _

/-- **Affine composition bridge**: for $r \ge 0$, the unit-circle supremum norm of
$p(z_0 + r X)$ equals the shifted-circle supremum norm of $p$ on $\partial B(z_0; r)$. -/
theorem circleSupNorm_comp_C_add_C_mul_X (p : ℂ[X]) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (p.comp (C z₀ + C (r : ℂ) * X)).circleSupNorm = p.shiftedCircleSupNorm z₀ r := by
  rw [circleSupNorm_def, shiftedCircleSupNorm_def]
  apply congrArg sSup
  ext y
  simp only [Set.mem_image, Metric.mem_sphere, dist_eq_norm, sub_zero,
    eval_comp, eval_add, eval_C, eval_mul, eval_X]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨z₀ + (r : ℂ) * u, ?_, rfl⟩
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, hu, mul_one]
  · rintro ⟨w, hw, rfl⟩
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hw0 : w = z₀ := sub_eq_zero.mp (norm_eq_zero.mp hw)
      exact ⟨1, norm_one, by simp [hw0]⟩
    · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      refine ⟨(w - z₀) / (r : ℂ), ?_, ?_⟩
      · rw [norm_div, hw, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
      · rw [mul_div_cancel₀ _ hr0, add_sub_cancel]

/-- Real-angle parametrization of `Polynomial.shiftedCircleSupNorm` for $r \ge 0$:
$\|p\|_{\partial B(z_0; r)} = \sup_{\theta \in \mathbb{R}} |p(z_0 + r e^{i\theta})|$. -/
theorem shiftedCircleSupNorm_eq_sSup_exp (p : ℂ[X]) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    p.shiftedCircleSupNorm z₀ r =
      sSup (Set.range fun θ : ℝ ↦ ‖p.eval (z₀ + (r : ℂ) * Complex.exp (θ * Complex.I))‖) := by
  rw [← circleSupNorm_comp_C_add_C_mul_X p z₀ hr, circleSupNorm_eq_sSup_exp]
  simp

/-- On the compact circle `Metric.sphere z₀ r` ($r \ge 0$), `|p(w)|` attains
`p.shiftedCircleSupNorm z₀ r` as its greatest element. -/
theorem isGreatest_shiftedCircleSupNorm (p : ℂ[X]) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest ((fun w : ℂ ↦ ‖p.eval w‖) '' Metric.sphere z₀ r)
      (p.shiftedCircleSupNorm z₀ r) := by
  have hcomp : IsCompact ((fun w : ℂ ↦ ‖p.eval w‖) '' Metric.sphere z₀ r) :=
    (isCompact_sphere z₀ r).image p.continuous.norm
  exact ⟨hcomp.sSup_mem ((sphere_nonempty_of_nonneg z₀ hr).image _),
    fun _ hy ↦ le_csSup hcomp.bddAbove hy⟩

/-- Every complex polynomial attains `p.shiftedCircleSupNorm z₀ r` on `Metric.sphere z₀ r` when
$r \ge 0$. -/
theorem exists_mem_sphere_norm_eval_eq_shiftedCircleSupNorm (p : ℂ[X]) (z₀ : ℂ) {r : ℝ}
    (hr : 0 ≤ r) :
    ∃ w ∈ Metric.sphere z₀ r, ‖p.eval w‖ = p.shiftedCircleSupNorm z₀ r :=
  (p.isGreatest_shiftedCircleSupNorm z₀ hr).1

/-- Pointwise upper bound on `Metric.sphere z₀ r` by `p.shiftedCircleSupNorm z₀ r`. -/
theorem norm_eval_le_shiftedCircleSupNorm {p : ℂ[X]} {z₀ w : ℂ} {r : ℝ}
    (hw : w ∈ Metric.sphere z₀ r) :
    ‖p.eval w‖ ≤ p.shiftedCircleSupNorm z₀ r := by
  have hr : 0 ≤ r := by
    rw [← Metric.mem_sphere.mp hw]
    exact dist_nonneg
  exact (p.isGreatest_shiftedCircleSupNorm z₀ hr).2 ⟨w, hw, rfl⟩

/-- Pointwise bound along the angular parametrization $z_0 + r e^{i\theta}$ for $r \ge 0$. -/
theorem norm_eval_add_mul_exp_le_shiftedCircleSupNorm (p : ℂ[X]) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (θ : ℝ) :
    ‖p.eval (z₀ + (r : ℂ) * Complex.exp (θ * Complex.I))‖ ≤ p.shiftedCircleSupNorm z₀ r := by
  refine norm_eval_le_shiftedCircleSupNorm ?_
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Order characterization of `Polynomial.shiftedCircleSupNorm` when $r \ge 0$:
`p.shiftedCircleSupNorm z₀ r ≤ B` if and only if `‖p.eval w‖ ≤ B` for all
`w ∈ Metric.sphere z₀ r`. -/
theorem shiftedCircleSupNorm_le_iff {p : ℂ[X]} {z₀ : ℂ} {r B : ℝ} (hr : 0 ≤ r) :
    p.shiftedCircleSupNorm z₀ r ≤ B ↔ ∀ w ∈ Metric.sphere z₀ r, ‖p.eval w‖ ≤ B := by
  refine ⟨fun h w hw ↦ (norm_eval_le_shiftedCircleSupNorm hw).trans h, fun h ↦ ?_⟩
  rw [shiftedCircleSupNorm_def]
  refine csSup_le ((sphere_nonempty_of_nonneg z₀ hr).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

/-- Upper bound criterion for `Polynomial.shiftedCircleSupNorm` when $r \ge 0$. -/
theorem shiftedCircleSupNorm_le_of_forall_le {p : ℂ[X]} {z₀ : ℂ} {r B : ℝ} (hr : 0 ≤ r)
    (h : ∀ w ∈ Metric.sphere z₀ r, ‖p.eval w‖ ≤ B) :
    p.shiftedCircleSupNorm z₀ r ≤ B :=
  (shiftedCircleSupNorm_le_iff hr).mpr h

/-- For $r \ge 0$, the shifted-circle supremum norm of a constant polynomial equals the modulus of
that constant. -/
@[simp, grind =]
theorem shiftedCircleSupNorm_C (c z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (C c).shiftedCircleSupNorm z₀ r = ‖c‖ := by
  rw [← circleSupNorm_comp_C_add_C_mul_X (C c) z₀ hr, C_comp, circleSupNorm_C]

/-- For $r \ge 0$, the constant polynomial $1$ has shifted-circle supremum norm $1$. -/
@[simp, grind =]
theorem shiftedCircleSupNorm_one (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (1 : ℂ[X]).shiftedCircleSupNorm z₀ r = 1 := by
  rw [← C_1, shiftedCircleSupNorm_C 1 z₀ hr, norm_one]

/-- Scalar homogeneity of `Polynomial.shiftedCircleSupNorm` for $r \ge 0$. -/
theorem shiftedCircleSupNorm_smul {K : Type*} [NormedField K] [NormedAlgebra K ℂ]
    (c : K) (p : ℂ[X]) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (c • p).shiftedCircleSupNorm z₀ r = ‖c‖ * p.shiftedCircleSupNorm z₀ r := by
  rw [← circleSupNorm_comp_C_add_C_mul_X (c • p) z₀ hr, smul_comp, circleSupNorm_smul,
    circleSupNorm_comp_C_add_C_mul_X p z₀ hr]

/-- Left multiplication by `C c` scales `shiftedCircleSupNorm` by `‖c‖` when $r \ge 0$. -/
@[simp, grind =]
theorem shiftedCircleSupNorm_C_mul (c : ℂ) (p : ℂ[X]) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (C c * p).shiftedCircleSupNorm z₀ r = ‖c‖ * p.shiftedCircleSupNorm z₀ r := by
  rw [← smul_eq_C_mul, shiftedCircleSupNorm_smul c p z₀ hr]

/-- Triangle inequality for `Polynomial.shiftedCircleSupNorm` when $r \ge 0$. -/
theorem shiftedCircleSupNorm_add_le (p q : ℂ[X]) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (p + q).shiftedCircleSupNorm z₀ r ≤
      p.shiftedCircleSupNorm z₀ r + q.shiftedCircleSupNorm z₀ r := by
  rw [← circleSupNorm_comp_C_add_C_mul_X (p + q) z₀ hr, add_comp,
    ← circleSupNorm_comp_C_add_C_mul_X p z₀ hr, ← circleSupNorm_comp_C_add_C_mul_X q z₀ hr]
  exact circleSupNorm_add_le _ _

/-- Difference triangle inequality for `Polynomial.shiftedCircleSupNorm` when $r \ge 0$. -/
theorem shiftedCircleSupNorm_sub_le (p q : ℂ[X]) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (p - q).shiftedCircleSupNorm z₀ r ≤
      p.shiftedCircleSupNorm z₀ r + q.shiftedCircleSupNorm z₀ r := by
  simpa only [sub_eq_add_neg, shiftedCircleSupNorm_neg] using
    shiftedCircleSupNorm_add_le p (-q) z₀ hr

/-- Submultiplicativity of `Polynomial.shiftedCircleSupNorm` when $r \ge 0$. -/
theorem shiftedCircleSupNorm_mul_le (p q : ℂ[X]) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (p * q).shiftedCircleSupNorm z₀ r ≤
      p.shiftedCircleSupNorm z₀ r * q.shiftedCircleSupNorm z₀ r := by
  rw [← circleSupNorm_comp_C_add_C_mul_X (p * q) z₀ hr, mul_comp,
    ← circleSupNorm_comp_C_add_C_mul_X p z₀ hr, ← circleSupNorm_comp_C_add_C_mul_X q z₀ hr]
  exact circleSupNorm_mul_le _ _

/-- Power submultiplicativity of `Polynomial.shiftedCircleSupNorm` when $r \ge 0$. -/
theorem shiftedCircleSupNorm_pow_le (p : ℂ[X]) (n : ℕ) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (p ^ n).shiftedCircleSupNorm z₀ r ≤ p.shiftedCircleSupNorm z₀ r ^ n := by
  rw [← circleSupNorm_comp_C_add_C_mul_X (p ^ n) z₀ hr, pow_comp,
    ← circleSupNorm_comp_C_add_C_mul_X p z₀ hr]
  exact circleSupNorm_pow_le _ n

/-- **Maximum modulus principle on a closed disk**: if $w \in \overline{B}(z_0; r)$, then
$|p(w)| \le \|p\|_{\partial B(z_0; r)}$. -/
theorem norm_eval_le_shiftedCircleSupNorm_of_mem_closedBall {p : ℂ[X]} {z₀ w : ℂ} {r : ℝ}
    (hw : w ∈ Metric.closedBall z₀ r) :
    ‖p.eval w‖ ≤ p.shiftedCircleSupNorm z₀ r := by
  have hr : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.mp hw)
  rw [← circleSupNorm_comp_C_add_C_mul_X p z₀ hr]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hw0 : w = z₀ := dist_eq_zero.mp (le_antisymm (Metric.mem_closedBall.mp hw) dist_nonneg)
    subst hw0
    simp
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    let u : ℂ := (w - z₀) / (r : ℂ)
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_le_one hr_pos]
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hev : (p.comp (C z₀ + C (r : ℂ) * X)).eval u = p.eval w := by
      simp [u, mul_div_cancel₀ _ hr0]
    rw [← hev]
    exact norm_eval_le_circleSupNorm_of_norm_le_one hu

/-- For $r \ge 0$, the supremum of `|p(w)|` over `Metric.closedBall z₀ r` equals
`p.shiftedCircleSupNorm z₀ r`. -/
theorem sSup_norm_eval_closedBall_eq_shiftedCircleSupNorm (p : ℂ[X]) (z₀ : ℂ) {r : ℝ}
    (hr : 0 ≤ r) :
    sSup ((fun w : ℂ ↦ ‖p.eval w‖) '' Metric.closedBall z₀ r) =
      p.shiftedCircleSupNorm z₀ r := by
  refine le_antisymm (csSup_le ((Metric.nonempty_closedBall.mpr hr).image _) ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact norm_eval_le_shiftedCircleSupNorm_of_mem_closedBall hw
  · rw [shiftedCircleSupNorm_def]
    exact csSup_le_csSup ((isCompact_closedBall z₀ r).image p.continuous.norm).bddAbove
      ((sphere_nonempty_of_nonneg z₀ hr).image _) (Set.image_mono Metric.sphere_subset_closedBall)

/-- For strictly positive radius $r > 0$, `p.shiftedCircleSupNorm z₀ r = 0` if and only if
`p = 0`. -/
theorem shiftedCircleSupNorm_eq_zero_iff {p : ℂ[X]} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) :
    p.shiftedCircleSupNorm z₀ r = 0 ↔ p = 0 := by
  rw [← circleSupNorm_comp_C_add_C_mul_X p z₀ hr.le, circleSupNorm_eq_zero_iff]
  refine ⟨fun hcomp ↦ ?_, fun hp ↦ by simp [hp]⟩
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have heval : ∀ z : ℂ, p.eval z = 0 := fun z ↦ by
    have hz := congrArg (eval ((z - z₀) / (r : ℂ))) hcomp
    simpa [mul_div_cancel₀ _ hr0] using hz
  exact Polynomial.funext fun z ↦ by simpa using heval z

end ShiftedCircleSupNorm

/-! ### Telescoping and Borwein--Erdélyi--Kós Quotient Coefficient Bounds -/

section QuotientBounds

section Ring

variable {R : Type*} [Ring R]

/-- Lower telescoping formula: if $f = (X - 1) g$ in $R[X]$, then
$g_j = -\sum_{i = 0}^j f_i$ for every $j \in \mathbb{N}$. -/
theorem coeff_eq_neg_sum_range_of_eq_X_sub_one_mul {f g : R[X]} (hfg : f = (X - 1) * g)
    (j : ℕ) :
    g.coeff j = -∑ i ∈ Finset.range (j + 1), f.coeff i := by
  have hexp : f = X * g - g := by rw [hfg, sub_mul, one_mul]
  induction j with
  | zero =>
    have h0 := congrArg (fun p : R[X] ↦ p.coeff 0) hexp
    simp only [coeff_sub, coeff_X_mul_zero, zero_sub] at h0
    simp [h0]
  | succ j ih =>
    have hj := congrArg (fun p : R[X] ↦ p.coeff (j + 1)) hexp
    simp only [coeff_sub, coeff_X_mul] at hj
    have hstep : g.coeff (j + 1) = g.coeff j - f.coeff (j + 1) := by
      calc
        g.coeff (j + 1) = g.coeff j - (g.coeff j - g.coeff (j + 1)) := by abel
        _ = g.coeff j - f.coeff (j + 1) := by rw [hj]
    rw [Finset.sum_range_succ, hstep, ih]
    abel

private lemma sum_range_coeff_eq_zero_of_eq_X_sub_one_mul {f g : R[X]} {n : ℕ}
    (hfg : f = (X - 1) * g) (hdeg : ∀ i > n, f.coeff i = 0) :
    ∑ i ∈ Finset.range (n + 1), f.coeff i = 0 := by
  let m : ℕ := max n (g.natDegree + 1)
  have hgm : g.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have htel := coeff_eq_neg_sum_range_of_eq_X_sub_one_mul hfg m
  rw [hgm, eq_comm, neg_eq_zero] at htel
  rw [← htel]
  exact Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hni ↦
    hdeg i (by rw [Finset.mem_range] at hi hni; omega)

/-- Degree-drop vanishing: if $f = (X - 1) g$ and $f_i = 0$ for all $i > n$, then $g_j = 0$ for
all $j \ge n$. -/
theorem coeff_eq_zero_of_eq_X_sub_one_mul {f g : R[X]} {n : ℕ} (hfg : f = (X - 1) * g)
    (hdeg : ∀ i > n, f.coeff i = 0) {j : ℕ} (hj : n ≤ j) :
    g.coeff j = 0 := by
  rw [coeff_eq_neg_sum_range_of_eq_X_sub_one_mul hfg j, neg_eq_zero]
  rw [← sum_range_coeff_eq_zero_of_eq_X_sub_one_mul hfg hdeg]
  exact (Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hni ↦
    hdeg i (by rw [Finset.mem_range] at hi hni; omega)).symm

/-- Upper telescoping formula: if $f = (X - 1) g$, $f_i = 0$ for all $i > n$, and $j \le n$, then
$g_j = \sum_{i = j + 1}^n f_i$. -/
theorem coeff_eq_sum_Ico_of_eq_X_sub_one_mul {f g : R[X]} {n : ℕ} (hfg : f = (X - 1) * g)
    (hdeg : ∀ i > n, f.coeff i = 0) {j : ℕ} (hj : j ≤ n) :
    g.coeff j = ∑ i ∈ Finset.Ico (j + 1) (n + 1), f.coeff i := by
  have hzero := sum_range_coeff_eq_zero_of_eq_X_sub_one_mul hfg hdeg
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ n + 1)] at hzero
  rw [coeff_eq_neg_sum_range_of_eq_X_sub_one_mul hfg j]
  exact neg_eq_of_add_eq_zero_right hzero

private lemma coeff_eq_zero_or_eq_zero_of_eq_X_sub_one_pow_mul {f g : R[X]} {n k : ℕ}
    (hfg : f = (X - 1) ^ k * g) (hdeg : ∀ i > n, f.coeff i = 0) :
    (k ≤ n ∧ ∀ j > n - k, g.coeff j = 0) ∨ (n < k ∧ g = 0) := by
  induction k generalizing g with
  | zero =>
    rw [pow_zero, one_mul] at hfg
    subst hfg
    exact Or.inl ⟨Nat.zero_le n, by simpa using hdeg⟩
  | succ k ih =>
    have hfg' : f = (X - 1) ^ k * ((X - 1) * g) := by rw [hfg, pow_succ, mul_assoc]
    rcases ih hfg' with ⟨hkn, hdeg'⟩ | ⟨hnk, hg'0⟩
    · rcases eq_or_lt_of_le hkn with rfl | hklt
      · refine Or.inr ⟨Nat.lt_succ_self k, ?_⟩
        ext j
        simpa using coeff_eq_zero_of_eq_X_sub_one_mul (n := 0) rfl
          (by simpa using hdeg') (Nat.zero_le j)
      · refine Or.inl ⟨hklt, fun j hj ↦ ?_⟩
        exact coeff_eq_zero_of_eq_X_sub_one_mul (n := n - k) rfl hdeg' (by omega)
    · refine Or.inr ⟨Nat.lt_succ_of_lt hnk, ?_⟩
      ext j
      simpa using coeff_eq_zero_of_eq_X_sub_one_mul (f := 0) (n := 0) hg'0.symm
        (fun _ _ ↦ coeff_zero _) (Nat.zero_le j)

end Ring

section SeminormedRing

variable {A : Type*} [SeminormedRing A]

private lemma sum_range_add_choose (m k : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (i + k).choose k = (m + k + 1).choose (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + k = m + k + 1 by omega,
      Nat.choose_succ_succ (m + k + 1) k, add_comm]

private lemma factorial_mul_choose_le_pow (n k : ℕ) :
    k.factorial * n.choose k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      calc
        (k + 1).factorial * (n + 1).choose (k + 1)
            = k.factorial * ((n + 1).choose (k + 1) * (k + 1)) := by
              rw [Nat.factorial_succ]; ring
        _ = (n + 1) * (k.factorial * n.choose k) := by
              rw [← Nat.add_one_mul_choose_eq n k]; ring
        _ ≤ (n + 1) * n ^ k := Nat.mul_le_mul_left (n + 1) (ih n)
        _ ≤ (n + 1) * (n + 1) ^ k :=
              Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) k)
        _ = (n + 1) ^ (k + 1) := by rw [pow_succ']

/-- Single-step bidirectional coefficient bound: if $f = (X - 1) g$ has $f_i = 0$ for $i > n$ and
$\|f_i\| \le M$ ($M \ge 0$), then $\|g_j\| \le \min(j + 1, n - j) M$ for every $j < n$. -/
theorem norm_coeff_le_mul_min_of_eq_X_sub_one_mul {f g : A[X]} {n : ℕ}
    (hfg : f = (X - 1) * g) (hdeg : ∀ i > n, f.coeff i = 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, ‖f.coeff i‖ ≤ M) {j : ℕ} (hj : j < n) :
    ‖g.coeff j‖ ≤ min ((j : ℝ) + 1) ((n : ℝ) - j) * M := by
  have hbot : ‖g.coeff j‖ ≤ ((j : ℝ) + 1) * M := by
    rw [coeff_eq_neg_sum_range_of_eq_X_sub_one_mul hfg j, norm_neg]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hM i).trans_eq (by simp))
  have htop : ‖g.coeff j‖ ≤ ((n : ℝ) - j) * M := by
    rw [coeff_eq_sum_Ico_of_eq_X_sub_one_mul hfg hdeg hj.le]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hM i).trans_eq ?_)
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [show n + 1 - (j + 1) = n - j by omega, Nat.cast_sub hj.le]
  rw [min_mul_of_nonneg _ _ hM0]
  exact le_min hbot htop

/-- Single-step $\ell^1$ contraction against degree: if $f = (X - 1) g$ and $f_i = 0$ for all
$i > n$, then $\|g\|_1 \le \frac{n}{2} \|f\|_1$. -/
theorem l1Norm_le_half_mul_of_eq_X_sub_one_mul {f g : A[X]} {n : ℕ}
    (hfg : f = (X - 1) * g) (hdeg : ∀ i > n, f.coeff i = 0) :
    g.l1Norm ≤ ((n : ℝ) / 2) * f.l1Norm := by
  have hsub_f : f.support ⊆ Finset.range (n + 1) := fun i hi ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hgt
    exact mem_support_iff.mp hi (hdeg i hgt)
  have hsub_g : g.support ⊆ Finset.range n := fun j hj ↦ by
    rw [Finset.mem_range]
    by_contra! hge
    exact mem_support_iff.mp hj (coeff_eq_zero_of_eq_X_sub_one_mul hfg hdeg hge)
  have htwo_coeff : ∀ j ∈ Finset.range n, 2 * ‖g.coeff j‖ ≤ f.l1Norm := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have h1 : ‖g.coeff j‖ ≤ ∑ i ∈ Finset.range (j + 1), ‖f.coeff i‖ := by
      rw [coeff_eq_neg_sum_range_of_eq_X_sub_one_mul hfg j, norm_neg]
      exact norm_sum_le _ _
    have h2 : ‖g.coeff j‖ ≤ ∑ i ∈ Finset.Ico (j + 1) (n + 1), ‖f.coeff i‖ := by
      rw [coeff_eq_sum_Ico_of_eq_X_sub_one_mul hfg hdeg hj.le]
      exact norm_sum_le _ _
    have hsum := Finset.sum_range_add_sum_Ico (fun i ↦ ‖f.coeff i‖) (by omega : j + 1 ≤ n + 1)
    rw [f.l1Norm_eq_sum_of_support_subset hsub_f, ← hsum]
    linarith
  have hsum_g : 2 * g.l1Norm ≤ (n : ℝ) * f.l1Norm := by
    rw [g.l1Norm_eq_sum_of_support_subset hsub_g, Finset.mul_sum]
    exact (Finset.sum_le_sum htwo_coeff).trans_eq (by simp)
  linarith

/-- Single-step degree-squared $\ell^1$ bound: if $f = (X - 1) g$ has $f_i = 0$ for all $i > n$
and $\|f_i\| \le M$ ($M \ge 0$), then $\|g\|_1 \le n^2 M$. -/
theorem l1Norm_le_sq_mul_of_eq_X_sub_one_mul {f g : A[X]} {n : ℕ}
    (hfg : f = (X - 1) * g) (hdeg : ∀ i > n, f.coeff i = 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, ‖f.coeff i‖ ≤ M) :
    g.l1Norm ≤ (n : ℝ) ^ 2 * M := by
  have hsub_f : f.support ⊆ Finset.range (n + 1) := fun i hi ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hgt
    exact mem_support_iff.mp hi (hdeg i hgt)
  have hfl1 : f.l1Norm ≤ ((n : ℝ) + 1) * M := by
    rw [f.l1Norm_eq_sum_of_support_subset hsub_f]
    exact (Finset.sum_le_sum fun i _ ↦ hM i).trans_eq (by simp)
  have hn_sq : ((n : ℝ) / 2) * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      nlinarith
  calc
    g.l1Norm ≤ ((n : ℝ) / 2) * f.l1Norm := l1Norm_le_half_mul_of_eq_X_sub_one_mul hfg hdeg
    _ ≤ ((n : ℝ) / 2) * (((n : ℝ) + 1) * M) :=
          mul_le_mul_of_nonneg_left hfl1 (by positivity)
    _ = (((n : ℝ) / 2) * ((n : ℝ) + 1)) * M := by ring
    _ ≤ (n : ℝ) ^ 2 * M := mul_le_mul_of_nonneg_right hn_sq hM0

/-- Multi-step binomial coefficient bound: if $f = (X - 1)^k g$ and $\|f_i\| \le M$, then
$\|g_j\| \le \binom{j + k}{k} M$ for every $j \in \mathbb{N}$. -/
theorem norm_coeff_le_choose_mul_of_eq_X_sub_one_pow_mul {f g : A[X]} {k : ℕ}
    (hfg : f = (X - 1) ^ k * g) {M : ℝ} (hM : ∀ i, ‖f.coeff i‖ ≤ M) (j : ℕ) :
    ‖g.coeff j‖ ≤ (Nat.choose (j + k) k : ℝ) * M := by
  induction k generalizing g j with
  | zero =>
    rw [pow_zero, one_mul] at hfg
    simpa [← hfg] using hM j
  | succ k ih =>
    have hfg' : f = (X - 1) ^ k * ((X - 1) * g) := by rw [hfg, pow_succ, mul_assoc]
    rw [coeff_eq_neg_sum_range_of_eq_X_sub_one_mul (f := (X - 1) * g) rfl j, norm_neg]
    calc
      ‖∑ i ∈ Finset.range (j + 1), ((X - 1) * g).coeff i‖ ≤
          ∑ i ∈ Finset.range (j + 1), ‖((X - 1) * g).coeff i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1), (Nat.choose (i + k) k : ℝ) * M :=
          Finset.sum_le_sum fun i _ ↦ ih hfg' i
      _ = (∑ i ∈ Finset.range (j + 1), (Nat.choose (i + k) k : ℝ)) * M :=
          (Finset.sum_mul _ _ _).symm
      _ = (Nat.choose (j + (k + 1)) (k + 1) : ℝ) * M := by
          have hhs : (∑ i ∈ Finset.range (j + 1), (Nat.choose (i + k) k : ℝ)) =
              (Nat.choose (j + k + 1) (k + 1) : ℝ) := by
            exact_mod_cast sum_range_add_choose j k
          rw [hhs, show j + (k + 1) = j + k + 1 by omega]

/-- Hockey-stick $\ell^1$ quotient bound: if $f = (X - 1)^k g$ has $f_i = 0$ for all $i > n$ and
$\|f_i\| \le M$, then $\|g\|_1 \le \binom{n + 1}{k + 1} M$. -/
theorem l1Norm_le_choose_mul_of_eq_X_sub_one_pow_mul {f g : A[X]} {n k : ℕ}
    (hfg : f = (X - 1) ^ k * g) (hdeg : ∀ i > n, f.coeff i = 0) {M : ℝ}
    (hM : ∀ i, ‖f.coeff i‖ ≤ M) :
    g.l1Norm ≤ (Nat.choose (n + 1) (k + 1) : ℝ) * M := by
  rcases coeff_eq_zero_or_eq_zero_of_eq_X_sub_one_pow_mul hfg hdeg with ⟨hkn, hdeg_g⟩ | ⟨hnk, rfl⟩
  · have hsub : g.support ⊆ Finset.range (n - k + 1) := fun j hj ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      by_contra! hgt
      exact mem_support_iff.mp hj (hdeg_g j hgt)
    rw [g.l1Norm_eq_sum_of_support_subset hsub]
    calc
      ∑ j ∈ Finset.range (n - k + 1), ‖g.coeff j‖ ≤
          ∑ j ∈ Finset.range (n - k + 1), (Nat.choose (j + k) k : ℝ) * M :=
        Finset.sum_le_sum fun j _ ↦ norm_coeff_le_choose_mul_of_eq_X_sub_one_pow_mul hfg hM j
      _ = (∑ j ∈ Finset.range (n - k + 1), (Nat.choose (j + k) k : ℝ)) * M :=
        (Finset.sum_mul _ _ _).symm
      _ = (Nat.choose (n + 1) (k + 1) : ℝ) * M := by
        have hhs : (∑ j ∈ Finset.range (n - k + 1), (Nat.choose (j + k) k : ℝ)) =
            (Nat.choose (n - k + k + 1) (k + 1) : ℝ) := by
          exact_mod_cast sum_range_add_choose (n - k) k
        rw [hhs, Nat.sub_add_cancel hkn]
  · rw [l1Norm_zero, Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1), Nat.cast_zero, zero_mul]

/-- **Borwein--Erdélyi--Kós quotient $\ell^1$ inequality** (Borwein, Erdélyi, and Kós 1999):
if $k \ge 1$, $f = (X - 1)^k g$, $f_i = 0$ for all $i > n$, and $\|f_i\| \le M$
($M \ge 0$), then $\|g\|_1 \le (n + 1)\bigl(\frac{e n}{k}\bigr)^k M$. -/
theorem l1Norm_le_borwein_erdelyi_of_eq_X_sub_one_pow_mul {f g : A[X]} {n k : ℕ} (hk : 1 ≤ k)
    (hfg : f = (X - 1) ^ k * g) (hdeg : ∀ i > n, f.coeff i = 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, ‖f.coeff i‖ ≤ M) :
    g.l1Norm ≤ ((n : ℝ) + 1) * (Real.exp 1 * n / k) ^ k * M := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose_step : ((n + 1).choose (k + 1) : ℝ) ≤ ((n : ℝ) + 1) * (n.choose k : ℝ) := by
    have hnat : (n + 1).choose (k + 1) ≤ (n + 1) * n.choose k := by
      calc
        (n + 1).choose (k + 1) ≤ (n + 1).choose (k + 1) * (k + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        _ = (n + 1) * n.choose k := (Nat.add_one_mul_choose_eq n k).symm
    exact_mod_cast hnat
  have hchoose_pow : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_comm]
    exact_mod_cast factorial_mul_choose_le_pow n k
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp 1 ^ k := by
    have h1 := Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
    rwa [show Real.exp (k : ℝ) = Real.exp 1 ^ k by rw [← Real.exp_nat_mul, mul_one]] at h1
  have hinv_fac : (k.factorial : ℝ)⁻¹ ≤ (Real.exp 1 / k) ^ k := by
    rw [div_pow, le_div_iff₀ (pow_pos hk_pos k), mul_comm, ← div_eq_mul_inv]
    exact hexp
  have hpow_fac : (n : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
    rw [div_eq_mul_inv]
    calc
      (n : ℝ) ^ k * (k.factorial : ℝ)⁻¹ ≤ (n : ℝ) ^ k * (Real.exp 1 / k) ^ k :=
        mul_le_mul_of_nonneg_left hinv_fac (by positivity)
      _ = (Real.exp 1 * n / k) ^ k := by
        rw [← mul_pow, show (n : ℝ) * (Real.exp 1 / k) = Real.exp 1 * n / k by ring]
  have hchoose_be :
      ((n + 1).choose (k + 1) : ℝ) ≤ ((n : ℝ) + 1) * (Real.exp 1 * n / k) ^ k :=
    hchoose_step.trans (mul_le_mul_of_nonneg_left (hchoose_pow.trans hpow_fac) (by positivity))
  exact (l1Norm_le_choose_mul_of_eq_X_sub_one_pow_mul hfg hdeg hM).trans
    (mul_le_mul_of_nonneg_right hchoose_be hM0)

/-- Unit-bounded specialization ($M = 1$) of the Borwein--Erdélyi--Kós quotient $\ell^1$
inequality: if $k \ge 1$, $f = (X - 1)^k g$, $f_i = 0$ for all $i > n$, and $\|f_i\| \le 1$, then
$\|g\|_1 \le (n + 1)\bigl(\frac{e n}{k}\bigr)^k$. -/
theorem l1Norm_le_borwein_erdelyi_of_norm_coeff_le_one {f g : A[X]} {n k : ℕ} (hk : 1 ≤ k)
    (hfg : f = (X - 1) ^ k * g) (hdeg : ∀ i > n, f.coeff i = 0)
    (hcoeff : ∀ i, ‖f.coeff i‖ ≤ 1) :
    g.l1Norm ≤ ((n : ℝ) + 1) * (Real.exp 1 * n / k) ^ k := by
  simpa using
    l1Norm_le_borwein_erdelyi_of_eq_X_sub_one_pow_mul hk hfg hdeg zero_le_one hcoeff

/-- Iterated degree-power $\ell^1$ bound: if $k \ge 1$, $f = (X - 1)^k g$, $f_i = 0$ for all
$i > n$, and $\|f_i\| \le M$ ($M \ge 0$), then $\|g\|_1 \le n^{k + 1} M$. -/
theorem l1Norm_le_pow_succ_mul_of_eq_X_sub_one_pow_mul {f g : A[X]} {n k : ℕ} (hk : 1 ≤ k)
    (hfg : f = (X - 1) ^ k * g) (hdeg : ∀ i > n, f.coeff i = 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, ‖f.coeff i‖ ≤ M) :
    g.l1Norm ≤ (n : ℝ) ^ (k + 1) * M := by
  induction k, hk using Nat.le_induction generalizing g with
  | base =>
    rw [pow_one] at hfg
    exact l1Norm_le_sq_mul_of_eq_X_sub_one_mul hfg hdeg hM0 hM
  | succ m hm ih =>
    have hfg' : f = (X - 1) ^ m * ((X - 1) * g) := by rw [hfg, pow_succ, mul_assoc]
    have hdeg_mid : ∀ i > n, ((X - 1) * g).coeff i = 0 := fun i hi ↦ by
      rcases coeff_eq_zero_or_eq_zero_of_eq_X_sub_one_pow_mul hfg' hdeg with
          ⟨_, hvan⟩ | ⟨_, hz⟩
      · exact hvan i (by omega)
      · simp [hz]
    have hstep := l1Norm_le_half_mul_of_eq_X_sub_one_mul (f := (X - 1) * g) (n := n) rfl hdeg_mid
    have hhalf_le : ((n : ℝ) / 2) ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    calc
      g.l1Norm ≤ ((n : ℝ) / 2) * ((X - 1) * g).l1Norm := hstep
      _ ≤ (n : ℝ) * ((X - 1) * g).l1Norm :=
        mul_le_mul_of_nonneg_right hhalf_le ((X - 1) * g).l1Norm_nonneg
      _ ≤ (n : ℝ) * ((n : ℝ) ^ (m + 1) * M) :=
        mul_le_mul_of_nonneg_left (ih hfg') (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ (m + 1 + 1) * M := by ring

end SeminormedRing

end QuotientBounds

/-! ### Angular Real-Part Derivative Bounds on Shifted Circles -/

section AngularDeriv

/-- Exact derivative of $t \mapsto \mathrm{Re}\,f(z_0 + q e^{i t})$ for $f \in \mathbb{C}[X]$,
$z_0 \in \mathbb{C}$, and $q \in \mathbb{R}$. -/
theorem hasDerivAt_re_eval_add_mul_exp (f : ℂ[X]) (z₀ : ℂ) (q t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (f.eval (z₀ + (q : ℂ) * Complex.exp (s * Complex.I))).re)
      ((f.derivative.eval (z₀ + (q : ℂ) * Complex.exp (t * Complex.I)) *
        ((q : ℂ) * (Complex.exp (t * Complex.I) * Complex.I))).re) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
    simpa using h1.mul_const Complex.I
  have h3 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := h2.cexp
  have h4 : HasDerivAt (fun s : ℝ ↦ z₀ + (q : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
      ((q : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) t :=
    (h3.const_mul (q : ℂ)).const_add z₀
  have h5 := (f.hasDerivAt (z₀ + (q : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).scomp t h4
  have h6 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h5
  simpa [Function.comp_def, smul_eq_mul, mul_comm (f.derivative.eval _)] using h6

/-- Pointwise angular derivative bound: for $q \ge 0$, the real part
$u(t) = \mathrm{Re}\,f(z_0 + q e^{i t})$ satisfies
$|u'(t)| \le q \, |f'(z_0 + q e^{i t})|$. -/
theorem abs_deriv_re_eval_add_mul_exp_le (f : ℂ[X]) (z₀ : ℂ) {q : ℝ} (hq : 0 ≤ q) (t : ℝ) :
    |deriv (fun s : ℝ ↦ (f.eval (z₀ + (q : ℂ) * Complex.exp (s * Complex.I))).re) t| ≤
      q * ‖f.derivative.eval (z₀ + (q : ℂ) * Complex.exp (t * Complex.I))‖ := by
  rw [(hasDerivAt_re_eval_add_mul_exp f z₀ q t).deriv]
  calc
    |(f.derivative.eval (z₀ + (q : ℂ) * Complex.exp (t * Complex.I)) *
        ((q : ℂ) * (Complex.exp (t * Complex.I) * Complex.I))).re| ≤
        ‖f.derivative.eval (z₀ + (q : ℂ) * Complex.exp (t * Complex.I)) *
          ((q : ℂ) * (Complex.exp (t * Complex.I) * Complex.I))‖ := Complex.abs_re_le_norm _
    _ = q * ‖f.derivative.eval (z₀ + (q : ℂ) * Complex.exp (t * Complex.I))‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one, mul_comm]

private lemma norm_eval_derivative_le_sum_support_of_norm_le_one (f : ℂ[X]) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖f.derivative.eval z‖ ≤ ∑ k ∈ f.support, (k : ℝ) * ‖f.coeff k‖ := by
  have hev : f.derivative.eval z = ∑ k ∈ f.support, f.coeff k * (k : ℂ) * z ^ (k - 1) := by
    rw [derivative_apply, sum_def]
    have hsum : ∀ s : Finset ℕ,
        (∑ k ∈ s, C (f.coeff k * (k : ℂ)) * X ^ (k - 1)).eval z =
          ∑ k ∈ s, f.coeff k * (k : ℂ) * z ^ (k - 1) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hks ih =>
        rw [Finset.sum_insert hks, eval_add, Finset.sum_insert hks, ih]
        simp [mul_assoc]
    exact hsum f.support
  rw [hev]
  calc
    ‖∑ k ∈ f.support, f.coeff k * (k : ℂ) * z ^ (k - 1)‖ ≤
        ∑ k ∈ f.support, ‖f.coeff k * (k : ℂ) * z ^ (k - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ f.support, (k : ℝ) * ‖f.coeff k‖ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_comm ‖f.coeff k‖ (k : ℝ)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg z) hz)

/-- Angular derivative bound inside the closed unit disk: if $p \ge 0$, $q \ge 0$, and
$p + q \le 1$, then $u(t) = \mathrm{Re}\,f(p + q e^{i t})$ satisfies
$|u'(t)| \le q \sum_{k \in \mathrm{supp}(f)} k |a_k|$. -/
theorem abs_deriv_re_eval_add_mul_exp_le_sum_support (f : ℂ[X]) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q ≤ 1) (t : ℝ) :
    |deriv (fun s : ℝ ↦ (f.eval ((p : ℂ) + (q : ℂ) * Complex.exp (s * Complex.I))).re) t| ≤
      q * ∑ k ∈ f.support, (k : ℝ) * ‖f.coeff k‖ := by
  have hz : ‖(p : ℂ) + (q : ℂ) * Complex.exp (t * Complex.I)‖ ≤ 1 := by
    calc
      ‖(p : ℂ) + (q : ℂ) * Complex.exp (t * Complex.I)‖ ≤
          ‖(p : ℂ)‖ + ‖(q : ℂ) * Complex.exp (t * Complex.I)‖ := norm_add_le _ _
      _ = p + q := by
          rw [Complex.norm_real, Real.norm_of_nonneg hp, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hq, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ 1 := hpq
  exact (abs_deriv_re_eval_add_mul_exp_le f (p : ℂ) hq t).trans
    (mul_le_mul_of_nonneg_left (norm_eval_derivative_le_sum_support_of_norm_le_one f hz) hq)

/-- Degree-$\ell^1$ angular derivative bound: if $p \ge 0$, $q \ge 0$, $p + q \le 1$, and
$f_k = 0$ for all $k > n$, then $u(t) = \mathrm{Re}\,f(p + q e^{i t})$ satisfies
$|u'(t)| \le q n \|f\|_1$. -/
theorem abs_deriv_re_eval_add_mul_exp_le_mul_l1Norm {f : ℂ[X]} {n : ℕ} {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q ≤ 1) (hdeg : ∀ k > n, f.coeff k = 0) (t : ℝ) :
    |deriv (fun s : ℝ ↦ (f.eval ((p : ℂ) + (q : ℂ) * Complex.exp (s * Complex.I))).re) t| ≤
      q * (n : ℝ) * f.l1Norm := by
  have hsum_le : ∑ k ∈ f.support, (k : ℝ) * ‖f.coeff k‖ ≤ (n : ℝ) * f.l1Norm := by
    rw [f.l1Norm_eq_sum_support, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkn : k ≤ n := by
      by_contra! hgt
      exact mem_support_iff.mp hk (hdeg k hgt)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) (norm_nonneg _)
  calc
    |deriv (fun s : ℝ ↦ (f.eval ((p : ℂ) + (q : ℂ) * Complex.exp (s * Complex.I))).re) t| ≤
        q * ∑ k ∈ f.support, (k : ℝ) * ‖f.coeff k‖ :=
      abs_deriv_re_eval_add_mul_exp_le_sum_support f hp hq hpq t
    _ ≤ q * ((n : ℝ) * f.l1Norm) := mul_le_mul_of_nonneg_left hsum_le hq
    _ = q * (n : ℝ) * f.l1Norm := (mul_assoc _ _ _).symm

end AngularDeriv

end Polynomial

/-! ### Concave Quadratic Cosine Bound -/

namespace Real

/-- Concave quadratic cosine upper bound on $[-\pi / 2, \pi / 2]$:
$|\cos x| \le 1 - (2x / \pi)^2$. -/
theorem abs_cos_le_one_sub_sq_div_pi_sq {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    |Real.cos x| ≤ 1 - (2 * x / Real.pi) ^ 2 := by
  have hcos_nn : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hx).1, (abs_le.mp hx).2⟩
  rw [abs_of_nonneg hcos_nn, ← Real.cos_abs x]
  let u : ℝ := |x| / 2
  let t : ℝ := 2 * |x| / Real.pi
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one Real.pi_pos]
    linarith
  have hcomb : t * (Real.pi / 4) = u := by
    dsimp only [t, u]
    field_simp [Real.pi_ne_zero]
    ring
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
    (⟨by positivity, by linarith [Real.pi_pos]⟩ : Real.pi / 4 ∈ Set.Icc 0 Real.pi)
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_four] at hconc
  rw [hcomb] at hconc
  have hsq : t ^ 2 / 2 ≤ Real.sin u ^ 2 := by
    have hmul := pow_le_pow_left₀ (by positivity) hconc 2
    have hsqrt2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [mul_pow, hsqrt2] at hmul
    linarith
  have hcos_id : Real.cos |x| = 1 - 2 * Real.sin u ^ 2 := by
    have h1 := Real.sin_sq_eq_half_sub u
    have h2u : 2 * u = |x| := by dsimp only [u]; ring
    rw [h2u] at h1
    linarith
  have ht_sq : t ^ 2 = (2 * x / Real.pi) ^ 2 := by
    dsimp only [t]
    rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
  rw [hcos_id, ← ht_sq]
  linarith

end Real
