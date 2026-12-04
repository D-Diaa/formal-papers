module

public import PaperLib.Analysis.SpecialFunctions.SlitLerchTranscendent

import PaperLib.Analysis.SpecialFunctions.LerchRegularization
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Differentiation Identities for the Hurwitz–Lerch Transcendent

This module establishes the complex partial-derivative identities for the canonical slit-plane
Hurwitz–Lerch transcendent `Complex.lerchZeta` ($\Phi(z, s, v)$) on the slit plane
$z \in \mathbb{C} \setminus [1, \infty)$ and right half-plane $\mathrm{Re}(v) > 0$:

1. **Exponential differential recurrence**: `Complex.hasDerivAt_exp_mul_lerchZeta_exp`
   proving $\frac{\mathrm{d}}{\mathrm{d}w}\bigl(e^{w v}\Phi(e^w, s, v)\bigr) =
   e^{w v}\Phi(e^w, s - 1, v)$ whenever $e^w \notin [1, \infty)$ and $\mathrm{Re}(v) > 0$.
2. **Third-argument derivative**: `Complex.hasDerivAt_lerchZeta_right` proving
   $\frac{\partial}{\partial v}\Phi(z, s, v) = -s\,\Phi(z, s + 1, v)$ for all
   $z \notin [1, \infty)$, $s \in \mathbb{C}$, and $\mathrm{Re}(v) > 0$.

All arguments use standard Lean axioms.

## Main declarations

- `Complex.hasDerivAt_exp_mul_lerchZeta_exp`
- `Complex.hasDerivAt_lerchZeta_right`
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Slit-Plane Kernel Bounds and Polynomial Derivative Helpers -/

private noncomputable def lerchKernel (z v : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-v * (u : ℂ)) / (1 - z * Complex.exp (-(u : ℂ)))

private noncomputable def lerchDerivPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | k + 1 =>
    -Polynomial.X * (1 - Polynomial.X) * (lerchDerivPoly k).derivative -
      ((k + 1 : ℂ) • Polynomial.X) * lerchDerivPoly k

private lemma isOpen_compl_ofReal_image_Ici_one :
    IsOpen (Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ := by
  have heq : Complex.ofReal '' Set.Ici (1 : ℝ) =
      (Complex.re ⁻¹' Set.Ici (1 : ℝ)) ∩ (Complex.im ⁻¹' {(0 : ℝ)}) := by
    ext w
    simp only [mem_image, mem_Ici, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨by rintro ⟨r, hr, rfl⟩; exact ⟨hr, Complex.ofReal_im r⟩,
      by rintro ⟨hre, him⟩; exact ⟨w.re, hre, Complex.ext rfl him.symm⟩⟩
  rw [heq]
  exact ((isClosed_Ici.preimage Complex.continuous_re).inter
    (isClosed_singleton.preimage Complex.continuous_im)).isOpen_compl

private lemma exists_ball_one_sub_mul_exp_neg_lower_bound {z₀ : ℂ}
    (hz₀ : z₀ ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    ∃ δ > 0, ∃ c > 0, ∀ w ∈ Metric.ball z₀ δ, ∀ t : ℝ, 0 ≤ t →
      c ≤ ‖1 - w * Complex.exp (-(t : ℂ))‖ := by
  let δ : ℝ := if z₀.im ≠ 0 then |z₀.im| / 2 else (1 - z₀.re) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with him
    · exact half_pos (abs_pos.mpr him)
    · have him0 : z₀.im = 0 := not_not.mp him
      have hlt : z₀.re < 1 := by
        by_contra hge
        exact hz₀ ⟨z₀.re, not_lt.mp hge, Complex.ext rfl him0.symm⟩
      linarith
  let M : ℝ := ‖z₀‖ + δ
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg z₀) hδ_pos
  let c : ℝ := min (1 / 2) (δ / (2 * M))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  refine ⟨δ, hδ_pos, c, hc_pos, fun w hw t ht ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hδ_le : δ ≤ ‖Complex.exp (t : ℂ) - w‖ := by
    by_cases him : z₀.im ≠ 0
    · have him_diff : |w.im - z₀.im| < δ := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - z₀)).trans_lt hw
      have hw_im : δ ≤ |w.im| := by
        have htri := abs_sub_abs_le_abs_sub z₀.im w.im
        rw [abs_sub_comm] at htri
        have hδ_eq : δ = |z₀.im| / 2 := by dsimp only [δ]; simp [him]
        linarith
      have him_eq : |(Complex.exp (t : ℂ) - w).im| = |w.im| := by
        simp [Complex.sub_im, ← Complex.ofReal_exp]
      exact hw_im.trans (him_eq ▸ Complex.abs_im_le_norm _)
    · have hre_diff : |w.re - z₀.re| < δ := by
        simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - z₀)).trans_lt hw
      have hw_re : w.re ≤ 1 - δ := by
        have h1 : w.re - z₀.re < δ := (abs_lt.mp hre_diff).2
        have hδ_eq : δ = (1 - z₀.re) / 2 := by dsimp only [δ]; simp [him]
        linarith
      have hexp1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
      have hre_ge : δ ≤ (Complex.exp (t : ℂ) - w).re := by
        rw [Complex.sub_re, ← Complex.ofReal_exp, Complex.ofReal_re]
        linarith
      exact hre_ge.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hw_norm : ‖w‖ ≤ M := by
    have htri := norm_add_le z₀ (w - z₀)
    rw [add_sub_cancel] at htri
    exact htri.trans (by dsimp only [M]; linarith)
  have hexp_sub : c * Real.exp t ≤ ‖Complex.exp (t : ℂ) - w‖ := by
    by_cases hexp : 2 * M ≤ Real.exp t
    · have htri := norm_sub_norm_le (Complex.exp (t : ℂ)) w
      rw [Complex.norm_exp, Complex.ofReal_re] at htri
      calc c * Real.exp t ≤ (1 / 2) * Real.exp t := by gcongr; exact min_le_left _ _
        _ ≤ Real.exp t - M := by linarith
        _ ≤ Real.exp t - ‖w‖ := by linarith
        _ ≤ ‖Complex.exp (t : ℂ) - w‖ := htri
    · push Not at hexp
      calc c * Real.exp t ≤ (δ / (2 * M)) * (2 * M) :=
            mul_le_mul (min_le_right _ _) hexp.le (Real.exp_pos t).le (by positivity)
        _ = δ := by field_simp [hM_pos.ne']
        _ ≤ ‖Complex.exp (t : ℂ) - w‖ := hδ_le
  have hfac : 1 - w * Complex.exp (-(t : ℂ)) =
      Complex.exp (-(t : ℂ)) * (Complex.exp (t : ℂ) - w) := by
    rw [mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_comm w]
  rw [hfac, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  calc c = Real.exp (-t) * (c * Real.exp t) := by
        rw [← mul_assoc, mul_comm (Real.exp (-t)) c, mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp (-t) * ‖Complex.exp (t : ℂ) - w‖ :=
        mul_le_mul_of_nonneg_left hexp_sub (Real.exp_pos _).le

private lemma one_sub_mul_exp_neg_ne_zero {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    1 - z * Complex.exp (-(t : ℂ)) ≠ 0 := by
  obtain ⟨δ, hδ, c, hc, hbound⟩ := exists_ball_one_sub_mul_exp_neg_lower_bound hz
  intro h
  have h1 := hbound z (Metric.mem_ball_self hδ) t ht
  rw [h, norm_zero] at h1
  linarith

private lemma iteratedDeriv_cexp_const_mul_ofReal (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) =
      fun u : ℝ ↦ c ^ k * Complex.exp (c * (u : ℂ)) := by
  induction k with
  | zero => ext u; simp
  | succ k ih =>
    ext u
    rw [iteratedDeriv_succ, ih]
    have hd : HasDerivAt (fun x : ℝ ↦ c ^ k * Complex.exp (c * (x : ℂ)))
        (c ^ (k + 1) * Complex.exp (c * (u : ℂ))) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c u := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
      convert (h1.cexp.const_mul (c ^ k)) using 1
      rw [pow_succ]
      ring
    exact hd.deriv

private lemma hasDerivAt_polynomial_eval (P : Polynomial ℂ) (x : ℂ) :
    HasDerivAt (fun ζ : ℂ ↦ P.eval ζ) (P.derivative.eval x) x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simpa [Pi.add_def] using ihp.add ihq
  | monomial n c =>
    simpa [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc] using
      ((hasDerivAt_pow n x).const_mul c)

private lemma hasDerivAt_lerchDerivPoly_quot (z : ℂ) (k : ℕ) {t : ℝ}
    (ht : 1 - z * Complex.exp (-(t : ℂ)) ≠ 0) :
    HasDerivAt
      (fun u : ℝ ↦
        (lerchDerivPoly k).eval (z * Complex.exp (-(u : ℂ))) /
          (1 - z * Complex.exp (-(u : ℂ))) ^ (k + 1))
      ((lerchDerivPoly (k + 1)).eval (z * Complex.exp (-(t : ℂ))) /
        (1 - z * Complex.exp (-(t : ℂ))) ^ (k + 2)) t := by
  let w : ℝ → ℂ := fun u ↦ z * Complex.exp (-(u : ℂ))
  have hw_deriv : ∀ u : ℝ, HasDerivAt w (-w u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x : ℂ)) (-1) u := Complex.ofRealCLM.hasDerivAt.neg
    simpa [w, mul_comm, mul_left_comm, mul_assoc] using (h1.cexp.const_mul z)
  have hnum : HasDerivAt (fun u : ℝ ↦ (lerchDerivPoly k).eval (w u))
      ((lerchDerivPoly k).derivative.eval (w t) * (-w t)) t := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (hasDerivAt_polynomial_eval (lerchDerivPoly k) (w t)).comp t (hw_deriv t)
  have hbase : HasDerivAt (fun u : ℝ ↦ 1 - w u) (w t) t := by
    simpa using (hw_deriv t).const_sub (1 : ℂ)
  have hden : HasDerivAt (fun u : ℝ ↦ (1 - w u) ^ (k + 1))
      (((k + 1 : ℕ) : ℂ) * (1 - w t) ^ k * w t) t := by
    convert hbase.pow (k + 1) using 1
    push_cast
    ring
  have hquot := hnum.div hden (pow_ne_zero (k + 1) ht)
  convert hquot using 1
  simp only [lerchDerivPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_smul, smul_eq_mul, Nat.cast_add,
    Nat.cast_one, w]
  have hpow : ((1 - z * Complex.exp (-(t : ℂ))) ^ (k + 1)) ^ 2 =
      (1 - z * Complex.exp (-(t : ℂ))) ^ k * (1 - z * Complex.exp (-(t : ℂ))) ^ (k + 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hpow]
  field_simp [ht]
  ring

private lemma iteratedDeriv_inv_one_sub_mul_exp_neg {z : ℂ} (k : ℕ) {t : ℝ}
    (ht : 1 - z * Complex.exp (-(t : ℂ)) ≠ 0) :
    iteratedDeriv k (fun u : ℝ ↦ (1 - z * Complex.exp (-(u : ℂ)))⁻¹) t =
      (lerchDerivPoly k).eval (z * Complex.exp (-(t : ℂ))) /
        (1 - z * Complex.exp (-(t : ℂ))) ^ (k + 1) := by
  induction k generalizing t with
  | zero => simp [lerchDerivPoly]
  | succ k ih =>
    have hopen : IsOpen {u : ℝ | 1 - z * Complex.exp (-(u : ℂ)) ≠ 0} :=
      isOpen_ne.preimage (by fun_prop)
    have hderiv_eq :
        deriv (iteratedDeriv k (fun u : ℝ ↦ (1 - z * Complex.exp (-(u : ℂ)))⁻¹)) =ᶠ[𝓝 t]
          fun u : ℝ ↦
            (lerchDerivPoly (k + 1)).eval (z * Complex.exp (-(u : ℂ))) /
              (1 - z * Complex.exp (-(u : ℂ))) ^ (k + 2) := by
      filter_upwards [hopen.mem_nhds ht] with u hu
      have hev_u : iteratedDeriv k (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) =ᶠ[𝓝 u]
          fun x : ℝ ↦
            (lerchDerivPoly k).eval (z * Complex.exp (-(x : ℂ))) /
              (1 - z * Complex.exp (-(x : ℂ))) ^ (k + 1) := by
        filter_upwards [hopen.mem_nhds hu] with x hx
        exact ih hx
      rw [hev_u.deriv_eq, (hasDerivAt_lerchDerivPoly_quot z k hu).deriv]
    rw [iteratedDeriv_succ, hderiv_eq.self_of_nhds]

private lemma contDiffAt_lerchKernel {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (v : ℂ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ k (lerchKernel z v) t := by
  have hof : ContDiff ℝ k Complex.ofReal := Complex.ofRealCLM.contDiff
  have hfun : lerchKernel z v = (fun u : ℝ ↦ Complex.exp (-v * (u : ℂ))) *
      fun u : ℝ ↦ (1 - z * Complex.exp (-(u : ℂ)))⁻¹ := by
    ext u; simp [lerchKernel, div_eq_mul_inv]
  rw [hfun]
  exact (Complex.contDiff_exp.comp (contDiff_const.mul hof)).contDiffAt.mul
    ((contDiff_const.sub (contDiff_const.mul
      (Complex.contDiff_exp.comp hof.neg))).contDiffAt.inv
      (one_sub_mul_exp_neg_ne_zero hz ht))

private lemma differentiableAt_iteratedDeriv_lerchKernel {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (v : ℂ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (iteratedDeriv k (lerchKernel z v)) t := by
  have hopen : IsOpen {u : ℝ | 1 - z * Complex.exp (-(u : ℂ)) ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  have hof : ContDiff ℝ k Complex.ofReal := Complex.ofRealCLM.contDiff
  have hev : iteratedDeriv k (lerchKernel z v) =ᶠ[𝓝 t] fun u : ℝ ↦
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℂ) * ((-v) ^ i * Complex.exp (-v * (u : ℂ))) *
          ((lerchDerivPoly (k - i)).eval (z * Complex.exp (-(u : ℂ))) /
            (1 - z * Complex.exp (-(u : ℂ))) ^ (k - i + 1)) := by
    filter_upwards [hopen.mem_nhds (one_sub_mul_exp_neg_ne_zero hz ht.le)] with u hu
    have hfun_eq : (fun x : ℝ ↦ Complex.exp (-v * (x : ℂ))) *
        (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) = lerchKernel z v := by
      ext x; simp [lerchKernel, div_eq_mul_inv]
    have he_cd : ContDiffAt ℝ k (fun x : ℝ ↦ Complex.exp (-v * (x : ℂ))) u :=
      (Complex.contDiff_exp.comp (contDiff_const.mul hof)).contDiffAt
    have hg_cd : ContDiffAt ℝ k (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) u :=
      (contDiff_const.sub (contDiff_const.mul
        (Complex.contDiff_exp.comp hof.neg))).contDiffAt.inv hu
    rw [← hfun_eq, iteratedDeriv_mul he_cd hg_cd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_cexp_const_mul_ofReal,
      iteratedDeriv_inv_one_sub_mul_exp_neg (k - i) hu]
  have h1t : 1 - z * Complex.exp (-(t : ℂ)) ≠ 0 := one_sub_mul_exp_neg_ne_zero hz ht.le
  have hdiff_sum : DifferentiableAt ℝ (fun u : ℝ ↦
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℂ) * ((-v) ^ i * Complex.exp (-v * (u : ℂ))) *
          ((lerchDerivPoly (k - i)).eval (z * Complex.exp (-(u : ℂ))) /
            (1 - z * Complex.exp (-(u : ℂ))) ^ (k - i + 1))) t := by
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    have hpoly : DifferentiableAt ℝ
        (fun u : ℝ ↦ (lerchDerivPoly (k - i)).eval (z * Complex.exp (-(u : ℂ)))) t :=
      ((hasDerivAt_polynomial_eval (lerchDerivPoly (k - i)) _).differentiableAt.restrictScalars
        ℝ).comp t (by fun_prop)
    fun_prop (disch := exact pow_ne_zero (k - i + 1) h1t)
  exact hdiff_sum.congr_of_eventuallyEq hev

private lemma exists_ball_bound_iteratedDeriv_lerchKernel {z₀ : ℂ}
    (hz₀ : z₀ ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (v : ℂ) (m : ℕ) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ w ∈ Metric.ball z₀ δ, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv m (lerchKernel w v) t‖ ≤ M * Real.exp (-v.re * t) := by
  obtain ⟨δ, hδ, c, hc, hbound⟩ := exists_ball_one_sub_mul_exp_neg_lower_bound hz₀
  let R : ℝ := ‖z₀‖ + δ
  have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg z₀) hδ.le
  let polyBound : ℕ → ℝ := fun k ↦
    ∑ j ∈ (lerchDerivPoly k).support, ‖(lerchDerivPoly k).coeff j‖ * R ^ j
  let M : ℝ := ∑ k ∈ Finset.range (m + 1),
    (m.choose k : ℝ) * ‖v‖ ^ k * (polyBound (m - k) / c ^ (m - k + 1))
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ by
    have hp : 0 ≤ polyBound (m - k) := Finset.sum_nonneg fun j _ ↦ by positivity
    positivity
  refine ⟨δ, hδ, M, hM_nn, fun w hw t ht ↦ ?_⟩
  have hw_slit : w ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
    rintro ⟨r, hr, rfl⟩
    have hr1 : 1 ≤ r := Set.mem_Ici.mp hr
    have h3 := hbound (r : ℂ) hw (Real.log r) (Real.log_nonneg hr1)
    have h4 : 1 - (r : ℂ) * Complex.exp (-(Real.log r : ℝ)) = 0 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
        Real.exp_log (zero_lt_one.trans_le hr1), ← Complex.ofReal_mul,
        mul_inv_cancel₀ (zero_lt_one.trans_le hr1).ne', Complex.ofReal_one, sub_self]
    rw [h4, norm_zero] at h3; linarith
  have hw_norm : ‖w‖ ≤ R := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have htri := norm_add_le z₀ (w - z₀)
    rw [add_sub_cancel] at htri; exact htri.trans (by dsimp only [R]; linarith)
  have hof : ContDiff ℝ m Complex.ofReal := Complex.ofRealCLM.contDiff
  have hg_cd : ContDiffAt ℝ m (fun u : ℝ ↦ (1 - w * Complex.exp (-(u : ℂ)))⁻¹) t :=
    (contDiff_const.sub (contDiff_const.mul
      (Complex.contDiff_exp.comp hof.neg))).contDiffAt.inv
      (one_sub_mul_exp_neg_ne_zero hw_slit ht)
  have hleib := iteratedDeriv_mul
    (f := fun u : ℝ ↦ Complex.exp (-v * (u : ℂ)))
    (g := fun u : ℝ ↦ (1 - w * Complex.exp (-(u : ℂ)))⁻¹) (n := m) (x := t)
    (Complex.contDiff_exp.comp (contDiff_const.mul hof)).contDiffAt hg_cd
  have hfun_eq : (fun u : ℝ ↦ Complex.exp (-v * (u : ℂ))) *
      (fun u : ℝ ↦ (1 - w * Complex.exp (-(u : ℂ)))⁻¹) = lerchKernel w v := by
    ext u; simp [lerchKernel, div_eq_mul_inv]
  rw [← hfun_eq, hleib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [iteratedDeriv_cexp_const_mul_ofReal (-v) k,
    iteratedDeriv_inv_one_sub_mul_exp_neg (m - k) (one_sub_mul_exp_neg_ne_zero hw_slit ht)]
  simp only [norm_mul, norm_div, norm_natCast, norm_pow, norm_neg, Complex.norm_exp,
    show (-v * (t : ℂ)).re = -v.re * t by simp]
  have hw_exp_le : ‖w * Complex.exp (-(t : ℂ))‖ ≤ R := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    calc ‖w‖ * Real.exp (-t) ≤ R * 1 :=
          mul_le_mul hw_norm (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
            (Real.exp_pos _).le hR_nn
      _ = R := mul_one R
  have hpoly_le : ‖(lerchDerivPoly (m - k)).eval (w * Complex.exp (-(t : ℂ)))‖ ≤
      polyBound (m - k) := by
    rw [Polynomial.eval_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_exp_le j) (norm_nonneg _)
  have hden_ge : c ^ (m - k + 1) ≤ ‖1 - w * Complex.exp (-(t : ℂ))‖ ^ (m - k + 1) :=
    pow_le_pow_left₀ hc.le (hbound w hw t ht) (m - k + 1)
  have hquot_le : ‖(lerchDerivPoly (m - k)).eval (w * Complex.exp (-(t : ℂ)))‖ /
      ‖1 - w * Complex.exp (-(t : ℂ))‖ ^ (m - k + 1) ≤
      polyBound (m - k) / c ^ (m - k + 1) :=
    div_le_div₀ (Finset.sum_nonneg fun j _ ↦ by positivity) hpoly_le (pow_pos hc _) hden_ge
  calc (m.choose k : ℝ) * (‖v‖ ^ k * Real.exp (-v.re * t)) *
        (‖(lerchDerivPoly (m - k)).eval (w * Complex.exp (-(t : ℂ)))‖ /
          ‖1 - w * Complex.exp (-(t : ℂ))‖ ^ (m - k + 1))
      ≤ (m.choose k : ℝ) * (‖v‖ ^ k * Real.exp (-v.re * t)) *
          (polyBound (m - k) / c ^ (m - k + 1)) := by gcongr
    _ = (m.choose k : ℝ) * ‖v‖ ^ k * (polyBound (m - k) / c ^ (m - k + 1)) *
          Real.exp (-v.re * t) := by ring

private lemma exists_bound_iteratedDeriv_lerchKernel {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (v : ℂ) (m : ℕ) :
    ∃ M ≥ 0, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv m (lerchKernel z v) t‖ ≤ M * Real.exp (-v.re * t) := by
  obtain ⟨δ, hδ, M, hM, hbound⟩ := exists_ball_bound_iteratedDeriv_lerchKernel hz v m
  exact ⟨M, hM, hbound z (Metric.mem_ball_self hδ)⟩

private lemma integrableOn_lerchRegKernel {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re)
    {m : ℕ} (hm : 0 < (s + (m : ℂ)).re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv m (lerchKernel z v) t)
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨M, _, hbound⟩ := exists_bound_iteratedDeriv_lerchKernel hz v m
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv m (lerchKernel z v) t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at ht
    have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (s + (m : ℂ) - 1)) t :=
      Complex.continuousAt_ofReal_cpow_const t (s + (m : ℂ) - 1) (Or.inr ht.ne')
    have hd : ContinuousAt (iteratedDeriv m (lerchKernel z v)) t :=
      (differentiableAt_iteratedDeriv_lerchKernel hz v m ht).continuousAt
    exact (hcp.mul hd).continuousWithinAt
  have hdom : IntegrableOn (fun t : ℝ ↦ M * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-(v.re * t))))
      (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hm hv).const_mul M
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Set.mem_Ioi] at ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  calc t ^ ((s + (m : ℂ)).re - 1) * ‖iteratedDeriv m (lerchKernel z v) t‖
      ≤ t ^ ((s + (m : ℂ)).re - 1) * (M * Real.exp (-v.re * t)) :=
        mul_le_mul_of_nonneg_left (hbound t ht.le) (Real.rpow_nonneg ht.le _)
    _ = M * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-(v.re * t))) := by rw [neg_mul]; ring

private lemma tendsto_rpow_mul_exp_neg_mul_atTop {a r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ t ^ a * Real.exp (-r * t)) atTop (𝓝 0) := by
  obtain ⟨n, hn⟩ := exists_nat_ge a
  have hpow : Tendsto (fun u : ℝ ↦ u ^ n * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hmul : Tendsto (fun t : ℝ ↦ r * t) atTop atTop := tendsto_id.const_mul_atTop hr
  have hcomp : Tendsto (fun t : ℝ ↦ (r ^ (-n : ℤ)) * ((r * t) ^ n * Real.exp (-(r * t))))
      atTop (𝓝 0) := by simpa using (hpow.comp hmul).const_mul (r ^ (-n : ℤ))
  refine squeeze_zero_norm' ?_ hcomp
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  rw [Real.norm_of_nonneg (by positivity), mul_pow, ← mul_assoc,
    ← mul_assoc (r ^ (-n : ℤ)), ← zpow_natCast r n, ← zpow_add₀ hr.ne', neg_add_cancel,
    zpow_zero, one_mul, neg_mul]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le ht1 hn).trans_eq (Real.rpow_natCast t n))
    (Real.exp_pos _).le

private lemma iteratedDeriv_comp_ofReal {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (m : ℕ) {t : ℝ} (ht : (t : ℂ) ∈ U) :
    iteratedDeriv m (fun u : ℝ ↦ f (u : ℂ)) t = iteratedDeriv m f (t : ℂ) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have hopenR : IsOpen {u : ℝ | (u : ℂ) ∈ U} := Complex.continuous_ofReal.isOpen_preimage U hU
    have hderiv_eq : deriv (fun u : ℝ ↦ f (u : ℂ)) =ᶠ[𝓝 t] fun u : ℝ ↦ deriv f (u : ℂ) := by
      filter_upwards [hopenR.mem_nhds ht] with u hu
      have hdf : HasDerivAt f (deriv f (u : ℂ)) (u : ℂ) :=
        (hf.differentiableAt (hU.mem_nhds hu)).hasDerivAt
      have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      simpa [Function.comp_def] using (hdf.comp u hof).deriv
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq m, ih (hf.deriv hU), ← iteratedDeriv_succ']

/-! ### Exponential Differential Recurrence -/

/-- Differential-recurrence identity: for $w \in \mathbb{C}$ with $e^w \notin [1, \infty)$,
$s \in \mathbb{C}$, and $\mathrm{Re}(v) > 0$,
$\frac{\mathrm{d}}{\mathrm{d}w}\bigl(e^{w v}\Phi(e^w, s, v)\bigr) = e^{w v}\Phi(e^w, s - 1, v)$. -/
theorem hasDerivAt_exp_mul_lerchZeta_exp {w : ℂ}
    (hw : Complex.exp w ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (s : ℂ) {v : ℂ} (hv : 0 < v.re) :
    HasDerivAt (fun u ↦ Complex.exp (u * v) * lerchZeta (Complex.exp u) s v)
      (Complex.exp (w * v) * lerchZeta (Complex.exp w) (s - 1) v) w := by
  let m : ℕ := Nat.floor (max 0 (-(s - 1).re)) + 1
  have hm1 : 0 < (s - 1 + (m : ℂ)).re := by
    have hlt : max 0 (-(s - 1).re) < (m : ℝ) := by
      dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (max 0 (-(s - 1).re))
    simp only [add_re, sub_re, one_re, natCast_re] at *; linarith [le_max_right 0 (-(s.re - 1))]
  have hm : 0 < (s + (m : ℂ)).re := by
    have : (s + (m : ℂ)).re = (s - 1 + (m : ℂ)).re + 1 := by simp; ring
    linarith
  let ψ : ℂ → ℂ := fun ζ ↦ Complex.exp (ζ * v) / (1 - Complex.exp ζ)
  let U : Set ℂ := {ζ : ℂ | Complex.exp ζ ∉ Complex.ofReal '' Set.Ici (1 : ℝ)}
  have hU_open : IsOpen U := isOpen_compl_ofReal_image_Ici_one.preimage Complex.continuous_exp
  have hψ_diff : DifferentiableOn ℂ ψ U := fun ζ hζ ↦ by
    have h1 : 1 - Complex.exp ζ ≠ 0 := fun h ↦
      hζ ⟨1, le_rfl, by rw [Complex.ofReal_one]; exact sub_eq_zero.mp h⟩
    exact ((by fun_prop : DifferentiableAt ℂ (fun ξ ↦ Complex.exp (ξ * v)) ζ).div
      (by fun_prop) h1).differentiableWithinAt
  have hψ_iter_diff : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k ψ) U := by
    intro k; induction k with
    | zero => simpa only [iteratedDeriv_zero] using hψ_diff
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hU_open
  have hnotU : ∀ (u : ℂ), u ∈ U → ∀ {t : ℝ}, 0 ≤ t → u - (t : ℂ) ∈ U := by
    intro u hu t ht; rintro ⟨a, ha, ha_eq⟩
    have hexp_u : Complex.exp u = ((a * Real.exp t : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_exp, ha_eq, ← Complex.exp_add, sub_add_cancel]
    exact hu ⟨a * Real.exp t,
      one_le_mul_of_one_le_of_one_le (Set.mem_Ici.mp ha) (Real.one_le_exp ht), hexp_u.symm⟩
  have hψ_ker : ∀ (u : ℂ), u ∈ U → ∀ (t : ℝ), 0 ≤ t → ∀ k : ℕ,
      iteratedDeriv k ψ (u - (t : ℂ)) =
        (-1 : ℂ) ^ k *
          (Complex.exp (u * v) * iteratedDeriv k (lerchKernel (Complex.exp u) v) t) := by
    intro u hu t ht k
    let V : Set ℂ := {ζ : ℂ | u - ζ ∈ U}
    have hV_open : IsOpen V := hU_open.preimage (continuous_const.sub continuous_id)
    have htV : (t : ℂ) ∈ V := by dsimp only [V]; rw [Set.mem_ofPred_eq]; exact hnotU u hu ht
    have hcomp_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ ψ (u - ζ)) V :=
      hψ_diff.comp (differentiable_const u |>.sub differentiable_id).differentiableOn fun _ h ↦ h
    have hreal_eq : (fun x : ℝ ↦ ψ (u - (x : ℂ))) =ᶠ[𝓝 t]
        fun x : ℝ ↦ Complex.exp (u * v) * lerchKernel (Complex.exp u) v x := by
      have hopenR : IsOpen {x : ℝ | (x : ℂ) ∈ V} :=
        Complex.continuous_ofReal.isOpen_preimage V hV_open
      filter_upwards [hopenR.mem_nhds htV] with x _
      dsimp only [ψ, lerchKernel]
      have hexp1 : Complex.exp ((u - (x : ℂ)) * v) =
          Complex.exp (u * v) * Complex.exp (-v * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hexp2 : Complex.exp (u - (x : ℂ)) = Complex.exp u * Complex.exp (-(x : ℂ)) := by
        rw [← Complex.exp_add, sub_eq_add_neg]
      rw [hexp1, hexp2, mul_div_assoc]
    have h1 := iteratedDeriv_comp_ofReal hV_open hcomp_diff k htV
    have h2 := congr_fun (iteratedDeriv_comp_const_sub k ψ u) (t : ℂ)
    rw [hreal_eq.iteratedDeriv_eq k] at h1
    simp only [← smul_eq_mul, iteratedDeriv_fun_const_smul_field] at h1
    calc iteratedDeriv k ψ (u - (t : ℂ))
        = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * iteratedDeriv k ψ (u - (t : ℂ))) := by
            rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      _ = (-1 : ℂ) ^ k *
            (Complex.exp (u * v) * iteratedDeriv k (lerchKernel (Complex.exp u) v) t) := by
            congr 1; simpa [smul_eq_mul] using h2.symm.trans h1.symm
  obtain ⟨δ, hδ, M₁, _, hbound₁⟩ := exists_ball_bound_iteratedDeriv_lerchKernel hw v (m + 1)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open w hw
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.continuousAt_iff.mp Complex.continuous_exp.continuousAt δ hδ
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hball_U : ∀ u ∈ Metric.ball w r, u ∈ U :=
    fun _ hu ↦ hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hu)
  have hball_δ : ∀ u ∈ Metric.ball w r, Complex.exp u ∈ Metric.ball (Complex.exp w) δ :=
    fun _ hu ↦ hr₂_ball (Metric.ball_subset_ball (min_le_right _ _) hu)
  let C : ℝ := Real.exp ((‖w‖ + r) * ‖v‖) * M₁
  let F : ℂ → ℝ → ℂ := fun u t ↦ (t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv m ψ (u - (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun u t ↦
    (t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv (m + 1) ψ (u - (t : ℂ))
  have hd_psi_at : ∀ {ζ : ℂ}, ζ ∈ U →
      HasDerivAt (iteratedDeriv m ψ) (iteratedDeriv (m + 1) ψ ζ) ζ := by
    intro ζ hζ; rw [iteratedDeriv_succ (n := m)]
    exact ((hψ_iter_diff m).differentiableAt (hU_open.mem_nhds hζ)).hasDerivAt
  have hF_meas : ∀ᶠ u in 𝓝 w,
      AEStronglyMeasurable (F u) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds w hr] with u hu
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at ht
    have hcp := Complex.continuousAt_ofReal_cpow_const t (s + (m : ℂ) - 1) (Or.inr ht.ne')
    have hsub : ContinuousAt (fun x : ℝ ↦ u - (x : ℂ)) t :=
      continuousAt_const.sub Complex.continuous_ofReal.continuousAt
    have hd_cont : ContinuousAt (fun x : ℝ ↦ iteratedDeriv m ψ (u - (x : ℂ))) t :=
      ContinuousAt.comp (g := iteratedDeriv m ψ) (f := fun x : ℝ ↦ u - (x : ℂ)) (x := t)
        ((hψ_iter_diff m).differentiableAt
          (hU_open.mem_nhds (hnotU u (hball_U u hu) ht.le))).continuousAt hsub
    exact (hcp.mul hd_cont).continuousWithinAt
  have hF_int : Integrable (F w) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hint0 : Integrable (fun t : ℝ ↦ ((-1 : ℂ) ^ m * Complex.exp (w * v)) *
        ((t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv m (lerchKernel (Complex.exp w) v) t))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (integrableOn_lerchRegKernel hw hv hm).const_mul ((-1 : ℂ) ^ m * Complex.exp (w * v))
    refine hint0.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    dsimp only [F]; rw [hψ_ker w hw t (Set.mem_Ioi.mp ht).le m]; ring
  have hF'_meas : AEStronglyMeasurable (F' w) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at ht
    have hcp := Complex.continuousAt_ofReal_cpow_const t (s + (m : ℂ) - 1) (Or.inr ht.ne')
    have hsub : ContinuousAt (fun x : ℝ ↦ w - (x : ℂ)) t :=
      continuousAt_const.sub Complex.continuous_ofReal.continuousAt
    have hd_cont : ContinuousAt (fun x : ℝ ↦ iteratedDeriv (m + 1) ψ (w - (x : ℂ))) t :=
      ContinuousAt.comp (g := iteratedDeriv (m + 1) ψ) (f := fun x : ℝ ↦ w - (x : ℂ)) (x := t)
        ((hψ_iter_diff (m + 1)).differentiableAt
          (hU_open.mem_nhds (hnotU w hw ht.le))).continuousAt hsub
    exact (hcp.mul hd_cont).continuousWithinAt
  have hdom_int : Integrable (fun t : ℝ ↦ C * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-(v.re * t))))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hm hv).const_mul C
  have h_le : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ u ∈ Metric.ball w r,
      ‖F' u t‖ ≤ C * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-(v.re * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
    rw [Set.mem_Ioi] at ht; dsimp only [F']
    rw [hψ_ker u (hball_U u hu) t ht.le (m + 1), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, norm_mul, Complex.norm_exp]
    have hu_norm : ‖u‖ ≤ ‖w‖ + r := by
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have htri := norm_add_le w (u - w); rw [add_sub_cancel] at htri; linarith
    have hexp_uv : Real.exp (u * v).re ≤ Real.exp ((‖w‖ + r) * ‖v‖) := by
      refine Real.exp_le_exp.mpr ?_
      calc (u * v).re ≤ ‖u * v‖ := Complex.re_le_norm (u * v)
        _ = ‖u‖ * ‖v‖ := norm_mul u v
        _ ≤ (‖w‖ + r) * ‖v‖ := mul_le_mul_of_nonneg_right hu_norm (norm_nonneg v)
    have hb1 := hbound₁ (Complex.exp u) (hball_δ u hu) t ht.le
    calc t ^ ((s + (m : ℂ)).re - 1) * (Real.exp (u * v).re *
          ‖iteratedDeriv (m + 1) (lerchKernel (Complex.exp u) v) t‖)
        ≤ t ^ ((s + (m : ℂ)).re - 1) *
            (Real.exp ((‖w‖ + r) * ‖v‖) * (M₁ * Real.exp (-v.re * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexp_uv hb1 (norm_nonneg _)
            (Real.exp_pos _).le) (Real.rpow_nonneg ht.le _)
      _ = C * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-(v.re * t))) := by
          dsimp only [C]; rw [neg_mul]; ring
  have hderiv : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ u ∈ Metric.ball w r,
      HasDerivAt (fun ζ : ℂ ↦ F ζ t) (F' u t) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
    rw [Set.mem_Ioi] at ht
    have hd_sub : HasDerivAt (fun ζ : ℂ ↦ ζ - (t : ℂ)) 1 u := (hasDerivAt_id u).sub_const (t : ℂ)
    simpa [F, F'] using
      ((hd_psi_at (hnotU u (hball_U u hu) ht.le)).comp u hd_sub).const_mul
        ((t : ℂ) ^ (s + (m : ℂ) - 1))
  obtain ⟨_, hI⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w hr)
    hF_meas hF_int hF'_meas h_le hdom_int hderiv
  have hker_w_fn : ∀ u : ℂ,
      (fun x : ℝ ↦ Complex.exp (-v * (x : ℂ)) / (1 - Complex.exp u * Complex.exp (-(x : ℂ)))) =
        lerchKernel (Complex.exp u) v := fun _ ↦ rfl
  have hev_lhs :
      (fun u ↦ Complex.exp (u * v) * lerchZeta (Complex.exp u) s v) =ᶠ[𝓝 w]
        fun u ↦ (Complex.Gamma (s + (m : ℂ)))⁻¹ * ∫ t in Set.Ioi (0 : ℝ), F u t := by
    filter_upwards [Metric.ball_mem_nhds w hr] with u hu
    rw [lerchZeta_eq_regIntegral_of_add_pos (hball_U u hu) hv hm, hker_w_fn]
    have hint_eq : (∫ t in Set.Ioi (0 : ℝ), F u t) =
        (-1 : ℂ) ^ m * Complex.exp (u * v) *
          ∫ t in Set.Ioi (0 : ℝ),
            (t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv m (lerchKernel (Complex.exp u) v) t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      dsimp only [F]; rw [hψ_ker u (hball_U u hu) t (Set.mem_Ioi.mp ht).le m]; ring
    rw [hint_eq, div_eq_mul_inv]; ring
  have hderiv_lhs := (hI.const_mul (Complex.Gamma (s + (m : ℂ)))⁻¹).congr_of_eventuallyEq hev_lhs
  let G : ℝ → ℂ := fun t ↦ if t = 0 then 0 else
    (t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv m ψ (w - (t : ℂ))
  let G' : ℝ → ℂ := fun t ↦
    (s + (m : ℂ) - 1) * ((t : ℂ) ^ (s + (m : ℂ) - 2) * iteratedDeriv m ψ (w - (t : ℂ))) - F' w t
  obtain ⟨M₀, _, hbound₀⟩ := exists_bound_iteratedDeriv_lerchKernel hw v m
  have hG_zero : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C₀ : ℝ := Real.exp (w * v).re * M₀
    have hpow : Tendsto (fun t : ℝ ↦ C₀ * t ^ (s - 1 + (m : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ C₀ * t ^ (s - 1 + (m : ℂ)).re) (𝓝 (0 : ℝ)) (𝓝 0) := by
        convert (continuous_const.mul (Real.continuous_rpow_const hm1.le)).tendsto (0 : ℝ) using 1
        dsimp only [Pi.mul_apply]; rw [Real.zero_rpow hm1.ne', mul_zero]
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [G, ht.ne', ↓reduceIte, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.sub_re, Complex.one_re, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      Real.norm_of_nonneg (norm_nonneg _)]
    rw [hψ_ker w hw t ht.le m, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
      Complex.norm_exp, show (s + (m : ℂ)).re - 1 = (s - 1 + (m : ℂ)).re by simp; ring]
    calc t ^ (s - 1 + (m : ℂ)).re *
          (Real.exp (w * v).re * ‖iteratedDeriv m (lerchKernel (Complex.exp w) v) t‖)
        ≤ t ^ (s - 1 + (m : ℂ)).re * (Real.exp (w * v).re * (M₀ * Real.exp (-v.re * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound₀ t ht.le)
            (Real.exp_pos _).le) (Real.rpow_nonneg ht.le _)
      _ ≤ t ^ (s - 1 + (m : ℂ)).re * (Real.exp (w * v).re * (M₀ * 1)) := by
          gcongr; exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) ht.le)
      _ = C₀ * t ^ (s - 1 + (m : ℂ)).re := by dsimp only [C₀]; ring
  have hG_top : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C₀ : ℝ := Real.exp (w * v).re * M₀
    have hre_eq : (s + (m : ℂ)).re - 1 = s.re + (m : ℝ) - 1 := by simp
    have hlim : Tendsto (fun t : ℝ ↦ C₀ * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-v.re * t)))
        atTop (𝓝 0) := by
      simpa [hre_eq, neg_mul] using
        (tendsto_rpow_mul_exp_neg_mul_atTop (a := (s + (m : ℂ)).re - 1) hv).const_mul C₀
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [G, ht.ne', ↓reduceIte, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.sub_re, Complex.one_re, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      Real.norm_of_nonneg (norm_nonneg _)]
    rw [hψ_ker w hw t ht.le m, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
      Complex.norm_exp]
    calc t ^ ((s + (m : ℂ)).re - 1) *
          (Real.exp (w * v).re * ‖iteratedDeriv m (lerchKernel (Complex.exp w) v) t‖)
        ≤ t ^ ((s + (m : ℂ)).re - 1) * (Real.exp (w * v).re * (M₀ * Real.exp (-v.re * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound₀ t ht.le)
            (Real.exp_pos _).le) (Real.rpow_nonneg ht.le _)
      _ = C₀ * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-v.re * t)) := by dsimp only [C₀]; ring
  have hG_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt G (G' t) t := by
    intro t ht; rw [Set.mem_Ioi] at ht
    have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hcp : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (s + (m : ℂ) - 1))
        ((s + (m : ℂ) - 1) * (t : ℂ) ^ (s + (m : ℂ) - 2)) t := by
      have h1 := ((HasDerivAt.cpow_const (hasDerivAt_id (t : ℂ))
        (Or.inl (by simpa using ht)) (c := s + (m : ℂ) - 1)).comp t hof)
      have h1' : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (s + (m : ℂ) - 1))
          ((s + (m : ℂ) - 1) * (t : ℂ) ^ (s + (m : ℂ) - 1 - 1) * 1 * 1) t := h1
      exact h1'.congr_deriv
        (by rw [mul_one, mul_one, show s + (m : ℂ) - 1 - 1 = s + (m : ℂ) - 2 by ring])
    have hd_sub : HasDerivAt (fun x : ℝ ↦ w - (x : ℂ)) (-1) t := by
      convert (hasDerivAt_const t w).sub hof using 1; simp
    have hd_comp : HasDerivAt (fun x : ℝ ↦ iteratedDeriv m ψ (w - (x : ℂ)))
        (-iteratedDeriv (m + 1) ψ (w - (t : ℂ))) t := by
      simpa [Function.comp_def] using (hd_psi_at (hnotU w hw ht.le)).comp t hd_sub
    have hprod := hcp.mul hd_comp
    have hev : (fun x : ℝ ↦ (x : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv m ψ (w - (x : ℂ))) =ᶠ[𝓝 t]
        G := by filter_upwards [Ioi_mem_nhds ht] with x hx; simp [G, hx.ne']
    refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    dsimp only [G', F']; ring
  have hint_G1 : IntegrableOn
      (fun t : ℝ ↦
        (s + (m : ℂ) - 1) * ((t : ℂ) ^ (s + (m : ℂ) - 2) * iteratedDeriv m ψ (w - (t : ℂ))))
      (Set.Ioi (0 : ℝ)) := by
    have hbase := (integrableOn_lerchRegKernel (s := s - 1) hw hv hm1).const_mul
      ((s + (m : ℂ) - 1) * ((-1 : ℂ) ^ m * Complex.exp (w * v)))
    refine hbase.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    dsimp only; rw [hψ_ker w hw t (Set.mem_Ioi.mp ht).le m]
    have hpow : (t : ℂ) ^ (s - 1 + (m : ℂ) - 1) = (t : ℂ) ^ (s + (m : ℂ) - 2) := by
      congr 1; ring
    rw [hpow]; ring
  have hint_G2 : IntegrableOn (F' w) (Set.Ioi (0 : ℝ)) := by
    have hbase := (integrableOn_lerchRegKernel (s := s - 1) hw hv (m := m + 1) (by
      have : (s - 1 + ((m + 1 : ℕ) : ℂ)).re = (s - 1 + (m : ℂ)).re + 1 := by simp; ring
      linarith)).const_mul ((-1 : ℂ) ^ (m + 1) * Complex.exp (w * v))
    refine hbase.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    dsimp only [F']; rw [hψ_ker w hw t (Set.mem_Ioi.mp ht).le (m + 1)]
    have hpow : (t : ℂ) ^ (s - 1 + ((m + 1 : ℕ) : ℂ) - 1) = (t : ℂ) ^ (s + (m : ℂ) - 1) := by
      congr 1; push_cast; ring
    rw [hpow]; ring
  have hG_cont : ContinuousWithinAt G (Set.Ici (0 : ℝ)) 0 :=
    continuousWithinAt_Ioi_iff_Ici.mp
      (by rw [ContinuousWithinAt, show G 0 = 0 by simp [G]]; exact hG_zero)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv
    (hint_G1.sub hint_G2) hG_top
  simp only [G, ↓reduceIte, sub_zero] at hftc
  rw [integral_sub hint_G1 hint_G2, integral_const_mul] at hftc
  have hint_eq' : (∫ t in Set.Ioi (0 : ℝ), F' w t) =
      (s + (m : ℂ) - 1) *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (m : ℂ) - 2) * iteratedDeriv m ψ (w - (t : ℂ)) := by
    linear_combination -hftc
  have hsm1_ne : s - 1 + (m : ℂ) ≠ 0 := fun h ↦ by simp [h] at hm1
  have hgam : Complex.Gamma (s + (m : ℂ)) =
      (s - 1 + (m : ℂ)) * Complex.Gamma (s - 1 + (m : ℂ)) := by
    have heq : s + (m : ℂ) = (s - 1 + (m : ℂ)) + 1 := by ring
    rw [heq, Complex.Gamma_add_one _ hsm1_ne]
  refine hderiv_lhs.congr_deriv ?_
  rw [hint_eq', hgam, lerchZeta_eq_regIntegral_of_add_pos hw hv hm1, hker_w_fn]
  have hint_rhs : (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s + (m : ℂ) - 2) * iteratedDeriv m ψ (w - (t : ℂ))) =
      (-1 : ℂ) ^ m * Complex.exp (w * v) *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1 + (m : ℂ) - 1) * iteratedDeriv m (lerchKernel (Complex.exp w) v) t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [hψ_ker w hw t (Set.mem_Ioi.mp ht).le m]
    have hpow : (t : ℂ) ^ (s + (m : ℂ) - 2) = (t : ℂ) ^ (s - 1 + (m : ℂ) - 1) := by
      congr 1; ring
    rw [hpow]; ring
  rw [hint_rhs, show s + (m : ℂ) - 1 = s - 1 + (m : ℂ) by ring, mul_inv, div_eq_mul_inv]
  field_simp [hsm1_ne]

/-! ### Third-Argument Partial Derivative -/

private lemma iteratedDeriv_lerchKernel_eq_sum {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (u : ℂ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv m (lerchKernel z u) t =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * ((-u) ^ i * Complex.exp (-u * (t : ℂ))) *
          iteratedDeriv (m - i) (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) t := by
  have hof : ContDiff ℝ m Complex.ofReal := Complex.ofRealCLM.contDiff
  have hg_cd : ContDiffAt ℝ m (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) t :=
    (contDiff_const.sub (contDiff_const.mul
      (Complex.contDiff_exp.comp hof.neg))).contDiffAt.inv
      (one_sub_mul_exp_neg_ne_zero hz ht)
  have hfun_eq : (fun x : ℝ ↦ Complex.exp (-u * (x : ℂ))) *
      (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) = lerchKernel z u := by
    ext x; simp [lerchKernel, div_eq_mul_inv]
  have he_cd : ContDiffAt ℝ m (fun x : ℝ ↦ Complex.exp (-u * (x : ℂ))) t :=
    (Complex.contDiff_exp.comp (contDiff_const.mul hof)).contDiffAt
  change iteratedDeriv m ((fun x : ℝ ↦ Complex.exp (-u * (x : ℂ))) *
      (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹)) t = _
  rw [iteratedDeriv_mul he_cd hg_cd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_cexp_const_mul_ofReal (-u) i]

private lemma iteratedDeriv_neg_mul_lerchKernel {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (u : ℂ) {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv m (fun x : ℝ ↦ -(x : ℂ) * lerchKernel z u x) t =
      -(t : ℂ) * iteratedDeriv m (lerchKernel z u) t -
        (m : ℂ) * iteratedDeriv (m - 1) (lerchKernel z u) t := by
  have hf : ContDiffAt ℝ m (fun x : ℝ ↦ -(x : ℂ)) t :=
    Complex.ofRealCLM.contDiff.neg.contDiffAt
  have hg : ContDiffAt ℝ m (lerchKernel z u) t := contDiffAt_lerchKernel hz u m ht
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  change iteratedDeriv m ((fun x : ℝ ↦ -(x : ℂ)) * lerchKernel z u) t = _
  rw [iteratedDeriv_mul hf hg, Finset.sum_range_succ', hm_eq, Finset.sum_range_succ']
  have hzero : ∀ i ∈ Finset.range (m - 1),
      ((m - 1 + 1).choose (i + 1 + 1) : ℂ) *
        iteratedDeriv (i + 1 + 1) (fun x : ℝ ↦ -(x : ℂ)) t *
        iteratedDeriv (m - 1 + 1 - (i + 1 + 1)) (lerchKernel z u) t = 0 := by
    intro i _
    have h1 : iteratedDeriv 1 (fun x : ℝ ↦ -(x : ℂ)) = fun _ ↦ (-1 : ℂ) := by
      ext x; rw [iteratedDeriv_one]; exact Complex.ofRealCLM.hasDerivAt.neg.deriv
    have h2 : deriv (deriv (fun x : ℝ ↦ -(x : ℂ))) = 0 := by
      have h1' : deriv (fun x : ℝ ↦ -(x : ℂ)) = fun _ ↦ (-1 : ℂ) := by
        simpa [iteratedDeriv_one] using h1
      rw [h1']; ext x; simp
    have hd2 : iteratedDeriv (i + 1 + 1) (fun x : ℝ ↦ -(x : ℂ)) = 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', h2]; ext x; simp
    rw [hd2]; simp
  rw [Finset.sum_eq_zero hzero, zero_add, Nat.choose_one_right, Nat.choose_zero_right,
    iteratedDeriv_zero, Nat.sub_zero]
  have hd1 : iteratedDeriv (0 + 1) (fun x : ℝ ↦ -(x : ℂ)) t = -1 := by
    rw [zero_add, iteratedDeriv_one]; exact Complex.ofRealCLM.hasDerivAt.neg.deriv
  rw [hd1]
  have hsub : m - 1 + 1 - (0 + 1) = m - 1 := by omega
  rw [hsub, ← hm_eq]
  ring

private lemma hasDerivAt_iteratedDeriv_lerchKernel_right {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (v : ℂ) {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u : ℂ ↦ iteratedDeriv m (lerchKernel z u) t)
      (-(t : ℂ) * iteratedDeriv m (lerchKernel z v) t -
        (m : ℂ) * iteratedDeriv (m - 1) (lerchKernel z v) t) v := by
  have heq : (fun u : ℂ ↦ iteratedDeriv m (lerchKernel z u) t) =
      fun u : ℂ ↦ ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * ((-u) ^ i * Complex.exp (-u * (t : ℂ))) *
          iteratedDeriv (m - i) (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) t :=
    funext fun u ↦ iteratedDeriv_lerchKernel_eq_sum hz u m ht
  rw [heq]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      HasDerivAt
        (fun u : ℂ ↦
          (m.choose i : ℂ) * ((-u) ^ i * Complex.exp (-u * (t : ℂ))) *
            iteratedDeriv (m - i) (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) t)
        (iteratedDeriv (m - i) (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) t *
          ((m.choose i : ℂ) *
            (-(i : ℂ) * (-v) ^ (i - 1) * Complex.exp (-v * (t : ℂ)) +
              (-v) ^ i * (-(t : ℂ) * Complex.exp (-v * (t : ℂ)))))) v := by
    intro i _
    have hneg : HasDerivAt (fun u : ℂ ↦ -u) (-1) v := (hasDerivAt_id v).neg
    have hpow : HasDerivAt (fun u : ℂ ↦ (-u) ^ i) (-(i : ℂ) * (-v) ^ (i - 1)) v := by
      convert hneg.pow i using 1; ring
    have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u * (t : ℂ)))
        (-(t : ℂ) * Complex.exp (-v * (t : ℂ))) v := by
      have h1 : HasDerivAt (fun u : ℂ ↦ -u * (t : ℂ)) (-(t : ℂ)) v := by
        simpa using hneg.mul_const (t : ℂ)
      simpa [mul_comm] using h1.cexp
    have hmul := ((hpow.mul hexp).const_mul (m.choose i : ℂ)).const_mul
      (iteratedDeriv (m - i) (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) t)
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · dsimp only [Pi.mul_apply]; ring
    · ring
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  have hof : ContDiff ℝ m Complex.ofReal := Complex.ofRealCLM.contDiff
  have hg_cd : ContDiffAt ℝ m (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) t :=
    (contDiff_const.sub (contDiff_const.mul
      (Complex.contDiff_exp.comp hof.neg))).contDiffAt.inv
      (one_sub_mul_exp_neg_ne_zero hz ht)
  have hf_cd : ContDiffAt ℝ m (fun x : ℝ ↦ -(x : ℂ) * Complex.exp (-v * (x : ℂ))) t :=
    Complex.ofRealCLM.contDiff.neg.contDiffAt.mul
      (Complex.contDiff_exp.comp (contDiff_const.mul hof)).contDiffAt
  have hfun_prod : (fun x : ℝ ↦ -(x : ℂ) * Complex.exp (-v * (x : ℂ))) *
      (fun x : ℝ ↦ (1 - z * Complex.exp (-(x : ℂ)))⁻¹) =
      fun x : ℝ ↦ -(x : ℂ) * lerchKernel z v x := by
    ext x; simp [lerchKernel, div_eq_mul_inv, mul_assoc]
  rw [← iteratedDeriv_neg_mul_lerchKernel hz v hm ht, ← hfun_prod, iteratedDeriv_mul hf_cd hg_cd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hderiv_v : deriv (fun u : ℂ ↦ (-u) ^ i * Complex.exp (-u * (t : ℂ))) v =
      -(i : ℂ) * (-v) ^ (i - 1) * Complex.exp (-v * (t : ℂ)) +
        (-v) ^ i * (-(t : ℂ) * Complex.exp (-v * (t : ℂ))) := by
    have hneg : HasDerivAt (fun u : ℂ ↦ -u) (-1) v := (hasDerivAt_id v).neg
    have hpow : HasDerivAt (fun u : ℂ ↦ (-u) ^ i) (-(i : ℂ) * (-v) ^ (i - 1)) v := by
      convert hneg.pow i using 1; ring
    have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u * (t : ℂ)))
        (-(t : ℂ) * Complex.exp (-v * (t : ℂ))) v := by
      have h1 : HasDerivAt (fun u : ℂ ↦ -u * (t : ℂ)) (-(t : ℂ)) v := by
        simpa using hneg.mul_const (t : ℂ)
      simpa [mul_comm] using h1.cexp
    exact (hpow.mul hexp).deriv
  have hiter_neg : iteratedDeriv i (fun x : ℝ ↦ -(x : ℂ) * Complex.exp (-v * (x : ℂ))) t =
      -(i : ℂ) * (-v) ^ (i - 1) * Complex.exp (-v * (t : ℂ)) +
        (-v) ^ i * (-(t : ℂ) * Complex.exp (-v * (t : ℂ))) := by
    cases i with
    | zero => simp
    | succ i =>
      cases i with
      | zero =>
        have h1 : HasDerivAt (fun x : ℝ ↦ -(x : ℂ) * Complex.exp (-v * (x : ℂ)))
            (-1 * Complex.exp (-v * (t : ℂ)) + -(t : ℂ) * (-v * Complex.exp (-v * (t : ℂ)))) t := by
          have hd1 : HasDerivAt (fun x : ℝ ↦ -(x : ℂ)) (-1) t := Complex.ofRealCLM.hasDerivAt.neg
          have hd2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-v * (x : ℂ)))
              (-v * Complex.exp (-v * (t : ℂ))) t := by
            have hlin : HasDerivAt (fun x : ℝ ↦ -v * (x : ℂ)) (-v) t := by
              simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-v)
            simpa [mul_comm] using hlin.cexp
          exact hd1.mul hd2
        rw [iteratedDeriv_one, h1.deriv]; simp; ring
      | succ i =>
        have hf0 : ContDiffAt ℝ (i + 1 + 1) (fun x : ℝ ↦ -(x : ℂ)) t :=
          Complex.ofRealCLM.contDiff.neg.contDiffAt
        have hg0 : ContDiffAt ℝ (i + 1 + 1) (fun x : ℝ ↦ Complex.exp (-v * (x : ℂ))) t :=
          (Complex.contDiff_exp.comp
            (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt
        change iteratedDeriv (i + 1 + 1)
          ((fun x : ℝ ↦ -(x : ℂ)) * (fun x : ℝ ↦ Complex.exp (-v * (x : ℂ)))) t = _
        rw [iteratedDeriv_mul hf0 hg0, Finset.sum_range_succ', Finset.sum_range_succ']
        have hz0 : ∀ j ∈ Finset.range (i + 1),
            ((i + 1 + 1).choose (j + 1 + 1) : ℂ) *
              iteratedDeriv (j + 1 + 1) (fun x : ℝ ↦ -(x : ℂ)) t *
              iteratedDeriv (i + 1 + 1 - (j + 1 + 1)) (fun x : ℝ ↦ Complex.exp (-v * (x : ℂ))) t =
              0 := by
          intro j _
          have h1 : iteratedDeriv 1 (fun x : ℝ ↦ -(x : ℂ)) = fun _ ↦ (-1 : ℂ) := by
            ext x; rw [iteratedDeriv_one]; exact Complex.ofRealCLM.hasDerivAt.neg.deriv
          have h2 : deriv (deriv (fun x : ℝ ↦ -(x : ℂ))) = 0 := by
            have h1' : deriv (fun x : ℝ ↦ -(x : ℂ)) = fun _ ↦ (-1 : ℂ) := by
              simpa [iteratedDeriv_one] using h1
            rw [h1']; ext x; simp
          have hd2 : iteratedDeriv (j + 1 + 1) (fun x : ℝ ↦ -(x : ℂ)) = 0 := by
            rw [iteratedDeriv_succ', iteratedDeriv_succ', h2]; ext x; simp
          rw [hd2]; simp
        rw [Finset.sum_eq_zero hz0, zero_add, Nat.choose_one_right, Nat.choose_zero_right,
          iteratedDeriv_zero, Nat.sub_zero, iteratedDeriv_cexp_const_mul_ofReal,
          iteratedDeriv_cexp_const_mul_ofReal]
        have hd1 : iteratedDeriv (0 + 1) (fun x : ℝ ↦ -(x : ℂ)) t = -1 := by
          rw [zero_add, iteratedDeriv_one]; exact Complex.ofRealCLM.hasDerivAt.neg.deriv
        rw [hd1]
        simp only [Nat.add_sub_cancel, pow_succ']
        push_cast
        ring
  rw [hiter_neg]
  ring

private lemma exists_ball_right_bound_iteratedDeriv_lerchKernel {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (v : ℂ) (hv : 0 < v.re) (k : ℕ) :
    ∃ C ≥ 0, ∀ u ∈ Metric.ball v (v.re / 2), ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv k (lerchKernel z u) t‖ ≤ C * Real.exp (-(v.re / 2) * t) := by
  obtain ⟨δ, hδ, c, hc, hbound⟩ := exists_ball_one_sub_mul_exp_neg_lower_bound hz
  let r : ℝ := v.re / 2
  have hr : 0 < r := half_pos hv
  let R : ℝ := ‖v‖ + r
  have hR : 0 ≤ R := add_nonneg (norm_nonneg v) hr.le
  let polyBound : ℕ → ℝ := fun j ↦
    ∑ i ∈ (lerchDerivPoly j).support, ‖(lerchDerivPoly j).coeff i‖ * ‖z‖ ^ i
  let C : ℝ := ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * R ^ j * (polyBound (k - j) / c ^ (k - j + 1))
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ by
    have hp : 0 ≤ polyBound (k - j) := Finset.sum_nonneg fun i _ ↦ by positivity
    positivity
  refine ⟨C, hC, fun u hu t ht ↦ ?_⟩
  have hu_norm : ‖u‖ ≤ R := by
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have htri := norm_add_le v (u - v); rw [add_sub_cancel] at htri
    dsimp only [R, r] at *; linarith
  have hu_re : r ≤ u.re := by
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hre := (abs_lt.mp ((Complex.abs_re_le_norm (u - v)).trans_lt hu)).1
    simp only [Complex.sub_re] at hre; dsimp only [r] at *; linarith
  rw [iteratedDeriv_lerchKernel_eq_sum hz u k ht]
  dsimp only [C]; rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [iteratedDeriv_inv_one_sub_mul_exp_neg (k - j) (one_sub_mul_exp_neg_ne_zero hz ht),
    norm_mul, norm_mul, norm_div, norm_natCast, norm_mul, norm_pow, norm_neg, Complex.norm_exp,
    norm_pow, show (-u * (t : ℂ)).re = -u.re * t by simp]
  have hexp_le : Real.exp (-u.re * t) ≤ Real.exp (-(v.re / 2) * t) :=
    Real.exp_le_exp.mpr (by dsimp only [r] at hu_re; nlinarith)
  have hz_exp : ‖z * Complex.exp (-(t : ℂ))‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    exact mul_le_of_le_one_right (norm_nonneg z) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hpoly_le : ‖(lerchDerivPoly (k - j)).eval (z * Complex.exp (-(t : ℂ)))‖ ≤
      polyBound (k - j) := by
    rw [Polynomial.eval_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_exp i) (norm_nonneg _)
  have hden_ge : c ^ (k - j + 1) ≤ ‖1 - z * Complex.exp (-(t : ℂ))‖ ^ (k - j + 1) :=
    pow_le_pow_left₀ hc.le (hbound z (Metric.mem_ball_self hδ) t ht) (k - j + 1)
  have hquot_le : ‖(lerchDerivPoly (k - j)).eval (z * Complex.exp (-(t : ℂ)))‖ /
      ‖1 - z * Complex.exp (-(t : ℂ))‖ ^ (k - j + 1) ≤
      polyBound (k - j) / c ^ (k - j + 1) :=
    div_le_div₀ (Finset.sum_nonneg fun i _ ↦ by positivity) hpoly_le (pow_pos hc _) hden_ge
  have hu_pow : ‖u‖ ^ j ≤ R ^ j := pow_le_pow_left₀ (norm_nonneg _) hu_norm j
  calc (k.choose j : ℝ) * (‖u‖ ^ j * Real.exp (-u.re * t)) *
        (‖(lerchDerivPoly (k - j)).eval (z * Complex.exp (-(t : ℂ)))‖ /
          ‖1 - z * Complex.exp (-(t : ℂ))‖ ^ (k - j + 1))
      ≤ (k.choose j : ℝ) * (R ^ j * Real.exp (-(v.re / 2) * t)) *
          (polyBound (k - j) / c ^ (k - j + 1)) := by gcongr
    _ = (k.choose j : ℝ) * R ^ j * (polyBound (k - j) / c ^ (k - j + 1)) *
          Real.exp (-(v.re / 2) * t) := by ring

/-- Derivative with respect to the third argument $v$: for $z \notin [1, \infty)$,
$s \in \mathbb{C}$, and $\mathrm{Re}(v) > 0$,
$\frac{\partial}{\partial v}\Phi(z, s, v) = -s\,\Phi(z, s + 1, v)$. -/
theorem hasDerivAt_lerchZeta_right {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (s : ℂ) {v : ℂ} (hv : 0 < v.re) :
    HasDerivAt (fun u ↦ lerchZeta z s u) (-s * lerchZeta z (s + 1) v) v := by
  let m : ℕ := Nat.floor (max 0 (-s.re)) + 1
  have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm : 0 < (s + (m : ℂ)).re := by
    have hlt : max 0 (-s.re) < (m : ℝ) := by
      dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (max 0 (-s.re))
    simp only [add_re, natCast_re]; linarith [le_max_right 0 (-s.re)]
  have hm1 : 0 < (s + 1 + (m : ℂ)).re := by
    have : (s + 1 + (m : ℂ)).re = (s + (m : ℂ)).re + 1 := by simp; ring
    linarith
  have hsm_ne : s + (m : ℂ) ≠ 0 := fun h ↦ by simp [h] at hm
  let r : ℝ := v.re / 2
  have hr : 0 < r := half_pos hv
  obtain ⟨C₀, _, hC₀⟩ := exists_ball_right_bound_iteratedDeriv_lerchKernel hz v hv (m - 1)
  obtain ⟨C₁, _, hC₁⟩ := exists_ball_right_bound_iteratedDeriv_lerchKernel hz v hv m
  let F : ℂ → ℝ → ℂ := fun u t ↦
    (t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv m (lerchKernel z u) t
  let F' : ℂ → ℝ → ℂ := fun u t ↦
    (t : ℂ) ^ (s + (m : ℂ) - 1) *
      (-(t : ℂ) * iteratedDeriv m (lerchKernel z u) t -
        (m : ℂ) * iteratedDeriv (m - 1) (lerchKernel z u) t)
  have hF_meas : ∀ᶠ u in 𝓝 v,
      AEStronglyMeasurable (F u) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds v hr] with u hu
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at ht
    have hcp := Complex.continuousAt_ofReal_cpow_const t (s + (m : ℂ) - 1) (Or.inr ht.ne')
    have hd := (differentiableAt_iteratedDeriv_lerchKernel hz u m ht).continuousAt
    exact (hcp.mul hd).continuousWithinAt
  have hF_int : Integrable (F v) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_lerchRegKernel hz hv hm
  have hF'_meas : AEStronglyMeasurable (F' v) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at ht
    have hcp := Complex.continuousAt_ofReal_cpow_const t (s + (m : ℂ) - 1) (Or.inr ht.ne')
    have hd1 := (differentiableAt_iteratedDeriv_lerchKernel hz v m ht).continuousAt
    have hd0 := (differentiableAt_iteratedDeriv_lerchKernel hz v (m - 1) ht).continuousAt
    exact (hcp.mul ((Complex.continuous_ofReal.continuousAt.neg.mul hd1).sub
      (continuousAt_const.mul hd0))).continuousWithinAt
  have hdom_int : Integrable
      (fun t : ℝ ↦
        C₁ * (t ^ ((s + 1 + (m : ℂ)).re - 1) * Real.exp (-(r * t))) +
          (m : ℝ) * C₀ * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-(r * t))))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hm1 hr).const_mul C₁).add
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hm hr).const_mul ((m : ℝ) * C₀))
  have h_le : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ u ∈ Metric.ball v r,
      ‖F' u t‖ ≤
        C₁ * (t ^ ((s + 1 + (m : ℂ)).re - 1) * Real.exp (-(r * t))) +
          (m : ℝ) * C₀ * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-(r * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
    rw [Set.mem_Ioi] at ht; dsimp only [F']
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    have htri : ‖-(t : ℂ) * iteratedDeriv m (lerchKernel z u) t -
        (m : ℂ) * iteratedDeriv (m - 1) (lerchKernel z u) t‖ ≤
        t * ‖iteratedDeriv m (lerchKernel z u) t‖ +
          (m : ℝ) * ‖iteratedDeriv (m - 1) (lerchKernel z u) t‖ := by
      calc ‖-(t : ℂ) * iteratedDeriv m (lerchKernel z u) t -
              (m : ℂ) * iteratedDeriv (m - 1) (lerchKernel z u) t‖
          ≤ ‖-(t : ℂ) * iteratedDeriv m (lerchKernel z u) t‖ +
              ‖(m : ℂ) * iteratedDeriv (m - 1) (lerchKernel z u) t‖ := norm_sub_le _ _
        _ = t * ‖iteratedDeriv m (lerchKernel z u) t‖ +
              (m : ℝ) * ‖iteratedDeriv (m - 1) (lerchKernel z u) t‖ := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
              norm_mul, Complex.norm_natCast]
    have hpow_t : t ^ ((s + (m : ℂ)).re - 1) * t = t ^ ((s + 1 + (m : ℂ)).re - 1) := by
      have heq : (s + 1 + (m : ℂ)).re - 1 = 1 + ((s + (m : ℂ)).re - 1) := by simp; ring
      rw [heq, Real.rpow_one_add' ht.le (by linarith), mul_comm]
    calc t ^ ((s + (m : ℂ)).re - 1) *
          ‖-(t : ℂ) * iteratedDeriv m (lerchKernel z u) t -
            (m : ℂ) * iteratedDeriv (m - 1) (lerchKernel z u) t‖
        ≤ t ^ ((s + (m : ℂ)).re - 1) *
            (t * ‖iteratedDeriv m (lerchKernel z u) t‖ +
              (m : ℝ) * ‖iteratedDeriv (m - 1) (lerchKernel z u) t‖) :=
          mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg ht.le _)
      _ ≤ t ^ ((s + (m : ℂ)).re - 1) *
            (t * (C₁ * Real.exp (-(r * t))) + (m : ℝ) * (C₀ * Real.exp (-(r * t)))) := by
          dsimp only [r]
          simp_rw [← neg_mul]
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left (hC₁ u hu t ht.le) ht.le)
              (mul_le_mul_of_nonneg_left (hC₀ u hu t ht.le) (Nat.cast_nonneg m)))
            (Real.rpow_nonneg ht.le _)
      _ = C₁ * ((t ^ ((s + (m : ℂ)).re - 1) * t) * Real.exp (-(r * t))) +
            (m : ℝ) * C₀ * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-(r * t))) := by ring
      _ = C₁ * (t ^ ((s + 1 + (m : ℂ)).re - 1) * Real.exp (-(r * t))) +
            (m : ℝ) * C₀ * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-(r * t))) := by rw [hpow_t]
  have hderiv : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ u ∈ Metric.ball v r,
      HasDerivAt (fun ξ : ℂ ↦ F ξ t) (F' u t) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
    rw [Set.mem_Ioi] at ht
    exact (hasDerivAt_iteratedDeriv_lerchKernel_right hz u hm_pos ht.le).const_mul
      ((t : ℂ) ^ (s + (m : ℂ) - 1))
  obtain ⟨_, hI⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds v hr)
    hF_meas hF_int hF'_meas h_le hdom_int hderiv
  have hker_fn : ∀ u : ℂ,
      (fun x : ℝ ↦ Complex.exp (-u * (x : ℂ)) / (1 - z * Complex.exp (-(x : ℂ)))) =
        lerchKernel z u := fun _ ↦ rfl
  have hev_lhs : (fun u ↦ lerchZeta z s u) =ᶠ[𝓝 v]
      fun u ↦ ((-1 : ℂ) ^ m / Complex.Gamma (s + (m : ℂ))) * ∫ t in Set.Ioi (0 : ℝ), F u t := by
    filter_upwards [Metric.ball_mem_nhds v hr] with u hu
    have hu_re : 0 < u.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have hre := (abs_lt.mp ((Complex.abs_re_le_norm (u - v)).trans_lt hu)).1
      simp only [Complex.sub_re] at hre; dsimp only [r] at *; linarith
    rw [lerchZeta_eq_regIntegral_of_add_pos hz hu_re hm, hker_fn]
  have hderiv_lhs :=
    (hI.const_mul ((-1 : ℂ) ^ m / Complex.Gamma (s + (m : ℂ)))).congr_of_eventuallyEq hev_lhs
  let H : ℝ → ℂ := fun t ↦ if t = 0 then 0 else
    (t : ℂ) ^ (s + (m : ℂ)) * iteratedDeriv (m - 1) (lerchKernel z v) t
  let H' : ℝ → ℂ := fun t ↦
    (s + (m : ℂ)) * ((t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv (m - 1) (lerchKernel z v) t) +
      (t : ℂ) ^ (s + (m : ℂ)) * iteratedDeriv m (lerchKernel z v) t
  obtain ⟨M₀, hM₀_nn, hbound₀⟩ := exists_bound_iteratedDeriv_lerchKernel hz v (m - 1)
  have hint_sub0 : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv (m - 1) (lerchKernel z v) t)
      (Set.Ioi (0 : ℝ)) := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv (m - 1) (lerchKernel z v) t)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      rw [Set.mem_Ioi] at ht
      have hcp := Complex.continuousAt_ofReal_cpow_const t (s + (m : ℂ) - 1) (Or.inr ht.ne')
      have hd := (differentiableAt_iteratedDeriv_lerchKernel hz v (m - 1) ht).continuousAt
      exact (hcp.mul hd).continuousWithinAt
    refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hm hv).const_mul M₀).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Set.mem_Ioi] at ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    calc t ^ ((s + (m : ℂ)).re - 1) * ‖iteratedDeriv (m - 1) (lerchKernel z v) t‖
        ≤ t ^ ((s + (m : ℂ)).re - 1) * (M₀ * Real.exp (-v.re * t)) :=
          mul_le_mul_of_nonneg_left (hbound₀ t ht.le) (Real.rpow_nonneg ht.le _)
      _ = M₀ * (t ^ ((s + (m : ℂ)).re - 1) * Real.exp (-(v.re * t))) := by rw [neg_mul]; ring
  have hH_zero : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun t : ℝ ↦ M₀ * t ^ (s + (m : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ M₀ * t ^ (s + (m : ℂ)).re) (𝓝 (0 : ℝ)) (𝓝 0) := by
        convert (continuous_const.mul (Real.continuous_rpow_const hm.le)).tendsto (0 : ℝ) using 1
        dsimp only [Pi.mul_apply]; rw [Real.zero_rpow hm.ne', mul_zero]
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [H, ht.ne', ↓reduceIte, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.norm_of_nonneg (norm_nonneg _)]
    calc t ^ (s + (m : ℂ)).re * ‖iteratedDeriv (m - 1) (lerchKernel z v) t‖
        ≤ t ^ (s + (m : ℂ)).re * (M₀ * Real.exp (-v.re * t)) :=
          mul_le_mul_of_nonneg_left (hbound₀ t ht.le) (Real.rpow_nonneg ht.le _)
      _ ≤ t ^ (s + (m : ℂ)).re * (M₀ * 1) := by
          gcongr; exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) ht.le)
      _ = M₀ * t ^ (s + (m : ℂ)).re := by ring
  have hH_top : Tendsto H atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre_eq : (s + (m : ℂ)).re = s.re + (m : ℝ) := by simp
    have hlim : Tendsto (fun t : ℝ ↦ M₀ * (t ^ (s + (m : ℂ)).re * Real.exp (-v.re * t)))
        atTop (𝓝 0) := by
      simpa [hre_eq, neg_mul] using
        (tendsto_rpow_mul_exp_neg_mul_atTop (a := (s + (m : ℂ)).re) hv).const_mul M₀
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [H, ht.ne', ↓reduceIte, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.norm_of_nonneg (norm_nonneg _)]
    calc t ^ (s + (m : ℂ)).re * ‖iteratedDeriv (m - 1) (lerchKernel z v) t‖
        ≤ t ^ (s + (m : ℂ)).re * (M₀ * Real.exp (-v.re * t)) :=
          mul_le_mul_of_nonneg_left (hbound₀ t ht.le) (Real.rpow_nonneg ht.le _)
      _ = M₀ * (t ^ (s + (m : ℂ)).re * Real.exp (-v.re * t)) := by ring
  have hH_cont : ContinuousWithinAt H (Set.Ici (0 : ℝ)) 0 :=
    continuousWithinAt_Ioi_iff_Ici.mp
      (by rw [ContinuousWithinAt, show H 0 = 0 by simp [H]]; exact hH_zero)
  have hH_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H (H' t) t := by
    intro t ht; rw [Set.mem_Ioi] at ht
    have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hcp : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (s + (m : ℂ)))
        ((s + (m : ℂ)) * (t : ℂ) ^ (s + (m : ℂ) - 1)) t := by
      have h1 := ((HasDerivAt.cpow_const (hasDerivAt_id (t : ℂ))
        (Or.inl (by simpa using ht)) (c := s + (m : ℂ))).comp t hof)
      simpa [Function.comp_def] using h1
    have hd : HasDerivAt (iteratedDeriv (m - 1) (lerchKernel z v))
        (iteratedDeriv m (lerchKernel z v) t) t := by
      have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      rw [← hm_eq, iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_lerchKernel hz v (m - 1) ht).hasDerivAt
    have hprod := hcp.mul hd
    have hev : (fun u : ℝ ↦ (u : ℂ) ^ (s + (m : ℂ)) *
        iteratedDeriv (m - 1) (lerchKernel z v) u) =ᶠ[𝓝 t] H := by
      filter_upwards [Ioi_mem_nhds ht] with u hu; simp [H, hu.ne']
    refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    dsimp only [H']; ring
  have hint_H1 : IntegrableOn
      (fun t : ℝ ↦
        (s + (m : ℂ)) * ((t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv (m - 1) (lerchKernel z v) t))
      (Set.Ioi (0 : ℝ)) :=
    hint_sub0.const_mul (s + (m : ℂ))
  have hint_H2 : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s + (m : ℂ)) * iteratedDeriv m (lerchKernel z v) t)
      (Set.Ioi (0 : ℝ)) := by
    have hbase := integrableOn_lerchRegKernel hz hv hm1 (m := m)
    refine hbase.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    have hpow : (t : ℂ) ^ (s + 1 + (m : ℂ) - 1) = (t : ℂ) ^ (s + (m : ℂ)) := by congr 1; ring
    dsimp only; rw [hpow]
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hH_cont hH_deriv
    (hint_H1.add hint_H2) hH_top
  simp only [H, ↓reduceIte, sub_zero] at hftc
  rw [integral_add hint_H1 hint_H2, integral_const_mul] at hftc
  have hint_rel :
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (m : ℂ) - 1) *
        iteratedDeriv (m - 1) (lerchKernel z v) t) =
      -(s + (m : ℂ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (m : ℂ)) * iteratedDeriv m (lerchKernel z v) t := by
    have hlin : (s + (m : ℂ)) *
        (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (m : ℂ) - 1) *
          iteratedDeriv (m - 1) (lerchKernel z v) t) =
        -(∫ t in Set.Ioi (0 : ℝ),
            (t : ℂ) ^ (s + (m : ℂ)) * iteratedDeriv m (lerchKernel z v) t) := by
      linear_combination hftc
    calc (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (m : ℂ) - 1) *
            iteratedDeriv (m - 1) (lerchKernel z v) t)
        = (s + (m : ℂ))⁻¹ * ((s + (m : ℂ)) *
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (m : ℂ) - 1) *
              iteratedDeriv (m - 1) (lerchKernel z v) t) := by field_simp [hsm_ne]
      _ = -(s + (m : ℂ))⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
            (t : ℂ) ^ (s + (m : ℂ)) * iteratedDeriv m (lerchKernel z v) t := by
          rw [hlin]; ring
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s + (m : ℂ) - 1) * (-(t : ℂ) * iteratedDeriv m (lerchKernel z v) t))
      (Set.Ioi (0 : ℝ)) := by
    refine hint_H2.neg.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    have hpow : (t : ℂ) ^ (s + (m : ℂ) - 1) * (t : ℂ) = (t : ℂ) ^ (s + (m : ℂ)) := by
      conv_rhs => rw [show s + (m : ℂ) = (s + (m : ℂ) - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Ioi.mp ‹_›]))]
      simp
    dsimp only [Pi.neg_apply]; rw [← hpow]; ring
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s + (m : ℂ) - 1) *
        ((m : ℂ) * iteratedDeriv (m - 1) (lerchKernel z v) t))
      (Set.Ioi (0 : ℝ)) := by
    refine (hint_sub0.const_mul (m : ℂ)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    dsimp only; ring
  have hF'_split : F' v =
      (fun t : ℝ ↦ (t : ℂ) ^ (s + (m : ℂ) - 1) * (-(t : ℂ) * iteratedDeriv m (lerchKernel z v) t)) -
        fun t : ℝ ↦ (t : ℂ) ^ (s + (m : ℂ) - 1) *
          ((m : ℂ) * iteratedDeriv (m - 1) (lerchKernel z v) t) := by
    ext t; dsimp only [F', Pi.sub_apply]; ring
  refine hderiv_lhs.congr_deriv ?_
  rw [hF'_split]; dsimp only [Pi.sub_apply]; rw [integral_sub hint1 hint2]
  have heq1 : (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s + (m : ℂ) - 1) * (-(t : ℂ) * iteratedDeriv m (lerchKernel z v) t)) =
      -(∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (m : ℂ)) * iteratedDeriv m (lerchKernel z v) t) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Set.mem_Ioi] at ht
    have hpow : (t : ℂ) ^ (s + (m : ℂ) - 1) * (t : ℂ) = (t : ℂ) ^ (s + (m : ℂ)) := by
      conv_rhs => rw [show s + (m : ℂ) = (s + (m : ℂ) - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]; simp
    rw [← hpow]; ring
  have heq2 : (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s + (m : ℂ) - 1) * ((m : ℂ) * iteratedDeriv (m - 1) (lerchKernel z v) t)) =
      (m : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv (m - 1) (lerchKernel z v) t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [heq1, heq2, hint_rel, lerchZeta_eq_regIntegral_of_add_pos hz hv hm1, hker_fn]
  have hgam : Complex.Gamma (s + 1 + (m : ℂ)) =
      (s + (m : ℂ)) * Complex.Gamma (s + (m : ℂ)) := by
    have heq : s + 1 + (m : ℂ) = (s + (m : ℂ)) + 1 := by ring
    rw [heq, Complex.Gamma_add_one _ hsm_ne]
  have hpow_eq : (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s + 1 + (m : ℂ) - 1) * iteratedDeriv m (lerchKernel z v) t) =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (m : ℂ)) * iteratedDeriv m (lerchKernel z v) t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hp : s + 1 + (m : ℂ) - 1 = s + (m : ℂ) := by ring
    rw [hp]
  rw [hgam, hpow_eq]
  field_simp [hsm_ne]
  ring

end Complex
