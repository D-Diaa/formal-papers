module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Order-1/2 Rayleigh Local Density and V-Contour Integral

This module defines the standard order-$1/2$ Rayleigh local probability density and evaluates the
universal Hankel–Laplace V-contour integral arising in critical composition schemes:

1. **Order-$1/2$ Rayleigh local density (`rayleighHalfDensity`)**: smooth probability density
   $\mathfrak{r}_{1/2}(x) = \frac{x}{2} \exp(-x^2 / 4)$ on $\mathbb{R}$, strictly positive on
   $(0, \infty)$ with total integral $1$ on $(0, \infty)$ (`integral_rayleighHalfDensity_Ioi`).
2. **Slit-plane principal square root positivity (`re_cpow_half_pos_of_mem_slitPlane`)**:
   $\mathrm{Re}(z^{1/2}) > 0$ on `Complex.slitPlane`.
3. **Exact V-contour Rayleigh integral (`rayleigh_v_contour_integral`)**: evaluates the
   Hankel–Laplace V-contour integral along $w_M(t) = (M \lvert t \rvert - 1) + i t$ to
   $\mathfrak{r}_{1/2}(a) / \Gamma(1/2)$.

## Main declarations

- `Combinatorics.Analytic.rayleighHalfDensity`,
  `Combinatorics.Analytic.rayleighHalfDensity_def`,
  `Combinatorics.Analytic.rayleighHalfDensity_zero`,
  `Combinatorics.Analytic.rayleighHalfDensity_pos`,
  `Combinatorics.Analytic.rayleighHalfDensity_nonneg`,
  `Combinatorics.Analytic.contDiff_rayleighHalfDensity`,
  `Combinatorics.Analytic.integral_rayleighHalfDensity_Ioi`.
- `Combinatorics.Analytic.re_cpow_half_pos_of_mem_slitPlane`.
- `Combinatorics.Analytic.rayleighContourPath`,
  `Combinatorics.Analytic.rayleighContourPath_def`,
  `Combinatorics.Analytic.rayleighContourPath_zero`,
  `Combinatorics.Analytic.rayleighContourDeriv`,
  `Combinatorics.Analytic.rayleighContourDeriv_def`,
  `Combinatorics.Analytic.neg_rayleighContourPath_mem_slitPlane`,
  `Combinatorics.Analytic.rayleigh_v_contour_integral`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Combinatorics.Analytic

/-! ### Order-1/2 Rayleigh Local Density -/

/-- The standard order-`1/2` Rayleigh local density
`x ↦ (x / 2) * Real.exp (-x ^ 2 / 4)` on `ℝ`. -/
@[expose]
noncomputable def rayleighHalfDensity (x : ℝ) : ℝ :=
  (x / 2) * Real.exp (-x ^ 2 / 4)

/-- Unfolding formula for `Combinatorics.Analytic.rayleighHalfDensity`. -/
theorem rayleighHalfDensity_def (x : ℝ) :
    rayleighHalfDensity x = (x / 2) * Real.exp (-x ^ 2 / 4) :=
  rfl

/-- At `0`, `rayleighHalfDensity 0 = 0`. -/
@[simp]
theorem rayleighHalfDensity_zero : rayleighHalfDensity 0 = 0 := by
  simp [rayleighHalfDensity]

/-- On `(0, ∞)`, `rayleighHalfDensity` is strictly positive. -/
theorem rayleighHalfDensity_pos {x : ℝ} (hx : 0 < x) : 0 < rayleighHalfDensity x := by
  rw [rayleighHalfDensity_def]; positivity

/-- On `[0, ∞)`, `rayleighHalfDensity` is non-negative. -/
theorem rayleighHalfDensity_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rayleighHalfDensity x := by
  rw [rayleighHalfDensity_def]; positivity

/-- `rayleighHalfDensity` is smooth on `ℝ`. -/
theorem contDiff_rayleighHalfDensity : ContDiff ℝ ⊤ rayleighHalfDensity := by
  unfold rayleighHalfDensity
  exact (contDiff_id.div_const 2).mul (((contDiff_id.pow 2).neg.div_const 4).exp)

/-- The order-`1/2` Rayleigh density has unit integral on `(0, ∞)`. -/
theorem integral_rayleighHalfDensity_Ioi :
    ∫ x in Set.Ioi (0 : ℝ), rayleighHalfDensity x = 1 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 4)) (rayleighHalfDensity x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 4) (-x / 2) x := by
      have hp := (((hasDerivAt_id x).pow 2).neg).div_const 4
      refine hp.congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 4))
        (-(Real.exp (-x ^ 2 / 4) * (-x / 2))) x :=
      h1.exp.neg
    refine h2.congr_deriv ?_
    rw [rayleighHalfDensity_def]; ring
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-x ^ 2 / 4)) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg (Real.tendsto_exp_atBot.comp ?_)
    have hp : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    exact ((tendsto_neg_atTop_atBot.comp hp).atBot_div_const (by norm_num : (0 : ℝ) < 4)).congr
      fun _ ↦ rfl
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun _ hx ↦ rayleighHalfDensity_nonneg (Set.mem_Ioi.mp hx).le) htend]
  norm_num

/-! ### Complex Slit-Plane Square Root Positivity -/

/-- Every point `z ∈ Complex.slitPlane` has strictly positive `Re(z ^ (1 / 2))`. -/
theorem re_cpow_half_pos_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
  have hlt_pi : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)
  have hgt_npi : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have him : z.arg / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hcos : 0 < Real.cos (z.arg / 2) := Real.cos_pos_of_mem_Ioo him
  have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hhalf_im : (1 / 2 : ℂ).im = 0 := by norm_num
  have him_prod : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    rw [Complex.mul_im, hhalf_re, hhalf_im, mul_zero, zero_add, Complex.log_im]; ring
  rw [him_prod]
  exact mul_pos (Real.exp_pos _) hcos

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  simp [one_div]

/-! ### Exact V-Contour Rayleigh Integral Identity -/

/-- The V-shaped Hankel–Laplace contour path `w_M(t) = (M |t| - 1) + I * t`. -/
@[expose]
noncomputable def rayleighContourPath (M t : ℝ) : ℂ :=
  ((M * |t| - 1 : ℝ) : ℂ) + Complex.I * (t : ℂ)

/-- Unfolding formula for `Combinatorics.Analytic.rayleighContourPath`. -/
theorem rayleighContourPath_def (M t : ℝ) :
    rayleighContourPath M t = ((M * |t| - 1 : ℝ) : ℂ) + Complex.I * (t : ℂ) :=
  rfl

/-- At `t = 0`, `rayleighContourPath M 0 = -1`. -/
@[simp]
theorem rayleighContourPath_zero (M : ℝ) : rayleighContourPath M 0 = -1 := by
  simp [rayleighContourPath]

/-- Piecewise-constant derivative `w'_M(t) = (if 0 ≤ t then M else -M) + I` of the V-contour. -/
@[expose]
noncomputable def rayleighContourDeriv (M t : ℝ) : ℂ :=
  ((if 0 ≤ t then M else -M : ℝ) : ℂ) + Complex.I

/-- Unfolding formula for `Combinatorics.Analytic.rayleighContourDeriv`. -/
theorem rayleighContourDeriv_def (M t : ℝ) :
    rayleighContourDeriv M t = ((if 0 ≤ t then M else -M : ℝ) : ℂ) + Complex.I :=
  rfl

/-- Every negated point `-rayleighContourPath M t` avoids the non-positive real axis. -/
theorem neg_rayleighContourPath_mem_slitPlane (M t : ℝ) :
    -rayleighContourPath M t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_ne t 0 with rfl | ht
  · left; simp [rayleighContourPath]
  · right; simp [rayleighContourPath, ht]

private lemma integrable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ Real.exp (-b * |t|)) := by
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-b * t)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0)
      (by norm_num) zero_lt_one hb
  have hIoi' : IntegrableOn (fun t : ℝ ↦ Real.exp (-b * |t|)) (Set.Ioi 0) :=
    hIoi.congr_fun (fun t ht ↦ by rw [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi
  refine ⟨?_, hIoi'⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext x; simp
  simpa only [Function.comp_def, abs_neg, hpre] using hIoi'

private lemma vContour_homotopy_S_cont {a A B : ℝ} {s : ℝ → ℂ}
    (hs_cont : ContinuousOn s (Set.Icc A B)) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      (((1 - p.1) * (s p.2).re + p.1 * (a / 2) : ℝ) : ℂ) + Complex.I * ((s p.2).im : ℂ))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc A B) := by
  have hs_re : ContinuousOn (fun p : ℝ × ℝ ↦ (s p.2).re) (Set.Icc 0 1 ×ˢ Set.Icc A B) :=
    (Complex.continuous_re.comp_continuousOn hs_cont).comp continuous_snd.continuousOn
      fun _ hp ↦ hp.2
  have hs_im : ContinuousOn (fun p : ℝ × ℝ ↦ (s p.2).im) (Set.Icc 0 1 ×ˢ Set.Icc A B) :=
    (Complex.continuous_im.comp_continuousOn hs_cont).comp continuous_snd.continuousOn
      fun _ hp ↦ hp.2
  exact (Complex.continuous_ofReal.comp_continuousOn
    (((continuousOn_const.sub continuousOn_fst).mul hs_re).add
      (continuousOn_fst.mul continuousOn_const))).add
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hs_im))

private lemma vContour_homotopy_lhs {F : ℂ → ℂ} (hF_cont : Continuous F)
    {a A B : ℝ} (hab : A ≤ B) {s s' : ℝ → ℂ}
    (hs_cont : ContinuousOn s (Set.Icc A B))
    (hs'_cont : ContinuousOn s' (Set.Icc A B))
    (K : ℝ → ℝ → ℂ)
    (hK_cont : ContinuousOn K.uncurry (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc A B))
    (hderiv_u : ∀ t ∈ Set.Icc A B, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u' : ℝ ↦
        F ((((1 - u') * (s t).re + u' * (a / 2) : ℝ) : ℂ) + Complex.I * ((s t).im : ℂ)) *
          ((((1 - u') * (s' t).re : ℝ) : ℂ) + Complex.I * ((s' t).im : ℂ))) (K u t) u) :
    ∫ t in A..B, ∫ u in (0 : ℝ)..1, K u t =
      (∫ t in A..B, F (((a / 2 : ℝ) : ℂ) + Complex.I * ((s t).im : ℂ)) *
        (Complex.I * ((s' t).im : ℂ))) - (∫ t in A..B, F (s t) * s' t) := by
  let S : ℝ → ℝ → ℂ := fun u t ↦
    (((1 - u) * (s t).re + u * (a / 2) : ℝ) : ℂ) + Complex.I * ((s t).im : ℂ)
  let St : ℝ → ℝ → ℂ := fun u t ↦
    (((1 - u) * (s' t).re : ℝ) : ℂ) + Complex.I * ((s' t).im : ℂ)
  have hS_cont := vContour_homotopy_S_cont (a := a) hs_cont
  have hs'_re_cont : ContinuousOn (fun t ↦ (s' t).re) (Set.Icc A B) :=
    Complex.continuous_re.comp_continuousOn hs'_cont
  have hs'_im_cont : ContinuousOn (fun t ↦ (s' t).im) (Set.Icc A B) :=
    Complex.continuous_im.comp_continuousOn hs'_cont
  have hK_cont_u : ∀ t ∈ Set.Icc A B, ContinuousOn (fun u' ↦ K u' t) (Set.Icc 0 1) :=
    fun t ht ↦ hK_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun u hu ↦ ⟨hu, ht⟩
  have h1 : ∀ t ∈ Set.Icc A B,
      ∫ u in (0 : ℝ)..1, K u t = F (S 1 t) * St 1 t - F (S 0 t) * St 0 t := fun t ht ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hderiv_u t ht u (by rwa [Set.uIcc_of_le zero_le_one] at hu))
      (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact (hK_cont_u t ht).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hcongr : ∫ t in A..B, ∫ u in (0 : ℝ)..1, K u t =
      ∫ t in A..B, (F (S 1 t) * St 1 t - F (S 0 t) * St 0 t) :=
    intervalIntegral.integral_congr fun t ht ↦ h1 t (by rwa [Set.uIcc_of_le hab] at ht)
  have hFS1 : ContinuousOn (fun t ↦ F (S 1 t) * St 1 t) (Set.Icc A B) := by
    have hS1 : ContinuousOn (fun t ↦ S 1 t) (Set.Icc A B) :=
      hS_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨Set.right_mem_Icc.mpr zero_le_one, ht⟩
    have hSt1 : ContinuousOn (fun t ↦ St 1 t) (Set.Icc A B) :=
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hs'_re_cont)).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hs'_im_cont))
    exact (hF_cont.comp_continuousOn hS1).mul hSt1
  have hFS0 : ContinuousOn (fun t ↦ F (S 0 t) * St 0 t) (Set.Icc A B) := by
    have hS0 : ContinuousOn (fun t ↦ S 0 t) (Set.Icc A B) :=
      hS_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨Set.left_mem_Icc.mpr zero_le_one, ht⟩
    have hSt0 : ContinuousOn (fun t ↦ St 0 t) (Set.Icc A B) :=
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hs'_re_cont)).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hs'_im_cont))
    exact (hF_cont.comp_continuousOn hS0).mul hSt0
  rw [hcongr, intervalIntegral.integral_sub
    (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact hFS1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact hFS0.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
  congr 1
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_; simp [S, St]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hS0' : S 0 t = s t := by
      dsimp only [S]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      rw [mul_comm Complex.I, Complex.re_add_im]
    have hSt0' : St 0 t = s' t := by
      dsimp only [St]
      simp only [sub_zero, one_mul]
      rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hS0', hSt0']

private lemma vContour_homotopy_rhs {F : ℂ → ℂ} (hF_cont : Continuous F)
    {a A B : ℝ} (hab : A ≤ B) {s : ℝ → ℂ}
    (hs_cont : ContinuousOn s (Set.Icc A B))
    (K : ℝ → ℝ → ℂ)
    (hK_cont : ContinuousOn K.uncurry (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc A B))
    (hderiv_t : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc A B,
      HasDerivAt (fun t' : ℝ ↦
        F ((((1 - u) * (s t').re + u * (a / 2) : ℝ) : ℂ) + Complex.I * ((s t').im : ℂ)) *
          ((a / 2 - (s t').re : ℝ) : ℂ)) (K u t) t) :
    ∫ u in (0 : ℝ)..1, ∫ t in A..B, K u t =
      (∫ u in (0 : ℝ)..1,
        F ((((1 - u) * (s B).re + u * (a / 2) : ℝ) : ℂ) + Complex.I * ((s B).im : ℂ)) *
          ((a / 2 - (s B).re : ℝ) : ℂ)) -
      (∫ u in (0 : ℝ)..1,
        F ((((1 - u) * (s A).re + u * (a / 2) : ℝ) : ℂ) + Complex.I * ((s A).im : ℂ)) *
          ((a / 2 - (s A).re : ℝ) : ℂ)) := by
  let S : ℝ → ℝ → ℂ := fun u t ↦
    (((1 - u) * (s t).re + u * (a / 2) : ℝ) : ℂ) + Complex.I * ((s t).im : ℂ)
  let Su : ℝ → ℂ := fun t ↦ ((a / 2 - (s t).re : ℝ) : ℂ)
  have hS_cont := vContour_homotopy_S_cont (a := a) hs_cont
  have hK_cont_t : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun t' ↦ K u t') (Set.Icc A B) :=
    fun u hu ↦ hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hu, ht⟩
  have h2 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∫ t in A..B, K u t = F (S u B) * Su B - F (S u A) * Su A := fun u hu ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv_t u hu t (by rwa [Set.uIcc_of_le hab] at ht))
      (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
          exact (hK_cont_t u hu).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hcongr : ∫ u in (0 : ℝ)..1, ∫ t in A..B, K u t =
      ∫ u in (0 : ℝ)..1, (F (S u B) * Su B - F (S u A) * Su A) :=
    intervalIntegral.integral_congr fun u hu ↦ h2 u (by rwa [Set.uIcc_of_le zero_le_one] at hu)
  have hFSB : ContinuousOn (fun u ↦ F (S u B) * Su B) (Set.Icc 0 1) :=
    ((hF_cont.comp_continuousOn
      (hS_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu ↦ ⟨hu, Set.right_mem_Icc.mpr hab⟩))).mul continuousOn_const
  have hFSA : ContinuousOn (fun u ↦ F (S u A) * Su A) (Set.Icc 0 1) :=
    ((hF_cont.comp_continuousOn
      (hS_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu ↦ ⟨hu, Set.left_mem_Icc.mpr hab⟩))).mul continuousOn_const
  rw [hcongr, intervalIntegral.integral_sub
    (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact hFSB.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact hFSA.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]

private lemma vContour_homotopy_step {F F' : ℂ → ℂ} (hF : ∀ z : ℂ, HasDerivAt F (F' z) z)
    (hF'_cont : Continuous F') {a A B : ℝ} (hab : A ≤ B) {s s' : ℝ → ℂ}
    (hs_deriv : ∀ t ∈ Set.Icc A B, HasDerivAt s (s' t) t)
    (hs'_cont : ContinuousOn s' (Set.Icc A B)) :
    (∫ t in A..B, F (((a / 2 : ℝ) : ℂ) + Complex.I * ((s t).im : ℂ)) *
        (Complex.I * ((s' t).im : ℂ))) -
      (∫ t in A..B, F (s t) * s' t) =
      (∫ u in (0 : ℝ)..1,
        F ((((1 - u) * (s B).re + u * (a / 2) : ℝ) : ℂ) + Complex.I * ((s B).im : ℂ)) *
          (((a / 2 - (s B).re : ℝ) : ℂ))) -
      (∫ u in (0 : ℝ)..1,
        F ((((1 - u) * (s A).re + u * (a / 2) : ℝ) : ℂ) + Complex.I * ((s A).im : ℂ)) *
          (((a / 2 - (s A).re : ℝ) : ℂ))) := by
  let S : ℝ → ℝ → ℂ := fun u t ↦
    (((1 - u) * (s t).re + u * (a / 2) : ℝ) : ℂ) + Complex.I * ((s t).im : ℂ)
  let Su : ℝ → ℂ := fun t ↦ ((a / 2 - (s t).re : ℝ) : ℂ)
  let St : ℝ → ℝ → ℂ := fun u t ↦
    (((1 - u) * (s' t).re : ℝ) : ℂ) + Complex.I * ((s' t).im : ℂ)
  let Sut : ℝ → ℂ := fun t ↦ -((s' t).re : ℂ)
  let K : ℝ → ℝ → ℂ := fun u t ↦ F' (S u t) * Su t * St u t + F (S u t) * Sut t
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt
  have hs_cont : ContinuousOn s (Set.Icc A B) := fun t ht ↦
    (hs_deriv t ht).continuousAt.continuousWithinAt
  have hS_cont := vContour_homotopy_S_cont (a := a) hs_cont
  have hK_cont : ContinuousOn K.uncurry (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc A B) := by
    have hSu_c : ContinuousOn (fun p : ℝ × ℝ ↦ Su p.2) (Set.Icc 0 1 ×ˢ Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.sub ((Complex.continuous_re.comp_continuousOn hs_cont).comp
          continuous_snd.continuousOn fun _ hp ↦ hp.2))
    have hr' : ContinuousOn (fun p : ℝ × ℝ ↦ (s' p.2).re) (Set.Icc 0 1 ×ˢ Set.Icc A B) :=
      (Complex.continuous_re.comp_continuousOn hs'_cont).comp
        continuous_snd.continuousOn fun _ hp ↦ hp.2
    have hi' : ContinuousOn (fun p : ℝ × ℝ ↦ (s' p.2).im) (Set.Icc 0 1 ×ˢ Set.Icc A B) :=
      (Complex.continuous_im.comp_continuousOn hs'_cont).comp
        continuous_snd.continuousOn fun _ hp ↦ hp.2
    have hSt_c : ContinuousOn (fun p : ℝ × ℝ ↦ St p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc A B) :=
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.sub continuousOn_fst).mul hr')).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hi'))
    have hSut_c : ContinuousOn (fun p : ℝ × ℝ ↦ Sut p.2) (Set.Icc 0 1 ×ˢ Set.Icc A B) :=
      (Complex.continuous_ofReal.comp_continuousOn hr').neg
    exact (((hF'_cont.comp_continuousOn hS_cont).mul hSu_c).mul hSt_c).add
      ((hF_cont.comp_continuousOn hS_cont).mul hSut_c)
  have hderiv_u : ∀ t ∈ Set.Icc A B, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u' : ℝ ↦ F (S u' t) * St u' t) (K u t) u := by
    intro t _ u _
    have hS_u : HasDerivAt (fun u' : ℝ ↦ S u' t) (Su t) u := by
      have hre : HasDerivAt (fun u' : ℝ ↦ (1 - u') * (s t).re + u' * (a / 2))
          (a / 2 - (s t).re) u := by
        have h1 := ((hasDerivAt_id u).const_sub 1).mul_const (s t).re
        have h2 := (hasDerivAt_id u).mul_const (a / 2)
        refine (h1.add h2).congr_deriv (by ring)
      simpa [S, Su] using hre.ofReal_comp.add_const (Complex.I * ((s t).im : ℂ))
    have hSt_u : HasDerivAt (fun u' : ℝ ↦ St u' t) (Sut t) u := by
      have hre : HasDerivAt (fun u' : ℝ ↦ (1 - u') * (s' t).re) (-(s' t).re) u := by
        simpa using ((hasDerivAt_id u).const_sub 1).mul_const (s' t).re
      exact (hre.ofReal_comp.add_const (Complex.I * ((s' t).im : ℂ))).congr_deriv (by simp [Sut])
    have hFS := (hF (S u t)).scomp u hS_u
    refine (hFS.mul hSt_u).congr_deriv ?_
    dsimp only [K, Function.comp_def]; simp only [smul_eq_mul]; ring
  have hderiv_t : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc A B,
      HasDerivAt (fun t' : ℝ ↦ F (S u t') * Su t') (K u t) t := by
    intro u _ t ht
    have hsre : HasDerivAt (fun t' ↦ (s t').re) (s' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hs_deriv t ht)
    have hsim : HasDerivAt (fun t' ↦ (s t').im) (s' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hs_deriv t ht)
    have hS_t : HasDerivAt (fun t' ↦ S u t') (St u t) t := by
      have h1 := ((hsre.const_mul (1 - u)).add_const (u * (a / 2))).ofReal_comp
      have h2 := (hsim.ofReal_comp).const_mul Complex.I
      exact h1.add h2
    have hSu_t : HasDerivAt Su (Sut t) t :=
      (hsre.const_sub (a / 2)).ofReal_comp.congr_deriv (by simp [Sut])
    have hFS := (hF (S u t)).scomp t hS_t
    refine (hFS.mul hSu_t).congr_deriv ?_
    dsimp only [K, Function.comp_def]; simp only [smul_eq_mul]; ring
  have hK_int : IntegrableOn K.uncurry (Set.uIoc 0 1 ×ˢ Set.uIoc A B) := by
    refine (hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [Set.uIoc_of_le zero_le_one, Set.uIoc_of_le hab]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap (a := 0) (b := 1)
    (c := A) (d := B) hK_int
  have hlhs := vContour_homotopy_lhs hF_cont hab hs_cont hs'_cont K hK_cont hderiv_u
  have hrhs := vContour_homotopy_rhs hF_cont hab hs_cont K hK_cont hderiv_t
  exact hlhs.symm.trans (hswap.symm.trans hrhs)

private lemma norm_vContour_homotopy_bound {M a : ℝ} (hM : 0 < M) (ha : 0 < a) {s : ℂ}
    (hs_re : 0 < s.re) (t : ℝ) (hs_sq : s ^ 2 = -rayleighContourPath M t) :
    let S : ℝ → ℂ := fun u ↦ (((1 - u) * s.re + u * (a / 2) : ℝ) : ℂ) + Complex.I * (s.im : ℂ)
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (S u ^ 2 - (a : ℂ) * S u).re ≤ 1 - M * |t| ∧
      ‖S u‖ ≤ ‖s‖ + a / 2 ∧
      ‖s‖ ^ 2 ≤ 1 + (M + 1) * |t| := by
  intro S u hu
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have h1u_le : (1 - u) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have hs_re_sq : s.re ^ 2 - s.im ^ 2 = 1 - M * |t| := by
    have hre := congrArg Complex.re hs_sq
    simp only [sq, Complex.mul_re, Complex.neg_re, rayleighContourPath, Complex.add_re,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
      mul_zero, sub_self] at hre
    linarith
  have hS_re : (S u ^ 2 - (a : ℂ) * S u).re =
      (1 - u) ^ 2 * (s.re - a / 2) ^ 2 - s.im ^ 2 - a ^ 2 / 4 := by
    simp [S, sq, Complex.mul_re, Complex.mul_im]; ring
  have hre_bound : (S u ^ 2 - (a : ℂ) * S u).re ≤ 1 - M * |t| := by
    have hmul : (1 - u) ^ 2 * (s.re - a / 2) ^ 2 ≤ 1 * (s.re - a / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right h1u_le (sq_nonneg _)
    calc (S u ^ 2 - (a : ℂ) * S u).re
        = (1 - u) ^ 2 * (s.re - a / 2) ^ 2 - s.im ^ 2 - a ^ 2 / 4 := hS_re
      _ ≤ 1 * (s.re - a / 2) ^ 2 - s.im ^ 2 - a ^ 2 / 4 := by linarith
      _ = (s.re ^ 2 - s.im ^ 2) - a * s.re := by ring
      _ = 1 - M * |t| - a * s.re := by rw [hs_re_sq]
      _ ≤ 1 - M * |t| := by linarith [mul_pos ha hs_re]
  have hnorm_S : ‖S u‖ ≤ ‖s‖ + a / 2 := by
    have him_S : (S u).im = s.im := by simp [S]
    have hS_re_eq : (S u).re = (1 - u) * s.re + u * (a / 2) := by
      simp [S]
    have hS_re_nonneg : 0 ≤ (S u).re := by
      rw [hS_re_eq]
      exact add_nonneg (mul_nonneg h1u hs_re.le) (mul_nonneg hu.1 (half_pos ha).le)
    have hS_re_le : (S u).re ≤ s.re + a / 2 := by
      rw [hS_re_eq]; nlinarith [hu.1, hu.2, hs_re, ha]
    have hS_sq : ‖S u‖ ^ 2 = (S u).re ^ 2 + (S u).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    have hs_sq' : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    have hs_re_le : s.re ≤ ‖s‖ := Complex.re_le_norm s
    have hsq : ‖S u‖ ^ 2 ≤ (‖s‖ + a / 2) ^ 2 := by
      rw [hS_sq, him_S]; nlinarith [hs_sq', sq_nonneg (a / 2), norm_nonneg s]
    nlinarith [norm_nonneg (S u), norm_nonneg s, ha]
  have hnorm_s_sq : ‖s‖ ^ 2 ≤ 1 + (M + 1) * |t| := by
    rw [← norm_pow s 2, hs_sq, norm_neg]
    calc ‖rayleighContourPath M t‖
        ≤ ‖((M * |t| - 1 : ℝ) : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
      _ = |M * |t| - 1| + |t| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (M * |t| + 1) + |t| := by
          have := abs_sub (M * |t|) 1; linarith [abs_of_nonneg (mul_nonneg hM.le (abs_nonneg t)),
            abs_one (α := ℝ)]
      _ = 1 + (M + 1) * |t| := by ring
  exact ⟨hre_bound, hnorm_S, hnorm_s_sq⟩

private lemma vContour_strip_tendsto_zero {M a : ℝ} (hM : 0 < M) (ha : 0 < a) (sign_t : ℝ)
    (hsign : sign_t = 1 ∨ sign_t = -1) {s_fn : ℝ → ℂ}
    (hs_info : ∀ T ≥ (1 : ℝ), 0 < (s_fn (sign_t * T)).re ∧
      s_fn (sign_t * T) ^ 2 = -rayleighContourPath M (sign_t * T)) :
    Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..1,
      (-2 * ((((1 - u) * (s_fn (sign_t * T)).re + u * (a / 2) : ℝ) : ℂ) +
          Complex.I * ((s_fn (sign_t * T)).im : ℂ)) *
        Complex.exp ((((((1 - u) * (s_fn (sign_t * T)).re + u * (a / 2) : ℝ) : ℂ) +
            Complex.I * ((s_fn (sign_t * T)).im : ℂ)) ^ 2 -
          (a : ℂ) * ((((1 - u) * (s_fn (sign_t * T)).re + u * (a / 2) : ℝ) : ℂ) +
            Complex.I * ((s_fn (sign_t * T)).im : ℂ))))) *
        (((a / 2 - (s_fn (sign_t * T)).re : ℝ) : ℂ))) atTop (𝓝 0) := by
  have hdom_tend : Tendsto (fun T : ℝ ↦
      4 * ((1 + (M + 1) * T) + (a / 2 + 1) ^ 2) * Real.exp (1 - M * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ T * Real.exp (-M * T)) atTop (𝓝 0) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 M hM).congr'
        ((eventually_ge_atTop (1 : ℝ)).mono fun T hT1 ↦ by simp [Real.rpow_one])
    have h2 : Tendsto (fun T : ℝ ↦ Real.exp (-M * T)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hM tendsto_id))).congr
        fun T ↦ by simp [neg_mul]
    have h3 : Tendsto (fun T : ℝ ↦
        4 * Real.exp 1 * ((1 + (a / 2 + 1) ^ 2) * Real.exp (-M * T) +
          (M + 1) * (T * Real.exp (-M * T)))) atTop (𝓝 0) := by
      simpa using ((h2.const_mul _).add (h1.const_mul _)).const_mul (4 * Real.exp 1)
    refine h3.congr fun T ↦ ?_
    have hexp : Real.exp 1 * Real.exp (-M * T) = Real.exp (1 - M * T) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 4 * Real.exp 1 * ((1 + (a / 2 + 1) ^ 2) * Real.exp (-M * T) +
            (M + 1) * (T * Real.exp (-M * T)))
        = 4 * ((1 + (M + 1) * T) + (a / 2 + 1) ^ 2) * (Real.exp 1 * Real.exp (-M * T)) := by ring
      _ = 4 * ((1 + (M + 1) * T) + (a / 2 + 1) ^ 2) * Real.exp (1 - M * T) := by rw [hexp]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom_tend
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
  obtain ⟨hs_re, hs_sq⟩ := hs_info T hT1
  have hbd := norm_vContour_homotopy_bound hM ha hs_re (sign_t * T) hs_sq
  have htabs : |sign_t * T| = T := by
    rw [abs_mul, show |sign_t| = 1 by rcases hsign with rfl | rfl <;> norm_num, one_mul,
      abs_of_nonneg (zero_le_one.trans hT1)]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖(-2 * ((((1 - u) * (s_fn (sign_t * T)).re + u * (a / 2) : ℝ) : ℂ) +
          Complex.I * ((s_fn (sign_t * T)).im : ℂ)) *
        Complex.exp ((((((1 - u) * (s_fn (sign_t * T)).re + u * (a / 2) : ℝ) : ℂ) +
            Complex.I * ((s_fn (sign_t * T)).im : ℂ)) ^ 2 -
          (a : ℂ) * ((((1 - u) * (s_fn (sign_t * T)).re + u * (a / 2) : ℝ) : ℂ) +
            Complex.I * ((s_fn (sign_t * T)).im : ℂ))))) *
        (((a / 2 - (s_fn (sign_t * T)).re : ℝ) : ℂ))‖ ≤
        4 * ((1 + (M + 1) * T) + (a / 2 + 1) ^ 2) * Real.exp (1 - M * T) := by
    intro u hu
    obtain ⟨hre_bd, hS_bd, hs_sq_bd⟩ := hbd u hu
    rw [htabs] at hre_bd hs_sq_bd
    set Su : ℂ := (((1 - u) * (s_fn (sign_t * T)).re + u * (a / 2) : ℝ) : ℂ) +
      Complex.I * ((s_fn (sign_t * T)).im : ℂ)
    have hF_bd : ‖-2 * Su * Complex.exp (Su ^ 2 - (a : ℂ) * Su)‖ ≤
        2 * ‖Su‖ * Real.exp (1 - M * T) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_bd) (by positivity)
    have hdiff_bd : ‖(((a / 2 - (s_fn (sign_t * T)).re : ℝ) : ℂ))‖ ≤
        ‖s_fn (sign_t * T)‖ + a / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := Complex.abs_re_le_norm (s_fn (sign_t * T))
      linarith [abs_sub (a / 2) (s_fn (sign_t * T)).re, abs_of_pos (half_pos ha)]
    have hsq_sum : (‖s_fn (sign_t * T)‖ + a / 2) ^ 2 ≤
        2 * ((1 + (M + 1) * T) + (a / 2 + 1) ^ 2) := by
      have h1 : (‖s_fn (sign_t * T)‖ + a / 2) ^ 2 ≤
          2 * (‖s_fn (sign_t * T)‖ ^ 2 + (a / 2) ^ 2) :=
        by nlinarith [sq_nonneg (‖s_fn (sign_t * T)‖ - a / 2)]
      have h2 : (a / 2) ^ 2 ≤ (a / 2 + 1) ^ 2 := by nlinarith [ha]
      linarith
    rw [norm_mul]
    calc ‖-2 * Su * Complex.exp (Su ^ 2 - (a : ℂ) * Su)‖ *
            ‖(((a / 2 - (s_fn (sign_t * T)).re : ℝ) : ℂ))‖
        ≤ (2 * ‖Su‖ * Real.exp (1 - M * T)) * (‖s_fn (sign_t * T)‖ + a / 2) :=
          mul_le_mul hF_bd hdiff_bd (norm_nonneg _) (by positivity)
      _ ≤ (2 * (‖s_fn (sign_t * T)‖ + a / 2) * Real.exp (1 - M * T)) *
            (‖s_fn (sign_t * T)‖ + a / 2) := by gcongr
      _ = 2 * (‖s_fn (sign_t * T)‖ + a / 2) ^ 2 * Real.exp (1 - M * T) := by ring
      _ ≤ 2 * (2 * ((1 + (M + 1) * T) + (a / 2 + 1) ^ 2)) * Real.exp (1 - M * T) := by gcongr
      _ = 4 * ((1 + (M + 1) * T) + (a / 2 + 1) ^ 2) * Real.exp (1 - M * T) := by ring
  have hc_int : ContinuousOn (fun u : ℝ ↦
      ‖(-2 * ((((1 - u) * (s_fn (sign_t * T)).re + u * (a / 2) : ℝ) : ℂ) +
          Complex.I * ((s_fn (sign_t * T)).im : ℂ)) *
        Complex.exp ((((((1 - u) * (s_fn (sign_t * T)).re + u * (a / 2) : ℝ) : ℂ) +
            Complex.I * ((s_fn (sign_t * T)).im : ℂ)) ^ 2 -
          (a : ℂ) * ((((1 - u) * (s_fn (sign_t * T)).re + u * (a / 2) : ℝ) : ℂ) +
            Complex.I * ((s_fn (sign_t * T)).im : ℂ))))) *
        (((a / 2 - (s_fn (sign_t * T)).re : ℝ) : ℂ))‖) (Set.Icc 0 1) := by fun_prop
  calc ∫ u in (0 : ℝ)..1, _ ≤ ∫ _ in (0 : ℝ)..1,
        (4 * ((1 + (M + 1) * T) + (a / 2 + 1) ^ 2) * Real.exp (1 - M * T)) :=
        intervalIntegral.integral_mono_on zero_le_one
          (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
              exact hc_int.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          continuousOn_const.intervalIntegrable hpt
    _ = _ := by simp

private lemma tendsto_erf_atTop_and_atBot :
    Tendsto (fun y : ℝ ↦ ∫ v in (0 : ℝ)..y, Real.exp (-v ^ 2)) atTop (𝓝 (Real.sqrt Real.pi / 2)) ∧
    Tendsto (fun y : ℝ ↦ ∫ v in (0 : ℝ)..y, Real.exp (-v ^ 2)) atBot
      (𝓝 (-(Real.sqrt Real.pi / 2))) := by
  have hint : IntegrableOn (fun v : ℝ ↦ Real.exp (-v ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn.congr_fun
      (fun v _ ↦ by ring_nf) measurableSet_Ioi
  have htop : Tendsto (fun y : ℝ ↦ ∫ v in (0 : ℝ)..y, Real.exp (-v ^ 2))
      atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
    have ht := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := 0) hint tendsto_id
    have hval : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v ^ 2) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi 1
    rwa [hval] at ht
  refine ⟨htop, ?_⟩
  have hbot : Tendsto (fun y : ℝ ↦ -(∫ v in (0 : ℝ)..(-y), Real.exp (-v ^ 2)))
      atBot (𝓝 (-(Real.sqrt Real.pi / 2))) :=
    (htop.comp tendsto_neg_atBot_atTop).neg
  refine hbot.congr fun y ↦ ?_
  rw [intervalIntegral.integral_symm (-y) 0]
  have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := y)
    (f := fun v : ℝ ↦ Real.exp (-v ^ 2))
  simp only [neg_zero, neg_sq] at hcomp
  rw [← hcomp, neg_neg]

private lemma vContour_vertical_integral_eval {a A B : ℝ} (hab : A ≤ B) {s s' : ℝ → ℂ}
    (hs_deriv : ∀ t ∈ Set.Icc A B, HasDerivAt s (s' t) t)
    (hs'_cont : ContinuousOn s' (Set.Icc A B)) :
    ∫ t in A..B,
        (-2 * (((a / 2 : ℝ) : ℂ) + Complex.I * ((s t).im : ℂ)) *
          Complex.exp (((((a / 2 : ℝ) : ℂ) + Complex.I * ((s t).im : ℂ)) ^ 2 -
            (a : ℂ) * (((a / 2 : ℝ) : ℂ) + Complex.I * ((s t).im : ℂ))))) *
          (Complex.I * ((s' t).im : ℂ)) =
      (((-Complex.I * (a : ℂ)) * (Real.exp (-a ^ 2 / 4) : ℂ)) *
        (((∫ v in (0 : ℝ)..(s B).im, Real.exp (-v ^ 2)) -
          (∫ v in (0 : ℝ)..(s A).im, Real.exp (-v ^ 2)) : ℝ) : ℂ)) +
      ((((-Real.exp (-((s B).im ^ 2 + a ^ 2 / 4)) +
          Real.exp (-((s A).im ^ 2 + a ^ 2 / 4))) : ℝ) : ℂ)) := by
  let F : ℂ → ℂ := fun z ↦ -2 * z * Complex.exp (z ^ 2 - (a : ℂ) * z)
  let S1 : ℝ → ℂ := fun t ↦ ((a / 2 : ℝ) : ℂ) + Complex.I * ((s t).im : ℂ)
  let y : ℝ → ℝ := fun t ↦ (s t).im
  let y' : ℝ → ℝ := fun t ↦ (s' t).im
  have hy_deriv : ∀ t ∈ Set.Icc A B, HasDerivAt y (y' t) t := fun t ht ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hs_deriv t ht)
  have hy'_cont : ContinuousOn y' (Set.Icc A B) := Complex.continuous_im.comp_continuousOn hs'_cont
  have hy_cont : ContinuousOn y (Set.Icc A B) := fun t ht ↦
    (hy_deriv t ht).continuousAt.continuousWithinAt
  let g1 : ℝ → ℂ := fun t ↦ ((-Complex.I * (a : ℂ)) * (Real.exp (-a ^ 2 / 4) : ℂ)) *
    ((Real.exp (-(y t) ^ 2) * y' t : ℝ) : ℂ)
  let g2 : ℝ → ℂ := fun t ↦ ((2 * y t * Real.exp (-((y t) ^ 2 + a ^ 2 / 4)) * y' t : ℝ) : ℂ)
  have hcongr : ∫ t in A..B, F (S1 t) * (Complex.I * (y' t : ℂ)) =
      ∫ t in A..B, (g1 t + g2 t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp_eq : Complex.exp (S1 t ^ 2 - (a : ℂ) * S1 t) =
        ((Real.exp (-a ^ 2 / 4) * Real.exp (-(y t) ^ 2) : ℝ) : ℂ) := by
      have harg : S1 t ^ 2 - (a : ℂ) * S1 t = ((-a ^ 2 / 4 + -(y t) ^ 2 : ℝ) : ℂ) := by
        dsimp only [S1, y]; push_cast
        linear_combination ((s t).im : ℂ) ^ 2 * Complex.I_sq
      rw [harg, ← Complex.ofReal_exp, Real.exp_add]
    have hexp_eq2 : Real.exp (-((y t) ^ 2 + a ^ 2 / 4)) =
        Real.exp (-a ^ 2 / 4) * Real.exp (-(y t) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [F, S1, g1, g2]
    rw [hexp_eq, hexp_eq2]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul]
    dsimp only [y, y']
    linear_combination (-2 * ((s t).im : ℂ) * ((s' t).im : ℂ) *
      ((Real.exp (-a ^ 2 / 4) : ℂ) * (Real.exp (-((s t).im) ^ 2) : ℂ))) * Complex.I_sq
  have hg1_int : IntervalIntegrable g1 volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hc : ContinuousOn g1 (Set.Icc A B) :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((Real.continuous_exp.comp_continuousOn (hy_cont.pow 2).neg).mul hy'_cont))
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg2_int : IntervalIntegrable g2 volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hc : ContinuousOn g2 (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn
        (((continuousOn_const.mul hy_cont).mul
          (Real.continuous_exp.comp_continuousOn
            (((hy_cont.pow 2).add continuousOn_const).neg))).mul hy'_cont)
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint1 : ∫ t in A..B, g1 t =
      ((-Complex.I * (a : ℂ)) * (Real.exp (-a ^ 2 / 4) : ℂ)) *
        (((∫ v in (0 : ℝ)..(s B).im, Real.exp (-v ^ 2)) -
          (∫ v in (0 : ℝ)..(s A).im, Real.exp (-v ^ 2)) : ℝ) : ℂ) := by
    have hI : ∀ t ∈ Set.Icc A B,
        HasDerivAt (fun t' : ℝ ↦ ∫ v in (0 : ℝ)..(y t'), Real.exp (-v ^ 2))
          (Real.exp (-(y t) ^ 2) * y' t) t := fun t ht ↦ by
      have herf := intervalIntegral.integral_hasDerivAt_right
        ((Real.continuous_exp.comp (continuous_id.pow 2).neg).intervalIntegrable 0 (y t))
        ((Real.continuous_exp.comp (continuous_id.pow 2).neg).stronglyMeasurableAtFilter _ _)
        (Real.continuous_exp.comp (continuous_id.pow 2).neg).continuousAt
      exact herf.comp t (hy_deriv t ht)
    have hftc : ∫ t in A..B, (Real.exp (-(y t) ^ 2) * y' t) =
        (∫ v in (0 : ℝ)..y B, Real.exp (-v ^ 2)) - (∫ v in (0 : ℝ)..y A, Real.exp (-v ^ 2)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hI t (by rwa [Set.uIcc_of_le hab] at ht))
        (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
            have hc : ContinuousOn (fun t ↦ Real.exp (-(y t) ^ 2) * y' t) (Set.Icc A B) :=
              (Real.continuous_exp.comp_continuousOn (hy_cont.pow 2).neg).mul hy'_cont
            exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    dsimp only [g1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hftc]
  have hint2 : ∫ t in A..B, g2 t =
      ((-Real.exp (-((s B).im ^ 2 + a ^ 2 / 4)) +
        Real.exp (-((s A).im ^ 2 + a ^ 2 / 4)) : ℝ) : ℂ) := by
    have hI : ∀ t ∈ Set.Icc A B,
        HasDerivAt (fun t' : ℝ ↦ -Real.exp (-((y t') ^ 2 + a ^ 2 / 4)))
          (2 * y t * Real.exp (-((y t) ^ 2 + a ^ 2 / 4)) * y' t) t := fun t ht ↦ by
      have hp := (hy_deriv t ht).fun_pow 2
      have h1 : HasDerivAt (fun t' : ℝ ↦ -((y t') ^ 2 + a ^ 2 / 4))
          (-(2 * y t * y' t)) t := by
        refine (hp.add_const (a ^ 2 / 4)).fun_neg.congr_deriv ?_
        simp [Nat.cast_ofNat]
      exact h1.exp.fun_neg.congr_deriv (by ring)
    have hftc : ∫ t in A..B, (2 * y t * Real.exp (-((y t) ^ 2 + a ^ 2 / 4)) * y' t) =
        -Real.exp (-((y B) ^ 2 + a ^ 2 / 4)) - (-Real.exp (-((y A) ^ 2 + a ^ 2 / 4))) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hI t (by rwa [Set.uIcc_of_le hab] at ht))
        (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
            have hc : ContinuousOn (fun t ↦
                2 * y t * Real.exp (-((y t) ^ 2 + a ^ 2 / 4)) * y' t) (Set.Icc A B) :=
              ((continuousOn_const.mul hy_cont).mul
                (Real.continuous_exp.comp_continuousOn
                  (((hy_cont.pow 2).add continuousOn_const).neg))).mul
                hy'_cont
            exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    dsimp only [g2]
    rw [intervalIntegral.integral_ofReal, hftc]
    congr 1; ring
  change ∫ t in A..B, F (S1 t) * (Complex.I * (y' t : ℂ)) = _
  rw [hcongr, intervalIntegral.integral_add hg1_int hg2_int, hint1, hint2]

/-- **Exact V-contour Rayleigh integral identity.** For any `M > 0` and `a > 0`,
`(2πi)⁻¹ ∫ exp (-w_M(t) - a (-w_M(t))^(1/2)) * w'_M(t) dt = rayleighHalfDensity a / Γ(1/2)`. -/
theorem rayleigh_v_contour_integral {M a : ℝ} (hM : 0 < M) (ha : 0 < a) :
    (2 * Real.pi * Complex.I)⁻¹ *
      ∫ t : ℝ, Complex.exp (-rayleighContourPath M t -
          (a : ℂ) * (-rayleighContourPath M t) ^ (1 / 2 : ℂ)) *
        rayleighContourDeriv M t =
      ((rayleighHalfDensity a / Real.Gamma (1 / 2) : ℝ) : ℂ) := by
  let F : ℂ → ℂ := fun z ↦ -2 * z * Complex.exp (z ^ 2 - (a : ℂ) * z)
  let F' : ℂ → ℂ := fun z ↦ (-2 + -2 * z * (2 * z - (a : ℂ))) * Complex.exp (z ^ 2 - (a : ℂ) * z)
  have hF_deriv : ∀ z : ℂ, HasDerivAt F (F' z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ -2 * w) (-2) z := by
      simpa using (hasDerivAt_id z).const_mul (-2 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 - (a : ℂ) * w) (2 * z - (a : ℂ)) z := by
      have hp := (hasDerivAt_id z).pow 2
      have hm := (hasDerivAt_id z).const_mul (a : ℂ)
      refine (hp.sub hm).congr_deriv ?_
      simp [Nat.cast_ofNat]
    refine (h1.mul h2.cexp).congr_deriv ?_
    dsimp only [F']; ring
  have hF'_cont : Continuous F' := by
    dsimp only [F']
    fun_prop
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (-rayleighContourPath M t -
      (a : ℂ) * (-rayleighContourPath M t) ^ (1 / 2 : ℂ)) * rayleighContourDeriv M t
  let zPos : ℝ → ℂ := fun t ↦ ((1 - M * t : ℝ) : ℂ) - Complex.I * (t : ℂ)
  let zNeg : ℝ → ℂ := fun t ↦ ((1 + M * t : ℝ) : ℂ) - Complex.I * (t : ℂ)
  let sPos : ℝ → ℂ := fun t ↦ (zPos t) ^ (1 / 2 : ℂ)
  let sNeg : ℝ → ℂ := fun t ↦ (zNeg t) ^ (1 / 2 : ℂ)
  let sPos' : ℝ → ℂ := fun t ↦ -(M + Complex.I) / (2 * sPos t)
  let sNeg' : ℝ → ℂ := fun t ↦ -(-M + Complex.I) / (2 * sNeg t)
  have hzPos_sl : ∀ t ≥ (0 : ℝ), zPos t ∈ Complex.slitPlane := fun t ht ↦ by
    rw [Complex.mem_slitPlane_iff]
    rcases eq_or_lt_of_le ht with rfl | hpos
    · left; simp [zPos]
    · right; simp [zPos, hpos.ne']
  have hzNeg_sl : ∀ t ≤ (0 : ℝ), zNeg t ∈ Complex.slitPlane := fun t ht ↦ by
    rw [Complex.mem_slitPlane_iff]
    rcases eq_or_lt_of_le ht with rfl | hneg
    · left; simp [zNeg]
    · right; simp [zNeg, hneg.ne]
  have hzPos_eq : ∀ t ≥ (0 : ℝ), zPos t = -rayleighContourPath M t := fun t ht ↦ by
    dsimp only [zPos, rayleighContourPath]; rw [abs_of_nonneg ht]; push_cast; ring
  have hzNeg_eq : ∀ t ≤ (0 : ℝ), zNeg t = -rayleighContourPath M t := fun t ht ↦ by
    dsimp only [zNeg, rayleighContourPath]; rw [abs_of_nonpos ht]; push_cast; ring
  have hsPos_sq : ∀ t : ℝ, sPos t ^ 2 = zPos t := fun t ↦ cpow_half_sq _
  have hsNeg_sq : ∀ t : ℝ, sNeg t ^ 2 = zNeg t := fun t ↦ cpow_half_sq _
  have hsPos_ne : ∀ t ≥ (0 : ℝ), sPos t ≠ 0 := fun t ht h0 ↦
    Complex.slitPlane_ne_zero (hzPos_sl t ht) (by simpa [h0] using (hsPos_sq t).symm)
  have hsNeg_ne : ∀ t ≤ (0 : ℝ), sNeg t ≠ 0 := fun t ht h0 ↦
    Complex.slitPlane_ne_zero (hzNeg_sl t ht) (by simpa [h0] using (hsNeg_sq t).symm)
  have hsPos_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt sPos (sPos' t) t := fun t ht ↦ by
    have hzd : HasDerivAt zPos (-(M + Complex.I)) t := by
      have h1 : HasDerivAt (fun t' : ℝ ↦ ((1 - M * t' : ℝ) : ℂ)) (-M : ℂ) t := by
        simpa using (((hasDerivAt_id t).const_mul M).const_sub 1).ofReal_comp
      have h2 : HasDerivAt (fun t' : ℝ ↦ Complex.I * (t' : ℂ)) Complex.I t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
      exact (h1.sub h2).congr_deriv (by ring)
    have hs_cp :=
      (@Complex.hasStrictDerivAt_cpow_const (zPos t) (1 / 2 : ℂ) (hzPos_sl t ht)).hasDerivAt.scomp
        t hzd
    have hcp_eq : (zPos t) ^ ((1 / 2 : ℂ) - 1) = (sPos t)⁻¹ := by
      rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring, Complex.cpow_neg]
    refine hs_cp.congr_deriv ?_
    simp only [smul_eq_mul, hcp_eq]; dsimp only [sPos']; field_simp [hsPos_ne t ht]
  have hsNeg_deriv : ∀ t ≤ (0 : ℝ), HasDerivAt sNeg (sNeg' t) t := fun t ht ↦ by
    have hzd : HasDerivAt zNeg (-(-M + Complex.I)) t := by
      have h1 : HasDerivAt (fun t' : ℝ ↦ ((1 + M * t' : ℝ) : ℂ)) (M : ℂ) t := by
        simpa using (((hasDerivAt_id t).const_mul M).const_add 1).ofReal_comp
      have h2 : HasDerivAt (fun t' : ℝ ↦ Complex.I * (t' : ℂ)) Complex.I t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
      exact (h1.sub h2).congr_deriv (by ring)
    have hs_cp :=
      (@Complex.hasStrictDerivAt_cpow_const (zNeg t) (1 / 2 : ℂ) (hzNeg_sl t ht)).hasDerivAt.scomp
        t hzd
    have hcp_eq : (zNeg t) ^ ((1 / 2 : ℂ) - 1) = (sNeg t)⁻¹ := by
      rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring, Complex.cpow_neg]
    refine hs_cp.congr_deriv ?_
    simp only [smul_eq_mul, hcp_eq]; dsimp only [sNeg']; field_simp [hsNeg_ne t ht]
  have hg_int : Integrable g := by
    have hg_meas : AEStronglyMeasurable g volume := by
      have hw_meas : Measurable (fun t : ℝ ↦ -rayleighContourPath M t) :=
        (by unfold rayleighContourPath; fun_prop : Continuous fun t : ℝ ↦
          -rayleighContourPath M t).measurable
      have hd_meas : Measurable (rayleighContourDeriv M) := by
        unfold rayleighContourDeriv
        exact (Complex.continuous_ofReal.measurable.comp
          (Measurable.ite (measurableSet_Ici (a := (0 : ℝ))) measurable_const
            measurable_const)).add measurable_const
      exact ((hw_meas.sub (measurable_const.mul (hw_meas.pow measurable_const))).cexp.mul
        hd_meas).aestronglyMeasurable
    refine ((integrable_exp_neg_mul_abs hM).const_mul
      (Real.exp 1 * Real.sqrt (M ^ 2 + 1))).mono' hg_meas (Eventually.of_forall fun t ↦ ?_)
    have hre_cpow : 0 < ((-rayleighContourPath M t) ^ (1 / 2 : ℂ)).re :=
      re_cpow_half_pos_of_mem_slitPlane (neg_rayleighContourPath_mem_slitPlane M t)
    have hexp_norm : ‖Complex.exp (-rayleighContourPath M t -
        (a : ℂ) * (-rayleighContourPath M t) ^ (1 / 2 : ℂ))‖ ≤ Real.exp (1 - M * |t|) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul]
      have hw_re : (rayleighContourPath M t).re = M * |t| - 1 := by simp [rayleighContourPath]
      linarith [mul_pos ha hre_cpow]
    have hderiv_norm : ‖rayleighContourDeriv M t‖ = Real.sqrt (M ^ 2 + 1) := by
      dsimp only [rayleighContourDeriv]
      rw [Complex.norm_def, Complex.normSq_apply]
      split_ifs <;> simp <;> ring_nf
    calc ‖g t‖ = ‖Complex.exp (-rayleighContourPath M t -
            (a : ℂ) * (-rayleighContourPath M t) ^ (1 / 2 : ℂ))‖ * ‖rayleighContourDeriv M t‖ :=
          norm_mul _ _
      _ ≤ Real.exp (1 - M * |t|) * Real.sqrt (M ^ 2 + 1) :=
          mul_le_mul hexp_norm hderiv_norm.le (norm_nonneg _) (Real.exp_pos _).le
      _ = (Real.exp 1 * Real.sqrt (M ^ 2 + 1)) * Real.exp (-M * |t|) := by
          rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
  have hg_eq_pos : ∀ t ≥ (0 : ℝ), g t = F (sPos t) * sPos' t := fun t ht ↦ by
    have h1 : (if 0 ≤ t then M else -M) = M := by split_ifs <;> linarith
    have hd_eq : rayleighContourDeriv M t = (M : ℂ) + Complex.I := by
      dsimp only [rayleighContourDeriv]; rw [h1]
    have hprod : -2 * sPos t * sPos' t = (M : ℂ) + Complex.I := by
      dsimp only [sPos']; field_simp [hsPos_ne t ht]
    dsimp only [g, F, sPos]
    rw [← hzPos_eq t ht, hd_eq]
    calc Complex.exp (zPos t - (a : ℂ) * zPos t ^ (1 / 2 : ℂ)) * ((M : ℂ) + Complex.I)
        = Complex.exp (sPos t ^ 2 - (a : ℂ) * sPos t) * (-2 * sPos t * sPos' t) := by
          rw [hsPos_sq t, hprod]
      _ = -2 * sPos t * Complex.exp (sPos t ^ 2 - (a : ℂ) * sPos t) * sPos' t := by ring
  have hg_eq_neg : ∀ t < (0 : ℝ), g t = F (sNeg t) * sNeg' t := fun t ht ↦ by
    have h1 : (if 0 ≤ t then M else -M) = -M := by split_ifs <;> linarith
    have hd_eq : rayleighContourDeriv M t = (-M : ℂ) + Complex.I := by
      dsimp only [rayleighContourDeriv]; rw [h1]; push_cast; rfl
    have hprod : -2 * sNeg t * sNeg' t = (-M : ℂ) + Complex.I := by
      dsimp only [sNeg']; field_simp [hsNeg_ne t ht.le]
    dsimp only [g, F, sNeg]
    rw [← hzNeg_eq t ht.le, hd_eq]
    calc Complex.exp (zNeg t - (a : ℂ) * zNeg t ^ (1 / 2 : ℂ)) * ((-M : ℂ) + Complex.I)
        = Complex.exp (sNeg t ^ 2 - (a : ℂ) * sNeg t) * (-2 * sNeg t * sNeg' t) := by
          rw [hsNeg_sq t, hprod]
      _ = -2 * sNeg t * Complex.exp (sNeg t ^ 2 - (a : ℂ) * sNeg t) * sNeg' t := by ring
  have hsPos0 : sPos 0 = 1 := by simp [sPos, zPos]
  have hsNeg0 : sNeg 0 = 1 := by simp [sNeg, zNeg]
  have hsPos'_cont : ∀ T ≥ (0 : ℝ), ContinuousOn sPos' (Set.Icc 0 T) := fun T _ ↦
    continuousOn_const.div (continuousOn_const.mul
      (fun t ht ↦ (hsPos_deriv t ht.1).continuousAt.continuousWithinAt))
      fun t ht ↦ mul_ne_zero two_ne_zero (hsPos_ne t ht.1)
  have hsNeg'_cont : ∀ T ≥ (0 : ℝ), ContinuousOn sNeg' (Set.Icc (-T) 0) := fun T _ ↦
    continuousOn_const.div (continuousOn_const.mul
      (fun t ht ↦ (hsNeg_deriv t ht.2).continuousAt.continuousWithinAt))
      fun t ht ↦ mul_ne_zero two_ne_zero (hsNeg_ne t ht.2)
  have hmain_eq : ∀ T ≥ (1 : ℝ),
      ∫ t in (-T)..T, g t =
        (((-Complex.I * (a : ℂ)) * (Real.exp (-a ^ 2 / 4) : ℂ)) *
          (((∫ v in (0 : ℝ)..(sPos T).im, Real.exp (-v ^ 2)) -
            (∫ v in (0 : ℝ)..(sNeg (-T)).im, Real.exp (-v ^ 2)) : ℝ) : ℂ)) +
        ((((-Real.exp (-((sPos T).im ^ 2 + a ^ 2 / 4)) +
            Real.exp (-((sNeg (-T)).im ^ 2 + a ^ 2 / 4))) : ℝ) : ℂ)) -
        (∫ u in (0 : ℝ)..1,
          F ((((1 - u) * (sPos T).re + u * (a / 2) : ℝ) : ℂ) +
              Complex.I * ((sPos T).im : ℂ)) *
            (((a / 2 - (sPos T).re : ℝ) : ℂ))) +
        (∫ u in (0 : ℝ)..1,
          F ((((1 - u) * (sNeg (-T)).re + u * (a / 2) : ℝ) : ℂ) +
              Complex.I * ((sNeg (-T)).im : ℂ)) *
            (((a / 2 - (sNeg (-T)).re : ℝ) : ℂ))) := by
    intro T hT1
    have hT0 : 0 ≤ T := zero_le_one.trans hT1
    have h1 := vContour_homotopy_step hF_deriv hF'_cont (a := a) hT0
      (fun t ht ↦ hsPos_deriv t ht.1) (hsPos'_cont T hT0)
    have h2 := vContour_homotopy_step hF_deriv hF'_cont (a := a) (by linarith : -T ≤ 0)
      (fun t ht ↦ hsNeg_deriv t ht.2) (hsNeg'_cont T hT0)
    have hv1 := vContour_vertical_integral_eval (a := a) hT0
      (fun t ht ↦ hsPos_deriv t ht.1) (hsPos'_cont T hT0)
    have hv2 := vContour_vertical_integral_eval (a := a) (by linarith : -T ≤ 0)
      (fun t ht ↦ hsNeg_deriv t ht.2) (hsNeg'_cont T hT0)
    rw [hsPos0] at h1 hv1
    rw [hsNeg0] at h2 hv2
    have hg_pos_int : ∫ t in (0 : ℝ)..T, g t = ∫ t in (0 : ℝ)..T, F (sPos t) * sPos' t :=
      intervalIntegral.integral_congr fun t ht ↦
        hg_eq_pos t (by rw [Set.uIcc_of_le hT0] at ht; exact ht.1)
    have hg_neg_int : ∫ t in (-T)..0, g t = ∫ t in (-T)..0, F (sNeg t) * sNeg' t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne0] with t ht0 ht_mem
      rw [Set.uIoc_of_le (by linarith : -T ≤ 0)] at ht_mem
      exact hg_eq_neg t (lt_of_le_of_ne ht_mem.2 ht0)
    have hg_add : ∫ t in (-T)..T, g t = (∫ t in (-T)..0, g t) + ∫ t in (0 : ℝ)..T, g t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_int.intervalIntegrable) (hg_int.intervalIntegrable)).symm
    rw [hg_add, hg_neg_int, hg_pos_int]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg] at h1 h2 hv1 hv2 ⊢
    dsimp only [F] at h1 h2 hv1 hv2 ⊢
    linear_combination -h1 - h2 + hv1 + hv2
  have hy_lim : Tendsto (fun T : ℝ ↦ (sPos T).im) atTop atBot ∧
      Tendsto (fun T : ℝ ↦ (sNeg (-T)).im) atTop atTop := by
    have hyPos_bd : ∀ T ≥ (1 : ℝ), (sPos T).im ≤ -Real.sqrt (M * T - 1) := fun T hT1 ↦ by
      have hre : 0 < (sPos T).re := re_cpow_half_pos_of_mem_slitPlane (hzPos_sl T (by linarith))
      have him2 : (sPos T).re * (sPos T).im = -T / 2 := by
        have him := congrArg Complex.im (hsPos_sq T)
        simp only [sq, Complex.mul_im, zPos, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at him
        linarith
      have him_neg : (sPos T).im < 0 := by
        by_contra h
        have : 0 ≤ (sPos T).re * (sPos T).im := mul_nonneg hre.le (not_lt.mp h)
        linarith
      have hsq : (sPos T).re ^ 2 - (sPos T).im ^ 2 = 1 - M * T := by
        have hre' := congrArg Complex.re (hsPos_sq T)
        simp only [sq, Complex.mul_re, zPos, Complex.sub_re, Complex.ofReal_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self] at hre'
        linarith
      have him_sq : M * T - 1 ≤ (-(sPos T).im) ^ 2 := by nlinarith [sq_nonneg (sPos T).re]
      have hrt := Real.sqrt_le_iff.mpr ⟨by linarith, him_sq⟩
      linarith
    have hyNeg_bd : ∀ T ≥ (1 : ℝ), Real.sqrt (M * T - 1) ≤ (sNeg (-T)).im := fun T hT1 ↦ by
      have hre : 0 < (sNeg (-T)).re :=
        re_cpow_half_pos_of_mem_slitPlane (hzNeg_sl (-T) (by linarith))
      have him2 : (sNeg (-T)).re * (sNeg (-T)).im = T / 2 := by
        have him := congrArg Complex.im (hsNeg_sq (-T))
        simp only [sq, Complex.mul_im, zNeg, Complex.sub_im, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Complex.ofReal_neg,
          Complex.neg_re, Complex.ofReal_re] at him
        linarith
      have him_pos : 0 < (sNeg (-T)).im := by
        by_contra h
        have : (sNeg (-T)).re * (sNeg (-T)).im ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hre.le (not_lt.mp h)
        linarith
      have hsq : (sNeg (-T)).re ^ 2 - (sNeg (-T)).im ^ 2 = 1 - M * T := by
        have hre' := congrArg Complex.re (hsNeg_sq (-T))
        simp only [sq, Complex.mul_re, zNeg, Complex.sub_re, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_neg, Complex.neg_im, Complex.ofReal_im,
          zero_mul, neg_zero] at hre'
        linarith
      have him_sq : M * T - 1 ≤ (sNeg (-T)).im ^ 2 := by nlinarith [sq_nonneg (sNeg (-T)).re]
      exact Real.sqrt_le_iff.mpr ⟨him_pos.le, him_sq⟩
    have hsqrt_top : Tendsto (fun T : ℝ ↦ Real.sqrt (M * T - 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((Filter.Tendsto.const_mul_atTop hM tendsto_id).atTop_add tendsto_const_nhds)
    have htop1 : Tendsto (fun T : ℝ ↦ -(sPos T).im) atTop atTop :=
      tendsto_atTop_mono' atTop
        ((eventually_ge_atTop (1 : ℝ)).mono fun T hT1 ↦ by linarith [hyPos_bd T hT1]) hsqrt_top
    exact ⟨(tendsto_neg_atTop_atBot.comp htop1).congr fun _ ↦ neg_neg _,
      tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono hyNeg_bd) hsqrt_top⟩
  have herf_lim :
      Tendsto (fun T : ℝ ↦
          (((∫ v in (0 : ℝ)..(sPos T).im, Real.exp (-v ^ 2)) -
            (∫ v in (0 : ℝ)..(sNeg (-T)).im, Real.exp (-v ^ 2)) : ℝ) : ℂ))
        atTop (𝓝 ((-Real.sqrt Real.pi : ℝ) : ℂ)) := by
    have h1 := tendsto_erf_atTop_and_atBot.2.comp hy_lim.1
    have h2 := tendsto_erf_atTop_and_atBot.1.comp hy_lim.2
    have hsub := h1.sub h2
    have hval : -(Real.sqrt Real.pi / 2) - Real.sqrt Real.pi / 2 = -Real.sqrt Real.pi := by ring
    rw [hval] at hsub
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hsub
  have hexp_y_lim :
      Tendsto (fun T : ℝ ↦ (((-Real.exp (-((sPos T).im ^ 2 + a ^ 2 / 4)) +
          Real.exp (-((sNeg (-T)).im ^ 2 + a ^ 2 / 4))) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hsq1 : Tendsto (fun T : ℝ ↦ (sPos T).im ^ 2 + a ^ 2 / 4) atTop atTop :=
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_abs_atBot_atTop.comp hy_lim.1)).congr
        fun T ↦ by simp [sq_abs]).atTop_add tendsto_const_nhds
    have hsq2 : Tendsto (fun T : ℝ ↦ (sNeg (-T)).im ^ 2 + a ^ 2 / 4) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hy_lim.2).atTop_add tendsto_const_nhds
    have he1 := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq1)).neg
    have he2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq2)
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp (he1.add he2)
    simp only [neg_zero, add_zero, Complex.ofReal_zero] at hc
    exact hc
  have hstrip1 : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..1,
      F ((((1 - u) * (sPos (1 * T)).re + u * (a / 2) : ℝ) : ℂ) +
          Complex.I * ((sPos (1 * T)).im : ℂ)) *
        (((a / 2 - (sPos (1 * T)).re : ℝ) : ℂ))) atTop (𝓝 0) :=
    vContour_strip_tendsto_zero hM ha 1 (Or.inl rfl) fun T hT1 ↦ by
      rw [one_mul]
      exact ⟨re_cpow_half_pos_of_mem_slitPlane (hzPos_sl T (by linarith)),
        by rw [hsPos_sq T, hzPos_eq T (by linarith)]⟩
  have hstrip2 : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..1,
      F ((((1 - u) * (sNeg (-1 * T)).re + u * (a / 2) : ℝ) : ℂ) +
          Complex.I * ((sNeg (-1 * T)).im : ℂ)) *
        (((a / 2 - (sNeg (-1 * T)).re : ℝ) : ℂ))) atTop (𝓝 0) :=
    vContour_strip_tendsto_zero hM ha (-1) (Or.inr rfl) fun T hT1 ↦ by
      rw [neg_one_mul]
      exact ⟨re_cpow_half_pos_of_mem_slitPlane (hzNeg_sl (-T) (by linarith)),
        by rw [hsNeg_sq (-T), hzNeg_eq (-T) (by linarith)]⟩
  have hrhs_tend : Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, g t) atTop
      (𝓝 ((((-Complex.I * (a : ℂ)) * (Real.exp (-a ^ 2 / 4) : ℂ)) *
          ((-Real.sqrt Real.pi : ℝ) : ℂ)))) := by
    have hstrip1' : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..1,
        F ((((1 - u) * (sPos T).re + u * (a / 2) : ℝ) : ℂ) +
            Complex.I * ((sPos T).im : ℂ)) *
          (((a / 2 - (sPos T).re : ℝ) : ℂ))) atTop (𝓝 0) := by
      simpa only [one_mul] using hstrip1
    have hstrip2' : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..1,
        F ((((1 - u) * (sNeg (-T)).re + u * (a / 2) : ℝ) : ℂ) +
            Complex.I * ((sNeg (-T)).im : ℂ)) *
          (((a / 2 - (sNeg (-T)).re : ℝ) : ℂ))) atTop (𝓝 0) := by
      simpa only [neg_one_mul] using hstrip2
    have hlim := ((tendsto_const_nhds (x := ((-Complex.I * (a : ℂ)) *
        (Real.exp (-a ^ 2 / 4) : ℂ))).mul herf_lim).add hexp_y_lim).sub hstrip1' |>.add hstrip2'
    simp only [add_zero, sub_zero] at hlim
    exact hlim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun T hT1 ↦ (hmain_eq T hT1).symm)
  have hint_tend : Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, g t) atTop (𝓝 (∫ t : ℝ, g t)) :=
    intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id
  have hint_val : ∫ t : ℝ, g t =
      ((-Complex.I * (a : ℂ)) * (Real.exp (-a ^ 2 / 4) : ℂ)) * ((-Real.sqrt Real.pi : ℝ) : ℂ) :=
    tendsto_nhds_unique hint_tend hrhs_tend
  change (2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, g t = _
  rw [hint_val, Real.Gamma_one_half_eq, rayleighHalfDensity_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_div]
  calc (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((-Complex.I * (a : ℂ) * (Real.exp (-a ^ 2 / 4) : ℂ)) *
          ((-Real.sqrt Real.pi : ℝ) : ℂ))
      = ((a : ℂ) / 2 * (Real.exp (-a ^ 2 / 4) : ℂ)) *
          ((Real.sqrt Real.pi : ℂ) / (Real.pi : ℂ)) := by
          push_cast; field_simp [hpi, Complex.I_ne_zero]
    _ = (((a : ℂ) / 2 * (Real.exp (-a ^ 2 / 4) : ℂ)) / (Real.sqrt Real.pi : ℂ)) := by
          have hmul : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
          field_simp [hpi, hsqpi]; rw [hmul]

end Combinatorics.Analytic
