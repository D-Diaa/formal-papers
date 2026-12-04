module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import PaperLib.Analysis.MellinTransform.Plancherel
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Barnes's First Lemma via Mellin--Parseval Duality

This module proves **Barnes's first lemma** for the vertical-line contour integral of four Gamma
factors,
$$\int_{-\infty}^{\infty} \Gamma(a + i x)\,\Gamma(b + i x)\,\Gamma(c - i x)\,\Gamma(d - i x)\,dx
  = 2\pi\,\frac{\Gamma(a + c)\,\Gamma(a + d)\,\Gamma(b + c)\,\Gamma(b + d)}
               {\Gamma(a + b + c + d)},$$
whenever $\mathrm{Re}\,a, \mathrm{Re}\,b, \mathrm{Re}\,c, \mathrm{Re}\,d > 0$, together with
complex Euler's second Beta integral on $(0, \infty)$, the `I * x` and conjugate-square
specializations, and concrete non-vacuity and boundary-pole sharpness witnesses.

Rather than shifting contours and summing residues, the proof applies dual-line Mellin--Parseval
duality (`MeasureTheory.integral_cpow_mul_eq_mellin_parseval` at $w = 0$, $\sigma = 0$) directly to
the half-line kernels
$f(t) = \mathbf{1}_{(0,\infty)}(t)\,t^a (1 + t)^{-(a + c)}$ and
$g(t) = \mathbf{1}_{(0,\infty)}(t)\,t^d (1 + t)^{-(b + d)}$,
whose Mellin transforms and product integral evaluate via complex Euler's second Beta integral
(`Complex.integral_Ioi_cpow_mul_one_add_cpow`).

## Main declarations

* `Complex.integrableOn_Ioi_cpow_mul_one_add_cpow`,
  `Complex.integral_Ioi_cpow_mul_one_add_cpow`: complex Euler's second Beta integral
  $\int_0^\infty t^{u - 1}(1 + t)^{-(u + v)}\,dt = B(u, v)$ for $\mathrm{Re}\,u > 0$,
  $\mathrm{Re}\,v > 0$.
* `Complex.integrable_barnes_gamma_prod`, `Complex.integral_barnes_gamma_prod`:
  Lebesgue integrability and exact evaluation of Barnes's first lemma in the `(x : ℂ) * I`
  convention for $\mathrm{Re}\,a, \mathrm{Re}\,b, \mathrm{Re}\,c, \mathrm{Re}\,d > 0$.
* `Complex.integrable_barnes_gamma_prod_I_mul`, `Complex.integral_barnes_gamma_prod_I_mul`:
  equivalent `I * (x : ℂ)` forms.
* `Complex.integrable_barnes_gamma_prod_conj_sq`,
  `Complex.integral_barnes_gamma_prod_conj_sq`: squared-modulus specialization
  $\int_{\mathbb{R}} |\Gamma(a + i x)\,\Gamma(b + i x)|^2\,dx$ for $\mathrm{Re}\,a > 0$,
  $\mathrm{Re}\,b > 0$.
* `Complex.integral_barnes_gamma_prod_one_witness`,
  `Complex.not_integrable_barnes_gamma_prod_zero`: concrete evaluation at $a = b = c = d = 1$
  ($\pi / 3$) and boundary sharpness counterexample at $a = 0$, $b = c = d = 1$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate

namespace Complex

section EulerSecondBeta

/-- Under the chart `x ↦ x / (1 - x)`, Euler's second complex Beta integrand pulls back on
`(0, 1)` to the first Beta integrand `x ^ (u - 1) * (1 - x) ^ (v - 1)`. -/
private lemma abs_deriv_smul_cpow_mul_one_add_cpow (u v : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |((1 - x) ^ 2)⁻¹| •
        ((((x / (1 - x) : ℝ) : ℂ) ^ (u - 1)) *
          (1 + ((x / (1 - x) : ℝ) : ℂ)) ^ (-(u + v))) =
      (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1) := by
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1x_eq : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  have h1x_ne : (1 - (x : ℂ)) ≠ 0 := h1x_eq ▸ ofReal_ne_zero.mpr h1x.ne'
  have h1x_arg : (1 - (x : ℂ)).arg ≠ Real.pi := by
    rw [h1x_eq, arg_ofReal_of_nonneg h1x.le]
    exact Real.pi_ne_zero.symm
  have hbase : (1 + ((x / (1 - x) : ℝ) : ℂ)) = (1 - (x : ℂ))⁻¹ := by
    push_cast
    field_simp
    ring
  have hdiv : (((x / (1 - x) : ℝ) : ℂ) ^ (u - 1)) =
      (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (-(u - 1)) := by
    rw [div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg hx0.le (inv_nonneg.mpr h1x.le),
      ofReal_inv, ← h1x_eq, inv_cpow _ _ h1x_arg, ← cpow_neg]
  rw [real_smul, abs_of_nonneg (by positivity), ofReal_inv, ofReal_pow, ofReal_sub, ofReal_one,
    hbase, hdiv,
    show ((1 - (x : ℂ)) ^ 2)⁻¹ = (1 - (x : ℂ)) ^ (-2 : ℂ) by rw [← cpow_ofNat, ← cpow_neg],
    inv_cpow _ _ h1x_arg, ← cpow_neg, neg_neg, mul_left_comm ((1 - (x : ℂ)) ^ (-2 : ℂ)),
    mul_assoc ((x : ℂ) ^ (u - 1)), ← cpow_add _ _ h1x_ne, ← cpow_add _ _ h1x_ne]
  congr 2
  ring

/-- Complex Euler's second Beta integrand `t ↦ (t : ℂ) ^ (u - 1) * (1 + (t : ℂ)) ^ (-(u + v))`
is integrable on `(0, ∞)` whenever `0 < u.re` and `0 < v.re`. -/
theorem integrableOn_Ioi_cpow_mul_one_add_cpow {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * (1 + (t : ℂ)) ^ (-(u + v))) (Set.Ioi 0) := by
  have hIoo : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1))
      (Set.Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent hu hv)
  have hchart : (fun x : ℝ ↦ x / (1 - x)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]
    norm_num
  rw [← hchart,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun x hx ↦ (TauCeti.hasDerivAt_div_one_sub hx.2.ne).hasDerivWithinAt)
      (TauCeti.strictMonoOn_div_one_sub.injOn.mono Set.Ioo_subset_Iio_self)]
  exact hIoo.congr_fun
    (fun x hx ↦ (abs_deriv_smul_cpow_mul_one_add_cpow u v hx).symm) measurableSet_Ioo

private lemma image_div_one_sub_Ioo_zero_half :
    (fun x : ℝ ↦ x / (1 - x)) '' Set.Ioo (0 : ℝ) (1 / 2) = Set.Ioo (0 : ℝ) 1 := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    have h1x : 0 < 1 - x := by linarith
    exact ⟨div_pos hx0 h1x, (div_lt_one h1x).mpr (by linarith)⟩
  · rintro ⟨hy0, hy1⟩
    have h1y : 0 < 1 + y := by linarith
    refine ⟨y / (1 + y), ⟨div_pos hy0 h1y, (div_lt_iff₀ h1y).mpr (by linarith)⟩, ?_⟩
    field_simp
    ring

/-- **Euler's second Beta integral for complex parameters**: for `u, v : ℂ` with `0 < u.re` and
`0 < v.re`,
`∫ t in Set.Ioi 0, (t : ℂ) ^ (u - 1) * (1 + (t : ℂ)) ^ (-(u + v)) = Complex.betaIntegral u v`. -/
theorem integral_Ioi_cpow_mul_one_add_cpow {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (u - 1) * (1 + (t : ℂ)) ^ (-(u + v)) =
      betaIntegral u v := by
  let F : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (u - 1) * (1 + (t : ℂ)) ^ (-(u + v))
  let G : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)
  have hF_int : IntegrableOn F (Set.Ioi 0) := integrableOn_Ioi_cpow_mul_one_add_cpow hu hv
  have hG_int : IntegrableOn G (Set.Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent hu hv)
  have hchart1 : (fun x : ℝ ↦ x / (1 - x)) '' Set.Ioo (0 : ℝ) (1 / 2) = Set.Ioo (0 : ℝ) 1 :=
    image_div_one_sub_Ioo_zero_half
  have hchart2 : (fun x : ℝ ↦ x / (1 - x)) '' Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 1 / 2) (by norm_num)]
    norm_num
  have hI1 : ∫ t in Set.Ioo (0 : ℝ) 1, F t = ∫ x in Set.Ioo (0 : ℝ) (1 / 2), G x := by
    rw [← hchart1,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun x hx ↦ (TauCeti.hasDerivAt_div_one_sub (by linarith [hx.2])).hasDerivWithinAt)
        (TauCeti.strictMonoOn_div_one_sub.injOn.mono
          (Set.Ioo_subset_Iio_self.trans (Set.Iio_subset_Iio (by norm_num))))]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      abs_deriv_smul_cpow_mul_one_add_cpow u v ⟨hx.1, by linarith [hx.2]⟩
  have hI2 : ∫ t in Set.Ioi (1 : ℝ), F t = ∫ x in Set.Ioo (1 / 2 : ℝ) 1, G x := by
    rw [← hchart2,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun x hx ↦ (TauCeti.hasDerivAt_div_one_sub hx.2.ne).hasDerivWithinAt)
        (TauCeti.strictMonoOn_div_one_sub.injOn.mono Set.Ioo_subset_Iio_self)]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      abs_deriv_smul_cpow_mul_one_add_cpow u v ⟨by linarith [hx.1], hx.2⟩
  have hsplit_F : ∫ t in Set.Ioi (0 : ℝ), F t =
      (∫ t in Set.Ioo (0 : ℝ) 1, F t) + ∫ t in Set.Ioi (1 : ℝ), F t := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union hdisj measurableSet_Ioi (hF_int.mono_set Set.Ioc_subset_Ioi_self)
        (hF_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hsplit_G : ∫ x in Set.Ioo (0 : ℝ) 1, G x =
      (∫ x in Set.Ioo (0 : ℝ) (1 / 2), G x) + ∫ x in Set.Ioo (1 / 2 : ℝ) 1, G x := by
    have hunion : Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioo 0 1 := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩
        rcases le_or_gt x (1 / 2) with hx | hx
        · exact Or.inl ⟨h0, hx⟩
        · exact Or.inr ⟨hx, h1⟩
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
    have hsub1 : Set.Ioc (0 : ℝ) (1 / 2) ⊆ Set.Ioo 0 1 := fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    have hsub2 : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo 0 1 := fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioo (hG_int.mono_set hsub1)
        (hG_int.mono_set hsub2),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  change ∫ t in Set.Ioi (0 : ℝ), F t = betaIntegral u v
  rw [hsplit_F, hI1, hI2, ← hsplit_G, betaIntegral,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

end EulerSecondBeta

section MellinKernels

private def barnesKernel (u v : ℂ) : ℝ → ℂ :=
  Set.indicator (Set.Ioi 0) fun t : ℝ ↦ (t : ℂ) ^ u * (1 + (t : ℂ)) ^ (-(u + v))

private lemma mellinConvergent_barnesKernel {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    MellinConvergent (barnesKernel u v) 0 := by
  refine (integrableOn_Ioi_cpow_mul_one_add_cpow hu hv).congr_fun (fun t ht ↦ ?_)
    measurableSet_Ioi
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  rw [barnesKernel, Set.indicator_of_mem ht, smul_eq_mul, zero_sub, ← mul_assoc,
    ← cpow_add _ _ ht0, neg_add_eq_sub]

private lemma memLp_two_mellinMeasure_barnesKernel {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    MemLp (barnesKernel u v) 2 (mellinMeasure 0) := by
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  have hcont_pow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ u) (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      continuousAt_ofReal_cpow_const t u (Or.inr (ne_of_gt ht))
  have hcont_add : ContinuousOn (fun t : ℝ ↦ (1 + (t : ℂ)) ^ (-(u + v))) (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      (continuousAt_cpow_const (Or.inl (by simp; linarith [mem_Ioi.mp ht]))).comp
        (continuousAt_const.add continuous_ofReal.continuousAt)
  have hcont_rpow : ContinuousOn (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1 / 2)) (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht))
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1 / 2) • barnesKernel u v t)
      (volume.restrict (Set.Ioi 0)) := by
    refine ((hcont_rpow.aestronglyMeasurable measurableSet_Ioi).smul
      ((hcont_pow.mul hcont_add).aestronglyMeasurable measurableSet_Ioi)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change t ^ ((0 : ℝ) - 1 / 2) • ((t : ℂ) ^ u * (1 + (t : ℂ)) ^ (-(u + v))) =
      t ^ ((0 : ℝ) - 1 / 2) • barnesKernel u v t
    rw [barnesKernel, Set.indicator_of_mem ht]
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint := TauCeti.integrableOn_rpow_mul_one_add_rpow (a := 2 * u.re) (b := 2 * v.re)
    (by linarith) (by linarith)
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  have h1t : 0 < 1 + t := by linarith
  have hnorm : ‖t ^ ((0 : ℝ) - 1 / 2) • barnesKernel u v t‖ =
      t ^ ((0 : ℝ) - 1 / 2) * (t ^ u.re * (1 + t) ^ (-(u.re + v.re))) := by
    rw [barnesKernel, Set.indicator_of_mem ht, norm_smul, Real.norm_of_nonneg
        (Real.rpow_nonneg ht0.le _), norm_mul, norm_cpow_eq_rpow_re_of_pos ht0,
      show 1 + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos h1t, neg_re, add_re]
  symm
  rw [hnorm]
  calc (t ^ ((0 : ℝ) - 1 / 2) * (t ^ u.re * (1 + t) ^ (-(u.re + v.re)))) ^ 2
      = (t ^ ((0 : ℝ) - 1 / 2)) ^ (2 : ℕ) * (t ^ u.re) ^ (2 : ℕ) *
          ((1 + t) ^ (-(u.re + v.re))) ^ (2 : ℕ) := by ring
    _ = t ^ (((0 : ℝ) - 1 / 2) * 2 + u.re * 2) * (1 + t) ^ (-(u.re + v.re) * 2) := by
        rw [← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht0.le,
          ← Real.rpow_natCast (t ^ u.re), ← Real.rpow_mul ht0.le,
          ← Real.rpow_natCast ((1 + t) ^ _), ← Real.rpow_mul h1t.le,
          ← Real.rpow_add ht0]
        push_cast
        rfl
    _ = t ^ (2 * u.re - 1) * (1 + t) ^ (-(2 * u.re + 2 * v.re)) := by
        congr 2 <;> ring_nf

private lemma mellin_barnesKernel {u v s : ℂ} (hs1 : -u.re < s.re) (hs2 : s.re < v.re) :
    mellin (barnesKernel u v) s = betaIntegral (u + s) (v - s) := by
  have hus : 0 < (u + s).re := by simp; linarith
  have hvs : 0 < (v - s).re := by simp; linarith
  rw [mellin, ← integral_Ioi_cpow_mul_one_add_cpow hus hvs]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  rw [barnesKernel, Set.indicator_of_mem ht, smul_eq_mul, ← mul_assoc, ← cpow_add _ _ ht0]
  congr 2 <;> ring_nf

private lemma mellin_barnesKernel_prod {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (y : ℝ) :
    Gamma (a + c) * Gamma (b + d) *
        (mellin (barnesKernel a c) ((0 : ℝ) + (y : ℂ) * I) *
          mellin (barnesKernel d b) ((0 : ℂ) - ((0 : ℝ) + (y : ℂ) * I))) =
      Gamma (a + (y : ℂ) * I) * Gamma (b + (y : ℂ) * I) *
        Gamma (c - (y : ℂ) * I) * Gamma (d - (y : ℂ) * I) := by
  have hΓac : Gamma (a + c) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓbd : Gamma (b + d) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hf_eq : mellin (barnesKernel a c) ((0 : ℝ) + (y : ℂ) * I) =
      Gamma (a + (y : ℂ) * I) * Gamma (c - (y : ℂ) * I) / Gamma (a + c) := by
    rw [mellin_barnesKernel (by simp; linarith) (by simp; linarith),
      betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by simpa using hc),
      show a + ((0 : ℝ) + (y : ℂ) * I) = a + (y : ℂ) * I by simp,
      show c - ((0 : ℝ) + (y : ℂ) * I) = c - (y : ℂ) * I by simp,
      show a + (y : ℂ) * I + (c - (y : ℂ) * I) = a + c by ring]
  have hg_eq : mellin (barnesKernel d b) ((0 : ℂ) - ((0 : ℝ) + (y : ℂ) * I)) =
      Gamma (d - (y : ℂ) * I) * Gamma (b + (y : ℂ) * I) / Gamma (b + d) := by
    rw [mellin_barnesKernel (by simp; linarith) (by simp; linarith),
      betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hd) (by simpa using hb),
      show d + ((0 : ℂ) - ((0 : ℝ) + (y : ℂ) * I)) = d - (y : ℂ) * I by simp [sub_eq_add_neg],
      show b - ((0 : ℂ) - ((0 : ℝ) + (y : ℂ) * I)) = b + (y : ℂ) * I by simp,
      show d - (y : ℂ) * I + (b + (y : ℂ) * I) = b + d by ring]
  rw [hf_eq, hg_eq]
  field_simp [hΓac, hΓbd]

end MellinKernels

section BarnesFirstLemma

/-- **Integrability in Barnes's first lemma**: for complex parameters `a, b, c, d` with
`0 < a.re`, `0 < b.re`, `0 < c.re`, and `0 < d.re`, the vertical Gamma product
`x ↦ Gamma (a + x * I) * Gamma (b + x * I) * Gamma (c - x * I) * Gamma (d - x * I)`
is Lebesgue integrable on `ℝ`. -/
theorem integrable_barnes_gamma_prod {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    Integrable (fun x : ℝ ↦
      Gamma (a + (x : ℂ) * I) * Gamma (b + (x : ℂ) * I) *
        Gamma (c - (x : ℂ) * I) * Gamma (d - (x : ℂ) * I)) volume := by
  have hint := integrable_mellin_mul_mellin_sub (w := (0 : ℂ)) (σ := (0 : ℝ))
    (mellinConvergent_barnesKernel ha hc) (memLp_two_mellinMeasure_barnesKernel ha hc)
    (by simpa using mellinConvergent_barnesKernel hd hb)
    (by simpa using memLp_two_mellinMeasure_barnesKernel hd hb)
  exact (hint.const_mul (Gamma (a + c) * Gamma (b + d))).congr
    (.of_forall (mellin_barnesKernel_prod ha hb hc hd))

/-- **Barnes's first lemma**: for complex parameters `a, b, c, d` with `0 < a.re`, `0 < b.re`,
`0 < c.re`, and `0 < d.re`,
`∫ x : ℝ, Gamma (a + x * I) * Gamma (b + x * I) * Gamma (c - x * I) * Gamma (d - x * I) =
  (2 * Real.pi : ℂ) * (Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) /
    Gamma (a + b + c + d))`. -/
theorem integral_barnes_gamma_prod {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    ∫ x : ℝ,
        Gamma (a + (x : ℂ) * I) * Gamma (b + (x : ℂ) * I) *
          Gamma (c - (x : ℂ) * I) * Gamma (d - (x : ℂ) * I) =
      (2 * Real.pi : ℂ) *
        (Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) /
          Gamma (a + b + c + d)) := by
  let f := barnesKernel a c
  let g := barnesKernel d b
  have hparseval := integral_cpow_mul_eq_mellin_parseval (f := f) (g := g) (w := (0 : ℂ))
    (σ := (0 : ℝ))
    (mellinConvergent_barnesKernel ha hc) (memLp_two_mellinMeasure_barnesKernel ha hc)
    (by simpa using mellinConvergent_barnesKernel hd hb)
    (by simpa using memLp_two_mellinMeasure_barnesKernel hd hb)
  have had : 0 < (a + d).re := by simp; linarith
  have hbc : 0 < (b + c).re := by simp; linarith
  have hΓac : Gamma (a + c) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓbd : Gamma (b + d) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓtot : Gamma (a + b + c + d) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hlhs : (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((0 : ℂ) - 1) * f t * g t) =
      Gamma (a + d) * Gamma (b + c) / Gamma (a + b + c + d) := by
    have heq : (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((0 : ℂ) - 1) * f t * g t) =
        ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (a + d - 1) * (1 + (t : ℂ)) ^ (-((a + d) + (b + c))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
      have h1t : (1 + (t : ℂ)) ≠ 0 := by
        rw [show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; rfl]
        exact ofReal_ne_zero.mpr (by linarith [mem_Ioi.mp ht])
      dsimp only [f, g]
      rw [barnesKernel, barnesKernel, Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      calc (t : ℂ) ^ ((0 : ℂ) - 1) * ((t : ℂ) ^ a * (1 + (t : ℂ)) ^ (-(a + c))) *
            ((t : ℂ) ^ d * (1 + (t : ℂ)) ^ (-(d + b)))
          = ((t : ℂ) ^ ((0 : ℂ) - 1) * (t : ℂ) ^ a * (t : ℂ) ^ d) *
              ((1 + (t : ℂ)) ^ (-(a + c)) * (1 + (t : ℂ)) ^ (-(d + b))) := by ring
        _ = (t : ℂ) ^ (a + d - 1) * (1 + (t : ℂ)) ^ (-((a + d) + (b + c))) := by
            rw [← cpow_add _ _ ht0, ← cpow_add _ _ ht0, ← cpow_add _ _ h1t]
            congr 2 <;> ring_nf
    rw [heq, integral_Ioi_cpow_mul_one_add_cpow had hbc,
      betaIntegral_eq_Gamma_mul_div _ _ had hbc, show (a + d) + (b + c) = a + b + c + d by ring]
  let J : ℂ := ∫ x : ℝ,
    Gamma (a + (x : ℂ) * I) * Gamma (b + (x : ℂ) * I) *
      Gamma (c - (x : ℂ) * I) * Gamma (d - (x : ℂ) * I)
  let K : ℂ := ∫ y : ℝ,
    mellin f ((0 : ℝ) + (y : ℂ) * I) * mellin g ((0 : ℂ) - ((0 : ℝ) + (y : ℂ) * I))
  have hrhs : Gamma (a + c) * Gamma (b + d) * K = J := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall (mellin_barnesKernel_prod ha hb hc hd))
  have hmul := congrArg ((2 * Real.pi : ℂ) * (Gamma (a + c) * Gamma (b + d)) * ·) hparseval
  rw [hlhs] at hmul
  have hrhs_eq : (2 * Real.pi : ℂ) * (Gamma (a + c) * Gamma (b + d)) * ((2 * Real.pi : ℂ)⁻¹ * K) =
      J := by
    calc (2 * Real.pi : ℂ) * (Gamma (a + c) * Gamma (b + d)) * ((2 * Real.pi : ℂ)⁻¹ * K)
        = (Gamma (a + c) * Gamma (b + d) * K) * ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹) := by
          ring
      _ = J := by rw [mul_inv_cancel₀ h2pi, mul_one, hrhs]
  rw [hrhs_eq] at hmul
  change J = _
  rw [← hmul]
  field_simp [hΓtot]

/-- Integrability in Barnes's first lemma in the `I * (x : ℂ)` convention. -/
theorem integrable_barnes_gamma_prod_I_mul {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    Integrable (fun x : ℝ ↦
      Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ)) *
        Gamma (c - I * (x : ℂ)) * Gamma (d - I * (x : ℂ))) volume := by
  refine (integrable_barnes_gamma_prod ha hb hc hd).congr (.of_forall fun x ↦ ?_)
  simp only [mul_comm (x : ℂ) I]

/-- **Barnes's first lemma** in the `I * (x : ℂ)` convention: for `a, b, c, d : ℂ` with
`0 < a.re`, `0 < b.re`, `0 < c.re`, and `0 < d.re`,
`∫ x : ℝ, Gamma (a + I * x) * Gamma (b + I * x) * Gamma (c - I * x) * Gamma (d - I * x) =
  (2 * Real.pi : ℂ) * (Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) /
    Gamma (a + b + c + d))`. -/
theorem integral_barnes_gamma_prod_I_mul {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    ∫ x : ℝ,
        Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ)) *
          Gamma (c - I * (x : ℂ)) * Gamma (d - I * (x : ℂ)) =
      (2 * Real.pi : ℂ) *
        (Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) /
          Gamma (a + b + c + d)) := by
  rw [← integral_barnes_gamma_prod ha hb hc hd]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [mul_comm (x : ℂ) I]

private lemma norm_sq_gamma_prod_eq (a b : ℂ) (x : ℝ) :
    ((‖Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ)) *
        Gamma (starRingEnd ℂ a - I * (x : ℂ)) * Gamma (starRingEnd ℂ b - I * (x : ℂ)) := by
  have hconj (w : ℂ) :
      starRingEnd ℂ (Gamma (w + I * (x : ℂ))) = Gamma (starRingEnd ℂ w - I * (x : ℂ)) := by
    rw [← Gamma_conj]
    congr 1
    simp [sub_eq_add_neg]
  have hnorm : ((‖Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))) *
        starRingEnd ℂ (Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))) := by
    rw [mul_conj, normSq_eq_norm_sq]
  rw [hnorm, map_mul, hconj a, hconj b]
  ring

/-- Integrability of the squared-modulus vertical Gamma product
`x ↦ ((‖Gamma (a + I * x) * Gamma (b + I * x)‖ ^ 2 : ℝ) : ℂ)` for `0 < a.re` and `0 < b.re`. -/
theorem integrable_barnes_gamma_prod_conj_sq {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Integrable (fun x : ℝ ↦
      ((‖Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ)) volume := by
  refine (integrable_barnes_gamma_prod_I_mul ha hb (c := starRingEnd ℂ a) (d := starRingEnd ℂ b)
    (by simpa using ha) (by simpa using hb)).congr (.of_forall fun x ↦ ?_)
  exact (norm_sq_gamma_prod_eq a b x).symm

/-- **Conjugate-square specialization of Barnes's first lemma**: for `a, b : ℂ` with `0 < a.re`
and `0 < b.re`,
`∫ x : ℝ, ((‖Gamma (a + I * x) * Gamma (b + I * x)‖ ^ 2 : ℝ) : ℂ) =
  (2 * Real.pi : ℂ) * (Gamma (a + starRingEnd ℂ a) * Gamma (a + starRingEnd ℂ b) *
    Gamma (starRingEnd ℂ a + b) * Gamma (b + starRingEnd ℂ b) /
    Gamma (a + starRingEnd ℂ a + b + starRingEnd ℂ b))`. -/
theorem integral_barnes_gamma_prod_conj_sq {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ x : ℝ, ((‖Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) *
        (Gamma (a + starRingEnd ℂ a) * Gamma (a + starRingEnd ℂ b) *
          Gamma (starRingEnd ℂ a + b) * Gamma (b + starRingEnd ℂ b) /
          Gamma (a + starRingEnd ℂ a + b + starRingEnd ℂ b)) := by
  have h := integral_barnes_gamma_prod_I_mul ha hb (c := starRingEnd ℂ a) (d := starRingEnd ℂ b)
    (by simpa using ha) (by simpa using hb)
  have hint :
      (∫ x : ℝ, ((‖Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
      ∫ x : ℝ,
        Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ)) *
          Gamma (starRingEnd ℂ a - I * (x : ℂ)) * Gamma (starRingEnd ℂ b - I * (x : ℂ)) :=
    integral_congr_ae (.of_forall fun x ↦ norm_sq_gamma_prod_eq a b x)
  rw [hint, h, add_comm b (starRingEnd ℂ a), add_right_comm a b (starRingEnd ℂ a)]

end BarnesFirstLemma

section Witnesses

/-- Concrete non-vacuity witness for Barnes's first lemma: at `a = b = c = d = 1`,
`∫ x : ℝ, Gamma (1 + x * I) * Gamma (1 + x * I) * Gamma (1 - x * I) * Gamma (1 - x * I) =
  Real.pi / 3`. -/
theorem integral_barnes_gamma_prod_one_witness :
    ∫ x : ℝ,
        Gamma ((1 : ℂ) + (x : ℂ) * I) * Gamma ((1 : ℂ) + (x : ℂ) * I) *
          Gamma ((1 : ℂ) - (x : ℂ) * I) * Gamma ((1 : ℂ) - (x : ℂ) * I) =
      (Real.pi / 3 : ℂ) := by
  have h := integral_barnes_gamma_prod (a := (1 : ℂ)) (b := (1 : ℂ)) (c := (1 : ℂ))
    (d := (1 : ℂ)) (by simp) (by simp) (by simp) (by simp)
  have h2 : Gamma (2 : ℂ) = 1 := by simp
  have h4 : Gamma (4 : ℂ) = 6 := by
    rw [show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial_succ]
  rw [h, show (1 : ℂ) + 1 = 2 by norm_num,
    show (2 : ℂ) + 1 + 1 = 4 by norm_num, h2, h4]
  ring

/-- Boundary sharpness witness for Barnes's first lemma: at `a = 0`, `b = c = d = 1`, the
vertical Gamma product fails to be Lebesgue integrable because `Γ(i x)` has a `1 / |x|` pole at
`x = 0`. -/
theorem not_integrable_barnes_gamma_prod_zero :
    ¬ Integrable (fun x : ℝ ↦
      Gamma ((0 : ℂ) + (x : ℂ) * I) * Gamma ((1 : ℂ) + (x : ℂ) * I) *
        Gamma ((1 : ℂ) - (x : ℂ) * I) * Gamma ((1 : ℂ) - (x : ℂ) * I)) volume := by
  intro hint
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume := by
    refine ((hint.norm.integrableOn (s := Set.Ioo (0 : ℝ) 1)).const_mul
      (Real.exp (2 * Real.pi))).mono'
      ((measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hxi_ne : (x : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hx0.ne') I_ne_zero
    have h1x : ‖Gamma ((1 : ℂ) + (x : ℂ) * I)‖ = x * ‖Gamma ((x : ℂ) * I)‖ := by
      rw [add_comm (1 : ℂ), Gamma_add_one _ hxi_ne, norm_mul, norm_mul, norm_real,
        Real.norm_eq_abs, abs_of_pos hx0, norm_I, mul_one]
    have h1mx : ‖Gamma ((1 : ℂ) - (x : ℂ) * I)‖ = x * ‖Gamma ((x : ℂ) * I)‖ := by
      have hsub := norm_Gamma_sub_mul_I 1 x
      simpa using hsub.trans h1x
    have hrefl : x * ‖Gamma ((x : ℂ) * I)‖ ^ 2 = Real.pi / Real.sinh (Real.pi * x) := by
      have h := abs_mul_norm_Gamma_mul_I_sq_eq hx0.ne'
      rwa [abs_of_pos hx0] at h
    have hsinh_le : Real.sinh (Real.pi * x) ≤ Real.pi * x * Real.exp (Real.pi * x) := by
      have hexp := Real.add_one_le_exp (-2 * (Real.pi * x))
      have h1 : 1 - Real.exp (-2 * (Real.pi * x)) ≤ 2 * (Real.pi * x) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (Real.pi * x)).le
      have hlhs : Real.exp (Real.pi * x) * (1 - Real.exp (-2 * (Real.pi * x))) =
          2 * Real.sinh (Real.pi * x) := by
        rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]
        ring_nf
      linarith
    have hsinh_pi : Real.sinh (Real.pi * x) ≤ Real.pi * x * Real.exp Real.pi := by
      have hexp_le : Real.exp (Real.pi * x) ≤ Real.exp Real.pi :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      exact hsinh_le.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hsinh_pos : 0 < Real.sinh (Real.pi * x) := by
      rw [Real.sinh_eq]
      exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos]))) two_pos
    have hquot : Real.exp (-Real.pi) * x⁻¹ ≤ Real.pi / Real.sinh (Real.pi * x) := by
      rw [Real.exp_neg, ← mul_inv, ← one_div,
        div_le_div_iff₀ (mul_pos (Real.exp_pos Real.pi) hx0) hsinh_pos, one_mul]
      calc Real.sinh (Real.pi * x) ≤ Real.pi * x * Real.exp Real.pi := hsinh_pi
        _ = Real.pi * (Real.exp Real.pi * x) := by ring
    have hnorm_eq :
        ‖Gamma ((0 : ℂ) + (x : ℂ) * I) * Gamma ((1 : ℂ) + (x : ℂ) * I) *
            Gamma ((1 : ℂ) - (x : ℂ) * I) * Gamma ((1 : ℂ) - (x : ℂ) * I)‖ =
          x * (x * ‖Gamma ((x : ℂ) * I)‖ ^ 2) ^ 2 := by
      rw [zero_add, norm_mul, norm_mul, norm_mul, h1x, h1mx]
      ring
    have hlow : Real.exp (-2 * Real.pi) * x⁻¹ ≤
        ‖Gamma ((0 : ℂ) + (x : ℂ) * I) * Gamma ((1 : ℂ) + (x : ℂ) * I) *
            Gamma ((1 : ℂ) - (x : ℂ) * I) * Gamma ((1 : ℂ) - (x : ℂ) * I)‖ := by
      rw [hnorm_eq, hrefl]
      have hsq : (Real.exp (-Real.pi) * x⁻¹) ^ 2 ≤ (Real.pi / Real.sinh (Real.pi * x)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hquot 2
      have hexp2 : Real.exp (-2 * Real.pi) = (Real.exp (-Real.pi)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      calc Real.exp (-2 * Real.pi) * x⁻¹ = x * (Real.exp (-Real.pi) * x⁻¹) ^ 2 := by
            rw [hexp2, mul_pow]
            field_simp [hx0.ne']
        _ ≤ x * (Real.pi / Real.sinh (Real.pi * x)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hx0.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_neg_one]
    have hexp_cancel : Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi) = 1 := by
      rw [← Real.exp_add, show 2 * Real.pi + -2 * Real.pi = 0 by ring, Real.exp_zero]
    calc x⁻¹ = (Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi)) * x⁻¹ := by
          rw [hexp_cancel, one_mul]
      _ = Real.exp (2 * Real.pi) * (Real.exp (-2 * Real.pi) * x⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one (s := -1)).mp hint_Ioo
  norm_num at hiff

end Witnesses

end Complex
