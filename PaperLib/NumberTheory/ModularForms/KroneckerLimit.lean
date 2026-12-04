module

public import PaperLib.NumberTheory.ModularForms.LatticeEpstein
public import Mathlib.NumberTheory.ModularForms.DedekindEta

import PaperLib.NumberTheory.LSeries.DirichletEta.SpecialValues
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Topology.Algebra.InfiniteSum.Field
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Kronecker's First Limit Formula for Lattice Epstein Zeta

This module establishes Kronecker's first limit formula at $s = 0$ (both unnormalized and
$y^s$-normalized) for the Fourier-Mellin analytic continuation
`Complex.epsteinLatticeZetaCont` defined in
`PaperLib.NumberTheory.ModularForms.LatticeEpstein`.

Evaluating the Glasser-type integral at $s = 0$ gives $K_{n,k}(\tau, 0) =
\frac{\cos(2\pi k n x)}{k} e^{-2\pi n k y}$, whose double sum evaluates via the complex
logarithm Taylor series to $-4 \sum_{n=1}^{\infty} \log |1 - e^{2\pi i n \tau}|$.
Differentiating `Complex.epsteinLatticeZetaCont` at $s = 0$ and combining with Dedekind's
$\eta$-product yields $Z_{\mathrm{cont}}(\tau, 0) = -1$ and
$Z_{\mathrm{cont}}'(\tau, 0) = -\log(4 \pi^2 |\eta(\tau)|^4)$, together with the
$y^s$-normalized corollary $(y^s Z_{\mathrm{cont}}(\tau, s))'_{s=0} =
-\log(4 \pi^2 y |\eta(\tau)|^4)$.

## Main declarations

- `Real.integral_rpow_neg_three_halves_mul_exp`: Glasser-type integral formula
  $\int_0^\infty t^{-3/2} e^{-at - b/t}\,dt = \sqrt{\pi/b}\,e^{-2\sqrt{ab}}$ for $a, b > 0$.
- `Complex.epsteinLatticeZetaKTerm_zero`: explicit evaluation of $K_{n,k}(\tau, 0)$.
- `UpperHalfPlane.kroneckerLimit_zero`, `UpperHalfPlane.deriv_kroneckerLimit_zero`,
  `UpperHalfPlane.exp_neg_deriv_kroneckerLimit_zero`,
  `UpperHalfPlane.exp_neg_re_deriv_kroneckerLimit_zero`: Kronecker's first limit formula at $s = 0$.
- `UpperHalfPlane.im_cpow_mul_epsteinLatticeZetaCont_zero`,
  `UpperHalfPlane.deriv_im_cpow_mul_epsteinLatticeZetaCont_zero`,
  `UpperHalfPlane.exp_neg_deriv_im_cpow_mul_epsteinLatticeZetaCont_zero`: $y^s$-normalized
  corollaries at $s = 0$.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter PaperLib.DirichletEta
open UpperHalfPlane hiding I
open scoped Real Topology

section ElementaryIntegral

private lemma integrableOn_exp_neg_sq_add_div_sq (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ α * Real.exp (-a * u ^ 2 - b / u ^ 2)) (Ioi 0) := by
  have hint := Real.integrableOn_rpow_mul_exp_neg_add_div (α := (α - 1) / 2) ha hb
  rw [← integrableOn_Ioi_comp_rpow_iff' (f := fun t : ℝ ↦ t ^ ((α - 1) / 2) *
    Real.exp (-a * t - b / t)) (p := 2) (by norm_num)] at hint
  refine hint.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
  have hu0 : 0 < u := hu
  simp only [smul_eq_mul]
  rw [← Real.rpow_mul hu0.le]
  have h1 : (2 : ℝ) * ((α - 1) / 2) = α - 1 := by ring
  rw [h1, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  have h2 : u * u ^ (α - 1) = u ^ α := by
    conv_lhs => lhs; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu0]
    ring_nf
  rw [← mul_assoc, h2]

/-- Glasser-type integral evaluation on $(0, \infty)$: for $a, b > 0$,
$$\int_0^\infty t^{-3/2} \exp(-at - b/t)\,dt = \sqrt{\frac{\pi}{b}}\,e^{-2\sqrt{ab}}.$$ -/
theorem Real.integral_rpow_neg_three_halves_mul_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-a * t - b / t) =
      √(Real.pi / b) * Real.exp (-2 * √(a * b)) := by
  let I : ℝ := ∫ u in Ioi (0 : ℝ), u ^ (-2 : ℝ) * Real.exp (-a * u ^ 2 - b / u ^ 2)
  let J : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-a * u ^ 2 - b / u ^ 2)
  have hI_int : IntegrableOn
      (fun u : ℝ ↦ u ^ (-2 : ℝ) * Real.exp (-a * u ^ 2 - b / u ^ 2)) (Ioi 0) :=
    integrableOn_exp_neg_sq_add_div_sq (-2) ha hb
  have hJ_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u ^ 2 - b / u ^ 2)) (Ioi 0) := by
    simpa using integrableOn_exp_neg_sq_add_div_sq 0 ha hb
  have hK_eq : ∫ t in Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-a * t - b / t) = 2 * I := by
    have hcomp := integral_comp_rpow_Ioi
      (fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) * Real.exp (-a * t - b / t)) (by norm_num : (2 : ℝ) ≠ 0)
    rw [← hcomp, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := hu
    simp only [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
    have hpow : (u ^ 2) ^ (-3 / 2 : ℝ) = u ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast u 2, Nat.cast_ofNat, ← Real.rpow_mul hu0.le]
      norm_num
    have hmul : u * u ^ (-3 : ℝ) = u ^ (-2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu0]
      norm_num
    rw [hpow]
    calc
      2 * u * (u ^ (-3 : ℝ) * Real.exp (-a * u ^ 2 - b / u ^ 2)) =
          2 * ((u * u ^ (-3 : ℝ)) * Real.exp (-a * u ^ 2 - b / u ^ 2)) := by ring
      _ = 2 * (u ^ (-2 : ℝ) * Real.exp (-a * u ^ 2 - b / u ^ 2)) := by rw [hmul]
  -- Symmetrize `J` and `I` via `u ↦ √(b / a) / v`.
  have hsymm : √a * J = √b * I := by
    let c : ℝ := √(b / a)
    have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hb ha)
    have hc2 : c ^ 2 = b / a := Real.sq_sqrt (div_pos hb ha).le
    have h1 := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-a * u ^ 2 - b / u ^ 2)) 0 hc
    rw [mul_zero, smul_eq_mul] at h1
    have h2 : ∫ v in Ioi (0 : ℝ), Real.exp (-b * v ^ 2 - a / v ^ 2) = c⁻¹ * J := by
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv0 : 0 < v := hv
      have ha1 : a * (c * v) ^ 2 = b * v ^ 2 := by
        rw [mul_pow, hc2]; field_simp
      have hb1 : b / (c * v) ^ 2 = a / v ^ 2 := by
        rw [mul_pow, hc2]; field_simp
      simp only [neg_mul]
      rw [ha1, hb1]
    have h3 := integral_comp_rpow_Ioi
      (fun v : ℝ ↦ Real.exp (-b * v ^ 2 - a / v ^ 2)) (by norm_num : (-1 : ℝ) ≠ 0)
    have hI_symm : I = ∫ v in Ioi (0 : ℝ), Real.exp (-b * v ^ 2 - a / v ^ 2) := by
      rw [← h3]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      simp only [smul_eq_mul, abs_neg, abs_one, one_mul,
        show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg_one, inv_pow]
      ring_nf
      simp only [inv_inv]
    rw [← hI_symm] at h2
    have hJ : J = c * I := by
      calc
        J = c * (c⁻¹ * J) := by field_simp [hc.ne']
        _ = c * I := by rw [h2]
    rw [hJ]
    dsimp only [c]
    rw [Real.sqrt_div hb.le]
    field_simp [Real.sqrt_ne_zero'.mpr ha]
  -- Apply Glasser substitution `φ u = √a * u - √b / u` on `Ioi 0`.
  let φ : ℝ → ℝ := fun u ↦ √a * u - √b / u
  let φ' : ℝ → ℝ := fun u ↦ √a + √b * u ^ (-2 : ℝ)
  have hφ' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' u) (Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hlin : HasDerivAt (fun x : ℝ ↦ √a * x) (√a) u := by
      simpa using (hasDerivAt_id u).const_mul (√a)
    have hinv : HasDerivAt (fun x : ℝ ↦ √b / x) (-√b * u ^ (-2 : ℝ)) u := by
      have hd : HasDerivAt (fun x : ℝ ↦ √b * x⁻¹) (√b * -(u ^ 2)⁻¹) u :=
        (hasDerivAt_inv hu0).const_mul (√b)
      have hd' := hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ div_eq_mul_inv (√b) x)
      convert hd' using 1
      rw [Real.rpow_neg hu.le, Real.rpow_two]
      ring
    exact (hlin.sub hinv).hasDerivWithinAt.congr_deriv (by simp only [φ']; ring)
  have hφ_mono : MonotoneOn φ (Ioi 0) := by
    intro u hu v hv huv
    have hu0 : 0 < u := hu
    have hv0 : 0 < v := hv
    have h1 : √a * u ≤ √a * v := mul_le_mul_of_nonneg_left huv (Real.sqrt_nonneg a)
    have h2 : √b / v ≤ √b / u := div_le_div_of_nonneg_left (Real.sqrt_nonneg b) hu0 huv
    linarith [show φ u = √a * u - √b / u from rfl, show φ v = √a * v - √b / v from rfl]
  have hφ_img : φ '' Ioi 0 = univ := by
    ext w
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    let disc := √(w ^ 2 + 4 * √(a * b))
    have hdisc_pos : 0 < 4 * √(a * b) := by positivity
    have hw_lt : |w| < disc := by
      rw [← Real.sqrt_sq (abs_nonneg w), sq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
    let u := (w + disc) / (2 * √a)
    have hu_pos : 0 < u := by
      have hw1 : -disc < w := by linarith [(neg_abs_le w), hw_lt]
      have hsa : 0 < √a := Real.sqrt_pos.mpr ha
      exact div_pos (by linarith) (by positivity)
    refine ⟨u, hu_pos, ?_⟩
    have hdisc_sq : disc ^ 2 = w ^ 2 + 4 * √(a * b) :=
      Real.sq_sqrt (by positivity)
    have hprod : (w + disc) * (disc - w) = 4 * √(a * b) := by linarith [hdisc_sq]
    have hsq_ab : √a * √b = √(a * b) := (Real.sqrt_mul ha.le b).symm
    have hwd : w + disc ≠ 0 := by
      have : -disc < w := by linarith [(neg_abs_le w), hw_lt]
      linarith
    have hsa : √a ≠ 0 := Real.sqrt_ne_zero'.mpr ha
    have hsb : √b ≠ 0 := Real.sqrt_ne_zero'.mpr hb
    simp only [φ, u]
    calc
      √a * ((w + disc) / (2 * √a)) - √b / ((w + disc) / (2 * √a))
          = (w + disc) / 2 - (2 * (√a * √b)) / (w + disc) := by
            field_simp
      _ = (w + disc) / 2 - (2 * √(a * b)) / (w + disc) := by rw [hsq_ab]
      _ = (w + disc) / 2 - (disc - w) / 2 := by
            congr 1
            rw [div_eq_iff hwd]
            linarith [hprod]
      _ = w := by ring
  have hglasser := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    hφ' hφ_mono (fun w : ℝ ↦ Real.exp (-w ^ 2))
  have hgauss : ∫ x : ℝ, Real.exp (-x ^ 2) = √Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [hφ_img, setIntegral_univ, hgauss] at hglasser
  have hrhs : ∫ u in Ioi (0 : ℝ), φ' u • Real.exp (-(φ u) ^ 2) =
      Real.exp (2 * √(a * b)) * (√a * J + √b * I) := by
    have hsq : ∀ u ∈ Ioi (0 : ℝ),
        φ' u • Real.exp (-(φ u) ^ 2) =
          Real.exp (2 * √(a * b)) *
            (√a * Real.exp (-a * u ^ 2 - b / u ^ 2) +
              √b * (u ^ (-2 : ℝ) * Real.exp (-a * u ^ 2 - b / u ^ 2))) := by
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu
      have hsq1 : -(φ u) ^ 2 = 2 * √(a * b) + (-a * u ^ 2 - b / u ^ 2) := by
        have hsa : (√a) ^ 2 = a := Real.sq_sqrt ha.le
        have hsb : (√b) ^ 2 = b := Real.sq_sqrt hb.le
        have hsq_ab : √a * √b = √(a * b) := (Real.sqrt_mul ha.le b).symm
        simp only [φ]
        calc
          -(√a * u - √b / u) ^ 2 =
              -((√a) ^ 2 * u ^ 2 - 2 * (√a * √b) + (√b) ^ 2 / u ^ 2) := by
                field_simp; ring
          _ = 2 * √(a * b) + (-a * u ^ 2 - b / u ^ 2) := by
                rw [hsa, hsb, hsq_ab]; ring
      rw [smul_eq_mul, hsq1, Real.exp_add]
      simp only [φ']
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hsq, integral_const_mul,
      integral_add (hJ_int.const_mul _) (hI_int.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hrhs] at hglasser
  have hfinal : √Real.pi = Real.exp (2 * √(a * b)) * (√b * (2 * I)) := by
    calc
      √Real.pi = Real.exp (2 * √(a * b)) * (√a * J + √b * I) := hglasser
      _ = Real.exp (2 * √(a * b)) * (√b * I + √b * I) := by rw [hsymm]
      _ = Real.exp (2 * √(a * b)) * (√b * (2 * I)) := by ring
  rw [hK_eq]
  have hsb : √b ≠ 0 := Real.sqrt_ne_zero'.mpr hb
  have hexp_ne : Real.exp (2 * √(a * b)) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.sqrt_div Real.pi_pos.le, neg_mul, Real.exp_neg]
  field_simp [hsb, hexp_ne]
  linarith [hfinal]

end ElementaryIntegral

namespace Complex

/-- At $s = 0$, the Fourier-Mellin Bessel term evaluates explicitly to
$$K_{n,k}(\tau, 0) = \frac{\cos(2\pi k n x)}{k}\,e^{-2\pi n k y}.$$ -/
@[simp]
theorem epsteinLatticeZetaKTerm_zero (τ : UpperHalfPlane) (n k : ℕ+) :
    epsteinLatticeZetaKTerm τ 0 n k =
      ((Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * τ.re) / (k : ℝ) *
        Real.exp (-2 * Real.pi * (n : ℝ) * (k : ℝ) * τ.im) : ℝ) : ℂ) := by
  rw [epsteinLatticeZetaKTerm_def]
  have hint :
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((0 : ℂ) - 3 / 2 : ℂ) *
        (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t) : ℂ) =
      (((1 / (k : ℝ) * Real.exp (-2 * Real.pi * (n : ℝ) * (k : ℝ) * τ.im)) : ℝ) : ℂ) := by
    let g : ℝ → ℝ := fun t ↦ t ^ (-3 / 2 : ℝ) *
      Real.exp (-(Real.pi * ((n : ℝ) * τ.im) ^ 2) * t - (Real.pi * (k : ℝ) ^ 2) / t)
    have hfun :
        EqOn
          (fun t : ℝ ↦ (t : ℂ) ^ ((0 : ℂ) - 3 / 2 : ℂ) *
            (Real.exp (-Real.pi * t * ((n : ℝ) * τ.im) ^ 2 - Real.pi * (k : ℝ) ^ 2 / t) : ℂ))
          (fun t : ℝ ↦ (g t : ℂ))
          (Ioi 0) := by
      intro t (ht : 0 < t)
      dsimp only [g]
      rw [zero_sub, show (-(3 / 2 : ℂ)) = ((-3 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul]
      congr 3
      ring
    have hof : ∫ t in Ioi (0 : ℝ), (g t : ℂ) = ((∫ t in Ioi (0 : ℝ), g t : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ))) (f := g)
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, hof]
    congr 1
    dsimp only [g]
    rw [Real.integral_rpow_neg_three_halves_mul_exp (by positivity) (by positivity)]
    have hsq1 : √(Real.pi / (Real.pi * (k : ℝ) ^ 2)) = 1 / (k : ℝ) := by
      rw [div_mul_eq_div_div, div_self Real.pi_ne_zero, one_div, Real.sqrt_inv,
        Real.sqrt_sq (Nat.cast_nonneg _), one_div]
    have hsq2 : √(Real.pi * ((n : ℝ) * τ.im) ^ 2 * (Real.pi * (k : ℝ) ^ 2)) =
        Real.pi * (n : ℝ) * (k : ℝ) * τ.im := by
      rw [show Real.pi * ((n : ℝ) * τ.im) ^ 2 * (Real.pi * (k : ℝ) ^ 2) =
          (Real.pi * (n : ℝ) * (k : ℝ) * τ.im) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hsq1, hsq2]
    ring_nf
  rw [hint, ← Complex.ofReal_mul]
  congr 1
  ring

private lemma four_mul_tsum_epsteinLatticeZetaKTerm_zero (τ : UpperHalfPlane) :
    4 * ∑' p : ℕ+ × ℕ+, epsteinLatticeZetaKTerm τ 0 p.1 p.2 =
      ((-4 * ∑' n : ℕ,
        Real.log ‖1 - Complex.exp (2 * Real.pi * I * (τ : ℂ)) ^ (n + 1)‖ : ℝ) : ℂ) := by
  let q : ℂ := Complex.exp (2 * Real.pi * I * (τ : ℂ))
  have hq_norm : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by
    dsimp only [q]
    rw [Complex.norm_exp]
    have hre : (2 * Real.pi * I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by
      have hτ : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * I := (Complex.re_add_im (τ : ℂ)).symm
      rw [show 2 * (Real.pi : ℂ) * I * (τ : ℂ) =
          ((-2 * Real.pi * τ.im : ℝ) : ℂ) + ((2 * Real.pi * τ.re : ℝ) : ℂ) * I by
        rw [hτ]; ring_nf; simp only [Complex.I_sq]; push_cast; ring]
      rw [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    rw [hre]
  have hq_lt : ‖q‖ < 1 := by
    rw [hq_norm, Real.exp_lt_one_iff]
    have hy : 0 < τ.im := τ.im_pos
    nlinarith [Real.pi_pos]
  let r : ℕ+ → ℂ := fun n ↦ q ^ (n : ℕ)
  have hr_lt : ∀ n : ℕ+, ‖r n‖ < 1 := fun n ↦ by
    dsimp only [r]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq_lt n.ne_zero
  have hr_sum : Summable r := by
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hq_lt).comp_injective
      PNat.coe_injective).of_norm_bounded_eventually (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [r, Function.comp_def]
    rw [norm_pow]
  have hlog_sum : Summable fun n : ℕ+ ↦ -Complex.log (1 - r n) :=
    (Complex.summable_log_one_add_of_summable hr_sum.neg).neg
  have htaylor_sum : Summable fun ie : ℕ+ × ℕ ↦ r ie.1 ^ (ie.2 + 1) / ((ie.2 : ℂ) + 1) :=
    Complex.summable_taylorSeries_neg_log hr_sum hr_lt
  have hre_taylor :
      (∑' ie : ℕ+ × ℕ, r ie.1 ^ (ie.2 + 1) / ((ie.2 : ℂ) + 1)).re =
        ∑' n : ℕ+, -Real.log ‖1 - r n‖ := by
    rw [Complex.tsum_taylorSeries_neg_log hr_lt, ← Complex.reCLM_apply,
      Complex.reCLM.map_tsum hlog_sum]
    refine tsum_congr fun n ↦ ?_
    simp only [Complex.reCLM_apply, neg_re, Complex.log_re]
  have heq_re :
      (∑' p : ℕ+ × ℕ+, epsteinLatticeZetaKTerm τ 0 p.1 p.2) =
        ((∑' ie : ℕ+ × ℕ, r ie.1 ^ (ie.2 + 1) / ((ie.2 : ℂ) + 1)).re : ℂ) := by
    let e : ℕ+ × ℕ+ ≃ ℕ+ × ℕ := Equiv.prodCongr (Equiv.refl ℕ+) Equiv.pnatEquivNat
    have hterm (p : ℕ+ × ℕ+) :
        epsteinLatticeZetaKTerm τ 0 p.1 p.2 =
          ((r (e p).1 ^ ((e p).2 + 1) / (((e p).2 : ℂ) + 1)).re : ℂ) := by
      rw [epsteinLatticeZetaKTerm_zero]
      congr 1
      dsimp only [e, r, q]
      rw [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.pnatEquivNat_apply]
      have hsucc : p.2.natPred + 1 = (p.2 : ℕ) := PNat.natPred_add_one p.2
      rw [hsucc, ← pow_mul, ← Complex.exp_nat_mul]
      have hcast : (((p.2.natPred : ℕ) : ℂ) + 1) = ((p.2 : ℝ) : ℂ) := by
        exact_mod_cast hsucc
      rw [hcast]
      have harg : ↑((p.1 : ℕ) * (p.2 : ℕ)) * (2 * (Real.pi : ℂ) * I * (τ : ℂ)) =
          ((-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) * τ.im : ℝ) : ℂ) +
            ((2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re : ℝ) : ℂ) * I := by
        have hτ : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * I := (Complex.re_add_im (τ : ℂ)).symm
        rw [hτ]
        ring_nf
        simp only [Complex.I_sq]
        push_cast
        ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
      have hnum :
          ((Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) * τ.im) : ℂ) *
            ((Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) : ℂ) +
              (Real.sin (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) : ℂ) * I)) /
            ((p.2 : ℝ) : ℂ) =
          ((Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) / (p.2 : ℝ) *
            Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) * τ.im) : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) / (p.2 : ℝ) *
            Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) * τ.im) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hnum, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    rw [tsum_congr hterm, e.tsum_eq fun ie ↦
        ((r ie.1 ^ (ie.2 + 1) / ((ie.2 : ℂ) + 1)).re : ℂ),
      ← Complex.ofReal_tsum]
    simp only [← Complex.reCLM_apply, Complex.reCLM.map_tsum htaylor_sum]
  have hlog_nat : ∑' n : ℕ+, -Real.log ‖1 - r n‖ =
      -∑' n : ℕ, Real.log ‖1 - q ^ (n + 1)‖ := by
    rw [tsum_neg]
    congr 1
    refine (tsum_congr fun n : ℕ+ ↦ ?_).trans
      (Equiv.pnatEquivNat.tsum_eq fun m : ℕ ↦ Real.log ‖1 - q ^ (m + 1)‖)
    simp only [r, Equiv.pnatEquivNat_apply, PNat.natPred_add_one]
  rw [heq_re, hre_taylor, hlog_nat]
  push_cast
  ring

end Complex

namespace UpperHalfPlane

open scoped ModularForm

private lemma coe_mem_upperHalfPlaneSet' (τ : UpperHalfPlane) :
    (τ : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
  simpa [UpperHalfPlane.upperHalfPlaneSet] using τ.im_pos

/-- **Kronecker's first limit formula (constant term at $s = 0$)**: the analytic continuation
of the 2D lattice Epstein zeta function evaluates to $-1$ at $s = 0$ for every
$\tau \in \mathbb{H}$. -/
@[simp]
theorem kroneckerLimit_zero (τ : UpperHalfPlane) :
    Complex.epsteinLatticeZetaCont τ 0 = -1 := by
  rw [Complex.epsteinLatticeZetaCont_def, mul_zero, riemannZeta_zero, Complex.Gamma_zero,
    inv_zero]
  ring_nf

private lemma hasDerivAt_inv_Gamma_zero :
    HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) 1 0 := by
  simpa using Complex.hasDerivAt_inv_Gamma_neg_nat 0

/-- **Kronecker's first limit formula (derivative at $s = 0$)**: for every $\tau \in \mathbb{H}$,
$$Z_{\mathrm{cont}}'(\tau, 0) = -\log\!\left(4 \pi^2 |\eta(\tau)|^4\right).$$ -/
theorem deriv_kroneckerLimit_zero (τ : UpperHalfPlane) :
    deriv (Complex.epsteinLatticeZetaCont τ) 0 =
      -((Real.log (4 * Real.pi ^ 2 * ‖η (τ : ℂ)‖ ^ 4) : ℝ) : ℂ) := by
  have heq : Complex.epsteinLatticeZetaCont τ = fun s : ℂ ↦
      2 * riemannZeta (2 * s) +
        (Complex.Gamma s)⁻¹ *
          (2 * (√Real.pi : ℂ) * Complex.Gamma (s - 1 / 2) * (τ.im : ℂ) ^ (1 - 2 * s) *
            riemannZeta (2 * s - 1)) +
        (Complex.Gamma s)⁻¹ *
          (4 * (Real.pi : ℂ) ^ s *
            ∑' p : ℕ+ × ℕ+, Complex.epsteinLatticeZetaKTerm τ s p.1 p.2) := by
    ext s
    rw [Complex.epsteinLatticeZetaCont_def]
    ring
  have hd1 : HasDerivAt (fun s : ℂ ↦ 2 * riemannZeta (2 * s))
      (-((Real.log (4 * Real.pi ^ 2) : ℝ) : ℂ)) 0 := by
    have hlin : HasDerivAt (fun s : ℂ ↦ 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
    have hζ : HasDerivAt riemannZeta (deriv riemannZeta (2 * (0 : ℂ))) (2 * 0) :=
      (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℂ ↦ 2 * riemannZeta (2 * s))
        (2 * (deriv riemannZeta (2 * (0 : ℂ)) * 2)) 0 := by
      simpa only [Function.comp_def] using (hζ.comp 0 hlin).const_mul (2 : ℂ)
    convert hcomp using 1
    rw [mul_zero, deriv_riemannZeta_zero]
    have h4pi : Real.log (4 * Real.pi ^ 2) = 2 * Real.log (2 * Real.pi) := by
      rw [show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring, Real.log_pow, Nat.cast_ofNat]
    have hlog2pi : Complex.log (2 * (Real.pi : ℂ)) = (Real.log (2 * Real.pi) : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_log (by positivity)]
    rw [h4pi, hlog2pi]
    push_cast
    ring
  let h₂ : ℂ → ℂ := fun s ↦ 2 * (√Real.pi : ℂ) * Complex.Gamma (s - 1 / 2) *
    (τ.im : ℂ) ^ (1 - 2 * s) * riemannZeta (2 * s - 1)
  have hh₂_diff : DifferentiableAt ℂ h₂ 0 := by
    have hG : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (s - 1 / 2)) 0 := by
      refine (Complex.analyticAt_Gamma fun n hn ↦ ?_).differentiableAt.comp 0
        ((hasDerivAt_id (0 : ℂ)).sub_const (1 / 2 : ℂ)).differentiableAt
      have hre := congrArg Complex.re hn
      simp only [zero_sub, div_ofNat_re, one_re, neg_re, natCast_re] at hre
      have h1 : (2 : ℝ) * (n : ℝ) = 1 := by linarith
      have h2 : 2 * n = 1 := by exact_mod_cast h1
      omega
    have hy : DifferentiableAt ℂ (fun s : ℂ ↦ (τ.im : ℂ) ^ (1 - 2 * s)) 0 := by
      refine DifferentiableAt.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr τ.im_ne_zero))
      exact ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).const_sub 1 |>.differentiableAt
    have hζ : DifferentiableAt ℂ (fun s : ℂ ↦ riemannZeta (2 * s - 1)) 0 := by
      have hd : DifferentiableAt ℂ riemannZeta (2 * (0 : ℂ) - 1) :=
        differentiableAt_riemannZeta (by norm_num)
      exact hd.comp 0 (((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).sub_const 1).differentiableAt
    exact (((hG.const_mul _).mul hy).mul hζ)
  have hh₂_val : h₂ 0 = ((Real.pi * τ.im / 3 : ℝ) : ℂ) := by
    dsimp only [h₂]
    have hG_neg_half : Complex.Gamma (-(1 / 2 : ℂ)) = -2 * (√Real.pi : ℂ) := by
      have h := Complex.Gamma_add_one (-(1 / 2 : ℂ)) (by norm_num)
      rw [show -(1 / 2 : ℂ) + 1 = (1 / 2 : ℂ) by norm_num, Complex.Gamma_one_half_eq] at h
      have hsqrt : (√Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num
      rw [← hsqrt] at h
      linear_combination 2 * h
    have hζ_neg_one : riemannZeta (-1 : ℂ) = -1 / 12 := riemannZeta_neg_one
    rw [zero_sub, mul_zero, sub_zero, zero_sub, Complex.cpow_one, hG_neg_half, hζ_neg_one]
    have hsqrt_sq : (√Real.pi : ℂ) * (√Real.pi : ℂ) = (Real.pi : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    calc
      2 * (√Real.pi : ℂ) * (-2 * (√Real.pi : ℂ)) * (τ.im : ℂ) * (-1 / 12)
        = ((√Real.pi : ℂ) * (√Real.pi : ℂ)) * (τ.im : ℂ) / 3 := by ring
      _ = ((Real.pi * τ.im / 3 : ℝ) : ℂ) := by rw [hsqrt_sq]; push_cast; ring
  have hd2 : HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹ * h₂ s)
      ((Real.pi * τ.im / 3 : ℝ) : ℂ) 0 := by
    have hm := hasDerivAt_inv_Gamma_zero.mul hh₂_diff.hasDerivAt
    rw [Complex.Gamma_zero, inv_zero, zero_mul, add_zero, one_mul, hh₂_val] at hm
    exact hm
  let h₃ : ℂ → ℂ := fun s ↦ 4 * (Real.pi : ℂ) ^ s *
    ∑' p : ℕ+ × ℕ+, Complex.epsteinLatticeZetaKTerm τ s p.1 p.2
  have hh₃_diff : DifferentiableAt ℂ h₃ 0 := by
    have hpi : DifferentiableAt ℂ (fun s : ℂ ↦ (Real.pi : ℂ) ^ s) 0 :=
      (differentiableAt_id (𝕜 := ℂ)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hK : DifferentiableAt ℂ
        (fun s : ℂ ↦ ∑' p : ℕ+ × ℕ+, Complex.epsteinLatticeZetaKTerm τ s p.1 p.2) 0 :=
      (Complex.differentiable_tsum_epsteinLatticeZetaKTerm τ) 0
    exact (hpi.const_mul 4).mul hK
  have hh₃_val : h₃ 0 =
      ((-4 * ∑' n : ℕ, Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1)‖ :
        ℝ) : ℂ) := by
    dsimp only [h₃]
    rw [Complex.cpow_zero, mul_one]
    exact Complex.four_mul_tsum_epsteinLatticeZetaKTerm_zero τ
  have hd3 : HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹ * h₃ s)
      ((-4 * ∑' n : ℕ, Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1)‖ :
        ℝ) : ℂ) 0 := by
    have hm := hasDerivAt_inv_Gamma_zero.mul hh₃_diff.hasDerivAt
    rw [Complex.Gamma_zero, inv_zero, zero_mul, add_zero, one_mul, hh₃_val] at hm
    exact hm
  have hsum : HasDerivAt (Complex.epsteinLatticeZetaCont τ)
      (-((Real.log (4 * Real.pi ^ 2) : ℝ) : ℂ) + ((Real.pi * τ.im / 3 : ℝ) : ℂ) +
        ((-4 * ∑' n : ℕ,
          Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1)‖ : ℝ) : ℂ))
      0 := by
    rw [heq]
    exact (hd1.add hd2).add hd3
  rw [hsum.deriv]
  have hη : Real.log ‖η (τ : ℂ)‖ =
      -Real.pi * τ.im / 12 +
        ∑' n : ℕ, Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1)‖ := by
    have hq_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ < 1 := by
      rw [Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by
        have hτ : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I :=
          (Complex.re_add_im (τ : ℂ)).symm
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) =
            ((-2 * Real.pi * τ.im : ℝ) : ℂ) + ((2 * Real.pi * τ.re : ℝ) : ℂ) * Complex.I by
          rw [hτ]; ring_nf; simp only [Complex.I_sq]; push_cast; ring]
        rw [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      rw [hre, Real.exp_lt_one_iff]
      have hy : 0 < τ.im := τ.im_pos
      nlinarith [Real.pi_pos]
    have hprod_mult : Multipliable fun n : ℕ ↦
        1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1) :=
      ModularForm.multipliable_one_sub_pow hq_norm
    have hprod_ne : ∀ n : ℕ,
        1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1) ≠ 0 := by
      intro n
      have h1 := ModularForm.one_sub_eta_q_ne_zero n (coe_mem_upperHalfPlaneSet' τ)
      rwa [ModularForm.eta_q_eq_pow] at h1
    have hlog_summable : Summable fun n : ℕ ↦
        Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1)‖ := by
      have hgeom : Summable fun n : ℕ ↦
          ‖-(Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1))‖ := by
        simpa [norm_neg, norm_pow] using
          (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq_norm)
      simpa [sub_eq_add_neg] using hgeom.summable_log_norm_one_add
    have hprod_norm :
        Real.log ‖∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1))‖ =
          ∑' n : ℕ, Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1)‖ := by
      rw [Multipliable.norm_tprod hprod_mult,
        ← Real.rexp_tsum_eq_tprod (fun n ↦ norm_pos_iff.mpr (hprod_ne n)) hlog_summable,
        Real.log_exp]
    have heta_eq := TauCeti.ModularForm.eta_eq_exp_mul_tprod (τ : ℂ)
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 24)‖ =
        Real.exp (-Real.pi * τ.im / 12) := by
      rw [Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) / 24).re = -Real.pi * τ.im / 12 := by
        have hτ : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I :=
          (Complex.re_add_im (τ : ℂ)).symm
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) / 24 =
            ((-Real.pi * τ.im / 12 : ℝ) : ℂ) +
              ((Real.pi * τ.re / 12 : ℝ) : ℂ) * Complex.I by
          rw [hτ]; ring_nf; simp only [Complex.I_sq]; push_cast; ring]
        rw [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      rw [hre]
    have hη_ne : ‖η (τ : ℂ)‖ = Real.exp (-Real.pi * τ.im / 12) *
        ‖∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1))‖ := by
      rw [heta_eq, norm_mul, hexp_norm]
    have hprod_pos :
        0 < ‖∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1))‖ := by
      have hne := ModularForm.eta_tprod_ne_zero (coe_mem_upperHalfPlaneSet' τ)
      simp_rw [ModularForm.eta_q_eq_pow] at hne
      exact norm_pos_iff.mpr hne
    rw [hη_ne, Real.log_mul (Real.exp_pos _).ne' hprod_pos.ne', Real.log_exp, hprod_norm]
  have hη_ne : ‖η (τ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero (coe_mem_upperHalfPlaneSet' τ))
  have hlog_final : Real.log (4 * Real.pi ^ 2 * ‖η (τ : ℂ)‖ ^ 4) =
      Real.log (4 * Real.pi ^ 2) - Real.pi * τ.im / 3 +
        4 * ∑' n : ℕ,
          Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n + 1)‖ := by
    rw [Real.log_mul (by positivity) (pow_ne_zero 4 hη_ne), Real.log_pow, Nat.cast_ofNat, hη]
    ring
  rw [hlog_final]
  push_cast
  ring

/-- Exponential form of Kronecker's first limit formula at $s = 0$:
$$\exp\!\left(-Z_{\mathrm{cont}}'(\tau, 0)\right) = 4 \pi^2 |\eta(\tau)|^4.$$ -/
theorem exp_neg_deriv_kroneckerLimit_zero (τ : UpperHalfPlane) :
    Complex.exp (-deriv (Complex.epsteinLatticeZetaCont τ) 0) =
      ((4 * Real.pi ^ 2 * ‖η (τ : ℂ)‖ ^ 4 : ℝ) : ℂ) := by
  have hpos : 0 < 4 * Real.pi ^ 2 * ‖η (τ : ℂ)‖ ^ 4 := by
    have hη : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero (coe_mem_upperHalfPlaneSet' τ)
    positivity
  rw [deriv_kroneckerLimit_zero, neg_neg, ← Complex.ofReal_exp, Real.exp_log hpos]

/-- Real-part exponential form of Kronecker's first limit formula at $s = 0$:
$$\exp\!\left(-\mathrm{Re}\,Z_{\mathrm{cont}}'(\tau, 0)\right) = 4 \pi^2 |\eta(\tau)|^4.$$ -/
theorem exp_neg_re_deriv_kroneckerLimit_zero (τ : UpperHalfPlane) :
    Real.exp (-(deriv (Complex.epsteinLatticeZetaCont τ) 0).re) =
      4 * Real.pi ^ 2 * ‖η (τ : ℂ)‖ ^ 4 := by
  have hpos : 0 < 4 * Real.pi ^ 2 * ‖η (τ : ℂ)‖ ^ 4 := by
    have hη : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero (coe_mem_upperHalfPlaneSet' τ)
    positivity
  rw [deriv_kroneckerLimit_zero, neg_re, Complex.ofReal_re, neg_neg, Real.exp_log hpos]

/-- Constant term at $s = 0$ of the $y^s$-normalized lattice Epstein zeta function:
$$y^0 Z_{\mathrm{cont}}(\tau, 0) = -1.$$ -/
theorem im_cpow_mul_epsteinLatticeZetaCont_zero (τ : UpperHalfPlane) :
    (τ.im : ℂ) ^ (0 : ℂ) * Complex.epsteinLatticeZetaCont τ 0 = -1 := by
  rw [Complex.cpow_zero, one_mul, kroneckerLimit_zero]

/-- **Kronecker's first limit formula ($y^s$-normalized derivative at $s = 0$)**:
$$\left.\frac{d}{ds}\left(y^s Z_{\mathrm{cont}}(\tau, s)\right)\right|_{s=0} =
-\log\!\left(4 \pi^2 y |\eta(\tau)|^4\right).$$ -/
theorem deriv_im_cpow_mul_epsteinLatticeZetaCont_zero (τ : UpperHalfPlane) :
    deriv (fun s : ℂ ↦ (τ.im : ℂ) ^ s * Complex.epsteinLatticeZetaCont τ s) 0 =
      -((Real.log (4 * Real.pi ^ 2 * τ.im * ‖η (τ : ℂ)‖ ^ 4) : ℝ) : ℂ) := by
  have hy : HasDerivAt (fun s : ℂ ↦ (τ.im : ℂ) ^ s) (Real.log τ.im : ℂ) 0 := by
    simpa [Complex.ofReal_log τ.im_pos.le] using
      (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr τ.im_ne_zero))
  have hZ : HasDerivAt (Complex.epsteinLatticeZetaCont τ)
      (deriv (Complex.epsteinLatticeZetaCont τ) 0) 0 :=
    (Complex.analyticAt_epsteinLatticeZetaCont_zero τ).differentiableAt.hasDerivAt
  have hprod : HasDerivAt (fun s : ℂ ↦ (τ.im : ℂ) ^ s * Complex.epsteinLatticeZetaCont τ s)
      ((Real.log τ.im : ℂ) * Complex.epsteinLatticeZetaCont τ 0 +
        (τ.im : ℂ) ^ (0 : ℂ) * deriv (Complex.epsteinLatticeZetaCont τ) 0) 0 :=
    hy.mul hZ
  rw [hprod.deriv, Complex.cpow_zero, one_mul, kroneckerLimit_zero, deriv_kroneckerLimit_zero]
  have hη : ‖η (τ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero (coe_mem_upperHalfPlaneSet' τ))
  have hlog : Real.log (4 * Real.pi ^ 2 * τ.im * ‖η (τ : ℂ)‖ ^ 4) =
      Real.log τ.im + Real.log (4 * Real.pi ^ 2 * ‖η (τ : ℂ)‖ ^ 4) := by
    rw [show 4 * Real.pi ^ 2 * τ.im * ‖η (τ : ℂ)‖ ^ 4 =
        τ.im * (4 * Real.pi ^ 2 * ‖η (τ : ℂ)‖ ^ 4) by ring,
      Real.log_mul τ.im_ne_zero (by positivity)]
  rw [hlog, Complex.ofReal_add]
  ring

/-- Exponential form of the $y^s$-normalized Kronecker first limit formula at $s = 0$:
$$\exp\!\left(-\left.\frac{d}{ds}\left(y^s Z_{\mathrm{cont}}(\tau, s)\right)\right|_{s=0}\right) =
4 \pi^2 y |\eta(\tau)|^4.$$ -/
theorem exp_neg_deriv_im_cpow_mul_epsteinLatticeZetaCont_zero (τ : UpperHalfPlane) :
    Complex.exp (-deriv (fun s : ℂ ↦ (τ.im : ℂ) ^ s * Complex.epsteinLatticeZetaCont τ s) 0) =
      ((4 * Real.pi ^ 2 * τ.im * ‖η (τ : ℂ)‖ ^ 4 : ℝ) : ℂ) := by
  have hpos : 0 < 4 * Real.pi ^ 2 * τ.im * ‖η (τ : ℂ)‖ ^ 4 := by
    have hη : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero (coe_mem_upperHalfPlaneSet' τ)
    have hy : 0 < τ.im := τ.im_pos
    positivity
  rw [deriv_im_cpow_mul_epsteinLatticeZetaCont_zero, neg_neg, ← Complex.ofReal_exp,
    Real.exp_log hpos]

end UpperHalfPlane
