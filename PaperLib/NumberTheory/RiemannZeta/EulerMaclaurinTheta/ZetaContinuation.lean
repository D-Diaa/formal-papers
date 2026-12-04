module

public import PaperLib.NumberTheory.LSeries.RiemannXi.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

/-!
# Euler-Maclaurin Continuation, Even Zeta Values, Theta Mellin Integral, and Edge Nonvanishing

This module develops four classical analytic foundations of the Riemann zeta function under
standard Lean axioms:

1. **First-order Euler-Maclaurin continuation on `{s : ℂ | 0 < s.re}`**: defines the tail
   integral `zetaEulerMaclaurinTail`, establishes its integrability, norm bound `1 / s.re`,
   holomorphicity, finite partial-summation identity, analytic continuation
   `riemannZeta s = s / (s - 1) - s * zetaEulerMaclaurinTail s`, the evaluation
   `zetaEulerMaclaurinTail 1 = 1 - γ`, residue `1` at `s = 1`, and constant term `γ`.
2. **Euler's exact even-integer evaluations**: proves the Bernoulli formula for `ζ(2k)` (`k ≥ 1`),
   along with `ζ(2) = π² / 6`, `ζ(4) = π⁴ / 90`, and positivity of `Re(ζ(2k))`.
3. **Jacobi theta Mellin representation and functional symmetry**: derives the Mellin integral
   relating `completedRiemannZeta` to `jacobiTheta`, its symmetric split-at-`1` form via modular
   inversion `jacobiTheta_S_smul`, and links `completedRiemannZeta₀` and the canonical
   `riemannXi` function to this symmetric theta integral with `riemannXi (1 - s) = riemannXi s`.
4. **Mertens / de la Vallée Poussin edge nonvanishing**: proves `3 + 4 cos θ + cos(2θ) ≥ 0`,
   deduces the `3-4-1` norm product bound from the Euler-log series, and proves
   `riemannZeta s ≠ 0` on the boundary line `s.re = 1`, together with concrete witnesses.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Real Nat ArithmeticFunction.vonMangoldt

namespace NumberTheory.ZetaClassCumulative

/-! ## Section 1: First-Order Euler-Maclaurin Continuation on `Re(s) > 0` -/

/-- The first-order Euler-Maclaurin tail integral
`∫_{1}^{∞} {x} x^{-s-1} dx` for the Riemann zeta function. -/
@[expose] noncomputable def zetaEulerMaclaurinTail (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)

theorem zetaEulerMaclaurinTail_def (s : ℂ) :
    zetaEulerMaclaurinTail s =
      ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := rfl

private lemma measurable_fract_cpow (s : ℂ) :
    AEStronglyMeasurable (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have h1 : Measurable (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_fract
  have h2 : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) :=
    ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hx ↦
      Complex.ofReal_mem_slitPlane.mpr (lt_trans zero_lt_one hx)
  exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)

private lemma norm_fract_cpow_le {s : ℂ} {x : ℝ} (hx : 1 < x) :
    ‖((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ x ^ (-s.re - 1) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg x),
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (-s - 1).re = -s.re - 1 := by simp
  rw [hre]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) (Int.fract_lt_one x).le

/-- The Euler-Maclaurin tail integrand `{x} x^{-s-1}` is integrable on `(1, ∞)` whenever
`0 < s.re`. -/
theorem integrableOn_fract_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (-s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hdom.mono' (measurable_fract_cpow s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_fract_cpow_le hx

/-- The Euler-Maclaurin tail satisfies `‖zetaEulerMaclaurinTail s‖ ≤ 1 / s.re` for `0 < s.re`. -/
theorem norm_zetaEulerMaclaurinTail_le {s : ℂ} (hs : 0 < s.re) :
    ‖zetaEulerMaclaurinTail s‖ ≤ 1 / s.re := by
  rw [zetaEulerMaclaurinTail_def]
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (-s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  calc
    ‖∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
        ≤ ∫ x in Set.Ioi (1 : ℝ), ‖((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioi (1 : ℝ), x ^ (-s.re - 1) :=
          setIntegral_mono_on (integrableOn_fract_cpow hs).norm hdom measurableSet_Ioi
            fun _ hx ↦ norm_fract_cpow_le hx
    _ = 1 / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
            show (-s.re - 1 + 1 : ℝ) = -s.re by ring, Real.one_rpow]
          field_simp [hs.ne']

private lemma integrableOn_log_mul_rpow {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Real.log x * x ^ (-a - 1)) (Set.Ioi (1 : ℝ)) := by
  have hε : 0 < a / 2 := half_pos ha
  have hdom : IntegrableOn (fun x : ℝ ↦ (a / 2)⁻¹ * x ^ (-(a / 2) - 1)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.log x * x ^ (-a - 1))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have h1 : ContinuousOn Real.log (Set.Ioi (1 : ℝ)) :=
      Real.continuousOn_log.mono fun _ hx ↦ (lt_trans zero_lt_one hx).ne'
    have h2 : ContinuousOn (fun x : ℝ ↦ x ^ (-a - 1)) (Set.Ioi (1 : ℝ)) :=
      continuousOn_id.rpow_const fun _ hx ↦ Or.inl (lt_trans zero_lt_one hx).ne'
    exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hle : Real.log x ≤ x ^ (a / 2) / (a / 2) := by
    have h1 : Real.log (x ^ (a / 2)) ≤ x ^ (a / 2) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
    rw [Real.log_rpow hx0] at h1
    rw [le_div_iff₀ hε]
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hx.le) (Real.rpow_nonneg hx0.le _))]
  calc
    Real.log x * x ^ (-a - 1) ≤ (x ^ (a / 2) / (a / 2)) * x ^ (-a - 1) :=
      mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hx0.le _)
    _ = (a / 2)⁻¹ * (x ^ (a / 2) * x ^ (-a - 1)) := by ring
    _ = (a / 2)⁻¹ * x ^ (-(a / 2) - 1) := by rw [← Real.rpow_add hx0]; congr 2; ring

private lemma hasDerivAt_fract_cpow {s : ℂ} {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun z : ℂ ↦ ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1))
      (-((Int.fract x : ℝ) : ℂ) * Complex.log (x : ℂ) * (x : ℂ) ^ (-s - 1)) s := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one hx).ne'
  have h1 : HasDerivAt (fun z : ℂ ↦ -z - 1) (-1 : ℂ) s := by
    simpa using (hasDerivAt_id s).neg.sub_const (1 : ℂ)
  have h2 := (h1.const_cpow (Or.inl hx0)).const_mul ((Int.fract x : ℝ) : ℂ)
  convert h2 using 1
  ring

/-- The Euler-Maclaurin tail `zetaEulerMaclaurinTail` is holomorphic on the right half-plane
`{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_zetaEulerMaclaurinTail :
    DifferentiableOn ℂ zetaEulerMaclaurinTail {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hδ : 0 < s₀.re / 2 := half_pos hs₀
  have hball : Metric.ball s₀ (s₀.re / 2) ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hδ
  have hre_ball : ∀ z ∈ Metric.ball s₀ (s₀.re / 2), s₀.re / 2 < z.re := by
    intro z hz
    have hdist : ‖z - s₀‖ < s₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have habs : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - s₀)
    linarith [(abs_lt.mp (lt_of_le_of_lt habs hdist)).1]
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ -((Int.fract x : ℝ) : ℂ) * Complex.log (x : ℂ) * (x : ℂ) ^ (-s₀ - 1))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have h1 : Measurable (fun x : ℝ ↦ -((Int.fract x : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fract).neg
    have h2 : ContinuousOn (fun x : ℝ ↦ Complex.log (x : ℂ)) (Set.Ioi (1 : ℝ)) :=
      ContinuousOn.clog Complex.continuous_ofReal.continuousOn fun _ hx ↦
        Complex.ofReal_mem_slitPlane.mpr (lt_trans zero_lt_one hx)
    have h3 : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-s₀ - 1)) (Set.Ioi (1 : ℝ)) :=
      ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hx ↦
        Complex.ofReal_mem_slitPlane.mpr (lt_trans zero_lt_one hx)
    exact (h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)).mul
      (h3.aestronglyMeasurable measurableSet_Ioi)
  have hbound : ∀ᵐ x ∂volume.restrict (Set.Ioi (1 : ℝ)),
      ∀ z ∈ Metric.ball s₀ (s₀.re / 2),
        ‖-((Int.fract x : ℝ) : ℂ) * Complex.log (x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤
          Real.log x * x ^ (-(s₀.re / 2) - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx.le
    rw [← Complex.ofReal_log hx0.le, norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg x), Real.norm_of_nonneg hlog0,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : (-z - 1).re = -z.re - 1 := by simp
    rw [hre]
    have hpow : x ^ (-z.re - 1) ≤ x ^ (-(s₀.re / 2) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [hre_ball z hz])
    exact le_trans
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hlog0 (Int.fract_lt_one x).le) (Real.rpow_nonneg hx0.le _))
      (mul_le_mul_of_nonneg_left hpow hlog0)
  have hdiff : ∀ᵐ x ∂volume.restrict (Set.Ioi (1 : ℝ)),
      ∀ z ∈ Metric.ball s₀ (s₀.re / 2),
        HasDerivAt (fun w : ℂ ↦ ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-w - 1))
          (-((Int.fract x : ℝ) : ℂ) * Complex.log (x : ℂ) * (x : ℂ) ^ (-z - 1)) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _
    exact hasDerivAt_fract_cpow hx
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (Filter.Eventually.of_forall fun z ↦ measurable_fract_cpow z)
    (integrableOn_fract_cpow hs₀) hF'_meas hbound (integrableOn_log_mul_rpow hδ)
    hdiff).2.differentiableAt.differentiableWithinAt

/-- The Euler-Maclaurin tail `zetaEulerMaclaurinTail` is continuous on `{s : ℂ | 0 < s.re}`. -/
theorem continuousOn_zetaEulerMaclaurinTail :
    ContinuousOn zetaEulerMaclaurinTail {s : ℂ | 0 < s.re} :=
  differentiableOn_zetaEulerMaclaurinTail.continuousOn

private lemma ae_fract_eq_sub_nat (n : ℕ) :
    ∀ᵐ x ∂volume, x ∈ Set.uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ) → Int.fract x = x - (n : ℝ) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (n : ℝ)),
    compl_mem_ae_iff.mpr (measure_singleton ((n + 1 : ℕ) : ℝ))] with x hx1 hx2 hxI
  rw [Set.uIoc_of_le hle] at hxI
  have hfl : ⌊x⌋ = (n : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast hxI.1.le, by exact_mod_cast lt_of_le_of_ne hxI.2 hx2⟩
  rw [Int.fract, hfl, Int.cast_natCast]

private lemma intervalIntegral_fract_cpow_step {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) +
        (n : ℂ) * ((((n + 1 : ℕ) : ℂ) ^ (-s) - (n : ℂ) ^ (-s)) / s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hcongr : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((x : ℂ) ^ (-s) - (n : ℂ) * (x : ℂ) ^ (-s - 1)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_fract_eq_sub_nat n] with x hfr hxI
    rw [hfr hxI, Complex.ofReal_sub, Complex.ofReal_natCast, sub_mul]
    rw [Set.uIoc_of_le hle] at hxI
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hn_pos hxI.1).ne'
    congr 1
    calc
      (x : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-s - 1) := by
        rw [Complex.cpow_one]
      _ = (x : ℂ) ^ (1 + (-s - 1)) := (Complex.cpow_add _ _ hx0).symm
      _ = (x : ℂ) ^ (-s) := by ring_nf
  rw [hcongr]
  have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (1 - s) / (1 - s) + (n : ℂ) * ((y : ℂ) ^ (-s) / s))
        ((x : ℂ) ^ (-s) - (n : ℂ) * (x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hsp : (x : ℂ) ∈ Complex.slitPlane :=
      Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le hn_pos hx.1)
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      have h0 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (1 - s))
          ((1 - s) * (x : ℂ) ^ ((1 - s) - 1) * 1) x := by
        simpa only [id_eq] using ((hasDerivAt_id (x : ℂ)).cpow_const (c := 1 - s) hsp).comp_ofReal
      convert h0.div_const (1 - s) using 1
      rw [show (1 - s) - 1 = -s by ring]
      field_simp [h1s]
    have hd2 : HasDerivAt (fun y : ℝ ↦ (n : ℂ) * ((y : ℂ) ^ (-s) / s))
        (-(n : ℂ) * (x : ℂ) ^ (-s - 1)) x := by
      have h0 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1) * 1) x := by
        simpa only [id_eq] using ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s) hsp).comp_ofReal
      convert (h0.div_const s).const_mul (n : ℂ) using 1
      field_simp [hs0]
    convert hd1.add hd2 using 1
    ring
  have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-s) - (n : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    have hmem : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), (x : ℂ) ∈ Complex.slitPlane :=
      fun _ hx ↦ Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le hn_pos hx.1)
    exact (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn hmem).sub
      (continuousOn_const.mul
        (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn hmem))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [Complex.ofReal_natCast]
  ring

private lemma intervalIntegrable_fract_cpow {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (s : ℂ) :
    IntervalIntegrable (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) volume a b := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (volume.restrict (Set.uIoc a b)) := by
    have h1 : Measurable (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_fract
    have h2 : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1)) (Set.uIoc a b) := by
      rw [Set.uIoc_of_le hab]
      exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hx ↦
        Complex.ofReal_mem_slitPlane.mpr
          (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one ha) hx.1.le)
    exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_uIoc)
  have hdom : IntervalIntegrable (fun x : ℝ ↦ x ^ (-s.re - 1)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_id.rpow_const fun _ hx ↦
      Or.inl (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one ha) hx.1).ne'
  rw [intervalIntegrable_iff] at hdom ⊢
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le hab] at hx
  exact norm_fract_cpow_le (lt_of_le_of_lt ha hx.1)

/-- Finite first-order Euler-Maclaurin partial-summation identity for `∑_{n=1}^{N} n^{-s}`. -/
theorem partialSum_eq_eulerMaclaurin {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      s / (s - 1) - (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ x in (1 : ℝ)..(N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
      intervalIntegral.integral_same, mul_zero, sub_zero]
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hsub]
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
        volume (1 : ℝ) (k : ℝ) :=
      intervalIntegrable_fract_cpow le_rfl (by exact_mod_cast hk) s
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
        volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      intervalIntegrable_fract_cpow (by exact_mod_cast hk) (by exact_mod_cast Nat.le_succ k) s
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral_fract_cpow_step hk hs0 hs1]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk10 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_k : (k : ℂ) ^ (1 - s) = (k : ℂ) * (k : ℂ) ^ (-s) := by
      rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ hk0, Complex.cpow_one]
    have hpow_k1 : ((k + 1 : ℕ) : ℂ) ^ (1 - s) =
        ((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s) := by
      rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ hk10, Complex.cpow_one]
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hcast : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; rfl
    rw [hpow_k, hpow_k1, hcast]
    field_simp [hs0, hsub, h1s]
    ring

/-- The Euler-Maclaurin representation `ζ(s) = s/(s-1) - s * zetaEulerMaclaurinTail s` on the
convergence half-plane `1 < s.re`. -/
theorem riemannZeta_eq_eulerMaclaurin_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * zetaEulerMaclaurinTail s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hsum_tendsto : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsumm : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
      have h0 : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) :=
        Complex.summable_one_div_nat_cpow.mpr hs
      simpa only [Function.comp_def, Nat.cast_succ] using h0.comp_injective Nat.succ_injective
    have hEq : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
        ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]
        congr 1
        rw [Complex.cpow_neg, one_div]; push_cast; rfl
    simpa only [hEq] using hsumm.hasSum.tendsto_sum_nat
  have htail_tendsto : Tendsto
      (fun N : ℕ ↦ ∫ x in (1 : ℝ)..(N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      atTop (𝓝 (zetaEulerMaclaurinTail s)) := by
    rw [zetaEulerMaclaurinTail_def]
    exact (intervalIntegral_tendsto_integral_Ioi (1 : ℝ)
      (integrableOn_fract_cpow (lt_trans zero_lt_one hs)) tendsto_id).comp
      tendsto_natCast_atTop_atTop
  have hrem_tendsto : Tendsto (fun N : ℕ ↦ (N : ℂ) ^ (1 - s) / (s - 1)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun N : ℕ ↦ ‖(N : ℂ) ^ (1 - s)‖) atTop (𝓝 0) := by
      refine ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
        tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
      dsimp only [Function.comp_apply]
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
      have hre : (1 - s).re = -(s.re - 1) := by simp
      rw [hre]
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).div_const (s - 1)
  have hrhs_tendsto : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) atTop
      (𝓝 (s / (s - 1) - s * zetaEulerMaclaurinTail s)) := by
    have h0 := ((tendsto_const_nhds (x := s / (s - 1))).sub hrem_tendsto).sub
      (htail_tendsto.const_mul s)
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (partialSum_eq_eulerMaclaurin hN hs0 hs1).symm
  exact tendsto_nhds_unique hsum_tendsto hrhs_tendsto

private lemma isPreconnected_rightHalfPlane_diff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  let A : Set ℂ := {s | 0 < s.re} ∩ {s | 0 < s.im}
  let B : Set ℂ := {s | 0 < s.re} ∩ {s | s.im < 0}
  let C : Set ℂ := {s | 1 < s.re}
  let D : Set ℂ := {s | 0 < s.re} ∩ {s | s.re < 1}
  have hA : IsPreconnected A :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hB : IsPreconnected B :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hC : IsPreconnected C := (convex_halfSpace_re_gt 1).isPreconnected
  have hD : IsPreconnected D :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hAC : IsPreconnected (A ∪ C) :=
    hA.union (2 + Complex.I) ⟨by change 0 < _; norm_num, by change 0 < _; norm_num⟩
      (by change 1 < _; norm_num) hC
  have hACB : IsPreconnected ((A ∪ C) ∪ B) :=
    hAC.union (2 - Complex.I) (Or.inr (by change 1 < _; norm_num))
      ⟨by change 0 < _; norm_num, by change _ < 0; norm_num⟩ hB
  have hACBD : IsPreconnected (((A ∪ C) ∪ B) ∪ D) :=
    hACB.union ((1 / 2 : ℂ) + Complex.I)
      (Or.inl (Or.inl ⟨by change 0 < _; norm_num, by change 0 < _; norm_num⟩))
      ⟨by change 0 < _; norm_num, by change _ < 1; norm_num⟩ hD
  have hEq : (((A ∪ C) ∪ B) ∪ D) = {s : ℂ | 0 < s.re} \ {1} := by
    ext s
    change (((0 < s.re ∧ 0 < s.im) ∨ 1 < s.re) ∨ (0 < s.re ∧ s.im < 0)) ∨
        (0 < s.re ∧ s.re < 1) ↔ 0 < s.re ∧ s ≠ 1
    constructor
    · rintro (((⟨h1, h2⟩ | h1) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨h1, fun h ↦ by simp [h] at h2⟩
      · exact ⟨lt_trans zero_lt_one h1, fun h ↦ by simp [h] at h1⟩
      · exact ⟨h1, fun h ↦ by simp [h] at h2⟩
      · exact ⟨h1, fun h ↦ by simp [h] at h2⟩
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inl (Or.inr ⟨hre, him⟩)
      · have hre_ne : s.re ≠ 1 := fun h1 ↦ hne (Complex.ext (by simp [h1]) (by simp [him]))
        rcases lt_or_gt_of_ne hre_ne with hlt | hgt
        · exact Or.inr ⟨hre, hlt⟩
        · exact Or.inl (Or.inl (Or.inr hgt))
      · exact Or.inl (Or.inl (Or.inl ⟨hre, him⟩))
  rwa [← hEq]

/-- Analytic continuation of the Euler-Maclaurin identity
`ζ(s) = s/(s-1) - s * zetaEulerMaclaurinTail s` to the punctured right half-plane
`{s : ℂ | 0 < s.re} \ {1}`. -/
theorem riemannZeta_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * zetaEulerMaclaurinTail s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hf_diff : DifferentiableOn ℂ riemannZeta U :=
    differentiableOn_riemannZeta.mono fun _ hz ↦ hz.2
  have hf_an : AnalyticOnNhd ℂ riemannZeta U := hf_diff.analyticOnNhd hUopen
  have hg_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z / (z - 1) - z * zetaEulerMaclaurinTail z) U := by
    have hdiv : DifferentiableOn ℂ (fun z : ℂ ↦ z / (z - 1)) U :=
      differentiableOn_id.div (differentiableOn_id.sub (differentiableOn_const 1))
        fun _ hz ↦ sub_ne_zero.mpr hz.2
    have hmul : DifferentiableOn ℂ (fun z : ℂ ↦ z * zetaEulerMaclaurinTail z) U :=
      differentiableOn_id.mul (differentiableOn_zetaEulerMaclaurinTail.mono fun _ hz ↦ hz.1)
    exact hdiv.sub hmul
  have hg_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z / (z - 1) - z * zetaEulerMaclaurinTail z) U :=
    hg_diff.analyticOnNhd hUopen
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ ↦ z / (z - 1) - z * zetaEulerMaclaurinTail z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact riemannZeta_eq_eulerMaclaurin_of_one_lt_re hz
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_rightHalfPlane_diff_one
    ⟨by norm_num, by norm_num⟩ hev ⟨hs, hs1⟩

private lemma intervalIntegral_fract_div_sq_step {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), Int.fract x / x ^ 2 =
      (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) - 1 / ((n + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hcongr : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), Int.fract x / x ^ 2 =
      ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x⁻¹ - (n : ℝ) / x ^ 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_fract_eq_sub_nat n] with x hfr hxI
    rw [hfr hxI, sub_div]
    rw [Set.uIoc_of_le hle] at hxI
    have hx0 : x ≠ 0 := (lt_trans hn_pos hxI.1).ne'
    congr 1; field_simp [hx0]
  rw [hcongr]
  have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun y : ℝ ↦ Real.log y + (n : ℝ) / y) (x⁻¹ - (n : ℝ) / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hn_pos hx.1).ne'
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log y) x⁻¹ x := Real.hasDerivAt_log hx0
    have hd2 : HasDerivAt (fun y : ℝ ↦ (n : ℝ) / y) (-(n : ℝ) / x ^ 2) x := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hx0).const_mul (n : ℝ)
    convert hd1.add hd2 using 1
    ring
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹ - (n : ℝ) / x ^ 2)
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    have hne : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), x ≠ 0 :=
      fun _ hx ↦ (lt_of_lt_of_le hn_pos hx.1).ne'
    exact (continuousOn_inv₀.mono hne).sub
      (continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ pow_ne_zero 2 (hne x hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn10 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hn0, hn10]
  ring

private lemma intervalIntegral_fract_div_sq (N : ℕ) (hN : 1 ≤ N) :
    ∫ x in (1 : ℝ)..(N : ℝ), Int.fract x / x ^ 2 = Real.log (N : ℝ) - ((harmonic N : ℝ) - 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp [harmonic_succ, harmonic_zero]
  | succ k hk ih =>
    have hI : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
        IntervalIntegrable (fun x : ℝ ↦ Int.fract x / x ^ 2) volume a b := by
      intro a b ha hab
      have h1 : ContinuousOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Set.uIoc a b) := by
        rw [Set.uIoc_of_le hab]
        exact continuousOn_inv₀.comp (continuousOn_id.pow 2) fun _ hx ↦
          pow_ne_zero 2 (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one ha) hx.1.le).ne'
      have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Int.fract x / x ^ 2)
          (volume.restrict (Set.uIoc a b)) :=
        (measurable_fract.aestronglyMeasurable.mul
          (h1.aestronglyMeasurable measurableSet_uIoc)).congr
          (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
      have hdom : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2)⁻¹) volume a b := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        exact continuousOn_inv₀.comp (continuousOn_id.pow 2) fun _ hx ↦
          pow_ne_zero 2 (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one ha) hx.1).ne'
      rw [intervalIntegrable_iff] at hdom ⊢
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with x _
      rw [Real.norm_of_nonneg (div_nonneg (Int.fract_nonneg x) (sq_nonneg x)), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg x)) (Int.fract_lt_one x).le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hI 1 k le_rfl (by exact_mod_cast hk))
      (hI k (k + 1 : ℕ) (by exact_mod_cast hk) (by exact_mod_cast Nat.le_succ k)),
      ih, intervalIntegral_fract_div_sq_step hk, harmonic_succ]
    push_cast
    ring

/-- Evaluation of the Euler-Maclaurin tail at `s = 1`:
`zetaEulerMaclaurinTail 1 = 1 - γ`. -/
theorem zetaEulerMaclaurinTail_one :
    zetaEulerMaclaurinTail 1 = 1 - (Real.eulerMascheroniConstant : ℂ) := by
  have h1 : Tendsto
      (fun N : ℕ ↦ ∫ x in (1 : ℝ)..(N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(1 : ℂ) - 1))
      atTop (𝓝 (zetaEulerMaclaurinTail 1)) := by
    rw [zetaEulerMaclaurinTail_def]
    exact (intervalIntegral_tendsto_integral_Ioi (1 : ℝ)
      (integrableOn_fract_cpow (by norm_num)) tendsto_id).comp tendsto_natCast_atTop_atTop
  have hreal : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) - ((harmonic N : ℝ) - 1)) atTop
      (𝓝 (1 - Real.eulerMascheroniConstant)) :=
    (tendsto_const_nhds.sub Real.tendsto_harmonic_sub_log).congr fun _ ↦ by ring
  have h2 : Tendsto
      (fun N : ℕ ↦ ∫ x in (1 : ℝ)..(N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(1 : ℂ) - 1))
      atTop (𝓝 (1 - (Real.eulerMascheroniConstant : ℂ))) := by
    have hcomp : Tendsto (fun N : ℕ ↦ ((Real.log (N : ℝ) - ((harmonic N : ℝ) - 1) : ℝ) : ℂ))
        atTop (𝓝 (1 - (Real.eulerMascheroniConstant : ℂ))) := by
      simpa only [Function.comp_def, Complex.ofReal_sub, Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto (1 - Real.eulerMascheroniConstant)).comp hreal
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [← intervalIntegral_fract_div_sq N hN, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x _
    have hpow : (x : ℂ) ^ (-(1 : ℂ) - 1) = ((x ^ 2)⁻¹ : ℂ) := by
      rw [show (-(1 : ℂ) - 1 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
        zpow_neg, zpow_two, sq]
    rw [hpow]; push_cast; rw [div_eq_mul_inv]
  exact tendsto_nhds_unique h1 h2

/-- The Riemann zeta function has a simple pole at `s = 1` with residue `1`. -/
theorem zeta_simplePole_residue_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := by
  have hcont : ContinuousAt zetaEulerMaclaurinTail 1 :=
    continuousOn_zetaEulerMaclaurinTail.continuousAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
  have htend : Tendsto (fun s : ℂ ↦ s - s * (s - 1) * zetaEulerMaclaurinTail s)
      (𝓝[≠] 1) (𝓝 1) := by
    have h1 : Tendsto (fun s : ℂ ↦ s - s * (s - 1) * zetaEulerMaclaurinTail s) (𝓝 1)
        (𝓝 (1 - 1 * (1 - 1) * zetaEulerMaclaurinTail 1)) :=
      continuousAt_id.sub
        ((continuousAt_id.mul (continuousAt_id.sub continuousAt_const)).mul hcont)
    simpa using h1.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hmem : {s : ℂ | 0 < s.re} ∈ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
  filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs1
  rw [riemannZeta_eq_eulerMaclaurin hs hs1]
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hsub]

/-- The constant term of the Laurent expansion of `ζ(s)` at `s = 1` is the Euler-Mascheroni
constant `γ`. -/
theorem zeta_sub_inv_tendsto_eulerMascheroni :
    Tendsto (fun s : ℂ ↦ riemannZeta s - 1 / (s - 1)) (𝓝[≠] 1)
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  have hcont : ContinuousAt zetaEulerMaclaurinTail 1 :=
    continuousOn_zetaEulerMaclaurinTail.continuousAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
  have htend : Tendsto (fun s : ℂ ↦ 1 - s * zetaEulerMaclaurinTail s) (𝓝[≠] 1)
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
    have h1 : Tendsto (fun s : ℂ ↦ 1 - s * zetaEulerMaclaurinTail s) (𝓝 1)
        (𝓝 (1 - 1 * zetaEulerMaclaurinTail 1)) :=
      continuousAt_const.sub (continuousAt_id.mul hcont)
    rw [one_mul, zetaEulerMaclaurinTail_one, sub_sub_cancel] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hmem : {s : ℂ | 0 < s.re} ∈ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
  filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs1
  rw [riemannZeta_eq_eulerMaclaurin hs hs1]
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hsub]
  ring

/-! ## Section 2: Euler's Exact Evaluation at Positive Even Integers `ζ(2k)` -/

/-- Euler's exact formula evaluating `ζ(2k)` for every positive integer `k ≥ 1` in terms of
Bernoulli numbers `B_{2k}` and powers of `2π`. -/
theorem zeta_evenPosInt_bernoulli_eq {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (2 * (k : ℂ)) =
      (-1 : ℂ) ^ (k + 1) * (bernoulli (2 * k) : ℂ) * (2 * (Real.pi : ℂ)) ^ (2 * k) /
        (2 * ((2 * k).factorial : ℂ)) := by
  have hk0 : k ≠ 0 := by omega
  rw [riemannZeta_two_mul_nat hk0]
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  have hpow : (2 * (Real.pi : ℂ)) ^ (2 * k) =
      2 * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) := by
    rw [mul_pow, h2k, pow_succ, ← h2k]; ring
  rw [hpow]
  have hfac : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]

/-- Basel identity `ζ(2) = π² / 6`. -/
theorem riemannZeta_two_eq : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 :=
  riemannZeta_two

/-- Euler's evaluation `ζ(4) = π⁴ / 90`. -/
theorem riemannZeta_four_eq : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 :=
  riemannZeta_four

/-- For every positive integer `k ≥ 1`, the real part of `ζ(2k)` is strictly positive. -/
theorem riemannZeta_two_mul_nat_re_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (riemannZeta (2 * (k : ℂ))).re := by
  have hre : 1 < (2 * (k : ℂ)).re := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero]
    linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hsumm : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (2 * (k : ℂ))) := by
    have h0 : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ (2 * (k : ℂ))) :=
      Complex.summable_one_div_nat_cpow.mpr hre
    simpa only [Function.comp_def, Nat.cast_succ] using h0.comp_injective Nat.succ_injective
  rw [show (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (2 * (k : ℂ))).re =
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) ^ (2 * (k : ℂ))).re from Complex.reCLM.map_tsum hsumm]
  have hterm : ∀ n : ℕ,
      (1 / ((n : ℂ) + 1) ^ (2 * (k : ℂ))).re = 1 / ((n : ℝ) + 1) ^ (2 * k) := by
    intro n
    have h1 : ((n : ℂ) + 1) ^ (2 * (k : ℂ)) = ((((n : ℝ) + 1) ^ (2 * k) : ℝ) : ℂ) := by
      rw [show (2 * (k : ℂ)) = ((2 * k : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast]
      push_cast; rfl
    rw [h1, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  simp_rw [hterm]
  have hsumm_r : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 * k)) := by
    simpa only [Complex.reCLM_apply, hterm] using (Complex.reCLM.hasSum hsumm.hasSum).summable
  have h0 : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) ^ (2 * k) := by positivity
  exact lt_of_lt_of_le h0 (hsumm_r.le_tsum 0 fun _ _ ↦ by positivity)

/-! ## Section 3: Jacobi Theta Mellin Representation and Functional Equation -/

private lemma integral_cpow_mul_exp_neg_mul {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Real.exp (-(a * t)) : ℂ) =
      (a : ℂ) ^ (-s) * Complex.Gamma s := by
  have h1 := mellin_comp_mul_left (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s ha
  rw [← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hs] at h1
  simpa [mellin, smul_eq_mul] using h1

private lemma integrableOn_cpow_mul_exp_neg_mul {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-(a * t)) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have hmc : MellinConvergent (fun t : ℝ ↦ (Real.exp (-(a * t)) : ℂ)) s := by
    refine mellinConvergent_of_isBigO_rpow_exp ha (b := 0) ?_ ?_ ?_ hs
    · exact (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg)).continuousOn.locallyIntegrableOn
        measurableSet_Ioi
    · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_zero, Real.rpow_zero,
        norm_one, mul_one]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
  simpa [MellinConvergent, smul_eq_mul] using hmc

private lemma integral_norm_cpow_mul_exp_neg_mul {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * (Real.exp (-(a * t)) : ℂ)‖ =
      a ^ (-s.re) * Real.Gamma s.re := by
  have hreal : ∫ t in Set.Ioi (0 : ℝ), (t : ℝ) ^ (s.re - 1) * Real.exp (-(a * t)) =
      a ^ (-s.re) * Real.Gamma s.re := by
    have hC := integral_cpow_mul_exp_neg_mul (s := (s.re : ℂ)) (by simpa using hs) ha
    have hL : ∫ t in Set.Ioi (0 : ℝ),
        ((((t : ℝ) ^ (s.re - 1) * Real.exp (-(a * t)) : ℝ)) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((s.re : ℂ) - 1) * (Real.exp (-(a * t)) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_cpow ht.le]
    have hR : ((a ^ (-s.re) * Real.Gamma s.re : ℝ) : ℂ) =
        (a : ℂ) ^ (-(s.re : ℂ)) * Complex.Gamma (s.re : ℂ) := by
      rw [Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_cpow ha.le,
        Complex.Gamma_ofReal]
    have hI : ((∫ t in Set.Ioi (0 : ℝ), (t : ℝ) ^ (s.re - 1) * Real.exp (-(a * t)) : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), ((((t : ℝ) ^ (s.re - 1) * Real.exp (-(a * t)) : ℝ)) : ℂ) :=
      (integral_ofReal (f := fun t : ℝ ↦ (t : ℝ) ^ (s.re - 1) * Real.exp (-(a * t)))).symm
    exact Complex.ofReal_injective (by rw [hI, hL, hC, hR])
  rw [← hreal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simp

/-- Mellin transform representation of the completed Riemann zeta function in terms of the Jacobi
theta function for `1 < s.re`. -/
theorem completedRiemannZeta_eq_mellin_jacobiTheta {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s =
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (s / 2 - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2) := by
  have hs2 : 0 < (s / 2).re := by
    have : (s / 2).re = s.re / 2 := by simp
    linarith
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (t : ℂ) ^ (s / 2 - 1) * (Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * t)) : ℂ)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi (0 : ℝ)) := fun n ↦
    integrableOn_cpow_mul_exp_neg_mul hs2 (by positivity)
  have hF_norm : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
      (Real.pi ^ (-s.re / 2) * Real.Gamma (s.re / 2)) * (1 / ((n : ℝ) + 1) ^ s.re) := by
    intro n
    have h := integral_norm_cpow_mul_exp_neg_mul hs2 (a := Real.pi * ((n : ℝ) + 1) ^ 2)
      (by positivity)
    rw [show (s / 2).re = s.re / 2 by simp] at h
    dsimp only [F]
    rw [h, Real.mul_rpow Real.pi_pos.le (sq_nonneg _), ← Real.rpow_natCast ((n : ℝ) + 1) 2,
      ← Real.rpow_mul (by positivity)]
    push_cast
    have hnp : ((n : ℝ) + 1) ^ ((2 : ℝ) * -(s.re / 2)) = 1 / ((n : ℝ) + 1) ^ s.re := by
      rw [show (2 : ℝ) * -(s.re / 2) = -s.re by ring, Real.rpow_neg (by positivity), one_div]
    rw [hnp, show -(s.re / 2) = -s.re / 2 by ring]
    ring
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hF_norm]
    have h0 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ s.re) := by
      have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ s.re) :=
        Real.summable_one_div_nat_rpow.mpr hs
      simpa only [Function.comp_def, Nat.cast_succ] using h1.comp_injective Nat.succ_injective
    exact h0.mul_left _
  have hpointwise : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∑' n : ℕ, F n t = (t : ℂ) ^ (s / 2 - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2) := by
    intro t ht
    have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
    have hterm : ∀ n : ℕ,
        Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * t)) =
        (Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * t)) : ℂ) := by
      intro n
      rw [Complex.ofReal_exp]
      congr 1; push_cast
      calc
        (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * t)
            = (Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * t * (Complex.I * Complex.I) := by ring
        _ = -((Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * t) := by rw [Complex.I_mul_I]; ring
    simp_rw [F, tsum_mul_left, ← hterm, (hasSum_nat_jacobiTheta him).tsum_eq]
  rw [← setIntegral_congr_fun measurableSet_Ioi hpointwise,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm_int : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), F n t =
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)) * (1 / ((n : ℂ) + 1) ^ s) := by
    intro n
    dsimp only [F]
    rw [integral_cpow_mul_exp_neg_mul hs2 (a := Real.pi * ((n : ℝ) + 1) ^ 2) (by positivity)]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hne : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hcast : ((Real.pi * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) ^ (-(s / 2)) =
        (Real.pi : ℂ) ^ (-s / 2) * (1 / ((n : ℂ) + 1) ^ s) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (sq_nonneg _),
        show -(s / 2) = -s / 2 by ring]
      congr 1
      rw [sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpos.le hpos.le,
        ← Complex.cpow_add _ _ hne, show -s / 2 + -s / 2 = -s by ring, Complex.cpow_neg, one_div]
      push_cast; rfl
    rw [hcast]; ring
  simp_rw [hterm_int, tsum_mul_left]
  rw [completedZeta_eq_tsum_of_one_lt_re hs]
  congr 1
  have hzero : 1 / ((0 : ℕ) : ℂ) ^ s = 0 := by
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
    simp [Complex.zero_cpow hs0]
  rw [(Complex.summable_one_div_nat_cpow.mpr hs).tsum_eq_zero_add, hzero, zero_add]
  congr 1; ext n; push_cast; rfl

private lemma jacobiTheta_I_mul_inv {t : ℝ} (ht : 0 < t) :
    jacobiTheta (Complex.I * (t⁻¹ : ℝ)) =
      (t : ℂ) ^ (1 / 2 : ℂ) * jacobiTheta (Complex.I * t) := by
  let τ : UpperHalfPlane := ⟨Complex.I * t, by simpa using ht⟩
  have hS := jacobiTheta_S_smul τ
  have h1 : (↑(ModularGroup.S • τ) : ℂ) = Complex.I * (t⁻¹ : ℝ) := by
    rw [UpperHalfPlane.modular_S_smul]
    change (-(Complex.I * (t : ℂ)))⁻¹ = Complex.I * ((t⁻¹ : ℝ) : ℂ)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Complex.ofReal_inv]
    field_simp [ht0, Complex.I_ne_zero]
    rw [Complex.I_sq]
  have h2 : -Complex.I * (τ : ℂ) = (t : ℂ) := by
    change -Complex.I * (Complex.I * (t : ℂ)) = (t : ℂ)
    calc
      -Complex.I * (Complex.I * (t : ℂ)) = -(Complex.I * Complex.I) * (t : ℂ) := by ring
      _ = (t : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [h1, h2] at hS
  exact hS

private lemma integrableOn_Ioi_one_cpow {c : ℂ} (hc : c.re < -1) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ c) (Set.Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ c.re) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hc zero_lt_one
  have hmeas : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ c) (Set.Ioi (1 : ℝ)) :=
    ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
      Complex.ofReal_mem_slitPlane.mpr (lt_trans zero_lt_one ht)
  refine hdom.mono' (hmeas.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one ht)]

private lemma integral_Ioi_one_cpow {c : ℂ} (hc : c.re < -1) :
    ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ c = -(1 : ℂ) / (c + 1) := by
  have h1 : Tendsto (fun b : ℝ ↦ ∫ t in (1 : ℝ)..b, (t : ℂ) ^ c) atTop
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ c)) :=
    intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_Ioi_one_cpow hc) tendsto_id
  have hc1 : c + 1 ≠ 0 := fun h ↦ by
    have : (c + 1).re = 0 := by simp [h]
    simp only [Complex.add_re, Complex.one_re] at this; linarith
  have h2 : Tendsto (fun b : ℝ ↦ ((b : ℂ) ^ (c + 1) - 1) / (c + 1)) atTop
      (𝓝 (-(1 : ℂ) / (c + 1))) := by
    have hnorm : Tendsto (fun b : ℝ ↦ ‖(b : ℂ) ^ (c + 1)‖) atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop (by linarith : 0 < -(c.re + 1))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hb]; simp
    simpa using ((tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).sub tendsto_const_nhds).div_const
      (c + 1)
  have hEq : ∀ᶠ b : ℝ in atTop,
      ∫ t in (1 : ℝ)..b, (t : ℂ) ^ c = ((b : ℂ) ^ (c + 1) - 1) / (c + 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) b,
        HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (c + 1) / (c + 1)) ((x : ℂ) ^ c) x := by
      intro x hx
      rw [Set.uIcc_of_le hb] at hx
      have hsp : (x : ℂ) ∈ Complex.slitPlane :=
        Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le zero_lt_one hx.1)
      have hd0 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (c + 1))
          ((c + 1) * (x : ℂ) ^ ((c + 1) - 1) * 1) x := by
        simpa only [id_eq] using ((hasDerivAt_id (x : ℂ)).cpow_const (c := c + 1) hsp).comp_ofReal
      convert hd0.div_const (c + 1) using 1
      rw [show (c + 1) - 1 = c by ring]; field_simp [hc1]
    have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ c) (Set.uIcc (1 : ℝ) b) := by
      rw [Set.uIcc_of_le hb]
      exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ hx ↦
        Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le zero_lt_one hx.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [Complex.ofReal_one, Complex.one_cpow]; ring
  exact tendsto_nhds_unique h1 (h2.congr' (hEq.mono fun _ h ↦ h.symm))

private lemma continuousOn_theta_tail :
    ContinuousOn (fun t : ℝ ↦ (jacobiTheta (Complex.I * t) - 1) / 2) (Set.Ioi (0 : ℝ)) := by
  intro t ht
  have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  have hmul : ContinuousAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) t :=
    continuousAt_const.mul Complex.continuous_ofReal.continuousAt
  have hcomp : ContinuousAt (fun u : ℝ ↦ jacobiTheta (Complex.I * (u : ℂ))) t :=
    ContinuousAt.comp (g := jacobiTheta) (f := fun u : ℝ ↦ Complex.I * (u : ℂ))
      (continuousAt_jacobiTheta him) hmul
  exact ((hcomp.sub continuousAt_const).div_const 2).continuousWithinAt

private lemma norm_theta_tail_le {t : ℝ} (ht : 1 < t) :
    ‖(jacobiTheta (Complex.I * t) - 1) / 2‖ ≤
      (1 / (1 - Real.exp (-Real.pi))) * Real.exp (-Real.pi * t) := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using lt_trans zero_lt_one ht
  have hth := norm_jacobiTheta_sub_one_le him
  rw [show (Complex.I * (t : ℂ)).im = t by simp] at hth
  have hdenom : 0 < 1 - Real.exp (-Real.pi) := by
    have : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
    linarith
  have hmono : 1 - Real.exp (-Real.pi) ≤ 1 - Real.exp (-Real.pi * t) := by
    have : Real.exp (-Real.pi * t) ≤ Real.exp (-Real.pi) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  rw [norm_div, Complex.norm_ofNat]
  calc
    ‖jacobiTheta (Complex.I * t) - 1‖ / 2
        ≤ (2 / (1 - Real.exp (-Real.pi * t)) * Real.exp (-Real.pi * t)) / 2 := by gcongr
    _ = 1 / (1 - Real.exp (-Real.pi * t)) * Real.exp (-Real.pi * t) := by ring
    _ ≤ 1 / (1 - Real.exp (-Real.pi)) * Real.exp (-Real.pi * t) := by gcongr

private lemma integrableOn_cpow_mul_theta_tail (c : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ c * ((jacobiTheta (Complex.I * t) - 1) / 2))
      (Set.Ioi (1 : ℝ)) := by
  let M : ℝ := max c.re 0
  have hM : 0 < ((M + 1 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hbase : IntegrableOn
      (fun t : ℝ ↦ ‖(t : ℂ) ^ (((M + 1 : ℝ) : ℂ) - 1) * (Real.exp (-(Real.pi * t)) : ℂ)‖)
      (Set.Ioi (1 : ℝ)) :=
    IntegrableOn.mono_set (integrableOn_cpow_mul_exp_neg_mul hM Real.pi_pos).norm
      (Set.Ioi_subset_Ioi zero_le_one)
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (1 / (1 - Real.exp (-Real.pi))) * (t ^ M * Real.exp (-Real.pi * t)))
      (Set.Ioi (1 : ℝ)) := by
    refine IntegrableOn.congr_fun (hbase.const_mul (1 / (1 - Real.exp (-Real.pi))))
      (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    simp [neg_mul]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ c * ((jacobiTheta (Complex.I * t) - 1) / 2))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ c) (Set.Ioi (1 : ℝ)) :=
      ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Complex.ofReal_mem_slitPlane.mpr (lt_trans zero_lt_one ht)
    exact (h1.mul (continuousOn_theta_tail.mono
      (Set.Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have hpow : t ^ c.re ≤ t ^ M := Real.rpow_le_rpow_of_exponent_le ht.le (le_max_left _ _)
  calc
    t ^ c.re * ‖(jacobiTheta (Complex.I * t) - 1) / 2‖
        ≤ t ^ M * ((1 / (1 - Real.exp (-Real.pi))) * Real.exp (-Real.pi * t)) :=
          mul_le_mul hpow (norm_theta_tail_le ht) (norm_nonneg _) (Real.rpow_nonneg ht0.le _)
    _ = (1 / (1 - Real.exp (-Real.pi))) * (t ^ M * Real.exp (-Real.pi * t)) := by ring

private lemma integrableOn_mellin_jacobiTheta {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s / 2 - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2))
      (Set.Ioi (0 : ℝ)) := by
  have hmc : MellinConvergent (fun t : ℝ ↦ (jacobiTheta (Complex.I * t) - 1) / 2) (s / 2) := by
    refine mellinConvergent_of_isBigO_rpow_exp (a := Real.pi) (b := 1 / 2) Real.pi_pos
      (continuousOn_theta_tail.locallyIntegrableOn measurableSet_Ioi) ?_ ?_ (by simp; linarith)
    · refine Asymptotics.IsBigO.of_bound (1 / (1 - Real.exp (-Real.pi))) ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact norm_theta_tail_le ht
    · let C : ℝ := 1 / (1 - Real.exp (-Real.pi)) + 1
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have ht0 : 0 < t := ht.1
      have hinv : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht.2
      have hS := jacobiTheta_I_mul_inv (t := t⁻¹) (inv_pos.mpr ht0)
      rw [inv_inv] at hS
      rw [hS, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have hdenom : 0 < 1 - Real.exp (-Real.pi) := by
        have : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
        linarith
      have hth1 : ‖jacobiTheta (Complex.I * (t⁻¹ : ℝ))‖ ≤
          2 / (1 - Real.exp (-Real.pi)) + 1 := by
        have h := norm_theta_tail_le hinv
        have hexp : Real.exp (-Real.pi * t⁻¹) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, inv_pos.mpr ht0])
        have h2 : ‖jacobiTheta (Complex.I * (t⁻¹ : ℝ)) - 1‖ ≤
            2 / (1 - Real.exp (-Real.pi)) := by
          rw [norm_div, Complex.norm_ofNat] at h
          have hhalf : ‖jacobiTheta (Complex.I * (t⁻¹ : ℝ)) - 1‖ / 2 ≤
              1 / (1 - Real.exp (-Real.pi)) :=
            le_trans h (mul_le_of_le_one_right (by positivity) hexp)
          have htwo : 2 * (1 / (1 - Real.exp (-Real.pi))) = 2 / (1 - Real.exp (-Real.pi)) := by
            ring
          linarith
        calc
          ‖jacobiTheta (Complex.I * (t⁻¹ : ℝ))‖
              = ‖(jacobiTheta (Complex.I * (t⁻¹ : ℝ)) - 1) + 1‖ := by ring_nf
          _ ≤ ‖jacobiTheta (Complex.I * (t⁻¹ : ℝ)) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 2 / (1 - Real.exp (-Real.pi)) + 1 := by rw [norm_one]; linarith
      have hpow_norm : ‖((t⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ)‖ = t ^ (-(1 / 2 : ℝ)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr ht0), Real.inv_rpow ht0.le,
          ← Real.rpow_neg ht0.le]
        simp
      have h1_le : (1 : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) := by
        have h := Real.one_le_rpow hinv.le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        rwa [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le] at h
      have hsub_le : ‖(((t⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * jacobiTheta (Complex.I * (t⁻¹ : ℝ)) - 1) /
          2‖ ≤ (t ^ (-(1 / 2 : ℝ)) * (2 / (1 - Real.exp (-Real.pi)) + 1) + 1) / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        calc
          ‖((t⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * jacobiTheta (Complex.I * (t⁻¹ : ℝ)) - 1‖
              ≤ ‖((t⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * jacobiTheta (Complex.I * (t⁻¹ : ℝ))‖ +
                ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = t ^ (-(1 / 2 : ℝ)) * ‖jacobiTheta (Complex.I * (t⁻¹ : ℝ))‖ + 1 := by
                rw [norm_mul, hpow_norm, norm_one]
          _ ≤ t ^ (-(1 / 2 : ℝ)) * (2 / (1 - Real.exp (-Real.pi)) + 1) + 1 := by gcongr
      calc
        ‖(((t⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * jacobiTheta (Complex.I * (t⁻¹ : ℝ)) - 1) / 2‖
            ≤ (t ^ (-(1 / 2 : ℝ)) * (2 / (1 - Real.exp (-Real.pi)) + 1) + 1) / 2 := hsub_le
        _ ≤ (t ^ (-(1 / 2 : ℝ)) * (2 / (1 - Real.exp (-Real.pi)) + 1) +
              t ^ (-(1 / 2 : ℝ))) / 2 := by linarith
        _ = C * t ^ (-(1 / 2 : ℝ)) := by dsimp only [C]; ring
  simpa [MellinConvergent, smul_eq_mul] using hmc

/-- Symmetric split-at-`1` theta-integral representation of the completed Riemann zeta function
on `1 < s.re`, obtained by applying modular inversion `jacobiTheta_S_smul` to the `(0, 1)`
portion of the Mellin integral. -/
theorem completedRiemannZeta_eq_split_jacobiTheta {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s =
      (∫ t in Set.Ioi (1 : ℝ),
        ((t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)) *
          ((jacobiTheta (Complex.I * t) - 1) / 2)) -
        1 / s - 1 / (1 - s) := by
  rw [completedRiemannZeta_eq_mellin_jacobiTheta hs]
  let ψ : ℝ → ℂ := fun t ↦ (jacobiTheta (Complex.I * t) - 1) / 2
  have hfull_int := integrableOn_mellin_jacobiTheta hs
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hfull_int.mono_set Set.Ioc_subset_Ioi_self)
    (hfull_int.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hleft : ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) * ψ t =
      ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-s / 2 - 1) * ψ u⁻¹ := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have h1 : ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) * ψ t =
        mellin (fun t : ℝ ↦ (Set.Ioi (1 : ℝ)).indicator (fun u : ℝ ↦ ψ u⁻¹) t⁻¹) (s / 2) := by
      rw [mellin]
      have hEq : ∀ t ∈ Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s / 2 - 1) • (Set.Ioi (1 : ℝ)).indicator (fun u : ℝ ↦ ψ u⁻¹) t⁻¹ =
            (Set.Ioo (0 : ℝ) 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ (s / 2 - 1) * ψ t) t := by
        intro t ht
        by_cases ht1 : t < 1
        · have hinv : t⁻¹ ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr ((one_lt_inv₀ ht).mpr ht1)
          have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht, ht1⟩
          simp [Set.indicator_of_mem hinv, Set.indicator_of_mem hmem, smul_eq_mul]
        · have hinv : t⁻¹ ∉ Set.Ioi (1 : ℝ) := fun h ↦ ht1 ((one_lt_inv₀ ht).mp h)
          have hnot : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ ht1 h.2
          simp [Set.indicator_of_notMem hinv, Set.indicator_of_notMem hnot]
      rw [setIntegral_congr_fun measurableSet_Ioi hEq,
        setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
    have h2 : mellin ((Set.Ioi (1 : ℝ)).indicator fun u : ℝ ↦ ψ u⁻¹) (-(s / 2)) =
        ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-s / 2 - 1) * ψ u⁻¹ := by
      rw [mellin]
      have hEq : ∀ u ∈ Set.Ioi (0 : ℝ),
          (u : ℂ) ^ (-(s / 2) - 1) • (Set.Ioi (1 : ℝ)).indicator (fun v : ℝ ↦ ψ v⁻¹) u =
            (Set.Ioi (1 : ℝ)).indicator (fun v : ℝ ↦ (v : ℂ) ^ (-s / 2 - 1) * ψ v⁻¹) u := by
        intro u _
        by_cases hu : u ∈ Set.Ioi (1 : ℝ)
        · simp [Set.indicator_of_mem hu, smul_eq_mul, show -(s / 2) - 1 = -s / 2 - 1 by ring]
        · simp [Set.indicator_of_notMem hu]
      rw [setIntegral_congr_fun measurableSet_Ioi hEq,
        setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
    rw [h1, mellin_comp_inv, h2]
  rw [hleft]
  have hinv_split : ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-s / 2 - 1) * ψ u⁻¹ =
      (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ ((1 - s) / 2 - 1) * ψ u) - 1 / s - 1 / (1 - s) := by
    have h1 := integrableOn_cpow_mul_theta_tail ((1 - s) / 2 - 1)
    have h2 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((1 - s) / 2 - 1)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_one_cpow (by simp; linarith)
    have h3 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s / 2 - 1)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_one_cpow (by simp; linarith)
    have h23 : IntegrableOn
        (fun t : ℝ ↦ ((t : ℂ) ^ ((1 - s) / 2 - 1) - (t : ℂ) ^ (-s / 2 - 1)) / 2)
        (Set.Ioi (1 : ℝ)) := (h2.sub h3).div_const 2
    have hpw : ∀ u ∈ Set.Ioi (1 : ℝ),
        (u : ℂ) ^ (-s / 2 - 1) * ψ u⁻¹ =
          (u : ℂ) ^ ((1 - s) / 2 - 1) * ψ u +
            ((u : ℂ) ^ ((1 - s) / 2 - 1) - (u : ℂ) ^ (-s / 2 - 1)) / 2 := by
      intro u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
      dsimp only [ψ]
      rw [jacobiTheta_I_mul_inv hu0]
      have hmul : (u : ℂ) ^ (-s / 2 - 1) * (u : ℂ) ^ (1 / 2 : ℂ) =
          (u : ℂ) ^ ((1 - s) / 2 - 1) := by
        rw [← Complex.cpow_add _ _ huC]; congr 1; ring
      calc
        (u : ℂ) ^ (-s / 2 - 1) * (((u : ℂ) ^ (1 / 2 : ℂ) * jacobiTheta (Complex.I * u) - 1) / 2)
            = ((u : ℂ) ^ (-s / 2 - 1) * (u : ℂ) ^ (1 / 2 : ℂ)) *
                ((jacobiTheta (Complex.I * u) - 1) / 2) +
              (((u : ℂ) ^ (-s / 2 - 1) * (u : ℂ) ^ (1 / 2 : ℂ)) - (u : ℂ) ^ (-s / 2 - 1)) / 2 := by
              ring
        _ = (u : ℂ) ^ ((1 - s) / 2 - 1) * ((jacobiTheta (Complex.I * u) - 1) / 2) +
              ((u : ℂ) ^ ((1 - s) / 2 - 1) - (u : ℂ) ^ (-s / 2 - 1)) / 2 := by rw [hmul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpw, integral_add h1 h23, integral_div,
      integral_sub h2 h3,
      integral_Ioi_one_cpow (c := (1 - s) / 2 - 1) (by simp; linarith),
      integral_Ioi_one_cpow (c := -s / 2 - 1) (by simp; linarith)]
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
    have h1s : 1 - s ≠ 0 := fun h ↦ by
      have : s = 1 := (sub_eq_zero.mp h).symm
      simp [this] at hs
    have hrat : (-(1 : ℂ) / ((1 - s) / 2 - 1 + 1) - -(1 : ℂ) / (-s / 2 - 1 + 1)) / 2 =
        -1 / s - 1 / (1 - s) := by
      rw [show (1 - s) / 2 - 1 + 1 = (1 - s) / 2 by ring,
        show -s / 2 - 1 + 1 = -s / 2 by ring]
      field_simp [hs0, h1s]
      ring
    rw [hrat]
    ring
  rw [hinv_split]
  have hadd_int : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ ((1 - s) / 2 - 1) * ψ t) +
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s / 2 - 1) * ψ t) =
      ∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)) * ψ t := by
    rw [add_comm, ← integral_add (integrableOn_cpow_mul_theta_tail (s / 2 - 1))
      (integrableOn_cpow_mul_theta_tail ((1 - s) / 2 - 1))]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  linear_combination hadd_int

/-- Symmetric split-at-`1` theta-integral representation of the entire completed zeta part
`completedRiemannZeta₀ s` for `1 < s.re`. -/
theorem completedRiemannZeta₀_eq_split_jacobiTheta {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta₀ s =
      ∫ t in Set.Ioi (1 : ℝ),
        ((t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)) *
          ((jacobiTheta (Complex.I * t) - 1) / 2) := by
  have h := completedRiemannZeta_eq_split_jacobiTheta hs
  rw [completedRiemannZeta_eq] at h
  linear_combination h

/-- Identification of the canonical `_root_.riemannXi` function with `(s(s - 1) Λ₀(s) + 1) / 2`. -/
theorem riemannXi_eq_completedRiemannZeta₀ (s : ℂ) :
    _root_.riemannXi s = (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 := by
  rw [_root_.riemannXi_def, TauCeti.LFunctions.zetaEntireCompletion_def]
  ring

/-- Symmetric split-at-`1` Jacobi theta Mellin representation of the canonical `_root_.riemannXi`
function on `1 < s.re`. -/
theorem riemannXi_eq_split_jacobiTheta {s : ℂ} (hs : 1 < s.re) :
    _root_.riemannXi s =
      (s * (s - 1) *
        (∫ t in Set.Ioi (1 : ℝ),
          ((t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)) *
            ((jacobiTheta (Complex.I * t) - 1) / 2)) + 1) / 2 := by
  rw [riemannXi_eq_completedRiemannZeta₀, completedRiemannZeta₀_eq_split_jacobiTheta hs]

/-- Functional equation `ξ(1 - s) = ξ(s)` for the canonical `_root_.riemannXi` function. -/
theorem riemannXi_one_sub_eq (s : ℂ) : _root_.riemannXi (1 - s) = _root_.riemannXi s :=
  _root_.riemannXi_one_sub s

/-- Functional equation `Λ(1 - s) = Λ(s)` for the completed Riemann zeta function. -/
theorem completedRiemannZeta_one_sub_eq (s : ℂ) :
    completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

/-- Concrete non-vacuity witness for `_root_.riemannXi`: special values at `0` and `1`,
nonvanishing at `1 / 2`, and symmetry between `1 / 2 + i` and `1 / 2 - i`. -/
theorem riemannXi_specialValues_witness :
    _root_.riemannXi 0 = 1 / 2 ∧
      _root_.riemannXi 1 = 1 / 2 ∧
      _root_.riemannXi (1 / 2) ≠ 0 ∧
      _root_.riemannXi (1 - (1 / 2 + Complex.I)) = _root_.riemannXi (1 / 2 + Complex.I) :=
  ⟨_root_.riemannXi_zero, _root_.riemannXi_one, _root_.riemannXi_half_ne_zero,
    _root_.riemannXi_one_sub _⟩

/-! ## Section 4: Mertens / de la Vallée Poussin Inequality and `ζ(1 + it) ≠ 0` -/

/-- Mertens' trigonometric identity `3 + 4 cos θ + cos(2θ) = 2(1 + cos θ)²`. -/
theorem trigIdentity_three_four_one (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
  rw [Real.cos_two_mul]
  ring

/-- Mertens' nonnegativity inequality `0 ≤ 3 + 4 cos θ + cos(2θ)`. -/
theorem trigInequality_three_four_one_nonneg (θ : ℝ) :
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [trigIdentity_three_four_one]
  positivity

private lemma summable_vonMangoldt_div_log_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ ((Λ k / Real.log k : ℝ) : ℂ)) s n) := by
  have h1 : Summable (fun n : ℕ ↦ ‖(n : ℂ) ^ (-s)‖) := by
    refine (Real.summable_one_div_nat_rpow.mpr hs).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · have hs0 : -s ≠ 0 := fun h ↦ by
        have : s = 0 := neg_eq_zero.mp h; simp [this] at hs; linarith
      simp [Complex.zero_cpow hs0, Real.zero_rpow (by linarith : s.re ≠ 0)]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hn0,
        Complex.neg_re, Real.rpow_neg hn0.le, one_div]
  refine Summable.of_norm_bounded h1 fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real]
    have hle : ‖Λ n / Real.log n‖ ≤ 1 := by
      rcases le_or_gt n 1 with hn1 | hn1
      · have : n = 1 := by omega
        subst this; simp
      · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
        rw [Real.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog.le)]
        exact (div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hn0,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re, Real.rpow_neg hn0.le, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg hn0.le _)) hle

private lemma re_LSeries_term_vonMangoldt {σ t : ℝ} (n : ℕ) :
    (LSeries.term (fun k : ℕ ↦ ((Λ k / Real.log k : ℝ) : ℂ))
        ((σ : ℂ) + Complex.I * (t : ℂ)) n).re =
      (Λ n / (Real.log n * (n : ℝ) ^ σ)) * Real.cos (t * Real.log n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn]
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : (((n : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ)))⁻¹ =
        ((n : ℝ) : ℂ) ^ (-((σ : ℂ) + Complex.I * (t : ℂ))) := (Complex.cpow_neg _ _).symm
    rw [div_eq_mul_inv, show (n : ℂ) = ((n : ℝ) : ℂ) by simp, hpow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hexp : ((n : ℝ) : ℂ) ^ (-((σ : ℂ) + Complex.I * (t : ℂ))) =
        Complex.exp ((-(σ : ℂ) - Complex.I * (t : ℂ)) * ((Real.log n : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn0.ne'),
        ← Complex.ofReal_log hn0.le]
      congr 1; ring
    rw [hexp, Complex.exp_re]
    have hre : ((-(σ : ℂ) - Complex.I * (t : ℂ)) * ((Real.log n : ℝ) : ℂ)).re =
        -σ * Real.log n := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        zero_mul, neg_zero]
    have him : ((-(σ : ℂ) - Complex.I * (t : ℂ)) * ((Real.log n : ℝ) : ℂ)).im =
        -(t * Real.log n) := by
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, one_mul,
        zero_sub, neg_zero]
      ring
    rw [hre, him, Real.cos_neg,
      show -σ * Real.log (n : ℝ) = Real.log (n : ℝ) * (-σ) by ring,
      ← Real.rpow_def_of_pos hn0, Real.rpow_neg hn0.le]
    ring

/-- The classical `3-4-1` norm product inequality
`1 ≤ ‖ζ(σ)‖³ · ‖ζ(σ + it)‖⁴ · ‖ζ(σ + 2it)‖` for all `σ > 1` and `t ∈ ℝ`, proved directly from
the Euler-log Dirichlet series and Mertens' trigonometric inequality. -/
theorem norm_zeta_three_four_one_ge_one {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖riemannZeta (σ : ℂ)‖ ^ 3 * ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
      ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
  let a : ℕ → ℂ := fun k ↦ ((Λ k / Real.log k : ℝ) : ℂ)
  have ha_eq : (fun n : ℕ ↦ (Λ n : ℂ) / (Real.log n : ℂ)) = a := by
    ext k; simp only [a, Complex.ofReal_div]
  have hL : ∀ z : ℂ, 1 < z.re → riemannZeta z = Complex.exp (LSeries a z) := fun z hz ↦ by
    rw [← ha_eq]; exact (riemannZeta_eq_exp_LSeries hz).symm
  rw [hL (σ : ℂ) (by simpa using hσ),
    hL ((σ : ℂ) + Complex.I * (t : ℂ)) (by simpa using hσ),
    hL ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) (by simpa using hσ),
    Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  have hre_ls : ∀ z : ℂ, 1 < z.re →
      (LSeries a z).re = ∑' n : ℕ, (LSeries.term a z n).re := fun z hz ↦
    Complex.reCLM.map_tsum (summable_vonMangoldt_div_log_cpow hz)
  have hsum_ls : ∀ z : ℂ, 1 < z.re →
      Summable (fun n : ℕ ↦ (LSeries.term a z n).re) := fun z hz ↦
    (Complex.reCLM.hasSum (summable_vonMangoldt_div_log_cpow hz).hasSum).summable
  have hs0 := hsum_ls (σ : ℂ) (by simpa using hσ)
  have hs1 := hsum_ls ((σ : ℂ) + Complex.I * (t : ℂ)) (by simpa using hσ)
  have hs2 := hsum_ls ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) (by simpa using hσ)
  rw [hre_ls (σ : ℂ) (by simpa using hσ),
    hre_ls ((σ : ℂ) + Complex.I * (t : ℂ)) (by simpa using hσ),
    hre_ls ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) (by simpa using hσ),
    Nat.cast_ofNat, Nat.cast_ofNat, ← tsum_mul_left, ← tsum_mul_left,
    ← (hs0.mul_left 3).tsum_add (hs1.mul_left 4),
    ← ((hs0.mul_left 3).add (hs1.mul_left 4)).tsum_add hs2]
  refine Real.one_le_exp (tsum_nonneg fun n ↦ ?_)
  have ht0 : (LSeries.term a (σ : ℂ) n).re = (Λ n / (Real.log n * (n : ℝ) ^ σ)) * 1 := by
    simpa [a] using re_LSeries_term_vonMangoldt (σ := σ) (t := 0) n
  have ht1 : (LSeries.term a ((σ : ℂ) + Complex.I * (t : ℂ)) n).re =
      (Λ n / (Real.log n * (n : ℝ) ^ σ)) * Real.cos (t * Real.log n) :=
    re_LSeries_term_vonMangoldt (σ := σ) (t := t) n
  have ht2 : (LSeries.term a ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) n).re =
      (Λ n / (Real.log n * (n : ℝ) ^ σ)) * Real.cos (2 * (t * Real.log n)) := by
    have h := re_LSeries_term_vonMangoldt (σ := σ) (t := 2 * t) n
    have hsEq : (σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) =
        (σ : ℂ) + 2 * Complex.I * (t : ℂ) := by push_cast; ring
    rw [hsEq, show (2 * t) * Real.log (n : ℝ) = 2 * (t * Real.log (n : ℝ)) by ring] at h
    exact h
  rw [ht0, ht1, ht2,
    show 3 * ((Λ n / (Real.log n * (n : ℝ) ^ σ)) * 1) +
        4 * ((Λ n / (Real.log n * (n : ℝ) ^ σ)) * Real.cos (t * Real.log n)) +
        (Λ n / (Real.log n * (n : ℝ) ^ σ)) * Real.cos (2 * (t * Real.log n)) =
        (Λ n / (Real.log n * (n : ℝ) ^ σ)) *
          (3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * (t * Real.log n))) by ring]
  refine mul_nonneg ?_ (trigInequality_three_four_one_nonneg _)
  rcases le_or_gt n 1 with hn1 | hn1
  · interval_cases n
    · simp
    · simp [Real.log_one]
  · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg (Real.log_pos (by exact_mod_cast hn1)).le
        (Real.rpow_nonneg (Nat.cast_nonneg n) σ))

/-- Nonvanishing of the Riemann zeta function on the boundary line `Re(s) = 1`:
`riemannZeta s ≠ 0` whenever `s.re = 1`, proved directly from the simple pole at `s = 1`,
analyticity at `1 + it` and `1 + 2it`, and the `3-4-1` norm product inequality. -/
theorem zeta_ne_zero_of_re_eq_one {s : ℂ} (hs : s.re = 1) : riemannZeta s ≠ 0 := by
  by_cases him : s.im = 0
  · exact (Complex.ext (hs.trans Complex.one_re.symm)
      (him.trans Complex.one_im.symm)) ▸ riemannZeta_one_ne_zero
  · intro hzero
    have hs_ne1 : s ≠ 1 := fun h ↦ him (by simp [h])
    set t : ℝ := s.im
    have hs_eq : s = (1 : ℂ) + Complex.I * (t : ℂ) := Complex.ext (by simp [hs]) (by simp [t])
    have h2_ne1 : (1 : ℂ) + 2 * Complex.I * (t : ℂ) ≠ 1 := fun h ↦
      him (by linarith [show 2 * t = 0 by simpa using congrArg Complex.im h])
    have hres3 : Tendsto (fun σ : ℝ ↦ ((σ - 1) * ‖riemannZeta (σ : ℂ)‖) ^ 3)
        (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      have hmap : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds,
           eventually_nhdsWithin_of_forall fun σ hσ ↦ Complex.ofReal_ne_one.mpr (ne_of_gt hσ)⟩
      have hres : Tendsto (fun σ : ℝ ↦ (σ - 1) * ‖riemannZeta (σ : ℂ)‖) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
        have h1 := (zeta_simplePole_residue_one.comp hmap).norm
        simp only [norm_one] at h1
        refine h1.congr' (eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hσ.le)]
      simpa using hres.pow 3
    have hslope4 : Tendsto
        (fun σ : ℝ ↦ (‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ / (σ - 1)) ^ 4)
        (𝓝[>] (1 : ℝ)) (𝓝 (‖deriv riemannZeta s‖ ^ 4)) := by
      have hmap : Tendsto (fun σ : ℝ ↦ (σ : ℂ) + Complex.I * (t : ℂ))
          (𝓝[>] (1 : ℝ)) (𝓝[≠] s) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ) + Complex.I * (t : ℂ)) 1 :=
            Complex.continuous_ofReal.continuousAt.add continuousAt_const
          simpa [hs_eq] using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ) hEq
          linarith [show σ = 1 by
            simpa [hs] using congrArg Complex.re (Set.mem_singleton_iff.mp hEq)]
      have hquot : Tendsto (fun z : ℂ ↦ (z - s)⁻¹ • (riemannZeta z - riemannZeta s))
          (𝓝[≠] s) (𝓝 (deriv riemannZeta s)) :=
        hasDerivAt_iff_tendsto_slope.mp (differentiableAt_riemannZeta hs_ne1).hasDerivAt
      have hslope : Tendsto (fun σ : ℝ ↦ ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ / (σ - 1))
          (𝓝[>] (1 : ℝ)) (𝓝 ‖deriv riemannZeta s‖) := by
        refine (hquot.comp hmap).norm.congr'
          (eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [hzero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
          show (σ : ℂ) + Complex.I * (t : ℂ) - s = ((σ - 1 : ℝ) : ℂ) by rw [hs_eq]; push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hσ.le), div_eq_inv_mul]
      exact hslope.pow 4
    have hcont2 : Tendsto (fun σ : ℝ ↦ ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖)
        (𝓝[>] (1 : ℝ)) (𝓝 ‖riemannZeta ((1 : ℂ) + 2 * Complex.I * (t : ℂ))‖) := by
      have hcomp : ContinuousAt (fun σ : ℝ ↦ riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))) 1 :=
        ContinuousAt.comp (g := riemannZeta) (f := fun σ : ℝ ↦ (σ : ℂ) + 2 * Complex.I * (t : ℂ))
          (by simpa using (differentiableAt_riemannZeta h2_ne1).continuousAt)
          (Complex.continuous_ofReal.continuousAt.add continuousAt_const)
      simpa using hcomp.norm.tendsto.mono_left nhdsWithin_le_nhds
    have hlin : Tendsto (fun σ : ℝ ↦ σ - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun σ : ℝ ↦ σ - 1) (1 : ℝ) := continuousAt_id.sub continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod_tend : Tendsto
        (fun σ : ℝ ↦ ‖riemannZeta (σ : ℂ)‖ ^ 3 *
          ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
          ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖)
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hmul := (((hres3.mul hslope4).mul hcont2).mul hlin)
      have hlim : 1 * ‖deriv riemannZeta s‖ ^ 4 *
          ‖riemannZeta ((1 : ℂ) + 2 * Complex.I * (t : ℂ))‖ * 0 = 0 := by ring
      rw [hlim] at hmul
      refine hmul.congr' (eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) ↦ ?_)
      have hsub : σ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hσ)
      field_simp [hsub]
    have hge : (1 : ℝ) ≤ 0 := ge_of_tendsto hprod_tend
      (eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) ↦ norm_zeta_three_four_one_ge_one hσ t)
    linarith

/-- Concrete non-vacuity witness for edge nonvanishing: `ζ(1 + i) ≠ 0`. -/
theorem zeta_one_add_I_ne_zero : riemannZeta (1 + Complex.I) ≠ 0 :=
  zeta_ne_zero_of_re_eq_one (by simp)

/-- Concrete non-vacuity witness for the Euler-Maclaurin continuation at `s = 1 / 2`:
`ζ(1/2) = -1 - (1/2) * zetaEulerMaclaurinTail (1/2)`. -/
theorem zeta_eulerMaclaurin_half_eq :
    riemannZeta (1 / 2 : ℂ) = -1 - (1 / 2 : ℂ) * zetaEulerMaclaurinTail (1 / 2 : ℂ) := by
  have h := riemannZeta_eq_eulerMaclaurin (s := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
  rw [h]; norm_num

end NumberTheory.ZetaClassCumulative
