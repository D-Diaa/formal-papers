module

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Fourier.CosineSeries
import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.Analysis.InnerProductSpace.WeightedOrthogonalBasis

/-!
# Orthonormal Hilbert Bases on $L^2(0, 1)$

Defines the Lebesgue measure `MeasureTheory.unitIntervalIooMeasure` on $(0, 1)$, the real Hilbert
space `MeasureTheory.L2UnitInterval`, and three explicit orthonormal Hilbert bases on $(0, 1)$:

1. Normalized shifted Legendre polynomials (`MeasureTheory.shiftedLegendreHilbertBasis`),
   agreeing almost everywhere with `Polynomial.probLegendreFun 0 1 n`.
2. Half-integer cosine basis (`MeasureTheory.halfCosFun`, `MeasureTheory.halfCosHilbertBasis`),
   formed by $t \mapsto \sqrt{2}\cos((n + 1/2)\pi t)$.
3. Half-integer sine basis (`MeasureTheory.halfSinFun`, `MeasureTheory.halfSinHilbertBasis`),
   formed by $t \mapsto \sqrt{2}\sin((n + 1/2)\pi t)$.

## Main declarations

* `MeasureTheory.unitIntervalIooMeasure`, `MeasureTheory.L2UnitInterval`.
* `MeasureTheory.shiftedLegendreHilbertBasis`, `MeasureTheory.coeFn_shiftedLegendreHilbertBasis`.
* `MeasureTheory.halfCosFun`, `MeasureTheory.halfCosFun_def`, `MeasureTheory.halfSinFun`,
  `MeasureTheory.halfSinFun_def`, `MeasureTheory.halfCosHilbertBasis`,
  `MeasureTheory.coeFn_halfCosHilbertBasis`, `MeasureTheory.halfSinHilbertBasis`,
  `MeasureTheory.coeFn_halfSinHilbertBasis`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Nat NNReal Polynomial Real Topology

namespace MeasureTheory

section UnitIntervalSpace

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
abbrev unitIntervalIooMeasure : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- The real Hilbert space `L²((0, 1), volume)`. -/
abbrev L2UnitInterval : Type := Lp ℝ 2 unitIntervalIooMeasure

private theorem unitIntervalIooMeasure_withDensity_one :
    unitIntervalIooMeasure.withDensity (fun _ ↦ ENNReal.ofReal 1) = unitIntervalIooMeasure := by
  simp

/-- Equality between `unitIntervalIooMeasure` and `volume.restrict (Set.Ioc 0 1)`. -/
theorem unitIntervalIooMeasure_eq_Ioc :
    unitIntervalIooMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc

private theorem unitIntervalIooMeasure_eq_Icc :
    unitIntervalIooMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

private theorem integral_unitIntervalIoo_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ t, f t ∂unitIntervalIooMeasure = ∫ t in (0 : ℝ)..1, f t := by
  rw [unitIntervalIooMeasure_eq_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- Membership in `L²((0, 1), volume)` from square-integrability on `(0, 1)`. -/
theorem memLp_unitIntervalIoo_of_integrableOn {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f unitIntervalIooMeasure)
    (h2 : IntegrableOn (fun t ↦ f t ^ 2) (Set.Ioo 0 1) volume) :
    MemLp f 2 unitIntervalIooMeasure :=
  (memLp_two_iff_integrable_sq hf).2 h2

/-- Membership in `L²((0, 1), volume)` for functions continuous on `[0, 1]`. -/
theorem memLp_unitIntervalIoo_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    MemLp f 2 unitIntervalIooMeasure := by
  refine memLp_unitIntervalIoo_of_integrableOn
    (hf.mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo) ?_
  exact ((hf.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self

end UnitIntervalSpace

section ShiftedLegendreBasis

private def shiftedLegendrePolyNorm (n : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (2 * n + 1)) * Polynomial.shiftedJacobiPoly ℝ 1 1 n

private theorem shiftedLegendrePolyNorm_eval (n : ℕ) (t : ℝ) :
    (shiftedLegendrePolyNorm n).eval t = Polynomial.probLegendreFun 0 1 n t := by
  rw [shiftedLegendrePolyNorm, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.shiftedJacobiPoly_def]
  simp only [sub_self, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  rw [← Polynomial.aeval_legendre_eq_eval_jacobiPoly, Polynomial.probLegendreFun_def]
  simp

private theorem degree_shiftedLegendrePolyNorm (n : ℕ) :
    (shiftedLegendrePolyNorm n).degree = (n : WithBot ℕ) := by
  have hs : Real.sqrt (2 * (n : ℝ) + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [shiftedLegendrePolyNorm, Polynomial.degree_C_mul hs,
    Polynomial.degree_eq_natDegree (fun h ↦ by
      have hc := Polynomial.coeff_shiftedJacobiPoly_self ℝ 1 1 n
      rw [h, Polynomial.coeff_zero] at hc
      have hpos : (0 : ℝ) < Ring.choose (1 + 1 + 2 * (n : ℝ) - 2) n := by
        rw [show (1 : ℝ) + 1 + 2 * (n : ℝ) - 2 = ((2 * n : ℕ) : ℝ) by push_cast; ring,
          Ring.choose_natCast]
        exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
      linarith),
    Polynomial.natDegree_shiftedJacobiPoly_of_pos one_pos one_pos n]

private theorem shiftedJacobiNormSq_one_one (n : ℕ) :
    Polynomial.shiftedJacobiNormSq 1 1 n = (2 * (n : ℝ) + 1)⁻¹ := by
  rw [Polynomial.shiftedJacobiNormSq_def]
  have h1 : (1 : ℝ) + 1 + 2 * (n : ℝ) - 2 = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  have h2 : (n : ℝ) + 1 = ((n : ℕ) : ℝ) + 1 := rfl
  have h3 : (1 : ℝ) + 1 + 2 * (n : ℝ) = ((2 * n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, h3, Ring.choose_natCast, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  have hch : ((2 * n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    rw [show 2 * n - n = n by omega] at this
    exact_mod_cast this
  have hfac : ((2 * n + 1)! : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  have hne1 : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [hfac]
  calc ((2 * n).choose n : ℝ) * ((n ! : ℝ) * (n ! : ℝ) / ((2 * (n : ℝ) + 1) * ((2 * n)! : ℝ)))
      = (((2 * n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ)) /
          ((2 * (n : ℝ) + 1) * ((2 * n)! : ℝ)) := by ring
    _ = ((2 * n)! : ℝ) / ((2 * (n : ℝ) + 1) * ((2 * n)! : ℝ)) := by rw [hch]
    _ = (2 * (n : ℝ) + 1)⁻¹ := by field_simp

private theorem integral_shiftedLegendrePolyNorm_mul (m n : ℕ) :
    ∫ x, (shiftedLegendrePolyNorm m).eval x * (shiftedLegendrePolyNorm n).eval x * (1 : ℝ)
      ∂unitIntervalIooMeasure = if m = n then 1 else 0 := by
  simp_rw [shiftedLegendrePolyNorm, Polynomial.eval_mul, Polynomial.eval_C, mul_one]
  rw [unitIntervalIooMeasure_eq_Icc]
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl]
    have hsq := Polynomial.integral_Icc_shiftedJacobiPoly_sq one_pos one_pos m
    simp only [sub_self, Real.rpow_zero, one_mul] at hsq
    calc ∫ x in Set.Icc (0 : ℝ) 1,
          (Real.sqrt (2 * m + 1) * (Polynomial.shiftedJacobiPoly ℝ 1 1 m).eval x) *
          (Real.sqrt (2 * m + 1) * (Polynomial.shiftedJacobiPoly ℝ 1 1 m).eval x)
        = (Real.sqrt (2 * m + 1) * Real.sqrt (2 * m + 1)) *
            ∫ x in Set.Icc (0 : ℝ) 1,
              ((Polynomial.shiftedJacobiPoly ℝ 1 1 m).eval x) ^ 2 := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by ring
      _ = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1)⁻¹ := by
          rw [Real.mul_self_sqrt (by positivity), hsq, shiftedJacobiNormSq_one_one]
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · rw [ite_eq_right hmn]
    have horth := Polynomial.integral_Icc_shiftedJacobiPoly_mul_eq_zero one_pos one_pos hmn
    simp only [sub_self, Real.rpow_zero, one_mul] at horth
    calc ∫ x in Set.Icc (0 : ℝ) 1,
          (Real.sqrt (2 * m + 1) * (Polynomial.shiftedJacobiPoly ℝ 1 1 m).eval x) *
          (Real.sqrt (2 * n + 1) * (Polynomial.shiftedJacobiPoly ℝ 1 1 n).eval x)
        = (Real.sqrt (2 * m + 1) * Real.sqrt (2 * n + 1)) *
            ∫ x in Set.Icc (0 : ℝ) 1,
              (Polynomial.shiftedJacobiPoly ℝ 1 1 m).eval x *
              (Polynomial.shiftedJacobiPoly ℝ 1 1 n).eval x := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by ring
      _ = 0 := by rw [horth, mul_zero]

private theorem exp_moment_unitIntervalIooMeasure :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
      (unitIntervalIooMeasure.withDensity fun _ ↦ ENNReal.ofReal 1) := by
  refine ⟨1, one_pos, ?_⟩
  rw [unitIntervalIooMeasure_withDensity_one, unitIntervalIooMeasure_eq_Icc]
  have hc : Continuous fun x : ℝ ↦ Real.exp (1 * |x|) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_abs)
  exact hc.continuousOn.integrableOn_Icc

/-- Orthonormal Hilbert basis of `L2UnitInterval` formed by the normalized shifted Legendre
polynomials `Polynomial.probLegendreFun 0 1 n`. -/
noncomputable def shiftedLegendreHilbertBasis : HilbertBasis ℕ ℝ L2UnitInterval :=
  TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
    (fun n x ↦ (shiftedLegendrePolyNorm n).eval x)
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (.of_forall fun _ ↦ one_pos)
    aemeasurable_const
    (fun _ ↦ one_pos)
    integral_shiftedLegendrePolyNorm_mul
    (TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) exp_moment_unitIntervalIooMeasure
      shiftedLegendrePolyNorm (fun _ ↦ (1 : ℝ)))
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
      shiftedLegendrePolyNorm (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      degree_shiftedLegendrePolyNorm (fun _ ↦ one_pos) exp_moment_unitIntervalIooMeasure)

/-- Element-level almost-everywhere characterization of `shiftedLegendreHilbertBasis` via
`Polynomial.probLegendreFun 0 1`. -/
theorem coeFn_shiftedLegendreHilbertBasis (n : ℕ) :
    ⇑(shiftedLegendreHilbertBasis n) =ᵐ[unitIntervalIooMeasure]
      Polynomial.probLegendreFun 0 1 n := by
  rw [shiftedLegendreHilbertBasis]
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
    (fun m x ↦ (shiftedLegendrePolyNorm m).eval x)
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (.of_forall fun _ ↦ one_pos) aemeasurable_const (fun _ ↦ one_pos)
    integral_shiftedLegendrePolyNorm_mul
    (TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) exp_moment_unitIntervalIooMeasure
      shiftedLegendrePolyNorm (fun _ ↦ (1 : ℝ)))
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
      shiftedLegendrePolyNorm (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      degree_shiftedLegendrePolyNorm (fun _ ↦ one_pos) exp_moment_unitIntervalIooMeasure) n]
    with x hx
  simpa [shiftedLegendrePolyNorm_eval] using hx

end ShiftedLegendreBasis

section HalfTrigBases

/-- Half-integer cosine orthonormal function `t ↦ √2 * cos ((n + 1/2) * π * t)` on `(0, 1)`. -/
@[expose] def halfCosFun (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.cos (((n : ℝ) + 1 / 2) * Real.pi * t)

/-- Definitional formula for `MeasureTheory.halfCosFun`. -/
theorem halfCosFun_def (n : ℕ) (t : ℝ) :
    halfCosFun n t = Real.sqrt 2 * Real.cos (((n : ℝ) + 1 / 2) * Real.pi * t) := rfl

/-- Half-integer sine orthonormal function `t ↦ √2 * sin ((n + 1/2) * π * t)` on `(0, 1)`. -/
@[expose] def halfSinFun (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((n : ℝ) + 1 / 2) * Real.pi * t)

/-- Definitional formula for `MeasureTheory.halfSinFun`. -/
theorem halfSinFun_def (n : ℕ) (t : ℝ) :
    halfSinFun n t = Real.sqrt 2 * Real.sin (((n : ℝ) + 1 / 2) * Real.pi * t) := rfl

/-- Value of `MeasureTheory.halfCosFun` at `t = 0`. -/
@[simp, grind =] theorem halfCosFun_zero (n : ℕ) : halfCosFun n 0 = Real.sqrt 2 := by
  simp [halfCosFun_def]

/-- Value of `MeasureTheory.halfSinFun` at `t = 0`. -/
@[simp, grind =] theorem halfSinFun_zero (n : ℕ) : halfSinFun n 0 = 0 := by
  simp [halfSinFun_def]

private theorem integral_cos_int_mul_pi_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * t) = 0 := by
  have hkπ : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * x) / ((k : ℝ) * Real.pi))
        (Real.cos ((k : ℝ) * Real.pi * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * Real.pi * x) ((k : ℝ) * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi)
    convert (h1.sin).div_const ((k : ℝ) * Real.pi) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * t)).intervalIntegrable
      _ _)]
  simp [Real.sin_int_mul_pi]

private theorem integral_halfCosFun_mul (m n : ℕ) :
    ∫ t, halfCosFun m t * halfCosFun n t * (1 : ℝ) ∂unitIntervalIooMeasure =
      if m = n then 1 else 0 := by
  rw [integral_unitIntervalIoo_eq_intervalIntegral]
  have hrew : (fun t : ℝ ↦ halfCosFun m t * halfCosFun n t * 1) =
      fun t : ℝ ↦ Real.cos (((((m : ℤ) - n : ℤ) : ℝ)) * Real.pi * t) +
        Real.cos (((((m : ℤ) + n + 1 : ℤ) : ℝ)) * Real.pi * t) := by
    ext t
    rw [halfCosFun_def, halfCosFun_def]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hprod := Real.two_mul_cos_mul_cos (((m : ℝ) + 1 / 2) * Real.pi * t)
      (((n : ℝ) + 1 / 2) * Real.pi * t)
    calc (Real.sqrt 2 * Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t)) *
          (Real.sqrt 2 * Real.cos (((n : ℝ) + 1 / 2) * Real.pi * t)) * 1
        = 2 * Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t) *
            Real.cos (((n : ℝ) + 1 / 2) * Real.pi * t) := by
          linear_combination
            (Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t) *
              Real.cos (((n : ℝ) + 1 / 2) * Real.pi * t)) * h2
      _ = Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t - ((n : ℝ) + 1 / 2) * Real.pi * t) +
            Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t + ((n : ℝ) + 1 / 2) * Real.pi * t) :=
          hprod
      _ = Real.cos (((((m : ℤ) - n : ℤ) : ℝ)) * Real.pi * t) +
            Real.cos (((((m : ℤ) + n + 1 : ℤ) : ℝ)) * Real.pi * t) := by
          push_cast
          congr 2 <;> ring
  have hne_add : (m : ℤ) + n + 1 ≠ 0 := by positivity
  rw [hrew, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (((((m : ℤ) - n : ℤ) : ℝ)) * Real.pi * t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (((((m : ℤ) + n + 1 : ℤ) : ℝ)) * Real.pi * t)).intervalIntegrable _ _),
    integral_cos_int_mul_pi_eq_zero hne_add, add_zero]
  by_cases hmn : m = n
  · subst hmn
    simp
  · rw [ite_eq_right hmn,
      integral_cos_int_mul_pi_eq_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hmn))]

private theorem integral_halfSinFun_mul (m n : ℕ) :
    ∫ t, halfSinFun m t * halfSinFun n t * (1 : ℝ) ∂unitIntervalIooMeasure =
      if m = n then 1 else 0 := by
  rw [integral_unitIntervalIoo_eq_intervalIntegral]
  have hrew : (fun t : ℝ ↦ halfSinFun m t * halfSinFun n t * 1) =
      fun t : ℝ ↦ Real.cos (((((m : ℤ) - n : ℤ) : ℝ)) * Real.pi * t) -
        Real.cos (((((m : ℤ) + n + 1 : ℤ) : ℝ)) * Real.pi * t) := by
    ext t
    rw [halfSinFun_def, halfSinFun_def]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hprod := Real.two_mul_sin_mul_sin (((m : ℝ) + 1 / 2) * Real.pi * t)
      (((n : ℝ) + 1 / 2) * Real.pi * t)
    calc (Real.sqrt 2 * Real.sin (((m : ℝ) + 1 / 2) * Real.pi * t)) *
          (Real.sqrt 2 * Real.sin (((n : ℝ) + 1 / 2) * Real.pi * t)) * 1
        = 2 * Real.sin (((m : ℝ) + 1 / 2) * Real.pi * t) *
            Real.sin (((n : ℝ) + 1 / 2) * Real.pi * t) := by
          linear_combination
            (Real.sin (((m : ℝ) + 1 / 2) * Real.pi * t) *
              Real.sin (((n : ℝ) + 1 / 2) * Real.pi * t)) * h2
      _ = Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t - ((n : ℝ) + 1 / 2) * Real.pi * t) -
            Real.cos (((m : ℝ) + 1 / 2) * Real.pi * t + ((n : ℝ) + 1 / 2) * Real.pi * t) :=
          hprod
      _ = Real.cos (((((m : ℤ) - n : ℤ) : ℝ)) * Real.pi * t) -
            Real.cos (((((m : ℤ) + n + 1 : ℤ) : ℝ)) * Real.pi * t) := by
          push_cast
          congr 2 <;> ring
  have hne_add : (m : ℤ) + n + 1 ≠ 0 := by positivity
  rw [hrew, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (((((m : ℤ) - n : ℤ) : ℝ)) * Real.pi * t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (((((m : ℤ) + n + 1 : ℤ) : ℝ)) * Real.pi * t)).intervalIntegrable _ _),
    integral_cos_int_mul_pi_eq_zero hne_add, sub_zero]
  by_cases hmn : m = n
  · subst hmn
    simp
  · rw [ite_eq_right hmn,
      integral_cos_int_mul_pi_eq_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hmn))]

private theorem memLp_halfCosFun (n : ℕ) :
    MemLp (fun x ↦ algebraMap ℝ ℝ (halfCosFun n x / Real.sqrt 1)) 2
      (unitIntervalIooMeasure.withDensity fun _ ↦ ENNReal.ofReal 1) := by
  rw [unitIntervalIooMeasure_withDensity_one]
  refine memLp_unitIntervalIoo_of_continuousOn ?_
  have hc : Continuous fun x : ℝ ↦ Real.sqrt 2 * Real.cos (((n : ℝ) + 1 / 2) * Real.pi * x) := by
    fun_prop
  simpa [halfCosFun_def] using hc.continuousOn

private theorem memLp_halfSinFun (n : ℕ) :
    MemLp (fun x ↦ algebraMap ℝ ℝ (halfSinFun n x / Real.sqrt 1)) 2
      (unitIntervalIooMeasure.withDensity fun _ ↦ ENNReal.ofReal 1) := by
  rw [unitIntervalIooMeasure_withDensity_one]
  refine memLp_unitIntervalIoo_of_continuousOn ?_
  have hc : Continuous fun x : ℝ ↦ Real.sqrt 2 * Real.sin (((n : ℝ) + 1 / 2) * Real.pi * x) := by
    fun_prop
  simpa [halfSinFun_def] using hc.continuousOn

private theorem memLp_reflect_Ioc_two {f : ℝ → ℝ} (hf : MemLp f 2 unitIntervalIooMeasure) (σ : ℝ) :
    MemLp (fun t : ℝ ↦ if t ≤ 1 then f t else σ * f (2 - t)) 2
      (volume.restrict (Set.Ioc (0 : ℝ) 2)) := by
  have h1 : (fun t : ℝ ↦ if t ≤ 1 then f t else σ * f (2 - t)) =
      (Set.Iic (1 : ℝ)).piecewise f (fun t ↦ σ * f (2 - t)) := by
    ext t
    by_cases ht : t ≤ 1 <;> simp [Set.piecewise, ht]
  rw [h1]
  refine MemLp.piecewise measurableSet_Iic.nullMeasurableSet ?_ ?_
  · have hset : Set.Iic (1 : ℝ) ∩ Set.Ioc 0 2 = Set.Ioc 0 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨ht1, ht0, _⟩ ↦ ⟨ht0, ht1⟩, fun ⟨ht0, ht1⟩ ↦ ⟨ht1, ht0, by linarith⟩⟩
    rw [Measure.restrict_restrict measurableSet_Iic, hset, ← unitIntervalIooMeasure_eq_Ioc]
    exact hf
  · have hset : (Set.Iic (1 : ℝ))ᶜ ∩ Set.Ioc 0 2 = Set.Ioc 1 2 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iic, not_le, Set.mem_Ioc]
      exact ⟨fun ⟨ht1, _, ht2⟩ ↦ ⟨ht1, ht2⟩, fun ⟨ht1, ht2⟩ ↦ ⟨ht1, by linarith, ht2⟩⟩
    rw [Measure.restrict_restrict measurableSet_Iic.compl, hset]
    have hmp : MeasurePreserving (fun t : ℝ ↦ 2 - t) (volume.restrict (Set.Ioc (1 : ℝ) 2))
        (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      have := ((volume : Measure ℝ).measurePreserving_sub_left 2).restrict_preimage
        (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
      rwa [preimage_const_sub_Ico, show (2 : ℝ) - 1 = 1 by norm_num,
        show (2 : ℝ) - 0 = 2 by norm_num] at this
    have hf' : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← unitIntervalIooMeasure_eq_Ioc]
    exact (hf'.comp_measurePreserving hmp).const_mul σ

private theorem integral_reflect_mul {f F : ℝ → ℝ}
    (hf : MemLp f 2 unitIntervalIooMeasure) (hFc : Continuous F) (σ : ℝ) :
    ∫ t in (0 : ℝ)..2, (if t ≤ 1 then f t else σ * f (2 - t)) * F t =
      ∫ u in (0 : ℝ)..1, f u * (F u + σ * F (2 - u)) := by
  have hfi : IntervalIntegrable f volume 0 1 := by
    have : IsFiniteMeasure unitIntervalIooMeasure := isFiniteMeasure_restrict.2 (by simp)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hf1 : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rwa [← unitIntervalIooMeasure_eq_Ioc]
    exact hf1.integrable one_le_two
  have hfi' : IntervalIntegrable (fun t ↦ σ * f (2 - t)) volume 1 2 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num] using
      (hfi.const_mul σ).comp_sub_left 2 |>.symm
  have hint1 : IntervalIntegrable (fun u ↦ f u * F u) volume 0 1 := by
    simpa [mul_comm] using hfi.continuousOn_mul hFc.continuousOn
  have hint2 : IntervalIntegrable (fun u ↦ f u * (σ * F (2 - u))) volume 0 1 := by
    have hcont2 : Continuous fun u : ℝ ↦ F (2 - u) := hFc.comp (by fun_prop)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (hfi.const_mul σ).continuousOn_mul hcont2.continuousOn
  have hintL : IntervalIntegrable
      (fun t ↦ (if t ≤ 1 then f t else σ * f (2 - t)) * F t) volume 0 1 := by
    refine hint1.congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [ht.2]
  have hintR : IntervalIntegrable
      (fun t ↦ (if t ≤ 1 then f t else σ * f (2 - t)) * F t) volume 1 2 := by
    refine (hfi'.continuousOn_mul hFc.continuousOn).congr_ae ?_
    rw [uIoc_of_le one_le_two]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [not_le.mpr ht.1]
    ring
  have hleft : ∫ t in (0 : ℝ)..1, (if t ≤ 1 then f t else σ * f (2 - t)) * F t =
      ∫ u in (0 : ℝ)..1, f u * F u := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp [ht.2]
  have hright : ∫ t in (1 : ℝ)..2, (if t ≤ 1 then f t else σ * f (2 - t)) * F t =
      ∫ u in (0 : ℝ)..1, f u * (σ * F (2 - u)) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t ↦ σ * f (2 - t) * F t) (a := (0 : ℝ)) (b := 1) 2
    simp only [sub_zero, sub_sub_cancel, show (2 : ℝ) - 1 = 1 by norm_num] at hsub
    have h1 : ∫ t in (1 : ℝ)..2, (if t ≤ 1 then f t else σ * f (2 - t)) * F t =
        ∫ t in (1 : ℝ)..2, σ * f (2 - t) * F t := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le one_le_two] at ht
      simp [not_le.mpr ht.1]
    rw [h1, ← hsub]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft, hright,
    ← intervalIntegral.integral_add hint1 hint2]
  congr 1 with u
  ring

private theorem halfTrig_complete (f : ℕ → ℝ → ℝ) (hf : ∀ n, MemLp
    (fun x ↦ algebraMap ℝ ℝ (f n x / Real.sqrt 1)) 2
    (unitIntervalIooMeasure.withDensity fun _ ↦ ENNReal.ofReal 1))
    (trig : ℝ → ℝ) (htrig_cont : Continuous trig) (σ : ℝ)
    (htrig_refl : ∀ (k : ℕ) (u : ℝ),
      trig ((k : ℝ) * Real.pi * u / 2) + σ * trig ((k : ℝ) * Real.pi * (2 - u) / 2) =
        (1 - (-1 : ℝ) ^ k) * trig ((k : ℝ) * Real.pi * u / 2))
    (htrig_odd : ∀ (m : ℕ) (u : ℝ),
      trig (↑(2 * m + 1) * (Real.pi * u) / 2) = (Real.sqrt 2)⁻¹ * f m u)
    (htrig_vanish : ∀ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) 2)) →
      (∀ k : ℕ, 0 < k → ∫ t in (0 : ℝ)..2, g t * trig (k * Real.pi * (t - 0) / (2 - 0)) = 0) →
      (∫ t in (0 : ℝ)..2, g t * trig (0 * Real.pi * (t - 0) / (2 - 0)) = 0) →
      g =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 2)] 0) :
    (Submodule.span ℝ (Set.range (TauCeti.bareNormalizedLp (𝕜 := ℝ)
      f (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) hf)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro G hG
  have hG_unit : MemLp (⇑G) 2 unitIntervalIooMeasure := by
    simpa [unitIntervalIooMeasure_withDensity_one] using Lp.memLp G
  have horth : ∀ n : ℕ, ∫ u in (0 : ℝ)..1, G u * f n u = 0 := fun n ↦ by
    have h0 := (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at h0
    have h1 : ∫ x, G x * f n x
        ∂(unitIntervalIooMeasure.withDensity fun _ ↦ ENNReal.ofReal 1) = 0 := by
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.coeFn_bareNormalizedLp (𝕜 := ℝ)
        f (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) hf n] with x hx
      rw [hx, RCLike.inner_apply, RCLike.conj_to_real, Algebra.algebraMap_self,
        RingHom.id_apply, Real.sqrt_one, div_one]
    simpa [unitIntervalIooMeasure_withDensity_one,
      integral_unitIntervalIoo_eq_intervalIntegral] using h1
  let g : ℝ → ℝ := fun t ↦ if t ≤ 1 then G t else σ * G (2 - t)
  have hg_mem : MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) 2)) :=
    memLp_reflect_Ioc_two hG_unit σ
  have hg_k : ∀ k : ℕ,
      ∫ t in (0 : ℝ)..2, g t * trig (k * Real.pi * (t - 0) / (2 - 0)) = 0 := by
    intro k
    have hrew : (fun t : ℝ ↦ g t * trig (k * Real.pi * (t - 0) / (2 - 0))) =
        fun t : ℝ ↦ (if t ≤ 1 then G t else σ * G (2 - t)) *
          trig ((k : ℝ) * Real.pi * t / 2) := by
      ext t; simp [g, sub_zero]
    have hcont : Continuous fun t : ℝ ↦ trig ((k : ℝ) * Real.pi * t / 2) :=
      htrig_cont.comp (by fun_prop)
    rw [hrew, integral_reflect_mul hG_unit hcont σ]
    simp_rw [htrig_refl k, ← mul_assoc, mul_comm (G _) (1 - (-1 : ℝ) ^ k), mul_assoc,
      intervalIntegral.integral_const_mul]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hpow : (1 : ℝ) - (-1 : ℝ) ^ (m + m) = 0 := by
        rw [← two_mul, pow_mul]
        norm_num
      rw [hpow, zero_mul]
    · have hhalf : ∀ u : ℝ,
          G u * trig (↑(2 * m + 1) * (Real.pi * u) / 2) =
            (Real.sqrt 2)⁻¹ * (G u * f m u) := fun u ↦ by
        rw [htrig_odd m u]
        ring
      rw [intervalIntegral.integral_congr fun u _ ↦ hhalf u,
        intervalIntegral.integral_const_mul, horth m, mul_zero, mul_zero]
  have hzero := htrig_vanish g hg_mem (fun k _ ↦ hg_k k) (by simpa using hg_k 0)
  have hsub := ae_restrict_of_ae_restrict_of_subset
    (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right one_le_two)) hzero
  have hGae : (⇑G : ℝ → ℝ) =ᵐ[unitIntervalIooMeasure] 0 := by
    filter_upwards [hsub, ae_restrict_mem measurableSet_Ioo] with t ht htm
    have hle : t ≤ 1 := htm.2.le
    dsimp only [g] at ht
    split_ifs at ht
    exact ht
  refine (Lp.eq_zero_iff_ae_eq_zero).2 (ae_iff.mpr ?_)
  rw [congrArg (fun μ : Measure ℝ ↦ μ _) unitIntervalIooMeasure_withDensity_one]
  exact ae_iff.mp hGae

private theorem halfCos_complete :
    (Submodule.span ℝ (Set.range (TauCeti.bareNormalizedLp (𝕜 := ℝ)
      halfCosFun (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) memLp_halfCosFun)))ᗮ = ⊥ := by
  refine halfTrig_complete halfCosFun memLp_halfCosFun Real.cos Real.continuous_cos (-1)
    (fun k u ↦ ?_) (fun m u ↦ ?_) (fun g hg hpos hzero ↦
      TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hg fun k ↦ by
        rcases k with _ | k
        · simpa using hzero
        · exact hpos (k + 1) (Nat.succ_pos k))
  · have harg : (k : ℝ) * Real.pi * (2 - u) / 2 =
        (k : ℝ) * Real.pi - (k : ℝ) * Real.pi * u / 2 := by ring
    rw [harg, Real.cos_nat_mul_pi_sub]
    ring
  · rw [halfCosFun_def]
    have h2 : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 :=
      inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc Real.cos (↑(2 * m + 1) * (Real.pi * u) / 2)
        = Real.cos (((m : ℝ) + 1 / 2) * Real.pi * u) := by congr 1; push_cast; ring
      _ = ((Real.sqrt 2)⁻¹ * Real.sqrt 2) *
            Real.cos (((m : ℝ) + 1 / 2) * Real.pi * u) := by rw [h2, one_mul]
      _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.cos (((m : ℝ) + 1 / 2) * Real.pi * u)) := by ring

private theorem halfSin_complete :
    (Submodule.span ℝ (Set.range (TauCeti.bareNormalizedLp (𝕜 := ℝ)
      halfSinFun (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) memLp_halfSinFun)))ᗮ = ⊥ := by
  refine halfTrig_complete halfSinFun memLp_halfSinFun Real.sin Real.continuous_sin 1
    (fun k u ↦ ?_) (fun m u ↦ ?_) (fun g hg hpos _ ↦ by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 2)) :=
        isFiniteMeasure_restrict.2 (by simp)
      exact TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hg.integrable one_le_two) hpos)
  · have harg : (k : ℝ) * Real.pi * (2 - u) / 2 =
        (k : ℝ) * Real.pi - (k : ℝ) * Real.pi * u / 2 := by ring
    rw [harg, Real.sin_nat_mul_pi_sub]
    ring
  · rw [halfSinFun_def]
    have h2 : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 :=
      inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc Real.sin (↑(2 * m + 1) * (Real.pi * u) / 2)
        = Real.sin (((m : ℝ) + 1 / 2) * Real.pi * u) := by congr 1; push_cast; ring
      _ = ((Real.sqrt 2)⁻¹ * Real.sqrt 2) *
            Real.sin (((m : ℝ) + 1 / 2) * Real.pi * u) := by rw [h2, one_mul]
      _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sin (((m : ℝ) + 1 / 2) * Real.pi * u)) := by ring

/-- Orthonormal Hilbert basis of `L2UnitInterval` formed by the half-integer cosine functions
`halfCosFun n`. -/
noncomputable def halfCosHilbertBasis : HilbertBasis ℕ ℝ L2UnitInterval :=
  TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
    halfCosFun (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (.of_forall fun _ ↦ one_pos) aemeasurable_const (fun _ ↦ one_pos)
    integral_halfCosFun_mul memLp_halfCosFun halfCos_complete

/-- Element-level almost-everywhere characterization of `halfCosHilbertBasis`. -/
theorem coeFn_halfCosHilbertBasis (n : ℕ) :
    ⇑(halfCosHilbertBasis n) =ᵐ[unitIntervalIooMeasure] halfCosFun n := by
  rw [halfCosHilbertBasis]
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
    halfCosFun (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (.of_forall fun _ ↦ one_pos) aemeasurable_const (fun _ ↦ one_pos)
    integral_halfCosFun_mul memLp_halfCosFun halfCos_complete n] with x hx
  simpa using hx

/-- Orthonormal Hilbert basis of `L2UnitInterval` formed by the half-integer sine functions
`halfSinFun n`. -/
noncomputable def halfSinHilbertBasis : HilbertBasis ℕ ℝ L2UnitInterval :=
  TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
    halfSinFun (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (.of_forall fun _ ↦ one_pos) aemeasurable_const (fun _ ↦ one_pos)
    integral_halfSinFun_mul memLp_halfSinFun halfSin_complete

/-- Element-level almost-everywhere characterization of `halfSinHilbertBasis`. -/
theorem coeFn_halfSinHilbertBasis (n : ℕ) :
    ⇑(halfSinHilbertBasis n) =ᵐ[unitIntervalIooMeasure] halfSinFun n := by
  rw [halfSinHilbertBasis]
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
    halfSinFun (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (.of_forall fun _ ↦ one_pos) aemeasurable_const (fun _ ↦ one_pos)
    integral_halfSinFun_mul memLp_halfSinFun halfSin_complete n] with x hx
  simpa using hx

end HalfTrigBases

end MeasureTheory
