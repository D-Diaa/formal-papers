module

public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Rademacher Expansion for `1 / Δ` and Shared Fourier–Laplace Bessel Integrals

This module proves:
1. The master Fourier–Laplace inversion integral
   `∫ t : ℝ, exp (c * (1 + t * I)) / (1 + t * I) ^ m = if 0 < c then 2π c^{m-1} / (m-1)! else 0`
   for `m ≥ 2` and `c : ℝ`, obtained directly from Mathlib's `Continuous.fourierInv_fourier_eq`.
2. The Bessel `I`- and `J`-function Fourier–Laplace integrals (the latter shared with
   `PaperLib.NumberTheory.ClassFieldHecke.PeterssonPoincare`):
   - `integral_exp_add_inv_div_one_add_mul_I_pow`
   - `integral_exp_sub_inv_div_one_add_mul_I_pow`
3. Rademacher's convergent Kloosterman–Bessel expansion for the Fourier coefficients `a(n)`
   (`n ≥ 1`) of `1 / Δ(q) = q⁻¹ + ∑_{n ≥ 0} a(n) qⁿ`, via an explicit `q`-series antiderivative
   on `ℍ`, Ford-circle telescoping over `CircleMethod.kloostermanCirclePairsNat N`, weight-12
   `SL₂(ℤ)` modularity of `Δ`, and `O(N⁻¹²)` tail bounds.
-/

public section

open Complex Filter MeasureTheory Real Topology
open UpperHalfPlane hiding I
open scoped BigOperators FourierTransform MatrixGroups ModularForm Nat

namespace TauCeti.RademacherProof

/-! ### 1. Master Fourier–Laplace Inversion Integral -/

public lemma norm_one_add_mul_I (t : ℝ) :
    ‖(1 : ℂ) + (t : ℂ) * I‖ = Real.sqrt (1 + t ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

private lemma one_le_norm_one_add_mul_I (t : ℝ) :
    1 ≤ ‖(1 : ℂ) + (t : ℂ) * I‖ := by
  rw [norm_one_add_mul_I]
  exact Real.one_le_sqrt.mpr (by nlinarith)

public lemma one_add_mul_I_ne_zero (t : ℝ) : (1 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

public lemma norm_inv_one_add_mul_I_pow_le {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    ‖((1 : ℂ) + (t : ℂ) * I)⁻¹ ^ m‖ ≤ (1 + t ^ 2)⁻¹ := by
  rw [norm_pow, norm_inv, inv_pow, norm_one_add_mul_I]
  have h1 : 1 ≤ Real.sqrt (1 + t ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hpow : 1 + t ^ 2 ≤ Real.sqrt (1 + t ^ 2) ^ m :=
    hsq.symm.le.trans (pow_le_pow_right₀ h1 hm)
  exact inv_anti₀ (by positivity) hpow

private lemma integrable_inv_one_add_mul_I_pow {m : ℕ} (hm : 2 ≤ m) :
    Integrable (fun t : ℝ ↦ ((1 : ℂ) + (t : ℂ) * I)⁻¹ ^ m) := by
  refine integrable_inv_one_add_sq.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (Continuous.pow
      (Continuous.inv₀ (by fun_prop) one_add_mul_I_ne_zero) m).aestronglyMeasurable
  · exact norm_inv_one_add_mul_I_pow_le hm t

private lemma integrableOn_Ioi_pow_mul_exp_neg_mul (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-a * x)) (Set.Ioi 0) := by
  have hbase : IntegrableOn
      (fun x : ℝ ↦ ((2 / a) ^ k * (k.factorial : ℝ)) * Real.exp (-(a / 2) * x)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (show -(a / 2) < 0 by linarith) 0).const_mul _
  refine hbase.mono'
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ k * Real.exp (-a * x)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
  have hx0 : 0 ≤ x := le_of_lt hx
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp_ge : (a / 2 * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (a / 2 * x) := by
    have hhs := NormedSpace.expSeries_div_hasSum_exp (a / 2 * x)
    rw [← Real.exp_eq_exp_ℝ] at hhs
    rw [← hhs.tsum_eq]
    exact hhs.summable.le_tsum k fun j _ ↦ by positivity
  have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg (-a * x))
  rw [← Real.exp_add, show a / 2 * x + -a * x = -(a / 2) * x by ring] at hmul
  have hpow : x ^ k = ((2 / a) ^ k * (k.factorial : ℝ)) *
      ((a / 2 * x) ^ k / (k.factorial : ℝ)) := by
    rw [mul_pow, div_pow, div_pow]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [hfac, ha0]
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma integrableOn_Ioi_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-x)) (Set.Ioi 0) := by
  simpa [neg_one_mul] using integrableOn_Ioi_pow_mul_exp_neg_mul k zero_lt_one

private lemma tendsto_pow_mul_cexp_neg_atTop (k : ℕ) {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) ^ k) * Complex.exp (-a * (x : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hreal : Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-a.re * x)) atTop (𝓝 0) := by
    have := tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have hcomp := this.comp (tendsto_id.const_mul_atTop ha)
    have hdiv := hcomp.div_const (a.re ^ k)
    rw [zero_div] at hdiv
    refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨0, fun x _ ↦ ?_⟩)
    simp only [Function.comp_apply, id_eq, mul_pow, neg_mul]
    rw [mul_div_right_comm, mul_div_cancel_left₀ _ (pow_ne_zero k ha.ne')]
  refine hreal.congr' (Filter.eventually_atTop.mpr ⟨0, fun x hx ↦ ?_⟩)
  dsimp only
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_exp]
  simp [neg_mul]

private lemma integral_Ioi_pow_mul_cexp_neg (k : ℕ) {a : ℂ} (ha : 0 < a.re) :
    ∫ x in Set.Ioi (0 : ℝ), ((x : ℂ) ^ k) * Complex.exp (-a * (x : ℂ)) =
      (k.factorial : ℂ) / a ^ (k + 1) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hint : ∀ j : ℕ, IntegrableOn (fun x : ℝ ↦ ((x : ℂ) ^ j) * Complex.exp (-a * (x : ℂ)))
      (Set.Ioi 0) := fun j ↦ by
    refine (integrableOn_Ioi_pow_mul_exp_neg_mul j ha).mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    · exact (by fun_prop : Continuous fun x : ℝ ↦
        ((x : ℂ) ^ j) * Complex.exp (-a * (x : ℂ))).aestronglyMeasurable
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx),
        Complex.norm_exp]
      simp [neg_mul]
  induction k with
  | zero =>
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -(a⁻¹ * Complex.exp (-a * (t : ℂ))))
        (Complex.exp (-a * (x : ℂ))) x := fun x ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -a * (t : ℂ)) (-a) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-a)
      have h2 := h1.cexp.const_mul a⁻¹ |>.neg
      convert h2 using 1
      field_simp [ha0]
    have htop : Tendsto (fun t : ℝ ↦ -(a⁻¹ * Complex.exp (-a * (t : ℂ)))) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_mul_cexp_neg_atTop 0 ha).const_mul a⁻¹).neg
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x)
      (by simpa using hint 0) htop
    simpa [pow_one, one_div] using h
  | succ k ih =>
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ ↦ -(((t : ℂ) ^ (k + 1) / a) * Complex.exp (-a * (t : ℂ))))
          (((x : ℂ) ^ (k + 1)) * Complex.exp (-a * (x : ℂ)) -
            (((k + 1 : ℕ) : ℂ) / a) * (((x : ℂ) ^ k) * Complex.exp (-a * (x : ℂ)))) x := fun x ↦ by
      have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (k + 1) / a)
          (((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k / a) x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).pow (k + 1)).div_const a
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-a * (t : ℂ)))
          (-a * Complex.exp (-a * (x : ℂ))) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -a * (t : ℂ)) (-a) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-a)
        simpa [mul_comm] using h1.cexp
      have hmul := (hpow.mul hexp).neg
      convert hmul using 1
      field_simp [ha0]
      ring
    have htop : Tendsto (fun t : ℝ ↦ -(((t : ℂ) ^ (k + 1) / a) * Complex.exp (-a * (t : ℂ))))
        atTop (𝓝 0) := by
      have h1 := ((tendsto_pow_mul_cexp_neg_atTop (k + 1) ha).div_const a).neg
      simpa [div_mul_eq_mul_div] using h1
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x)
      ((hint (k + 1)).sub ((hint k).const_mul _)) htop
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), zero_div, zero_mul, neg_zero,
      sub_zero] at hftc
    rw [integral_sub (hint (k + 1)) ((hint k).const_mul _), integral_const_mul, sub_eq_zero] at hftc
    rw [hftc, ih, Nat.factorial_succ]
    push_cast
    field_simp [ha0]
    ring

/-- **Master Fourier–Laplace inversion integral**: for `m ≥ 2` and `c : ℝ`,
`∫ t : ℝ, exp (c * (1 + t * I)) / (1 + t * I) ^ m = if 0 < c then 2π c^{m-1} / (m-1)! else 0`. -/
public theorem integral_exp_mul_div_one_add_mul_I_pow (m : ℕ) (hm : 2 ≤ m) (c : ℝ) :
    ∫ t : ℝ, Complex.exp ((c : ℂ) * (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ m =
      if 0 < c then ((2 * Real.pi * c ^ (m - 1) / ((m - 1).factorial : ℝ) : ℝ) : ℂ) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  let f : ℝ → ℂ := fun x ↦
    if 0 < x then ((x ^ (k + 1) * Real.exp (-x) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) else 0
  have hf_cont : Continuous f := by
    have h0 : (fun x : ℝ ↦ ((x ^ (k + 1) * Real.exp (-x) / ((k + 1).factorial : ℝ) : ℝ) : ℂ)) 0 =
        0 := by simp [zero_pow (Nat.succ_ne_zero k)]
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact continuousAt_const.congr
        (Filter.eventually_of_mem (Iio_mem_nhds hx)
          fun y hy ↦ (ite_eq_right (not_lt_of_gt hy)).symm)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hcont0 : ContinuousAt
          (fun x : ℝ ↦ ((x ^ (k + 1) * Real.exp (-x) / ((k + 1).factorial : ℝ) : ℝ) : ℂ)) 0 := by
        fun_prop
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont0 ε hε
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      simp only [f, lt_self_iff_false, ↓reduceIte]
      split_ifs with hy0
      · simpa [h0] using hball hy
      · simpa using hε
    · exact (by fun_prop : Continuous fun x : ℝ ↦
        ((x ^ (k + 1) * Real.exp (-x) / ((k + 1).factorial : ℝ) : ℝ) : ℂ)).continuousAt.congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ (ite_eq_left hy).symm)
  have hf_int : Integrable f := by
    have h1 : IntegrableOn (fun x : ℝ ↦
        ((x ^ (k + 1) * Real.exp (-x) / ((k + 1).factorial : ℝ) : ℝ) : ℂ)) (Set.Ioi 0) :=
      ((integrableOn_Ioi_pow_mul_exp_neg (k + 1)).div_const _).ofReal
    rw [← integrable_indicator_iff measurableSet_Ioi] at h1
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Set.indicator, f]
  have hF : ∀ ξ : ℝ, 𝓕 f ξ = ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I)⁻¹ ^ (k + 2) := by
    intro ξ
    rw [Real.fourier_eq']
    have hind : (fun x : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * inner ℝ x ξ) * I)) • f x) =
        (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦
          (((k + 1).factorial : ℂ)⁻¹) *
            (((x : ℂ) ^ (k + 1)) *
              Complex.exp (-(1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) * (x : ℂ)))) := by
      ext x
      by_cases hx : 0 < x
      · have hxI : x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr hx
        simp only [Set.indicator_of_mem hxI, f, ite_eq_left hx, smul_eq_mul, RCLike.inner_apply,
          conj_trivial]
        push_cast
        rw [div_eq_inv_mul]
        have hrearr :
            Complex.exp (-2 * (Real.pi : ℂ) * ((ξ : ℂ) * (x : ℂ)) * I) *
              ((((k + 1).factorial : ℂ))⁻¹ * ((x : ℂ) ^ (k + 1) * Complex.exp (-(x : ℂ)))) =
            (((k + 1).factorial : ℂ))⁻¹ *
              ((x : ℂ) ^ (k + 1) *
                (Complex.exp (-2 * (Real.pi : ℂ) * ((ξ : ℂ) * (x : ℂ)) * I) *
                  Complex.exp (-(x : ℂ)))) := by ring
        rw [hrearr, ← Complex.exp_add]
        congr 3; ring
      · simp [f, hx]
    rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul]
    have ha : 0 < ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I).re := by simp
    rw [integral_Ioi_pow_mul_cexp_neg (k + 1) ha]
    have hfac : (((k + 1).factorial : ℂ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k + 1)).ne'
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul, inv_pow]
  have hF_int : Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun ξ : ℝ ↦ ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I)⁻¹ ^ (k + 2) from
      funext hF]
    exact (integrable_inv_one_add_mul_I_pow (m := k + 2) (by omega)).comp_mul_left'
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) c
  rw [Real.fourierInv_eq'] at hinv
  have hchange :
      ∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * inner ℝ ξ c) * I)) • 𝓕 f ξ =
        ((2 * Real.pi)⁻¹ : ℝ) •
          ∫ t : ℝ, Complex.exp ((c : ℂ) * ((t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ (k + 2) := by
    have hcomp := Measure.integral_comp_mul_left (g := fun t : ℝ ↦
      Complex.exp ((c : ℂ) * ((t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ (k + 2)) (2 * Real.pi)
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)] at hcomp
    rw [← hcomp]
    congr 1; ext ξ
    rw [hF ξ, smul_eq_mul, inv_pow, div_eq_mul_inv]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [hchange] at hinv
  have hmul := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (c : ℂ) * z) hinv
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hlhs : ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (c : ℂ) *
      (((2 * Real.pi)⁻¹ : ℝ) •
        ∫ t : ℝ, Complex.exp ((c : ℂ) * ((t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ (k + 2)) =
      ∫ t : ℝ, Complex.exp ((c : ℂ) * (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ (k + 2) := by
    rw [Complex.real_smul]
    have hrearr :
        ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (c : ℂ) *
          ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
            ∫ t : ℝ, Complex.exp ((c : ℂ) * ((t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ (k + 2)) =
        (((2 * Real.pi) * (2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (c : ℂ) *
            ∫ t : ℝ, Complex.exp ((c : ℂ) * ((t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ (k + 2)) := by
      push_cast; ring
    rw [hrearr, mul_inv_cancel₀ hpi, Complex.ofReal_one, one_mul, ← integral_const_mul]
    congr 1; ext t
    rw [mul_div_assoc', ← Complex.exp_add]
    congr 2; ring
  rw [hlhs] at hmul
  rw [hmul]
  dsimp only [f]
  split_ifs with hc
  · rw [show k + 2 - 1 = k + 1 by omega]
    push_cast
    have hrearr :
        2 * (Real.pi : ℂ) * Complex.exp (c : ℂ) *
          ((c : ℂ) ^ (k + 1) * Complex.exp (-(c : ℂ)) / ((k + 1).factorial : ℂ)) =
        2 * (Real.pi : ℂ) * (c : ℂ) ^ (k + 1) *
          (Complex.exp (c : ℂ) * Complex.exp (-(c : ℂ))) / ((k + 1).factorial : ℂ) := by ring
    rw [hrearr, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  · simp

/-! ### 2. Shared Bessel `I` and `J` Fourier–Laplace Integrals -/

private lemma rpow_div_two_mul_sqrt_pow {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (k : ℕ) :
    (A / B) ^ ((k : ℝ) / 2) * Real.sqrt (A * B) ^ k = A ^ k := by
  rw [← Real.rpow_natCast (Real.sqrt (A * B)) k, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), Real.div_rpow hA.le hB.le, Real.mul_rpow hA.le hB.le]
  have hdiv : (k : ℝ) / 2 = (1 / 2 : ℝ) * (k : ℝ) := by ring
  rw [hdiv]
  have hBpow : B ^ ((1 / 2 : ℝ) * (k : ℝ)) ≠ 0 := by positivity
  have hA2 : A ^ ((1 / 2 : ℝ) * (k : ℝ)) * A ^ ((1 / 2 : ℝ) * (k : ℝ)) = A ^ k := by
    rw [← Real.rpow_add hA, show (1 / 2 : ℝ) * (k : ℝ) + (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) by ring,
      Real.rpow_natCast]
  calc A ^ ((1 / 2 : ℝ) * (k : ℝ)) / B ^ ((1 / 2 : ℝ) * (k : ℝ)) *
        (A ^ ((1 / 2 : ℝ) * (k : ℝ)) * B ^ ((1 / 2 : ℝ) * (k : ℝ)))
      = (A ^ ((1 / 2 : ℝ) * (k : ℝ)) * A ^ ((1 / 2 : ℝ) * (k : ℝ))) *
        (B ^ ((1 / 2 : ℝ) * (k : ℝ)) / B ^ ((1 / 2 : ℝ) * (k : ℝ))) := by ring
    _ = A ^ k := by rw [hA2, div_self hBpow, mul_one]

private lemma norm_taylor_term_one_add_mul_I_pow_le {m : ℕ} (hm : 2 ≤ m) (A : ℝ) (z : ℂ)
    (j : ℕ) (t : ℝ) :
    ‖(z ^ j / (j.factorial : ℂ)) *
        (Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ (m + j))‖ ≤
      (‖z‖ ^ j / (j.factorial : ℝ)) * Real.exp A * (1 + t ^ 2)⁻¹ := by
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_div, Complex.norm_exp,
    show ((A : ℂ) * (1 + (t : ℂ) * I)).re = A by simp, norm_pow,
    div_eq_mul_inv (Real.exp A), ← inv_pow]
  have hle := norm_inv_one_add_mul_I_pow_le (m := m + j) (by omega) t
  rw [norm_pow, norm_inv] at hle
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hle (Real.exp_nonneg A)) (by positivity)

public theorem integral_exp_add_div_one_add_mul_I_pow_of_nonpos {m : ℕ} (hm : 2 ≤ m) {A : ℝ}
    (hA : A ≤ 0) (B : ℂ) :
    ∫ t : ℝ, Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I) + B / (1 + (t : ℂ) * I)) /
        (1 + (t : ℂ) * I) ^ m = 0 := by
  let F : ℕ → ℝ → ℂ := fun j t ↦
    (B ^ j / (j.factorial : ℂ)) *
      (Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ (m + j))
  let bound : ℕ → ℝ → ℝ := fun j t ↦
    (‖B‖ ^ j / (j.factorial : ℝ)) * Real.exp A * (1 + t ^ 2)⁻¹
  have hF_meas : ∀ j, AEStronglyMeasurable (F j) volume := fun j ↦ by
    have hcont : Continuous (F j) := by
      refine Continuous.mul continuous_const (Continuous.div (by fun_prop) (by fun_prop) fun t ↦
        pow_ne_zero _ (one_add_mul_I_ne_zero t))
    exact hcont.aestronglyMeasurable
  have hbound_le : ∀ j, ∀ᵐ t ∂volume, ‖F j t‖ ≤ bound j t := fun j ↦
    Filter.Eventually.of_forall fun t ↦ norm_taylor_term_one_add_mul_I_pow_le hm A B j t
  have hsum_bound : ∀ᵐ t ∂volume, Summable (fun j ↦ bound j t) :=
    Filter.Eventually.of_forall fun t ↦ by
      have h1 : Summable (fun j : ℕ ↦ ‖B‖ ^ j / (j.factorial : ℝ)) :=
        (NormedSpace.expSeries_div_hasSum_exp ‖B‖).summable
      simpa only [bound, mul_assoc] using h1.mul_right (Real.exp A * (1 + t ^ 2)⁻¹)
  have hint_bound : Integrable (fun t : ℝ ↦ ∑' j, bound j t) := by
    have htsum : (fun t : ℝ ↦ ∑' j, bound j t) =
        fun t : ℝ ↦ (Real.exp ‖B‖ * Real.exp A) * (1 + t ^ 2)⁻¹ := by
      ext t
      dsimp only [bound]
      simp_rw [mul_assoc, tsum_mul_right]
      have hexp : ∑' j : ℕ, ‖B‖ ^ j / (j.factorial : ℝ) = Real.exp ‖B‖ := by
        have := (NormedSpace.expSeries_div_hasSum_exp ‖B‖).tsum_eq
        rwa [← Real.exp_eq_exp_ℝ] at this
      rw [hexp]
    rw [htsum]
    exact integrable_inv_one_add_sq.const_mul _
  have hF_hasSum : ∀ᵐ t ∂volume, HasSum (fun j ↦ F j t)
      (Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I) + B / (1 + (t : ℂ) * I)) /
        (1 + (t : ℂ) * I) ^ m) :=
    Filter.Eventually.of_forall fun t ↦ by
      have hexp := NormedSpace.expSeries_div_hasSum_exp (B / (1 + (t : ℂ) * I))
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      have hmul := hexp.mul_left
        (Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ m)
      rw [div_mul_eq_mul_div, ← Complex.exp_add] at hmul
      refine hmul.congr_fun fun j ↦ ?_
      dsimp only [F]
      rw [div_pow, pow_add]
      have hw : (1 : ℂ) + (t : ℂ) * I ≠ 0 := one_add_mul_I_ne_zero t
      field_simp [hw]
  have hterm_zero : ∀ j : ℕ, ∫ t : ℝ, F j t = 0 := fun j ↦ by
    dsimp only [F]
    rw [integral_const_mul, integral_exp_mul_div_one_add_mul_I_pow (m + j) (by omega) A,
      ite_eq_right (not_lt.mpr hA), mul_zero]
  have hhs := hasSum_integral_of_dominated_convergence bound hF_meas hbound_le hsum_bound
    hint_bound hF_hasSum
  have hzero : HasSum (fun j : ℕ ↦ ∫ t : ℝ, F j t) 0 := by
    simpa only [hterm_zero] using hasSum_zero
  exact hhs.unique hzero

/-- Shared Fourier–Laplace integral producing `Real.besselI`: for `m ≥ 2`, `A > 0`, `B > 0`,
`∫ t : ℝ, exp (A (1 + it) + B / (1 + it)) / (1 + it)^m = 2π (A/B)^{(m-1)/2} I_{m-1}(2√(AB))`. -/
public theorem integral_exp_add_inv_div_one_add_mul_I_pow (m : ℕ) (hm : 2 ≤ m) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    ∫ t : ℝ, Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I) + (B : ℂ) / (1 + (t : ℂ) * I)) /
        (1 + (t : ℂ) * I) ^ m =
      ((2 * Real.pi * (A / B) ^ (((m - 1 : ℕ) : ℝ) / 2) *
        Real.besselI ((m - 1 : ℕ) : ℝ) (2 * Real.sqrt (A * B)) : ℝ) : ℂ) := by
  let F : ℕ → ℝ → ℂ := fun j t ↦
    ((B : ℂ) ^ j / (j.factorial : ℂ)) *
      (Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ (m + j))
  let bound : ℕ → ℝ → ℝ := fun j t ↦
    (B ^ j / (j.factorial : ℝ)) * Real.exp A * (1 + t ^ 2)⁻¹
  have hF_meas : ∀ j, AEStronglyMeasurable (F j) volume := fun j ↦
    (Continuous.mul continuous_const (Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      pow_ne_zero _ (one_add_mul_I_ne_zero t))).aestronglyMeasurable
  have hbound_le : ∀ j, ∀ᵐ t ∂volume, ‖F j t‖ ≤ bound j t := fun j ↦
    Filter.Eventually.of_forall fun t ↦ by
      simpa [F, bound, Complex.norm_real, Real.norm_of_nonneg hB.le] using
        norm_taylor_term_one_add_mul_I_pow_le hm A (B : ℂ) j t
  have hsum_bound : ∀ᵐ t ∂volume, Summable (fun j ↦ bound j t) :=
    Filter.Eventually.of_forall fun t ↦ by
      have h1 : Summable (fun j : ℕ ↦ B ^ j / (j.factorial : ℝ)) :=
        (NormedSpace.expSeries_div_hasSum_exp B).summable
      simpa only [bound, mul_assoc] using h1.mul_right (Real.exp A * (1 + t ^ 2)⁻¹)
  have hint_bound : Integrable (fun t : ℝ ↦ ∑' j, bound j t) := by
    have htsum : (fun t : ℝ ↦ ∑' j, bound j t) =
        fun t : ℝ ↦ (Real.exp B * Real.exp A) * (1 + t ^ 2)⁻¹ := by
      ext t
      dsimp only [bound]
      simp_rw [mul_assoc, tsum_mul_right]
      have hexp : ∑' j : ℕ, B ^ j / (j.factorial : ℝ) = Real.exp B := by
        have := (NormedSpace.expSeries_div_hasSum_exp B).tsum_eq
        rwa [← Real.exp_eq_exp_ℝ] at this
      rw [hexp]
    rw [htsum]
    exact integrable_inv_one_add_sq.const_mul _
  have hF_hasSum : ∀ᵐ t ∂volume, HasSum (fun j ↦ F j t)
      (Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I) + (B : ℂ) / (1 + (t : ℂ) * I)) /
        (1 + (t : ℂ) * I) ^ m) :=
    Filter.Eventually.of_forall fun t ↦ by
      have hexp := NormedSpace.expSeries_div_hasSum_exp ((B : ℂ) / (1 + (t : ℂ) * I))
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      have hmul := hexp.mul_left
        (Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ m)
      rw [div_mul_eq_mul_div, ← Complex.exp_add] at hmul
      refine hmul.congr_fun fun j ↦ ?_
      dsimp only [F]
      rw [div_pow, pow_add]
      field_simp [one_add_mul_I_ne_zero t]
  have hhs := hasSum_integral_of_dominated_convergence bound hF_meas hbound_le hsum_bound
    hint_bound hF_hasSum
  have hbes := (Complex.hasSum_ofReal.mpr (Real.hasSum_besselI_natCast (m - 1)
    (2 * Real.sqrt (A * B)))).mul_left
      ((2 * Real.pi * (A / B) ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)
  have heq : (fun j : ℕ ↦ ∫ t : ℝ, F j t) = fun j : ℕ ↦
      ((2 * Real.pi * (A / B) ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.sqrt (A * B) / 2) ^ (2 * j + (m - 1)) /
          ((j.factorial : ℝ) * ((j + (m - 1)).factorial : ℝ)) : ℝ) : ℂ) := by
    ext j
    dsimp only [F]
    rw [integral_const_mul, integral_exp_mul_div_one_add_mul_I_pow (m + j) (by omega) A,
      ite_eq_left hA]
    have hsub : m + j - 1 = j + (m - 1) := by omega
    rw [hsub, ← Complex.ofReal_mul]
    have hterm_real :
        (B ^ j / (j.factorial : ℝ)) *
          (2 * Real.pi * A ^ (j + (m - 1)) / ((j + (m - 1)).factorial : ℝ)) =
        (2 * Real.pi * (A / B) ^ (((m - 1 : ℕ) : ℝ) / 2)) *
          ((2 * Real.sqrt (A * B) / 2) ^ (2 * j + (m - 1)) /
            ((j.factorial : ℝ) * ((j + (m - 1)).factorial : ℝ))) := by
      have h2 : 2 * Real.sqrt (A * B) / 2 = Real.sqrt (A * B) := by ring
      have hsq : Real.sqrt (A * B) ^ (2 * j) = (A * B) ^ j := by
        rw [pow_mul, Real.sq_sqrt (by positivity)]
      rw [h2, pow_add (Real.sqrt (A * B)) (2 * j) (m - 1), hsq, mul_pow, pow_add A j (m - 1)]
      have hpow := rpow_div_two_mul_sqrt_pow hA hB (m - 1)
      have hrearr :
          (2 * Real.pi * (A / B) ^ (((m - 1 : ℕ) : ℝ) / 2)) *
            (A ^ j * B ^ j * Real.sqrt (A * B) ^ (m - 1) /
              ((j.factorial : ℝ) * ((j + (m - 1)).factorial : ℝ))) =
          (2 * Real.pi * A ^ j * B ^ j *
            ((A / B) ^ (((m - 1 : ℕ) : ℝ) / 2) * Real.sqrt (A * B) ^ (m - 1))) /
            ((j.factorial : ℝ) * ((j + (m - 1)).factorial : ℝ)) := by ring
      rw [hrearr, hpow]; ring
    have hcast : ((B : ℂ) ^ j / (j.factorial : ℂ)) *
        ((2 * Real.pi * A ^ (j + (m - 1)) / ((j + (m - 1)).factorial : ℝ) : ℝ) : ℂ) =
        (((B ^ j / (j.factorial : ℝ)) *
          (2 * Real.pi * A ^ (j + (m - 1)) / ((j + (m - 1)).factorial : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, hterm_real]
  rw [heq] at hhs
  exact (hhs.unique hbes).trans (by push_cast; ring)

/-- Shared Fourier–Laplace integral producing `Complex.besselJ`: for `m ≥ 2`, `A > 0`, `B > 0`,
`∫ t : ℝ, exp (A (1 + it) - B / (1 + it)) / (1 + it)^m = 2π (A/B)^{(m-1)/2} J_{m-1}(2√(AB))`. -/
public theorem integral_exp_sub_inv_div_one_add_mul_I_pow (m : ℕ) (hm : 2 ≤ m) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    ∫ t : ℝ, Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I) - (B : ℂ) / (1 + (t : ℂ) * I)) /
        (1 + (t : ℂ) * I) ^ m =
      ((2 * Real.pi * (A / B) ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        Complex.besselJ ((m - 1 : ℕ) : ℂ) ((2 * Real.sqrt (A * B) : ℝ) : ℂ) := by
  let F : ℕ → ℝ → ℂ := fun j t ↦
    ((-(B : ℂ)) ^ j / (j.factorial : ℂ)) *
      (Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ (m + j))
  let bound : ℕ → ℝ → ℝ := fun j t ↦
    (B ^ j / (j.factorial : ℝ)) * Real.exp A * (1 + t ^ 2)⁻¹
  have hF_meas : ∀ j, AEStronglyMeasurable (F j) volume := fun j ↦
    (Continuous.mul continuous_const (Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      pow_ne_zero _ (one_add_mul_I_ne_zero t))).aestronglyMeasurable
  have hbound_le : ∀ j, ∀ᵐ t ∂volume, ‖F j t‖ ≤ bound j t := fun j ↦
    Filter.Eventually.of_forall fun t ↦ by
      simpa [F, bound, norm_neg, Complex.norm_real, Real.norm_of_nonneg hB.le] using
        norm_taylor_term_one_add_mul_I_pow_le hm A (-(B : ℂ)) j t
  have hsum_bound : ∀ᵐ t ∂volume, Summable (fun j ↦ bound j t) :=
    Filter.Eventually.of_forall fun t ↦ by
      have h1 : Summable (fun j : ℕ ↦ B ^ j / (j.factorial : ℝ)) :=
        (NormedSpace.expSeries_div_hasSum_exp B).summable
      simpa only [bound, mul_assoc] using h1.mul_right (Real.exp A * (1 + t ^ 2)⁻¹)
  have hint_bound : Integrable (fun t : ℝ ↦ ∑' j, bound j t) := by
    have htsum : (fun t : ℝ ↦ ∑' j, bound j t) =
        fun t : ℝ ↦ (Real.exp B * Real.exp A) * (1 + t ^ 2)⁻¹ := by
      ext t
      dsimp only [bound]
      simp_rw [mul_assoc, tsum_mul_right]
      have hexp : ∑' j : ℕ, B ^ j / (j.factorial : ℝ) = Real.exp B := by
        have := (NormedSpace.expSeries_div_hasSum_exp B).tsum_eq
        rwa [← Real.exp_eq_exp_ℝ] at this
      rw [hexp]
    rw [htsum]
    exact integrable_inv_one_add_sq.const_mul _
  have hF_hasSum : ∀ᵐ t ∂volume, HasSum (fun j ↦ F j t)
      (Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I) - (B : ℂ) / (1 + (t : ℂ) * I)) /
        (1 + (t : ℂ) * I) ^ m) :=
    Filter.Eventually.of_forall fun t ↦ by
      have hexp := NormedSpace.expSeries_div_hasSum_exp ((-(B : ℂ)) / (1 + (t : ℂ) * I))
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      have hmul := hexp.mul_left
        (Complex.exp ((A : ℂ) * (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ m)
      rw [div_mul_eq_mul_div, ← Complex.exp_add, neg_div, ← sub_eq_add_neg] at hmul
      refine hmul.congr_fun fun j ↦ ?_
      dsimp only [F]
      rw [← neg_div, div_pow, pow_add]
      field_simp [one_add_mul_I_ne_zero t]
  have hhs := hasSum_integral_of_dominated_convergence bound hF_meas hbound_le hsum_bound
    hint_bound hF_hasSum
  have hcard : (0 : Multiset ℂ).card ≤ ({(((m - 1 : ℕ) : ℂ) + 1)} : Multiset ℂ).card := by simp
  have hbes := ((Complex.hasSum_regularizedHGFun hcard
    (-(((2 * Real.sqrt (A * B) : ℝ) : ℂ) / 2) ^ 2)).mul_left
      ((((2 * Real.sqrt (A * B) : ℝ) : ℂ) / 2) ^ (((m - 1 : ℕ) : ℂ)))).mul_left
        ((2 * Real.pi * (A / B) ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)
  have hbesJ :
      (((2 * Real.sqrt (A * B) : ℝ) : ℂ) / 2) ^ (((m - 1 : ℕ) : ℂ)) *
        Complex.regularizedHGFun 0 {(((m - 1 : ℕ) : ℂ) + 1)}
          (-(((2 * Real.sqrt (A * B) : ℝ) : ℂ) / 2) ^ 2) =
        Complex.besselJ ((m - 1 : ℕ) : ℂ) ((2 * Real.sqrt (A * B) : ℝ) : ℂ) := by
    rw [Complex.besselJ_def]
  rw [hbesJ] at hbes
  have heq : (fun j : ℕ ↦ ∫ t : ℝ, F j t) = fun j : ℕ ↦
      ((2 * Real.pi * (A / B) ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 * Real.sqrt (A * B) : ℝ) : ℂ) / 2) ^ (((m - 1 : ℕ) : ℂ)) *
          (Complex.regularizedHGFunCoeff 0 {(((m - 1 : ℕ) : ℂ) + 1)} j *
            (-(((2 * Real.sqrt (A * B) : ℝ) : ℂ) / 2) ^ 2) ^ j)) := by
    ext j
    dsimp only [F]
    rw [integral_const_mul, integral_exp_mul_div_one_add_mul_I_pow (m + j) (by omega) A,
      ite_eq_left hA, Complex.cpow_natCast, Complex.regularizedHGFunCoeff_zero_singleton]
    have hsub : m + j - 1 = j + (m - 1) := by omega
    have hgam : Complex.Gamma (((m - 1 : ℕ) : ℂ) + 1 + (j : ℂ)) =
        (((j + (m - 1)).factorial : ℕ) : ℂ) := by
      rw [show ((m - 1 : ℕ) : ℂ) + 1 + (j : ℂ) = (((j + (m - 1) : ℕ) : ℂ) + 1) by
        push_cast; ring, Complex.Gamma_nat_eq_factorial]
    rw [hsub, hgam]
    have h2 : (((2 * Real.sqrt (A * B) : ℝ) : ℂ) / 2) = ((Real.sqrt (A * B) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2]
    have hsq : (-((Real.sqrt (A * B) : ℝ) : ℂ) ^ 2) ^ j =
        ((-1 : ℂ) ^ j) * ((A : ℂ) ^ j * (B : ℂ) ^ j) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), neg_eq_neg_one_mul, mul_pow,
        Complex.ofReal_mul, mul_pow]
    rw [hsq]
    have hpowAB_C : (((A / B) ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.sqrt (A * B) : ℝ) : ℂ) ^ (m - 1) = (A : ℂ) ^ (m - 1) := by
      exact_mod_cast rpow_div_two_mul_sqrt_pow hA hB (m - 1)
    have hneg : (-(B : ℂ)) ^ j = (-1 : ℂ) ^ j * (B : ℂ) ^ j := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg]
    push_cast
    rw [pow_add (A : ℂ) j (m - 1)]
    have hfac1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    have hfac2 : ((j + (m - 1)).factorial : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (j + (m - 1))).ne'
    have hrearr :
        2 * (Real.pi : ℂ) * (((A / B) ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (((Real.sqrt (A * B) : ℝ) : ℂ) ^ (m - 1) *
            (((j.factorial : ℂ) * ((j + (m - 1)).factorial : ℂ))⁻¹ *
              ((-1 : ℂ) ^ j * ((A : ℂ) ^ j * (B : ℂ) ^ j)))) =
        (2 * (Real.pi : ℂ) * (-1 : ℂ) ^ j * (A : ℂ) ^ j * (B : ℂ) ^ j *
          ((((A / B) ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            ((Real.sqrt (A * B) : ℝ) : ℂ) ^ (m - 1))) /
          ((j.factorial : ℂ) * ((j + (m - 1)).factorial : ℂ)) := by ring
    rw [hrearr, hpowAB_C]
    field_simp [hfac1, hfac2]
  rw [heq] at hhs
  exact hhs.unique hbes

/-! ### 3. Holomorphic `q`-Expansion of `1 / Δ` and Explicit Antiderivative on `ℍ` -/

private noncomputable def etaProd24 (q : ℂ) : ℂ :=
  ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24

private lemma etaProd24_zero : etaProd24 0 = 1 := by
  simp [etaProd24]

private lemma etaProd24_differentiableOn : DifferentiableOn ℂ etaProd24 (Metric.ball 0 1) :=
  _root_.ModularForm.differentiableOn_tprod_one_sub_pow_pow 24

private lemma etaProd24_ne_zero {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) : etaProd24 q ≠ 0 := by
  by_cases hq0 : q = 0
  · rw [hq0, etaProd24_zero]; exact one_ne_zero
  · have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq1 hq0
    let τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hΔ := _root_.ModularForm.discriminant_cuspFunction_eqOn hq
    have hcusp : UpperHalfPlane.cuspFunction 1 _root_.ModularForm.discriminant q =
        _root_.ModularForm.discriminant τ := by
      simp [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0,
        UpperHalfPlane.ofComplex_apply_of_im_pos him, τ]
    rw [hcusp] at hΔ
    intro h0
    dsimp only [etaProd24] at h0
    have hzero : _root_.ModularForm.discriminant τ = 0 := by
      rw [hΔ]; dsimp only; rw [h0, mul_zero]
    exact _root_.ModularForm.discriminant_ne_zero τ hzero

private noncomputable def etaProd24Inv (q : ℂ) : ℂ := (etaProd24 q)⁻¹

private lemma etaProd24Inv_zero : etaProd24Inv 0 = 1 := by
  simp [etaProd24Inv, etaProd24_zero]

private lemma etaProd24Inv_differentiableOn :
    DifferentiableOn ℂ etaProd24Inv (Metric.ball 0 1) :=
  etaProd24_differentiableOn.inv fun _ hq ↦ etaProd24_ne_zero hq

/-- Taylor coefficient `b(m)` of `(∏_{j ≥ 1} (1 - q^j)^{24})⁻¹ = ∑_{m ≥ 0} b(m) q^m` on the open
unit disk (`b(0) = 1`, `b(n + 1) = inverseDeltaCoeff n`). -/
public noncomputable def invDeltaCoeffTaylor (m : ℕ) : ℂ :=
  ((m.factorial : ℂ)⁻¹) * iteratedDeriv m etaProd24Inv 0

private lemma invDeltaCoeffTaylor_zero : invDeltaCoeffTaylor 0 = 1 := by
  simp [invDeltaCoeffTaylor, etaProd24Inv_zero]

private lemma hasSum_etaProd24Inv {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ invDeltaCoeffTaylor m * q ^ m) (etaProd24Inv q) := by
  have h := Complex.hasSum_taylorSeries_on_ball etaProd24Inv_differentiableOn
    (by simpa [Metric.mem_ball, dist_zero_right] using hq)
  refine h.congr_fun fun m ↦ ?_
  simp only [invDeltaCoeffTaylor, sub_zero, smul_eq_mul]
  ring

public lemma summable_norm_invDeltaCoeffTaylor_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ ‖invDeltaCoeffTaylor m‖ * r ^ m) := by
  have hrC : ‖(r : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have h := (hasSum_etaProd24Inv hrC).summable.norm
  refine h.congr fun m ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]

private lemma hasSum_etaProd24 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦
      (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff (m + 1) * q ^ m)
      (etaProd24 q) := by
  by_cases hq0 : q = 0
  · subst hq0
    have h0 : HasSum (fun m : ℕ ↦
        (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff (m + 1) * (0 : ℂ) ^ m)
        ((UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff 1 * 1) := by
      have hite := hasSum_ite_eq (0 : ℕ)
        ((UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff 1 * (1 : ℂ))
      refine hite.congr_fun fun m ↦ ?_
      cases m with
      | zero => simp
      | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
    simpa [etaProd24_zero, _root_.ModularForm.discriminant_qExpansion_coeff_one] using h0
  · have hqmem : q ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    have hqexp := UpperHalfPlane.hasSum_qExpansion_of_norm_lt
      (f := CuspForm.discriminant) one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
        one_mem_strictPeriods_SL)
      (ModularFormClass.holo CuspForm.discriminant)
      (ModularFormClass.bdd_at_infty CuspForm.discriminant) hq
    have hcoe : (CuspForm.discriminant : ℍ → ℂ) = _root_.ModularForm.discriminant :=
      CuspForm.coe_discriminant
    rw [hcoe] at hqexp
    have hcusp : UpperHalfPlane.cuspFunction 1 _root_.ModularForm.discriminant q =
        q * etaProd24 q := _root_.ModularForm.discriminant_cuspFunction_eqOn hqmem
    rw [hcusp] at hqexp
    have hshift := (hasSum_nat_add_iff' 1).mpr hqexp
    simp only [Finset.sum_range_one, TauCeti.ModularForm.discriminant_qExpansion_coeff_zero,
      zero_smul, sub_zero] at hshift
    have hmul := hshift.mul_left q⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    simp only [smul_eq_mul, pow_succ']
    field_simp [hq0]

/-- Formal power-series inverse identity `(Δ(q) / q) * (∑ b(m) q^m) = 1` in `ℂ⟦q⟧`. -/
public theorem powerSeries_mul_invDeltaCoeffTaylor_eq_one :
    (PowerSeries.mk fun m : ℕ ↦
        (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff (m + 1)) *
      (PowerSeries.mk invDeltaCoeffTaylor) = 1 := by
  let d : ℕ → ℂ := fun m ↦
    (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff (m + 1)
  let c : ℕ → ℂ := fun k ↦ ∑ p ∈ Finset.antidiagonal k, d p.1 * invDeltaCoeffTaylor p.2
  have hc_sum : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k : ℕ ↦ c k * q ^ k) 1 := by
    intro q hq
    have hd := hasSum_etaProd24 hq
    have hb := hasSum_etaProd24Inv hq
    have hprod : etaProd24 q * etaProd24Inv q = 1 :=
      mul_inv_cancel₀ (etaProd24_ne_zero (by simpa [Metric.mem_ball, dist_zero_right] using hq))
    have hsum_anti := summable_sum_mul_antidiagonal_of_summable_norm'
      hd.summable.norm hd.summable hb.summable.norm hb.summable
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      hd.summable.norm hb.summable.norm
    rw [hd.tsum_eq, hb.tsum_eq, hprod] at htsum
    refine (htsum ▸ hsum_anti.hasSum).congr_fun fun k ↦ ?_
    dsimp only [c]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    rw [← hpk, pow_add]
    ring
  have hfps_c : HasFPowerSeriesOnBall (fun _ : ℂ ↦ (1 : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ c) 0 (1 / 2 : NNReal) := by
    refine ⟨?_, by norm_num, ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_summable _ (r := (1 / 2 : NNReal)) ?_
      have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by norm_num
      have hsumm := (hc_sum ((1 / 2 : ℝ) : ℂ) hhalf).summable.norm
      refine hsumm.congr fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      norm_cast
    · intro y hy
      rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
      have hy_half : ‖y‖ < (1 / 2 : ℝ) := by
        have h' : ENNReal.ofReal ‖y‖ < ENNReal.ofReal (1 / 2 : ℝ) := by
          simpa using hy
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp h'
      have hy1 : ‖y‖ < 1 := lt_trans hy_half (by norm_num)
      simpa [FormalMultilinearSeries.ofScalars, zero_add, mul_comm] using hc_sum y hy1
  have hfps_one : HasFPowerSeriesOnBall (fun _ : ℂ ↦ (1 : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ if k = 0 then (1 : ℂ) else 0)) 0
      (1 / 2 : NNReal) := by
    refine ⟨?_, by norm_num, ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_summable _ (r := (1 / 2 : NNReal)) ?_
      refine (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_)
      have hk0 : k ≠ 0 := by simpa using hk
      simp [hk0]
    · intro y _
      have hite := hasSum_ite_eq (0 : ℕ) (1 : ℂ)
      refine hite.congr_fun fun k ↦ ?_
      cases k with
      | zero => simp [FormalMultilinearSeries.ofScalars]
      | succ k => simp [FormalMultilinearSeries.ofScalars]
  have heq_fps := hfps_c.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps_one.hasFPowerSeriesAt
  ext k
  have hk := congrFun (congrArg DFunLike.coe (congrFun heq_fps k)) (fun _ ↦ (1 : ℂ))
  simp only [FormalMultilinearSeries.ofScalars, smul_apply, smul_eq_mul] at hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simpa [c, d] using hk

private lemma discriminant_eq_qParam_mul_etaProd24 (τ : ℍ) :
    _root_.ModularForm.discriminant τ =
      Function.Periodic.qParam 1 τ * etaProd24 (Function.Periodic.qParam 1 τ) := by
  have hq : Function.Periodic.qParam 1 τ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using
      Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hΔ := _root_.ModularForm.discriminant_cuspFunction_eqOn hq
  have hcusp := SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ
    one_mem_strictPeriods_SL one_ne_zero
  rw [CuspForm.coe_discriminant] at hcusp
  simpa [hcusp, etaProd24] using hΔ

private lemma inv_discriminant_eq_qParam_inv_mul_etaProd24Inv (τ : ℍ) :
    (_root_.ModularForm.discriminant τ)⁻¹ =
      (Function.Periodic.qParam 1 τ)⁻¹ * etaProd24Inv (Function.Periodic.qParam 1 τ) := by
  rw [discriminant_eq_qParam_mul_etaProd24 τ, mul_inv, etaProd24Inv]

/-- Remainder `1/Δ(τ) - e^{-2π i τ} = ∑_{j ≥ 0} b(j + 1) q^j` for `τ : ℍ`. -/
@[expose] public noncomputable def invDeltaRem (τ : ℍ) : ℂ :=
  (_root_.ModularForm.discriminant τ)⁻¹ - Complex.exp (-2 * Real.pi * I * (τ : ℂ))

@[simp]
public lemma invDeltaRem_def (τ : ℍ) :
    invDeltaRem τ =
      (_root_.ModularForm.discriminant τ)⁻¹ - Complex.exp (-2 * Real.pi * I * (τ : ℂ)) :=
  rfl

public lemma hasSum_invDeltaRem (τ : ℍ) :
    HasSum (fun j : ℕ ↦ invDeltaCoeffTaylor (j + 1) * Function.Periodic.qParam 1 τ ^ j)
      (invDeltaRem τ) := by
  set q := Function.Periodic.qParam 1 τ
  have hq1 : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hq0 : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  have h1 := (hasSum_etaProd24Inv hq1).mul_left q⁻¹
  rw [← inv_discriminant_eq_qParam_inv_mul_etaProd24Inv τ] at h1
  have hshift := (hasSum_nat_add_iff' 1).mpr h1
  have h0 : q⁻¹ * (invDeltaCoeffTaylor 0 * q ^ 0) = Complex.exp (-2 * Real.pi * I * (τ : ℂ)) := by
    rw [invDeltaCoeffTaylor_zero, pow_zero, mul_one, mul_one]
    dsimp only [q, Function.Periodic.qParam]
    rw [Complex.ofReal_one, div_one, ← Complex.exp_neg]
    congr 1; ring
  simp only [Finset.sum_range_one, h0] at hshift
  refine hshift.congr_fun fun j ↦ ?_
  rw [pow_succ']
  field_simp [hq0]

private lemma inv_discriminant_mul_cexp_eq_tsum (n : ℕ) (τ : ℍ) :
    HasSum (fun m : ℕ ↦
      invDeltaCoeffTaylor m *
        Complex.exp (2 * Real.pi * I * ((((m : ℤ) - 1 - (n : ℤ)) : ℤ) : ℂ) * (τ : ℂ)))
      ((_root_.ModularForm.discriminant τ)⁻¹ *
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * (τ : ℂ))) := by
  set q := Function.Periodic.qParam 1 τ
  have hq1 : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have h1 := (hasSum_etaProd24Inv hq1).mul_left
    (q⁻¹ * Complex.exp (-2 * Real.pi * I * (n : ℂ) * (τ : ℂ)))
  have hlim : q⁻¹ * Complex.exp (-2 * Real.pi * I * (n : ℂ) * (τ : ℂ)) * etaProd24Inv q =
      (_root_.ModularForm.discriminant τ)⁻¹ *
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * (τ : ℂ)) := by
    rw [inv_discriminant_eq_qParam_inv_mul_etaProd24Inv τ]; ring
  rw [hlim] at h1
  refine h1.congr_fun fun m ↦ ?_
  dsimp only [q, Function.Periodic.qParam]
  rw [Complex.ofReal_one, div_one, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  have hmul :
      Complex.exp (-(2 * Real.pi * I * (τ : ℂ))) *
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * (τ : ℂ)) *
        (invDeltaCoeffTaylor m * Complex.exp ((m : ℂ) * (2 * Real.pi * I * (τ : ℂ)))) =
      invDeltaCoeffTaylor m *
        (Complex.exp (-(2 * Real.pi * I * (τ : ℂ))) *
          Complex.exp (-2 * Real.pi * I * (n : ℂ) * (τ : ℂ)) *
          Complex.exp ((m : ℂ) * (2 * Real.pi * I * (τ : ℂ)))) := by ring
  rw [hmul, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Explicit antiderivative `G_n(z)` of `Δ(z)⁻¹ e^{-2π i n z}` on the upper half-plane,
satisfying `G_n(z + 1) - G_n(z) = b(n + 1)` and `G_n'(z) = Δ(z)⁻¹ e^{-2π i n z}`. -/
public noncomputable def rademacherAntideriv (n : ℕ) (z : ℂ) : ℂ :=
  invDeltaCoeffTaylor (n + 1) * z +
    ∑' m : ℕ, if m = n + 1 then 0 else
      (invDeltaCoeffTaylor m / (2 * Real.pi * I * ((((m : ℤ) - 1 - (n : ℤ)) : ℤ) : ℂ))) *
        Complex.exp (2 * Real.pi * I * ((((m : ℤ) - 1 - (n : ℤ)) : ℤ) : ℂ) * z)

public lemma rademacherAntideriv_add_one (n : ℕ) (z : ℂ) :
    rademacherAntideriv n (z + 1) - rademacherAntideriv n z = invDeltaCoeffTaylor (n + 1) := by
  have hper : ∀ m : ℕ,
      Complex.exp (2 * Real.pi * I * ((((m : ℤ) - 1 - (n : ℤ)) : ℤ) : ℂ) * (z + 1)) =
        Complex.exp (2 * Real.pi * I * ((((m : ℤ) - 1 - (n : ℤ)) : ℤ) : ℂ) * z) := fun m ↦ by
    set k : ℤ := (m : ℤ) - 1 - (n : ℤ)
    rw [mul_add, mul_one, Complex.exp_add,
      show 2 * (Real.pi : ℂ) * I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  dsimp only [rademacherAntideriv]
  simp_rw [hper]
  ring

public lemma hasDerivAt_rademacherAntideriv (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (rademacherAntideriv n)
      ((_root_.ModularForm.discriminant ⟨z, hz⟩)⁻¹ *
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * z)) z := by
  let k : ℕ → ℤ := fun m ↦ (m : ℤ) - 1 - (n : ℤ)
  let g : ℕ → ℂ → ℂ := fun m w ↦
    if m = n + 1 then 0 else
      (invDeltaCoeffTaylor m / (2 * Real.pi * I * (k m : ℂ))) *
        Complex.exp (2 * Real.pi * I * (k m : ℂ) * w)
  let g' : ℕ → ℂ → ℂ := fun m w ↦
    if m = n + 1 then 0 else
      invDeltaCoeffTaylor m * Complex.exp (2 * Real.pi * I * (k m : ℂ) * w)
  let r : ℝ := z.im / 2
  have hr : 0 < r := half_pos hz
  let t : Set ℂ := Metric.ball z r
  let C0 : ℝ := Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (3 * z.im / 2))
  let u : ℕ → ℝ := fun m ↦
    C0 * (‖invDeltaCoeffTaylor m‖ * (Real.exp (-Real.pi * z.im)) ^ m)
  have hu : Summable u := by
    have hlt : Real.exp (-Real.pi * z.im) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    exact (summable_norm_invDeltaCoeffTaylor_mul_pow (Real.exp_nonneg _) hlt).mul_left C0
  have hball_im : ∀ w ∈ t, z.im / 2 < w.im ∧ w.im < 3 * z.im / 2 := fun w hw ↦ by
    have hdist : ‖w - z‖ < z.im / 2 := by simpa [t, Metric.mem_ball, dist_eq_norm, r] using hw
    have him := (Complex.abs_im_le_norm (w - z)).trans_lt hdist
    rw [Complex.sub_im, abs_lt] at him
    constructor <;> linarith
  have hderiv_term : ∀ m w, w ∈ t → HasDerivAt (g m) (g' m w) w := fun m w _ ↦ by
    dsimp only [g, g']
    by_cases hm : m = n + 1
    · simp [hm, hasDerivAt_const]
    · simp only [ite_eq_right hm]
      have hk : k m ≠ 0 := by dsimp only [k]; omega
      have hne : (2 * (Real.pi : ℂ) * I * (k m : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
          (Int.cast_ne_zero.mpr hk)
      have hlin : HasDerivAt (fun x : ℂ ↦ 2 * Real.pi * I * (k m : ℂ) * x)
          (2 * Real.pi * I * (k m : ℂ)) w := by
        simpa using (hasDerivAt_id w).const_mul (2 * Real.pi * I * (k m : ℂ))
      have hexp := hlin.cexp.const_mul (invDeltaCoeffTaylor m / (2 * Real.pi * I * (k m : ℂ)))
      convert hexp using 1
      have hkm0 : (k m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      field_simp [hne, hkm0]
  have hbound_term : ∀ m w, w ∈ t → ‖g' m w‖ ≤ u m := fun m w hw ↦ by
    obtain ⟨hw_lo, hw_hi⟩ := hball_im w hw
    dsimp only [g', u, C0]
    by_cases hm : m = n + 1
    · rw [ite_eq_left hm, norm_zero]
      positivity
    · rw [ite_eq_right hm, norm_mul, Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * I * (k m : ℂ) * w).re =
          -2 * Real.pi * (k m : ℝ) * w.im := by
        have : (2 * (Real.pi : ℂ) * I * (k m : ℂ) * w) =
            (((2 * Real.pi * (k m : ℝ) : ℝ) : ℂ) * I) * w := by
          push_cast; ring
        rw [this, Complex.mul_re, Complex.mul_re, Complex.mul_im]
        simp
      rw [hre, ← Real.exp_nat_mul]
      have hmul :
          Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (3 * z.im / 2)) *
            (‖invDeltaCoeffTaylor m‖ * Real.exp ((m : ℝ) * (-Real.pi * z.im))) =
          ‖invDeltaCoeffTaylor m‖ *
            Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (3 * z.im / 2) +
              (m : ℝ) * (-Real.pi * z.im)) := by
        rw [Real.exp_add]; ring
      rw [hmul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hcast : (k m : ℝ) = (m : ℝ) - ((n + 1 : ℕ) : ℝ) := by
        dsimp only [k]; push_cast; ring
      rw [hcast]
      have hm_nn : (0 : ℝ) ≤ 2 * Real.pi * (m : ℝ) := by positivity
      have hn_nn : (0 : ℝ) ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
      have h1 : -2 * Real.pi * (m : ℝ) * w.im ≤ -Real.pi * (m : ℝ) * z.im := by
        have := mul_le_mul_of_nonneg_left hw_lo.le hm_nn
        linarith
      have h2 : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * w.im ≤
          2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (3 * z.im / 2) := by
        have := mul_le_mul_of_nonneg_left hw_hi.le hn_nn
        linarith
      linarith
  have hg_summ : Summable fun m ↦ g m z := by
    refine Summable.of_norm_bounded hu fun m ↦ ?_
    have hb := hbound_term m z (Metric.mem_ball_self hr)
    dsimp only [g, g'] at hb ⊢
    by_cases hm : m = n + 1
    · rw [ite_eq_left hm, norm_zero]; positivity
    · rw [ite_eq_right hm] at hb ⊢
      have hk1 : (1 : ℝ) ≤ |(k m : ℝ)| := by
        have hk : k m ≠ 0 := by dsimp only [k]; omega
        exact_mod_cast Int.one_le_abs hk
      have hden : (1 : ℝ) ≤ ‖2 * (Real.pi : ℂ) * I * (k m : ℂ)‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
        have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        nlinarith [Real.pi_pos]
      rw [norm_mul, norm_div, div_mul_eq_mul_div]
      exact (div_le_self (by positivity) hden).trans (by simpa [norm_mul] using hb)
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball z r).isPreconnected hderiv_term hbound_term (Metric.mem_ball_self hr) hg_summ
    (Metric.mem_ball_self hr)
  have hlin_deriv : HasDerivAt (fun w : ℂ ↦ invDeltaCoeffTaylor (n + 1) * w)
      (invDeltaCoeffTaylor (n + 1)) z := by
    simpa using (hasDerivAt_id z).const_mul (invDeltaCoeffTaylor (n + 1))
  have hfull := hlin_deriv.add htsum_deriv
  have hsum_eq : invDeltaCoeffTaylor (n + 1) + ∑' m : ℕ, g' m z =
      (_root_.ModularForm.discriminant ⟨z, hz⟩)⁻¹ *
        Complex.exp (-2 * Real.pi * I * (n : ℂ) * z) := by
    have hhs := inv_discriminant_mul_cexp_eq_tsum n ⟨z, hz⟩
    rw [← hhs.tsum_eq]
    have hsplit : ∑' m : ℕ, invDeltaCoeffTaylor m *
          Complex.exp (2 * Real.pi * I * (k m : ℂ) * z) =
        invDeltaCoeffTaylor (n + 1) + ∑' m : ℕ, g' m z := by
      have hsingle : HasSum (fun m : ℕ ↦ if m = n + 1 then invDeltaCoeffTaylor (n + 1) else 0)
          (invDeltaCoeffTaylor (n + 1)) := hasSum_ite_eq (n + 1) (invDeltaCoeffTaylor (n + 1))
      have hg'_summ : Summable fun m ↦ g' m z :=
        Summable.of_norm_bounded hu fun m ↦ hbound_term m z (Metric.mem_ball_self hr)
      have hadd := hsingle.add hg'_summ.hasSum
      rw [← hadd.tsum_eq]
      congr 1; ext m
      dsimp only [g', k]
      by_cases hm : m = n + 1
      · subst hm; simp
      · simp [hm]
    exact hsplit.symm
  rwa [hsum_eq] at hfull

end TauCeti.RademacherProof
