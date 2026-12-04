/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Statistics.Clustering.Standardization

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Independence.Integration

/-!
# Normal Characterization by Independence of Sample Mean and Residual Vector

Finite-second-moment Kac–Bernstein–Kagan–Linnik–Rao characterization of univariate normal laws via
stochastic independence of the empirical sample mean `ProbabilityTheory.sampleMean` and the
centered residual vector `ProbabilityTheory.centerVec`, proved under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.hasDerivAt_charFun_of_integrable`,
  `PaperLib.ProbabilityTheory.hasDerivAt_deriv_charFun_of_memLp_two`: first and second derivatives
  of the characteristic function `MeasureTheory.charFun` of a finite real Borel measure under
  first- and second-moment integrability.
- `PaperLib.ProbabilityTheory.charFun_eq_gaussian_of_add_sub_eq`,
  `PaperLib.ProbabilityTheory.eq_gaussianReal_of_charFun_add_sub_eq`: solution of the centered
  characteristic-function functional equation
  `φ(s + u) φ(s - u) φ(s)^m = φ(s)^(m + 2) φ(u) φ(-u)` under finite second moment and
  identification of the underlying probability measure with `gaussianReal`.
- `PaperLib.ProbabilityTheory.indepFun_cramerWold_centerVec_of_centered`: shift-invariant transfer
  of independence from a shifted vector `ω ↦ (i ↦ X i ω - ν)` to `centerVec`.
- `PaperLib.ProbabilityTheory.indepFun_sampleMean_centerVec_pi_gaussianReal`,
  `PaperLib.ProbabilityTheory.indepFun_sampleMean_centerVec_of_iIndepFun_gaussianReal`:
  independence of `sampleMean` and `centerVec` for arbitrary finite-sample i.i.d. `gaussianReal`
  families (including degenerate zero variance).
- `PaperLib.ProbabilityTheory.indepFun_sampleMean_centerVec_iff_hasLaw_gaussianReal`: for `2 ≤ n`
  and i.i.d. square-integrable real random variables `X : Fin n → Ω → ℝ`, independence of
  `sampleMean` and `centerVec` holds if and only if each `X i` has law
  `gaussianReal (∫ X₀) (Var[X₀])`.
- `PaperLib.ProbabilityTheory.indepFun_sampleMean_centerVec_stdGaussian_fin_two`,
  `PaperLib.ProbabilityTheory.indepFun_sampleMean_centerVec_rademacher_fin_one`,
  `PaperLib.ProbabilityTheory.not_exists_hasLaw_gaussianReal_rademacher_fin_one`,
  `PaperLib.ProbabilityTheory.exists_fin_one_indepFun_sampleMean_centerVec_not_gaussianReal`:
  positive `n = 2` Gaussian witness and `n = 1` Rademacher sharpness counterexample.

## References

- M. Kac, *On a characterization of the normal distribution*, Amer. J. Math. 61 (1939), no. 3,
  726–728, doi:10.2307/2371328.
- S. N. Bernstein, *On a property characteristic of the normal law*, Trudy Leningrad. Polytekhn.
  Inst. 2 (1941), 21–22.
- A. M. Kagan, Yu. V. Linnik, and C. R. Rao, *Characterization Problems in Mathematical
  Statistics*, Wiley, New York, 1973, ISBN 978-0-471-45421-2.
- E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer Texts in
  Statistics, Springer, New York, 1998, doi:10.1007/b98854.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
-/

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

public section

noncomputable section

namespace PaperLib

open ProbabilityTheory

namespace ProbabilityTheory

/-! ### Characteristic-function derivatives under finite moments -/

section CharFunDeriv

private lemma hasDerivAt_cexp_I_mul (y x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cexp (I * s * y)) ((I * y) * cexp (I * x * y)) x := by
  have h1 : HasDerivAt (fun z : ℂ ↦ cexp (I * z * y)) (cexp (I * (x : ℂ) * y) * (I * y)) ↑x := by
    have hlin : HasDerivAt (fun z : ℂ ↦ I * z * y) (I * y) ↑x := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_id (x : ℂ)).const_mul I).mul_const (y : ℂ)
    exact (Complex.hasDerivAt_exp (I * (x : ℂ) * y)).comp (x : ℂ) hlin
  simpa [mul_comm] using h1.comp_ofReal

private lemma norm_cexp_I_mul_mul (x y : ℝ) : ‖cexp (I * (x : ℂ) * (y : ℂ))‖ = 1 := by
  have heq : I * (x : ℂ) * (y : ℂ) = I * ((x * y : ℝ) : ℂ) := by push_cast; ring
  rw [heq]
  exact Complex.norm_exp_I_mul_ofReal (x * y)

/-- **First derivative of `charFun` under finite first moment.** For any finite Borel measure `μ`
on `ℝ` with `Integrable id μ`, the characteristic function `charFun μ` is differentiable at every
`t : ℝ` with derivative `∫ y, (I * y) * cexp (I * t * y) ∂μ`. -/
theorem hasDerivAt_charFun_of_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable id μ) (t : ℝ) :
    HasDerivAt (charFun μ) (∫ y, (I * (y : ℂ)) * cexp (I * t * y) ∂μ) t := by
  have hchar : charFun μ = fun s : ℝ ↦ ∫ y, cexp (I * s * y) ∂μ := by
    funext s
    rw [charFun_apply_real]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    exact congrArg cexp (by ring)
  rw [hchar]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀ := t) (s := Set.univ) (bound := fun y : ℝ ↦ ‖y‖)
    (F := fun (s : ℝ) (y : ℝ) ↦ cexp (I * s * y))
    (F' := fun (s : ℝ) (y : ℝ) ↦ (I * (y : ℂ)) * cexp (I * s * y))
    Filter.univ_mem ?_ ?_ ?_ ?_ hint.norm ?_).2
  · exact Filter.Eventually.of_forall fun s ↦ Measurable.aestronglyMeasurable (by fun_prop)
  · refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_cexp_I_mul_mul]
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine Filter.Eventually.of_forall fun y s _ ↦ ?_
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, norm_cexp_I_mul_mul, mul_one]
  · exact Filter.Eventually.of_forall fun y s _ ↦ hasDerivAt_cexp_I_mul y s

/-- **Second derivative of `charFun` under finite second moment.** For any finite Borel measure `μ`
on `ℝ` with `MemLp id 2 μ`, `deriv (charFun μ)` is differentiable at every `t : ℝ` with derivative
`∫ y, -(y : ℂ) ^ 2 * cexp (I * t * y) ∂μ`. -/
theorem hasDerivAt_deriv_charFun_of_memLp_two {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hL2 : MemLp id 2 μ) (t : ℝ) :
    HasDerivAt (deriv (charFun μ)) (∫ y, -(y : ℂ) ^ 2 * cexp (I * t * y) ∂μ) t := by
  have hint1 : Integrable id μ :=
    memLp_one_iff_integrable.mp (hL2.mono_exponent (by norm_num))
  have hint2 : Integrable (fun y : ℝ ↦ y ^ 2) μ := hL2.integrable_sq
  have hderiv1 : deriv (charFun μ) = fun s : ℝ ↦ ∫ y, (I * (y : ℂ)) * cexp (I * s * y) ∂μ := by
    funext s
    exact (hasDerivAt_charFun_of_integrable hint1 s).deriv
  rw [hderiv1]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀ := t) (s := Set.univ) (bound := fun y : ℝ ↦ y ^ 2)
    (F := fun (s : ℝ) (y : ℝ) ↦ (I * (y : ℂ)) * cexp (I * s * y))
    (F' := fun (s : ℝ) (y : ℝ) ↦ -(y : ℂ) ^ 2 * cexp (I * s * y))
    Filter.univ_mem ?_ ?_ ?_ ?_ hint2 ?_).2
  · exact Filter.Eventually.of_forall fun s ↦ Measurable.aestronglyMeasurable (by fun_prop)
  · refine hint1.norm.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, norm_cexp_I_mul_mul, mul_one]
    exact le_rfl
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine Filter.Eventually.of_forall fun y s _ ↦ ?_
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_cexp_I_mul_mul, mul_one]
  · refine Filter.Eventually.of_forall fun y s _ ↦ ?_
    have hd := (hasDerivAt_cexp_I_mul y s).const_mul (I * (y : ℂ))
    convert hd using 1
    have hI2 : I * I = -1 := I_mul_I
    linear_combination -(y : ℂ) ^ 2 * cexp (I * s * y) * hI2

end CharFunDeriv

/-! ### Functional equation for centered characteristic functions -/

section FunctionalEquation

private lemma deriv_deriv_shift_mul_zero {φ : ℝ → ℂ} (h1 : Differentiable ℝ φ)
    (h2 : Differentiable ℝ (deriv φ)) (s : ℝ) :
    deriv (deriv (fun u : ℝ ↦ φ (s + u) * φ (s - u))) 0 =
      2 * (deriv (deriv φ) s * φ s - deriv φ s ^ 2) := by
  have hd1 : ∀ u : ℝ, HasDerivAt (fun u ↦ φ (s + u) * φ (s - u))
      (deriv φ (s + u) * φ (s - u) - φ (s + u) * deriv φ (s - u)) u := fun u ↦ by
    have ha := (h1 (s + u)).hasDerivAt.comp_const_add s u
    have hb := (h1 (s - u)).hasDerivAt.comp_const_sub s u
    simpa [sub_eq_add_neg, mul_neg] using ha.fun_mul hb
  have hfun : deriv (fun u : ℝ ↦ φ (s + u) * φ (s - u)) =
      fun u : ℝ ↦ deriv φ (s + u) * φ (s - u) - φ (s + u) * deriv φ (s - u) :=
    funext fun u ↦ (hd1 u).deriv
  rw [hfun]
  have ha1 := (h2 (s + 0)).hasDerivAt.comp_const_add s 0
  have hb1 := (h1 (s - 0)).hasDerivAt.comp_const_sub s 0
  have ha2 := (h1 (s + 0)).hasDerivAt.comp_const_add s 0
  have hb2 := (h2 (s - 0)).hasDerivAt.comp_const_sub s 0
  have hd2 := (ha1.fun_mul hb1).fun_sub (ha2.fun_mul hb2)
  rw [hd2.deriv]
  simp only [add_zero, sub_zero]
  ring

private lemma hasDerivAt_cexp_quad (v : ℝ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ cexp ((v : ℂ) * (x : ℂ) ^ 2 / 2))
      ((v : ℂ) * (s : ℂ) * cexp ((v : ℂ) * (s : ℂ) ^ 2 / 2)) s := by
  have h1 : HasDerivAt (fun z : ℂ ↦ cexp ((v : ℂ) * z ^ 2 / 2))
      (cexp ((v : ℂ) * (s : ℂ) ^ 2 / 2) * ((v : ℂ) * (s : ℂ))) ↑s := by
    have hq : HasDerivAt (fun z : ℂ ↦ (v : ℂ) * z ^ 2 / 2) ((v : ℂ) * (s : ℂ)) ↑s := by
      have hp : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * (s : ℂ)) ↑s := by
        simpa [pow_one] using (hasDerivAt_pow 2 (s : ℂ))
      convert (hp.const_mul (v : ℂ)).div_const (2 : ℂ) using 1
      ring
    exact (Complex.hasDerivAt_exp ((v : ℂ) * (s : ℂ) ^ 2 / 2)).comp (s : ℂ) hq
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.comp_ofReal

private lemma charFun_eq_gaussian_on_Ioo {φ : ℝ → ℂ} {v : ℝ} {m : ℕ}
    (h1 : Differentiable ℝ φ) (h2 : Differentiable ℝ (deriv φ))
    (hφ0 : φ 0 = 1) (hdφ0 : deriv φ 0 = 0) (hddφ0 : deriv (deriv φ) 0 = -(v : ℂ))
    (hfe : ∀ s u : ℝ, φ (s + u) * φ (s - u) * φ s ^ m = φ s ^ (m + 2) * φ u * φ (-u))
    {R : ℝ} (hR : 0 < R) (hnz : ∀ s ∈ Set.Ioo (-R) R, φ s ≠ 0) :
    ∀ s ∈ Set.Ioo (-R) R, φ s = cexp (-(v : ℂ) * (s : ℂ) ^ 2 / 2) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
  -- Step 1: Differentiate the functional equation twice at `u = 0` to derive the second-order ODE.
  have hode2 : ∀ s ∈ Set.Ioo (-R) R,
      deriv (deriv φ) s * φ s - deriv φ s ^ 2 = -(v : ℂ) * φ s ^ 2 := by
    intro s hs
    have hcanc : (fun u : ℝ ↦ φ (s + u) * φ (s - u)) =
        fun u : ℝ ↦ φ s ^ 2 * (φ (0 + u) * φ (0 - u)) := by
      funext u
      have hpow : φ s ^ m ≠ 0 := pow_ne_zero m (hnz s hs)
      apply mul_right_cancel₀ hpow
      calc
        φ (s + u) * φ (s - u) * φ s ^ m = φ s ^ (m + 2) * φ u * φ (-u) := hfe s u
        _ = φ s ^ 2 * (φ (0 + u) * φ (0 - u)) * φ s ^ m := by
          rw [zero_add, zero_sub, pow_add]; ring
    have hdd_eq := congrArg (fun f : ℝ → ℂ ↦ deriv (deriv f) 0) hcanc
    have hconst : deriv (deriv (fun u : ℝ ↦ φ s ^ 2 * (φ (0 + u) * φ (0 - u)))) 0 =
        φ s ^ 2 * deriv (deriv (fun u : ℝ ↦ φ (0 + u) * φ (0 - u))) 0 := by
      have hinner : deriv (fun u : ℝ ↦ φ s ^ 2 * (φ (0 + u) * φ (0 - u))) =
          fun u ↦ φ s ^ 2 * deriv (fun u ↦ φ (0 + u) * φ (0 - u)) u :=
        funext fun _ ↦ deriv_const_mul_field _
      rw [hinner, deriv_const_mul_field]
    rw [deriv_deriv_shift_mul_zero h1 h2 s, hconst,
      deriv_deriv_shift_mul_zero h1 h2 0, hφ0, hdφ0, hddφ0] at hdd_eq
    linear_combination (1 / 2 : ℂ) * hdd_eq
  -- Step 2: Show the logarithmic derivative `ψ = φ' / φ + v * s` vanishes on `(-R, R)`.
  let ψ : ℝ → ℂ := fun s ↦ deriv φ s / φ s + (v : ℂ) * (s : ℂ)
  have hψ_deriv : ∀ s ∈ Set.Ioo (-R) R, HasDerivAt ψ 0 s := by
    intro s hs
    have hq := (h2 s).hasDerivAt.fun_div (h1 s).hasDerivAt (hnz s hs)
    have hl : HasDerivAt (fun x : ℝ ↦ (v : ℂ) * (x : ℂ)) (v : ℂ) s := by
      simpa using (((hasDerivAt_id (s : ℂ)).const_mul (v : ℂ)).comp_ofReal)
    convert hq.add hl using 1
    have hnum : deriv (deriv φ) s * φ s - deriv φ s * deriv φ s = -(v : ℂ) * φ s ^ 2 := by
      simpa [sq] using hode2 s hs
    rw [hnum]
    have hne : φ s ≠ 0 := hnz s hs
    field_simp [hne]
    ring
  have hψ_eq : ∀ s ∈ Set.Ioo (-R) R, ψ s = 0 := by
    intro s hs
    have hc := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun x hx ↦ (hψ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hψ_deriv x hx).deriv) hs h0_mem
    simpa [ψ, hφ0, hdφ0] using hc
  have hode1 : ∀ s ∈ Set.Ioo (-R) R, deriv φ s = -(v : ℂ) * (s : ℂ) * φ s := by
    intro s hs
    have h0 := hψ_eq s hs
    dsimp [ψ] at h0
    have hne := hnz s hs
    have hmul : (deriv φ s / φ s + (v : ℂ) * (s : ℂ)) * φ s = 0 := by rw [h0, zero_mul]
    rw [add_mul, div_mul_cancel₀ _ hne] at hmul
    linear_combination hmul
  -- Step 3: Integrate `F(s) = φ(s) * exp(v * s ^ 2 / 2)` to obtain the Gaussian formula.
  let F : ℝ → ℂ := fun s ↦ φ s * cexp ((v : ℂ) * (s : ℂ) ^ 2 / 2)
  have hF_deriv : ∀ s ∈ Set.Ioo (-R) R, HasDerivAt F 0 s := by
    intro s hs
    have hd := (h1 s).hasDerivAt.fun_mul (hasDerivAt_cexp_quad v s)
    convert hd using 1
    rw [hode1 s hs]
    ring
  intro s hs
  have hF_const := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun x hx ↦ (hF_deriv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hF_deriv x hx).deriv) hs h0_mem
  have hF0 : F 0 = 1 := by simp [F, hφ0]
  rw [hF0] at hF_const
  dsimp [F] at hF_const
  calc
    φ s = (φ s * cexp ((v : ℂ) * (s : ℂ) ^ 2 / 2)) * cexp (-(v : ℂ) * (s : ℂ) ^ 2 / 2) := by
      rw [mul_assoc, ← Complex.exp_add]
      have hsum : (v : ℂ) * (s : ℂ) ^ 2 / 2 + -(v : ℂ) * (s : ℂ) ^ 2 / 2 = 0 := by ring
      rw [hsum, Complex.exp_zero, mul_one]
    _ = cexp (-(v : ℂ) * (s : ℂ) ^ 2 / 2) := by rw [hF_const, one_mul]

private lemma nat_lt_two_pow (k : ℕ) : (k : ℝ) < (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith

/-- **Characteristic-function functional equation for centered normal laws.** Let `μ` be a Borel
probability measure on `ℝ` with `MemLp id 2 μ` and `∫ y, y ∂μ = 0`. If for some `m : ℕ`,
`charFun μ (s + u) * charFun μ (s - u) * (charFun μ s) ^ m =
  (charFun μ s) ^ (m + 2) * charFun μ u * charFun μ (-u)` holds for all `s u : ℝ`, then
`charFun μ s = cexp (-((∫ y, y ^ 2 ∂μ : ℝ) : ℂ) * (s : ℂ) ^ 2 / 2)` for every `s : ℝ`. -/
theorem charFun_eq_gaussian_of_add_sub_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) (hmean : ∫ y, y ∂μ = 0) {m : ℕ}
    (hfe : ∀ s u : ℝ, charFun μ (s + u) * charFun μ (s - u) * charFun μ s ^ m =
      charFun μ s ^ (m + 2) * charFun μ u * charFun μ (-u)) (s : ℝ) :
    charFun μ s = cexp (-((∫ y, y ^ 2 ∂μ : ℝ) : ℂ) * (s : ℂ) ^ 2 / 2) := by
  let φ : ℝ → ℂ := charFun μ
  let v : ℝ := ∫ y, y ^ 2 ∂μ
  -- Step 1: Establish `C²` regularity and initial values `φ 0`, `deriv φ 0`, `deriv (deriv φ) 0`.
  have hint1 : Integrable id μ :=
    memLp_one_iff_integrable.mp (hL2.mono_exponent (by norm_num))
  have h1 : Differentiable ℝ φ :=
    fun t ↦ (hasDerivAt_charFun_of_integrable hint1 t).differentiableAt
  have h2 : Differentiable ℝ (deriv φ) :=
    fun t ↦ (hasDerivAt_deriv_charFun_of_memLp_two hL2 t).differentiableAt
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hdφ0 : deriv φ 0 = 0 := by
    change deriv (charFun μ) 0 = 0
    rw [(hasDerivAt_charFun_of_integrable hint1 0).deriv]
    simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, integral_const_mul]
    rw [integral_complex_ofReal, hmean, ofReal_zero, mul_zero]
  have hddφ0 : deriv (deriv φ) 0 = -(v : ℂ) := by
    change deriv (deriv (charFun μ)) 0 = -(v : ℂ)
    rw [(hasDerivAt_deriv_charFun_of_memLp_two hL2 0).deriv]
    simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, integral_neg]
    congr 1
    norm_cast
  -- Step 2: Choose a zero-free neighborhood `(-R₀, R₀)` and extend dyadically.
  have hcont0 : ContinuousAt φ 0 := h1.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hcont0 (1 / 2) (by norm_num)
  have hnz0 : ∀ x ∈ Set.Ioo (-R₀) R₀, φ x ≠ 0 := by
    intro x hx h0
    have hdist : dist x 0 < R₀ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact hx
    have hlt := hR₀ hdist
    rw [h0, hφ0, dist_zero_left, norm_one] at hlt
    linarith
  have hind_k : ∀ k : ℕ, ∀ x ∈ Set.Ioo (-((2 : ℝ) ^ k * R₀)) ((2 : ℝ) ^ k * R₀),
      φ x = cexp (-(v : ℂ) * (x : ℂ) ^ 2 / 2) := by
    intro k
    induction k with
    | zero =>
      simpa using charFun_eq_gaussian_on_Ioo h1 h2 hφ0 hdφ0 hddφ0 hfe hR₀_pos hnz0
    | succ k ih =>
      let r : ℝ := (2 : ℝ) ^ k * R₀
      have hr_pos : 0 < r := mul_pos (by positivity) hR₀_pos
      have h2r : (2 : ℝ) ^ (k + 1) * R₀ = 2 * r := by
        dsimp [r]; rw [pow_succ]; ring
      rw [h2r]
      refine charFun_eq_gaussian_on_Ioo h1 h2 hφ0 hdφ0 hddφ0 hfe (by linarith) ?_
      intro t ht hφt
      have ht1 : t / 2 ∈ Set.Ioo (-r) r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht2 : -(t / 2) ∈ Set.Ioo (-r) r := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hnz_half1 : φ (t / 2) ≠ 0 := by
        rw [ih (t / 2) ht1]; exact Complex.exp_ne_zero _
      have hnz_half2 : φ (-(t / 2)) ≠ 0 := by
        rw [ih (-(t / 2)) ht2]; exact Complex.exp_ne_zero _
      have heq : φ (t / 2 + t / 2) * φ (t / 2 - t / 2) * φ (t / 2) ^ m =
          φ (t / 2) ^ (m + 2) * φ (t / 2) * φ (-(t / 2)) := hfe (t / 2) (t / 2)
      have hadd : t / 2 + t / 2 = t := add_halves t
      have hsub : t / 2 - t / 2 = 0 := sub_self (t / 2)
      rw [hadd, hsub, hφt, zero_mul, zero_mul] at heq
      have hrhs_ne : φ (t / 2) ^ (m + 2) * φ (t / 2) * φ (-(t / 2)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ hnz_half1) hnz_half1) hnz_half2
      exact hrhs_ne heq.symm
  -- Step 3: Cover any `s : ℝ` by `(-2 ^ k * R₀, 2 ^ k * R₀)`.
  obtain ⟨k, hk⟩ := exists_nat_gt (|s| / R₀)
  have hk_pow : |s| < (2 : ℝ) ^ k * R₀ := by
    have hlt : |s| / R₀ < (2 : ℝ) ^ k := hk.trans (nat_lt_two_pow k)
    exact (div_lt_iff₀ hR₀_pos).mp hlt
  exact hind_k k s (abs_lt.mp hk_pow)

/-- **Measure-equality corollary of
`PaperLib.ProbabilityTheory.charFun_eq_gaussian_of_add_sub_eq`.** Under the hypotheses of
`charFun_eq_gaussian_of_add_sub_eq`, `μ` equals the centered normal measure
`gaussianReal 0 ⟨∫ y, y ^ 2 ∂μ, _⟩`. -/
theorem eq_gaussianReal_of_charFun_add_sub_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) (hmean : ∫ y, y ∂μ = 0) {m : ℕ}
    (hfe : ∀ s u : ℝ, charFun μ (s + u) * charFun μ (s - u) * charFun μ s ^ m =
      charFun μ s ^ (m + 2) * charFun μ u * charFun μ (-u)) :
    μ = gaussianReal 0 ⟨∫ y, y ^ 2 ∂μ, integral_nonneg fun y ↦ sq_nonneg y⟩ := by
  let v : ℝ≥0 := NNReal.mk (∫ y, y ^ 2 ∂μ) (integral_nonneg fun y ↦ sq_nonneg y)
  let instG : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal 0 v
  change μ = gaussianReal 0 v
  apply Measure.ext_of_charFun
  funext s
  rw [charFun_eq_gaussian_of_add_sub_eq hL2 hmean hfe s, charFun_gaussianReal]
  congr 1
  simp only [ofReal_zero, mul_zero, zero_mul, zero_sub, v, NNReal.coe_mk]
  ring

end FunctionalEquation

/-! ### Centering independence helpers and Gaussian product independence -/

section CenterVecIndepHelpers

private lemma measurable_sampleMean_pi {ι : Type*} [Fintype ι] :
    Measurable (sampleMean : (ι → ℝ) → ℝ) := by
  rw [sampleMean_def]; fun_prop

private lemma measurable_centerVec_pi {ι : Type*} [Fintype ι] :
    Measurable (centerVec : (ι → ℝ) → (ι → ℝ)) := by
  have hm := measurable_sampleMean_pi (ι := ι)
  refine Measurable.of_eval fun i ↦ ?_
  have heq : (fun x : ι → ℝ ↦ centerVec x i) = fun x ↦ x i - sampleMean x :=
    funext fun x ↦ centerVec_apply x i
  rw [heq]
  exact (measurable_pi_apply i).sub hm

/-- **Shift-invariant residual independence (`centerVec` Cramér–Wold transfer).** Because
`centerVec` is invariant under constant shifts `x ↦ (i ↦ x i - ν)`, independence of `T` from the
shifted random vector `ω ↦ (i ↦ X i ω - ν)` implies independence of `T` from
`ω ↦ centerVec (fun i ↦ X i ω)`. -/
theorem indepFun_cramerWold_centerVec_of_centered
    {Ω ι β : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace β]
    {P : Measure Ω} {T : Ω → β} {X : ι → Ω → ℝ} {ν : ℝ}
    (h : IndepFun T (fun ω i ↦ X i ω - ν) P) :
    IndepFun T (fun ω ↦ centerVec (fun i ↦ X i ω)) P := by
  have hcomp : IndepFun (id ∘ T) (centerVec ∘ fun (ω : Ω) (i : ι) ↦ X i ω - ν) P :=
    h.comp measurable_id (measurable_centerVec_pi (ι := ι))
  have heq : (centerVec ∘ fun (ω : Ω) (i : ι) ↦ X i ω - ν) =
      fun ω ↦ centerVec (fun i ↦ X i ω) := by
    funext ω
    simpa [sub_eq_add_neg] using centerVec_add_const (fun i ↦ X i ω) (-ν)
  rw [Function.id_comp, heq] at hcomp
  exact hcomp

private lemma integral_cexp_linear_pi_gaussianReal {ι : Type*} [Fintype ι]
    (m : ℝ) (v : ℝ≥0) (c : ι → ℝ) :
    ∫ x : ι → ℝ, cexp (↑(∑ j, c j * x j) * I) ∂(Measure.pi fun _ : ι ↦ gaussianReal m v) =
      cexp (∑ j : ι, ((c j : ℂ) * (m : ℂ) * I - (v : ℂ) * (c j : ℂ) ^ 2 / 2)) := by
  let instG : IsProbabilityMeasure (gaussianReal m v) := instIsProbabilityMeasureGaussianReal m v
  have hexp (x : ι → ℝ) :
      cexp (↑(∑ j, c j * x j) * I) = ∏ j : ι, cexp (↑(c j * x j) * I) := by
    rw [ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hexp]
  rw [integral_fintype_prod_eq_prod (f := fun (j : ι) (y : ℝ) ↦ cexp (↑(c j * y) * I))]
  have hfac (j : ι) : (∫ y : ℝ, cexp (↑(c j * y) * I) ∂gaussianReal m v) =
      cexp ((c j : ℂ) * (m : ℂ) * I - (v : ℂ) * (c j : ℂ) ^ 2 / 2) := by
    rw [← charFun_gaussianReal (μ := m) (v := v) (c j), charFun_apply_real]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    exact congrArg cexp (by push_cast; ring)
  simp_rw [hfac, ← Complex.exp_sum]

private lemma linear_comb_sampleMean_centerVec {ι : Type*} [Fintype ι]
    (s : ℝ) (u x : ι → ℝ) :
    sampleMean x * s + ∑ j : ι, centerVec x j * u j =
      ∑ j : ι, (s / (Fintype.card ι : ℝ) + centerVec u j) * x j := by
  simp only [centerVec_apply, sampleMean_apply, sub_mul, Finset.sum_sub_distrib, add_mul,
    Finset.sum_add_distrib]
  have h1 : (∑ i : ι, x i) / (Fintype.card ι : ℝ) * s =
      ∑ j : ι, s / (Fintype.card ι : ℝ) * x j := by
    rw [← Finset.mul_sum]; ring
  have h2 : ∑ j : ι, (∑ i : ι, x i) / (Fintype.card ι : ℝ) * u j =
      ∑ j : ι, (∑ i : ι, u i) / (Fintype.card ι : ℝ) * x j := by
    calc
      ∑ j : ι, (∑ i : ι, x i) / (Fintype.card ι : ℝ) * u j
          = ((∑ i : ι, x i) / (Fintype.card ι : ℝ)) * ∑ j : ι, u j :=
        (Finset.mul_sum _ _ _).symm
      _ = ((∑ i : ι, u i) / (Fintype.card ι : ℝ)) * ∑ j : ι, x j := by ring
      _ = ∑ j : ι, (∑ i : ι, u i) / (Fintype.card ι : ℝ) * x j := Finset.mul_sum _ _ _
  have h3 : ∑ j : ι, x j * u j = ∑ j : ι, u j * x j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) (u j)
  rw [h1, h2, h3]

/-- **Product-measure normal independence of `sampleMean` and `centerVec`.** Under any finite
product measure of `gaussianReal m v` (including `v = 0` and empty or singleton index types),
`sampleMean` and `centerVec` are stochastically independent. -/
theorem indepFun_sampleMean_centerVec_pi_gaussianReal {ι : Type*} [Fintype ι]
    (m : ℝ) (v : ℝ≥0) :
    IndepFun (sampleMean : (ι → ℝ) → ℝ) (centerVec : (ι → ℝ) → (ι → ℝ))
      (Measure.pi fun _ : ι ↦ gaussianReal m v) := by
  let instG : IsProbabilityMeasure (gaussianReal m v) := instIsProbabilityMeasureGaussianReal m v
  let μPi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal m v
  have hm_mean : Measurable (sampleMean : (ι → ℝ) → ℝ) := measurable_sampleMean_pi
  have hm_cvec : Measurable (centerVec : (ι → ℝ) → (ι → ℝ)) := measurable_centerVec_pi
  have hm_to : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hm_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) := by fun_prop
  -- Step 1: Embed `centerVec` in `EuclideanSpace ℝ ι` and reduce to characteristic functions.
  let g : (ι → ℝ) → EuclideanSpace ℝ ι := fun x ↦ WithLp.toLp 2 (centerVec x)
  have hm_g : Measurable g := hm_to.comp hm_cvec
  have hind_lp : IndepFun (sampleMean : (ι → ℝ) → ℝ) g μPi := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hm_mean.aemeasurable hm_g.aemeasurable]
    let _instMean : IsProbabilityMeasure (μPi.map sampleMean) :=
      (Measure.isProbabilityMeasure_map_iff hm_mean.aemeasurable).mpr inferInstance
    let _instGMap : IsProbabilityMeasure (μPi.map g) :=
      (Measure.isProbabilityMeasure_map_iff hm_g.aemeasurable).mpr inferInstance
    let _instJoint : IsProbabilityMeasure (μPi.map fun x ↦ (sampleMean x, g x)) :=
      (Measure.isProbabilityMeasure_map_iff (hm_mean.prodMk hm_g).aemeasurable).mpr inferInstance
    rw [← charFun_eq_prod_iff]
    intro t
    let s : ℝ := (WithLp.ofLp t).1
    let u : EuclideanSpace ℝ ι := (WithLp.ofLp t).2
    have hto_pair : Measurable
        (WithLp.toLp 2 : ℝ × EuclideanSpace ℝ ι → WithLp 2 (ℝ × EuclideanSpace ℝ ι)) := by
      fun_prop
    -- Step 2: Evaluate the joint and marginal characteristic functions via the Gaussian formula.
    have hlhs : charFun ((μPi.map fun x ↦ (sampleMean x, g x)).map (WithLp.toLp 2)) t =
        cexp (∑ j : ι, (((s / (Fintype.card ι : ℝ) + centerVec u.ofLp j : ℝ) : ℂ) * (m : ℂ) * I -
          (v : ℂ) * ((s / (Fintype.card ι : ℝ) + centerVec u.ofLp j : ℝ) : ℂ) ^ 2 / 2)) := by
      rw [Measure.map_map hto_pair (hm_mean.prodMk hm_g), charFun_apply,
        integral_map (hto_pair.comp (hm_mean.prodMk hm_g)).aemeasurable (by fun_prop)]
      have hinn (x : ι → ℝ) :
          ⟪WithLp.toLp 2 (sampleMean x, g x), t⟫ =
            ∑ j : ι, (s / (Fintype.card ι : ℝ) + centerVec u.ofLp j) * x j := by
        have h1 : ⟪WithLp.toLp 2 (sampleMean x, g x), t⟫ =
            sampleMean x * s + ∑ j : ι, centerVec x j * u.ofLp j := by
          simp [WithLp.prod_inner_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            RCLike.inner_apply, g, s, u, mul_comm]
        rw [h1]
        exact linear_comb_sampleMean_centerVec s u.ofLp x
      simp_rw [Function.comp_apply, hinn]
      exact integral_cexp_linear_pi_gaussianReal m v _
    have hrhs1 : charFun (μPi.map sampleMean) s =
        cexp (∑ j : ι, (((s / (Fintype.card ι : ℝ) : ℝ) : ℂ) * (m : ℂ) * I -
          (v : ℂ) * ((s / (Fintype.card ι : ℝ) : ℝ) : ℂ) ^ 2 / 2)) := by
      rw [charFun_apply, integral_map hm_mean.aemeasurable (by fun_prop)]
      have hinn (x : ι → ℝ) : ⟪sampleMean x, s⟫ =
          ∑ j : ι, (s / (Fintype.card ι : ℝ)) * x j := by
        have h := linear_comb_sampleMean_centerVec s (fun _ : ι ↦ (0 : ℝ)) x
        simp only [centerVec_const, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
        simpa [RCLike.inner_apply, mul_comm] using h
      simp_rw [hinn]
      exact integral_cexp_linear_pi_gaussianReal m v _
    have hrhs2 : charFun (μPi.map g) u =
        cexp (∑ j : ι, (((centerVec u.ofLp j : ℝ) : ℂ) * (m : ℂ) * I -
          (v : ℂ) * ((centerVec u.ofLp j : ℝ) : ℂ) ^ 2 / 2)) := by
      rw [charFun_apply, integral_map hm_g.aemeasurable (by fun_prop)]
      have hinn (x : ι → ℝ) : ⟪g x, u⟫ = ∑ j : ι, centerVec u.ofLp j * x j := by
        have h := linear_comb_sampleMean_centerVec 0 u.ofLp x
        simp only [mul_zero, zero_div, zero_add] at h
        have hdot : ⟪g x, u⟫ = ∑ j : ι, centerVec x j * u.ofLp j := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, g, mul_comm]
        rw [hdot, h]
      simp_rw [hinn]
      exact integral_cexp_linear_pi_gaussianReal m v _
    -- Step 3: Cancel the cross term using `∑ j, centerVec u.ofLp j = 0`.
    rw [hlhs, hrhs1, hrhs2, ← Complex.exp_add]
    congr 1
    have hsum0 : (∑ j : ι, (centerVec u.ofLp j : ℂ)) = 0 := by
      exact_mod_cast sum_centerVec u.ofLp
    push_cast
    calc
      ∑ j : ι, (((s : ℂ) / (Fintype.card ι : ℂ) + (centerVec u.ofLp j : ℂ)) * (m : ℂ) * I -
          (v : ℂ) * ((s : ℂ) / (Fintype.card ι : ℂ) + (centerVec u.ofLp j : ℂ)) ^ 2 / 2)
          = (∑ j : ι, ((s : ℂ) / (Fintype.card ι : ℂ) * (m : ℂ) * I -
              (v : ℂ) * ((s : ℂ) / (Fintype.card ι : ℂ)) ^ 2 / 2)) +
            (∑ j : ι, ((centerVec u.ofLp j : ℂ) * (m : ℂ) * I -
              (v : ℂ) * (centerVec u.ofLp j : ℂ) ^ 2 / 2)) -
            (v : ℂ) * ((s : ℂ) / (Fintype.card ι : ℂ)) * (∑ j : ι, (centerVec u.ofLp j : ℂ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = _ := by rw [hsum0, mul_zero, sub_zero]
  have hcomp : IndepFun (id ∘ sampleMean) (WithLp.ofLp ∘ g) μPi :=
    hind_lp.comp measurable_id hm_of
  exact hcomp

/-- **Random-variable normal independence of `sampleMean` and `centerVec`.** For any finite family
of mutually independent `gaussianReal m v` random variables `X : ι → Ω → ℝ` on a probability space
(including degenerate `v = 0`), `sampleMean (X · ω)` and `centerVec (X · ω)` are independent. -/
theorem indepFun_sampleMean_centerVec_of_iIndepFun_gaussianReal
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal m v) P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ centerVec (fun i ↦ X i ω)) P := by
  let instG : IsProbabilityMeasure (gaussianReal m v) := instIsProbabilityMeasureGaussianReal m v
  let μPi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal m v
  have hvec : HasLaw (fun ω i ↦ X i ω) μPi P := hind.hasLaw_pi hX
  have hf : HasLaw (sampleMean : (ι → ℝ) → ℝ) (μPi.map sampleMean) μPi :=
    hasLaw_map measurable_sampleMean_pi.aemeasurable
  have hg : HasLaw (centerVec : (ι → ℝ) → (ι → ℝ)) (μPi.map centerVec) μPi :=
    hasLaw_map measurable_centerVec_pi.aemeasurable
  have hfg : HasLaw (fun x : ι → ℝ ↦ (sampleMean x, centerVec x))
      ((μPi.map sampleMean).prod (μPi.map centerVec)) μPi :=
    (indepFun_iff_hasLaw_prodMk_prod hf hg).mp (indepFun_sampleMean_centerVec_pi_gaussianReal m v)
  exact (indepFun_iff_hasLaw_prodMk_prod (hf.fun_comp hvec) (hg.fun_comp hvec)).mpr
    (hfg.fun_comp hvec)

end CenterVecIndepHelpers

/-! ### Kac–Bernstein–Kagan–Linnik–Rao Gaussian characterization -/

section MainCharacterization

private lemma integral_cexp_sum_centered_eq_prod_charFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {i₀ : Fin n}
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (m : ℝ) (c : Fin n → ℝ) :
    ∫ ω, cexp (↑(∑ i : Fin n, c i * (X i ω - m)) * I) ∂P =
      ∏ i : Fin n, charFun (P.map (fun ω ↦ X i₀ ω - m)) (c i) := by
  have hexp (ω : Ω) :
      cexp (↑(∑ i : Fin n, c i * (X i ω - m)) * I) =
        ∏ i : Fin n, cexp (↑(c i * (X i ω - m)) * I) := by
    rw [ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hexp]
  have hf_meas : ∀ i : Fin n,
      AEStronglyMeasurable (fun x : ℝ ↦ cexp (↑(c i * (x - m)) * I)) (P.map (X i)) :=
    fun i ↦ Measurable.aestronglyMeasurable (by fun_prop)
  rw [hind.integral_fun_prod_comp (fun i ↦ (hident i).aemeasurable_fst) hf_meas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hid_sub : IdentDistrib (fun ω ↦ X i ω - m) (fun ω ↦ X i₀ ω - m) P P :=
    (hident i).comp (measurable_id.sub_const m)
  rw [charFun_apply_real, ← hid_sub.map_eq, integral_map hid_sub.aemeasurable_fst (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact congrArg cexp (by push_cast; ring)

private lemma sum_ite_two_fin {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    (a b : ℝ) (Y : Fin n → ℝ) :
    ∑ j : Fin n, (if j = i₀ then a else if j = i₁ then b else 0) * Y j =
      a * Y i₀ + b * Y i₁ := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
      (if x = i₀ then a else if x = i₁ then b else 0) * Y x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx1 : x ≠ i₁ := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [hx0, hx1]
  rw [hrest, add_zero]
  simp [hne.symm]

private lemma prod_ite_two_fin {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    (f : ℝ → ℂ) (a b c : ℝ) :
    ∏ j : Fin n, f (if j = i₀ then a else if j = i₁ then b else c) =
      f a * f b * f c ^ (n - 2) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
  have hrest : ∏ x ∈ (Finset.univ.erase i₀).erase i₁,
      f (if x = i₀ then a else if x = i₁ then b else c) = f c ^ (n - 2) := by
    have hcongr : ∏ x ∈ (Finset.univ.erase i₀).erase i₁,
        f (if x = i₀ then a else if x = i₁ then b else c) =
        ∏ _x ∈ (Finset.univ.erase i₀).erase i₁, f c := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx1 : x ≠ i₁ := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx0, hx1]
    rw [hcongr, Finset.prod_const]
    have hcard : ((Finset.univ : Finset (Fin n)).erase i₀ |>.erase i₁).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      omega
    rw [hcard]
  simp [hrest, hne.symm, mul_assoc]

/-- **Normal characterization by independence of `sampleMean` and `centerVec`**
(Kac 1939; Bernstein 1941; Kagan, Linnik & Rao 1973). Let `2 ≤ n` and let `X : Fin n → Ω → ℝ` be
mutually independent, identically distributed, square-integrable real random variables on a
probability space `(Ω, P)`. Then the empirical sample mean `ω ↦ sampleMean (fun i ↦ X i ω)` and
the centered residual vector `ω ↦ centerVec (fun i ↦ X i ω)` are stochastically independent if and
only if every `X i` has normal law `gaussianReal (∫ X₀ ∂P) ⟨Var[X₀; P], _⟩`. -/
theorem indepFun_sampleMean_centerVec_iff_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, by omega⟩) P P)
    (hL2 : MemLp (X ⟨0, by omega⟩) 2 P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ centerVec (fun i ↦ X i ω)) P ↔
      ∀ i, HasLaw (X i)
        (gaussianReal (∫ ω, X ⟨0, by omega⟩ ω ∂P)
          ⟨Var[X ⟨0, by omega⟩; P], variance_nonneg _ _⟩) P := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num [i₀, i₁])
  let m : ℝ := ∫ ω, X i₀ ω ∂P
  let v : ℝ≥0 := ⟨Var[X i₀; P], variance_nonneg _ _⟩
  constructor
  · intro hSC
    -- Step 1: Center `X i₀` at `m` and verify zero mean and second-moment integrability of `μY`.
    let Y0 : Ω → ℝ := fun ω ↦ X i₀ ω - m
    have hY0_aem : AEMeasurable Y0 P :=
      (hident i₀).aemeasurable_fst.sub_const m
    let μY : Measure ℝ := P.map Y0
    let instY : IsProbabilityMeasure μY :=
      (Measure.isProbabilityMeasure_map_iff hY0_aem).mpr inferInstance
    have hL2_Y0 : MemLp Y0 2 P := hL2.sub (memLp_const m)
    have hL2_μY : MemLp id 2 μY :=
      (memLp_map_measure_iff aestronglyMeasurable_id hY0_aem).mpr hL2_Y0
    have hint_X0 : Integrable (X i₀) P :=
      memLp_one_iff_integrable.mp (hL2.mono_exponent (by norm_num))
    have hmean_μY : ∫ y, y ∂μY = 0 := by
      change ∫ y, (fun z : ℝ ↦ z) y ∂(P.map Y0) = 0
      rw [integral_map hY0_aem (by fun_prop), integral_sub hint_X0 (integrable_const m)]
      simp [m]
    have hvar_μY : ∫ y, y ^ 2 ∂μY = Var[X i₀; P] := by
      rw [integral_map hY0_aem (by fun_prop), variance_eq_integral (hident i₀).aemeasurable_fst]
    -- Step 2: Transfer independence of `(sampleMean, centerVec)` to `S = ∑ (Xᵢ - m)` and
    -- `D = (X₀ - m) - (X₁ - m)`.
    let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, (X i ω - m)
    let D : Ω → ℝ := fun ω ↦ (X i₀ ω - m) - (X i₁ ω - m)
    have hS_aem : AEMeasurable S P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hident i).aemeasurable_fst.sub_const m
    have hD_aem : AEMeasurable D P :=
      ((hident i₀).aemeasurable_fst.sub_const m).sub ((hident i₁).aemeasurable_fst.sub_const m)
    have hind_SD : IndepFun S D P := by
      have hmS : Measurable (fun r : ℝ ↦ (n : ℝ) * (r - m)) := by fun_prop
      have hmD : Measurable (fun c : Fin n → ℝ ↦ c i₀ - c i₁) :=
        (measurable_pi_apply i₀).sub (measurable_pi_apply i₁)
      have hcomp : IndepFun ((fun r ↦ (n : ℝ) * (r - m)) ∘ fun ω ↦ sampleMean (fun i ↦ X i ω))
          ((fun c : Fin n → ℝ ↦ c i₀ - c i₁) ∘ fun ω ↦ centerVec (fun i ↦ X i ω)) P :=
        hSC.comp hmS hmD
      have heqS : ((fun r ↦ (n : ℝ) * (r - m)) ∘ fun ω ↦ sampleMean (fun i ↦ X i ω)) = S := by
        funext ω
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Function.comp_apply, sampleMean_apply, Fintype.card_fin, S,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hn0]
      have heqD : ((fun c : Fin n → ℝ ↦ c i₀ - c i₁) ∘ fun ω ↦ centerVec (fun i ↦ X i ω)) = D := by
        funext ω
        simp only [Function.comp_apply, centerVec_apply, D]
        ring
      rw [heqS, heqD] at hcomp
      exact hcomp
    -- Step 3: Evaluate `E[exp(i (s S + u D))]` in two ways to obtain the functional equation.
    have hfe : ∀ s u : ℝ,
        charFun μY (s + u) * charFun μY (s - u) * charFun μY s ^ (n - 2) =
          charFun μY s ^ ((n - 2) + 2) * charFun μY u * charFun μY (-u) := by
      intro s u
      let c_comb : Fin n → ℝ := fun j ↦ if j = i₀ then s + u else if j = i₁ then s - u else s
      let c_S : Fin n → ℝ := fun _ ↦ s
      let c_D : Fin n → ℝ := fun j ↦ if j = i₀ then u else if j = i₁ then -u else 0
      have hlin (ω : Ω) :
          ∑ j : Fin n, c_comb j * (X j ω - m) = s * S ω + u * D ω := by
        have hsplit (j : Fin n) :
            c_comb j * (X j ω - m) = s * (X j ω - m) + c_D j * (X j ω - m) := by
          dsimp [c_comb, c_D]
          split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        dsimp [c_D]
        rw [sum_ite_two_fin hi01 u (-u) (fun j ↦ X j ω - m)]
        dsimp [D]
        ring
      have hway2 : ∫ ω, cexp (↑(s * S ω + u * D ω) * I) ∂P =
          charFun μY (s + u) * charFun μY (s - u) * charFun μY s ^ (n - 2) := by
        simp_rw [← hlin]
        rw [integral_cexp_sum_centered_eq_prod_charFun hind hident m c_comb]
        change (∏ i : Fin n, charFun μY (c_comb i)) = _
        exact prod_ite_two_fin hi01 (charFun μY) (s + u) (s - u) s
      have hway1 : ∫ ω, cexp (↑(s * S ω + u * D ω) * I) ∂P =
          charFun μY s ^ ((n - 2) + 2) * charFun μY u * charFun μY (-u) := by
        have hmul (ω : Ω) : cexp (↑(s * S ω + u * D ω) * I) =
            cexp (↑(s * S ω) * I) * cexp (↑(u * D ω) * I) := by
          rw [ofReal_add, add_mul, Complex.exp_add]
        simp_rw [hmul]
        rw [hind_SD.integral_fun_comp_mul_comp hS_aem hD_aem
          (by fun_prop : Measurable fun x : ℝ ↦ cexp (↑(s * x) * I)).aestronglyMeasurable
          (by fun_prop : Measurable fun x : ℝ ↦ cexp (↑(u * x) * I)).aestronglyMeasurable]
        have hfS : ∫ ω, cexp (↑(s * S ω) * I) ∂P = charFun μY s ^ ((n - 2) + 2) := by
          have heqS' (ω : Ω) : s * S ω = ∑ j : Fin n, c_S j * (X j ω - m) := by
            dsimp [S, c_S]
            rw [Finset.mul_sum]
          simp_rw [heqS']
          rw [integral_cexp_sum_centered_eq_prod_charFun hind hident m c_S]
          change (∏ i : Fin n, charFun μY (c_S i)) = _
          have hn2 : (n - 2) + 2 = n := by omega
          simp [c_S, hn2]
        have hfD : ∫ ω, cexp (↑(u * D ω) * I) ∂P = charFun μY u * charFun μY (-u) := by
          have heqD' (ω : Ω) : u * D ω = ∑ j : Fin n, c_D j * (X j ω - m) := by
            dsimp [c_D]
            rw [sum_ite_two_fin hi01 u (-u) (fun j ↦ X j ω - m)]
            dsimp [D]
            ring
          simp_rw [heqD']
          rw [integral_cexp_sum_centered_eq_prod_charFun hind hident m c_D]
          change (∏ i : Fin n, charFun μY (c_D i)) = _
          rw [prod_ite_two_fin hi01 (charFun μY) u (-u) 0, charFun_zero]
          simp
        rw [hfS, hfD, mul_assoc]
      exact hway2.symm.trans hway1
    -- Step 4: Identify `μY = gaussianReal 0 v`, shift by `m`, and transfer via `IdentDistrib`.
    have hμY_eq := eq_gaussianReal_of_charFun_add_sub_eq hL2_μY hmean_μY hfe
    have hv_eq : (⟨∫ y, y ^ 2 ∂μY, integral_nonneg fun y ↦ sq_nonneg y⟩ : ℝ≥0) = v := by
      ext; exact hvar_μY
    rw [hv_eq] at hμY_eq
    have hLawY0 : HasLaw Y0 (gaussianReal 0 v) P := ⟨hY0_aem, hμY_eq⟩
    have hLawX0 : HasLaw (X i₀) (gaussianReal m v) P := by
      have hshift := gaussianReal_add_const hLawY0 m
      simpa [Y0, zero_add] using hshift
    intro i
    exact (hident i).symm.hasLaw hLawX0
  · intro hLaw
    exact indepFun_sampleMean_centerVec_of_iIndepFun_gaussianReal hind hLaw

end MainCharacterization

/-! ### Positive `n = 2` witness and `n = 1` sharpness counterexample -/

section Witnesses

/-- **Positive witness at `n = 2`.** Under the product of two standard normal laws `N(0, 1)` on
`Fin 2 → ℝ`, `sampleMean` and `centerVec` are stochastically independent while each coordinate has
law `gaussianReal 0 1`. -/
theorem indepFun_sampleMean_centerVec_stdGaussian_fin_two :
    IndepFun (sampleMean : (Fin 2 → ℝ) → ℝ) (centerVec : (Fin 2 → ℝ) → (Fin 2 → ℝ))
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1) ∧
      ∀ i : Fin 2, HasLaw (fun ω : Fin 2 → ℝ ↦ ω i) (gaussianReal (0 : ℝ) 1)
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1) := by
  let instG : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal 0 1
  exact ⟨indepFun_sampleMean_centerVec_pi_gaussianReal 0 1,
    fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1) i).hasLaw⟩

/-- **Degenerate independence at `n = 1` for Rademacher variables.** Under the `Fin 1` product of
the symmetric Rademacher measure `Ber(1, -1, 1/2)`, `sampleMean` and `centerVec` are independent
because `centerVec` vanishes identically on `Fin 1 → ℝ`. -/
theorem indepFun_sampleMean_centerVec_rademacher_fin_one :
    IndepFun (sampleMean : (Fin 1 → ℝ) → ℝ) (centerVec : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (Measure.pi fun _ : Fin 1 ↦ bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩) := by
  have hzero : (centerVec : (Fin 1 → ℝ) → (Fin 1 → ℝ)) = fun _ ↦ 0 := by
    funext x i
    fin_cases i
    simp [centerVec_apply, sampleMean_apply]
  rw [hzero]
  exact indepFun_const_right sampleMean 0

/-- **Non-normality of the `n = 1` Rademacher coordinate.** Under the `Fin 1` product of
`Ber(1, -1, 1/2)`, the coordinate `ω ↦ ω 0` does not have law `gaussianReal m v` for any `m : ℝ`
and `v : ℝ≥0`. -/
theorem not_exists_hasLaw_gaussianReal_rademacher_fin_one :
    ¬ ∃ (m : ℝ) (v : ℝ≥0), HasLaw (fun ω : Fin 1 → ℝ ↦ ω 0) (gaussianReal m v)
      (Measure.pi fun _ : Fin 1 ↦ bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩) := by
  rintro ⟨m, v, hLaw⟩
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have heval : HasLaw (fun ω : Fin 1 → ℝ ↦ ω 0) (bernoulliMeasure (1 : ℝ) (-1) p)
      (Measure.pi fun _ : Fin 1 ↦ bernoulliMeasure (1 : ℝ) (-1) p) :=
    (measurePreserving_eval (fun _ : Fin 1 ↦ bernoulliMeasure (1 : ℝ) (-1) p) 0).hasLaw
  have hmeas_eq : bernoulliMeasure (1 : ℝ) (-1) p = gaussianReal m v := by
    rw [← heval.map_eq, ← hLaw.map_eq]
  have hber : bernoulliMeasure (1 : ℝ) (-1) p ({1} : Set ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (MeasurableSet.singleton (1 : ℝ))
      (Set.mem_singleton 1) (by norm_num : (-1 : ℝ) ∉ ({1} : Set ℝ)), ENNReal.coe_inj]
    ext
    simp [p]
  have hgauss : bernoulliMeasure (1 : ℝ) (-1) p ({1} : Set ℝ) =
      gaussianReal m v ({1} : Set ℝ) :=
    congrArg (fun ν : Measure ℝ ↦ ν ({1} : Set ℝ)) hmeas_eq
  rw [hber] at hgauss
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, Measure.dirac_apply' m (MeasurableSet.singleton 1)] at hgauss
    by_cases hm : m = 1
    · subst hm
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at hgauss
      rw [← ENNReal.coe_one, ENNReal.coe_inj] at hgauss
      norm_num at hgauss
    · have h0 : Set.indicator ({1} : Set ℝ) (1 : ℝ → ℝ≥0∞) m = 0 :=
        Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hm) _
      rw [h0, ENNReal.coe_eq_zero] at hgauss
      norm_num at hgauss
  · have instN : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
    rw [measure_singleton, ENNReal.coe_eq_zero] at hgauss
    norm_num at hgauss

/-- **Sharpness of `2 ≤ n` in
`PaperLib.ProbabilityTheory.indepFun_sampleMean_centerVec_iff_hasLaw_gaussianReal`.** At `n = 1`
there exists a Borel probability measure `P` on `Fin 1 → ℝ` under which the coordinate family
`X i ω = ω i` is i.i.d., square-integrable, and satisfies `IndepFun sampleMean centerVec`, yet does
not follow any univariate normal law `gaussianReal m v`. -/
theorem exists_fin_one_indepFun_sampleMean_centerVec_not_gaussianReal :
    ∃ (P : Measure (Fin 1 → ℝ)) (_ : IsProbabilityMeasure P),
      iIndepFun (fun (i : Fin 1) (ω : Fin 1 → ℝ) ↦ ω i) P ∧
      (∀ i : Fin 1, IdentDistrib (fun ω ↦ ω i) (fun ω ↦ ω 0) P P) ∧
      MemLp (fun ω : Fin 1 → ℝ ↦ ω 0) 2 P ∧
      IndepFun (fun ω : Fin 1 → ℝ ↦ sampleMean ω) (fun ω : Fin 1 → ℝ ↦ centerVec ω) P ∧
      ¬ ∃ (m : ℝ) (v : ℝ≥0), HasLaw (fun ω : Fin 1 → ℝ ↦ ω 0) (gaussianReal m v) P := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let ν : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) p
  let P : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ ν
  refine ⟨P, inferInstance, ?_, ?_, ?_, indepFun_sampleMean_centerVec_rademacher_fin_one,
    not_exists_hasLaw_gaussianReal_rademacher_fin_one⟩
  · exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  · intro i
    fin_cases i
    exact IdentDistrib.refl (measurable_pi_apply 0).aemeasurable
  · have heval : HasLaw (fun ω : Fin 1 → ℝ ↦ ω 0) ν P :=
      (measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0).hasLaw
    refine heval.memLp ?_
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact integrable_bernoulliMeasure (1 : ℝ) (-1) p (fun x : ℝ ↦ x ^ 2)

end Witnesses

end ProbabilityTheory

end PaperLib
