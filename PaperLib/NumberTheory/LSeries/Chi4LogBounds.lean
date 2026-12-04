module

public import PaperLib.NumberTheory.Analytic.SelbergDelange.Coefficients
public import PaperLib.NumberTheory.SumTwoSquares.EulerProduct

import PaperLib.Dynamics.NilfactorGowers.SiegelTheorem
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Zero-Free Domain and Logarithmic Growth Bounds for the Modulo-4 Dirichlet $L$-Function

This module constructs the de la Vallée Poussin zero-free region `chi4ZeroFreeDomain`, the
holomorphic logarithm `logLFunctionChi4` of `SumTwoSquares.chi4.LFunction`, its exact value
at `s = 1`, and a uniform Borel–Carathéodory growth bound for
`Complex.exp ((z / 2) * logLFunctionChi4 s)` on `selbergDelangeRegion` for `‖z‖ ≤ R`,
under standard Lean axioms.

## Main definitions

- `PaperLib.AnalyticNumberTheory.chi4ZeroFreeDomain`,
  `PaperLib.AnalyticNumberTheory.chi4ZeroFreeConst`: open simply connected zero-free domain for
  `SumTwoSquares.chi4.LFunction`.
- `PaperLib.AnalyticNumberTheory.logLFunctionChi4`: canonical holomorphic logarithm normalized
  at `s = 2`.

## Main results

- `PaperLib.AnalyticNumberTheory.logLFunctionChi4_one`,
  `PaperLib.AnalyticNumberTheory.logLFunctionChi4_eq_LSeries`: `L`-series agreement and
  evaluation `logLFunctionChi4 1 = Real.log (Real.pi / 4)`.
- `PaperLib.AnalyticNumberTheory.norm_logLFunctionChi4_le`,
  `PaperLib.AnalyticNumberTheory.exists_norm_exp_half_mul_logLFunctionChi4_le`: half-plane and
  uniform Borel–Carathéodory growth bounds.

## References

- H. Davenport, *Multiplicative Number Theory*, 3rd ed., Grad. Texts in Math. 74, Springer, 2000.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*,
  Cambridge Stud. Adv. Math. 97, Cambridge Univ. Press, 2006.
-/

public section

open AnalyticNumberTheory Complex Filter Metric Real Set Topology
open scoped ArithmeticFunction

namespace PaperLib.AnalyticNumberTheory

/-! ### Part 2: Zero-Free Domain, Holomorphic `logLFunctionChi4`, and Borel–Carathéodory Bound -/

/-- Open de la Vallée Poussin zero-free domain for `SumTwoSquares.chi4.LFunction`:
`{s : ℂ | 1 - c / (Real.log (4 * (|s.im| + 3)) + 2) < s.re}`. -/
def chi4ZeroFreeDomain (c : ℝ) : Set ℂ :=
  {s : ℂ | 1 - c / (Real.log (4 * (|s.im| + 3)) + 2) < s.re}

/-- Definitional expansion of `chi4ZeroFreeDomain`. -/
theorem chi4ZeroFreeDomain_def (c : ℝ) :
    chi4ZeroFreeDomain c =
      {s : ℂ | 1 - c / (Real.log (4 * (|s.im| + 3)) + 2) < s.re} := by rfl

/-- Membership characterization for `chi4ZeroFreeDomain`. -/
@[simp]
theorem mem_chi4ZeroFreeDomain {c : ℝ} {s : ℂ} :
    s ∈ chi4ZeroFreeDomain c ↔ 1 - c / (Real.log (4 * (|s.im| + 3)) + 2) < s.re := by rfl

private lemma log_four_mul_abs_add_three_add_two_ge_two (y : ℝ) :
    2 ≤ Real.log (4 * (|y| + 3)) + 2 := by
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (|y| + 3) by linarith [abs_nonneg y])]

private lemma continuous_chi4ZeroFreeBoundary (c : ℝ) :
    Continuous fun y : ℝ ↦ 1 - c / (Real.log (4 * (|y| + 3)) + 2) := by
  have h1 : Continuous fun y : ℝ ↦ Real.log (4 * (|y| + 3)) + 2 :=
    (Real.continuousOn_log.comp_continuous
      (continuous_const.mul (continuous_abs.add continuous_const)) fun y ↦ by
        change 4 * (|y| + 3) ≠ 0; linarith [abs_nonneg y]).add continuous_const
  exact continuous_const.sub (continuous_const.div h1 fun y ↦
    ne_of_gt (by linarith [log_four_mul_abs_add_three_add_two_ge_two y]))

/-- `chi4ZeroFreeDomain c` is open in `ℂ`. -/
theorem isOpen_chi4ZeroFreeDomain (c : ℝ) : IsOpen (chi4ZeroFreeDomain c) :=
  isOpen_lt ((continuous_chi4ZeroFreeBoundary c).comp Complex.continuous_im) Complex.continuous_re

/-- Every point with `1 ≤ s.re` lies in `chi4ZeroFreeDomain c` when `0 < c`. -/
theorem mem_chi4ZeroFreeDomain_of_one_le_re {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 1 ≤ s.re) :
    s ∈ chi4ZeroFreeDomain c := by
  rw [mem_chi4ZeroFreeDomain]
  linarith [div_pos hc (show 0 < Real.log (4 * (|s.im| + 3)) + 2 by
    linarith [log_four_mul_abs_add_three_add_two_ge_two s.im])]

/-- `chi4ZeroFreeDomain c` is homeomorphic to the open right half-plane, hence simply
connected. -/
theorem isSimplyConnected_chi4ZeroFreeDomain (c : ℝ) :
    IsSimplyConnected (chi4ZeroFreeDomain c) := by
  let b : ℝ → ℝ := fun y ↦ 1 - c / (Real.log (4 * (|y| + 3)) + 2)
  have hb : Continuous b := continuous_chi4ZeroFreeBoundary c
  let e : chi4ZeroFreeDomain c ≃ₜ ({z : ℂ | 0 < z.re} : Set ℂ) :=
    { toFun := fun p ↦ ⟨((p.1.re - b p.1.im : ℝ) : ℂ) + (p.1.im : ℂ) * Complex.I, by
        change 0 < (((p.1.re - b p.1.im : ℝ) : ℂ) + (p.1.im : ℂ) * Complex.I).re
        simpa using sub_pos.mpr p.2⟩
      invFun := fun q ↦ ⟨((q.1.re + b q.1.im : ℝ) : ℂ) + (q.1.im : ℂ) * Complex.I, by
        change b (((q.1.re + b q.1.im : ℝ) : ℂ) + (q.1.im : ℂ) * Complex.I).im <
          (((q.1.re + b q.1.im : ℝ) : ℂ) + (q.1.im : ℂ) * Complex.I).re
        have hq : 0 < q.1.re := q.2; simpa using hq⟩
      left_inv := fun p ↦ Subtype.ext (Complex.ext (by simp) (by simp))
      right_inv := fun q ↦ Subtype.ext (Complex.ext (by simp) (by simp))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hre := Complex.continuous_re.comp
          (continuous_subtype_val (p := (· ∈ chi4ZeroFreeDomain c)))
        have him := Complex.continuous_im.comp
          (continuous_subtype_val (p := (· ∈ chi4ZeroFreeDomain c)))
        exact (Complex.continuous_ofReal.comp (hre.sub (hb.comp him))).add
          ((Complex.continuous_ofReal.comp him).mul continuous_const)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hre := Complex.continuous_re.comp
          (continuous_subtype_val (p := (· ∈ ({z : ℂ | 0 < z.re} : Set ℂ))))
        have him := Complex.continuous_im.comp
          (continuous_subtype_val (p := (· ∈ ({z : ℂ | 0 < z.re} : Set ℂ))))
        exact (Complex.continuous_ofReal.comp (hre.add (hb.comp him))).add
          ((Complex.continuous_ofReal.comp him).mul continuous_const) }
  have : ContractibleSpace ({z : ℂ | 0 < z.re} : Set ℂ) :=
    (convex_halfSpace_re_gt 0).contractibleSpace ⟨(1 : ℂ), by simp⟩
  have : ContractibleSpace (chi4ZeroFreeDomain c) := e.contractibleSpace
  exact SimplyConnectedSpace.ofContractible (chi4ZeroFreeDomain c)

private lemma exists_chi4_zeroFree_const :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧
      ∀ s : ℂ, s ∈ chi4ZeroFreeDomain c → SumTwoSquares.chi4.LFunction s ≠ 0 := by
  obtain ⟨c_s, _hc_s_pos, hc_s⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_LFunction_zeroFree_region_siegel (ε := 1) one_pos
  let c : ℝ := min (c_s / 2) (1 / 4)
  refine ⟨c, lt_min (by positivity) (by norm_num), min_le_right _ _, fun s hs ↦ ?_⟩
  rw [mem_chi4ZeroFreeDomain] at hs
  have hden_ge2 : 2 ≤ Real.log (4 * (|s.im| + 3)) + 2 :=
    log_four_mul_abs_add_three_add_two_ge_two s.im
  have hc_le1 : c ≤ c_s := (min_le_left _ _).trans (by linarith)
  have hc_le2 : c ≤ c_s / 2 := min_le_left _ _
  have h1 : c / (Real.log (4 * (|s.im| + 3)) + 2) ≤
      c_s / (Real.log (4 * (|s.im| + 3)) + 2) :=
    div_le_div_of_nonneg_right hc_le1 (by linarith)
  have h2 : c / (Real.log (4 * (|s.im| + 3)) + 2) ≤ c_s * (4 : ℝ) ^ (-(1 : ℝ)) := by
    have hdiv : c / (Real.log (4 * (|s.im| + 3)) + 2) ≤ (c_s / 2) / 2 :=
      div_le_div₀ (by positivity) hc_le2 (by norm_num) hden_ge2
    have h4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by rw [Real.rpow_neg_one]; norm_num
    linarith
  have hre : 1 - min (c_s / (Real.log (((4 : ℕ) : ℝ) * (|s.im| + 3)) + 2))
      (c_s * ((4 : ℕ) : ℝ) ^ (-(1 : ℝ))) ≤ s.re := by
    push_cast
    linarith [le_min h1 h2]
  exact hc_s 4 SumTwoSquares.chi4 SumTwoSquares.chi4_ne_one s hre

/-- Positive constant `chi4ZeroFreeConst ≤ 1 / 4` such that `SumTwoSquares.chi4.LFunction` is
nonvanishing on `chi4ZeroFreeDomain chi4ZeroFreeConst`. -/
noncomputable def chi4ZeroFreeConst : ℝ := Classical.choose exists_chi4_zeroFree_const

/-- `chi4ZeroFreeConst` is strictly positive. -/
theorem chi4ZeroFreeConst_pos : 0 < chi4ZeroFreeConst :=
  (Classical.choose_spec exists_chi4_zeroFree_const).1

/-- `chi4ZeroFreeConst` is at most `1 / 4`. -/
theorem chi4ZeroFreeConst_le : chi4ZeroFreeConst ≤ 1 / 4 :=
  (Classical.choose_spec exists_chi4_zeroFree_const).2.1

/-- `SumTwoSquares.chi4.LFunction` never vanishes on `chi4ZeroFreeDomain chi4ZeroFreeConst`. -/
theorem chi4_LFunction_ne_zero_of_mem_chi4ZeroFreeDomain {s : ℂ}
    (hs : s ∈ chi4ZeroFreeDomain chi4ZeroFreeConst) :
    SumTwoSquares.chi4.LFunction s ≠ 0 :=
  (Classical.choose_spec exists_chi4_zeroFree_const).2.2 s hs

private lemma exists_logLFunctionChi4 :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (chi4ZeroFreeDomain chi4ZeroFreeConst) ∧
      Set.EqOn (Complex.exp ∘ f) SumTwoSquares.chi4.LFunction
        (chi4ZeroFreeDomain chi4ZeroFreeConst) ∧
      f 2 = LSeries SumTwoSquares.chi4.eulerLogCoeff 2 := by
  have h0 : (0 : ℂ) ∉
      SumTwoSquares.chi4.LFunction '' chi4ZeroFreeDomain chi4ZeroFreeConst := by
    rintro ⟨s, hs, hs0⟩
    exact chi4_LFunction_ne_zero_of_mem_chi4ZeroFreeDomain hs hs0
  obtain ⟨F, hFd, hFexp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (isSimplyConnected_chi4ZeroFreeDomain chi4ZeroFreeConst)
    (isOpen_chi4ZeroFreeDomain chi4ZeroFreeConst)
    (DirichletCharacter.differentiable_LFunction SumTwoSquares.chi4_ne_one).differentiableOn h0
  have h2mem : (2 : ℂ) ∈ chi4ZeroFreeDomain chi4ZeroFreeConst :=
    mem_chi4ZeroFreeDomain_of_one_le_re chi4ZeroFreeConst_pos (by norm_num)
  let c₀ : ℂ := F 2 - LSeries SumTwoSquares.chi4.eulerLogCoeff 2
  have hc₀_exp : Complex.exp c₀ = 1 := by
    rw [Complex.exp_sub, show Complex.exp (F 2) = SumTwoSquares.chi4.LFunction 2 from hFexp h2mem,
      SumTwoSquares.chi4.exp_LSeries_eulerLogCoeff (by norm_num : 1 < (2 : ℂ).re),
      div_self (chi4_LFunction_ne_zero_of_mem_chi4ZeroFreeDomain h2mem)]
  refine ⟨fun s ↦ F s - c₀, hFd.sub_const _, fun s hs ↦ ?_, by simp [c₀]⟩
  simp only [Function.comp_apply, Complex.exp_sub, hc₀_exp, div_one]
  exact hFexp hs

/-- Canonical holomorphic logarithm of `SumTwoSquares.chi4.LFunction` on
`chi4ZeroFreeDomain chi4ZeroFreeConst`, agreeing with `LSeries SumTwoSquares.chi4.eulerLogCoeff`
on the half-plane `1 < s.re`. -/
noncomputable def logLFunctionChi4 (s : ℂ) : ℂ :=
  Classical.choose exists_logLFunctionChi4 s

/-- Holomorphy of `logLFunctionChi4` on `chi4ZeroFreeDomain chi4ZeroFreeConst`. -/
theorem differentiableOn_logLFunctionChi4 :
    DifferentiableOn ℂ logLFunctionChi4 (chi4ZeroFreeDomain chi4ZeroFreeConst) :=
  (Classical.choose_spec exists_logLFunctionChi4).1

/-- Analyticity of `logLFunctionChi4` on `chi4ZeroFreeDomain chi4ZeroFreeConst`. -/
theorem analyticOnNhd_logLFunctionChi4 :
    AnalyticOnNhd ℂ logLFunctionChi4 (chi4ZeroFreeDomain chi4ZeroFreeConst) :=
  differentiableOn_logLFunctionChi4.analyticOnNhd
    (isOpen_chi4ZeroFreeDomain chi4ZeroFreeConst)

/-- Exponential identity `Complex.exp (logLFunctionChi4 s) = SumTwoSquares.chi4.LFunction s` on
`chi4ZeroFreeDomain chi4ZeroFreeConst`. -/
theorem exp_logLFunctionChi4 {s : ℂ} (hs : s ∈ chi4ZeroFreeDomain chi4ZeroFreeConst) :
    Complex.exp (logLFunctionChi4 s) = SumTwoSquares.chi4.LFunction s :=
  (Classical.choose_spec exists_logLFunctionChi4).2.1 hs

/-- Agreement `logLFunctionChi4 s = LSeries SumTwoSquares.chi4.eulerLogCoeff s` for `1 < s.re`. -/
theorem logLFunctionChi4_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    logLFunctionChi4 s = LSeries SumTwoSquares.chi4.eulerLogCoeff s := by
  let H : Set ℂ := {z : ℂ | 1 < z.re}
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hHsub : H ⊆ chi4ZeroFreeDomain chi4ZeroFreeConst := fun z hz ↦
    mem_chi4ZeroFreeDomain_of_one_le_re chi4ZeroFreeConst_pos (le_of_lt hz)
  have h2H : (2 : ℂ) ∈ H := by change (1 : ℝ) < (2 : ℂ).re; norm_num
  have hEq : Set.EqOn logLFunctionChi4 (LSeries SumTwoSquares.chi4.eulerLogCoeff) H :=
    TauCeti.eqOn_of_eqOn_exp_comp hHo (convex_halfSpace_re_gt 1).isPreconnected
      (differentiableOn_logLFunctionChi4.mono hHsub)
      SumTwoSquares.chi4.differentiableOn_LSeries_eulerLogCoeff
      (fun z hz ↦ exp_logLFunctionChi4 (hHsub hz))
      (fun z hz ↦ SumTwoSquares.chi4.exp_LSeries_eulerLogCoeff hz)
      h2H (Classical.choose_spec exists_logLFunctionChi4).2.2
  exact hEq hs

private lemma chi4_eulerLogCoeff_real_im (n : ℕ) :
    (SumTwoSquares.chi4.eulerLogCoeff n).im = 0 := by
  rw [DirichletCharacter.eulerLogCoeff_apply, SumTwoSquares.chi4_apply_nat]
  split_ifs
  · simp
  · rw [one_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  · rw [neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_im]

private lemma logLFunctionChi4_ofReal_im {σ : ℝ} (hσ : 1 < σ) :
    (logLFunctionChi4 (σ : ℂ)).im = 0 := by
  have hσ' : 1 < (σ : ℂ).re := by simpa using hσ
  have hsum := SumTwoSquares.chi4.LSeriesSummable_eulerLogCoeff hσ'
  rw [logLFunctionChi4_eq_LSeries hσ', LSeries, Complex.im_tsum hsum]
  have hzero : ∀ n : ℕ, (LSeries.term SumTwoSquares.chi4.eulerLogCoeff (σ : ℂ) n).im = 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), div_eq_mul_inv, Complex.mul_im,
        ← Complex.ofReal_inv, Complex.ofReal_im, mul_zero, zero_add,
        chi4_eulerLogCoeff_real_im n, zero_mul]
  simp_rw [hzero, tsum_zero]

/-- Exact normalization at `s = 1`: `logLFunctionChi4 1 = (Real.log (Real.pi / 4) : ℂ)`. -/
theorem logLFunctionChi4_one : logLFunctionChi4 1 = (Real.log (Real.pi / 4) : ℂ) := by
  have hcont1 : ContinuousAt logLFunctionChi4 1 :=
    differentiableOn_logLFunctionChi4.continuousOn.continuousAt
      ((isOpen_chi4ZeroFreeDomain chi4ZeroFreeConst).mem_nhds
        (mem_chi4ZeroFreeDomain_of_one_le_re chi4ZeroFreeConst_pos (by simp)))
  have hofReal : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
  have htend1 : Tendsto (fun σ : ℝ ↦ logLFunctionChi4 (σ : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (logLFunctionChi4 1)) :=
    hcont1.tendsto.comp hofReal
  have hLcont : ContinuousAt SumTwoSquares.chi4.LFunction (1 : ℂ) :=
    (DirichletCharacter.differentiable_LFunction SumTwoSquares.chi4_ne_one).continuous.continuousAt
  have hre : Tendsto (fun σ : ℝ ↦ (SumTwoSquares.chi4.LFunction (σ : ℂ)).re) (𝓝[>] (1 : ℝ))
      (𝓝 (Real.pi / 4)) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp (hLcont.tendsto.comp hofReal)
    simpa [Function.comp_def, SumTwoSquares.chi4_LFunction_one_eq] using h1
  have hpi4 : Real.pi / 4 ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
  have htend2 :
      Tendsto (fun σ : ℝ ↦ ((Real.log (SumTwoSquares.chi4.LFunction (σ : ℂ)).re : ℝ) : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (Real.log (Real.pi / 4) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuousAt_log hpi4).tendsto.comp hre)
  have hev : (fun σ : ℝ ↦ logLFunctionChi4 (σ : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun σ : ℝ ↦ ((Real.log (SumTwoSquares.chi4.LFunction (σ : ℂ)).re : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : (1 : ℝ) < σ)
    have hmem : (σ : ℂ) ∈ chi4ZeroFreeDomain chi4ZeroFreeConst :=
      mem_chi4ZeroFreeDomain_of_one_le_re chi4ZeroFreeConst_pos (by simpa using hσ.le)
    have hexp := congrArg Complex.re (exp_logLFunctionChi4 hmem)
    rw [Complex.exp_re, logLFunctionChi4_ofReal_im hσ, Real.cos_zero, mul_one] at hexp
    refine Complex.ext ?_ (by simp [logLFunctionChi4_ofReal_im hσ])
    rw [← hexp, Real.log_exp, Complex.ofReal_re]
  exact tendsto_nhds_unique htend1 (htend2.congr' hev.symm)

/-- Logarithmic norm bound on `logLFunctionChi4` in the half-plane `1 < s.re`:
`‖logLFunctionChi4 s‖ ≤ Real.log (1 / (s.re - 1) + 2) + 2`. -/
theorem norm_logLFunctionChi4_le {s : ℂ} (hs : 1 < s.re) :
    ‖logLFunctionChi4 s‖ ≤ Real.log (1 / (s.re - 1) + 2) + 2 := by
  have hσ : 1 < (s.re : ℂ).re := by simpa using hs
  have hsum_ζ := (1 : DirichletCharacter ℂ 1).LSeriesSummable_eulerLogCoeff hσ
  have hhas_re :
      HasSum (fun n : ℕ ↦
        ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) / (n : ℝ) ^ s.re)
        (Complex.logRiemannZeta (s.re : ℂ)).re := by
    have h1 := Complex.hasSum_re hsum_ζ.hasSum
    rw [← LSeries, ← Complex.logRiemannZeta_eq_LSeries_eulerLogCoeff] at h1
    refine h1.congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, DirichletCharacter.eulerLogCoeff_apply,
        MulChar.one_apply (isUnit_of_subsingleton _), one_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, ← Complex.ofReal_div,
        Complex.ofReal_re]
  have hbd : ‖logLFunctionChi4 s‖ ≤ (Complex.logRiemannZeta (s.re : ℂ)).re := by
    rw [logLFunctionChi4_eq_LSeries hs, LSeries]
    refine tsum_of_norm_bounded hhas_re fun n ↦ ?_
    rcases le_or_gt n 1 with hn | hn
    · interval_cases n <;> simp
    · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      have hn0 : n ≠ 0 := by omega
      rw [LSeries.norm_term_eq, ite_eq_right hn0, DirichletCharacter.eulerLogCoeff_apply,
        norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.norm_of_nonneg hlog_pos.le]
      have hdiv : ‖SumTwoSquares.chi4 n‖ * Λ n / Real.log (n : ℝ) ≤ Λ n / Real.log (n : ℝ) := by
        gcongr
        calc ‖SumTwoSquares.chi4 n‖ * Λ n ≤ 1 * Λ n :=
              mul_le_mul_of_nonneg_right (SumTwoSquares.chi4.norm_le_one n)
                ArithmeticFunction.vonMangoldt_nonneg
          _ = Λ n := one_mul _
      exact div_le_div_of_nonneg_right hdiv (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hre_le : (Complex.logRiemannZeta (s.re : ℂ)).re ≤ ‖Complex.logRiemannZeta (s.re : ℂ)‖ :=
    Complex.re_le_norm _
  exact hbd.trans (hre_le.trans (norm_logRiemannZeta_le hσ))

private lemma log_16_lt_three : Real.log 16 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have hpow : (2.71 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr; linarith
  have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

private lemma log_8_lt_three : Real.log 8 < 3 :=
  (Real.log_le_log (by norm_num) (by norm_num : (8 : ℝ) ≤ 16)).trans_lt log_16_lt_three

private lemma log_two_le_one_chi4 : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma log_chi4_le_five_mul_sd (t : ℝ) :
    Real.log (4 * (|t| + 3)) + 2 ≤ 5 * (1 + max 0 (Real.log |t|)) := by
  by_cases ht1 : |t| ≤ 1
  · have h16 : 4 * (|t| + 3) ≤ 16 := by linarith
    have hlog : Real.log (4 * (|t| + 3)) ≤ Real.log 16 :=
      Real.log_le_log (by linarith [abs_nonneg t]) h16
    have hmax : 0 ≤ max 0 (Real.log |t|) := le_max_left _ _
    linarith [log_16_lt_three]
  · push Not at ht1
    have h16t : 4 * (|t| + 3) ≤ 16 * |t| := by linarith
    have hlog : Real.log (4 * (|t| + 3)) ≤ Real.log (16 * |t|) :=
      Real.log_le_log (by linarith) h16t
    have hlog16 : Real.log (16 * |t|) = Real.log 16 + Real.log |t| :=
      Real.log_mul (by norm_num) (by linarith)
    have hlog_pos : 0 ≤ Real.log |t| := Real.log_nonneg ht1.le
    have hmax : Real.log |t| ≤ max 0 (Real.log |t|) := le_max_right _ _
    linarith [log_16_lt_three]

private lemma norm_logLFunctionChi4_le_of_re_ge {K c₀ L r : ℝ} {s : ℂ}
    (hK : 0 < K) (hc₀ : 0 < c₀) (hL2 : 2 ≤ L) (hr : r = c₀ / (8 * L))
    (hre : 1 + r / K ≤ s.re) :
    ‖logLFunctionChi4 s‖ ≤ Real.log (8 * K / c₀ + 1) + Real.log L + 2 := by
  have hL_pos : 0 < L := by linarith
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hs1 : 1 < s.re := by linarith [div_pos hr_pos hK]
  have hinv_le : 1 / (s.re - 1) + 2 ≤ (8 * K / c₀ + 1) * L := by
    have h1 : 1 / (s.re - 1) ≤ K / r := by
      rw [div_le_div_iff₀ (by linarith) hr_pos]
      have hmul := mul_le_mul_of_nonneg_left (show r / K ≤ s.re - 1 by linarith) hK.le
      rw [mul_div_cancel₀ _ hK.ne'] at hmul
      linarith
    have hKr : K / r = 8 * K / c₀ * L := by rw [hr]; field_simp [hc₀.ne', hL_pos.ne']
    nlinarith
  have h2 : Real.log (1 / (s.re - 1) + 2) ≤ Real.log (8 * K / c₀ + 1) + Real.log L := by
    calc Real.log (1 / (s.re - 1) + 2) ≤ Real.log ((8 * K / c₀ + 1) * L) :=
          Real.log_le_log (by positivity) hinv_le
      _ = Real.log (8 * K / c₀ + 1) + Real.log L :=
          Real.log_mul (by positivity) hL_pos.ne'
  linarith [norm_logLFunctionChi4_le hs1]

private lemma chi4_log_le_mul_add_const {δ t L : ℝ} (hδ : 0 < δ) (ht : 2 ≤ t)
    (hL : L = Real.log (4 * (t + 3)) + 2) :
    Real.log L ≤ (δ / 24) * Real.log (t + 4) + (δ / 6 - Real.log (δ / 24)) := by
  have hL_pos : 0 < L := by
    rw [hL]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (t + 3) by linarith)]
  have ha : 0 < δ / 24 := by positivity
  have h1 : Real.log ((δ / 24) * L) ≤ (δ / 24) * L - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos ha hL_pos)
  rw [Real.log_mul ha.ne' hL_pos.ne'] at h1
  have hLt : L ≤ Real.log (t + 4) + 4 := by
    rw [hL]
    have hle : Real.log (4 * (t + 3)) ≤ Real.log (4 * (t + 4)) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog4t : Real.log (4 * (t + 4)) = Real.log 4 + Real.log (t + 4) :=
      Real.log_mul (by norm_num) (by linarith)
    have hlog4 : Real.log 4 ≤ 2 := by
      linarith [log_two_le_one_chi4, show Real.log 4 = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
    linarith
  have h2 : (δ / 24) * L ≤ (δ / 24) * (Real.log (t + 4) + 4) :=
    mul_le_mul_of_nonneg_left hLt ha.le
  linarith

private lemma chi4_ball_setup {K t L r : ℝ} {s : ℂ}
    (hK32 : 32 ≤ K) (ht_eq : t = |s.im|) (ht : 2 ≤ t)
    (hL : L = Real.log (4 * (t + 3)) + 2) (hr : r = chi4ZeroFreeConst / (8 * L)) :
    let s₀ : ℂ := ((1 + r / K : ℝ) : ℂ) + (s.im : ℂ) * Complex.I
    let f : ℂ → ℂ := fun z ↦ logLFunctionChi4 (s₀ + z)
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (2 * r)) ∧
      Set.MapsTo f (Metric.ball (0 : ℂ) (2 * r)) {u : ℂ | u.re ≤ 3 + Real.log (t + 4)} := by
  intro s₀ f
  have hc₀_pos : 0 < chi4ZeroFreeConst := chi4ZeroFreeConst_pos
  have hc₀_le : chi4ZeroFreeConst ≤ 1 / 4 := chi4ZeroFreeConst_le
  have hL_ge2 : 2 ≤ L := by
    rw [hL]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (t + 3) by linarith)]
  have hL_pos : 0 < L := by linarith
  have hK_pos : 0 < K := by linarith
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hr_le : r ≤ 1 / 64 := by rw [hr, div_le_iff₀ (by positivity)]; nlinarith
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) (2 * r),
      s₀ + z ∈ chi4ZeroFreeDomain chi4ZeroFreeConst ∧
      (1 : ℝ) / 2 < (s₀ + z).re ∧ (s₀ + z).re ≤ 2 ∧
      1 ≤ |(s₀ + z).im| ∧ |(s₀ + z).im| ≤ t + 1 := by
    intro z hz
    have hz_norm : ‖z‖ < 2 * r := by simpa [Metric.mem_ball] using hz
    have hz_re := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz_norm)
    have hz_im_abs : |z.im| < 2 * r := (Complex.abs_im_le_norm z).trans_lt hz_norm
    have hu_re : (s₀ + z).re = 1 + r / K + z.re := by simp [s₀]
    have hu_im : (s₀ + z).im = s.im + z.im := by simp [s₀]
    have hrK_pos : 0 < r / K := div_pos hr_pos hK_pos
    have hrK_le : r / K ≤ r := div_le_self hr_pos.le (by linarith)
    have hu_im_ge : 1 ≤ |(s₀ + z).im| := by rw [hu_im]; linarith [abs_sub_abs_le_abs_add s.im z.im]
    have hu_im_le : |(s₀ + z).im| ≤ t + 1 := by rw [hu_im]; linarith [abs_add_le s.im z.im]
    have hlog_le : Real.log (4 * (|(s₀ + z).im| + 3)) + 2 ≤ 2 * L := by
      have h2 := Real.log_le_log (by linarith [abs_nonneg (s₀ + z).im])
        (show 4 * (|(s₀ + z).im| + 3) ≤ 2 * (4 * (t + 3)) by linarith)
      have hlog2 : Real.log (2 * (4 * (t + 3))) = Real.log 2 + Real.log (4 * (t + 3)) :=
        Real.log_mul (by norm_num) (by linarith)
      linarith [log_two_le_one_chi4]
    have hu_dom : s₀ + z ∈ chi4ZeroFreeDomain chi4ZeroFreeConst := by
      rw [mem_chi4ZeroFreeDomain]
      have h4r : 4 * r = chi4ZeroFreeConst / (2 * L) := by
        rw [hr]; field_simp [hL_pos.ne']; ring
      have hdiv : 4 * r ≤ chi4ZeroFreeConst / (Real.log (4 * (|(s₀ + z).im| + 3)) + 2) := by
        rw [h4r]
        exact div_le_div_of_nonneg_left hc₀_pos.le
          (by linarith [log_four_mul_abs_add_three_add_two_ge_two (s₀ + z).im]) hlog_le
      linarith
    exact ⟨hu_dom, by linarith, by linarith, hu_im_ge, hu_im_le⟩
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨hu_dom, _⟩ := hball z hz
    have hlog1 := differentiableOn_logLFunctionChi4.differentiableAt
      ((isOpen_chi4ZeroFreeDomain chi4ZeroFreeConst).mem_nhds hu_dom)
    exact (hlog1.comp z
      ((differentiableAt_const s₀).add differentiableAt_id)).differentiableWithinAt
  · obtain ⟨hu_dom, hu_re_gt, hu_re_le, hu_im_ge, hu_im_le⟩ := hball z hz
    set u : ℂ := s₀ + z
    have hre_exp : Real.exp (f z).re = ‖SumTwoSquares.chi4.LFunction u‖ := by
      rw [← Complex.norm_exp]; exact congrArg (‖·‖) (exp_logLFunctionChi4 hu_dom)
    have hnorm_u : ‖u‖ ≤ t + 3 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im u
      rw [abs_of_pos (by linarith : 0 < u.re)] at h1; linarith
    have hnorm_L : ‖SumTwoSquares.chi4.LFunction u‖ ≤ 8 * (t + 4) := by
      have hbd := DirichletCharacter.norm_LFunction_le_level_mul_norm_div_re SumTwoSquares.chi4
        SumTwoSquares.chi4_ne_one (by linarith : 0 < u.re)
      have hdiv : ‖u‖ / u.re ≤ 2 * (t + 3) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg u]
      push_cast at hbd
      calc ‖SumTwoSquares.chi4.LFunction u‖ ≤ 4 * (‖u‖ / u.re) := by
            simpa only [mul_div_assoc] using hbd
        _ ≤ 4 * (2 * (t + 3)) := by gcongr
        _ ≤ 8 * (t + 4) := by linarith
    change (f z).re ≤ 3 + Real.log (t + 4)
    have hlog_exp : (f z).re ≤ Real.log (8 * (t + 4)) := by
      rw [← Real.log_exp (f z).re, hre_exp]
      exact Real.log_le_log (by rw [← hre_exp]; exact Real.exp_pos _) hnorm_L
    have hlog8 : Real.log (8 * (t + 4)) = Real.log 8 + Real.log (t + 4) :=
      Real.log_mul (by norm_num) (by linarith)
    linarith [log_8_lt_three]

private lemma norm_logLFunctionChi4_le_borelCaratheodory {δ K t L r : ℝ} {s : ℂ}
    (hδ : 0 < δ) (hK32 : 32 ≤ K) (hKδ : 32 / δ ≤ K)
    (ht_eq : t = |s.im|) (ht : 2 ≤ t)
    (hL : L = Real.log (4 * (t + 3)) + 2) (hr : r = chi4ZeroFreeConst / (8 * L))
    (hre_lo : 1 - r / K ≤ s.re) (hre_hi : s.re ≤ 1 + r / K) :
    ‖logLFunctionChi4 s‖ ≤
      (δ / 4) * Real.log (t + 4) +
        (3 * δ / 8 + 3 * Real.log (8 * K / chi4ZeroFreeConst + 1) + 6 +
          3 * (δ / 6 - Real.log (δ / 24))) := by
  have hc₀_pos : 0 < chi4ZeroFreeConst := chi4ZeroFreeConst_pos
  have hL_ge2 : 2 ≤ L := by
    rw [hL]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (t + 3) by linarith)]
  have hK_pos : 0 < K := by linarith
  have hr_pos : 0 < r := by rw [hr]; positivity
  let s₀ : ℂ := ((1 + r / K : ℝ) : ℂ) + (s.im : ℂ) * Complex.I
  let f : ℂ → ℂ := fun z ↦ logLFunctionChi4 (s₀ + z)
  obtain ⟨hf_diff, hf_maps⟩ := chi4_ball_setup hK32 ht_eq ht hL hr
  let M : ℝ := 3 + Real.log (t + 4)
  have hM_pos : 0 < M := by
    dsimp only [M]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ t + 4 by linarith)]
  let z₀ : ℂ := s - s₀
  have hz₀_norm : ‖z₀‖ ≤ 2 * r / K := by
    have hz₀_eq : z₀ = ((s.re - (1 + r / K) : ℝ) : ℂ) :=
      Complex.ext (by simp [z₀, s₀]) (by simp [z₀, s₀])
    rw [hz₀_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith [show 2 * r / K = r / K + r / K by ring]
  have hz₀_le_r : ‖z₀‖ ≤ r := hz₀_norm.trans (by rw [div_le_iff₀ hK_pos]; nlinarith)
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) (2 * r) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hbc := Complex.borelCaratheodory hM_pos hf_diff hf_maps (by positivity) hz₀_ball
  have hf_z₀ : f z₀ = logLFunctionChi4 s := by dsimp only [f, z₀]; congr 1; ring
  have hs₀_re : s₀.re = 1 + r / K := by simp [s₀]
  have hf_zero : f 0 = logLFunctionChi4 s₀ := by simp only [f, add_zero]
  have hdenom_ge : r ≤ 2 * r - ‖z₀‖ := by linarith
  have hterm1 : 2 * M * ‖z₀‖ / (2 * r - ‖z₀‖) ≤ (δ / 8) * M := by
    have h1 : 2 * M * ‖z₀‖ / (2 * r - ‖z₀‖) ≤ 2 * M * (2 * r / K) / r :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hz₀_norm (by positivity)) hr_pos hdenom_ge
    have h2 : 2 * M * (2 * r / K) / r = (4 / K) * M := by
      field_simp [hr_pos.ne', hK_pos.ne']; ring
    have h4K : 4 / K ≤ δ / 8 := by
      rw [div_le_div_iff₀ hK_pos (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_left hKδ hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at hmul; linarith
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h4K hM_pos.le)
  have hterm2 : ‖f 0‖ * (2 * r + ‖z₀‖) / (2 * r - ‖z₀‖) ≤ 3 * ‖f 0‖ := by
    have h1 : ‖f 0‖ * (2 * r + ‖z₀‖) / (2 * r - ‖z₀‖) ≤ ‖f 0‖ * (3 * r) / r :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)) hr_pos hdenom_ge
    rwa [show ‖f 0‖ * (3 * r) / r = 3 * ‖f 0‖ by field_simp [hr_pos.ne']] at h1
  have hf0_bound : ‖f 0‖ ≤ Real.log (8 * K / chi4ZeroFreeConst + 1) + Real.log L + 2 := by
    rw [hf_zero]; exact norm_logLFunctionChi4_le_of_re_ge hK_pos hc₀_pos hL_ge2 hr hs₀_re.ge
  rw [← hf_z₀]
  dsimp only [M] at hterm1
  linarith [chi4_log_le_mul_add_const hδ ht hL]

/-- **Uniform Borel–Carathéodory bound for `Complex.exp ((z / 2) * logLFunctionChi4 s)`** on
a Selberg–Delange region `selbergDelangeRegion c₁`: for every `R ≥ 0`, there exist
`0 < c₁ ≤ 1 / 4` (with `selbergDelangeRegion c₁ ⊆ chi4ZeroFreeDomain chi4ZeroFreeConst`) and
`C > 0` such that `‖Complex.exp ((z / 2) * logLFunctionChi4 s)‖ ≤ C * (1 + |s.im|) ^ (1 / 2)`
for all `‖z‖ ≤ R` and `s ∈ selbergDelangeRegion c₁`. -/
theorem exists_norm_exp_half_mul_logLFunctionChi4_le {R : ℝ} (hR : 0 ≤ R) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 4 ∧ 0 < C ∧
      (selbergDelangeRegion c₁ ⊆ chi4ZeroFreeDomain chi4ZeroFreeConst) ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ∀ s ∈ selbergDelangeRegion c₁,
        ‖Complex.exp ((z / 2) * logLFunctionChi4 s)‖ ≤ C * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
  let δ : ℝ := 1 / max R 1
  have hδ : 0 < δ := by positivity
  let K : ℝ := max 32 (32 / δ)
  have hK32 : 32 ≤ K := le_max_left _ _
  have hKδ : 32 / δ ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  let c : ℝ := chi4ZeroFreeConst / (8 * K)
  have hc_pos : 0 < c := div_pos chi4ZeroFreeConst_pos (mul_pos (by norm_num) hK_pos)
  have hc_le : c ≤ chi4ZeroFreeConst / 8 :=
    div_le_div_of_nonneg_left chi4ZeroFreeConst_pos.le (by norm_num) (by linarith)
  let c₁ : ℝ := c / 5
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_le : c₁ ≤ 1 / 4 := by
    have : c ≤ 1 / 32 := hc_le.trans (by linarith [chi4ZeroFreeConst_le])
    dsimp only [c₁]; linarith
  have hsub_dom : selbergDelangeRegion c₁ ⊆ chi4ZeroFreeDomain chi4ZeroFreeConst := by
    intro s hs
    rw [mem_selbergDelangeRegion] at hs
    rw [mem_chi4ZeroFreeDomain]
    have hden1 : 0 < 1 + max 0 (Real.log |s.im|) := by
      linarith [le_max_left 0 (Real.log |s.im|)]
    have hden2 : 0 < Real.log (4 * (|s.im| + 3)) + 2 := by
      linarith [log_four_mul_abs_add_three_add_two_ge_two s.im]
    have h5 := log_chi4_le_five_mul_sd s.im
    have hstep : c₁ / (1 + max 0 (Real.log |s.im|)) ≤
        c / (Real.log (4 * (|s.im| + 3)) + 2) := by
      calc c₁ / (1 + max 0 (Real.log |s.im|))
          = (c / 5) / (1 + max 0 (Real.log |s.im|)) := rfl
        _ = c / (5 * (1 + max 0 (Real.log |s.im|))) := div_div _ _ _
        _ ≤ c / (Real.log (4 * (|s.im| + 3)) + 2) :=
            div_le_div_of_nonneg_left hc_pos.le hden2 h5
    have hc_lt : c / (Real.log (4 * (|s.im| + 3)) + 2) <
        chi4ZeroFreeConst / (Real.log (4 * (|s.im| + 3)) + 2) :=
      div_lt_div_of_pos_right (hc_le.trans_lt (by linarith [chi4ZeroFreeConst_pos])) hden2
    linarith
  let Rbox : Set ℂ := Set.Icc (1 - c / 2) 2 ×ℂ Set.Icc (-2) 2
  have hRbox_sub : Rbox ⊆ chi4ZeroFreeDomain chi4ZeroFreeConst := fun s hs ↦ by
    rw [mem_chi4ZeroFreeDomain]
    have hlog20 : Real.log (4 * (|s.im| + 3)) + 2 ≤ 5 := by
      have h1 : |s.im| ≤ 2 := abs_le.mpr hs.2
      have h2 : Real.log (4 * (|s.im| + 3)) ≤ Real.log 20 :=
        Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
      have h20 : Real.log 20 < 3 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h27 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (2.718 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
        have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      linarith
    have hc_lt : c / 2 < chi4ZeroFreeConst / (Real.log (4 * (|s.im| + 3)) + 2) := by
      calc c / 2 ≤ chi4ZeroFreeConst / 16 := by linarith [hc_le]
        _ < chi4ZeroFreeConst / 5 := by linarith [chi4ZeroFreeConst_pos]
        _ ≤ chi4ZeroFreeConst / (Real.log (4 * (|s.im| + 3)) + 2) :=
            div_le_div_of_nonneg_left chi4ZeroFreeConst_pos.le
              (by linarith [log_four_mul_abs_add_three_add_two_ge_two s.im]) hlog20
    linarith [hs.1.1]
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (differentiableOn_logLFunctionChi4.continuousOn.mono hRbox_sub)
  let A : ℝ := 3 * δ / 8 + 3 * Real.log (8 * K / chi4ZeroFreeConst + 1) + 6 +
    3 * (δ / 6 - Real.log (δ / 24))
  let B_big : ℝ := Real.log 3 + 2
  let M₀ : ℝ := max (max B₁ B_big) 0
  let C : ℝ := 2 * max (Real.exp ((R / 2) * M₀)) (Real.exp ((R / 2) * A))
  have hC_pos : 0 < C := by positivity
  have hM0_le_C : Real.exp ((R / 2) * M₀) ≤ C / 2 := by
    dsimp only [C]; linarith [le_max_left (Real.exp ((R / 2) * M₀)) (Real.exp ((R / 2) * A))]
  have hA_le_C : 2 * Real.exp ((R / 2) * A) ≤ C := by
    dsimp only [C]; linarith [le_max_right (Real.exp ((R / 2) * M₀)) (Real.exp ((R / 2) * A))]
  refine ⟨c₁, C, hc₁_pos, hc₁_le, hC_pos, hsub_dom, fun z hz s hs ↦ ?_⟩
  have hR_half_δ : (R / 2) * (δ / 4) ≤ 1 / 8 := by
    have hRmax : R ≤ max R 1 := le_max_left _ _
    have hmul : R * δ ≤ 1 := by
      dsimp only [δ]
      rw [mul_one_div, div_le_one (by positivity)]
      exact hRmax
    nlinarith
  have hz_half : ‖z / 2‖ ≤ R / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ (1 + |s.im|) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
  by_cases hre2 : 2 < s.re
  · have hnorm_log : ‖logLFunctionChi4 s‖ ≤ B_big := by
      have hs1 : 1 < s.re := by linarith
      have h1 := norm_logLFunctionChi4_le hs1
      have hinv : 1 / (s.re - 1) + 2 ≤ 3 := by
        have : 1 / (s.re - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hlog : Real.log (1 / (s.re - 1) + 2) ≤ Real.log 3 :=
        Real.log_le_log (by positivity) hinv
      dsimp only [B_big]; linarith
    have hre_le : ((z / 2) * logLFunctionChi4 s).re ≤ (R / 2) * M₀ :=
      (Complex.re_le_norm _).trans <| (norm_mul _ _).trans_le <|
        mul_le_mul hz_half (hnorm_log.trans (le_trans (le_max_right _ _) (le_max_left _ _)))
          (norm_nonneg _) (by positivity)
    rw [Complex.norm_exp]
    calc Real.exp ((z / 2) * logLFunctionChi4 s).re
        ≤ Real.exp ((R / 2) * M₀) := Real.exp_le_exp.mpr hre_le
      _ ≤ C / 2 := hM0_le_C
      _ ≤ C * 1 := by linarith
      _ ≤ C * (1 + |s.im|) ^ (1 / 2 : ℝ) := by gcongr
  · push Not at hre2
    by_cases him : |s.im| ≤ 2
    · have hre_lo : 1 - c / 2 ≤ s.re := by
        rw [mem_selbergDelangeRegion] at hs
        have hden1 : 1 ≤ 1 + max 0 (Real.log |s.im|) := by
          linarith [le_max_left 0 (Real.log |s.im|)]
        have hc1_le : c₁ / (1 + max 0 (Real.log |s.im|)) ≤ c / 2 := by
          have : c₁ / (1 + max 0 (Real.log |s.im|)) ≤ c₁ := div_le_self hc₁_pos.le hden1
          dsimp only [c₁] at this ⊢; linarith [hc_pos]
        linarith
      have hs_box : s ∈ Rbox := ⟨⟨hre_lo, hre2⟩, abs_le.mp him⟩
      have hnorm_log : ‖logLFunctionChi4 s‖ ≤ M₀ :=
        (hB₁ s hs_box).trans (le_trans (le_max_left _ _) (le_max_left _ _))
      have hre_le : ((z / 2) * logLFunctionChi4 s).re ≤ (R / 2) * M₀ :=
        (Complex.re_le_norm _).trans <| (norm_mul _ _).trans_le <|
          mul_le_mul hz_half hnorm_log (norm_nonneg _) (by positivity)
      rw [Complex.norm_exp]
      calc Real.exp ((z / 2) * logLFunctionChi4 s).re
          ≤ Real.exp ((R / 2) * M₀) := Real.exp_le_exp.mpr hre_le
        _ ≤ C / 2 := hM0_le_C
        _ ≤ C * 1 := by linarith
        _ ≤ C * (1 + |s.im|) ^ (1 / 2 : ℝ) := by gcongr
    · push Not at him
      let t : ℝ := |s.im|
      let L : ℝ := Real.log (4 * (t + 3)) + 2
      let r : ℝ := chi4ZeroFreeConst / (8 * L)
      have hL_ge2 : 2 ≤ L := log_four_mul_abs_add_three_add_two_ge_two s.im
      have hL_pos : 0 < L := by linarith
      have hr_pos : 0 < r := div_pos chi4ZeroFreeConst_pos (mul_pos (by norm_num) hL_pos)
      have hcL : c / L = r / K := by dsimp only [c, r]; field_simp [hK_pos.ne', hL_pos.ne']
      have hre_lo : 1 - r / K ≤ s.re := by
        have hdom := hsub_dom hs
        rw [mem_chi4ZeroFreeDomain] at hdom
        have h1 : 1 - c / L ≤ s.re := by
          rw [mem_selbergDelangeRegion] at hs
          have h5 := log_chi4_le_five_mul_sd s.im
          have hden1 : 0 < 1 + max 0 (Real.log |s.im|) := by
            linarith [le_max_left 0 (Real.log |s.im|)]
          have hstep : c₁ / (1 + max 0 (Real.log |s.im|)) ≤ c / L := by
            calc c₁ / (1 + max 0 (Real.log |s.im|))
                = (c / 5) / (1 + max 0 (Real.log |s.im|)) := rfl
              _ = c / (5 * (1 + max 0 (Real.log |s.im|))) := div_div _ _ _
              _ ≤ c / L := div_le_div_of_nonneg_left hc_pos.le hL_pos h5
          linarith
        linarith
      have hnorm_log : ‖logLFunctionChi4 s‖ ≤ (δ / 4) * Real.log (t + 4) + A := by
        by_cases hsplit : 1 + r / K < s.re
        · have hlog_base : 0 ≤ Real.log (8 * K / chi4ZeroFreeConst + 1) :=
            Real.log_nonneg (le_add_of_nonneg_left
              (div_nonneg (by positivity) chi4ZeroFreeConst_pos.le))
          have hlog_t4 : 0 ≤ Real.log (t + 4) := Real.log_nonneg (by linarith)
          have hδ_le1 : δ / 24 ≤ 1 := by
            have h1 : δ ≤ 1 := by
              dsimp only [δ]; rw [div_le_one (by positivity)]; exact le_max_right R 1
            linarith
          have hlog_neg : Real.log (δ / 24) ≤ 0 := Real.log_nonpos (by positivity) hδ_le1
          have h1 := norm_logLFunctionChi4_le_of_re_ge hK_pos chi4ZeroFreeConst_pos hL_ge2 rfl
            hsplit.le
          have h2 : Real.log L ≤ (δ / 24) * Real.log (t + 4) + (δ / 6 - Real.log (δ / 24)) :=
            chi4_log_le_mul_add_const hδ him.le (rfl : L = Real.log (4 * (t + 3)) + 2)
          have h3 : (δ / 24) * Real.log (t + 4) ≤ (δ / 4) * Real.log (t + 4) := by nlinarith
          dsimp only [A]; linarith
        · push Not at hsplit
          exact norm_logLFunctionChi4_le_borelCaratheodory hδ hK32 hKδ rfl him.le rfl rfl
            hre_lo hsplit
      have hre_le : ((z / 2) * logLFunctionChi4 s).re ≤
          (1 / 2 : ℝ) * Real.log (t + 4) + (R / 2) * A := by
        have h1 : ((z / 2) * logLFunctionChi4 s).re ≤ (R / 2) * ‖logLFunctionChi4 s‖ :=
          (Complex.re_le_norm _).trans <| (norm_mul _ _).trans_le <|
            mul_le_mul_of_nonneg_right hz_half (norm_nonneg _)
        have h1' : (R / 2) * ‖logLFunctionChi4 s‖ ≤ (R / 2) * ((δ / 4) * Real.log (t + 4) + A) :=
          mul_le_mul_of_nonneg_left hnorm_log (by linarith)
        have h2 : (R / 2) * ((δ / 4) * Real.log (t + 4) + A) =
            ((R / 2) * (δ / 4)) * Real.log (t + 4) + (R / 2) * A := by ring
        have hlog_t4 : 0 ≤ Real.log (t + 4) := Real.log_nonneg (by linarith)
        have h3 : ((R / 2) * (δ / 4)) * Real.log (t + 4) ≤ (1 / 2 : ℝ) * Real.log (t + 4) :=
          mul_le_mul_of_nonneg_right (hR_half_δ.trans (by norm_num)) hlog_t4
        linarith
      have ht4_le : (t + 4) ^ (1 / 2 : ℝ) ≤ 2 * (1 + t) ^ (1 / 2 : ℝ) := by
        have h1 : t + 4 ≤ 4 * (1 + t) := by linarith
        calc (t + 4) ^ (1 / 2 : ℝ) ≤ (4 * (1 + t)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by linarith) h1 (by norm_num)
          _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (1 + t) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) (by linarith)
          _ = 2 * (1 + t) ^ (1 / 2 : ℝ) := by
              rw [show (4 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 4 by rw [Real.sqrt_eq_rpow],
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Complex.norm_exp]
      calc Real.exp ((z / 2) * logLFunctionChi4 s).re
          ≤ Real.exp ((1 / 2 : ℝ) * Real.log (t + 4) + (R / 2) * A) := Real.exp_le_exp.mpr hre_le
        _ = Real.exp ((R / 2) * A) * (t + 4) ^ (1 / 2 : ℝ) := by
            rw [Real.exp_add, mul_comm, Real.rpow_def_of_pos (by linarith), mul_comm (1 / 2 : ℝ)]
        _ ≤ Real.exp ((R / 2) * A) * (2 * (1 + t) ^ (1 / 2 : ℝ)) := by gcongr
        _ = (2 * Real.exp ((R / 2) * A)) * (1 + t) ^ (1 / 2 : ℝ) := by ring
        _ ≤ C * (1 + |s.im|) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hA_le_C (by positivity)


end PaperLib.AnalyticNumberTheory

end
