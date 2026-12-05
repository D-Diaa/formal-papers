/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HadamardProduct
public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeAnalytic
public import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
public import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Logarithmic derivatives and Hadamard partial fractions for Hecke L-functions

For a primitive ray class character `ψ : PrimitiveRayClassCharacter K` of a number field `K` of
degree `n = [K : ℚ]` and analytic conductor `D_ψ = N(𝔣_ψ) |d_K|`, this module applies the genus-1
Hadamard factorization to `entireHeckeL ψ` and establishes:

* `heckeZeroMult ψ ρ`: the zero multiplicity of `entireHeckeL ψ` at `ρ`, with its functional
  equation and conjugation symmetries `m_ψ(1 - ρ) = m_{ψ⁻¹}(ρ) = m_ψ(conj ρ)` and
  `m_ψ(1 - conj ρ) = m_ψ(ρ)`, and finiteness of zeros in horizontal strips (`heckeZeroFinset`).
* `re_logDeriv_entireHeckeL_eq_tsum`: the exact real-part partial-fraction identity
  `Re (ξ'/ξ(s, ψ)) = ∑' ρ, m_ψ(ρ) * Re ((s - ρ)⁻¹)` (with zero constant term).
* `norm_logDeriv_heckeGammaFactor_le`: the uniform sectorial bound on `γ_ψ'/γ_ψ(s)` in
  `-1/2 ≤ Re s ≤ 3`.
* `logDeriv_entireHeckeL_eq_logDeriv_heckeL` and `neg_re_logDeriv_heckeL_eq`: the exact relation
  between `logDeriv (entireHeckeL ψ)` and `logDeriv (heckeL ψ)` and the resulting real-part
  Hadamard identity for `-L'/L(s, ψ)` on `Re s > 1`.
* `logDeriv_heckeL_eq_neg_tsum_vonMangoldt` and `norm_logDeriv_heckeL_of_three_le_re`: the von
  Mangoldt Dirichlet series representation of `logDeriv (heckeL ψ)` on `Re s > 1` and the uniform
  bound `‖L'/L(s, ψ)‖ ≤ 4 * [K : ℚ]` on `Re s ≥ 3`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField NumberField.InfinitePlace Set Topology
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Zero multiplicities and functional/conjugation symmetries -/

/-- Zero multiplicity of `entireHeckeL ψ` at `ρ : ℂ`. -/
def heckeZeroMult (ψ : PrimitiveRayClassCharacter K) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt (entireHeckeL ψ) ρ

@[simp]
theorem heckeZeroMult_def (ψ : PrimitiveRayClassCharacter K) (ρ : ℂ) :
    heckeZeroMult ψ ρ = analyticOrderNatAt (entireHeckeL ψ) ρ := by rfl

/-- Helper: `analyticOrderAt (entireHeckeL ψ) ρ ≠ ⊤` everywhere. -/
private theorem analyticOrderAt_entireHeckeL_ne_top (ψ : PrimitiveRayClassCharacter K) (ρ : ℂ) :
    analyticOrderAt (entireHeckeL ψ) ρ ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ (entireHeckeL ψ) univ :=
    fun w _ ↦ (differentiable_entireHeckeL ψ).analyticAt w
  have hm := han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
    ⟨0, mem_univ 0, entireHeckeL_zero_ne_zero ψ⟩ (mem_univ ρ)
  rw [((differentiable_entireHeckeL ψ).analyticAt ρ).meromorphicOrderAt_eq] at hm
  intro h
  exact hm (by simp [h])

theorem heckeZeroMult_ne_zero_iff (ψ : PrimitiveRayClassCharacter K) (ρ : ℂ) :
    heckeZeroMult ψ ρ ≠ 0 ↔ entireHeckeL ψ ρ = 0 := by
  have hne := analyticOrderAt_entireHeckeL_ne_top ψ ρ
  have h0 : heckeZeroMult ψ ρ = 0 ↔ analyticOrderAt (entireHeckeL ψ) ρ = 0 := by
    rw [heckeZeroMult, analyticOrderNatAt]
    lift analyticOrderAt (entireHeckeL ψ) ρ to ℕ using hne with n
    simp
  rw [ne_eq, h0, ((differentiable_entireHeckeL ψ).analyticAt ρ).analyticOrderAt_eq_zero, not_not]

theorem re_mem_Ioo_of_heckeZeroMult_ne_zero (ψ : PrimitiveRayClassCharacter K) {ρ : ℂ}
    (hρ : heckeZeroMult ψ ρ ≠ 0) : 0 < ρ.re ∧ ρ.re < 1 :=
  re_mem_Ioo_of_entireHeckeL_eq_zero ψ ((heckeZeroMult_ne_zero_iff ψ ρ).mp hρ)

theorem heckeZeroMult_ne_zero_imp_ne_zero (ψ : PrimitiveRayClassCharacter K) {ρ : ℂ}
    (hρ : heckeZeroMult ψ ρ ≠ 0) : ρ ≠ 0 := by
  intro h0
  have := (re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hρ).1
  simp [h0] at this

/-- Conjugating argument and value preserves complex differentiability and conjugates the
derivative. -/
private theorem hasDerivAt_conj_comp_conj {g : ℂ → ℂ} {s g' : ℂ}
    (hg : HasDerivAt g g' (conj s)) :
    HasDerivAt (fun w : ℂ ↦ conj (g (conj w))) (conj g') s := by
  rw [hasDerivAt_iff_isLittleO] at hg ⊢
  rw [Asymptotics.isLittleO_iff] at hg ⊢
  intro c hc
  have hev := hg hc
  have hcont : ContinuousAt (fun w : ℂ ↦ conj w) s := Complex.continuous_conj.continuousAt
  filter_upwards [hcont.tendsto.eventually hev] with w hw
  have hl : conj (g (conj w)) - conj (g (conj s)) - (w - s) • conj g' =
      conj (g (conj w) - g (conj s) - (conj w - conj s) • g') := by
    simp only [smul_eq_mul, map_sub, map_mul, Complex.conj_conj]
  have hr : conj w - conj s = conj (w - s) := (map_sub conj w s).symm
  rw [hl, Complex.norm_conj]
  simpa only [hr, Complex.norm_conj] using hw

private theorem analyticAt_conj_comp_conj {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g (conj z)) :
    AnalyticAt ℂ (fun w : ℂ ↦ conj (g (conj w))) z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ conj (g (conj w))) (ball z r) := by
    intro s hs
    have hs' : dist (conj s) (conj z) < r := by
      rw [Metric.mem_ball, Complex.dist_eq] at hs
      rw [Complex.dist_eq, ← map_sub, Complex.norm_conj]
      exact hs
    exact (hasDerivAt_conj_comp_conj (hball hs').differentiableAt.hasDerivAt).differentiableAt
      |>.differentiableWithinAt
  exact (hdiff.analyticOnNhd isOpen_ball) z (Metric.mem_ball_self hr)

/-- Functional-equation symmetry of zero multiplicities: `m_ψ(1 - ρ) = m_{ψ⁻¹}(ρ)`. -/
theorem heckeZeroMult_one_sub (ψ : PrimitiveRayClassCharacter K) (ρ : ℂ) :
    heckeZeroMult ψ (1 - ρ) = heckeZeroMult ψ⁻¹ ρ := by
  set n := heckeZeroMult ψ (1 - ρ)
  have hord : analyticOrderAt (entireHeckeL ψ) (1 - ρ) = (n : ℕ∞) := by
    have hne := analyticOrderAt_entireHeckeL_ne_top ψ (1 - ρ)
    dsimp only [n, heckeZeroMult, analyticOrderNatAt]
    exact (ENat.natCast_toNat hne).symm
  obtain ⟨g, hg_an, hg_ne, hfev⟩ :=
    (((differentiable_entireHeckeL ψ).analyticAt (1 - ρ)).analyticOrderAt_eq_natCast).mp hord
  have hcont : ContinuousAt (fun s : ℂ ↦ 1 - s) ρ :=
    continuousAt_const.sub continuousAt_id
  have hW_ne : rootNumber ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_rootNumber]; norm_num)
  let h : ℂ → ℂ := fun s ↦ (rootNumber ψ)⁻¹ * (-1 : ℂ) ^ n * g (1 - s)
  have hh_an : AnalyticAt ℂ h ρ :=
    analyticAt_const.mul (hg_an.comp (analyticAt_const.sub analyticAt_id))
  have hh_ne : h ρ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hW_ne) (pow_ne_zero _ (by norm_num))) hg_ne
  have hev' : ∀ᶠ s in 𝓝 ρ, entireHeckeL ψ⁻¹ s = (s - ρ) ^ n • h s := by
    filter_upwards [hcont.tendsto.eventually hfev] with s hs
    have hfe := entireHeckeL_one_sub ψ s
    have hsub : 1 - s - (1 - ρ) = (-1 : ℂ) * (s - ρ) := by ring
    simp only [smul_eq_mul, h] at hs ⊢
    rw [hsub, mul_pow] at hs
    have hmul : rootNumber ψ * entireHeckeL ψ⁻¹ s = (-1 : ℂ) ^ n * (s - ρ) ^ n * g (1 - s) :=
      hfe.symm.trans hs
    have := congrArg ((rootNumber ψ)⁻¹ * ·) hmul
    simp only [← mul_assoc, inv_mul_cancel₀ hW_ne, one_mul] at this
    rw [this]
    ring
  have hord' : analyticOrderAt (entireHeckeL ψ⁻¹) ρ = (n : ℕ∞) :=
    (((differentiable_entireHeckeL ψ⁻¹).analyticAt ρ).analyticOrderAt_eq_natCast).mpr
      ⟨h, hh_an, hh_ne, hev'⟩
  rw [heckeZeroMult, analyticOrderNatAt, hord', ENat.toNat_natCast]

/-- Conjugation symmetry of zero multiplicities: `m_ψ(conj ρ) = m_{ψ⁻¹}(ρ)`. -/
theorem heckeZeroMult_conj (ψ : PrimitiveRayClassCharacter K) (ρ : ℂ) :
    heckeZeroMult ψ (conj ρ) = heckeZeroMult ψ⁻¹ ρ := by
  set n := heckeZeroMult ψ (conj ρ)
  have hord : analyticOrderAt (entireHeckeL ψ) (conj ρ) = (n : ℕ∞) := by
    have hne := analyticOrderAt_entireHeckeL_ne_top ψ (conj ρ)
    dsimp only [n, heckeZeroMult, analyticOrderNatAt]
    exact (ENat.natCast_toNat hne).symm
  obtain ⟨g, hg_an, hg_ne, hfev⟩ :=
    (((differentiable_entireHeckeL ψ).analyticAt (conj ρ)).analyticOrderAt_eq_natCast).mp hord
  have hcont : ContinuousAt (fun s : ℂ ↦ conj s) ρ := Complex.continuous_conj.continuousAt
  let h : ℂ → ℂ := fun s ↦ conj (g (conj s))
  have hh_an : AnalyticAt ℂ h ρ := analyticAt_conj_comp_conj hg_an
  have hh_ne : h ρ ≠ 0 := by simp [h, hg_ne]
  have hev' : ∀ᶠ s in 𝓝 ρ, entireHeckeL ψ⁻¹ s = (s - ρ) ^ n • h s := by
    filter_upwards [hcont.tendsto.eventually hfev] with s hs
    have hcj := conj_entireHeckeL_conj ψ s
    simp only [smul_eq_mul, h] at hs ⊢
    rw [← hcj, hs, map_mul, map_pow, map_sub, Complex.conj_conj, Complex.conj_conj]
  have hord' : analyticOrderAt (entireHeckeL ψ⁻¹) ρ = (n : ℕ∞) :=
    (((differentiable_entireHeckeL ψ⁻¹).analyticAt ρ).analyticOrderAt_eq_natCast).mpr
      ⟨h, hh_an, hh_ne, hev'⟩
  rw [heckeZeroMult, analyticOrderNatAt, hord', ENat.toNat_natCast]

/-- Combined symmetry of zero multiplicities: `m_ψ(1 - conj ρ) = m_ψ(ρ)`. -/
theorem heckeZeroMult_one_sub_conj (ψ : PrimitiveRayClassCharacter K) (ρ : ℂ) :
    heckeZeroMult ψ (1 - conj ρ) = heckeZeroMult ψ ρ := by
  rw [heckeZeroMult_one_sub, heckeZeroMult_conj, inv_inv]

/-- Finiteness of zeros of `entireHeckeL ψ` in any closed ball. -/
theorem finite_heckeZeroMult_ne_zero_norm_le (ψ : PrimitiveRayClassCharacter K) (R : ℝ) :
    {ρ : ℂ | heckeZeroMult ψ ρ ≠ 0 ∧ ‖ρ‖ ≤ R}.Finite := by
  have han : AnalyticOnNhd ℂ (entireHeckeL ψ) (closedBall (0 : ℂ) R) :=
    fun w _ ↦ (differentiable_entireHeckeL ψ).analyticAt w
  have hsub : {ρ : ℂ | heckeZeroMult ψ ρ ≠ 0 ∧ ‖ρ‖ ≤ R} ⊆
      Function.support (MeromorphicOn.divisor (entireHeckeL ψ) (closedBall (0 : ℂ) R)) := by
    intro ρ ⟨hm, hle⟩
    have hmem : ρ ∈ closedBall (0 : ℂ) R := by simpa [mem_closedBall, dist_zero_right] using hle
    rw [Function.mem_support, MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
      ((differentiable_entireHeckeL ψ).analyticAt ρ) hmem, Nat.cast_ne_zero, ← heckeZeroMult_def]
    exact hm
  exact ((MeromorphicOn.divisor (entireHeckeL ψ) (closedBall (0 : ℂ) R)).finiteSupport
    (isCompact_closedBall (0 : ℂ) R)).subset hsub

/-- Finiteness of zeros of `entireHeckeL ψ` in any horizontal strip `|ρ.im - T| ≤ R`. -/
theorem finite_heckeZeroMult_ne_zero_im_le (ψ : PrimitiveRayClassCharacter K) (T R : ℝ) :
    {ρ : ℂ | heckeZeroMult ψ ρ ≠ 0 ∧ |ρ.im - T| ≤ R}.Finite := by
  refine (finite_heckeZeroMult_ne_zero_norm_le ψ (1 + |T| + R)).subset fun ρ ⟨hm, him⟩ ↦ ?_
  refine ⟨hm, ?_⟩
  have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
  have h1 : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
  have h2 : |ρ.re| ≤ 1 := by rw [abs_of_pos hre.1]; exact hre.2.le
  have h3 : |ρ.im| ≤ |T| + R := by
    have := abs_sub_abs_le_abs_sub ρ.im T
    linarith
  linarith

/-- The finite set of all zeros of `entireHeckeL ψ` with `|ρ.im - T| ≤ R`. -/
def heckeZeroFinset (ψ : PrimitiveRayClassCharacter K) (T R : ℝ) : Finset ℂ :=
  (finite_heckeZeroMult_ne_zero_im_le ψ T R).toFinset

@[simp]
theorem mem_heckeZeroFinset (ψ : PrimitiveRayClassCharacter K) (T R : ℝ) {ρ : ℂ} :
    ρ ∈ heckeZeroFinset ψ T R ↔ heckeZeroMult ψ ρ ≠ 0 ∧ |ρ.im - T| ≤ R :=
  Set.Finite.mem_toFinset _

/-! ### 2. Hadamard partial-fraction expansion and exact real-part identity -/

theorem summable_heckeZeroMult_div_norm_sq (ψ : PrimitiveRayClassCharacter K) :
    Summable (fun ρ : ℂ ↦ (heckeZeroMult ψ ρ : ℝ) / ‖ρ‖ ^ 2) := by
  simpa only [heckeZeroMult_def, Real.rpow_two] using
    TauCeti.summable_analyticOrderNatAt_div_norm_rpow (differentiable_entireHeckeL ψ)
      (orderLE_entireHeckeL ψ) (entireHeckeL_zero_ne_zero ψ) (α := (2 : ℝ)) (by norm_num)

theorem summable_heckeZeroMult_hadamard_term (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : entireHeckeL ψ s ≠ 0) :
    Summable (fun ρ : ℂ ↦ (heckeZeroMult ψ ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹)) :=
  TauCeti.summable_hadamard_logDeriv_term (differentiable_entireHeckeL ψ)
    (orderLE_entireHeckeL ψ) (entireHeckeL_zero_ne_zero ψ) hs

theorem logDeriv_entireHeckeL_eq_hadamard (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : entireHeckeL ψ s ≠ 0) :
    logDeriv (entireHeckeL ψ) s = logDeriv (entireHeckeL ψ) 0 +
      ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹) :=
  TauCeti.logDeriv_eq_hadamard_tsum (differentiable_entireHeckeL ψ)
    (orderLE_entireHeckeL ψ) (entireHeckeL_zero_ne_zero ψ) hs

/-- `ρ ↦ m_ψ(ρ) * Re(ρ⁻¹)` is nonnegative and summable. -/
private theorem summable_heckeZeroMult_mul_re_inv (ψ : PrimitiveRayClassCharacter K) :
    Summable (fun ρ : ℂ ↦ (heckeZeroMult ψ ρ : ℝ) * (ρ⁻¹).re) := by
  refine (summable_heckeZeroMult_div_norm_sq ψ).of_nonneg_of_le (fun ρ ↦ ?_) (fun ρ ↦ ?_)
  · by_cases hm : heckeZeroMult ψ ρ = 0
    · rw [hm]; simp
    · have hre := (re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm).1
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      positivity
  · by_cases hm : heckeZeroMult ψ ρ = 0
    · rw [hm]; simp
    · have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      calc (heckeZeroMult ψ ρ : ℝ) * (ρ.re / ‖ρ‖ ^ 2)
          = ((heckeZeroMult ψ ρ : ℝ) * ρ.re) / ‖ρ‖ ^ 2 := by ring
        _ ≤ ((heckeZeroMult ψ ρ : ℝ) * 1) / ‖ρ‖ ^ 2 := by
            gcongr; exact hre.2.le
        _ = (heckeZeroMult ψ ρ : ℝ) / ‖ρ‖ ^ 2 := by ring

/-- For every `s` with `entireHeckeL ψ s ≠ 0`, `ρ ↦ m_ψ(ρ) * Re ((s - ρ)⁻¹)` is summable. -/
theorem summable_heckeZeroMult_mul_re_inv_sub (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : entireHeckeL ψ s ≠ 0) :
    Summable (fun ρ : ℂ ↦ (heckeZeroMult ψ ρ : ℝ) * ((s - ρ)⁻¹).re) := by
  have hre_had : Summable (fun ρ : ℂ ↦ ((heckeZeroMult ψ ρ : ℂ) * ((s - ρ)⁻¹ + ρ⁻¹)).re) :=
    Complex.reCLM.summable (summable_heckeZeroMult_hadamard_term ψ hs)
  have hsub := hre_had.sub (summable_heckeZeroMult_mul_re_inv ψ)
  refine hsub.congr fun ρ ↦ ?_
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.add_re]
  ring

private theorem logDeriv_entireHeckeL_one_sub (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    logDeriv (entireHeckeL ψ) (1 - s) = -logDeriv (entireHeckeL ψ⁻¹) s := by
  have hW : rootNumber ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_rootNumber]; norm_num)
  have heq : (fun w : ℂ ↦ entireHeckeL ψ (1 - w)) = fun w ↦ rootNumber ψ * entireHeckeL ψ⁻¹ w :=
    funext (entireHeckeL_one_sub ψ)
  have h1 : logDeriv (fun w : ℂ ↦ entireHeckeL ψ (1 - w)) s =
      -logDeriv (entireHeckeL ψ) (1 - s) := by
    rw [logDeriv_fun_comp (f := entireHeckeL ψ) (g := fun w : ℂ ↦ 1 - w)
      ((differentiable_entireHeckeL ψ) (1 - s))
      (differentiableAt_const _ |>.sub differentiableAt_id),
      show deriv (fun w : ℂ ↦ 1 - w) s = -1 by simp]
    ring
  have h2 : logDeriv (fun w : ℂ ↦ rootNumber ψ * entireHeckeL ψ⁻¹ w) s =
      logDeriv (entireHeckeL ψ⁻¹) s :=
    logDeriv_const_mul (f := entireHeckeL ψ⁻¹) s (rootNumber ψ) hW
  rw [heq] at h1
  linear_combination (h2.symm.trans h1)

private theorem conj_logDeriv_entireHeckeL_conj (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    conj (logDeriv (entireHeckeL ψ) (conj s)) = logDeriv (entireHeckeL ψ⁻¹) s := by
  have hd : HasDerivAt (fun w : ℂ ↦ conj (entireHeckeL ψ (conj w)))
      (conj (deriv (entireHeckeL ψ) (conj s))) s :=
    hasDerivAt_conj_comp_conj ((differentiable_entireHeckeL ψ) (conj s)).hasDerivAt
  have heq : (fun w : ℂ ↦ conj (entireHeckeL ψ (conj w))) = entireHeckeL ψ⁻¹ :=
    funext (conj_entireHeckeL_conj ψ)
  rw [heq] at hd
  rw [logDeriv_apply, logDeriv_apply, ← conj_entireHeckeL_conj ψ s, map_div₀, hd.deriv]

/-- **Exact real-part Hadamard identity for `entireHeckeL ψ`**:
`Re (ξ'/ξ(s, ψ)) = ∑' ρ, m_ψ(ρ) * Re ((s - ρ)⁻¹)` (zero constant term!). -/
theorem re_logDeriv_entireHeckeL_eq_tsum (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : entireHeckeL ψ s ≠ 0) :
    (logDeriv (entireHeckeL ψ) s).re =
      ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) * ((s - ρ)⁻¹).re := by
  -- First express `Re (ξ'/ξ(z))` as `B + ∑' ρ, m(ρ) * Re ((z - ρ)⁻¹)` for any non-zero `z`.
  set B : ℝ := (logDeriv (entireHeckeL ψ) 0).re +
    ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) * (ρ⁻¹).re
  have hform : ∀ z : ℂ, entireHeckeL ψ z ≠ 0 →
      (logDeriv (entireHeckeL ψ) z).re =
        B + ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) * ((z - ρ)⁻¹).re := by
    intro z hz
    have hhad := logDeriv_entireHeckeL_eq_hadamard ψ hz
    have hsum_term := summable_heckeZeroMult_hadamard_term ψ hz
    have hre_tsum : (∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)).re =
        ∑' ρ : ℂ, ((heckeZeroMult ψ ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)).re := by
      simpa using Complex.reCLM.map_tsum hsum_term
    have hsplit : ∑' ρ : ℂ, ((heckeZeroMult ψ ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)).re =
        (∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) * ((z - ρ)⁻¹).re) +
          ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) * (ρ⁻¹).re := by
      rw [← (summable_heckeZeroMult_mul_re_inv_sub ψ hz).tsum_add
        (summable_heckeZeroMult_mul_re_inv ψ)]
      refine tsum_congr fun ρ ↦ ?_
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        Complex.add_re]
      ring
    rw [hhad, Complex.add_re, hre_tsum, hsplit]
    dsimp only [B]
    ring
  -- Show `B = 0` by evaluating at `z = 2` and `z = -1 = 1 - conj 2`.
  have h2 : entireHeckeL ψ 2 ≠ 0 := entireHeckeL_ne_zero_of_one_le_re ψ (by norm_num)
  have hm1 : entireHeckeL ψ (-1) ≠ 0 := entireHeckeL_ne_zero_of_re_nonpos ψ (by norm_num)
  have hsym : (logDeriv (entireHeckeL ψ) (-1)).re = -(logDeriv (entireHeckeL ψ) 2).re := by
    have h1 := logDeriv_entireHeckeL_one_sub ψ 2
    have h2' := conj_logDeriv_entireHeckeL_conj ψ 2
    have h12 : (1 : ℂ) - 2 = -1 := by norm_num
    have hc2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    rw [h12] at h1
    rw [hc2] at h2'
    rw [h1, ← h2', Complex.neg_re, Complex.conj_re]
  have hsum_sym :
      (∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) * (((-1 : ℂ) - ρ)⁻¹).re) =
        -(∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) * (((2 : ℂ) - ρ)⁻¹).re) := by
    let e : ℂ ≃ ℂ :=
      { toFun := fun ρ ↦ 1 - conj ρ
        invFun := fun ρ ↦ 1 - conj ρ
        left_inv := fun ρ ↦ by simp
        right_inv := fun ρ ↦ by simp }
    rw [← Equiv.tsum_eq e, ← tsum_neg]
    refine tsum_congr fun ρ ↦ ?_
    change (heckeZeroMult ψ (1 - conj ρ) : ℝ) * (((-1 : ℂ) - (1 - conj ρ))⁻¹).re =
      -((heckeZeroMult ψ ρ : ℝ) * (((2 : ℂ) - ρ)⁻¹).re)
    rw [heckeZeroMult_one_sub_conj]
    have hinv : ((-1 : ℂ) - (1 - conj ρ))⁻¹ = -conj (((2 : ℂ) - ρ)⁻¹) := by
      rw [map_inv₀, ← inv_neg]
      congr 1
      have hc2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
      rw [map_sub, hc2]
      ring
    rw [hinv, Complex.neg_re, Complex.conj_re]
    ring
  have hB0 : B = 0 := by
    have f2 := hform 2 h2
    have fm1 := hform (-1) hm1
    linarith
  rw [hform s hs, hB0, zero_add]

/-! ### 3. Archimedean gamma factor logarithmic derivative and uniform bound -/

theorem heckeGammaFactor_ne_zero_of_ne_neg_nat (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) : heckeGammaFactor ψ s ≠ 0 := by
  have hR1 : Gammaℝ s ≠ 0 := by
    rw [ne_eq, Gammaℝ_eq_zero_iff]
    rintro ⟨n, rfl⟩
    exact hs (2 * n) (by push_cast; ring)
  have hR2 : Gammaℝ (s + 1) ≠ 0 := by
    rw [ne_eq, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hs (2 * n + 1) (by push_cast; linear_combination hn)
  have hC : Gammaℂ s ≠ 0 := by
    rw [ne_eq, Gammaℂ_eq_zero_iff]
    rintro ⟨n, rfl⟩
    exact hs n rfl
  rw [heckeGammaFactor_def]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hR1) (pow_ne_zero _ hR2)) (pow_ne_zero _ hC)

/-- Helper: `logDeriv (f ^ k) s = k * logDeriv f s` when `f s ≠ 0` and `f` is
differentiable at `s`. -/
private theorem logDeriv_fun_pow_eq {f : ℂ → ℂ} {s : ℂ} (hf_ne : f s ≠ 0)
    (hf_diff : DifferentiableAt ℂ f s) (k : ℕ) :
    logDeriv (fun z ↦ f z ^ k) s = (k : ℂ) * logDeriv f s := by
  rw [logDeriv_apply, deriv_fun_pow hf_diff k]
  by_cases hk : k = 0
  · simp [hk]
  · have hpow : f s ^ k = f s ^ (k - 1) * f s := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
    rw [logDeriv_apply, hpow]
    have hne1 : f s ^ (k - 1) ≠ 0 := pow_ne_zero _ hf_ne
    field_simp [hne1, hf_ne]

/-- Exact logarithmic derivative of `heckeGammaFactor ψ` away from `{0, -1, -2, ...}`. -/
theorem logDeriv_heckeGammaFactor (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    logDeriv (heckeGammaFactor ψ) s =
      ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) * logDeriv Gammaℝ s +
        (ψ.conductor.infinitePart.card : ℂ) * logDeriv Gammaℝ (s + 1) +
        (nrComplexPlaces K : ℂ) * logDeriv Gammaℂ s := by
  have hR1_ne : Gammaℝ s ≠ 0 := by
    rw [ne_eq, Gammaℝ_eq_zero_iff]; rintro ⟨n, rfl⟩; exact hs (2 * n) (by push_cast; ring)
  have hR2_ne : Gammaℝ (s + 1) ≠ 0 := by
    rw [ne_eq, Gammaℝ_eq_zero_iff]; rintro ⟨n, hn⟩
    exact hs (2 * n + 1) (by push_cast; linear_combination hn)
  have hC_ne : Gammaℂ s ≠ 0 := by
    rw [ne_eq, Gammaℂ_eq_zero_iff]; rintro ⟨n, rfl⟩; exact hs n rfl
  have hR1_diff : DifferentiableAt ℂ Gammaℝ s := by
    have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero hR1_ne)
    rwa [show (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ from funext fun z ↦ inv_inv _] at h
  have hR2_diff : DifferentiableAt ℂ (fun z ↦ Gammaℝ (z + 1)) s := by
    have h := ((differentiable_Gammaℝ_inv (s + 1)).inv (inv_ne_zero hR2_ne))
    rw [show (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ from funext fun z ↦ inv_inv _] at h
    exact h.comp s (differentiableAt_id.add_const 1)
  have hC_diff : DifferentiableAt ℂ Gammaℂ s := by
    have h := (differentiable_Gammaℂ_inv s).inv (inv_ne_zero hC_ne)
    rwa [show (fun z ↦ (Gammaℂ z)⁻¹)⁻¹ = Gammaℂ from funext fun z ↦ inv_inv _] at h
  set a := nrRealPlaces K - ψ.conductor.infinitePart.card
  set b := ψ.conductor.infinitePart.card
  set c := nrComplexPlaces K
  have heq : heckeGammaFactor ψ = fun z ↦
      (Gammaℝ z ^ a * Gammaℝ (z + 1) ^ b) * Gammaℂ z ^ c := funext (heckeGammaFactor_def ψ)
  rw [heq,
    logDeriv_fun_mul (f := fun z ↦ Gammaℝ z ^ a * Gammaℝ (z + 1) ^ b) (g := fun z ↦ Gammaℂ z ^ c)
      s (mul_ne_zero (pow_ne_zero _ hR1_ne) (pow_ne_zero _ hR2_ne)) (pow_ne_zero _ hC_ne)
      ((hR1_diff.pow a).mul (hR2_diff.pow b)) (hC_diff.pow c),
    logDeriv_fun_mul (f := fun z ↦ Gammaℝ z ^ a) (g := fun z ↦ Gammaℝ (z + 1) ^ b)
      s (pow_ne_zero _ hR1_ne) (pow_ne_zero _ hR2_ne) (hR1_diff.pow a) (hR2_diff.pow b),
    logDeriv_fun_pow_eq hR1_ne hR1_diff a,
    logDeriv_fun_pow_eq (f := fun z ↦ Gammaℝ (z + 1)) hR2_ne hR2_diff b,
    logDeriv_fun_pow_eq hC_ne hC_diff c]
  have hshift : logDeriv (fun z : ℂ ↦ Gammaℝ (z + 1)) s = logDeriv Gammaℝ (s + 1) := by
    have h := (differentiable_Gammaℝ_inv (s + 1)).inv (inv_ne_zero hR2_ne)
    rw [show (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ from funext fun z ↦ inv_inv _] at h
    rw [logDeriv_fun_comp (f := Gammaℝ) (g := fun z : ℂ ↦ z + 1) h
      (differentiableAt_id.add_const (1 : ℂ)),
      show deriv (fun z : ℂ ↦ z + 1) s = 1 by simp, mul_one]
  rw [hshift]

/-- Uniform bound for `Complex.digamma w` on the vertical strip `1/4 ≤ Re w ≤ 4`. -/
theorem norm_digamma_le_of_re_mem_Icc {w : ℂ} (hlo : (1 : ℝ) / 4 ≤ w.re) (hhi : w.re ≤ 4) :
    ‖Complex.digamma w‖ ≤ Real.log (|w.im| + 4) + 36 := by
  have hw_pos : 0 < w.re := by linarith
  have hw_norm_lo : (1 : ℝ) / 4 ≤ ‖w‖ := hlo.trans (Complex.re_le_norm w)
  have hw_norm_pos : 0 < ‖w‖ := by linarith
  have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    have : |w.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hw_pos.le
    linarith
  have hsec := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    (s := w) (δ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) harg
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hsec
  have hsec' : ‖Complex.digamma w - Complex.log w + (2 * w)⁻¹‖ ≤ 32 := by
    refine hsec.trans ?_
    have hsq : (1 / 16 : ℝ) ≤ ‖w‖ ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hinv : ‖(2 * w)⁻¹‖ ≤ 2 := by
    rw [norm_inv, norm_mul, Complex.norm_two, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hlog : ‖Complex.log w‖ ≤ Real.log (|w.im| + 4) + 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
    rw [Complex.log_re, Complex.log_im] at h1
    have harg_le : |w.arg| ≤ 2 := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have : |w.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hw_pos.le
      linarith
    have habs_log : |Real.log ‖w‖| ≤ Real.log (|w.im| + 4) := by
      rw [abs_le]
      constructor
      · have hle4 : (4 : ℝ) ≤ |w.im| + 4 := by linarith [abs_nonneg w.im]
        have h14 : (|w.im| + 4)⁻¹ ≤ ‖w‖ := by
          calc (|w.im| + 4)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hle4
            _ = 1 / 4 := by norm_num
            _ ≤ ‖w‖ := hw_norm_lo
        rw [← Real.log_inv]
        exact Real.log_le_log (by positivity) h14
      · have hw_hi : ‖w‖ ≤ |w.im| + 4 := by
          have := Complex.norm_le_abs_re_add_abs_im w
          rw [abs_of_pos hw_pos] at this
          linarith
        exact Real.log_le_log hw_norm_pos hw_hi
    linarith
  have htri : ‖Complex.digamma w‖ ≤
      ‖Complex.digamma w - Complex.log w + (2 * w)⁻¹‖ + ‖Complex.log w‖ + ‖(2 * w)⁻¹‖ := by
    have hdecomp : Complex.digamma w =
        (Complex.digamma w - Complex.log w + (2 * w)⁻¹) + (Complex.log w - (2 * w)⁻¹) := by ring
    calc ‖Complex.digamma w‖
        = ‖(Complex.digamma w - Complex.log w + (2 * w)⁻¹) + (Complex.log w - (2 * w)⁻¹)‖ :=
          congrArg norm hdecomp
      _ ≤ ‖Complex.digamma w - Complex.log w + (2 * w)⁻¹‖ +
            ‖Complex.log w - (2 * w)⁻¹‖ := norm_add_le _ _
      _ ≤ ‖Complex.digamma w - Complex.log w + (2 * w)⁻¹‖ +
            (‖Complex.log w‖ + ‖(2 * w)⁻¹‖) := by gcongr; exact norm_sub_le _ _
      _ = _ := by ring
  linarith

/-- Helper: `1 < Real.log 4` (since `exp 1 < 3 < 4`). -/
theorem one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact Real.exp_one_lt_d9.trans (by norm_num)

/-- Uniform bound for `logDeriv (heckeGammaFactor ψ) s` in `-1/2 ≤ Re s ≤ 3`, `s ≠ 0`. -/
theorem norm_logDeriv_heckeGammaFactor_le (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hlo : -(1 / 2 : ℝ) ≤ s.re) (hhi : s.re ≤ 3) (hs0 : s ≠ 0) :
    ‖logDeriv (heckeGammaFactor ψ) s‖ ≤
      (Module.finrank ℚ K : ℝ) * (25 * Real.log (|s.im| + 4) + ‖s‖⁻¹) := by
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n hn
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ k =>
      have hre := congrArg Complex.re hn
      simp only [Complex.neg_re, Nat.cast_add, Nat.cast_one, Complex.add_re,
        Complex.natCast_re, Complex.one_re] at hre
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have hlog4 : (1 : ℝ) < Real.log (|s.im| + 4) :=
    one_lt_log_four.trans_le (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]))
  have hlogπ : Real.log Real.pi ≤ 3 := by
    have h1 := Real.log_le_sub_one_of_pos Real.pi_pos
    linarith [Real.pi_lt_four]
  have hlog2π : Real.log (2 * Real.pi) ≤ 4 := by
    rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    linarith
  have hlogπ0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlog2π0 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  -- Bound 1: `‖logDeriv Gammaℝ s‖ ≤ 25 * log(|s.im| + 4) + ‖s‖⁻¹`.
  have hR1 : ‖logDeriv Gammaℝ s‖ ≤ 25 * Real.log (|s.im| + 4) + ‖s‖⁻¹ := by
    have hs2 : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := fun n h ↦ hs_nat (2 * n) (by push_cast; exact h)
    have hsh : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := fun n h ↦ hs2 n (by linear_combination 2 * h)
    rw [Complex.logDeriv_Gammaℝ hs2]
    have hrec := Complex.digamma_apply_add_one (s / 2) hsh
    have hdig : Complex.digamma (s / 2) / 2 =
        Complex.digamma (s / 2 + 1) / 2 - s⁻¹ := by
      have : Complex.digamma (s / 2) = Complex.digamma (s / 2 + 1) - (s / 2)⁻¹ := by
        linear_combination -hrec
      rw [this, sub_div, inv_div]
      ring
    rw [hdig]
    have hd_bd : ‖Complex.digamma (s / 2 + 1)‖ ≤ Real.log (|s.im| + 4) + 36 := by
      have h := norm_digamma_le_of_re_mem_Icc (w := s / 2 + 1)
        (by simp; linarith) (by simp; linarith)
      have him : |(s / 2 + 1).im| ≤ |s.im| := by
        simp only [Complex.add_im, Complex.one_im, add_zero, Complex.div_ofNat_im, abs_div,
          abs_two]
        linarith [abs_nonneg s.im]
      exact h.trans (by gcongr)
    calc ‖Complex.digamma (s / 2 + 1) / 2 - s⁻¹ - (Real.log Real.pi : ℂ) / 2‖
        ≤ ‖Complex.digamma (s / 2 + 1) / 2‖ + ‖s⁻¹‖ + ‖(Real.log Real.pi : ℂ) / 2‖ := by
          exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ = ‖Complex.digamma (s / 2 + 1)‖ / 2 + ‖s‖⁻¹ + Real.log Real.pi / 2 := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogπ0]
      _ ≤ (Real.log (|s.im| + 4) + 36) / 2 + ‖s‖⁻¹ + 3 / 2 := by linarith
      _ ≤ 25 * Real.log (|s.im| + 4) + ‖s‖⁻¹ := by linarith
  -- Bound 2: `‖logDeriv Gammaℝ (s + 1)‖ ≤ 25 * log(|s.im| + 4)`.
  have hR2 : ‖logDeriv Gammaℝ (s + 1)‖ ≤ 25 * Real.log (|s.im| + 4) := by
    have hs2 : ∀ n : ℕ, s + 1 ≠ -(2 * (n : ℂ)) := fun n h ↦
      hs_nat (2 * n + 1) (by push_cast; linear_combination h)
    rw [Complex.logDeriv_Gammaℝ hs2]
    have hd_bd : ‖Complex.digamma ((s + 1) / 2)‖ ≤ Real.log (|s.im| + 4) + 36 := by
      have h := norm_digamma_le_of_re_mem_Icc (w := (s + 1) / 2)
        (by simp; linarith) (by simp; linarith)
      have him : |((s + 1) / 2).im| ≤ |s.im| := by
        simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, add_zero, abs_div,
          abs_two]
        linarith [abs_nonneg s.im]
      exact h.trans (by gcongr)
    calc ‖Complex.digamma ((s + 1) / 2) / 2 - (Real.log Real.pi : ℂ) / 2‖
        ≤ ‖Complex.digamma ((s + 1) / 2) / 2‖ + ‖(Real.log Real.pi : ℂ) / 2‖ := norm_sub_le _ _
      _ = ‖Complex.digamma ((s + 1) / 2)‖ / 2 + Real.log Real.pi / 2 := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogπ0]
      _ ≤ (Real.log (|s.im| + 4) + 36) / 2 + 3 / 2 := by linarith
      _ ≤ 25 * Real.log (|s.im| + 4) := by linarith
  -- Bound 3: `‖logDeriv Gammaℂ s‖ ≤ 50 * log(|s.im| + 4) + ‖s‖⁻¹`.
  have hC : ‖logDeriv Gammaℂ s‖ ≤ 50 * Real.log (|s.im| + 4) + ‖s‖⁻¹ := by
    rw [Complex.logDeriv_Gammaℂ hs_nat]
    have hrec := Complex.digamma_apply_add_one s hs_nat
    have hdig : Complex.digamma s = Complex.digamma (s + 1) - s⁻¹ := by linear_combination -hrec
    rw [hdig]
    have hd_bd : ‖Complex.digamma (s + 1)‖ ≤ Real.log (|s.im| + 4) + 36 := by
      have h := norm_digamma_le_of_re_mem_Icc (w := s + 1)
        (by simp; linarith) (by simp; linarith)
      simpa using h
    calc ‖Complex.digamma (s + 1) - s⁻¹ - (Real.log (2 * Real.pi) : ℂ)‖
        ≤ ‖Complex.digamma (s + 1)‖ + ‖s⁻¹‖ + ‖(Real.log (2 * Real.pi) : ℂ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ = ‖Complex.digamma (s + 1)‖ + ‖s‖⁻¹ + Real.log (2 * Real.pi) := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog2π0]
      _ ≤ (Real.log (|s.im| + 4) + 36) + ‖s‖⁻¹ + 4 := by linarith
      _ ≤ 50 * Real.log (|s.im| + 4) + ‖s‖⁻¹ := by linarith
  -- Combine using `r₁ + 2 * r₂ = [K : ℚ]` and `#S ≤ r₁`.
  rw [logDeriv_heckeGammaFactor ψ hs_nat]
  have hS_le : ψ.conductor.infinitePart.card ≤ nrRealPlaces K := by
    classical
    convert Finset.card_le_univ ψ.conductor.infinitePart
  have hdeg : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcast :
      ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) +
        (ψ.conductor.infinitePart.card : ℝ) + 2 * (nrComplexPlaces K : ℝ) =
      (Module.finrank ℚ K : ℝ) := by
    have hsub : (nrRealPlaces K - ψ.conductor.infinitePart.card) +
        ψ.conductor.infinitePart.card = nrRealPlaces K := Nat.sub_add_cancel hS_le
    exact_mod_cast (by omega : (nrRealPlaces K - ψ.conductor.infinitePart.card) +
      ψ.conductor.infinitePart.card + 2 * nrComplexPlaces K = Module.finrank ℚ K)
  have hinv_le : ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) +
      (nrComplexPlaces K : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    have : (0 : ℝ) ≤ (ψ.conductor.infinitePart.card : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (nrComplexPlaces K : ℝ) := Nat.cast_nonneg _
    linarith
  calc ‖((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) * logDeriv Gammaℝ s +
        (ψ.conductor.infinitePart.card : ℂ) * logDeriv Gammaℝ (s + 1) +
        (nrComplexPlaces K : ℂ) * logDeriv Gammaℂ s‖
      ≤ ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) * ‖logDeriv Gammaℝ s‖ +
        (ψ.conductor.infinitePart.card : ℝ) * ‖logDeriv Gammaℝ (s + 1)‖ +
        (nrComplexPlaces K : ℝ) * ‖logDeriv Gammaℂ s‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        · refine (norm_add_le _ _).trans ?_
          simp only [norm_mul, Complex.norm_natCast, le_refl]
        · simp only [norm_mul, Complex.norm_natCast, le_refl]
    _ ≤ ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) *
          (25 * Real.log (|s.im| + 4) + ‖s‖⁻¹) +
        (ψ.conductor.infinitePart.card : ℝ) * (25 * Real.log (|s.im| + 4)) +
        (nrComplexPlaces K : ℝ) * (50 * Real.log (|s.im| + 4) + ‖s‖⁻¹) := by
        gcongr
    _ = (((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) +
          (ψ.conductor.infinitePart.card : ℝ) + 2 * (nrComplexPlaces K : ℝ)) *
          (25 * Real.log (|s.im| + 4)) +
        (((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) +
          (nrComplexPlaces K : ℝ)) * ‖s‖⁻¹ := by ring
    _ ≤ (Module.finrank ℚ K : ℝ) * (25 * Real.log (|s.im| + 4)) +
        (Module.finrank ℚ K : ℝ) * ‖s‖⁻¹ := by
        rw [hcast]
        gcongr
    _ = (Module.finrank ℚ K : ℝ) * (25 * Real.log (|s.im| + 4) + ‖s‖⁻¹) := by ring

/-! ### 4. Relation between `logDeriv (entireHeckeL ψ)` and `logDeriv (heckeL ψ)` -/

/-- Exact relation between `logDeriv (entireHeckeL ψ)` and `logDeriv (heckeL ψ)`. -/
theorem logDeriv_entireHeckeL_eq_logDeriv_heckeL (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : entireHeckeL ψ s ≠ 0) (hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ)) (hs1 : ψ ≠ 1 ∨ s ≠ 1) :
    logDeriv (entireHeckeL ψ) s =
      logDeriv (heckeL ψ) s +
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) +
        (Real.log (analyticConductor ψ) : ℂ) / 2 +
        logDeriv (heckeGammaFactor ψ) s := by
  have hs0 : s ≠ 0 := by simpa using hs_nat 0
  have hD_pos : (0 : ℝ) < (analyticConductor ψ : ℝ) := Nat.cast_pos.mpr (analyticConductor_pos ψ)
  have hD_ne : (analyticConductor ψ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (analyticConductor_pos ψ).ne'
  have hΓ_ne : heckeGammaFactor ψ s ≠ 0 := heckeGammaFactor_ne_zero_of_ne_neg_nat ψ hs_nat
  have hΓ_diff : DifferentiableAt ℂ (heckeGammaFactor ψ) s := by
    have h := (differentiable_inv_heckeGammaFactor ψ s).inv (inv_ne_zero hΓ_ne)
    rwa [show (fun z ↦ (heckeGammaFactor ψ z)⁻¹)⁻¹ = heckeGammaFactor ψ from
      funext fun z ↦ inv_inv _] at h
  have hDpow_ne : (analyticConductor ψ : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hD_ne h.1
  have hDpow_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (analyticConductor ψ : ℂ) ^ (z / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl hD_ne)
  have hlogD : logDeriv (fun z : ℂ ↦ (analyticConductor ψ : ℂ) ^ (z / 2)) s =
      (Real.log (analyticConductor ψ) : ℂ) / 2 := by
    rw [logDeriv_fun_comp (f := fun w : ℂ ↦ (analyticConductor ψ : ℂ) ^ w)
      (g := fun z : ℂ ↦ z / 2)
      (differentiableAt_id.const_cpow (Or.inl hD_ne)) (differentiableAt_id.div_const 2),
      logDeriv_const_cpow hD_ne, show deriv (fun z : ℂ ↦ z / 2) s = 2⁻¹ by simp [one_div],
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hD_pos.le]
    dsimp only
    rw [div_eq_mul_inv]
  have hL_diff : DifferentiableAt ℂ (heckeL ψ) s := by
    by_cases h1 : ψ = 1
    · subst h1
      exact differentiableAt_heckeL_one hs0 (hs1.resolve_left (not_not.mpr rfl))
    · exact differentiable_heckeL_of_ne_one h1 s
  have hD_inv_mul : ∀ z : ℂ, (analyticConductor ψ : ℂ) ^ (-(z / 2)) *
      (analyticConductor ψ : ℂ) ^ (z / 2) = 1 := fun z ↦ by
    rw [← Complex.cpow_add _ _ hD_ne, neg_add_cancel, Complex.cpow_zero]
  by_cases h1 : ψ = 1
  · subst h1
    have hs1' : s ≠ 1 := hs1.resolve_left (not_not.mpr rfl)
    have hL_ne : heckeL (1 : PrimitiveRayClassCharacter K) s ≠ 0 := by
      intro h0
      have := entireHeckeL_one_eq_mul_completedHeckeL (K := K) hs0 hs1'
      have hΛ0 : completedHeckeL (1 : PrimitiveRayClassCharacter K) s = 0 := by
        have hdef := heckeL_def (1 : PrimitiveRayClassCharacter K) s
        rw [h0] at hdef
        have hinvD :
            (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ^ (-(s / 2)) ≠ 0 := by
          rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hD_ne h.1
        rcases mul_eq_zero.mp hdef.symm with h | h
        · exact (mul_eq_zero.mp h).resolve_right hinvD
        · exact absurd h (inv_ne_zero hΓ_ne)
      rw [hΛ0, mul_zero] at this
      exact hs this
    have hev : entireHeckeL (1 : PrimitiveRayClassCharacter K) =ᶠ[𝓝 s]
        fun z ↦ (z * (z - 1)) * (heckeL (1 : PrimitiveRayClassCharacter K) z *
          ((analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ^ (z / 2) *
            heckeGammaFactor (1 : PrimitiveRayClassCharacter K) z)) := by
      have hmem : ({z : ℂ | z ≠ 0} ∩ ({z : ℂ | z ≠ 1} ∩
          {z : ℂ | (heckeGammaFactor (1 : PrimitiveRayClassCharacter K) z)⁻¹ ≠ 0})) ∈ 𝓝 s := by
        refine Filter.inter_mem (isOpen_ne.mem_nhds hs0)
          (Filter.inter_mem (isOpen_ne.mem_nhds hs1') ?_)
        exact ((differentiable_inv_heckeGammaFactor _).continuous.isOpen_preimage _ isOpen_ne)
          |>.mem_nhds (inv_ne_zero hΓ_ne)
      filter_upwards [hmem] with z ⟨hz0, hz1, hzΓinv⟩
      have hzΓ : heckeGammaFactor (1 : PrimitiveRayClassCharacter K) z ≠ 0 :=
        fun h ↦ hzΓinv (by simp [h])
      rw [entireHeckeL_one_eq_mul_completedHeckeL hz0 hz1, heckeL_def]
      calc z * (z - 1) * completedHeckeL 1 z
          = z * (z - 1) * (completedHeckeL 1 z *
              ((analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ^ (-(z / 2)) *
                (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ^ (z / 2)) *
              ((heckeGammaFactor 1 z)⁻¹ * heckeGammaFactor 1 z)) := by
            rw [hD_inv_mul z, inv_mul_cancel₀ hzΓ, mul_one, mul_one]
        _ = _ := by ring
    have hlog_eq : logDeriv (entireHeckeL (1 : PrimitiveRayClassCharacter K)) s =
        logDeriv (fun z ↦ (z * (z - 1)) * (heckeL (1 : PrimitiveRayClassCharacter K) z *
          ((analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ^ (z / 2) *
            heckeGammaFactor (1 : PrimitiveRayClassCharacter K) z))) s := by
      rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    have hpoly_ne : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1')
    have hpoly_diff : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z - 1)) s :=
      differentiableAt_id.mul (differentiableAt_id.sub_const 1)
    have hlog_poly : logDeriv (fun z : ℂ ↦ z * (z - 1)) s = s⁻¹ + (s - 1)⁻¹ := by
      rw [logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) s hs0
        (sub_ne_zero.mpr hs1') differentiableAt_id (differentiableAt_id.sub_const 1),
        logDeriv_apply, logDeriv_apply]
      simp [one_div]
    rw [hlog_eq,
      logDeriv_fun_mul (f := fun z : ℂ ↦ z * (z - 1))
        (g := fun z : ℂ ↦ heckeL 1 z *
          ((analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ^ (z / 2) *
            heckeGammaFactor 1 z))
        s hpoly_ne (mul_ne_zero hL_ne (mul_ne_zero hDpow_ne hΓ_ne))
        hpoly_diff (hL_diff.mul (hDpow_diff.mul hΓ_diff)),
      logDeriv_fun_mul (f := heckeL 1)
        (g := fun z : ℂ ↦ (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ^ (z / 2) *
          heckeGammaFactor 1 z)
        s hL_ne (mul_ne_zero hDpow_ne hΓ_ne) hL_diff (hDpow_diff.mul hΓ_diff),
      logDeriv_fun_mul (f := fun z : ℂ ↦
          (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ^ (z / 2))
        (g := heckeGammaFactor 1)
        s hDpow_ne hΓ_ne hDpow_diff hΓ_diff,
      hlog_poly, hlogD]
    simp only [↓reduceIte]
    ring
  · have hL_ne : heckeL ψ s ≠ 0 := by
      rw [heckeL_def, ← entireHeckeL_of_ne_one h1]
      have hinvD : (analyticConductor ψ : ℂ) ^ (-(s / 2)) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hD_ne h.1
      exact mul_ne_zero (mul_ne_zero hs hinvD) (inv_ne_zero hΓ_ne)
    have hev : entireHeckeL ψ =ᶠ[𝓝 s] fun z ↦
        heckeL ψ z * ((analyticConductor ψ : ℂ) ^ (z / 2) * heckeGammaFactor ψ z) := by
      have hmem : {z : ℂ | (heckeGammaFactor ψ z)⁻¹ ≠ 0} ∈ 𝓝 s :=
        ((differentiable_inv_heckeGammaFactor ψ).continuous.isOpen_preimage _ isOpen_ne)
          |>.mem_nhds (inv_ne_zero hΓ_ne)
      filter_upwards [hmem] with z hzΓinv
      have hzΓ : heckeGammaFactor ψ z ≠ 0 := fun h ↦ hzΓinv (by simp [h])
      rw [heckeL_def, ← entireHeckeL_of_ne_one h1]
      calc entireHeckeL ψ z
          = entireHeckeL ψ z *
              ((analyticConductor ψ : ℂ) ^ (-(z / 2)) * (analyticConductor ψ : ℂ) ^ (z / 2)) *
              ((heckeGammaFactor ψ z)⁻¹ * heckeGammaFactor ψ z) := by
            rw [hD_inv_mul z, inv_mul_cancel₀ hzΓ, mul_one, mul_one]
        _ = _ := by ring
    have hlog_eq : logDeriv (entireHeckeL ψ) s =
        logDeriv (fun z ↦ heckeL ψ z *
          ((analyticConductor ψ : ℂ) ^ (z / 2) * heckeGammaFactor ψ z)) s := by
      rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [hlog_eq,
      logDeriv_fun_mul (f := heckeL ψ)
        (g := fun z : ℂ ↦ (analyticConductor ψ : ℂ) ^ (z / 2) * heckeGammaFactor ψ z)
        s hL_ne (mul_ne_zero hDpow_ne hΓ_ne) hL_diff (hDpow_diff.mul hΓ_diff),
      logDeriv_fun_mul (f := fun z : ℂ ↦ (analyticConductor ψ : ℂ) ^ (z / 2))
        (g := heckeGammaFactor ψ)
        s hDpow_ne hΓ_ne hDpow_diff hΓ_diff, hlogD]
    simp only [h1, ↓reduceIte, add_zero]
    ring

/-- **Exact real-part Hadamard identity for `-L'/L(s, ψ)` on `Re s > 1`**:
`-Re (L'/L(s, ψ)) = 1_{ψ=1} Re(s⁻¹ + (s - 1)⁻¹) + (1/2) log D_ψ + Re(γ_ψ'/γ_ψ(s))
  - ∑' ρ, m_ψ(ρ) * Re ((s - ρ)⁻¹)`. -/
theorem neg_re_logDeriv_heckeL_eq (ψ : PrimitiveRayClassCharacter K) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (heckeL ψ) s).re =
      (@ite ℝ (ψ = 1) (Classical.propDecidable _) ((s⁻¹ + (s - 1)⁻¹).re) 0) +
        Real.log (analyticConductor ψ) / 2 +
        (logDeriv (heckeGammaFactor ψ) s).re -
        ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) * ((s - ρ)⁻¹).re := by
  have hξ_ne : entireHeckeL ψ s ≠ 0 := entireHeckeL_ne_zero_of_one_le_re ψ hs.le
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hrel := logDeriv_entireHeckeL_eq_logDeriv_heckeL ψ hξ_ne hs_nat (Or.inr hs1)
  have hre := re_logDeriv_entireHeckeL_eq_tsum ψ hξ_ne
  rw [hrel] at hre
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re] at hre
  by_cases h1 : ψ = 1
  · simp only [h1, ↓reduceIte] at hre ⊢
    linarith
  · simp only [h1, ↓reduceIte, Complex.zero_re] at hre ⊢
    linarith

/-! ### 5. Von Mangoldt series and norm bound for `logDeriv (heckeL ψ)` on `Re s ≥ 3` -/

/-- On `Re s > 1`, `logDeriv (heckeL ψ) s` equals the negated von Mangoldt Dirichlet series. -/
theorem logDeriv_heckeL_eq_neg_tsum_vonMangoldt (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : 1 < s.re) :
    logDeriv (heckeL ψ) s =
      -∑' A : (Ideal (𝓞 K))⁰,
        idealTerm K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform
          s A := by
  have hev : heckeL ψ =ᶠ[𝓝 s] heckeLSeries ψ := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact heckeL_eq_heckeLSeries ψ hz
  have hld : logDeriv (heckeL ψ) s = logDeriv (heckeLSeries ψ) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hfn : heckeLSeries ψ =
      LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.1.toIdealArithmeticFunction) :=
    funext fun z ↦ by
      rw [heckeLSeries_def, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  rw [hld, hfn, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  have habs : idealAbscissaOfAbsConv K
      ψ.character.toUnitaryIdealWeight.1.toIdealArithmeticFunction < (s.re : EReal) :=
    idealAbscissaOfAbsConv_lt_re_of_bounded
      (fun A ↦ by
        rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact ψ.character.toUnitaryIdealWeight.norm_le_one A) hs
  exact ψ.character.toUnitaryIdealWeight.1.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform habs

/-- On `Re s ≥ 3`, `‖logDeriv (heckeL ψ) s‖ ≤ 4 * [K : ℚ]`. -/
theorem norm_logDeriv_heckeL_of_three_le_re (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : 3 ≤ s.re) :
    ‖logDeriv (heckeL ψ) s‖ ≤ 4 * (Module.finrank ℚ K : ℝ) := by
  have hs1 : 1 < s.re := by linarith
  rw [logDeriv_heckeL_eq_neg_tsum_vonMangoldt ψ hs1, norm_neg]
  set f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have habs : idealAbscissaOfAbsConv K f < (s.re : EReal) :=
    idealAbscissaOfAbsConv_lt_re_of_bounded
      (fun A ↦ by
        dsimp only [f]
        rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact ψ.character.toUnitaryIdealWeight.norm_le_one A) hs1
  have hsum_vM := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform (f := f) habs
  have hsupp : Function.support (fun A : (Ideal (𝓞 K))⁰ ↦ ‖idealTerm K f.vonMangoldtTransform s A‖)
      ⊆ {A : (Ideal (𝓞 K))⁰ | IsPrimePow (A : Ideal (𝓞 K))} := by
    intro A hA
    rw [Function.mem_support, norm_ne_zero_iff, idealTerm_def, div_ne_zero_iff] at hA
    exact ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff _).mp hA.1).1
  have hle1 : ‖∑' A : (Ideal (𝓞 K))⁰, idealTerm K f.vonMangoldtTransform s A‖ ≤
      ∑' A : (Ideal (𝓞 K))⁰, ‖idealTerm K f.vonMangoldtTransform s A‖ :=
    norm_tsum_le_tsum_norm hsum_vM.norm
  have hreindex :
      ∑' A : (Ideal (𝓞 K))⁰, ‖idealTerm K f.vonMangoldtTransform s A‖ =
        ∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
          ‖idealTerm K f.vonMangoldtTransform s (P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰)‖ :=
    tsum_eq_tsum_idealPrimePower_of_support_subset hsum_vM.norm hsupp
  -- Bound the inner geometric series over `k : ℕ` by `2 * N(P)^(-2)`.
  have hinner : ∀ P : HeightOneSpectrum (𝓞 K),
      (∑' k : ℕ, ‖idealTerm K f.vonMangoldtTransform s (P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰)‖) ≤
        2 * (Ideal.absNorm P.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
    intro P
    set q : ℝ := (Ideal.absNorm P.asIdeal : ℝ)
    have hq2 : (2 : ℝ) ≤ q := two_le_absNorm_asIdeal_real P
    have hq_pos : 0 < q := by linarith
    have hterm : ∀ k : ℕ,
        ‖idealTerm K f.vonMangoldtTransform s (P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰)‖ ≤
          Real.log q * (q ^ (-(3 : ℝ))) ^ (k + 1) := by
      intro k
      have hP_prime : Prime P.asIdeal := Ideal.prime_of_isPrime P.ne_bot P.isPrime
      set P0 : (Ideal (𝓞 K))⁰ := ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
      have hpow_eq : (P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰) = P0 ^ (k + 1) :=
        Subtype.ext (by simp [P0])
      rw [idealTerm_def, hpow_eq, IdealArithmeticFunction.vonMangoldtTransform_apply_prime_pow _
        hP_prime k.succ_pos, norm_div, norm_mul]
      have hf_le : ‖f (P0 ^ (k + 1))‖ ≤ 1 := by
        dsimp only [f]
        rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact ψ.character.toUnitaryIdealWeight.norm_le_one _
      have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
      have hlog_norm : ‖(Real.log q : ℂ)‖ = Real.log q := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn]
      have habs_pow : Ideal.absNorm ((P0 ^ (k + 1) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
          Ideal.absNorm P.asIdeal ^ (k + 1) := by
        rw [SubmonoidClass.coe_pow, map_pow]
      have hden : ‖((Ideal.absNorm ((P0 ^ (k + 1) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℂ)) ^ s‖ =
          q ^ ((k + 1 : ℕ) * s.re) := by
        rw [habs_pow, Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
          Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hq_pos _),
          ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      rw [hlog_norm, hden]
      have h3_le : q ^ ((k + 1 : ℕ) * (3 : ℝ)) ≤ q ^ ((k + 1 : ℕ) * s.re) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by gcongr)
      calc ‖f (P0 ^ k.succ)‖ * Real.log q / q ^ ((k + 1 : ℕ) * s.re)
          ≤ 1 * Real.log q / q ^ ((k + 1 : ℕ) * s.re) := by gcongr
        _ ≤ Real.log q / q ^ ((k + 1 : ℕ) * (3 : ℝ)) := by
            rw [one_mul]; gcongr
        _ = Real.log q * (q ^ (-(3 : ℝ))) ^ (k + 1) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hq_pos.le, ← Real.rpow_natCast,
              ← Real.rpow_mul hq_pos.le]
            congr 2; ring
    have hr_lt : q ^ (-(3 : ℝ)) < 1 := by
      rw [Real.rpow_neg hq_pos.le]
      have : (1 : ℝ) < q ^ (3 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
      exact inv_lt_one_of_one_lt₀ this
    have hr_nn : 0 ≤ q ^ (-(3 : ℝ)) := Real.rpow_nonneg hq_pos.le _
    have hgeom : Summable (fun k : ℕ ↦ Real.log q * (q ^ (-(3 : ℝ))) ^ (k + 1)) := by
      have h1 := (summable_geometric_of_lt_one hr_nn hr_lt).mul_left (q ^ (-(3 : ℝ)))
      refine (h1.mul_left (Real.log q)).congr fun k ↦ ?_
      rw [pow_succ']
    have hgeom_eq : ∑' k : ℕ, Real.log q * (q ^ (-(3 : ℝ))) ^ (k + 1) =
        Real.log q * (q ^ (-(3 : ℝ)) * (1 - q ^ (-(3 : ℝ)))⁻¹) := by
      rw [tsum_mul_left]
      congr 1
      have hstep : (fun k : ℕ ↦ (q ^ (-(3 : ℝ))) ^ (k + 1)) =
          fun k : ℕ ↦ q ^ (-(3 : ℝ)) * (q ^ (-(3 : ℝ))) ^ k := funext fun k ↦ pow_succ' _ _
      rw [hstep, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
    have hsum_k : Summable (fun k : ℕ ↦
        ‖idealTerm K f.vonMangoldtTransform s (P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰)‖) :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    refine (hsum_k.tsum_le_tsum hterm hgeom).trans ?_
    rw [hgeom_eq]
    have hq3_ge : (8 : ℝ) ≤ q ^ (3 : ℝ) := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h8]
      exact Real.rpow_le_rpow (by norm_num) hq2 (by norm_num)
    have h1sub : (1 / 2 : ℝ) ≤ 1 - q ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg hq_pos.le]
      have : (q ^ (3 : ℝ))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq3_ge
      linarith
    have hinv_le : (1 - q ^ (-(3 : ℝ)))⁻¹ ≤ 2 := by
      have : (1 - q ^ (-(3 : ℝ)))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1sub
      linarith
    have hlog_le : Real.log q ≤ q := (Real.log_le_sub_one_of_pos hq_pos).trans (by linarith)
    calc Real.log q * (q ^ (-(3 : ℝ)) * (1 - q ^ (-(3 : ℝ)))⁻¹)
        ≤ q * (q ^ (-(3 : ℝ)) * 2) := by gcongr
      _ = 2 * (q ^ (1 : ℝ) * q ^ (-(3 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 2 * q ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hq_pos]; norm_num
  have hsum_dom : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      2 * (Ideal.absNorm P.asIdeal : ℝ) ^ (-(2 : ℝ))) :=
    (summable_absNorm_rpow_primes_of_one_lt (K := K) one_lt_two).mul_left 2
  have hsum_outer : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      ∑' k : ℕ, ‖idealTerm K f.vonMangoldtTransform s (P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰)‖) :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hinner
  calc ‖∑' A : (Ideal (𝓞 K))⁰, idealTerm K f.vonMangoldtTransform s A‖
      ≤ ∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
          ‖idealTerm K f.vonMangoldtTransform s (P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰)‖ :=
        hreindex ▸ hle1
    _ ≤ ∑' P : HeightOneSpectrum (𝓞 K), 2 * (Ideal.absNorm P.asIdeal : ℝ) ^ (-(2 : ℝ)) :=
        hsum_outer.tsum_le_tsum hinner hsum_dom
    _ = 2 * ∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-(2 : ℝ)) :=
        tsum_mul_left
    _ ≤ 2 * (2 * Module.finrank ℚ K) := by gcongr; exact tsum_absNorm_rpow_neg_two_le
    _ = 4 * (Module.finrank ℚ K : ℝ) := by ring


end TauCeti.LFunctions

end
