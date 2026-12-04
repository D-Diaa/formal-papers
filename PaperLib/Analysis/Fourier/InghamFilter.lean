module

public import PaperLib.Analysis.Fourier.InghamInequality.Upper
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Ingham Bandlimited Sub-Exponential Filter Functions

This module constructs Ingham's (1934) nonnegative, normalized, even, bandlimited filter function
$w_g \in L^1(\mathbb{R})$ for any prescribed bandwidth $g > 0$, satisfying
$w_g \ge 0$, $\int_{\mathbb{R}} w_g(t)\,\mathrm{d}t = 1$,
$\int_{\mathbb{R}} e^{-i p t} w_g(t)\,\mathrm{d}t = 0$ for $|p| > g$, and sub-exponential decay
$|w_g(t)| \le C_p \exp(-|t|^p)$ simultaneously for every $p \in (0, 1)$, under standard Lean
axioms.

## Main declarations

* `Fourier.inghamWeightSeq₀`, `Fourier.inghamWeightSeq₀_def`, `Fourier.inghamWeightConst`,
  `Fourier.inghamWeight`:
  the convergent weight sequence $1 / ((k + 2) (\log(k + 2))^2)$ and its $g$-normalized scaling.
* `Fourier.scaledTent`, `Fourier.scaledTentConv`, `Fourier.inghamFilterPartial`:
  scaled tent kernels $r^{-1} w(\xi / r)$, their iterated convolutions $G_N$, and the partial
  products $W_N(t) = \prod_{k \le N} \mathrm{sinc}(a_k t / 2)^2$.
* `Fourier.inghamFilterRaw`, `Fourier.inghamFilter`:
  the unnormalized infinite sinc-squared product and its $L^1$-normalized bandlimited filter
  `inghamFilter g`, together with `Fourier.continuous_inghamFilter`, `Fourier.inghamFilter_nonneg`,
  `Fourier.inghamFilter_even`, `Fourier.integrable_inghamFilter`, `Fourier.integral_inghamFilter`,
  `Fourier.integral_cexp_mul_inghamFilter_eq_zero`, `Fourier.fourier_inghamFilter_eq_zero`,
  `Fourier.inghamFilter_subexp_decay`, and `Fourier.inghamFilter_witness_one`.
-/

public section
noncomputable section

open Complex MeasureTheory Real Set Filter Finset
open scoped Convolution FourierTransform Topology

namespace Fourier

/-! ### 1. Convergent Weight Sequence -/

section WeightSequence

/-- Base convergent weight sequence `((k + 2) * (log (k + 2))^2)⁻¹` for Ingham's filter. -/
def inghamWeightSeq₀ (k : ℕ) : ℝ :=
  1 / (((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2)

/-- Definitional unfolding of `Fourier.inghamWeightSeq₀`. -/
theorem inghamWeightSeq₀_def (k : ℕ) :
    inghamWeightSeq₀ k =
      1 / (((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) := by rfl

private lemma log_nat_add_two_pos (k : ℕ) : 0 < Real.log ((k + 2 : ℕ) : ℝ) := by
  refine Real.log_pos ?_
  have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
  linarith

/-- Every term of `Fourier.inghamWeightSeq₀` is strictly positive. -/
theorem inghamWeightSeq₀_pos (k : ℕ) : 0 < inghamWeightSeq₀ k := by
  rw [inghamWeightSeq₀_def]
  have hk : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hlog : 0 < Real.log ((k + 2 : ℕ) : ℝ) := log_nat_add_two_pos k
  positivity

/-- Nonnegativity of `Fourier.inghamWeightSeq₀`. -/
theorem inghamWeightSeq₀_nonneg (k : ℕ) : 0 ≤ inghamWeightSeq₀ k :=
  (inghamWeightSeq₀_pos k).le

/-- The sequence `Fourier.inghamWeightSeq₀` is antitone. -/
theorem antitone_inghamWeightSeq₀ : Antitone inghamWeightSeq₀ := by
  intro m n hmn
  rw [inghamWeightSeq₀_def, inghamWeightSeq₀_def]
  have hm_ge : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
    linarith
  have hcast : ((m + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hmn 2
  have hlog_m : 0 < Real.log ((m + 2 : ℕ) : ℝ) := log_nat_add_two_pos m
  have hlog_le : Real.log ((m + 2 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hcast
  refine one_div_le_one_div_of_le (mul_pos (by linarith) (sq_pos_of_pos hlog_m)) ?_
  gcongr

/-- Summability of `Fourier.inghamWeightSeq₀` via the Cauchy condensation test. -/
theorem summable_inghamWeightSeq₀ : Summable inghamWeightSeq₀ := by
  rw [← summable_condensed_iff_of_nonneg inghamWeightSeq₀_nonneg
    (fun m n _ hmn ↦ antitone_inghamWeightSeq₀ hmn)]
  rw [← summable_nat_add_iff 1]
  have hbase : Summable (fun k : ℕ ↦ (Real.log 2)⁻¹ ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    exact ((summable_nat_add_iff 1).mpr hp).mul_left ((Real.log 2)⁻¹ ^ 2)
  refine hbase.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (inghamWeightSeq₀_nonneg _))
    fun k ↦ ?_
  set m : ℕ := k + 1
  have hm_pos : 0 < m := Nat.succ_pos k
  have h2m_ge : (2 : ℝ) ≤ (2 ^ m : ℕ) := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_pos
    exact_mod_cast this
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℕ) := by linarith
  have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ ((2 ^ m + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right _ 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_pow : (m : ℝ) * Real.log 2 ≤ Real.log ((2 ^ m + 2 : ℕ) : ℝ) := by
    have hpow_eq : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
      push_cast
      rw [Real.log_pow]
    rw [← hpow_eq]
    exact Real.log_le_log h2m_pos h2m_le
  have hmul_pos : 0 < ((2 ^ m : ℕ) : ℝ) * ((m : ℝ) * Real.log 2) ^ 2 := by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    positivity
  have hden : ((2 ^ m : ℕ) : ℝ) * ((m : ℝ) * Real.log 2) ^ 2 ≤
      ((2 ^ m + 2 : ℕ) : ℝ) * (Real.log ((2 ^ m + 2 : ℕ) : ℝ)) ^ 2 := by
    gcongr
  rw [inghamWeightSeq₀_def, mul_one_div]
  calc (2 : ℝ) ^ m / (((2 ^ m + 2 : ℕ) : ℝ) * (Real.log ((2 ^ m + 2 : ℕ) : ℝ)) ^ 2)
      ≤ (2 : ℝ) ^ m / (((2 ^ m : ℕ) : ℝ) * ((m : ℝ) * Real.log 2) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hmul_pos hden
    _ = (Real.log 2)⁻¹ ^ 2 * (((m : ℝ) ^ 2)⁻¹) := by
        have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        push_cast
        field_simp [h2m_ne, hm_ne, hlog2.ne']

/-- Total mass of the base Ingham weight sequence `Fourier.inghamWeightSeq₀`. -/
def inghamWeightConst : ℝ := ∑' k : ℕ, inghamWeightSeq₀ k

/-- Definitional unfolding of `Fourier.inghamWeightConst`. -/
theorem inghamWeightConst_def : inghamWeightConst = ∑' k : ℕ, inghamWeightSeq₀ k := by rfl

/-- The normalization constant `Fourier.inghamWeightConst` is strictly positive. -/
theorem inghamWeightConst_pos : 0 < inghamWeightConst := by
  rw [inghamWeightConst_def]
  exact lt_of_lt_of_le (inghamWeightSeq₀_pos 0)
    (summable_inghamWeightSeq₀.le_tsum 0 fun k _ ↦ inghamWeightSeq₀_nonneg k)

/-- Bandwidth-normalized weight sequence `a_k = (g / inghamWeightConst) * inghamWeightSeq₀ k`
satisfying `∑' k, inghamWeight g k = g`. -/
def inghamWeight (g : ℝ) (k : ℕ) : ℝ :=
  (g / inghamWeightConst) * inghamWeightSeq₀ k

/-- Definitional unfolding of `Fourier.inghamWeight`. -/
theorem inghamWeight_def (g : ℝ) (k : ℕ) :
    inghamWeight g k = (g / inghamWeightConst) * inghamWeightSeq₀ k := by rfl

/-- Positivity of `Fourier.inghamWeight g k` for `0 < g`. -/
theorem inghamWeight_pos {g : ℝ} (hg : 0 < g) (k : ℕ) : 0 < inghamWeight g k := by
  rw [inghamWeight_def]
  exact mul_pos (div_pos hg inghamWeightConst_pos) (inghamWeightSeq₀_pos k)

/-- Nonnegativity of `Fourier.inghamWeight g k` for `0 ≤ g`. -/
theorem inghamWeight_nonneg {g : ℝ} (hg : 0 ≤ g) (k : ℕ) : 0 ≤ inghamWeight g k := by
  rw [inghamWeight_def]
  exact mul_nonneg (div_nonneg hg inghamWeightConst_pos.le) (inghamWeightSeq₀_nonneg k)

/-- Monotonicity (antitone) of `Fourier.inghamWeight g` for `0 ≤ g`. -/
theorem antitone_inghamWeight {g : ℝ} (hg : 0 ≤ g) : Antitone (inghamWeight g) := by
  intro m n hmn
  rw [inghamWeight_def, inghamWeight_def]
  exact mul_le_mul_of_nonneg_left (antitone_inghamWeightSeq₀ hmn)
    (div_nonneg hg inghamWeightConst_pos.le)

/-- Summability and exact total sum `∑' k, inghamWeight g k = g`. -/
theorem hasSum_inghamWeight (g : ℝ) : HasSum (inghamWeight g) g := by
  have hsum : HasSum inghamWeightSeq₀ inghamWeightConst := summable_inghamWeightSeq₀.hasSum
  have hmul := hsum.mul_left (g / inghamWeightConst)
  rw [div_mul_cancel₀ _ inghamWeightConst_pos.ne'] at hmul
  exact hmul.congr_fun fun k ↦ (inghamWeight_def g k).symm

/-- Any finite partial sum of `Fourier.inghamWeight g` is at most `g` for `0 ≤ g`. -/
theorem sum_inghamWeight_le {g : ℝ} (hg : 0 ≤ g) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), inghamWeight g k ≤ g :=
  sum_le_hasSum _ (fun k _ ↦ inghamWeight_nonneg hg k) (hasSum_inghamWeight g)

/-- Square-summability of `Fourier.inghamWeight g`. -/
theorem summable_inghamWeight_sq (g : ℝ) : Summable (fun k : ℕ ↦ inghamWeight g k ^ 2) := by
  rcases le_or_gt 0 g with hg | hg
  · have hsum : Summable (inghamWeight g) := (hasSum_inghamWeight g).summable
    refine (hsum.mul_left g).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have hle : inghamWeight g k ≤ g := by
      simpa using sum_le_hasSum ({k} : Finset ℕ) (fun j _ ↦ inghamWeight_nonneg hg j)
        (hasSum_inghamWeight g)
    rw [sq, mul_comm g]
    exact mul_le_mul_of_nonneg_left hle (inghamWeight_nonneg hg k)
  · have hneg : Summable (fun k : ℕ ↦ inghamWeight (-g) k ^ 2) := by
      have hpos : 0 ≤ -g := by linarith
      have hsum : Summable (inghamWeight (-g)) := (hasSum_inghamWeight (-g)).summable
      refine (hsum.mul_left (-g)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
      have hle : inghamWeight (-g) k ≤ -g := by
        simpa using sum_le_hasSum ({k} : Finset ℕ) (fun j _ ↦ inghamWeight_nonneg hpos j)
          (hasSum_inghamWeight (-g))
      rw [sq, mul_comm (-g)]
      exact mul_le_mul_of_nonneg_left hle (inghamWeight_nonneg hpos k)
    refine hneg.congr fun k ↦ ?_
    simp [inghamWeight_def, neg_div]

/-- Strict positivity of the squared-weight sum `∑' k, inghamWeight g k ^ 2` for `0 < g`. -/
theorem tsum_inghamWeight_sq_pos {g : ℝ} (hg : 0 < g) :
    0 < ∑' k : ℕ, inghamWeight g k ^ 2 := by
  exact lt_of_lt_of_le (sq_pos_of_pos (inghamWeight_pos hg 0))
    ((summable_inghamWeight_sq g).le_tsum 0 fun _ _ ↦ sq_nonneg _)

end WeightSequence

/-! ### 2. Scaled Tent Kernel and Fourier Transform -/

section ScaledTent

/-- Scaled tent kernel `r⁻¹ * tentKernel (ξ / r)` for `r > 0`, and `0` for `r ≤ 0`. -/
def scaledTent (r ξ : ℝ) : ℝ :=
  if 0 < r then r⁻¹ * tentKernel (ξ / r) else 0

/-- Definitional unfolding of `Fourier.scaledTent`. -/
theorem scaledTent_def (r ξ : ℝ) :
    scaledTent r ξ = if 0 < r then r⁻¹ * tentKernel (ξ / r) else 0 := by rfl

/-- Evaluation of `Fourier.scaledTent` for `0 < r`. -/
@[simp]
theorem scaledTent_of_pos {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    scaledTent r ξ = r⁻¹ * tentKernel (ξ / r) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Evaluation of `Fourier.scaledTent` for `r ≤ 0`. -/
theorem scaledTent_of_nonpos {r : ℝ} (hr : r ≤ 0) (ξ : ℝ) : scaledTent r ξ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hr.not_gt

/-- Nonnegativity of `Fourier.scaledTent`. -/
theorem scaledTent_nonneg (r ξ : ℝ) : 0 ≤ scaledTent r ξ := by
  by_cases hr : 0 < r
  · rw [scaledTent_of_pos hr]
    exact mul_nonneg (inv_nonneg.mpr hr.le) (tentKernel_nonneg _)
  · rw [scaledTent_of_nonpos (not_lt.mp hr)]

/-- Evenness of `Fourier.scaledTent`. -/
theorem scaledTent_even (r ξ : ℝ) : scaledTent r (-ξ) = scaledTent r ξ := by
  by_cases hr : 0 < r
  · simp [scaledTent_of_pos hr, tentKernel_def, neg_div]
  · simp [scaledTent_of_nonpos (not_lt.mp hr)]

/-- Vanishing of `Fourier.scaledTent r ξ` when `r ≤ |ξ|`. -/
theorem scaledTent_eq_zero_of_le_abs {r ξ : ℝ} (hξ : r ≤ |ξ|) : scaledTent r ξ = 0 := by
  by_cases hr : 0 < r
  · rw [scaledTent_of_pos hr]
    have h1 : 1 ≤ |ξ / r| := by
      rw [abs_div, abs_of_pos hr, one_le_div hr]
      exact hξ
    rw [tentKernel_eq_zero_of_one_le_abs h1, mul_zero]
  · rw [scaledTent_of_nonpos (not_lt.mp hr)]

/-- Continuity of `Fourier.scaledTent r` on `ℝ`. -/
theorem continuous_scaledTent (r : ℝ) : Continuous (scaledTent r) := by
  by_cases hr : 0 < r
  · have heq : scaledTent r = fun ξ ↦ r⁻¹ * tentKernel (ξ / r) := funext (scaledTent_of_pos hr)
    rw [heq]
    exact continuous_const.mul (continuous_tentKernel.comp (continuous_id.div_const r))
  · have heq : scaledTent r = fun _ ↦ (0 : ℝ) := funext (scaledTent_of_nonpos (not_lt.mp hr))
    rw [heq]
    exact continuous_const

/-- Compact support of `Fourier.scaledTent r`. -/
theorem hasCompactSupport_scaledTent (r : ℝ) : HasCompactSupport (scaledTent r) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -max r 0) (b := max r 0)) fun ξ hξ ↦ ?_
  by_contra hmem
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
  have habs : r ≤ |ξ| := by
    rcases hmem with hlt | hgt
    · exact (le_max_left r 0).trans ((by linarith : max r 0 ≤ -ξ).trans (neg_le_abs ξ))
    · exact (le_max_left r 0).trans (hgt.le.trans (le_abs_self ξ))
  exact hξ (scaledTent_eq_zero_of_le_abs habs)

/-- Integrability of `Fourier.scaledTent r` on `ℝ`. -/
theorem integrable_scaledTent (r : ℝ) : Integrable (scaledTent r) :=
  (continuous_scaledTent r).integrable_of_hasCompactSupport (hasCompactSupport_scaledTent r)

/-- Exact Fourier transform of `Fourier.scaledTent r` against `exp (I * t * ξ)` for `0 < r`. -/
theorem integral_cexp_mul_scaledTent {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∫ ξ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) * (scaledTent r ξ : ℂ) =
      ((Real.sinc (r * t / 2) ^ 2 : ℝ) : ℂ) := by
  have hfun : (fun ξ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) * (scaledTent r ξ : ℂ)) =
      fun ξ ↦ ((r⁻¹ : ℝ) : ℂ) *
        ((fun u : ℝ ↦ Complex.exp (Complex.I * ((r * t : ℝ) : ℂ) * (u : ℂ)) *
          (tentKernel u : ℂ)) (ξ / r)) := by
    ext ξ
    rw [scaledTent_of_pos hr]
    push_cast
    have harg : Complex.I * (t : ℂ) * (ξ : ℂ) =
        Complex.I * ((r : ℂ) * (t : ℂ)) * ((ξ : ℂ) / (r : ℂ)) := by
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    rw [harg]
    ring
  rw [hfun, integral_const_mul, Measure.integral_comp_div
    (fun u : ℝ ↦ Complex.exp (Complex.I * ((r * t : ℝ) : ℂ) * (u : ℂ)) * (tentKernel u : ℂ)) r,
    Complex.real_smul, abs_of_pos hr, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
    Complex.ofReal_one, one_mul]
  have hfour := fourier_tentKernel_eq (-(r * t) / (2 * Real.pi))
  rw [Real.fourier_real_eq_integral_exp_smul] at hfour
  have hint_eq : ∫ u : ℝ,
      Complex.exp (Complex.I * ((r * t : ℝ) : ℂ) * (u : ℂ)) * (tentKernel u : ℂ) =
      ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * (-(r * t) / (2 * Real.pi))) * Complex.I) •
        (tentKernel u : ℂ) := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hint_eq, hfour]
  have hsinc : Real.pi * (-(r * t) / (2 * Real.pi)) = -(r * t / 2) := by
    field_simp [Real.pi_ne_zero]
  rw [hsinc, Real.sinc_neg]

/-- Mathlib Fourier transform of `Fourier.scaledTent r` for `0 < r`. -/
theorem fourier_scaledTent {r : ℝ} (hr : 0 < r) (ω : ℝ) :
    𝓕 (fun ξ : ℝ ↦ (scaledTent r ξ : ℂ)) ω = ((Real.sinc (Real.pi * r * ω) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : ∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * ω) * Complex.I) • (scaledTent r ξ : ℂ) =
      ∫ ξ : ℝ, Complex.exp (Complex.I * ((-2 * Real.pi * ω : ℝ) : ℂ) * (ξ : ℂ)) *
        (scaledTent r ξ : ℂ) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [heq, integral_cexp_mul_scaledTent hr]
  have harg : r * (-2 * Real.pi * ω) / 2 = -(Real.pi * r * ω) := by ring
  rw [harg, Real.sinc_neg]

/-- Unit total mass `∫ ξ, scaledTent r ξ = 1` for `0 < r`. -/
theorem integral_scaledTent {r : ℝ} (hr : 0 < r) : ∫ ξ : ℝ, scaledTent r ξ = 1 := by
  have h0 := integral_cexp_mul_scaledTent hr 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul,
    Real.sinc_zero, one_pow, Complex.ofReal_one] at h0
  rw [integral_complex_ofReal] at h0
  exact Complex.ofReal_injective h0

end ScaledTent

/-! ### 3. Partial Sinc Products and Iterated Scaled Tent Convolutions -/

section PartialAndConvolution

/-- Partial product `∏ k ∈ range (N + 1), Real.sinc (a k * t / 2) ^ 2`. -/
def inghamFilterPartial (a : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.range (N + 1), Real.sinc (a k * t / 2) ^ 2

/-- Definitional unfolding of `Fourier.inghamFilterPartial`. -/
theorem inghamFilterPartial_def (a : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    inghamFilterPartial a N t =
      ∏ k ∈ Finset.range (N + 1), Real.sinc (a k * t / 2) ^ 2 := by rfl

/-- Evaluation of `Fourier.inghamFilterPartial` at `t = 0`. -/
@[simp]
theorem inghamFilterPartial_zero_right (a : ℕ → ℝ) (N : ℕ) :
    inghamFilterPartial a N 0 = 1 := by
  simp [inghamFilterPartial_def]

/-- Evenness of `Fourier.inghamFilterPartial` in `t`. -/
theorem inghamFilterPartial_even (a : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    inghamFilterPartial a N (-t) = inghamFilterPartial a N t := by
  simp [inghamFilterPartial_def, mul_neg, neg_div]

/-- Nonnegativity of `Fourier.inghamFilterPartial`. -/
theorem inghamFilterPartial_nonneg (a : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    0 ≤ inghamFilterPartial a N t :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- Upper bound `inghamFilterPartial a N t ≤ 1`. -/
theorem inghamFilterPartial_le_one (a : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    inghamFilterPartial a N t ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun k _ ↦ ?_
  rw [sq_le_one_iff_abs_le_one]
  exact Real.abs_sinc_le_one _

/-- Antitonicity of `Fourier.inghamFilterPartial a N t` in `N`. -/
theorem inghamFilterPartial_antitone (a : ℕ → ℝ) (t : ℝ) :
    Antitone (fun N ↦ inghamFilterPartial a N t) := by
  refine antitone_nat_of_succ_le fun N ↦ ?_
  rw [inghamFilterPartial_def, inghamFilterPartial_def, Finset.prod_range_succ]
  have h1 : Real.sinc (a (N + 1) * t / 2) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    exact Real.abs_sinc_le_one _
  calc (∏ k ∈ Finset.range (N + 1), Real.sinc (a k * t / 2) ^ 2) *
        Real.sinc (a (N + 1) * t / 2) ^ 2
      ≤ (∏ k ∈ Finset.range (N + 1), Real.sinc (a k * t / 2) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    _ = ∏ k ∈ Finset.range (N + 1), Real.sinc (a k * t / 2) ^ 2 := mul_one _

/-- Pointwise domination by the `0`-th factor `Real.sinc (a 0 * t / 2) ^ 2`. -/
theorem inghamFilterPartial_le_zero (a : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    inghamFilterPartial a N t ≤ Real.sinc (a 0 * t / 2) ^ 2 := by
  have h := inghamFilterPartial_antitone a t (Nat.zero_le N)
  simpa [inghamFilterPartial_def] using h

/-- Continuity of `Fourier.inghamFilterPartial a N`. -/
theorem continuous_inghamFilterPartial (a : ℕ → ℝ) (N : ℕ) :
    Continuous (inghamFilterPartial a N) := by
  rw [show inghamFilterPartial a N =
      fun t ↦ ∏ k ∈ Finset.range (N + 1), Real.sinc (a k * t / 2) ^ 2 from
    funext (inghamFilterPartial_def a N)]
  fun_prop

private lemma integrable_sinc_sq : Integrable (fun x : ℝ ↦ Real.sinc x ^ 2) := by
  have hdom : Integrable (fun x : ℝ ↦ 2 * (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul 2
  refine hdom.mono' ((Real.continuous_sinc.pow 2).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ^ 2 ≤ 1
  · have h1 : 1 ≤ 2 * (1 + x ^ 2)⁻¹ := by
      rw [inv_eq_one_div, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      linarith
    have hs : Real.sinc x ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact Real.abs_sinc_le_one x
    exact hs.trans h1
  · push Not at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      norm_num at hx
    have hs : Real.sinc x ^ 2 ≤ (x ^ 2)⁻¹ := by
      rw [Real.sinc_of_ne_zero hx0, div_pow, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (Real.sin_sq_le_one x) (sq_nonneg x)
    have hinv : (x ^ 2)⁻¹ ≤ 2 * (1 + x ^ 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact hs.trans hinv

private lemma integrable_sinc_mul_div_two_sq {r : ℝ} (hr : r ≠ 0) :
    Integrable (fun t : ℝ ↦ Real.sinc (r * t / 2) ^ 2) := by
  have hr2 : r / 2 ≠ 0 := div_ne_zero hr two_ne_zero
  have heq : (fun t : ℝ ↦ Real.sinc (r * t / 2) ^ 2) =
      fun t : ℝ ↦ Real.sinc ((r / 2) * t) ^ 2 := by
    ext t
    ring_nf
  rw [heq]
  exact integrable_sinc_sq.comp_mul_left' hr2

/-- Integrability of `Fourier.inghamFilterPartial a N` whenever `a 0 ≠ 0`. -/
theorem integrable_inghamFilterPartial {a : ℕ → ℝ} (ha0 : a 0 ≠ 0) (N : ℕ) :
    Integrable (inghamFilterPartial a N) := by
  refine (integrable_sinc_mul_div_two_sq ha0).mono'
    (continuous_inghamFilterPartial a N).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (inghamFilterPartial_nonneg a N t)]
  exact inghamFilterPartial_le_zero a N t

/-- Iterated convolution of scaled tent kernels `scaledTent (a 0) * ... * scaledTent (a N)`. -/
def scaledTentConv (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, ξ => scaledTent (a 0) ξ
  | N + 1, ξ => ∫ η : ℝ, scaledTentConv a N (ξ - η) * scaledTent (a (N + 1)) η

/-- Base case `scaledTentConv a 0 ξ = scaledTent (a 0) ξ`. -/
theorem scaledTentConv_zero (a : ℕ → ℝ) (ξ : ℝ) :
    scaledTentConv a 0 ξ = scaledTent (a 0) ξ := by rfl

/-- Recursive convolution step for `scaledTentConv`. -/
theorem scaledTentConv_succ (a : ℕ → ℝ) (N : ℕ) (ξ : ℝ) :
    scaledTentConv a (N + 1) ξ =
      ∫ η : ℝ, scaledTentConv a N (ξ - η) * scaledTent (a (N + 1)) η := by rfl

private lemma scaledTentConv_succ_eq_convolution (a : ℕ → ℝ) (N : ℕ) :
    scaledTentConv a (N + 1) =
      scaledTentConv a N ⋆[ContinuousLinearMap.mul ℝ ℝ] scaledTent (a (N + 1)) := by
  ext ξ
  rw [scaledTentConv_succ, convolution_mul_swap]

/-- Nonnegativity of `Fourier.scaledTentConv`. -/
theorem scaledTentConv_nonneg (a : ℕ → ℝ) (N : ℕ) (ξ : ℝ) :
    0 ≤ scaledTentConv a N ξ := by
  induction N generalizing ξ with
  | zero => exact scaledTent_nonneg (a 0) ξ
  | succ N ih =>
    rw [scaledTentConv_succ]
    exact integral_nonneg fun η ↦ mul_nonneg (ih (ξ - η)) (scaledTent_nonneg (a (N + 1)) η)

/-- Vanishing of `Fourier.scaledTentConv a N ξ` outside `(-(∑ k ≤ N, max (a k) 0), ...)`. -/
theorem scaledTentConv_eq_zero_of_sum_max_le_abs (a : ℕ → ℝ) (N : ℕ) {ξ : ℝ}
    (hξ : (∑ k ∈ Finset.range (N + 1), max (a k) 0) ≤ |ξ|) :
    scaledTentConv a N ξ = 0 := by
  induction N generalizing ξ with
  | zero =>
    rw [scaledTentConv_zero]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton] at hξ
    exact scaledTent_eq_zero_of_le_abs ((le_max_left (a 0) 0).trans hξ)
  | succ N ih =>
    rw [scaledTentConv_succ]
    rw [Finset.sum_range_succ] at hξ
    refine integral_eq_zero_of_ae (.of_forall fun η ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hη : max (a (N + 1)) 0 ≤ |η|
    · rw [scaledTent_eq_zero_of_le_abs ((le_max_left _ 0).trans hη), mul_zero]
    · push Not at hη
      have hsub : (∑ k ∈ Finset.range (N + 1), max (a k) 0) ≤ |ξ - η| := by
        have htri : |ξ| - |η| ≤ |ξ - η| := abs_sub_abs_le_abs_sub ξ η
        linarith
      rw [ih hsub, zero_mul]

/-- Vanishing of `Fourier.scaledTentConv a N ξ` for `(∑ k ∈ range (N + 1), a k) ≤ |ξ|`
when `0 ≤ a k` for all `k`. -/
theorem scaledTentConv_eq_zero_of_sum_le_abs {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (N : ℕ) {ξ : ℝ}
    (hξ : (∑ k ∈ Finset.range (N + 1), a k) ≤ |ξ|) :
    scaledTentConv a N ξ = 0 := by
  refine scaledTentConv_eq_zero_of_sum_max_le_abs a N ?_
  refine (Finset.sum_le_sum fun k _ ↦ le_of_eq (max_eq_left (ha k))).trans hξ

/-- Compact support of `Fourier.scaledTentConv a N`. -/
theorem hasCompactSupport_scaledTentConv (a : ℕ → ℝ) (N : ℕ) :
    HasCompactSupport (scaledTentConv a N) := by
  set R : ℝ := ∑ k ∈ Finset.range (N + 1), max (a k) 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun ξ hξ ↦ ?_
  by_contra hmem
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
  have habs : R ≤ |ξ| := by
    rcases hmem with hlt | hgt
    · exact le_trans (by linarith) (neg_le_abs ξ)
    · exact le_trans hgt.le (le_abs_self ξ)
  exact hξ (scaledTentConv_eq_zero_of_sum_max_le_abs a N habs)

/-- Continuity of `Fourier.scaledTentConv a N`. -/
theorem continuous_scaledTentConv (a : ℕ → ℝ) (N : ℕ) :
    Continuous (scaledTentConv a N) := by
  induction N with
  | zero => exact continuous_scaledTent (a 0)
  | succ N ih =>
    rw [scaledTentConv_succ_eq_convolution]
    exact (hasCompactSupport_scaledTent (a (N + 1))).continuous_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) ih.locallyIntegrable (continuous_scaledTent (a (N + 1)))

/-- Integrability of `Fourier.scaledTentConv a N` on `ℝ`. -/
theorem integrable_scaledTentConv (a : ℕ → ℝ) (N : ℕ) :
    Integrable (scaledTentConv a N) :=
  (continuous_scaledTentConv a N).integrable_of_hasCompactSupport
    (hasCompactSupport_scaledTentConv a N)

/-- Evenness of `Fourier.scaledTentConv a N`. -/
theorem scaledTentConv_even (a : ℕ → ℝ) (N : ℕ) (ξ : ℝ) :
    scaledTentConv a N (-ξ) = scaledTentConv a N ξ := by
  induction N generalizing ξ with
  | zero => exact scaledTent_even (a 0) ξ
  | succ N ih =>
    rw [scaledTentConv_succ_eq_convolution]
    exact MeasureTheory.convolution_neg_of_neg_eq (ContinuousLinearMap.mul ℝ ℝ)
      (.of_forall ih) (.of_forall (scaledTent_even (a (N + 1))))

/-- Mathlib Fourier transform of `scaledTentConv a N`: `𝓕 (scaledTentConv a N) ω = W_N(2π ω)`. -/
theorem fourier_scaledTentConv {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (N : ℕ) (ω : ℝ) :
    𝓕 (fun ξ : ℝ ↦ (scaledTentConv a N ξ : ℂ)) ω =
      (inghamFilterPartial a N (2 * Real.pi * ω) : ℂ) := by
  induction N with
  | zero =>
    have hfun : (fun ξ : ℝ ↦ (scaledTentConv a 0 ξ : ℂ)) =
        fun ξ ↦ (scaledTent (a 0) ξ : ℂ) := by
      ext ξ
      rw [scaledTentConv_zero]
    rw [hfun, fourier_scaledTent (ha 0) ω, inghamFilterPartial_def]
    simp only [zero_add, Finset.range_one, Finset.prod_singleton, Complex.ofReal_pow]
    congr 2
    ring_nf
  | succ N ih =>
    have hconv : (fun ξ : ℝ ↦ (scaledTentConv a (N + 1) ξ : ℂ)) =
        (fun ξ : ℝ ↦ (scaledTentConv a N ξ : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (fun ξ : ℝ ↦ (scaledTent (a (N + 1)) ξ : ℂ)) := by
      ext ξ
      rw [scaledTentConv_succ, convolution_mul_swap, ← integral_complex_ofReal]
      simp only [Complex.ofReal_mul]
    have hint1 : Integrable (fun ξ : ℝ ↦ (scaledTentConv a N ξ : ℂ)) :=
      (integrable_scaledTentConv a N).ofReal
    have hint2 : Integrable (fun ξ : ℝ ↦ (scaledTent (a (N + 1)) ξ : ℂ)) :=
      (integrable_scaledTent (a (N + 1))).ofReal
    have hF := Real.fourier_mul_convolution_eq hint1 hint2 ω
    rw [hconv, hF, ih, fourier_scaledTent (ha (N + 1)) ω, ← Complex.ofReal_mul]
    congr 1
    nth_rw 2 [inghamFilterPartial_def]
    rw [Finset.prod_range_succ, ← inghamFilterPartial_def,
      show a (N + 1) * (2 * Real.pi * ω) / 2 = Real.pi * a (N + 1) * ω by ring]

/-- Fourier integral of `scaledTentConv a N` against `exp (I * t * ξ)`. -/
theorem integral_cexp_mul_scaledTentConv {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (N : ℕ) (t : ℝ) :
    ∫ ξ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) * (scaledTentConv a N ξ : ℂ) =
      (inghamFilterPartial a N t : ℂ) := by
  have hint_eq : ∫ ξ : ℝ,
      Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) * (scaledTentConv a N ξ : ℂ) =
      𝓕 (fun ξ : ℝ ↦ (scaledTentConv a N ξ : ℂ)) (-t / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hint_eq, fourier_scaledTentConv ha N (-t / (2 * Real.pi))]
  have harg : 2 * Real.pi * (-t / (2 * Real.pi)) = -t := by
    field_simp [Real.pi_ne_zero]
  rw [harg, inghamFilterPartial_even]

/-- Unit total mass `∫ ξ, scaledTentConv a N ξ = 1` when `0 < a k` for all `k`. -/
theorem integral_scaledTentConv {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (N : ℕ) :
    ∫ ξ : ℝ, scaledTentConv a N ξ = 1 := by
  have h0 := integral_cexp_mul_scaledTentConv ha N 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    inghamFilterPartial_zero_right, Complex.ofReal_one] at h0
  rw [integral_complex_ofReal] at h0
  exact Complex.ofReal_injective h0

/-- Fourier inversion for `inghamFilterPartial a N`:
`∫ t, exp (-I * p * t) * W_N(t) = 2π * G_N(-p)`. -/
theorem integral_cexp_neg_mul_inghamFilterPartial {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (N : ℕ)
    (p : ℝ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) * (inghamFilterPartial a N t : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * (scaledTentConv a N (-p) : ℂ) := by
  let f : ℝ → ℂ := fun ξ ↦ (scaledTentConv a N ξ : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (continuous_scaledTentConv a N)
  have hf_int : Integrable f := (integrable_scaledTentConv a N).ofReal
  have hF_eq : 𝓕 f = fun ω ↦ (inghamFilterPartial a N (2 * Real.pi * ω) : ℂ) :=
    funext (fourier_scaledTentConv ha N)
  have hF_int : Integrable (𝓕 f) := by
    rw [hF_eq]
    exact ((integrable_inghamFilterPartial (ha 0).ne' N).comp_mul_left' two_pi_pos.ne').ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) (-p)
  rw [Real.fourierInv_eq, hF_eq] at hinv
  have hinv_lhs : ∫ ω : ℝ, 𝐞 (inner ℝ ω (-p)) •
      (inghamFilterPartial a N (2 * Real.pi * ω) : ℂ) =
      ∫ ω : ℝ,
        (fun t : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) *
          (inghamFilterPartial a N t : ℂ)) (2 * Real.pi * ω) := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Circle.smul_def, RCLike.inner_apply, conj_trivial, Real.fourierChar_apply]
    congr 2
    push_cast
    ring
  rw [hinv_lhs, Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) *
      (inghamFilterPartial a N t : ℂ)) (2 * Real.pi),
    Complex.real_smul, abs_of_pos (inv_pos.mpr two_pi_pos)] at hinv
  have hmul := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) hinv
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ two_pi_pos.ne', Complex.ofReal_one,
    one_mul] at hmul
  exact hmul

/-- Exact finite-stage bandlimitedness of `inghamFilterPartial a N`:
the Fourier integral vanishes for `∑ k ∈ range (N + 1), a k ≤ |p|`. -/
theorem integral_cexp_neg_mul_inghamFilterPartial_eq_zero {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (N : ℕ)
    {p : ℝ} (hp : (∑ k ∈ Finset.range (N + 1), a k) ≤ |p|) :
    ∫ t : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) *
      (inghamFilterPartial a N t : ℂ) = 0 := by
  rw [integral_cexp_neg_mul_inghamFilterPartial ha N p]
  have hzero : scaledTentConv a N (-p) = 0 :=
    scaledTentConv_eq_zero_of_sum_le_abs (fun k ↦ (ha k).le) N (by rwa [abs_neg])
  rw [hzero, Complex.ofReal_zero, mul_zero]

end PartialAndConvolution

/-! ### 4. The Normalized Ingham Bandlimited Filter -/

section InghamFilterMain

/-- Unnormalized Ingham bandlimited filter `⨅ N, inghamFilterPartial (inghamWeight g) N t`
for `0 < g`, and `0` for `g ≤ 0`. -/
def inghamFilterRaw (g t : ℝ) : ℝ :=
  if 0 < g then ⨅ N : ℕ, inghamFilterPartial (inghamWeight g) N t else 0

/-- Definitional unfolding of `Fourier.inghamFilterRaw`. -/
theorem inghamFilterRaw_def (g t : ℝ) :
    inghamFilterRaw g t =
      if 0 < g then ⨅ N : ℕ, inghamFilterPartial (inghamWeight g) N t else 0 := by rfl

/-- Evaluation of `Fourier.inghamFilterRaw` for `0 < g`. -/
theorem inghamFilterRaw_of_pos {g : ℝ} (hg : 0 < g) (t : ℝ) :
    inghamFilterRaw g t = ⨅ N : ℕ, inghamFilterPartial (inghamWeight g) N t :=
  ite_eq_left_iff.mpr fun h ↦ absurd hg h

/-- Evaluation of `Fourier.inghamFilterRaw` for `g ≤ 0`. -/
theorem inghamFilterRaw_of_nonpos {g : ℝ} (hg : g ≤ 0) (t : ℝ) :
    inghamFilterRaw g t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hg.not_gt

/-- Nonnegativity of `Fourier.inghamFilterRaw`. -/
theorem inghamFilterRaw_nonneg (g t : ℝ) : 0 ≤ inghamFilterRaw g t := by
  by_cases hg : 0 < g
  · rw [inghamFilterRaw_of_pos hg]
    exact le_ciInf fun N ↦ inghamFilterPartial_nonneg (inghamWeight g) N t
  · rw [inghamFilterRaw_of_nonpos (not_lt.mp hg)]

/-- Upper bound `inghamFilterRaw g t ≤ 1`. -/
theorem inghamFilterRaw_le_one (g t : ℝ) : inghamFilterRaw g t ≤ 1 := by
  by_cases hg : 0 < g
  · rw [inghamFilterRaw_of_pos hg]
    exact (ciInf_le ⟨0, fun _ ⟨N, hN⟩ ↦ hN ▸ inghamFilterPartial_nonneg _ N t⟩ 0).trans
      (inghamFilterPartial_le_one _ 0 t)
  · rw [inghamFilterRaw_of_nonpos (not_lt.mp hg)]
    exact zero_le_one

/-- Evenness of `Fourier.inghamFilterRaw`. -/
theorem inghamFilterRaw_even (g t : ℝ) : inghamFilterRaw g (-t) = inghamFilterRaw g t := by
  by_cases hg : 0 < g
  · simp [inghamFilterRaw_of_pos hg, inghamFilterPartial_even]
  · simp [inghamFilterRaw_of_nonpos (not_lt.mp hg)]

/-- Evaluation `inghamFilterRaw g 0 = 1` for `0 < g`. -/
@[simp]
theorem inghamFilterRaw_zero {g : ℝ} (hg : 0 < g) : inghamFilterRaw g 0 = 1 := by
  rw [inghamFilterRaw_of_pos hg]
  simp

private lemma bddBelow_inghamFilterPartial (g t : ℝ) :
    BddBelow (Set.range fun N : ℕ ↦ inghamFilterPartial (inghamWeight g) N t) :=
  ⟨0, fun _ ⟨N, hN⟩ ↦ hN ▸ inghamFilterPartial_nonneg (inghamWeight g) N t⟩

/-- Pointwise convergence of the partial products to `inghamFilterRaw g t`. -/
theorem tendsto_inghamFilterPartial {g : ℝ} (hg : 0 < g) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ inghamFilterPartial (inghamWeight g) N t) atTop
      (𝓝 (inghamFilterRaw g t)) := by
  rw [inghamFilterRaw_of_pos hg]
  exact tendsto_atTop_ciInf (inghamFilterPartial_antitone (inghamWeight g) t)
    (bddBelow_inghamFilterPartial g t)

/-- Elementary quadratic lower bound `1 - x ^ 2 ≤ Real.sinc x ^ 2` for all `x : ℝ`. -/
private lemma one_sub_sq_le_sinc_sq (x : ℝ) : 1 - x ^ 2 ≤ Real.sinc x ^ 2 := by
  by_cases hx : |x| < 1
  · have hx_pi : |x| < Real.pi / 2 := by linarith [Real.two_le_pi]
    have hcos_le : 1 - x ^ 2 / 2 ≤ Real.cos x := by
      have hsub : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
        have h := Real.cos_two_mul (x / 2)
        rw [show 2 * (x / 2) = x by ring] at h
        linarith [Real.sin_sq_add_cos_sq (x / 2)]
      have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      linarith
    have hle_sinc : 1 - x ^ 2 / 2 ≤ Real.sinc x := hcos_le.trans (Real.cos_le_sinc hx_pi)
    have hnonneg : 0 ≤ 1 - x ^ 2 / 2 := by
      have hx2 : x ^ 2 < 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      linarith
    have hsq : (1 - x ^ 2 / 2) ^ 2 ≤ Real.sinc x ^ 2 :=
      pow_le_pow_left₀ hnonneg hle_sinc 2
    nlinarith [sq_nonneg (x ^ 2)]
  · have h1 : 1 ≤ x ^ 2 := by
      have hx' : 1 ≤ |x| := not_lt.mp hx
      rw [← sq_abs]
      nlinarith
    linarith [sq_nonneg (Real.sinc x)]

/-- Multipliability of the sinc-squared factors of `inghamFilterRaw`. -/
theorem multipliable_inghamFilter_factor (g t : ℝ) :
    Multipliable (fun k : ℕ ↦ Real.sinc (inghamWeight g k * t / 2) ^ 2) := by
  have hsum : Summable (fun k : ℕ ↦ ‖Real.sinc (inghamWeight g k * t / 2) ^ 2 - 1‖) := by
    have hdom : Summable (fun k : ℕ ↦ (t / 2) ^ 2 * inghamWeight g k ^ 2) :=
      (summable_inghamWeight_sq g).mul_left ((t / 2) ^ 2)
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have h1 : Real.sinc (inghamWeight g k * t / 2) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact Real.abs_sinc_le_one _
    have h2 : 1 - (inghamWeight g k * t / 2) ^ 2 ≤ Real.sinc (inghamWeight g k * t / 2) ^ 2 :=
      one_sub_sq_le_sinc_sq _
    rw [Real.norm_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    calc 1 - Real.sinc (inghamWeight g k * t / 2) ^ 2
        ≤ (inghamWeight g k * t / 2) ^ 2 := by linarith
      _ = (t / 2) ^ 2 * inghamWeight g k ^ 2 := by ring
  simpa using multipliable_one_add_of_summable hsum

/-- Exact identification `inghamFilterRaw g t = ∏' k, Real.sinc (inghamWeight g k * t / 2) ^ 2`
for `0 < g`. -/
theorem inghamFilterRaw_eq_tprod {g : ℝ} (hg : 0 < g) (t : ℝ) :
    inghamFilterRaw g t = ∏' k : ℕ, Real.sinc (inghamWeight g k * t / 2) ^ 2 := by
  have hprod : Tendsto (fun N : ℕ ↦ inghamFilterPartial (inghamWeight g) N t) atTop
      (𝓝 (∏' k : ℕ, Real.sinc (inghamWeight g k * t / 2) ^ 2)) := by
    have ht := (multipliable_inghamFilter_factor g t).hasProd.tendsto_prod_nat
    exact ht.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique (tendsto_inghamFilterPartial hg t) hprod

/-- Pointwise domination `inghamFilterRaw g t ≤ Real.sinc (inghamWeight g 0 * t / 2) ^ 2`
for `0 < g`. -/
theorem inghamFilterRaw_le_zero {g : ℝ} (hg : 0 < g) (t : ℝ) :
    inghamFilterRaw g t ≤ Real.sinc (inghamWeight g 0 * t / 2) ^ 2 := by
  rw [inghamFilterRaw_of_pos hg]
  exact (ciInf_le (bddBelow_inghamFilterPartial g t) 0).trans
    (inghamFilterPartial_le_zero (inghamWeight g) 0 t)

/-- Continuity of `Fourier.inghamFilterRaw g` on `ℝ`. -/
theorem continuous_inghamFilterRaw (g : ℝ) : Continuous (inghamFilterRaw g) := by
  by_cases hg : 0 < g
  · rw [continuous_iff_continuousAt]
    intro t₀
    set K : Set ℝ := Set.Icc (t₀ - 1) (t₀ + 1)
    set R : ℝ := |t₀| + 1
    let f : ℕ → ℝ → ℝ := fun k t ↦ Real.sinc (inghamWeight g k * t / 2) ^ 2 - 1
    let u : ℕ → ℝ := fun k ↦ (R / 2) ^ 2 * inghamWeight g k ^ 2
    have hu : Summable u := (summable_inghamWeight_sq g).mul_left ((R / 2) ^ 2)
    have hbound : ∀ᶠ k : ℕ in atTop, ∀ t ∈ K, ‖f k t‖ ≤ u k := by
      refine .of_forall fun k t ht ↦ ?_
      have htabs : |t| ≤ R := by
        rw [abs_le]
        have ht1 : t₀ - 1 ≤ t := ht.1
        have ht2 : t ≤ t₀ + 1 := ht.2
        have h1 : -|t₀| ≤ t₀ := neg_abs_le t₀
        have h2 : t₀ ≤ |t₀| := le_abs_self t₀
        exact ⟨by linarith, by linarith⟩
      have h1 : Real.sinc (inghamWeight g k * t / 2) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one]
        exact Real.abs_sinc_le_one _
      have h2 : 1 - (inghamWeight g k * t / 2) ^ 2 ≤ Real.sinc (inghamWeight g k * t / 2) ^ 2 :=
        one_sub_sq_le_sinc_sq _
      have ht2 : (t / 2) ^ 2 ≤ (R / 2) ^ 2 := by
        have : t ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs t]
          exact pow_le_pow_left₀ (abs_nonneg t) htabs 2
        linarith
      dsimp only [f, u]
      rw [Real.norm_of_nonpos (sub_nonpos.mpr h1), neg_sub]
      calc 1 - Real.sinc (inghamWeight g k * t / 2) ^ 2
          ≤ (inghamWeight g k * t / 2) ^ 2 := by linarith
        _ = (t / 2) ^ 2 * inghamWeight g k ^ 2 := by ring
        _ ≤ (R / 2) ^ 2 * inghamWeight g k ^ 2 :=
            mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)
    have hcts : ∀ k : ℕ, ContinuousOn (f k) K := fun k ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        Real.sinc (inghamWeight g k * t / 2) ^ 2 - 1).continuousOn
    have hprod := Summable.hasProdUniformlyOn_nat_one_add isCompact_Icc hu hbound hcts
    have htend : TendstoUniformlyOn
        (fun N t ↦ ∏ k ∈ Finset.range N, (1 + f k t)) (inghamFilterRaw g) atTop K := by
      refine hprod.tendstoUniformlyOn_finsetRange.congr_right fun t _ ↦ ?_
      rw [inghamFilterRaw_eq_tprod hg t]
      refine tprod_congr fun k ↦ ?_
      dsimp only [f]
      ring
    have hcontOn : ContinuousOn (inghamFilterRaw g) K :=
      htend.continuousOn (Filter.Frequently.of_forall fun N ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          ∏ k ∈ Finset.range N, (1 + f k t)).continuousOn)
    exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  · have heq : inghamFilterRaw g = fun _ ↦ (0 : ℝ) :=
      funext (inghamFilterRaw_of_nonpos (not_lt.mp hg))
    rw [heq]
    exact continuous_const

/-- Integrability of `Fourier.inghamFilterRaw g` on `ℝ`. -/
theorem integrable_inghamFilterRaw (g : ℝ) : Integrable (inghamFilterRaw g) := by
  by_cases hg : 0 < g
  · refine (integrable_sinc_mul_div_two_sq (inghamWeight_pos hg 0).ne').mono'
      (continuous_inghamFilterRaw g).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (inghamFilterRaw_nonneg g t)]
    exact inghamFilterRaw_le_zero hg t
  · have heq : inghamFilterRaw g = fun _ ↦ (0 : ℝ) :=
      funext (inghamFilterRaw_of_nonpos (not_lt.mp hg))
    rw [heq]
    exact integrable_zero ℝ ℝ volume

private lemma one_sub_sum_le_prod_one_sub (s : Finset ℕ) (c : ℕ → ℝ)
    (hc0 : ∀ k ∈ s, 0 ≤ c k) (hc1 : ∀ k ∈ s, c k ≤ 1) :
    1 - ∑ k ∈ s, c k ≤ ∏ k ∈ s, (1 - c k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks, Finset.prod_insert hks]
    have hck0 : 0 ≤ c k := hc0 k (Finset.mem_insert_self k s)
    have hck1 : c k ≤ 1 := hc1 k (Finset.mem_insert_self k s)
    have hs0 : 0 ≤ ∑ j ∈ s, c j :=
      Finset.sum_nonneg fun j hj ↦ hc0 j (Finset.mem_insert_of_mem hj)
    have ih' := ih (fun j hj ↦ hc0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hc1 j (Finset.mem_insert_of_mem hj))
    calc 1 - (c k + ∑ j ∈ s, c j)
        ≤ 1 - (c k + ∑ j ∈ s, c j) + c k * ∑ j ∈ s, c j := by
          linarith [mul_nonneg hck0 hs0]
      _ = (1 - c k) * (1 - ∑ j ∈ s, c j) := by ring
      _ ≤ (1 - c k) * ∏ j ∈ s, (1 - c j) :=
          mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hck1)

/-- Near-origin uniform lower bound for `inghamFilterRaw g`: for `0 < g`, there exists `δ > 0`
such that `1 / 2 ≤ inghamFilterRaw g t` for all `|t| ≤ δ`. -/
private lemma exists_pos_half_le_inghamFilterRaw {g : ℝ} (hg : 0 < g) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → (1 / 2 : ℝ) ≤ inghamFilterRaw g t := by
  set S₂ : ℝ := ∑' k : ℕ, inghamWeight g k ^ 2
  have hS₂ : 0 < S₂ := tsum_inghamWeight_sq_pos hg
  set δ : ℝ := (Real.sqrt S₂)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (Real.sqrt_pos.mpr hS₂)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [inghamFilterRaw_of_pos hg]
  refine le_ciInf fun N ↦ ?_
  let c : ℕ → ℝ := fun k ↦ min 1 ((inghamWeight g k * t / 2) ^ 2)
  have hprod_le : ∏ k ∈ Finset.range (N + 1), (1 - c k) ≤
      inghamFilterPartial (inghamWeight g) N t := by
    rw [inghamFilterPartial_def]
    refine Finset.prod_le_prod₀ (fun k _ ↦ sub_nonneg.mpr (min_le_left _ _)) fun k _ ↦ ?_
    by_cases hle : (inghamWeight g k * t / 2) ^ 2 ≤ 1
    · simp only [c, min_eq_right hle]
      exact one_sub_sq_le_sinc_sq _
    · push Not at hle
      simp only [c, min_eq_left hle.le, sub_self]
      exact sq_nonneg _
  have hsum_le : ∑ k ∈ Finset.range (N + 1), c k ≤ (1 / 2 : ℝ) := by
    have h1 : ∑ k ∈ Finset.range (N + 1), c k ≤
        ∑ k ∈ Finset.range (N + 1), (inghamWeight g k * t / 2) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ min_le_right _ _
    have h2 : ∑ k ∈ Finset.range (N + 1), (inghamWeight g k * t / 2) ^ 2 =
        (t / 2) ^ 2 * ∑ k ∈ Finset.range (N + 1), inghamWeight g k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h3 : ∑ k ∈ Finset.range (N + 1), inghamWeight g k ^ 2 ≤ S₂ :=
      sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) (summable_inghamWeight_sq g).hasSum
    have ht2 : (t / 2) ^ 2 ≤ δ ^ 2 / 4 := by
      have : t ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg t) ht 2
      linarith
    have hδS : δ ^ 2 * S₂ = 1 := by
      dsimp only [δ]
      rw [inv_pow, Real.sq_sqrt hS₂.le, inv_mul_cancel₀ hS₂.ne']
    calc ∑ k ∈ Finset.range (N + 1), c k
        ≤ (t / 2) ^ 2 * ∑ k ∈ Finset.range (N + 1), inghamWeight g k ^ 2 := h1.trans_eq h2
      _ ≤ (δ ^ 2 / 4) * S₂ := mul_le_mul ht2 h3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)
      _ = 1 / 4 := by linarith
      _ ≤ 1 / 2 := by norm_num
  have hlower := one_sub_sum_le_prod_one_sub (Finset.range (N + 1)) c
    (fun k _ ↦ le_min zero_le_one (sq_nonneg _)) (fun k _ ↦ min_le_left _ _)
  linarith

/-- Strict positivity of the total mass `∫ t, inghamFilterRaw g t` for `0 < g`. -/
theorem integral_inghamFilterRaw_pos {g : ℝ} (hg : 0 < g) :
    0 < ∫ t : ℝ, inghamFilterRaw g t := by
  obtain ⟨δ, hδ, hhalf⟩ := exists_pos_half_le_inghamFilterRaw hg
  have hint : Integrable (inghamFilterRaw g) := integrable_inghamFilterRaw g
  have hmono1 : ∫ t in Set.Icc (-δ) δ, (1 / 2 : ℝ) ≤
      ∫ t in Set.Icc (-δ) δ, inghamFilterRaw g t := by
    refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      hint.integrableOn measurableSet_Icc fun t ht ↦ hhalf t (abs_le.mpr ⟨ht.1, ht.2⟩)
  have hmono2 : ∫ t in Set.Icc (-δ) δ, inghamFilterRaw g t ≤ ∫ t : ℝ, inghamFilterRaw g t :=
    setIntegral_le_integral hint (.of_forall (inghamFilterRaw_nonneg g))
  have hconst : ∫ t in Set.Icc (-δ) δ, (1 / 2 : ℝ) = δ := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  linarith

/-- Bandlimitedness of `inghamFilterRaw g`: for `g < |p|`, its Fourier integral vanishes. -/
theorem integral_cexp_mul_inghamFilterRaw_eq_zero {g : ℝ} (hg : 0 < g) {p : ℝ} (hp : g < |p|) :
    ∫ t : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) * (inghamFilterRaw g t : ℂ) = 0 := by
  have hdom : Integrable (fun t : ℝ ↦ Real.sinc (inghamWeight g 0 * t / 2) ^ 2) :=
    integrable_sinc_mul_div_two_sq (inghamWeight_pos hg 0).ne'
  have hlim : Tendsto
      (fun N : ℕ ↦ ∫ t : ℝ,
        Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) *
          (inghamFilterPartial (inghamWeight g) N t : ℂ))
      atTop
      (𝓝 (∫ t : ℝ,
        Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) * (inghamFilterRaw g t : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ Real.sinc (inghamWeight g 0 * t / 2) ^ 2) ?_ hdom ?_ ?_
    · intro N
      have hc : Continuous fun t : ℝ ↦
          Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) *
            (inghamFilterPartial (inghamWeight g) N t : ℂ) :=
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ))).mul
          (Complex.continuous_ofReal.comp (continuous_inghamFilterPartial (inghamWeight g) N))
      exact hc.aestronglyMeasurable
    · intro N
      refine .of_forall fun t ↦ ?_
      have hexp : -Complex.I * (p : ℂ) * (t : ℂ) = ((-p * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (inghamFilterPartial_nonneg _ N t)]
      exact inghamFilterPartial_le_zero (inghamWeight g) N t
    · refine .of_forall fun t ↦ ?_
      exact (Continuous.tendsto (continuous_const.mul Complex.continuous_ofReal) _).comp
        (tendsto_inghamFilterPartial hg t)
  have hzero : (fun N : ℕ ↦
      ∫ t : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) *
        (inghamFilterPartial (inghamWeight g) N t : ℂ)) = fun _ ↦ 0 := by
    ext N
    exact integral_cexp_neg_mul_inghamFilterPartial_eq_zero (inghamWeight_pos hg) N
      ((sum_inghamWeight_le hg.le N).trans hp.le)
  rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Ingham's (1934) normalized nonnegative bandlimited filter function of bandwidth `g > 0`:
for `0 < g`, `inghamFilter g` is `(∫ s, inghamFilterRaw g s)⁻¹ * inghamFilterRaw g`, and `0` for
`g ≤ 0`. -/
def inghamFilter (g t : ℝ) : ℝ :=
  (∫ s : ℝ, inghamFilterRaw g s)⁻¹ * inghamFilterRaw g t

/-- Definitional unfolding of `Fourier.inghamFilter`. -/
theorem inghamFilter_def (g t : ℝ) :
    inghamFilter g t = (∫ s : ℝ, inghamFilterRaw g s)⁻¹ * inghamFilterRaw g t := by rfl

/-- Infinite-product representation of `Fourier.inghamFilter g` for `0 < g`. -/
theorem inghamFilter_eq_mul_tprod {g : ℝ} (hg : 0 < g) (t : ℝ) :
    inghamFilter g t =
      (∫ s : ℝ, inghamFilterRaw g s)⁻¹ *
        ∏' k : ℕ, Real.sinc (inghamWeight g k * t / 2) ^ 2 := by
  rw [inghamFilter_def, inghamFilterRaw_eq_tprod hg]

/-- Evaluation of `Fourier.inghamFilter` for `g ≤ 0`. -/
theorem inghamFilter_of_nonpos {g : ℝ} (hg : g ≤ 0) (t : ℝ) : inghamFilter g t = 0 := by
  rw [inghamFilter_def, inghamFilterRaw_of_nonpos hg, mul_zero]

/-- Nonnegativity of `Fourier.inghamFilter`. -/
theorem inghamFilter_nonneg (g t : ℝ) : 0 ≤ inghamFilter g t := by
  rw [inghamFilter_def]
  exact mul_nonneg (inv_nonneg.mpr (integral_nonneg (inghamFilterRaw_nonneg g)))
    (inghamFilterRaw_nonneg g t)

/-- Evenness of `Fourier.inghamFilter`. -/
theorem inghamFilter_even (g t : ℝ) : inghamFilter g (-t) = inghamFilter g t := by
  rw [inghamFilter_def, inghamFilter_def, inghamFilterRaw_even]

/-- Strict positivity of `Fourier.inghamFilter g 0` for `0 < g`. -/
theorem inghamFilter_zero_pos {g : ℝ} (hg : 0 < g) : 0 < inghamFilter g 0 := by
  rw [inghamFilter_def, inghamFilterRaw_zero hg, mul_one]
  exact inv_pos.mpr (integral_inghamFilterRaw_pos hg)

/-- Continuity of `Fourier.inghamFilter g` on `ℝ`. -/
theorem continuous_inghamFilter (g : ℝ) : Continuous (inghamFilter g) := by
  have heq : inghamFilter g = fun t ↦ (∫ s : ℝ, inghamFilterRaw g s)⁻¹ * inghamFilterRaw g t :=
    funext (inghamFilter_def g)
  rw [heq]
  exact continuous_const.mul (continuous_inghamFilterRaw g)

/-- Integrability of `Fourier.inghamFilter g` on `ℝ`. -/
theorem integrable_inghamFilter (g : ℝ) : Integrable (inghamFilter g) := by
  have heq : inghamFilter g = fun t ↦ (∫ s : ℝ, inghamFilterRaw g s)⁻¹ * inghamFilterRaw g t :=
    funext (inghamFilter_def g)
  rw [heq]
  exact (integrable_inghamFilterRaw g).const_mul _

/-- Unit normalization `∫ t, inghamFilter g t = 1` for `0 < g`. -/
theorem integral_inghamFilter {g : ℝ} (hg : 0 < g) :
    (∫ t : ℝ, inghamFilter g t) = 1 := by
  have heq : inghamFilter g = fun t ↦ (∫ s : ℝ, inghamFilterRaw g s)⁻¹ * inghamFilterRaw g t :=
    funext (inghamFilter_def g)
  rw [heq, integral_const_mul, inv_mul_cancel₀ (integral_inghamFilterRaw_pos hg).ne']

/-- Exact bandlimitedness of `inghamFilter g`: for `0 < g` and `g < |p|`,
`∫ t, exp (-I * p * t) * inghamFilter g t = 0`. -/
theorem integral_cexp_mul_inghamFilter_eq_zero {g : ℝ} (hg : 0 < g) {p : ℝ} (hp : g < |p|) :
    (∫ t : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) * (inghamFilter g t : ℂ)) = 0 := by
  have heq : (fun t : ℝ ↦
        Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) * (inghamFilter g t : ℂ)) =
      fun t : ℝ ↦ (((∫ s : ℝ, inghamFilterRaw g s)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) * (inghamFilterRaw g t : ℂ)) := by
    ext t
    rw [inghamFilter_def]
    push_cast
    ring
  rw [heq, integral_const_mul, integral_cexp_mul_inghamFilterRaw_eq_zero hg hp, mul_zero]

/-- Mathlib Fourier transform form of bandlimitedness of `inghamFilter g`:
for `0 < g` and `g / (2 * π) < |ω|`, `𝓕 (fun t ↦ (inghamFilter g t : ℂ)) ω = 0`. -/
theorem fourier_inghamFilter_eq_zero {g : ℝ} (hg : 0 < g) {ω : ℝ} (hω : g / (2 * Real.pi) < |ω|) :
    𝓕 (fun t : ℝ ↦ (inghamFilter g t : ℂ)) ω = 0 := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hp : g < |2 * Real.pi * ω| := by
    rw [abs_mul, abs_of_pos two_pi_pos]
    exact (div_lt_iff₀' two_pi_pos).mp hω
  have heq : ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * ω) * Complex.I) • (inghamFilter g t : ℂ) =
      ∫ t : ℝ, Complex.exp (-Complex.I * ((2 * Real.pi * ω : ℝ) : ℂ) * (t : ℂ)) *
        (inghamFilter g t : ℂ) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [heq]
  exact integral_cexp_mul_inghamFilter_eq_zero hg hp

end InghamFilterMain

/-! ### 5. Sub-Exponential Decay for Every `p ∈ (0, 1)` -/

section SubExponentialDecay

private lemma eventually_mul_rpow_log_le (B p : ℝ) (hB : 0 < B) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ x : ℝ, T₀ ≤ x →
      B * x ^ p * (Real.log 4 + p * Real.log x) ^ 2 ≤ x := by
  set ε : ℝ := (1 - p) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hp1) two_pos
  set δ₀ : ℝ := (Real.sqrt B)⁻¹ / 2
  have hδ₀ : 0 < δ₀ := by positivity
  have hlog_o : Real.log =o[atTop] fun x : ℝ ↦ x ^ ε := isLittleO_log_rpow_atTop hε
  have h1 : ∀ᶠ x : ℝ in atTop, p * Real.log x ≤ δ₀ * x ^ ε := by
    have hbound := hlog_o.bound (show 0 < δ₀ / p from div_pos hδ₀ hp0)
    filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hpow0 : 0 ≤ x ^ ε := Real.rpow_nonneg (by linarith) ε
    rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hpow0] at hx
    calc p * Real.log x ≤ p * ((δ₀ / p) * x ^ ε) := mul_le_mul_of_nonneg_left hx hp0.le
      _ = p * (δ₀ / p) * x ^ ε := by ring
      _ = δ₀ * x ^ ε := by rw [mul_div_cancel₀ _ hp0.ne']
  have h2 : ∀ᶠ x : ℝ in atTop, Real.log 4 ≤ δ₀ * x ^ ε := by
    have htend : Tendsto (fun x : ℝ ↦ x ^ ε) atTop atTop := tendsto_rpow_atTop hε
    have hge := htend.eventually_ge_atTop (Real.log 4 / δ₀)
    filter_upwards [hge] with x hx
    exact (div_le_iff₀' hδ₀).mp hx
  have hall : ∀ᶠ x : ℝ in atTop,
      2 ≤ x ∧ B * x ^ p * (Real.log 4 + p * Real.log x) ^ 2 ≤ x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), h1, h2] with x hx2 hx1 hxlog4
    refine ⟨hx2, ?_⟩
    have hx_pos : 0 < x := by linarith
    have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hsum_nonneg : 0 ≤ Real.log 4 + p * Real.log x := by positivity
    have hsum_le : Real.log 4 + p * Real.log x ≤ (Real.sqrt B)⁻¹ * x ^ ε := by
      have h2δ : 2 * δ₀ = (Real.sqrt B)⁻¹ := by dsimp only [δ₀]; ring
      calc Real.log 4 + p * Real.log x ≤ δ₀ * x ^ ε + δ₀ * x ^ ε := add_le_add hxlog4 hx1
        _ = (2 * δ₀) * x ^ ε := by ring
        _ = (Real.sqrt B)⁻¹ * x ^ ε := by rw [h2δ]
    have hsq_le : (Real.log 4 + p * Real.log x) ^ 2 ≤ B⁻¹ * x ^ (1 - p) := by
      have hpow_sq : (x ^ ε) ^ 2 = x ^ (1 - p) := by
        rw [← Real.rpow_natCast (x ^ ε) 2, ← Real.rpow_mul hx_pos.le]
        congr 1
        dsimp only [ε]
        norm_num
      calc (Real.log 4 + p * Real.log x) ^ 2
          ≤ ((Real.sqrt B)⁻¹ * x ^ ε) ^ 2 := pow_le_pow_left₀ hsum_nonneg hsum_le 2
        _ = ((Real.sqrt B)⁻¹) ^ 2 * (x ^ ε) ^ 2 := by ring
        _ = B⁻¹ * x ^ (1 - p) := by rw [inv_pow, Real.sq_sqrt hB.le, hpow_sq]
    calc B * x ^ p * (Real.log 4 + p * Real.log x) ^ 2
        ≤ B * x ^ p * (B⁻¹ * x ^ (1 - p)) :=
          mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hB.le (Real.rpow_nonneg hx_pos.le p))
      _ = (B * B⁻¹) * (x ^ p * x ^ (1 - p)) := by ring
      _ = 1 * x ^ (p + (1 - p)) := by rw [mul_inv_cancel₀ hB.ne', Real.rpow_add hx_pos]
      _ = x := by simp
  obtain ⟨T₀, hT₀⟩ := hall.exists_forall_of_atTop
  exact ⟨T₀, (hT₀ T₀ le_rfl).1, fun x hx ↦ (hT₀ x hx).2⟩

private lemma inghamFilterRaw_subexp_decay {g p : ℝ} (hg : 0 < g) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C > 0, ∀ t : ℝ, inghamFilterRaw g t ≤ C * Real.exp (-|t| ^ p) := by
  set A : ℝ := 2 * inghamWeightConst / g
  have hA : 0 < A := by
    have hC0 := inghamWeightConst_pos
    positivity
  set B : ℝ := 4 * Real.exp 1 * A
  have hB : 0 < B := by positivity
  obtain ⟨T₀, hT₀_ge, hT₀⟩ := eventually_mul_rpow_log_le B p hB hp0 hp1
  refine ⟨Real.exp (T₀ ^ p), Real.exp_pos _, fun t ↦ ?_⟩
  by_cases hle : |t| ≤ T₀
  · have hpow : |t| ^ p ≤ T₀ ^ p := Real.rpow_le_rpow (abs_nonneg t) hle hp0.le
    calc inghamFilterRaw g t ≤ 1 := inghamFilterRaw_le_one g t
      _ = Real.exp (T₀ ^ p) * Real.exp (-(T₀ ^ p)) := by rw [← Real.exp_add]; simp
      _ ≤ Real.exp (T₀ ^ p) * Real.exp (-|t| ^ p) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hpow)) (Real.exp_pos _).le
  · push Not at hle
    have hxp : 1 ≤ |t| ^ p := Real.one_le_rpow (by linarith) hp0.le
    set M : ℕ := Nat.ceil (|t| ^ p)
    have hM_ge : |t| ^ p ≤ (M : ℝ) := Nat.le_ceil _
    have hM_lt : (M : ℝ) < |t| ^ p + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg (abs_nonneg t) p)
    have hM_add : ((M + 2 : ℕ) : ℝ) ≤ 4 * |t| ^ p := by
      push_cast
      linarith
    have hlog_le : Real.log ((M + 2 : ℕ) : ℝ) ≤ Real.log 4 + p * Real.log |t| := by
      have ht_pos : 0 < |t| := by linarith
      have h1 : Real.log ((M + 2 : ℕ) : ℝ) ≤ Real.log (4 * |t| ^ p) :=
        Real.log_le_log (by positivity) hM_add
      have h2 : Real.log (4 * |t| ^ p) = Real.log 4 + p * Real.log |t| := by
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ht_pos p).ne',
          Real.log_rpow ht_pos p]
      exact h1.trans_eq h2
    have hprod_bound : Real.exp 1 * A * ((M + 2 : ℕ) : ℝ) *
        (Real.log ((M + 2 : ℕ) : ℝ)) ^ 2 ≤ |t| := by
      have hlog_nonneg : 0 ≤ Real.log ((M + 2 : ℕ) : ℝ) :=
        (log_nat_add_two_pos M).le
      calc Real.exp 1 * A * ((M + 2 : ℕ) : ℝ) * (Real.log ((M + 2 : ℕ) : ℝ)) ^ 2
          ≤ Real.exp 1 * A * (4 * |t| ^ p) * (Real.log 4 + p * Real.log |t|) ^ 2 := by
            gcongr
        _ = B * |t| ^ p * (Real.log 4 + p * Real.log |t|) ^ 2 := by
            dsimp only [B]; ring
        _ ≤ |t| := hT₀ |t| hle.le
    have harg_ge : ∀ k ∈ Finset.range (M + 1), Real.exp 1 ≤ |inghamWeight g k * t / 2| := by
      intro k hk
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hak : inghamWeight g M ≤ inghamWeight g k := antitone_inghamWeight hg.le hkM
      have haM_pos : 0 < inghamWeight g M := inghamWeight_pos hg M
      have hinv : Real.exp 1 ≤ inghamWeight g M * |t| / 2 := by
        have haM_eq : (inghamWeight g M)⁻¹ * 2 = A * ((M + 2 : ℕ) : ℝ) *
            (Real.log ((M + 2 : ℕ) : ℝ)) ^ 2 := by
          rw [inghamWeight_def, inghamWeightSeq₀_def]
          dsimp only [A]
          have hC0 : inghamWeightConst ≠ 0 := inghamWeightConst_pos.ne'
          have hlog0 : Real.log ((M + 2 : ℕ) : ℝ) ≠ 0 := (log_nat_add_two_pos M).ne'
          field_simp [hg.ne', hC0, hlog0]
        rw [le_div_iff₀ two_pos, ← div_le_iff₀' haM_pos, div_eq_inv_mul]
        have hmul : (inghamWeight g M)⁻¹ * (Real.exp 1 * 2) =
            Real.exp 1 * ((inghamWeight g M)⁻¹ * 2) := by ring
        rw [hmul, haM_eq, ← mul_assoc, ← mul_assoc]
        exact hprod_bound
      have hmono : inghamWeight g M * |t| / 2 ≤ |inghamWeight g k * t / 2| := by
        rw [abs_div, abs_mul, abs_two, abs_of_pos (inghamWeight_pos hg k)]
        gcongr
      exact hinv.trans hmono
    have hfac_le : ∀ k ∈ Finset.range (M + 1),
        Real.sinc (inghamWeight g k * t / 2) ^ 2 ≤ Real.exp (-2) := by
      intro k hk
      have harg := harg_ge k hk
      have hne : inghamWeight g k * t / 2 ≠ 0 := by
        have : 0 < |inghamWeight g k * t / 2| := lt_of_lt_of_le (Real.exp_pos 1) harg
        exact abs_pos.mp this
      have hsinc : |Real.sinc (inghamWeight g k * t / 2)| ≤ Real.exp (-1) := by
        rw [Real.sinc_of_ne_zero hne, abs_div]
        calc |Real.sin (inghamWeight g k * t / 2)| / |inghamWeight g k * t / 2|
            ≤ 1 / |inghamWeight g k * t / 2| :=
              div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
          _ ≤ 1 / Real.exp 1 := div_le_div_of_nonneg_left zero_le_one (Real.exp_pos 1) harg
          _ = Real.exp (-1) := by rw [one_div, Real.exp_neg]
      calc Real.sinc (inghamWeight g k * t / 2) ^ 2
          = |Real.sinc (inghamWeight g k * t / 2)| ^ 2 := (sq_abs _).symm
        _ ≤ Real.exp (-1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsinc 2
        _ = Real.exp (-2) := by rw [← Real.exp_nat_mul]; norm_num
    have hpartial : inghamFilterPartial (inghamWeight g) M t ≤ Real.exp (-|t| ^ p) := by
      rw [inghamFilterPartial_def]
      calc ∏ k ∈ Finset.range (M + 1), Real.sinc (inghamWeight g k * t / 2) ^ 2
          ≤ ∏ _ ∈ Finset.range (M + 1), Real.exp (-2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) hfac_le
        _ = Real.exp (-2) ^ (M + 1) := by simp
        _ = Real.exp (-2 * ((M : ℝ) + 1)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
        _ ≤ Real.exp (-|t| ^ p) := by
            refine Real.exp_le_exp.mpr ?_
            linarith [Real.rpow_nonneg (abs_nonneg t) p]
    have hraw : inghamFilterRaw g t ≤ Real.exp (-|t| ^ p) := by
      rw [inghamFilterRaw_of_pos hg]
      exact (ciInf_le (bddBelow_inghamFilterPartial g t) M).trans hpartial
    have hone_le : 1 ≤ Real.exp (T₀ ^ p) := Real.one_le_exp (Real.rpow_nonneg (by linarith) p)
    calc inghamFilterRaw g t ≤ 1 * Real.exp (-|t| ^ p) := by simpa using hraw
      _ ≤ Real.exp (T₀ ^ p) * Real.exp (-|t| ^ p) :=
          mul_le_mul_of_nonneg_right hone_le (Real.exp_pos _).le

/-- Universal sub-exponential decay of `Fourier.inghamFilter g` for every exponent `p ∈ (0, 1)`:
for every `g > 0` and `0 < p < 1`, there exists `C > 0` such that
`|inghamFilter g t| ≤ C * Real.exp (-|t| ^ p)` for all `t : ℝ`. -/
theorem inghamFilter_subexp_decay {g p : ℝ} (hg : 0 < g) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C > 0, ∀ t : ℝ, |inghamFilter g t| ≤ C * Real.exp (-|t| ^ p) := by
  obtain ⟨C₀, hC₀, hbound⟩ := inghamFilterRaw_subexp_decay hg hp0 hp1
  set M := (∫ s : ℝ, inghamFilterRaw g s)⁻¹
  have hM : 0 < M := inv_pos.mpr (integral_inghamFilterRaw_pos hg)
  refine ⟨M * C₀, mul_pos hM hC₀, fun t ↦ ?_⟩
  rw [abs_of_nonneg (inghamFilter_nonneg g t), inghamFilter_def]
  calc M * inghamFilterRaw g t ≤ M * (C₀ * Real.exp (-|t| ^ p)) :=
        mul_le_mul_of_nonneg_left (hbound t) hM.le
    _ = (M * C₀) * Real.exp (-|t| ^ p) := by ring

/-- Canonical joint non-vacuity witness at bandwidth `g = 1` and decay exponent `p = 1 / 2`. -/
theorem inghamFilter_witness_one :
    0 < inghamFilter 1 0 ∧ Continuous (inghamFilter 1) ∧
      (∀ t : ℝ, 0 ≤ inghamFilter 1 t) ∧
      (∫ t : ℝ, inghamFilter 1 t) = 1 ∧
      (∀ p : ℝ, 1 < |p| →
        ∫ t : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) *
          (inghamFilter 1 t : ℂ) = 0) ∧
      ∃ C > 0, ∀ t : ℝ,
        |inghamFilter 1 t| ≤ C * Real.exp (-|t| ^ (1 / 2 : ℝ)) :=
  ⟨inghamFilter_zero_pos one_pos, continuous_inghamFilter 1, inghamFilter_nonneg 1,
    integral_inghamFilter one_pos, fun _ hp ↦ integral_cexp_mul_inghamFilter_eq_zero one_pos hp,
    inghamFilter_subexp_decay one_pos (by norm_num) (by norm_num)⟩

end SubExponentialDecay

end Fourier
