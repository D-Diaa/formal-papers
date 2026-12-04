module

public import PaperLib.Analysis.Complex.BargmannFockToeplitz.HusimiDensity
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import PaperLib.Analysis.Complex.BargmannFockToeplitz.FaberKrahn
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lieb's Wehrl Entropy Inequality on the Bargmann–Fock Space

For a Gaussian scale parameter `α > 0` and an element `f : _root_.Complex.BargmannFockSpace α`,
this module defines the dimensionless Husimi overlap (Husimi Q-function)
`husimiOverlap α f z = ‖⟪fockNormKernel α z, f⟫_ℂ‖ ^ 2` and the extended-real Bargmann–Fock
Wehrl entropy
`wehrlEntropy α f = ∫⁻ z : ℂ, ENNReal.ofReal ((α / π) * Real.negMulLog (husimiOverlap α f z))`,
and proves Lieb's sharp one-dimensional Wehrl entropy lower bound
`(1 : ℝ≥0∞) ≤ wehrlEntropy α f` for every unit vector `‖f‖ = 1` under standard Lean axioms.

## Overview of the proof

1. **Husimi overlap and Wehrl entropy API**: establishes nonnegativity, the reproducing upper
   bound `husimiOverlap α f z ≤ ‖f‖ ^ 2`, scaling to `husimiDensity α f`, continuity, exact
   Gaussian overlap on normalized coherent states `fockNormKernel α w₀`, vanishing at `0`, and
   invariance of `wehrlEntropy` under unit-modulus scalar multiplication.
2. **Lieb's 1D Wehrl entropy inequality**: using the rescaled planar measure
   `ν = ENNReal.ofReal (α / π) • volume`, combines the pointwise integral identity
   `∫⁻ s in Ioc 0 1, ENNReal.ofReal (min y s / s) = ENNReal.ofReal (y + Real.negMulLog y)` for
   `y ∈ [0, 1]`, Tonelli's theorem on `ℂ × ℝ`, the Nicola–Tilli Faber–Krahn inequality
   (`PaperLib.Complex.BargmannFockSpace.setIntegral_norm_sq_le_one_sub_exp_of_norm_eq_one`) on
   each open superlevel set `Ω_s = {z | s < husimiOverlap α f z}`, the elementary convexity
   estimate `s * (1 - log s) ≤ s * a + exp (-a)`, and
   `∫⁻ s in Ioc 0 1, ENNReal.ofReal (1 - log s) = 2` to deduce `2 ≤ 1 + wehrlEntropy α f`, hence
   `(1 : ℝ≥0∞) ≤ wehrlEntropy α f`, together with the corresponding real Bochner integral lower
   bound whenever the entropy integrand is integrable.
3. **Coherent-state saturation and sharpness**: proves integrability and exact equality
   `wehrlEntropy α (fockNormKernel α w₀) = 1` for every coherent state `w₀ : ℂ` via translation
   invariance and the Gaussian second moment on `Complex.gaussianPlanarMeasure α`, deduces
   `wehrlEntropy α (fockMonomial α 0) = 1`, records
   `(1 : ℝ≥0∞) ≤ wehrlEntropy α (fockMonomial α n)` for all `n : ℕ`, and notes
   `wehrlEntropy α (0 : BargmannFockSpace α) < 1` as sharpness of the unit-norm hypothesis.

## Main declarations

- `PaperLib.Complex.BargmannFockSpace.husimiOverlap`,
  `PaperLib.Complex.BargmannFockSpace.husimiOverlap_def`,
  `PaperLib.Complex.BargmannFockSpace.husimiOverlap_apply`,
  `PaperLib.Complex.BargmannFockSpace.husimiOverlap_nonneg`,
  `PaperLib.Complex.BargmannFockSpace.husimiOverlap_le_norm_sq`,
  `PaperLib.Complex.BargmannFockSpace.husimiOverlap_le_one`,
  `PaperLib.Complex.BargmannFockSpace.mul_husimiOverlap_eq_husimiDensity`,
  `PaperLib.Complex.BargmannFockSpace.continuous_husimiOverlap`,
  `PaperLib.Complex.BargmannFockSpace.husimiOverlap_fockNormKernel`,
  `PaperLib.Complex.BargmannFockSpace.husimiOverlap_zero`
- `PaperLib.Complex.BargmannFockSpace.wehrlEntropy`,
  `PaperLib.Complex.BargmannFockSpace.wehrlEntropy_def`,
  `PaperLib.Complex.BargmannFockSpace.wehrlEntropy_zero`,
  `PaperLib.Complex.BargmannFockSpace.wehrlEntropy_smul_unit`
- `PaperLib.Complex.BargmannFockSpace.wehrlEntropy_ge_one`,
  `PaperLib.Complex.BargmannFockSpace.toReal_wehrlEntropy_eq_integral`,
  `PaperLib.Complex.BargmannFockSpace.one_le_integral_negMulLog_husimiOverlap`
- `PaperLib.Complex.BargmannFockSpace.integrable_negMulLog_husimiOverlap_fockNormKernel`,
  `PaperLib.Complex.BargmannFockSpace.wehrlEntropy_fockNormKernel`,
  `PaperLib.Complex.BargmannFockSpace.wehrlEntropy_fockMonomial_zero`,
  `PaperLib.Complex.BargmannFockSpace.wehrlEntropy_zero_lt_one`,
  `PaperLib.Complex.BargmannFockSpace.one_le_wehrlEntropy_fockMonomial`

## References

- A. Wehrl, *On the relation between classical and quantum-mechanical entropy*, Rep. Math. Phys.
  16 (1979), no. 3, 353–358. DOI: 10.1016/0034-4877(79)90070-3.
- E. H. Lieb, *Proof of an entropy conjecture of Wehrl*, Comm. Math. Phys. 62 (1978), no. 1,
  35–41. DOI: 10.1007/bf01940328.
- F. Nicola and P. Tilli, *The Faber–Krahn inequality for the short-time Fourier transform*,
  Invent. Math. 230 (2022), no. 1, 1–30. DOI: 10.1007/s00222-022-01119-8.
- K. Zhu, *Analysis on Fock Spaces*, Graduate Texts in Mathematics 263, Springer, 2012.
  DOI: 10.1007/978-1-4419-8801-0.
-/

public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Real ENNReal Topology ComplexConjugate

namespace PaperLib.Complex.BargmannFockSpace

open _root_.Complex _root_.Complex.BargmannFockSpace

/-! ### 1. Husimi Overlap and Bargmann–Fock Wehrl Entropy -/

/-- The dimensionless Husimi overlap (Husimi Q-function) `‖⟪fockNormKernel α z, f⟫_ℂ‖ ^ 2` of an
element `f : BargmannFockSpace α` at `z : ℂ`. -/
def husimiOverlap (α : ℝ) [Fact (0 < α)] (f : BargmannFockSpace α) (z : ℂ) : ℝ :=
  ‖⟪fockNormKernel α z, f⟫_ℂ‖ ^ 2

/-- The Bargmann–Fock Wehrl entropy of `f : BargmannFockSpace α` in `ℝ≥0∞`, defined as the
Lebesgue integral of `(α / π) * Real.negMulLog (husimiOverlap α f z)` against planar Lebesgue
measure. -/
def wehrlEntropy (α : ℝ) [Fact (0 < α)] (f : BargmannFockSpace α) : ℝ≥0∞ :=
  ∫⁻ z : ℂ, ENNReal.ofReal ((α / Real.pi) * Real.negMulLog (husimiOverlap α f z)) ∂volume

section WehrlTheory

variable {α : ℝ} [hα : Fact (0 < α)]

/-- Definitional equation for `PaperLib.Complex.BargmannFockSpace.husimiOverlap`. -/
theorem husimiOverlap_def (f : BargmannFockSpace α) :
    husimiOverlap α f = fun z : ℂ ↦ ‖⟪fockNormKernel α z, f⟫_ℂ‖ ^ 2 := by rfl

/-- Pointwise evaluation of `PaperLib.Complex.BargmannFockSpace.husimiOverlap`. -/
@[simp, grind =] theorem husimiOverlap_apply (f : BargmannFockSpace α) (z : ℂ) :
    husimiOverlap α f z = ‖⟪fockNormKernel α z, f⟫_ℂ‖ ^ 2 := by rfl

/-- Nonnegativity of the Husimi overlap `husimiOverlap α f z`. -/
theorem husimiOverlap_nonneg (f : BargmannFockSpace α) (z : ℂ) :
    0 ≤ husimiOverlap α f z := by
  rw [husimiOverlap_apply]
  positivity

/-- Reproducing upper bound `husimiOverlap α f z ≤ ‖f‖ ^ 2` via Cauchy–Schwarz. -/
theorem husimiOverlap_le_norm_sq (f : BargmannFockSpace α) (z : ℂ) :
    husimiOverlap α f z ≤ ‖f‖ ^ 2 := by
  rw [husimiOverlap_apply]
  have hcs : ‖⟪fockNormKernel α z, f⟫_ℂ‖ ≤ ‖f‖ := by
    calc
      ‖⟪fockNormKernel α z, f⟫_ℂ‖ ≤ ‖fockNormKernel α z‖ * ‖f‖ :=
        norm_inner_le_norm (fockNormKernel α z) f
      _ = ‖f‖ := by rw [norm_fockNormKernel, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- For `‖f‖ ≤ 1`, the Husimi overlap satisfies `husimiOverlap α f z ≤ 1`. -/
theorem husimiOverlap_le_one {f : BargmannFockSpace α} (hf : ‖f‖ ≤ 1) (z : ℂ) :
    husimiOverlap α f z ≤ 1 := by
  refine (husimiOverlap_le_norm_sq f z).trans ?_
  have h0 : 0 ≤ ‖f‖ := norm_nonneg f
  nlinarith

/-- Scaling identity relating `husimiOverlap` to `husimiDensity`. -/
theorem mul_husimiOverlap_eq_husimiDensity (f : BargmannFockSpace α) (z : ℂ) :
    (α / Real.pi) * husimiOverlap α f z = husimiDensity α f z := by
  rw [husimiOverlap_apply, ← husimiDensity_eq_mul_norm_inner_fockNormKernel_sq f z]

/-- Continuity of the Husimi overlap `husimiOverlap α f : ℂ → ℝ`. -/
theorem continuous_husimiOverlap (f : BargmannFockSpace α) :
    Continuous (husimiOverlap α f) := by
  have hpos : 0 < α := hα.out
  have hpi : 0 < Real.pi := Real.pi_pos
  have heq : husimiOverlap α f = fun z : ℂ ↦ (Real.pi / α) * husimiDensity α f z := by
    ext z
    rw [← mul_husimiOverlap_eq_husimiDensity f z]
    field_simp [hpos.ne', hpi.ne']
  rw [heq]
  exact (continuous_husimiDensity f).const_mul (Real.pi / α)

/-- Exact Gaussian overlap of a normalized coherent state `fockNormKernel α w₀`. -/
theorem husimiOverlap_fockNormKernel (w₀ z : ℂ) :
    husimiOverlap α (fockNormKernel α w₀) z = Real.exp (-α * ‖z - w₀‖ ^ 2) := by
  rw [husimiOverlap_apply, norm_inner_fockNormKernel, ← Real.exp_nat_mul, Nat.cast_ofNat]
  congr 1
  ring

/-- The Husimi overlap of `0 : BargmannFockSpace α` vanishes identically. -/
theorem husimiOverlap_zero (z : ℂ) : husimiOverlap α (0 : BargmannFockSpace α) z = 0 := by
  simp

/-- Definitional equation for `PaperLib.Complex.BargmannFockSpace.wehrlEntropy`. -/
theorem wehrlEntropy_def (f : BargmannFockSpace α) :
    wehrlEntropy α f =
      ∫⁻ z : ℂ, ENNReal.ofReal ((α / Real.pi) * Real.negMulLog (husimiOverlap α f z)) ∂volume := by
  rfl

/-- The Wehrl entropy of `0 : BargmannFockSpace α` is `0`. -/
theorem wehrlEntropy_zero : wehrlEntropy α (0 : BargmannFockSpace α) = 0 := by
  rw [wehrlEntropy_def]
  simp [Real.negMulLog_zero]

/-- Phase invariance of `wehrlEntropy`: multiplying `f` by a unit-modulus scalar preserves its
Wehrl entropy. -/
theorem wehrlEntropy_smul_unit {c : ℂ} (hc : ‖c‖ = 1) (f : BargmannFockSpace α) :
    wehrlEntropy α (c • f) = wehrlEntropy α f := by
  have hov : ∀ z : ℂ, husimiOverlap α (c • f) z = husimiOverlap α f z := fun z ↦ by
    rw [husimiOverlap_apply, husimiOverlap_apply, inner_smul_right, norm_mul, hc, one_mul]
  rw [wehrlEntropy_def, wehrlEntropy_def]
  simp_rw [hov]

/-! ### 2. Elementary Integral Identities and Lieb's Lower Bound -/

/-- Pointwise integral representation of `y + Real.negMulLog y` for `y ∈ [0, 1]`. -/
private lemma setLIntegral_min_div_Ioc_zero_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (min y s / s)) =
      ENNReal.ofReal (y + Real.negMulLog y) := by
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · have hzero : ∀ s ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (min (0 : ℝ) s / s) = 0 := fun s hs ↦ by
      rw [min_eq_left hs.1.le, zero_div, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioc hzero, lintegral_zero, Real.negMulLog_zero,
      add_zero, ENNReal.ofReal_zero]
  · have hunion : Ioc (0 : ℝ) 1 = Ioc 0 y ∪ Ioc y 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc hypos.le hy1).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) y) (Ioc y 1) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    rw [hunion, lintegral_union measurableSet_Ioc hdisj]
    have h1 : (∫⁻ s in Ioc (0 : ℝ) y, ENNReal.ofReal (min y s / s)) = ENNReal.ofReal y := by
      have hcongr : ∀ s ∈ Ioc (0 : ℝ) y, ENNReal.ofReal (min y s / s) = 1 := fun s hs ↦ by
        rw [min_eq_right hs.2, div_self hs.1.ne', ENNReal.ofReal_one]
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const, one_mul,
        Real.volume_Ioc, sub_zero]
    have h2 : (∫⁻ s in Ioc y 1, ENNReal.ofReal (min y s / s)) =
        ENNReal.ofReal (Real.negMulLog y) := by
      have hcongr : ∀ s ∈ Ioc y 1, ENNReal.ofReal (min y s / s) = ENNReal.ofReal (y / s) :=
        fun s hs ↦ by rw [min_eq_left hs.1.le]
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
      have hcont : ContinuousOn (fun s : ℝ ↦ y / s) (Icc y 1) :=
        continuousOn_const.div continuousOn_id fun s hs ↦ (hypos.trans_le hs.1).ne'
      have hint_int : IntervalIntegrable (fun s : ℝ ↦ y / s) volume y 1 :=
        hcont.intervalIntegrable_of_Icc hy1
      have hint_on : IntegrableOn (fun s : ℝ ↦ y / s) (Ioc y 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hy1).mp hint_int
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc y 1)] fun s : ℝ ↦ y / s :=
        (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          div_nonneg hypos.le (hypos.trans hs.1).le
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
        ← intervalIntegral.integral_of_le hy1]
      have hderiv : ∀ s ∈ uIcc y 1, HasDerivAt (fun t : ℝ ↦ y * Real.log t) (y / s) s := by
        intro s hs
        rw [uIcc_of_le hy1] at hs
        have hsne : s ≠ 0 := (hypos.trans_le hs.1).ne'
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hsne).const_mul y
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int, Real.log_one, mul_zero,
        zero_sub, Real.negMulLog_def]
      dsimp only
      rw [neg_mul]
    rw [h1, h2, ENNReal.ofReal_add hypos.le (Real.negMulLog_nonneg hypos.le hy1)]

/-- Elementary convexity estimate `s * (1 - Real.log s) ≤ s * a + Real.exp (-a)` for `s > 0`. -/
private lemma mul_one_sub_log_le_mul_add_exp_neg {s : ℝ} (hs : 0 < s) (a : ℝ) :
    s * (1 - Real.log s) ≤ s * a + Real.exp (-a) := by
  have hexp : -(a + Real.log s) + 1 ≤ Real.exp (-(a + Real.log s)) :=
    Real.add_one_le_exp (-(a + Real.log s))
  have hsplit : Real.exp (-(a + Real.log s)) = Real.exp (-a) * s⁻¹ := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log s), Real.exp_log hs]
  rw [hsplit] at hexp
  have hmul := mul_le_mul_of_nonneg_left hexp hs.le
  have hcancel : s * (Real.exp (-a) * s⁻¹) = Real.exp (-a) := by
    field_simp [hs.ne']
  rw [hcancel] at hmul
  linarith

/-- Exact Lebesgue integral `∫⁻ s in Ioc 0 1, ENNReal.ofReal (1 - Real.log s) = 2`. -/
private lemma setLIntegral_one_sub_log_Ioc_zero_one :
    (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 - Real.log s)) = 2 := by
  let G : ℝ → ℝ := fun s ↦ 2 * s + Real.negMulLog s
  let A : ℕ → Set ℝ := fun n ↦ Ioc (1 / ((n : ℝ) + 2)) 1
  have hA_mono : Monotone A := fun m n hmn s hs ↦ by
    refine ⟨lt_of_le_of_lt ?_ hs.1, hs.2⟩
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    exact one_div_le_one_div_of_le hm hle
  have hA_union : (⋃ n : ℕ, A n) = Ioc (0 : ℝ) 1 := by
    ext s
    simp only [mem_iUnion, A, mem_Ioc]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_trans (by positivity) h1, h2⟩
    · rintro ⟨hs0, hs1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / s)
      refine ⟨n, ?_, hs1⟩
      have hn' : 1 / s < (n : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have h1 : 1 < ((n : ℝ) + 2) * s := (div_lt_iff₀ hs0).mp hn'
      linarith
  have hval : ∀ n : ℕ,
      (∫⁻ s in A n, ENNReal.ofReal (1 - Real.log s)) =
        ENNReal.ofReal (2 - G (1 / ((n : ℝ) + 2))) := fun n ↦ by
    set ε : ℝ := 1 / ((n : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_le_one_of_le₀ hden (by positivity)
    have hcont : ContinuousOn (fun s : ℝ ↦ 1 - Real.log s) (Icc ε 1) :=
      continuousOn_const.sub (Real.continuousOn_log.mono fun s hs ↦ (hε0.trans_le hs.1).ne')
    have hint_int : IntervalIntegrable (fun s : ℝ ↦ 1 - Real.log s) volume ε 1 :=
      hcont.intervalIntegrable_of_Icc hε1
    have hint_on : IntegrableOn (fun s : ℝ ↦ 1 - Real.log s) (Ioc ε 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hε1).mp hint_int
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc ε 1)] fun s : ℝ ↦ 1 - Real.log s :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        have hlog : Real.log s ≤ 0 := Real.log_nonpos (hε0.trans hs.1).le hs.2
        change (0 : ℝ) ≤ 1 - Real.log s
        linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le hε1]
    have hderiv : ∀ s ∈ uIcc ε 1, HasDerivAt G (1 - Real.log s) s := by
      intro s hs
      rw [uIcc_of_le hε1] at hs
      have hsne : s ≠ 0 := (hε0.trans_le hs.1).ne'
      have h2s : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      have hsum := h2s.add (Real.hasDerivAt_negMulLog hsne)
      refine hsum.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int]
    have hG1 : G 1 = 2 := by simp [G, Real.negMulLog_one]
    rw [hG1]
  have hsup : (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 - Real.log s)) =
      ⨆ n : ℕ, ∫⁻ s in A n, ENNReal.ofReal (1 - Real.log s) := by
    have hmeas : ∀ n : ℕ,
        Measurable ((A n).indicator fun s : ℝ ↦ ENNReal.ofReal (1 - Real.log s)) := fun n ↦
      ((measurable_const.sub Real.measurable_log).ennreal_ofReal).indicator measurableSet_Ioc
    have hmono_fn : Monotone fun n : ℕ ↦
        (A n).indicator fun s : ℝ ↦ ENNReal.ofReal (1 - Real.log s) := fun m n hmn s ↦ by
      dsimp only
      by_cases hs : s ∈ A m
      · rw [indicator_of_mem hs, indicator_of_mem (hA_mono hmn hs)]
      · rw [indicator_of_notMem hs]; exact bot_le
    have hiSup_ind :
        (⨆ n : ℕ, (A n).indicator fun s : ℝ ↦ ENNReal.ofReal (1 - Real.log s)) =
          (Ioc (0 : ℝ) 1).indicator fun s : ℝ ↦ ENNReal.ofReal (1 - Real.log s) := by
      ext s
      rw [iSup_apply]
      by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem hs]
        rw [← hA_union, mem_iUnion] at hs
        obtain ⟨n₀, hn₀⟩ := hs
        refine le_antisymm ?_ (le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀]))
        refine iSup_le fun n ↦ ?_
        by_cases hsn : s ∈ A n
        · rw [indicator_of_mem hsn]
        · rw [indicator_of_notMem hsn]; exact bot_le
      · rw [indicator_of_notMem hs]
        have hnot : ∀ n : ℕ, s ∉ A n := fun n hsn ↦ hs (hA_union ▸ mem_iUnion.mpr ⟨n, hsn⟩)
        simp [hnot]
    rw [← lintegral_indicator measurableSet_Ioc, ← hiSup_ind]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hmeas hmono_fn]
    congr 1
    ext n
    exact lintegral_indicator measurableSet_Ioc _
  rw [hsup]
  have htend_seq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
        (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ∘ fun n : ℕ ↦ n + 1 := by
      ext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    rw [heq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hG_cont : Continuous G := (continuous_const.mul continuous_id).add Real.continuous_negMulLog
  have htend_G : Tendsto (fun n : ℕ ↦ 2 - G (1 / ((n : ℝ) + 2))) atTop (𝓝 (2 : ℝ)) := by
    have h0 : (2 : ℝ) - G 0 = 2 := by simp [G, Real.negMulLog_zero]
    have hsub := (tendsto_const_nhds (x := (2 : ℝ))).sub
      (hG_cont.continuousAt.tendsto.comp htend_seq)
    simpa [Function.comp_def, h0] using hsub
  have htend_enn : Tendsto (fun n : ℕ ↦ ∫⁻ s in A n, ENNReal.ofReal (1 - Real.log s))
      atTop (𝓝 (2 : ℝ≥0∞)) := by
    simp_rw [hval]
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_G
    simpa [Function.comp_def, ENNReal.ofReal_ofNat] using hcomp
  have hmono_int : Monotone fun n : ℕ ↦ ∫⁻ s in A n, ENNReal.ofReal (1 - Real.log s) :=
    fun m n hmn ↦ lintegral_mono_set (hA_mono hmn)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) htend_enn

/-- **Lieb's 1D Wehrl entropy inequality** on `_root_.Complex.BargmannFockSpace α` (`α > 0`):
every unit vector `f` satisfies `(1 : ℝ≥0∞) ≤ wehrlEntropy α f`. -/
theorem wehrlEntropy_ge_one {f : BargmannFockSpace α} (hf : ‖f‖ = 1) :
    (1 : ℝ≥0∞) ≤ wehrlEntropy α f := by
  have hpos : 0 < α := hα.out
  have hapi : 0 < α / Real.pi := div_pos hpos Real.pi_pos
  let ν : Measure ℂ := ENNReal.ofReal (α / Real.pi) • (volume : Measure ℂ)
  let v : ℂ → ℝ := husimiOverlap α f
  have hv_cont : Continuous v := continuous_husimiOverlap f
  have hv_meas : Measurable v := hv_cont.measurable
  have hv_nn : ∀ z : ℂ, 0 ≤ v z := fun z ↦ husimiOverlap_nonneg f z
  have hv_le1 : ∀ z : ℂ, v z ≤ 1 := fun z ↦ husimiOverlap_le_one hf.le z
  have hmass : (∫⁻ z : ℂ, ENNReal.ofReal (v z) ∂ν) = 1 := by
    calc
      (∫⁻ z : ℂ, ENNReal.ofReal (v z) ∂ν)
          = ENNReal.ofReal (α / Real.pi) * ∫⁻ z : ℂ, ENNReal.ofReal (v z) ∂volume := by
        simp [ν, lintegral_smul_measure]
      _ = ∫⁻ z : ℂ, ENNReal.ofReal (α / Real.pi) * ENNReal.ofReal (v z) ∂volume := by
        rw [← lintegral_const_mul _ hv_meas.ennreal_ofReal]
      _ = ∫⁻ z : ℂ, ENNReal.ofReal (husimiDensity α f z) ∂volume := by
        refine lintegral_congr fun z ↦ ?_
        rw [← ENNReal.ofReal_mul hapi.le, mul_husimiOverlap_eq_husimiDensity f z]
      _ = ENNReal.ofReal (∫ z : ℂ, husimiDensity α f z) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_husimiDensity f)
          (ae_of_all _ (husimiDensity_nonneg f))]
      _ = 1 := by
        rw [integral_husimiDensity_eq_norm_sq f, hf, one_pow, ENNReal.ofReal_one]
  have hent : (∫⁻ z : ℂ, ENNReal.ofReal (Real.negMulLog (v z)) ∂ν) = wehrlEntropy α f := by
    have hmeas_nml : Measurable fun z : ℂ ↦ ENNReal.ofReal (Real.negMulLog (v z)) :=
      (Real.continuous_negMulLog.comp hv_cont).measurable.ennreal_ofReal
    calc
      (∫⁻ z : ℂ, ENNReal.ofReal (Real.negMulLog (v z)) ∂ν)
          = ENNReal.ofReal (α / Real.pi) *
              ∫⁻ z : ℂ, ENNReal.ofReal (Real.negMulLog (v z)) ∂volume := by
        simp [ν, lintegral_smul_measure]
      _ = ∫⁻ z : ℂ, ENNReal.ofReal (α / Real.pi) *
            ENNReal.ofReal (Real.negMulLog (v z)) ∂volume := by
        rw [← lintegral_const_mul _ hmeas_nml]
      _ = wehrlEntropy α f := by
        rw [wehrlEntropy_def]
        refine lintegral_congr fun z ↦ ?_
        rw [← ENNReal.ofReal_mul hapi.le]
  have htonelli : 1 + wehrlEntropy α f =
      ∫⁻ s in Ioc (0 : ℝ) 1,
        (ENNReal.ofReal s)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (min (v z) s) ∂ν := by
    have hmeas_prod : Measurable fun p : ℂ × ℝ ↦ ENNReal.ofReal (min (v p.1) p.2 / p.2) :=
      (((hv_cont.comp continuous_fst).min continuous_snd).measurable.div
        measurable_snd).ennreal_ofReal
    calc
      1 + wehrlEntropy α f
          = (∫⁻ z : ℂ, ENNReal.ofReal (v z) ∂ν) +
              (∫⁻ z : ℂ, ENNReal.ofReal (Real.negMulLog (v z)) ∂ν) := by
        rw [hmass, hent]
      _ = ∫⁻ z : ℂ, (ENNReal.ofReal (v z) + ENNReal.ofReal (Real.negMulLog (v z))) ∂ν := by
        rw [lintegral_add_left hv_meas.ennreal_ofReal]
      _ = ∫⁻ z : ℂ, ENNReal.ofReal (v z + Real.negMulLog (v z)) ∂ν := by
        refine lintegral_congr fun z ↦ ?_
        rw [ENNReal.ofReal_add (hv_nn z) (Real.negMulLog_nonneg (hv_nn z) (hv_le1 z))]
      _ = ∫⁻ z : ℂ, (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (min (v z) s / s)) ∂ν := by
        refine lintegral_congr fun z ↦ ?_
        exact (setLIntegral_min_div_Ioc_zero_one (hv_nn z) (hv_le1 z)).symm
      _ = ENNReal.ofReal (α / Real.pi) *
            ∫⁻ z : ℂ, (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (min (v z) s / s)) ∂volume := by
        simp [ν, lintegral_smul_measure]
      _ = ENNReal.ofReal (α / Real.pi) *
            ∫⁻ s in Ioc (0 : ℝ) 1, (∫⁻ z : ℂ, ENNReal.ofReal (min (v z) s / s) ∂volume) := by
        rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
      _ = ∫⁻ s in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (α / Real.pi) *
              ∫⁻ z : ℂ, ENNReal.ofReal (min (v z) s / s) ∂volume := by
        rw [← lintegral_const_mul _ hmeas_prod.lintegral_prod_left']
      _ = ∫⁻ s in Ioc (0 : ℝ) 1, (∫⁻ z : ℂ, ENNReal.ofReal (min (v z) s / s) ∂ν) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        simp [ν, lintegral_smul_measure]
      _ = ∫⁻ s in Ioc (0 : ℝ) 1,
            (ENNReal.ofReal s)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (min (v z) s) ∂ν := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hms : Measurable fun z : ℂ ↦ ENNReal.ofReal (min (v z) s) :=
          (hv_cont.min continuous_const).measurable.ennreal_ofReal
        rw [← lintegral_const_mul _ hms]
        refine lintegral_congr fun z ↦ ?_
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hs.1.le),
          ENNReal.ofReal_inv_of_pos hs.1]
  have hslice : ∀ s ∈ Ioc (0 : ℝ) 1,
      ENNReal.ofReal (1 - Real.log s) ≤
        (ENNReal.ofReal s)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (min (v z) s) ∂ν := by
    intro s hs
    let Ω : Set ℂ := {z : ℂ | s < v z}
    have hΩ_open : IsOpen Ω := isOpen_lt continuous_const hv_cont
    have hΩ_m : MeasurableSet Ω := hΩ_open.measurableSet
    have hΩ_eq : Ω = {z : ℂ | (α / Real.pi) * s < husimiDensity α f z} := by
      ext z
      simp only [Ω, mem_ofPred_eq, ← mul_husimiOverlap_eq_husimiDensity f z]
      exact (mul_lt_mul_iff_right₀ hapi).symm
    have hΩ_fin : volume Ω ≠ (∞ : ℝ≥0∞) := by
      rw [hΩ_eq]
      exact volume_husimiDensity_gt_ne_top f (mul_pos hapi hs.1)
    have hνΩ_ne_top : ν Ω ≠ (∞ : ℝ≥0∞) := by
      simp only [ν, smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ_fin
    have hνΩ_real : ν.real Ω = (α / Real.pi) * volume.real Ω := by
      simp only [ν, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hapi.le]
    have hνΩ_nn : 0 ≤ ν.real Ω := measureReal_nonneg
    have hsplit_min : (∫⁻ z : ℂ, ENNReal.ofReal (min (v z) s) ∂ν) =
        ENNReal.ofReal s * ν Ω + ∫⁻ z in Ωᶜ, ENNReal.ofReal (v z) ∂ν := by
      have hpt : ∀ z : ℂ, ENNReal.ofReal (min (v z) s) =
          Ω.indicator (fun _ ↦ ENNReal.ofReal s) z +
            Ωᶜ.indicator (fun w ↦ ENNReal.ofReal (v w)) z := fun z ↦ by
        by_cases hz : z ∈ Ω
        · have hlt : s < v z := hz
          rw [indicator_of_mem hz, indicator_of_notMem (not_notMem.mpr hz), add_zero,
            min_eq_right hlt.le]
        · have hle : v z ≤ s := not_lt.mp hz
          rw [indicator_of_notMem hz, indicator_of_mem hz, zero_add, min_eq_left hle]
      simp_rw [hpt]
      rw [lintegral_add_left (measurable_const.indicator hΩ_m),
        lintegral_indicator hΩ_m, lintegral_indicator hΩ_m.compl, setLIntegral_const]
    have hset_Ω : (∫⁻ z in Ω, ENNReal.ofReal (v z) ∂ν) ≤
        ENNReal.ofReal (1 - Real.exp (-ν.real Ω)) := by
      calc
        (∫⁻ z in Ω, ENNReal.ofReal (v z) ∂ν)
            = ENNReal.ofReal (α / Real.pi) * ∫⁻ z in Ω, ENNReal.ofReal (v z) ∂volume := by
          simp [ν, Measure.restrict_smul, lintegral_smul_measure]
        _ = ∫⁻ z in Ω, ENNReal.ofReal (α / Real.pi) * ENNReal.ofReal (v z) ∂volume := by
          rw [← lintegral_const_mul _ hv_meas.ennreal_ofReal]
        _ = ∫⁻ z in Ω, ENNReal.ofReal (husimiDensity α f z) ∂volume := by
          refine lintegral_congr fun z ↦ ?_
          rw [← ENNReal.ofReal_mul hapi.le, mul_husimiOverlap_eq_husimiDensity f z]
        _ = ENNReal.ofReal (∫ z in Ω, husimiDensity α f z) := by
          rw [ofReal_integral_eq_lintegral_ofReal (integrable_husimiDensity f).integrableOn
            (ae_of_all _ (husimiDensity_nonneg f))]
        _ = ENNReal.ofReal (∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) := by
          rw [setIntegral_husimiDensity_eq f Ω]
        _ ≤ ENNReal.ofReal (1 - Real.exp (-(α / Real.pi) * volume.real Ω)) :=
          ENNReal.ofReal_le_ofReal
            (setIntegral_norm_sq_le_one_sub_exp_of_norm_eq_one hf hΩ_m.nullMeasurableSet hΩ_fin)
        _ = ENNReal.ofReal (1 - Real.exp (-ν.real Ω)) := by
          rw [hνΩ_real, neg_mul]
    have hcompl : ENNReal.ofReal (Real.exp (-ν.real Ω)) ≤
        ∫⁻ z in Ωᶜ, ENNReal.ofReal (v z) ∂ν := by
      have hsum : (∫⁻ z in Ω, ENNReal.ofReal (v z) ∂ν) +
          (∫⁻ z in Ωᶜ, ENNReal.ofReal (v z) ∂ν) = 1 := by
        rw [lintegral_add_compl _ hΩ_m, hmass]
      have hΩ_ne_top : (∫⁻ z in Ω, ENNReal.ofReal (v z) ∂ν) ≠ (∞ : ℝ≥0∞) := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        rw [← hsum]
        exact le_self_add
      have h1sub_nn : 0 ≤ 1 - Real.exp (-ν.real Ω) := by
        have hle : Real.exp (-ν.real Ω) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hνΩ_nn)
        linarith
      have hbound : (∫⁻ z in Ω, ENNReal.ofReal (v z) ∂ν) +
          ENNReal.ofReal (Real.exp (-ν.real Ω)) ≤
          (∫⁻ z in Ω, ENNReal.ofReal (v z) ∂ν) + (∫⁻ z in Ωᶜ, ENNReal.ofReal (v z) ∂ν) := by
        calc
          (∫⁻ z in Ω, ENNReal.ofReal (v z) ∂ν) + ENNReal.ofReal (Real.exp (-ν.real Ω))
              ≤ ENNReal.ofReal (1 - Real.exp (-ν.real Ω)) +
                  ENNReal.ofReal (Real.exp (-ν.real Ω)) :=
            add_le_add_left hset_Ω _
          _ = ENNReal.ofReal ((1 - Real.exp (-ν.real Ω)) + Real.exp (-ν.real Ω)) :=
            (ENNReal.ofReal_add h1sub_nn (Real.exp_pos _).le).symm
          _ = 1 := by rw [sub_add_cancel, ENNReal.ofReal_one]
          _ = (∫⁻ z in Ω, ENNReal.ofReal (v z) ∂ν) +
                (∫⁻ z in Ωᶜ, ENNReal.ofReal (v z) ∂ν) := hsum.symm
      exact (ENNReal.add_le_add_iff_left hΩ_ne_top).mp hbound
    have hinner_ge : ENNReal.ofReal (s * (1 - Real.log s)) ≤
        ∫⁻ z : ℂ, ENNReal.ofReal (min (v z) s) ∂ν := by
      calc
        ENNReal.ofReal (s * (1 - Real.log s))
            ≤ ENNReal.ofReal (s * ν.real Ω + Real.exp (-ν.real Ω)) :=
          ENNReal.ofReal_le_ofReal (mul_one_sub_log_le_mul_add_exp_neg hs.1 (ν.real Ω))
        _ = ENNReal.ofReal s * ENNReal.ofReal (ν.real Ω) +
              ENNReal.ofReal (Real.exp (-ν.real Ω)) := by
          rw [ENNReal.ofReal_add (mul_nonneg hs.1.le hνΩ_nn) (Real.exp_pos _).le,
            ENNReal.ofReal_mul hs.1.le]
        _ = ENNReal.ofReal s * ν Ω + ENNReal.ofReal (Real.exp (-ν.real Ω)) := by
          rw [measureReal_def, ENNReal.ofReal_toReal hνΩ_ne_top]
        _ ≤ ENNReal.ofReal s * ν Ω + ∫⁻ z in Ωᶜ, ENNReal.ofReal (v z) ∂ν :=
          add_le_add_right hcompl _
        _ = ∫⁻ z : ℂ, ENNReal.ofReal (min (v z) s) ∂ν := hsplit_min.symm
    have hs_ne0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs.1).ne'
    calc
      ENNReal.ofReal (1 - Real.log s)
          = (ENNReal.ofReal s)⁻¹ * (ENNReal.ofReal s * ENNReal.ofReal (1 - Real.log s)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hs_ne0 ENNReal.ofReal_ne_top, one_mul]
      _ = (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (s * (1 - Real.log s)) := by
        rw [ENNReal.ofReal_mul hs.1.le]
      _ ≤ (ENNReal.ofReal s)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (min (v z) s) ∂ν :=
        mul_le_mul_right hinner_ge _
  have htwo_le : (2 : ℝ≥0∞) ≤ 1 + wehrlEntropy α f := by
    rw [← setLIntegral_one_sub_log_Ioc_zero_one, htonelli]
    exact setLIntegral_mono' measurableSet_Ioc hslice
  have htwo_eq : (2 : ℝ≥0∞) = 1 + 1 := by norm_num
  rw [htwo_eq] at htwo_le
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp htwo_le

/-- Conversion from `ℝ≥0∞`-valued `wehrlEntropy` to the real Bochner integral when `‖f‖ ≤ 1` and
the entropy integrand is Lebesgue integrable. -/
theorem toReal_wehrlEntropy_eq_integral {f : BargmannFockSpace α} (hf : ‖f‖ ≤ 1)
    (hint : Integrable
      (fun z : ℂ ↦ (α / Real.pi) * Real.negMulLog (husimiOverlap α f z)) volume) :
    (wehrlEntropy α f).toReal =
      ∫ z : ℂ, (α / Real.pi) * Real.negMulLog (husimiOverlap α f z) := by
  have hapi : 0 < α / Real.pi := div_pos hα.out Real.pi_pos
  have hnn : ∀ z : ℂ, 0 ≤ (α / Real.pi) * Real.negMulLog (husimiOverlap α f z) := fun z ↦
    mul_nonneg hapi.le
      (Real.negMulLog_nonneg (husimiOverlap_nonneg f z) (husimiOverlap_le_one hf z))
  rw [wehrlEntropy_def, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

/-- Real Bochner-integral form of Lieb's 1D Wehrl entropy lower bound for unit vectors with
integrable entropy density. -/
theorem one_le_integral_negMulLog_husimiOverlap {f : BargmannFockSpace α} (hf : ‖f‖ = 1)
    (hint : Integrable
      (fun z : ℂ ↦ (α / Real.pi) * Real.negMulLog (husimiOverlap α f z)) volume) :
    1 ≤ ∫ z : ℂ, (α / Real.pi) * Real.negMulLog (husimiOverlap α f z) := by
  have hapi : 0 < α / Real.pi := div_pos hα.out Real.pi_pos
  have hnn : ∀ z : ℂ, 0 ≤ (α / Real.pi) * Real.negMulLog (husimiOverlap α f z) := fun z ↦
    mul_nonneg hapi.le
      (Real.negMulLog_nonneg (husimiOverlap_nonneg f z) (husimiOverlap_le_one hf.le z))
  have hne_top : wehrlEntropy α f ≠ (∞ : ℝ≥0∞) := by
    rw [wehrlEntropy_def, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    exact ENNReal.ofReal_ne_top
  rw [← toReal_wehrlEntropy_eq_integral hf.le hint]
  simpa using ENNReal.toReal_mono hne_top (wehrlEntropy_ge_one hf)

/-! ### 3. Exact Evaluation on Coherent States and Sharpness Witnesses -/

/-- The Wehrl entropy integrand of any normalized coherent state `fockNormKernel α w₀` is
planar-Lebesgue integrable. -/
theorem integrable_negMulLog_husimiOverlap_fockNormKernel (w₀ : ℂ) :
    Integrable
      (fun z : ℂ ↦ (α / Real.pi) * Real.negMulLog (husimiOverlap α (fockNormKernel α w₀) z))
      volume := by
  have hpos : 0 < α := hα.out
  have hbase : Integrable
      (fun z : ℂ ↦ ((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2)) * ‖z‖ ^ 2) volume := by
    simpa [smul_eq_mul] using
      (integrable_gaussianPlanarMeasure_iff hpos.le).mp
        (integrable_norm_pow_gaussianPlanarMeasure hpos 2)
  have h0 : Integrable
      (fun z : ℂ ↦ (α / Real.pi) * Real.negMulLog (Real.exp (-α * ‖z‖ ^ 2))) volume := by
    have heq : (fun z : ℂ ↦ (α / Real.pi) * Real.negMulLog (Real.exp (-α * ‖z‖ ^ 2))) =
        fun z : ℂ ↦ α * (((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2)) * ‖z‖ ^ 2) := by
      ext z
      simp only [Real.negMulLog_def, Real.log_exp]
      ring
    rw [heq]
    exact hbase.const_mul α
  have hshift : (fun z : ℂ ↦
        (α / Real.pi) * Real.negMulLog (husimiOverlap α (fockNormKernel α w₀) z)) =
      fun z : ℂ ↦ (α / Real.pi) * Real.negMulLog (Real.exp (-α * ‖z - w₀‖ ^ 2)) := by
    ext z
    rw [husimiOverlap_fockNormKernel]
  rw [hshift]
  exact h0.comp_sub_right w₀

/-- Exact Wehrl entropy of every normalized coherent state:
`wehrlEntropy α (fockNormKernel α w₀) = 1`. -/
theorem wehrlEntropy_fockNormKernel (w₀ : ℂ) :
    wehrlEntropy α (fockNormKernel α w₀) = 1 := by
  have hpos : 0 < α := hα.out
  have hapi : 0 < α / Real.pi := div_pos hpos Real.pi_pos
  have hint := integrable_negMulLog_husimiOverlap_fockNormKernel (α := α) w₀
  have hnn : ∀ z : ℂ,
      0 ≤ (α / Real.pi) * Real.negMulLog (husimiOverlap α (fockNormKernel α w₀) z) := fun z ↦
    mul_nonneg hapi.le (Real.negMulLog_nonneg (husimiOverlap_nonneg (fockNormKernel α w₀) z)
      (husimiOverlap_le_one (norm_fockNormKernel w₀).le z))
  rw [wehrlEntropy_def, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  have hmoment : (∫ z : ℂ, ‖z‖ ^ 2 ∂gaussianPlanarMeasure α) = 1 / α := by
    have hC := integral_conj_pow_mul_pow_gaussianPlanarMeasure hpos 1 1
    simp only [↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one] at hC
    have hcast : ((∫ z : ℂ, ‖z‖ ^ 2 ∂gaussianPlanarMeasure α : ℝ) : ℂ) =
        ∫ z : ℂ, conj z * z ∂gaussianPlanarMeasure α := by
      rw [← _root_.Complex.ofRealCLM_apply,
        ← _root_.Complex.ofRealCLM.integral_comp_comm
          (integrable_norm_pow_gaussianPlanarMeasure hpos 2)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [_root_.Complex.ofRealCLM_apply, _root_.Complex.ofReal_pow, _root_.Complex.conj_mul']
    rw [hC] at hcast
    exact_mod_cast hcast
  have hint_eq :
      (∫ z : ℂ, (α / Real.pi) * Real.negMulLog (husimiOverlap α (fockNormKernel α w₀) z)) = 1 := by
    have hshift :
        (∫ z : ℂ, (α / Real.pi) * Real.negMulLog (husimiOverlap α (fockNormKernel α w₀) z)) =
          ∫ z : ℂ, (α / Real.pi) * Real.negMulLog (Real.exp (-α * ‖z‖ ^ 2)) := by
      have h1 : (fun z : ℂ ↦
            (α / Real.pi) * Real.negMulLog (husimiOverlap α (fockNormKernel α w₀) z)) =
          fun z : ℂ ↦ (α / Real.pi) * Real.negMulLog (Real.exp (-α * ‖z - w₀‖ ^ 2)) := by
        ext z; rw [husimiOverlap_fockNormKernel]
      rw [h1]
      exact integral_sub_right_eq_self
        (fun z : ℂ ↦ (α / Real.pi) * Real.negMulLog (Real.exp (-α * ‖z‖ ^ 2))) w₀
    rw [hshift]
    have hrew : (fun z : ℂ ↦ (α / Real.pi) * Real.negMulLog (Real.exp (-α * ‖z‖ ^ 2))) =
        fun z : ℂ ↦ α * (((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2)) • ‖z‖ ^ 2) := by
      ext z
      simp only [Real.negMulLog_def, Real.log_exp, smul_eq_mul]
      ring
    rw [hrew, integral_const_mul, ← integral_gaussianPlanarMeasure hpos.le, hmoment]
    field_simp [hpos.ne']
  rw [hint_eq, ENNReal.ofReal_one]

/-- Saturation of Lieb's bound at the zeroth Bargmann–Fock monomial `fockMonomial α 0`. -/
theorem wehrlEntropy_fockMonomial_zero : wehrlEntropy α (fockMonomial α 0) = 1 := by
  have heq : fockMonomial α 0 = fockNormKernel α 0 := by
    ext z
    simp [fockMonomial_apply, fockNormKernel_apply]
  rw [heq]
  exact wehrlEntropy_fockNormKernel 0

/-- Sharpness of the unit-norm assumption `‖f‖ = 1`: the zero vector satisfies
`wehrlEntropy α (0 : BargmannFockSpace α) < 1`. -/
theorem wehrlEntropy_zero_lt_one : wehrlEntropy α (0 : BargmannFockSpace α) < 1 := by
  rw [wehrlEntropy_zero]
  exact zero_lt_one

/-- Every normalized Bargmann–Fock monomial `fockMonomial α n` satisfies Lieb's Wehrl entropy
lower bound `(1 : ℝ≥0∞) ≤ wehrlEntropy α (fockMonomial α n)`. -/
theorem one_le_wehrlEntropy_fockMonomial (n : ℕ) :
    (1 : ℝ≥0∞) ≤ wehrlEntropy α (fockMonomial α n) :=
  wehrlEntropy_ge_one (orthonormal_fockMonomial.1 n)

end WehrlTheory

end PaperLib.Complex.BargmannFockSpace
