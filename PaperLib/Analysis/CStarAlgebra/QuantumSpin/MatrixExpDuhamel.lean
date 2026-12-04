/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix Exponential Duhamel Formulas and Spectral Ground-State Projections

This module proves Duhamel finite-increment and derivative formulas for the complex matrix
exponential, iterated commutator Taylor expansions with integral remainders for unitary
conjugations, and spectral properties of the ground-state projection and inverse Liouvillian
under standard Lean axioms.

## Main definitions

* `PaperLib.QuantumSpin.adMat`: iterated matrix commutator `[S, [..., [S, H]...]]`.
* `PaperLib.QuantumSpin.spectralGroundProj`: normalized orthogonal projection onto the
  lowest-eigenvalue eigenspace of a Hermitian matrix.

## Main results

* `PaperLib.QuantumSpin.exp_neg_mul_exp_sub_one_eq_integral`: Duhamel's exact finite-increment
  identity `exp (-A) * exp B - 1 = ∫ τ in 0..1, exp (-τ A) (B - A) exp (τ B)`.
* `PaperLib.QuantumSpin.hasDerivAt_exp_comp`: Duhamel derivative formula for `r ↦ exp (A r)`.
* `PaperLib.QuantumSpin.exp_conj_taylor_integral_remainder` and
  `PaperLib.QuantumSpin.integral_exp_conj_taylor_remainder`: Taylor expansions with integral
  remainders for `exp (-i S) H exp (i S)` and its unit-interval average.
* `PaperLib.QuantumSpin.hasDerivAt_exp_I_smul_conj_left` and
  `PaperLib.QuantumSpin.hasDerivAt_exp_I_smul_conj`: left logarithmic derivative of
  `r ↦ exp (i S r)` and derivative of conjugation `r ↦ exp (i S r) ρ₀ exp (-i S r)`.
* `PaperLib.QuantumSpin.norm_trace_mul_spectralGroundProj_le` and
  `PaperLib.QuantumSpin.commute_spectralGroundProj_self`: trace bound and commutation of
  `spectralGroundProj hK` with `K`.
* `PaperLib.QuantumSpin.continuous_fourier_of_integrable` and
  `PaperLib.QuantumSpin.fourier_eq_zero_of_abs_ge`: continuity and closed-support extension for
  Fourier transforms of `L¹` functions.
* `PaperLib.QuantumSpin.integrable_invLiouvillian_integrand`,
  `PaperLib.QuantumSpin.isHermitian_invLiouvillianMat`, and
  `PaperLib.QuantumSpin.commute_add_iComm_invLiouvillian_spectralGroundProj`: integrability,
  Hermiticity, and ground-state commutation for the inverse Liouvillian `I_{H, w}(W)`.

## References

* R. M. Wilcox, *Exponential Operators and Parameter Differentiation in Quantum Physics*,
  J. Math. Phys. 8 (1967), 962–982.
* S. Bachmann, W. De Roeck, and M. Fraas, *The Adiabatic Theorem and Linear Response Theory for
  Extended Quantum Systems*, Comm. Math. Phys. 361 (2018), 997–1027.
* J. Henheik and T. Wessel, *Response Theory for Locally Gapped Systems*,
  J. Stat. Phys. 193 (2026), no. 10, Article 151.
-/

public section

noncomputable section

open Complex MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PaperLib.QuantumSpin

/-! ### 1. Matrix Exponential Duhamel Derivative and Taylor Remainder -/

section Duhamel

variable {ι : Type*} [Fintype ι]

/-- Iterated matrix commutator `[S, [..., [S, H]...]]`, equal to `H` when `k = 0`. -/
def adMat (S : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ
  | 0, H => H
  | k + 1, H => S * adMat S k H - adMat S k H * S

@[simp]
theorem adMat_zero (S H : Matrix ι ι ℂ) : adMat S 0 H = H := by
  rw [adMat.eq_1]

@[simp]
theorem adMat_succ (S : Matrix ι ι ℂ) (k : ℕ) (H : Matrix ι ι ℂ) :
    adMat S (k + 1) H = S * adMat S k H - adMat S k H * S := by
  rw [adMat.eq_2]

omit [Fintype ι] in
private lemma coe_neg_smul_matrix (τ : ℝ) (A : Matrix ι ι ℂ) :
    (-(τ : ℂ) • A) = τ • (-A) := by
  rw [neg_smul, smul_neg, Complex.coe_smul]

omit [Fintype ι] in
private lemma coe_smul_matrix (τ : ℝ) (B : Matrix ι ι ℂ) :
    ((τ : ℂ) • B) = τ • B :=
  Complex.coe_smul τ B

variable [DecidableEq ι]

/-- Duhamel's exact finite-increment identity for the complex matrix exponential:
`exp (-A) * exp B - 1 = ∫ τ in 0..1, exp ((-τ : ℂ) • A) * (B - A) * exp ((τ : ℂ) • B)`. -/
theorem exp_neg_mul_exp_sub_one_eq_integral (A B : Matrix ι ι ℂ) :
    NormedSpace.exp (-A) * NormedSpace.exp B - 1 =
      ∫ τ in (0 : ℝ)..1,
        NormedSpace.exp ((-τ : ℂ) • A) * (B - A) * NormedSpace.exp ((τ : ℂ) • B) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  let F : ℝ → Matrix ι ι ℂ := fun τ =>
    NormedSpace.exp ((-τ : ℂ) • A) * NormedSpace.exp ((τ : ℂ) • B)
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F
        (NormedSpace.exp ((-τ : ℂ) • A) * (B - A) * NormedSpace.exp ((τ : ℂ) • B)) τ := by
    intro τ _
    have hL : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s : ℂ) • A))
        (NormedSpace.exp ((-τ : ℂ) • A) * (-A)) τ := by
      simpa only [coe_neg_smul_matrix] using hasDerivAt_exp_smul_const (-A) τ
    have hR : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • B))
        (B * NormedSpace.exp ((τ : ℂ) • B)) τ := by
      simpa only [coe_smul_matrix] using hasDerivAt_exp_smul_const' B τ
    refine (hL.fun_mul hR).congr_deriv ?_
    noncomm_ring
  have hcont : Continuous fun τ : ℝ =>
      NormedSpace.exp ((-τ : ℂ) • A) * (B - A) * NormedSpace.exp ((τ : ℂ) • B) := by
    have h1 : Continuous fun τ : ℝ => NormedSpace.exp ((-τ : ℂ) • A) :=
      exp_continuous.comp (Complex.continuous_ofReal.neg.smul continuous_const)
    have h2 : Continuous fun τ : ℝ => NormedSpace.exp ((τ : ℂ) • B) :=
      exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simpa [F] using hFTC.symm

/-- Duhamel derivative formula for the composition `r ↦ exp (A r)` along a differentiable
matrix path `A : ℝ → Matrix ι ι ℂ`. -/
theorem hasDerivAt_exp_comp {A : ℝ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} {u : ℝ}
    (hA : HasDerivAt A A' u) :
    HasDerivAt (fun r => NormedSpace.exp (A r))
      (NormedSpace.exp (A u) *
        ∫ τ in (0 : ℝ)..1,
          NormedSpace.exp ((-τ : ℂ) • A u) * A' * NormedSpace.exp ((τ : ℂ) • A u)) u := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  rw [hasDerivAt_iff_tendsto_slope]
  let F : ℝ → ℝ → Matrix ι ι ℂ := fun r τ =>
    NormedSpace.exp ((-τ : ℂ) • A u) * slope A u r * NormedSpace.exp ((τ : ℂ) • A r)
  let f : ℝ → Matrix ι ι ℂ := fun τ =>
    NormedSpace.exp ((-τ : ℂ) • A u) * A' * NormedSpace.exp ((τ : ℂ) • A u)
  have hslope_eq : ∀ᶠ r in nhdsWithin u ({u} : Set ℝ)ᶜ,
      slope (fun s => NormedSpace.exp (A s)) u r =
        NormedSpace.exp (A u) * ∫ τ in (0 : ℝ)..1, F r τ := by
    filter_upwards [self_mem_nhdsWithin] with r _
    have hsub : NormedSpace.exp (A r) - NormedSpace.exp (A u) =
        NormedSpace.exp (A u) * (NormedSpace.exp (-A u) * NormedSpace.exp (A r) - 1) := by
      rw [mul_sub, ← mul_assoc, Matrix.exp_mul_exp_neg, one_mul, mul_one]
    rw [slope_def_module, hsub, exp_neg_mul_exp_sub_one_eq_integral (A u) (A r),
      ← Algebra.mul_smul_comm, ← intervalIntegral.integral_smul]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [F, slope_def_module, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hmeas : ∀ᶠ r in nhdsWithin u ({u} : Set ℝ)ᶜ,
      AEStronglyMeasurable (F r) (volume.restrict (Set.uIoc 0 1)) := by
    refine Filter.Eventually.of_forall fun r => Continuous.aestronglyMeasurable ?_
    have h1 : Continuous fun τ : ℝ => NormedSpace.exp ((-τ : ℂ) • A u) :=
      exp_continuous.comp (Complex.continuous_ofReal.neg.smul continuous_const)
    have h2 : Continuous fun τ : ℝ => NormedSpace.exp ((τ : ℂ) • A r) :=
      exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have hbound_slope : ∀ᶠ r in nhdsWithin u ({u} : Set ℝ)ᶜ, ‖slope A u r‖ ≤ ‖A'‖ + 1 :=
    (hasDerivAt_iff_tendsto_slope.mp hA).norm.eventually (ge_mem_nhds (lt_add_one ‖A'‖))
  have hbound_A : ∀ᶠ r in nhdsWithin u ({u} : Set ℝ)ᶜ, ‖A r‖ ≤ ‖A u‖ + 1 :=
    (hA.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (ge_mem_nhds (lt_add_one ‖A u‖))
  let C : ℝ := Real.exp ‖A u‖ * (‖A'‖ + 1) * Real.exp (‖A u‖ + 1)
  have hbound : ∀ᶠ r in nhdsWithin u ({u} : Set ℝ)ᶜ,
      ∀ᵐ τ ∂volume, τ ∈ Set.uIoc (0 : ℝ) 1 → ‖F r τ‖ ≤ C := by
    filter_upwards [hbound_slope, hbound_A] with r hr1 hr2
    refine Filter.Eventually.of_forall fun τ hτ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hτ
    have hτ_norm : ‖(τ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hτ.1.le]
      exact hτ.2
    have hτ_neg : ‖(-τ : ℂ)‖ ≤ 1 := by simpa only [norm_neg] using hτ_norm
    have hL : ‖NormedSpace.exp ((-τ : ℂ) • A u)‖ ≤ Real.exp ‖A u‖ := by
      refine (TauCeti.norm_exp_smul_le Matrix.l2_opNorm_one_le (A u) (-τ : ℂ)).trans ?_
      exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (norm_nonneg _) hτ_neg)
    have hR : ‖NormedSpace.exp ((τ : ℂ) • A r)‖ ≤ Real.exp (‖A u‖ + 1) := by
      refine (TauCeti.norm_exp_smul_le Matrix.l2_opNorm_one_le (A r) (τ : ℂ)).trans ?_
      exact Real.exp_le_exp.mpr ((mul_le_of_le_one_right (norm_nonneg _) hτ_norm).trans hr2)
    calc ‖F r τ‖
        ≤ ‖NormedSpace.exp ((-τ : ℂ) • A u)‖ * ‖slope A u r‖ *
            ‖NormedSpace.exp ((τ : ℂ) • A r)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp ‖A u‖ * (‖A'‖ + 1) * Real.exp (‖A u‖ + 1) := by
          gcongr
  have hlim : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc (0 : ℝ) 1 →
      Filter.Tendsto (fun r => F r τ) (nhdsWithin u ({u} : Set ℝ)ᶜ) (𝓝 (f τ)) := by
    refine Filter.Eventually.of_forall fun τ _ => ?_
    have ht1 : Filter.Tendsto (fun r => NormedSpace.exp ((-τ : ℂ) • A u) * slope A u r)
        (nhdsWithin u ({u} : Set ℝ)ᶜ) (𝓝 (NormedSpace.exp ((-τ : ℂ) • A u) * A')) :=
      tendsto_const_nhds.mul (hasDerivAt_iff_tendsto_slope.mp hA)
    have ht2 : Filter.Tendsto (fun r => NormedSpace.exp ((τ : ℂ) • A r))
        (nhdsWithin u ({u} : Set ℝ)ᶜ) (𝓝 (NormedSpace.exp ((τ : ℂ) • A u))) := by
      refine (exp_continuous.tendsto _).comp ?_
      exact tendsto_const_nhds.smul (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    exact ht1.mul ht2
  have hint_tendsto := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => C) hmeas hbound intervalIntegrable_const hlim
  exact (tendsto_const_nhds.mul hint_tendsto).congr' (hslope_eq.mono fun _ h => h.symm)

private def conjAdTerm (S H : Matrix ι ι ℂ) (k : ℕ) (τ : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp (((-τ : ℂ) * Complex.I) • S) *
    ((-Complex.I) ^ k • adMat S k H) *
    NormedSpace.exp (((τ : ℂ) * Complex.I) • S)

private lemma continuous_conjAdTerm (S H : Matrix ι ι ℂ) (k : ℕ) :
    Continuous (conjAdTerm S H k) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  have h1 : Continuous fun τ : ℝ => NormedSpace.exp (((-τ : ℂ) * Complex.I) • S) :=
    exp_continuous.comp ((Complex.continuous_ofReal.neg.mul continuous_const).smul continuous_const)
  have h2 : Continuous fun τ : ℝ => NormedSpace.exp (((τ : ℂ) * Complex.I) • S) :=
    exp_continuous.comp ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)
  exact (h1.mul continuous_const).mul h2

private lemma hasDerivAt_conjAdTerm (S H : Matrix ι ι ℂ) (k : ℕ) (τ : ℝ) :
    HasDerivAt (conjAdTerm S H k) (conjAdTerm S H (k + 1) τ) τ := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hsmulL (s : ℝ) : (((-s : ℂ) * Complex.I) • S) = s • (-(Complex.I • S)) := by
    rw [← Complex.coe_smul, smul_neg, ← neg_smul, smul_smul]
  have hsmulR (s : ℝ) : (((s : ℂ) * Complex.I) • S) = s • (Complex.I • S) := by
    rw [← Complex.coe_smul, smul_smul]
  have hL : HasDerivAt (fun s : ℝ => NormedSpace.exp (((-s : ℂ) * Complex.I) • S))
      (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S) * (-(Complex.I • S))) τ := by
    simpa only [hsmulL] using hasDerivAt_exp_smul_const (-(Complex.I • S)) τ
  have hR : HasDerivAt (fun s : ℝ => NormedSpace.exp (((s : ℂ) * Complex.I) • S))
      ((Complex.I • S) * NormedSpace.exp (((τ : ℂ) * Complex.I) • S)) τ := by
    simpa only [hsmulR] using hasDerivAt_exp_smul_const' (Complex.I • S) τ
  refine ((hL.mul_const ((-Complex.I) ^ k • adMat S k H)).fun_mul hR).congr_deriv ?_
  simp only [conjAdTerm, adMat_succ, pow_succ]
  have h1 : (-(Complex.I • S)) * ((-Complex.I) ^ k • adMat S k H) +
      ((-Complex.I) ^ k • adMat S k H) * (Complex.I • S) =
      ((-Complex.I) ^ k * (-Complex.I)) • (S * adMat S k H - adMat S k H * S) := by
    rw [neg_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      mul_comm Complex.I ((-Complex.I) ^ k), Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, mul_neg, neg_smul, smul_sub]
    abel
  calc NormedSpace.exp (((-τ : ℂ) * Complex.I) • S) * (-(Complex.I • S)) *
        ((-Complex.I) ^ k • adMat S k H) * NormedSpace.exp (((τ : ℂ) * Complex.I) • S) +
      NormedSpace.exp (((-τ : ℂ) * Complex.I) • S) * ((-Complex.I) ^ k • adMat S k H) *
        (Complex.I • S * NormedSpace.exp (((τ : ℂ) * Complex.I) • S))
      = NormedSpace.exp (((-τ : ℂ) * Complex.I) • S) *
          ((-(Complex.I • S)) * ((-Complex.I) ^ k • adMat S k H) +
            ((-Complex.I) ^ k • adMat S k H) * (Complex.I • S)) *
          NormedSpace.exp (((τ : ℂ) * Complex.I) • S) := by noncomm_ring
    _ = _ := by rw [h1]

private lemma intervalIntegral_conjAdTerm_step (S H : Matrix ι ι ℂ) (k M : ℕ) :
    ∫ τ in (0 : ℝ)..1,
        (((1 - τ) ^ M / (M.factorial : ℝ) : ℝ) : ℂ) • conjAdTerm S H k τ =
      ((-Complex.I) ^ k / ((M + 1).factorial : ℂ)) • adMat S k H +
        ∫ τ in (0 : ℝ)..1,
          (((1 - τ) ^ (M + 1) / ((M + 1).factorial : ℝ) : ℝ) : ℂ) •
            conjAdTerm S H (k + 1) τ := by
  let u : ℝ → ℝ := fun τ => -((1 - τ) ^ (M + 1) / ((M + 1).factorial : ℝ))
  let u' : ℝ → ℝ := fun τ => (1 - τ) ^ M / (M.factorial : ℝ)
  have hu : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' τ) τ := by
    intro τ _
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub (1 : ℝ)
    have hpow : HasDerivAt (fun s : ℝ => (1 - s) ^ (M + 1))
        (((M + 1 : ℕ) : ℝ) * (1 - τ) ^ M * (-1)) τ := by
      convert hsub.pow (M + 1) using 1
      simp only [Nat.add_sub_cancel]
    refine ((hpow.div_const ((M + 1).factorial : ℝ)).neg).congr_deriv ?_
    simp only [u', Nat.factorial_succ, Nat.cast_mul]
    have hfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    have hm1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (conjAdTerm S H k) (conjAdTerm S H (k + 1) τ) τ :=
    fun τ _ => hasDerivAt_conjAdTerm S H k τ
  have hu' : IntervalIntegrable u' volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((continuous_const.sub continuous_id).pow M).div_const _
  have hv' : IntervalIntegrable (conjAdTerm S H (k + 1)) volume 0 1 :=
    (continuous_conjAdTerm S H (k + 1)).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul hu hv hu' hv'
  have hLHS : (∫ τ in (0 : ℝ)..1,
      (((1 - τ) ^ M / (M.factorial : ℝ) : ℝ) : ℂ) • conjAdTerm S H k τ) =
      ∫ τ in (0 : ℝ)..1, u' τ • conjAdTerm S H k τ := by
    refine intervalIntegral.integral_congr fun τ _ => ?_
    exact Complex.coe_smul (u' τ) (conjAdTerm S H k τ)
  have hRHS : (∫ τ in (0 : ℝ)..1,
      (((1 - τ) ^ (M + 1) / ((M + 1).factorial : ℝ) : ℝ) : ℂ) •
        conjAdTerm S H (k + 1) τ) =
      -(∫ τ in (0 : ℝ)..1, u τ • conjAdTerm S H (k + 1) τ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [Complex.coe_smul]
    simp only [u, neg_smul, neg_neg]
  have hv0 : u 1 • conjAdTerm S H k 1 - u 0 • conjAdTerm S H k 0 =
      ((-Complex.I) ^ k / ((M + 1).factorial : ℂ)) • adMat S k H := by
    have hu1 : u 1 = 0 := by simp [u]
    have hu0 : u 0 = -(((M + 1).factorial : ℝ)⁻¹) := by simp [u]
    have hc0 : conjAdTerm S H k 0 = (-Complex.I) ^ k • adMat S k H := by
      simp [conjAdTerm]
    rw [hu1, zero_smul, zero_sub, hu0, neg_smul, neg_neg, hc0,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    congr 1
    push_cast
    ring
  rw [hLHS, hRHS, hibp, hv0]
  abel

/-- Taylor expansion with integral remainder of order `M` for `exp (-i S) * H * exp (i S)`. -/
theorem exp_conj_taylor_integral_remainder (S H : Matrix ι ι ℂ) (M : ℕ) :
    NormedSpace.exp (-Complex.I • S) * H * NormedSpace.exp (Complex.I • S) =
      (∑ r ∈ Finset.range (M + 1), ((-Complex.I) ^ r / (r.factorial : ℂ)) • adMat S r H) +
        ∫ τ in (0 : ℝ)..1,
          (((1 - τ) ^ M / (M.factorial : ℝ) : ℝ) : ℂ) •
            (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S) *
              ((-Complex.I) ^ (M + 1) • adMat S (M + 1) H) *
              NormedSpace.exp (((τ : ℂ) * Complex.I) • S)) := by
  induction M with
  | zero =>
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ => hasDerivAt_conjAdTerm S H 0 τ)
        ((continuous_conjAdTerm S H 1).intervalIntegrable 0 1)
      have h0 : conjAdTerm S H 0 0 = H := by simp [conjAdTerm]
      have h1 : conjAdTerm S H 0 1 =
          NormedSpace.exp (-Complex.I • S) * H * NormedSpace.exp (Complex.I • S) := by
        simp [conjAdTerm, neg_smul]
      rw [h0, h1] at hFTC
      have heq : NormedSpace.exp (-Complex.I • S) * H * NormedSpace.exp (Complex.I • S) =
          H + ∫ τ in (0 : ℝ)..1, conjAdTerm S H 1 τ := by
        rw [hFTC]; abel
      simpa [conjAdTerm] using heq
  | succ M ih =>
      have hstep := intervalIntegral_conjAdTerm_step S H (M + 1) M
      simp only [conjAdTerm] at hstep
      rw [ih, hstep, ← add_assoc, ← Finset.sum_range_succ]

/-- Taylor expansion with integral remainder of order `M` for the unit-interval conjugation average
`∫ τ in 0..1, exp (-τ i S) H exp (τ i S)`. -/
theorem integral_exp_conj_taylor_remainder (S H : Matrix ι ι ℂ) (M : ℕ) :
    ∫ τ in (0 : ℝ)..1,
        NormedSpace.exp (((-τ : ℂ) * Complex.I) • S) * H *
          NormedSpace.exp (((τ : ℂ) * Complex.I) • S) =
      (∑ r ∈ Finset.range M, ((-Complex.I) ^ r / ((r + 1).factorial : ℂ)) • adMat S r H) +
        ∫ τ in (0 : ℝ)..1,
          (((1 - τ) ^ M / (M.factorial : ℝ) : ℝ) : ℂ) •
            (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S) *
              ((-Complex.I) ^ M • adMat S M H) *
              NormedSpace.exp (((τ : ℂ) * Complex.I) • S)) := by
  induction M with
  | zero =>
      simp
  | succ M ih =>
      rw [ih, Finset.sum_range_succ, add_assoc]
      congr 1
      simpa only [conjAdTerm] using intervalIntegral_conjAdTerm_step S H M M

private lemma hasDerivAt_exp_I_smul {S : ℝ → Matrix ι ι ℂ} {S' : Matrix ι ι ℂ} {u : ℝ}
    (hS : HasDerivAt S S' u) :
    HasDerivAt (fun r => NormedSpace.exp (Complex.I • S r))
      (Complex.I • (NormedSpace.exp (Complex.I • S u) *
        ∫ τ in (0 : ℝ)..1,
          NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' *
            NormedSpace.exp (((τ : ℂ) * Complex.I) • S u))) u := by
  have hIS : HasDerivAt (fun r => Complex.I • S r) (Complex.I • S') u :=
    hS.const_smul Complex.I
  refine (hasDerivAt_exp_comp hIS).congr_deriv ?_
  have hint :
      (∫ τ in (0 : ℝ)..1,
        NormedSpace.exp ((-τ : ℂ) • (Complex.I • S u)) * (Complex.I • S') *
          NormedSpace.exp ((τ : ℂ) • (Complex.I • S u))) =
      Complex.I • ∫ τ in (0 : ℝ)..1,
        NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' *
          NormedSpace.exp (((τ : ℂ) * Complex.I) • S u) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [hint, Algebra.mul_smul_comm]

/-- Left logarithmic derivative of `r ↦ exp (i S r)` at `u`:
`exp (-i S u) * deriv (fun r => exp (i S r)) u = i • ∫ τ in 0..1, exp (-τ i S u) S' exp (τ i S u)`.
-/
theorem hasDerivAt_exp_I_smul_conj_left {S : ℝ → Matrix ι ι ℂ} {S' : Matrix ι ι ℂ} {u : ℝ}
    (hS : HasDerivAt S S' u) :
    NormedSpace.exp (-Complex.I • S u) * deriv (fun r => NormedSpace.exp (Complex.I • S r)) u =
      Complex.I • ∫ τ in (0 : ℝ)..1,
        NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' *
          NormedSpace.exp (((τ : ℂ) * Complex.I) • S u) := by
  rw [(hasDerivAt_exp_I_smul hS).deriv, Algebra.mul_smul_comm, neg_smul,
    Matrix.exp_neg_mul_exp_mul]

/-- Derivative of conjugation `r ↦ exp (i S r) * ρ₀ * exp (-i S r)` at `u` along a differentiable
matrix path `S : ℝ → Matrix ι ι ℂ`. -/
theorem hasDerivAt_exp_I_smul_conj {S : ℝ → Matrix ι ι ℂ} {S' : Matrix ι ι ℂ} {u : ℝ}
    (hS : HasDerivAt S S' u) (ρ₀ : Matrix ι ι ℂ) :
    HasDerivAt
      (fun r => NormedSpace.exp (Complex.I • S r) * ρ₀ * NormedSpace.exp (-Complex.I • S r))
      (Complex.I • (NormedSpace.exp (Complex.I • S u) *
        ((∫ τ in (0 : ℝ)..1,
          NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' *
            NormedSpace.exp (((τ : ℂ) * Complex.I) • S u)) * ρ₀ -
          ρ₀ * (∫ τ in (0 : ℝ)..1,
            NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' *
              NormedSpace.exp (((τ : ℂ) * Complex.I) • S u))) *
        NormedSpace.exp (-Complex.I • S u))) u := by
  let I_S : Matrix ι ι ℂ := ∫ τ in (0 : ℝ)..1,
    NormedSpace.exp (((-τ : ℂ) * Complex.I) • S u) * S' *
      NormedSpace.exp (((τ : ℂ) * Complex.I) • S u)
  have hP : HasDerivAt (fun r => NormedSpace.exp (Complex.I • S r))
      (Complex.I • (NormedSpace.exp (Complex.I • S u) * I_S)) u :=
    hasDerivAt_exp_I_smul hS
  have hneg_diff : HasDerivAt (fun r => (-Complex.I) • S r) ((-Complex.I) • S') u :=
    hS.const_smul (-Complex.I)
  obtain ⟨Dminus, hM⟩ : ∃ Dminus, HasDerivAt (fun r => NormedSpace.exp (-Complex.I • S r))
      Dminus u := by
    have h := hasDerivAt_exp_comp hneg_diff
    refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)⟩
    simp only [neg_smul]
  have hprod : HasDerivAt
      (fun r => NormedSpace.exp (Complex.I • S r) * NormedSpace.exp (-Complex.I • S r)) 0 u := by
    have hconst : (fun r : ℝ =>
        NormedSpace.exp (Complex.I • S r) * NormedSpace.exp (-Complex.I • S r)) = fun _ => 1 := by
      funext r
      rw [neg_smul]
      exact Matrix.exp_mul_exp_neg (Complex.I • S r)
    rw [hconst]
    exact hasDerivAt_const u 1
  have hprod_rule := hP.fun_mul hM
  have hzero : Complex.I • (NormedSpace.exp (Complex.I • S u) * I_S) *
      NormedSpace.exp (-Complex.I • S u) + NormedSpace.exp (Complex.I • S u) * Dminus = 0 :=
    hprod_rule.unique hprod
  have hDminus_eq : Dminus = -(Complex.I • (I_S * NormedSpace.exp (-Complex.I • S u))) := by
    have hmul := congrArg (fun X => NormedSpace.exp (-Complex.I • S u) * X) hzero
    simp only [mul_add, mul_zero] at hmul
    rw [← mul_assoc, Algebra.mul_smul_comm, ← mul_assoc, neg_smul,
      Matrix.exp_neg_mul_exp, Matrix.one_mul, Matrix.exp_neg_mul_exp_mul,
      Algebra.smul_mul_assoc, ← neg_smul] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  rw [hDminus_eq] at hM
  refine ((hP.mul_const ρ₀).fun_mul hM).congr_deriv ?_
  dsimp only [I_S]
  rw [mul_sub, sub_mul, smul_sub, sub_eq_add_neg]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_neg, Matrix.mul_assoc]

end Duhamel

/-! ### 2. Spectral Ground-State Projection and Inverse Liouvillian -/

section SpectralGroundProj

/-- Normalized spectral projection onto the minimum-eigenvalue eigenspace of a Hermitian
matrix `K`. -/
def spectralGroundProj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : Matrix ι ι ℂ} (hK : K.IsHermitian) : Matrix ι ι ℂ :=
  let n : ℕ := Fintype.card ι
  let emin : ℝ := hK.eigenvalues₀ ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let mult : ℕ := (Finset.univ.filter fun j : Fin n => hK.eigenvalues₀ j = emin).card
  let D : Matrix ι ι ℂ :=
    Matrix.diagonal fun i =>
      if hK.eigenvalues i = emin then (mult : ℂ)⁻¹ else 0
  (hK.eigenvectorUnitary : Matrix ι ι ℂ) * D *
    (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

/-- Definitional unfolding of `PaperLib.QuantumSpin.spectralGroundProj`. -/
theorem spectralGroundProj_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : Matrix ι ι ℂ} (hK : K.IsHermitian) :
    spectralGroundProj hK =
      let n : ℕ := Fintype.card ι
      let emin : ℝ := hK.eigenvalues₀ ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let mult : ℕ := (Finset.univ.filter fun j : Fin n => hK.eigenvalues₀ j = emin).card
      let D : Matrix ι ι ℂ :=
        Matrix.diagonal fun i =>
          if hK.eigenvalues i = emin then (mult : ℂ)⁻¹ else 0
      (hK.eigenvectorUnitary : Matrix ι ι ℂ) * D *
        (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  unfold spectralGroundProj
  rfl

private lemma l2_opNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : ‖(U : Matrix ι ι ℂ)‖ ≤ 1 := by
  have hsq : ‖(U : Matrix ι ι ℂ)‖ * ‖(U : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self (U : Matrix ι ι ℂ)]
    change ‖star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)‖ ≤ 1
    rw [Unitary.coe_star_mul_self]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg (U : Matrix ι ι ℂ)]

/-- Trace bound against the normalized ground-state projection:
`‖(M * spectralGroundProj hK).trace‖ ≤ ‖M‖`. -/
theorem norm_trace_mul_spectralGroundProj_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : Matrix ι ι ℂ} (hK : K.IsHermitian) (M : Matrix ι ι ℂ) :
    ‖(M * spectralGroundProj hK).trace‖ ≤ ‖M‖ := by
  let n : ℕ := Fintype.card ι
  let emin : ℝ := hK.eigenvalues₀ ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let mult : ℕ := (Finset.univ.filter fun j : Fin n => hK.eigenvalues₀ j = emin).card
  let dReal : ι → ℝ := fun i => if hK.eigenvalues i = emin then (mult : ℝ)⁻¹ else 0
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i => (dReal i : ℂ)
  let U : Matrix ι ι ℂ := (hK.eigenvectorUnitary : Matrix ι ι ℂ)
  have hproj : spectralGroundProj hK = U * D * Uᴴ := by
    rw [spectralGroundProj_def]
    change U * Matrix.diagonal
        (fun i => if hK.eigenvalues i = emin then (mult : ℂ)⁻¹ else 0) * Uᴴ = U * D * Uᴴ
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : hK.eigenvalues i = emin <;> simp [D, dReal, hi]
    · simp [D, hij]
  rw [hproj]
  have htr : (M * (U * D * Uᴴ)).trace = ∑ i : ι, (Uᴴ * M * U) i i * (dReal i : ℂ) := by
    have h1 : (M * (U * D * Uᴴ)).trace = (Uᴴ * (M * (U * D))).trace := by
      rw [← Matrix.mul_assoc M (U * D) Uᴴ, Matrix.trace_mul_comm]
    rw [h1, ← Matrix.mul_assoc Uᴴ M (U * D), ← Matrix.mul_assoc (Uᴴ * M) U D]
    simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.mul_diagonal]
  rw [htr]
  have hU : ‖U‖ ≤ 1 := l2_opNorm_unitary_le_one hK.eigenvectorUnitary
  have hUstar : ‖Uᴴ‖ ≤ 1 := by simpa [Matrix.l2_opNorm_conjTranspose] using hU
  have hUMU : ‖Uᴴ * M * U‖ ≤ ‖M‖ := by
    calc ‖Uᴴ * M * U‖ ≤ ‖Uᴴ‖ * ‖M‖ * ‖U‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖M‖ * 1 := by gcongr
      _ = ‖M‖ := by ring
  have hd_nonneg (i : ι) : 0 ≤ dReal i := by
    by_cases hi : hK.eigenvalues i = emin <;> simp [dReal, hi]
  have hmult_pos : 0 < mult := by
    refine Finset.card_pos.mpr ⟨⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, ?_⟩
    simp [emin]
  have hcard_eq : (Finset.univ.filter fun i : ι => hK.eigenvalues i = emin).card = mult := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin n)
    refine Finset.card_bij (fun i _ => e.symm i) (fun i hi => ?_)
      (fun i₁ _ i₂ _ h => e.symm.injective h) (fun j hj => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [← hK.eigenvalues_apply_equivOfCardEq (e.symm i), e.apply_symm_apply]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨e j, ?_, e.symm_apply_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hK.eigenvalues_apply_equivOfCardEq j]
  have hsum_d : ∑ i : ι, dReal i = 1 := by
    calc ∑ i : ι, dReal i
        = ∑ i ∈ Finset.univ.filter (fun i : ι => hK.eigenvalues i = emin), (mult : ℝ)⁻¹ := by
          rw [Finset.sum_filter]
      _ = (mult : ℝ) * (mult : ℝ)⁻¹ := by
          rw [Finset.sum_const, hcard_eq, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hmult_pos.ne')
  calc ‖∑ i : ι, (Uᴴ * M * U) i i * (dReal i : ℂ)‖
      ≤ ∑ i : ι, ‖(Uᴴ * M * U) i i * (dReal i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ‖M‖ * dReal i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd_nonneg i)]
          exact mul_le_mul_of_nonneg_right
            ((Matrix.norm_apply_le_l2_opNorm (Uᴴ * M * U) i i).trans hUMU) (hd_nonneg i)
    _ = ‖M‖ := by rw [← Finset.mul_sum, hsum_d, mul_one]

/-- `K` commutes with its normalized spectral ground-state projection `spectralGroundProj hK`. -/
theorem commute_spectralGroundProj_self {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : Matrix ι ι ℂ} (hK : K.IsHermitian) :
    K * spectralGroundProj hK = spectralGroundProj hK * K := by
  rw [spectralGroundProj_def]
  let U : Matrix ι ι ℂ := (hK.eigenvectorUnitary : Matrix ι ι ℂ)
  let Λ : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hK.eigenvalues)
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i =>
    if hK.eigenvalues i = hK.eigenvalues₀ ⟨Fintype.card ι - 1,
        Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ then
      ((Finset.univ.filter fun j : Fin (Fintype.card ι) =>
        hK.eigenvalues₀ j = hK.eigenvalues₀ ⟨Fintype.card ι - 1,
          Nat.sub_lt Fintype.card_pos Nat.one_pos⟩).card : ℂ)⁻¹
    else 0
  have hK_eq : K = U * Λ * Uᴴ := by
    simpa [U, Λ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hK.spectral_theorem
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have hdiag : Λ * D = D * Λ := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  calc K * (U * D * Uᴴ)
      = U * Λ * (Uᴴ * U) * D * Uᴴ := by rw [hK_eq]; simp only [Matrix.mul_assoc]
    _ = U * (Λ * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * (D * Λ) * Uᴴ := by rw [hdiag]
    _ = U * D * (Uᴴ * U) * Λ * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U * D * Uᴴ) * K := by rw [hK_eq]; simp only [Matrix.mul_assoc]

end SpectralGroundProj

section InverseLiouvillian

/-- Continuity of the Fourier integral `p ↦ ∫ t, exp (-i p t) w(t)` for any `L¹` function
`w : ℝ → ℝ`. -/
theorem continuous_fourier_of_integrable {w : ℝ → ℝ} (hw : MeasureTheory.Integrable w) :
    Continuous fun p : ℝ =>
      ∫ t : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) * (w t : ℂ) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun t => ‖w t‖) ?_ ?_ hw.norm ?_
  · intro p
    have hexp : Continuous fun t : ℝ => Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) := by
      fun_prop
    have hwC : AEStronglyMeasurable (fun t : ℝ => (w t : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp hw).aestronglyMeasurable
    exact hexp.aestronglyMeasurable.mul hwC
  · intro p
    refine Filter.Eventually.of_forall fun t => ?_
    have hexp : -Complex.I * (p : ℂ) * (t : ℂ) = ((-p * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  · refine Filter.Eventually.of_forall fun t => ?_
    fun_prop

/-- Closed-support extension for Fourier transforms of `L¹` functions: vanishing for `g < |p|`
implies vanishing for `g ≤ |p|`. -/
theorem fourier_eq_zero_of_abs_ge {w : ℝ → ℝ} {g : ℝ}
    (hw : MeasureTheory.Integrable w)
    (hsupp : ∀ p : ℝ, g < |p| →
      ∫ t : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) * (w t : ℂ) = 0)
    {p : ℝ} (hp : g ≤ |p|) :
    ∫ t : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) * (w t : ℂ) = 0 := by
  by_cases hlt : g < |p|
  · exact hsupp p hlt
  have heq : |p| = g := le_antisymm (not_lt.mp hlt) hp
  let F : ℝ → ℂ := fun q =>
    ∫ t : ℝ, Complex.exp (-Complex.I * (q : ℂ) * (t : ℂ)) * (w t : ℂ)
  have hcont : Continuous F := continuous_fourier_of_integrable hw
  by_cases hp0 : 0 ≤ p
  · let q : ℕ → ℝ := fun n => p + ((n + 1 : ℕ) : ℝ)⁻¹
    have hq_lim : Filter.Tendsto q Filter.atTop (𝓝 p) := by
      simpa only [q, add_zero] using
        (tendsto_const_nhds (x := p)).add
          ((Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat)
    have hFq : ∀ n : ℕ, F (q n) = 0 := by
      intro n
      apply hsupp (q n)
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hqn_nonneg : 0 ≤ q n := add_nonneg hp0 hpos.le
      rw [abs_of_nonneg hqn_nonneg, ← heq, abs_of_nonneg hp0]
      linarith
    have hlim : Filter.Tendsto (fun n => F (q n)) Filter.atTop (𝓝 (F p)) :=
      hcont.continuousAt.tendsto.comp hq_lim
    simp only [hFq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · push Not at hp0
    let q : ℕ → ℝ := fun n => p - ((n + 1 : ℕ) : ℝ)⁻¹
    have hq_lim : Filter.Tendsto q Filter.atTop (𝓝 p) := by
      simpa only [q, sub_zero] using
        (tendsto_const_nhds (x := p)).sub
          ((Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat)
    have hFq : ∀ n : ℕ, F (q n) = 0 := by
      intro n
      apply hsupp (q n)
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hqn_neg : q n < 0 := sub_neg.mpr (hp0.trans hpos)
      rw [abs_of_neg hqn_neg, ← heq, abs_of_neg hp0]
      simp only [q]
      linarith
    have hlim : Filter.Tendsto (fun n => F (q n)) Filter.atTop (𝓝 (F p)) :=
      hcont.continuousAt.tendsto.comp hq_lim
    simp only [hFq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma integrable_abs_mul_exp_neg_rpow {p₀ : ℝ} (hp₀ : 0 < p₀) :
    MeasureTheory.Integrable fun t : ℝ => |t| * Real.exp (-|t| ^ p₀) := by
  let N : ℕ := Nat.ceil (3 / p₀)
  have hNp : (3 : ℝ) ≤ (N : ℝ) * p₀ := by
    have hceil : 3 / p₀ ≤ N := Nat.le_ceil _
    exact (div_le_iff₀ hp₀).mp hceil
  let C₀ : ℝ := 2 * max (1 : ℝ) (N.factorial : ℝ)
  have hdom : MeasureTheory.Integrable fun t : ℝ => C₀ * (1 + t ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul C₀
  have hcont : Continuous fun t : ℝ => |t| * Real.exp (-|t| ^ p₀) :=
    continuous_abs.mul (Real.continuous_exp.comp
      ((continuous_abs.rpow_const fun _ => Or.inr hp₀.le).neg))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (Real.exp_pos _).le)]
  by_cases ht : |t| ≤ 1
  · have hexp_le : Real.exp (-|t| ^ p₀) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact Real.rpow_nonneg (abs_nonneg t) p₀
    have h1 : |t| * Real.exp (-|t| ^ p₀) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg t)).trans (by simpa using ht)
    have ht2 : t ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg t]
    have hinv : (1 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      linarith
    have hC0 : (2 : ℝ) ≤ C₀ := by
      dsimp [C₀]
      linarith [le_max_left (1 : ℝ) (N.factorial : ℝ)]
    exact h1.trans (hinv.trans (mul_le_mul_of_nonneg_right hC0 (inv_nonneg.mpr (by positivity))))
  · push Not at ht
    have hy_pos : 0 < |t| ^ p₀ := Real.rpow_pos_of_pos (zero_lt_one.trans ht) p₀
    have hpow_exp : (|t| ^ p₀) ^ N / (N.factorial : ℝ) ≤ Real.exp (|t| ^ p₀) :=
      Real.pow_div_factorial_le_exp (|t| ^ p₀) hy_pos.le N
    have hexp_bound : Real.exp (-|t| ^ p₀) ≤ (N.factorial : ℝ) / (|t| ^ p₀) ^ N := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hy_pos N), inv_mul_le_iff₀ (Real.exp_pos _)]
      exact (div_le_iff₀ (by positivity)).mp hpow_exp
    have hrpow_ge : |t| ^ (3 : ℕ) ≤ (|t| ^ p₀) ^ N := by
      rw [← Real.rpow_natCast (|t| ^ p₀) N, ← Real.rpow_mul (abs_nonneg t),
        ← Real.rpow_natCast |t| 3]
      refine Real.rpow_le_rpow_of_exponent_le ht.le ?_
      push_cast
      linarith
    have ht_pos : 0 < |t| := zero_lt_one.trans ht
    have hstep : |t| * Real.exp (-|t| ^ p₀) ≤ (N.factorial : ℝ) / t ^ 2 := by
      calc |t| * Real.exp (-|t| ^ p₀)
          ≤ |t| * ((N.factorial : ℝ) / (|t| ^ p₀) ^ N) :=
            mul_le_mul_of_nonneg_left hexp_bound (abs_nonneg t)
        _ ≤ |t| * ((N.factorial : ℝ) / |t| ^ 3) := by
            gcongr
        _ = (N.factorial : ℝ) / |t| ^ 2 := by
            field_simp [ht_pos.ne']
        _ = (N.factorial : ℝ) / t ^ 2 := by rw [sq_abs]
    have ht2_ge : 1 ≤ t ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hinv2 : (t ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [inv_eq_one_div (t ^ 2), inv_eq_one_div (1 + t ^ 2), mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hC0 : 2 * (N.factorial : ℝ) ≤ C₀ := by
      dsimp [C₀]
      linarith [le_max_right (1 : ℝ) (N.factorial : ℝ)]
    calc |t| * Real.exp (-|t| ^ p₀)
        ≤ (N.factorial : ℝ) * (t ^ 2)⁻¹ := by simpa [div_eq_mul_inv] using hstep
      _ ≤ (N.factorial : ℝ) * (2 * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv2 (Nat.cast_nonneg _)
      _ = (2 * (N.factorial : ℝ)) * (1 + t ^ 2)⁻¹ := by ring
      _ ≤ C₀ * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hC0 (inv_nonneg.mpr (by positivity))

private lemma norm_exp_I_mul_hermitian_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ) :
    ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H)‖ ≤ 1 := by
  let A : Matrix ι ι ℂ := NormedSpace.exp ((Complex.I * (s : ℂ)) • H)
  have hAstar : Aᴴ = NormedSpace.exp (-((Complex.I * (s : ℂ)) • H)) := by
    dsimp [A]
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, ← neg_smul]
    congr 1
    ring_nf
  have hsq : ‖A‖ * ‖A‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self A, hAstar, Matrix.exp_neg_mul_exp]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg A]

private lemma norm_exp_neg_I_mul_hermitian_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ) :
    ‖NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)‖ ≤ 1 := by
  simpa [neg_mul] using norm_exp_I_mul_hermitian_le_one hH (-s)

/-- Integrability of the outer integrand defining the inverse Liouvillian `I_{H, w}(W)` when
`H` is Hermitian and `w` is `L¹` with sub-exponential decay `|w t| ≤ C exp (-|t|^p₀)`. -/
theorem integrable_invLiouvillian_integrand {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (W : Matrix ι ι ℂ) {w : ℝ → ℝ}
    (hw : MeasureTheory.Integrable w) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hdecay : ∃ C > 0, ∀ t : ℝ, |w t| ≤ C * Real.exp (-|t| ^ p₀)) :
    MeasureTheory.Integrable fun t : ℝ =>
      (w t : ℂ) • ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  obtain ⟨C, hC_pos, hC⟩ := hdecay
  let G : ℝ → Matrix ι ι ℂ := fun t =>
    ∫ s in (0 : ℝ)..t,
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)
  have hg_cont : Continuous fun s : ℝ =>
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) := by
    have h1 : Continuous fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) :=
      exp_continuous.comp ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)
    have h2 : Continuous fun s : ℝ => NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) :=
      exp_continuous.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg.smul continuous_const)
    exact (h1.mul continuous_const).mul h2
  have hG_cont : Continuous G := Differentiable.continuous fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).differentiableAt
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (w t : ℂ) • G t) volume :=
    (Complex.ofRealCLM.integrable_comp hw).aestronglyMeasurable.smul hG_cont.aestronglyMeasurable
  have hdom : MeasureTheory.Integrable fun t : ℝ =>
      (C * ‖W‖) * (|t| * Real.exp (-|t| ^ p₀)) :=
    (integrable_abs_mul_exp_neg_rpow hp₀).const_mul (C * ‖W‖)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
  have hG_bound : ‖G t‖ ≤ ‖W‖ * |t| := by
    have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t,
        ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)‖ ≤ ‖W‖ := by
      intro s _
      calc ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)‖
          ≤ ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H)‖ * ‖W‖ *
              ‖NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖W‖ * 1 := by
            gcongr
            · exact norm_exp_I_mul_hermitian_le_one hH s
            · exact norm_exp_neg_I_mul_hermitian_le_one hH s
        _ = ‖W‖ := by ring
    simpa [G, sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  calc ‖(w t : ℂ) • G t‖
      = |w t| * ‖G t‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (C * Real.exp (-|t| ^ p₀)) * (‖W‖ * |t|) :=
        mul_le_mul (hC t) hG_bound (norm_nonneg _) (mul_nonneg hC_pos.le (Real.exp_pos _).le)
    _ = (C * ‖W‖) * (|t| * Real.exp (-|t| ^ p₀)) := by ring

private def conjTransposeLI (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →ₗᵢ[ℝ] Matrix ι ι ℂ where
  toFun A := Aᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' r A := by
    ext i j
    simp [Matrix.conjTranspose_apply, Complex.real_smul]
  norm_map' := Matrix.l2_opNorm_conjTranspose

/-- Hermiticity of the inverse Liouvillian `I_{H, w}(W)` whenever `H` and `W` are Hermitian. -/
theorem isHermitian_invLiouvillianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H W : Matrix ι ι ℂ} (hH : H.IsHermitian) (hW : W.IsHermitian) (w : ℝ → ℝ) :
    (∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t,
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)).IsHermitian := by
  change (conjTransposeLI ι (∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t,
    NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
      NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))) = _
  rw [← (conjTransposeLI ι).integral_comp_comm]
  congr 1
  funext t
  change ((w t : ℂ) • ∫ s in (0 : ℝ)..t,
    NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
      NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  change (conjTransposeLI ι (∫ s in (0 : ℝ)..t,
    NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
      NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))) = _
  rw [← (conjTransposeLI ι).intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr fun s _ => ?_
  change (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
    NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, hW.eq]
  have h1 : (NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))ᴴ =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 1
    simp [neg_mul]
  have h2 : (NormedSpace.exp ((Complex.I * (s : ℂ)) • H))ᴴ =
      NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 1
    simp [neg_mul]
  rw [h1, h2]

private def entryConjCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A => (Uᴴ * A * U) i j
      map_add' := fun A B => by
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r A => by
        simp [Complex.real_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    (‖Uᴴ‖ * ‖U‖)
    fun A => by
      calc ‖(Uᴴ * A * U) i j‖
          ≤ ‖Uᴴ * A * U‖ := Matrix.norm_apply_le_l2_opNorm _ i j
        _ ≤ ‖Uᴴ‖ * ‖A‖ * ‖U‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = (‖Uᴴ‖ * ‖U‖) * ‖A‖ := by ring

private lemma entryConjCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (i j : ι) (A : Matrix ι ι ℂ) :
    entryConjCLM U i j A = (Uᴴ * A * U) i j := rfl

private lemma spectral_gap_abs_diff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {g : ℝ} (hg : 0 < g)
    (hcard : 2 ≤ Fintype.card ι)
    (hgap : g ≤
      hH.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ -
      hH.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩)
    {i j : ι}
    (hne : ¬(hH.eigenvalues i =
        hH.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ↔
      hH.eigenvalues j =
        hH.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) :
    g ≤ |-(hH.eigenvalues i - hH.eigenvalues j)| := by
  let n : ℕ := Fintype.card ι
  let emin : ℝ := hH.eigenvalues₀ ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hge_of_ne : ∀ k : ι, hH.eigenvalues k ≠ emin → emin + g ≤ hH.eigenvalues k := by
    intro k hk
    let e := Fintype.equivOfCardEq (Fintype.card_fin n)
    have hval : hH.eigenvalues k = hH.eigenvalues₀ (e.symm k) := by
      rw [← hH.eigenvalues_apply_equivOfCardEq (e.symm k), e.apply_symm_apply]
    have hn_pos : 0 < n := Fintype.card_pos
    have hlt_n : (e.symm k : ℕ) < n := (e.symm k).isLt
    have hlt : (e.symm k : ℕ) < n - 1 := by
      by_contra hnot
      push Not at hnot
      have heq_idx : e.symm k = ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
        Fin.ext (by dsimp only; omega)
      apply hk
      rw [hval, heq_idx]
    have hle_idx : (e.symm k : ℕ) ≤ n - 2 := by omega
    have hle_ev : hH.eigenvalues₀ ⟨n - 2, by omega⟩ ≤ hH.eigenvalues₀ (e.symm k) :=
      hH.eigenvalues₀_antitone hle_idx
    linarith [hgap]
  by_cases hi : hH.eigenvalues i = emin
  · have hj : hH.eigenvalues j ≠ emin := fun hj => hne (iff_of_true hi hj)
    have hge := hge_of_ne j hj
    rw [abs_neg, abs_of_nonpos (by linarith [hi, hge])]
    linarith [hi, hge]
  · have hj : hH.eigenvalues j = emin := by
      by_contra hj
      exact hne (iff_of_false hi hj)
    have hge := hge_of_ne i hi
    rw [abs_neg, abs_of_nonneg (by linarith [hj, hge])]
    linarith [hj, hge]

/-- Ground-state commutation for the inverse Liouvillian perturbation:
for a Hermitian Hamiltonian `H` with spectral gap `g > 0` above its ground-state energy and a
normalized `L¹` sub-exponentially decaying filter function `w` bandlimited to `[-g, g]`,
`W + i [H, I_{H, w}(W)]` commutes with `spectralGroundProj hH`. -/
theorem commute_add_iComm_invLiouvillian_spectralGroundProj
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (W : Matrix ι ι ℂ)
    {w : ℝ → ℝ} {g p₀ : ℝ} (hg : 0 < g) (hcard : 2 ≤ Fintype.card ι)
    (hgap : g ≤
      hH.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ -
      hH.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩)
    (hw_int : MeasureTheory.Integrable w) (hw_mass : (∫ t : ℝ, w t) = 1)
    (hw_supp : ∀ p : ℝ, g < |p| →
      ∫ t : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) * (w t : ℂ) = 0)
    (hp₀ : 0 < p₀) (hdecay : ∃ C > 0, ∀ t : ℝ, |w t| ≤ C * Real.exp (-|t| ^ p₀)) :
    let I_W : Matrix ι ι ℂ := ∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t,
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)
    let M : Matrix ι ι ℂ := W + Complex.I • (H * I_W - I_W * H)
    M * spectralGroundProj hH = spectralGroundProj hH * M := by
  intro I_W M
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  let n : ℕ := Fintype.card ι
  let emin : ℝ := hH.eigenvalues₀ ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let mult : ℕ := (Finset.univ.filter fun j : Fin n => hH.eigenvalues₀ j = emin).card
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let Λ : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i =>
    if hH.eigenvalues i = emin then (mult : ℂ)⁻¹ else 0
  have hproj : spectralGroundProj hH = U * D * Uᴴ :=
    spectralGroundProj_def hH
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hH_eq : H = U * Λ * Uᴴ := by
    simpa [U, Λ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hM_comm : (Uᴴ * M * U) * D = D * (Uᴴ * M * U) := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, D]
    by_cases heq : hH.eigenvalues i = emin ↔ hH.eigenvalues j = emin
    · by_cases hi : hH.eigenvalues i = emin
      · have hj : hH.eigenvalues j = emin := heq.mp hi
        rw [show (if hH.eigenvalues j = emin then (mult : ℂ)⁻¹ else 0) = (mult : ℂ)⁻¹ from
            ite_eq_left hj,
          show (if hH.eigenvalues i = emin then (mult : ℂ)⁻¹ else 0) = (mult : ℂ)⁻¹ from
            ite_eq_left hi]
        exact mul_comm _ _
      · have hj : hH.eigenvalues j ≠ emin := mt heq.mpr hi
        rw [show (if hH.eigenvalues j = emin then (mult : ℂ)⁻¹ else 0) = 0 from
            ite_eq_right hj,
          show (if hH.eigenvalues i = emin then (mult : ℂ)⁻¹ else 0) = 0 from
            ite_eq_right hi,
          mul_zero, zero_mul]
    · suffices hzero : (Uᴴ * M * U) i j = 0 by
        rw [hzero, zero_mul, mul_zero]
      have hInt_I_W : MeasureTheory.Integrable fun t : ℝ => (w t : ℂ) • ∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) :=
        integrable_invLiouvillian_integrand hH W hw_int hp₀ hdecay
      have hconj_exp : ∀ c : ℂ, Uᴴ * NormedSpace.exp (c • H) * U =
          Matrix.diagonal fun k => Complex.exp (c * (hH.eigenvalues k : ℂ)) := by
        intro c
        let φ : Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix ι ι ℂ :=
          (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star hH.eigenvectorUnitary)).toStarAlgHom
        have hφ_apply : ∀ A : Matrix ι ι ℂ, φ A = Uᴴ * A * U := fun A => by
          simp [φ, U, Matrix.star_eq_conjTranspose]
        have hφ_cont : Continuous φ := by
          have hfun : (φ : Matrix ι ι ℂ → Matrix ι ι ℂ) = fun A => Uᴴ * A * U :=
            funext hφ_apply
          rw [hfun]
          fun_prop
        have hφ_H : φ (c • H) = Matrix.diagonal fun k => c * (hH.eigenvalues k : ℂ) := by
          rw [hφ_apply]
          have h1 : Uᴴ * (c • H) * U = c • (Uᴴ * H * U) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          have h2 : Uᴴ * H * U = Λ := by
            calc Uᴴ * H * U
                = Uᴴ * (U * Λ * Uᴴ) * U := by conv_lhs => rw [hH_eq]
              _ = (Uᴴ * U) * Λ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
              _ = Λ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
          rw [h1, h2]
          ext a b
          by_cases hab : a = b <;> simp [Λ, hab, smul_eq_mul]
        rw [← hφ_apply, map_exp_of_mem_ball (𝕂 := ℂ) φ hφ_cont (c • H)
          (by simp [expSeries_radius_eq_top]), hφ_H, Matrix.exp_diagonal]
        ext a b
        by_cases hab : a = b <;> simp [hab, Complex.exp_eq_exp_ℂ]
      have hconj_term : ∀ s : ℝ,
          entryConjCLM U i j (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)) =
          (Uᴴ * W * U) i j *
            Complex.exp (Complex.I * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ)) :=
        fun s => by
          rw [entryConjCLM_apply]
          have heq_mul : Uᴴ * (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
                NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)) * U =
              (Uᴴ * NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * U) * (Uᴴ * W * U) *
                (Uᴴ * NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) * U) := by
            calc Uᴴ * (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
                    NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)) * U
                = (Uᴴ * NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * (U * Uᴴ)) * W *
                    ((U * Uᴴ) * NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) * U) := by
                  rw [hUU']
                  simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
              _ = _ := by simp only [Matrix.mul_assoc]
          rw [heq_mul, hconj_exp (Complex.I * (s : ℂ)),
            show -(Complex.I * (s : ℂ)) • H = (-Complex.I * (s : ℂ)) • H by
              congr 1; ring,
            hconj_exp (-Complex.I * (s : ℂ)), Matrix.mul_assoc, Matrix.diagonal_mul,
            Matrix.mul_diagonal]
          rw [mul_left_comm, ← Complex.exp_add]
          congr 1
          push_cast
          ring_nf
      have hI_W_entry : (Uᴴ * I_W * U) i j =
          (Uᴴ * W * U) i j * ∫ t : ℝ, (w t : ℂ) * ∫ s in (0 : ℝ)..t,
            Complex.exp
              (Complex.I * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ)) := by
        change entryConjCLM U i j I_W = _
        rw [← (entryConjCLM U i j).integral_comp_comm hInt_I_W]
        have hstep1 : ∀ t : ℝ, entryConjCLM U i j ((w t : ℂ) • ∫ s in (0 : ℝ)..t,
            NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
              NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)) =
            (w t : ℂ) * ((Uᴴ * W * U) i j * ∫ s in (0 : ℝ)..t,
              Complex.exp (Complex.I *
                ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ))) := fun t => by
          have hg_cont : Continuous fun s : ℝ =>
              NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
                NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) := by
            have h1 : Continuous fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) :=
              exp_continuous.comp
                ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)
            have h2 : Continuous fun s : ℝ => NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) :=
              exp_continuous.comp
                ((continuous_const.mul Complex.continuous_ofReal).neg.smul continuous_const)
            exact (h1.mul continuous_const).mul h2
          rw [show (w t : ℂ) • ∫ s in (0 : ℝ)..t,
              NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
                NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) =
              (w t : ℝ) • ∫ s in (0 : ℝ)..t,
                NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
                  NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) from Complex.coe_smul _ _,
            map_smul, ← (entryConjCLM U i j).intervalIntegral_comp_comm
              (hg_cont.intervalIntegrable 0 t),
            Complex.real_smul]
          congr 1
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun s _ => hconj_term s
        simp_rw [hstep1]
        have hre : (fun t : ℝ => (w t : ℂ) * ((Uᴴ * W * U) i j * ∫ s in (0 : ℝ)..t,
            Complex.exp
              (Complex.I * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ)))) =
            fun t : ℝ => (Uᴴ * W * U) i j * ((w t : ℂ) * ∫ s in (0 : ℝ)..t,
              Complex.exp
                (Complex.I * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ))) :=
          funext fun t => mul_left_comm _ _ _
        rw [hre, integral_const_mul]
      have hHI_W : (Uᴴ * (H * I_W) * U) i j =
          (hH.eigenvalues i : ℂ) * (Uᴴ * I_W * U) i j := by
        have heq : Uᴴ * (H * I_W) * U = Λ * (Uᴴ * I_W * U) := by
          rw [hH_eq]
          calc Uᴴ * (U * Λ * Uᴴ * I_W) * U
              = (Uᴴ * U) * Λ * (Uᴴ * I_W * U) := by simp only [Matrix.mul_assoc]
            _ = Λ * (Uᴴ * I_W * U) := by rw [hUU, Matrix.one_mul]
        rw [heq, Matrix.diagonal_mul]
        simp
      have hI_WH : (Uᴴ * (I_W * H) * U) i j =
          (Uᴴ * I_W * U) i j * (hH.eigenvalues j : ℂ) := by
        have heq : Uᴴ * (I_W * H) * U = (Uᴴ * I_W * U) * Λ := by
          rw [hH_eq]
          calc Uᴴ * (I_W * (U * Λ * Uᴴ)) * U
              = (Uᴴ * I_W * U) * Λ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
            _ = (Uᴴ * I_W * U) * Λ := by rw [hUU, Matrix.mul_one]
        rw [heq, Matrix.mul_diagonal]
        simp
      have hM_entry : (Uᴴ * M * U) i j =
          (Uᴴ * W * U) i j + Complex.I *
            (((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ)) * (Uᴴ * I_W * U) i j := by
        dsimp only [M]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, hHI_W, hI_WH]
        simp only [smul_eq_mul]
        push_cast
        ring
      let ω : ℝ := hH.eigenvalues i - hH.eigenvalues j
      have hgap_ω : g ≤ |-ω| := spectral_gap_abs_diff hH hg hcard hgap heq
      have hω_ne : ω ≠ 0 := by
        intro h0
        rw [h0, neg_zero, abs_zero] at hgap_ω
        linarith
      have hs_int (t : ℝ) :
          Complex.I * (ω : ℂ) * ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) =
            Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1 := by
        have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (r : ℂ)))
              (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) s := by
          intro s _
          have hc : HasDerivAt (fun r : ℝ => Complex.I * (ω : ℂ) * (r : ℂ))
              (Complex.I * (ω : ℂ)) s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (ω : ℂ))
          simpa [mul_comm (Complex.exp _)] using hc.cexp
        have hcont : Continuous fun s : ℝ =>
            Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) := by
          fun_prop
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont.intervalIntegrable 0 t)
        rw [← intervalIntegral.integral_const_mul, hFTC]
        simp
      have hfour_int : Integrable fun t : ℝ =>
          (w t : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1) := by
        have hwC : Integrable (fun t : ℝ => (w t : ℂ)) := Complex.ofRealCLM.integrable_comp hw_int
        refine (hwC.norm.const_mul 2).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
        · have hmeas_exp : Continuous fun t : ℝ =>
              Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1 := by fun_prop
          exact hwC.aestronglyMeasurable.mul hmeas_exp.aestronglyMeasurable
        · rw [norm_mul, Complex.norm_real]
          have hnorm1 : ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
            rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
          have hsub2 : ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1‖ ≤ 2 := by
            calc ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1‖
                ≤ ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [hnorm1, norm_one]; norm_num
          calc ‖w t‖ * ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1‖
              ≤ ‖w t‖ * 2 := mul_le_mul_of_nonneg_left hsub2 (norm_nonneg _)
            _ = 2 * ‖w t‖ := mul_comm _ _
      have hwC_mass : (∫ t : ℝ, (w t : ℂ)) = 1 := by
        have h1 : (∫ t : ℝ, Complex.ofRealCLM (w t)) = Complex.ofRealCLM (∫ t : ℝ, w t) :=
          Complex.ofRealCLM.integral_comp_comm hw_int
        simpa [Complex.ofRealCLM_apply, hw_mass] using h1
      have hfactor : (1 : ℂ) + Complex.I * (ω : ℂ) * ∫ t : ℝ, (w t : ℂ) *
            ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) =
          ∫ t : ℝ, Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ)) * (w t : ℂ) := by
        rw [← integral_const_mul]
        have hcongr : (fun t : ℝ => Complex.I * (ω : ℂ) *
              ((w t : ℂ) * ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))) =
            fun t : ℝ => (w t : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1) := by
          funext t
          rw [mul_left_comm, hs_int t]
        have hsum : (∫ t : ℝ, (w t : ℂ)) +
              (∫ t : ℝ, (w t : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1)) =
            ∫ t : ℝ, (w t : ℂ) +
              (w t : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1) := by
          change (∫ t : ℝ, Complex.ofRealCLM (w t)) + _ =
            ∫ t : ℝ, Complex.ofRealCLM (w t) +
              (w t : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1)
          exact (integral_add (Complex.ofRealCLM.integrable_comp hw_int) hfour_int).symm
        rw [hcongr]
        conv_lhs => arg 1; rw [← hwC_mass]
        rw [hsum]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        push_cast
        ring_nf
      rw [hM_entry, hI_W_entry]
      change (Uᴴ * W * U) i j + Complex.I * (ω : ℂ) *
          ((Uᴴ * W * U) i j * ∫ t : ℝ, (w t : ℂ) * ∫ s in (0 : ℝ)..t,
            Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) = 0
      rw [show (Uᴴ * W * U) i j + Complex.I * (ω : ℂ) *
            ((Uᴴ * W * U) i j * ∫ t : ℝ, (w t : ℂ) * ∫ s in (0 : ℝ)..t,
              Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) =
          (Uᴴ * W * U) i j * (1 + Complex.I * (ω : ℂ) * ∫ t : ℝ, (w t : ℂ) *
            ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) by ring,
        hfactor, fourier_eq_zero_of_abs_ge hw_int hw_supp hgap_ω, mul_zero]
  calc M * spectralGroundProj hH
      = U * ((Uᴴ * M * U) * D) * Uᴴ := by
        rw [hproj]
        calc M * (U * D * Uᴴ)
            = (U * Uᴴ) * M * (U * D * Uᴴ) := by rw [hUU', Matrix.one_mul]
          _ = U * ((Uᴴ * M * U) * D) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D * (Uᴴ * M * U)) * Uᴴ := by rw [hM_comm]
    _ = spectralGroundProj hH * M := by
        rw [hproj]
        calc U * (D * (Uᴴ * M * U)) * Uᴴ
            = (U * D * Uᴴ) * M * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = (U * D * Uᴴ) * M := by rw [hUU', Matrix.mul_one]

end InverseLiouvillian

end PaperLib.QuantumSpin

end
