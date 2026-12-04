/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Green Kernels, Renormalized Diagonal Monotonicity, and Eigenvalue Interlacing

This module develops the real-energy spectral representation and eigenvalue-interlacing theory for
unperturbed and subtracted (renormalized) Green kernels associated with Krein's resolvent formula:

1. **Bilinear spectral Green kernel, diagonal kernel, derivative kernel, and renormalization**:
   `LinearPMap.spectralGreenKernel`, `LinearPMap.spectralGreenKernel_conj`,
   `LinearPMap.spectralGreenDiag`, `LinearPMap.coe_spectralGreenDiag`,
   `LinearPMap.spectralGreenDeriv`, and `LinearPMap.renormSpectralGreenDiag` at subtraction energy
   `-s` with partial-fraction identity `LinearPMap.renormSpectralGreenDiag_eq_sub`.
2. **Differentiation and strict monotonicity on spectral gaps**: parametric derivatives
   `LinearPMap.hasDerivAt_spectralGreenDiag` and `LinearPMap.hasDerivAt_renormSpectralGreenDiag`,
   positivity `LinearPMap.spectralGreenDeriv_pos_of_discrete`, and strict monotonicity on `(u, v)`
   and `(-∞, E₀)`.
3. **Pole blow-up, `r → -∞` asymptotics, and interlacing**: subtype pole-isolation splittings,
   one-sided pole blow-up to `±∞`, lower-tail vanishing vs. divergence to `-∞`, and root existence
   and uniqueness on `(u, v)` and `(-∞, E₀)`.
4. **Concrete witnesses**: a two-pole regular system `LinearPMap.twoPoleSpectralGreenDiag` and a
   singular renormalized harmonic witness `LinearPMap.harmonicRenormGreenDiag`.

All results in this module rely strictly on standard Lean axioms.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate Topology

namespace LinearPMap

section Definitions

variable {X ι Λ : Type*} [MeasurableSpace Λ]

/-- Bilinear spectral Green kernel combining discrete modes and a continuum spectral integral. -/
def spectralGreenKernel (E : ι → ℝ) (φ : ι → X → ℂ) (μ : Measure Λ) (ℓ : Λ → ℝ)
    (χ : Λ → X → ℂ) (x y : X) (z : ℂ) : ℂ :=
  (∑' n : ι, φ n x * star (φ n y) / ((E n : ℂ) - z)) +
    ∫ lam, χ lam x * star (χ lam y) / ((ℓ lam : ℂ) - z) ∂μ

/-- Unapplied definitional unfolding of `LinearPMap.spectralGreenKernel`. -/
theorem spectralGreenKernel_def (E : ι → ℝ) (φ : ι → X → ℂ) (μ : Measure Λ) (ℓ : Λ → ℝ)
    (χ : Λ → X → ℂ) : spectralGreenKernel E φ μ ℓ χ = fun x y z ↦
      (∑' n : ι, φ n x * star (φ n y) / ((E n : ℂ) - z)) +
        ∫ lam, χ lam x * star (χ lam y) / ((ℓ lam : ℂ) - z) ∂μ := by rfl

@[simp, grind =] theorem spectralGreenKernel_apply (E : ι → ℝ) (φ : ι → X → ℂ) (μ : Measure Λ)
    (ℓ : Λ → ℝ) (χ : Λ → X → ℂ) (x y : X) (z : ℂ) :
    spectralGreenKernel E φ μ ℓ χ x y z =
      (∑' n : ι, φ n x * star (φ n y) / ((E n : ℂ) - z)) +
        ∫ lam, χ lam x * star (χ lam y) / ((ℓ lam : ℂ) - z) ∂μ := by rfl

/-- Conjugate symmetry `G₀(x, y; z̄) = conj (G₀(y, x; z))` of `LinearPMap.spectralGreenKernel`. -/
theorem spectralGreenKernel_conj (E : ι → ℝ) (φ : ι → X → ℂ) (μ : Measure Λ) (ℓ : Λ → ℝ)
    (χ : Λ → X → ℂ) (x y : X) (z : ℂ) :
    spectralGreenKernel E φ μ ℓ χ x y (star z) =
      star (spectralGreenKernel E φ μ ℓ χ y x z) := by
  rw [spectralGreenKernel_apply, spectralGreenKernel_apply, star_add]
  simp only [RCLike.star_def]
  rw [Complex.conj_tsum, ← integral_conj]
  exact congrArg₂ _ (tsum_congr fun _ ↦ by simp [mul_comm])
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm]))

/-- Real diagonal spectral Green function evaluated at real spectral parameter `r : ℝ`. -/
def spectralGreenDiag (E : ι → ℝ) (φa : ι → ℂ) (μ : Measure Λ) (ℓ : Λ → ℝ) (χa : Λ → ℂ)
    (r : ℝ) : ℝ :=
  (∑' n : ι, ‖φa n‖ ^ 2 / (E n - r)) + ∫ lam, ‖χa lam‖ ^ 2 / (ℓ lam - r) ∂μ

/-- Unapplied definitional unfolding of `LinearPMap.spectralGreenDiag`. -/
theorem spectralGreenDiag_def (E : ι → ℝ) (φa : ι → ℂ) (μ : Measure Λ) (ℓ : Λ → ℝ) (χa : Λ → ℂ) :
    spectralGreenDiag E φa μ ℓ χa = fun r ↦
      (∑' n : ι, ‖φa n‖ ^ 2 / (E n - r)) + ∫ lam, ‖χa lam‖ ^ 2 / (ℓ lam - r) ∂μ := by rfl

@[simp, grind =] theorem spectralGreenDiag_apply (E : ι → ℝ) (φa : ι → ℂ) (μ : Measure Λ)
    (ℓ : Λ → ℝ) (χa : Λ → ℂ) (r : ℝ) :
    spectralGreenDiag E φa μ ℓ χa r =
      (∑' n : ι, ‖φa n‖ ^ 2 / (E n - r)) + ∫ lam, ‖χa lam‖ ^ 2 / (ℓ lam - r) ∂μ := by rfl

/-- Complex coercion of `LinearPMap.spectralGreenDiag` at center `a` agrees with the diagonal
evaluation of `LinearPMap.spectralGreenKernel` at `(r : ℂ)`. -/
theorem coe_spectralGreenDiag (E : ι → ℝ) (φ : ι → X → ℂ) (μ : Measure Λ) (ℓ : Λ → ℝ)
    (χ : Λ → X → ℂ) (a : X) (r : ℝ) :
    (spectralGreenDiag E (fun n ↦ φ n a) μ ℓ (fun lam ↦ χ lam a) r : ℂ) =
      spectralGreenKernel E φ μ ℓ χ a a (r : ℂ) := by
  have hint : ((∫ lam, ‖χ lam a‖ ^ 2 / (ℓ lam - r) ∂μ : ℝ) : ℂ) =
      ∫ lam, ((‖χ lam a‖ ^ 2 / (ℓ lam - r) : ℝ) : ℂ) ∂μ := (integral_ofReal (𝕜 := ℂ)).symm
  rw [spectralGreenDiag_apply, spectralGreenKernel_apply, Complex.ofReal_add,
    Complex.ofReal_tsum, hint]
  exact congrArg₂ _
    (tsum_congr fun _ ↦ by simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]))

/-- Real diagonal derivative kernel associated with `LinearPMap.spectralGreenDiag`. -/
def spectralGreenDeriv (E : ι → ℝ) (φa : ι → ℂ) (μ : Measure Λ) (ℓ : Λ → ℝ) (χa : Λ → ℂ)
    (r : ℝ) : ℝ :=
  (∑' n : ι, ‖φa n‖ ^ 2 / (E n - r) ^ 2) + ∫ lam, ‖χa lam‖ ^ 2 / (ℓ lam - r) ^ 2 ∂μ

/-- Unapplied definitional unfolding of `LinearPMap.spectralGreenDeriv`. -/
theorem spectralGreenDeriv_def (E : ι → ℝ) (φa : ι → ℂ) (μ : Measure Λ) (ℓ : Λ → ℝ)
    (χa : Λ → ℂ) : spectralGreenDeriv E φa μ ℓ χa = fun r ↦
      (∑' n : ι, ‖φa n‖ ^ 2 / (E n - r) ^ 2) + ∫ lam, ‖χa lam‖ ^ 2 / (ℓ lam - r) ^ 2 ∂μ := by rfl

@[simp, grind =] theorem spectralGreenDeriv_apply (E : ι → ℝ) (φa : ι → ℂ) (μ : Measure Λ)
    (ℓ : Λ → ℝ) (χa : Λ → ℂ) (r : ℝ) :
    spectralGreenDeriv E φa μ ℓ χa r =
      (∑' n : ι, ‖φa n‖ ^ 2 / (E n - r) ^ 2) + ∫ lam, ‖χa lam‖ ^ 2 / (ℓ lam - r) ^ 2 ∂μ := by rfl

/-- The diagonal derivative kernel `LinearPMap.spectralGreenDeriv` is everywhere nonnegative. -/
theorem spectralGreenDeriv_nonneg (E : ι → ℝ) (φa : ι → ℂ) (μ : Measure Λ) (ℓ : Λ → ℝ)
    (χa : Λ → ℂ) (r : ℝ) : 0 ≤ spectralGreenDeriv E φa μ ℓ χa r := by
  rw [spectralGreenDeriv_apply]
  exact add_nonneg (tsum_nonneg fun _ ↦ by positivity) (integral_nonneg fun _ ↦ by positivity)

/-- Subtracted (renormalized) real diagonal spectral Green function with subtraction point `-s`. -/
def renormSpectralGreenDiag (E : ι → ℝ) (φa : ι → ℂ) (μ : Measure Λ) (ℓ : Λ → ℝ)
    (χa : Λ → ℂ) (s r : ℝ) : ℝ :=
  (∑' n : ι, ‖φa n‖ ^ 2 * (r + s) / ((E n - r) * (E n + s))) +
    ∫ lam, ‖χa lam‖ ^ 2 * (r + s) / ((ℓ lam - r) * (ℓ lam + s)) ∂μ

/-- Unapplied definitional unfolding of `LinearPMap.renormSpectralGreenDiag`. -/
theorem renormSpectralGreenDiag_def (E : ι → ℝ) (φa : ι → ℂ) (μ : Measure Λ) (ℓ : Λ → ℝ)
    (χa : Λ → ℂ) (s : ℝ) : renormSpectralGreenDiag E φa μ ℓ χa s = fun r ↦
      (∑' n : ι, ‖φa n‖ ^ 2 * (r + s) / ((E n - r) * (E n + s))) +
        ∫ lam, ‖χa lam‖ ^ 2 * (r + s) / ((ℓ lam - r) * (ℓ lam + s)) ∂μ := by rfl

@[simp, grind =] theorem renormSpectralGreenDiag_apply (E : ι → ℝ) (φa : ι → ℂ) (μ : Measure Λ)
    (ℓ : Λ → ℝ) (χa : Λ → ℂ) (s r : ℝ) :
    renormSpectralGreenDiag E φa μ ℓ χa s r =
      (∑' n : ι, ‖φa n‖ ^ 2 * (r + s) / ((E n - r) * (E n + s))) +
        ∫ lam, ‖χa lam‖ ^ 2 * (r + s) / ((ℓ lam - r) * (ℓ lam + s)) ∂μ := by rfl

/-- At the subtraction energy `r = -s`, `LinearPMap.renormSpectralGreenDiag` vanishes. -/
theorem renormSpectralGreenDiag_neg_self (E : ι → ℝ) (φa : ι → ℂ) (μ : Measure Λ)
    (ℓ : Λ → ℝ) (χa : Λ → ℂ) (s : ℝ) :
    renormSpectralGreenDiag E φa μ ℓ χa s (-s) = 0 := by simp [renormSpectralGreenDiag_apply]

private theorem scalar_renorm_eq_sub {c lam₀ r s : ℝ} (hc : c ≠ 0 → lam₀ ≠ r ∧ lam₀ + s ≠ 0) :
    c * (r + s) / ((lam₀ - r) * (lam₀ + s)) = c / (lam₀ - r) - c / (lam₀ - -s) := by
  by_cases h0 : c = 0; · simp [h0]
  obtain ⟨hr, hs⟩ := hc h0
  rw [sub_neg_eq_add, div_sub_div _ _ (sub_ne_zero.mpr hr) hs]; congr 1; ring

private theorem ne_zero_of_sq_norm_ne_zero {z : ℂ} (h : ‖z‖ ^ 2 ≠ 0) : z ≠ 0 :=
  fun hz ↦ by simp [hz] at h

/-- When both unsubtracted diagonal kernels converge at `r` and `-s` away from active spectrum,
`LinearPMap.renormSpectralGreenDiag` equals `spectralGreenDiag r - spectralGreenDiag (-s)`. -/
theorem renormSpectralGreenDiag_eq_sub {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ} {ℓ : Λ → ℝ}
    {χa : Λ → ℂ} {s r : ℝ}
    (hE_r : ∀ n, φa n ≠ 0 → E n ≠ r) (hE_s : ∀ n, φa n ≠ 0 → E n + s ≠ 0)
    (hℓ_r : ∀ᵐ lam ∂μ, χa lam ≠ 0 → ℓ lam ≠ r) (hℓ_s : ∀ᵐ lam ∂μ, χa lam ≠ 0 → ℓ lam + s ≠ 0)
    (hsum_r : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n - r))
    (hsum_s : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n + s))
    (hint_r : Integrable (fun lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam - r)) μ)
    (hint_s : Integrable (fun lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam + s)) μ) :
    renormSpectralGreenDiag E φa μ ℓ χa s r =
      spectralGreenDiag E φa μ ℓ χa r - spectralGreenDiag E φa μ ℓ χa (-s) := by
  have hs' : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n - -s) := by simpa [sub_neg_eq_add] using hsum_s
  have hi' : Integrable (fun lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam - -s)) μ := by
    simpa [sub_neg_eq_add] using hint_s
  have htsum : (∑' n : ι, ‖φa n‖ ^ 2 * (r + s) / ((E n - r) * (E n + s))) =
      ∑' n : ι, (‖φa n‖ ^ 2 / (E n - r) - ‖φa n‖ ^ 2 / (E n - -s)) :=
    tsum_congr fun n ↦ scalar_renorm_eq_sub fun hn ↦
      ⟨hE_r n (ne_zero_of_sq_norm_ne_zero hn), hE_s n (ne_zero_of_sq_norm_ne_zero hn)⟩
  have hint : (∫ lam, ‖χa lam‖ ^ 2 * (r + s) / ((ℓ lam - r) * (ℓ lam + s)) ∂μ) =
      ∫ lam, (‖χa lam‖ ^ 2 / (ℓ lam - r) - ‖χa lam‖ ^ 2 / (ℓ lam - -s)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hℓ_r, hℓ_s] with lam hr hs
    exact scalar_renorm_eq_sub fun hχ ↦
      ⟨hr (ne_zero_of_sq_norm_ne_zero hχ), hs (ne_zero_of_sq_norm_ne_zero hχ)⟩
  rw [renormSpectralGreenDiag_apply, spectralGreenDiag_apply, spectralGreenDiag_apply,
    htsum, hint, hsum_r.tsum_sub hs', integral_sub hint_r hi']; ring

end Definitions

section Monotonicity

/-- Scalar derivative of an unperturbed simple pole `t ↦ c / (lam₀ - t)` away from `lam₀`. -/
theorem hasDerivAt_const_div_sub {lam₀ r : ℝ} (c : ℝ) (hr : r ≠ lam₀) :
    HasDerivAt (fun t : ℝ ↦ c / (lam₀ - t)) (c / (lam₀ - r) ^ 2) r := by
  have h := (((hasDerivAt_id r).const_sub lam₀).inv (sub_ne_zero.mpr hr.symm)).const_mul c
  convert h using 1
  · ext t; simp [div_eq_mul_inv]
  · simp only [id_eq]; ring

/-- Scalar derivative of a subtracted simple pole `t ↦ c * (t + s) / ((lam₀ - t) * (lam₀ + s))`
away from `lam₀` when `lam₀ + s ≠ 0`. -/
theorem hasDerivAt_renorm_term {lam₀ r s : ℝ} (c : ℝ) (hr : r ≠ lam₀) (hs : lam₀ + s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c * (t + s) / ((lam₀ - t) * (lam₀ + s)))
      (c / (lam₀ - r) ^ 2) r := by
  have hbase : HasDerivAt (fun t : ℝ ↦ c / (lam₀ - t) - c / (lam₀ - -s))
      (c / (lam₀ - r) ^ 2) r :=
    (hasDerivAt_const_div_sub c hr).sub_const (c / (lam₀ - -s))
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hr] with t ht
  exact scalar_renorm_eq_sub fun _ ↦ ⟨ht.symm, hs⟩

private theorem gap_bounds_regular {c lam₀ r₀ t δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hgap : c ≠ 0 → 2 * δ ≤ |lam₀ - r₀|) (ht : t ∈ Ioo (r₀ - δ) (r₀ + δ)) :
    4 * (c / (lam₀ - r₀) ^ 2) ≤ (2 / δ) * ‖c / (lam₀ - r₀)‖ ∧
      ‖c / (lam₀ - t) ^ 2‖ ≤ 4 * (c / (lam₀ - r₀) ^ 2) ∧ (c ≠ 0 → t ≠ lam₀) := by
  by_cases hc0 : c = 0; · simp [hc0]
  have hg := hgap hc0
  have htr : |t - r₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htri : |lam₀ - r₀| ≤ |lam₀ - t| + |t - r₀| := by
    simpa [sub_add_sub_cancel] using abs_add_le (lam₀ - t) (t - r₀)
  have hhalf : |lam₀ - r₀| / 2 ≤ |lam₀ - t| := by linarith
  have hpos0 : 0 < |lam₀ - r₀| := by linarith
  refine ⟨?_, ?_, fun _ hEq ↦ by simp [hEq] at hhalf; linarith⟩
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hc, ← sq_abs (lam₀ - r₀)]
    calc 4 * (c / |lam₀ - r₀| ^ 2) ≤ 4 * (c / (2 * δ * |lam₀ - r₀|)) := by gcongr; nlinarith
      _ = (2 / δ) * (c / |lam₀ - r₀|) := by field_simp; ring
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs (lam₀ - t),
      ← sq_abs (lam₀ - r₀)]
    calc c / |lam₀ - t| ^ 2 ≤ c / (|lam₀ - r₀| / 2) ^ 2 :=
          div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_left₀ (by positivity) hhalf 2)
      _ = 4 * (c / |lam₀ - r₀| ^ 2) := by ring

private theorem gap_bounds_renorm {c lam₀ r₀ t s δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hgap : c ≠ 0 → 2 * δ ≤ |lam₀ - r₀|) (hs : c ≠ 0 → lam₀ + s ≠ 0)
    (ht : t ∈ Ioo (r₀ - δ) (r₀ + δ)) :
    ‖c * (r₀ + s) / ((lam₀ - r₀) * (lam₀ + s))‖ ≤
        |r₀ + s| * ((2 * δ + |r₀ + s|) / δ) * (c / (lam₀ + s) ^ 2) ∧
      ‖c / (lam₀ - t) ^ 2‖ ≤ ((2 * δ + |r₀ + s|) / δ) ^ 2 * (c / (lam₀ + s) ^ 2) ∧
      (c ≠ 0 → t ≠ lam₀) := by
  by_cases hc0 : c = 0; · simp [hc0]
  have hg := hgap hc0; have hs0 := hs hc0
  have hinv_le : ∀ u ∈ Ioo (r₀ - δ) (r₀ + δ),
      (|lam₀ - u|)⁻¹ ≤ ((2 * δ + |r₀ + s|) / δ) / |lam₀ + s| ∧ δ ≤ |lam₀ - u| := fun u hu ↦ by
    have hur : |u - r₀| < δ := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have htri1 : |lam₀ - r₀| ≤ |lam₀ - u| + |u - r₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le (lam₀ - u) (u - r₀)
    have hlt : δ ≤ |lam₀ - u| := by linarith
    have hus : |u + s| ≤ |r₀ + s| + δ := by
      have h := abs_add_le (r₀ + s) (u - r₀); rw [show r₀ + s + (u - r₀) = u + s by ring] at h
      linarith
    have hls : |lam₀ + s| ≤ |lam₀ - u| + |r₀ + s| + δ := by
      have h := abs_add_le (lam₀ - u) (u + s); rw [show lam₀ - u + (u + s) = lam₀ + s by ring] at h
      linarith
    have hmul : δ * |lam₀ + s| ≤ (2 * δ + |r₀ + s|) * |lam₀ - u| := by
      have := mul_le_mul_of_nonneg_left hls hδ.le
      have := mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ |r₀ + s| + δ); linarith
    refine ⟨?_, hlt⟩
    rw [inv_eq_one_div, div_le_div_iff₀ (lt_of_lt_of_le hδ hlt) (abs_pos.mpr hs0)]
    calc 1 * |lam₀ + s| = (δ * |lam₀ + s|) / δ := by field_simp
      _ ≤ ((2 * δ + |r₀ + s|) * |lam₀ - u|) / δ := by gcongr
      _ = ((2 * δ + |r₀ + s|) / δ) * |lam₀ - u| := by ring
  have hr0 := (hinv_le r₀ ⟨by linarith, by linarith⟩).1
  obtain ⟨htu, htd⟩ := hinv_le t ht
  refine ⟨?_, ?_, fun _ hEq ↦ by simp [hEq] at htd; linarith⟩
  · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg hc, ← sq_abs (lam₀ + s)]
    calc c * |r₀ + s| / (|lam₀ - r₀| * |lam₀ + s|)
        = c * |r₀ + s| * (|lam₀ - r₀|)⁻¹ / |lam₀ + s| := by ring
      _ ≤ c * |r₀ + s| * (((2 * δ + |r₀ + s|) / δ) / |lam₀ + s|) / |lam₀ + s| := by gcongr
      _ = |r₀ + s| * ((2 * δ + |r₀ + s|) / δ) * (c / |lam₀ + s| ^ 2) := by ring
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs (lam₀ - t), ← sq_abs (lam₀ + s)]
    have hsq := pow_le_pow_left₀ (by positivity) htu 2
    calc c / |lam₀ - t| ^ 2 = c * ((|lam₀ - t|)⁻¹) ^ 2 := by ring
      _ ≤ c * (((2 * δ + |r₀ + s|) / δ) / |lam₀ + s|) ^ 2 := by gcongr
      _ = ((2 * δ + |r₀ + s|) / δ) ^ 2 * (c / |lam₀ + s| ^ 2) := by ring

variable {ι Λ : Type*} [MeasurableSpace Λ]

/-- Term-by-term and parametric differentiation of `LinearPMap.spectralGreenDiag` at `r₀`
separated by at least `2 * δ` from all active spectral values. -/
theorem hasDerivAt_spectralGreenDiag {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ} {ℓ : Λ → ℝ}
    {χa : Λ → ℂ} {r₀ δ : ℝ} (hδ : 0 < δ) (hE_gap : ∀ n, φa n ≠ 0 → 2 * δ ≤ |E n - r₀|)
    (hℓ_gap : ∀ᵐ lam ∂μ, χa lam ≠ 0 → 2 * δ ≤ |ℓ lam - r₀|)
    (hℓ_meas : AEMeasurable ℓ μ) (hχ_meas : AEStronglyMeasurable χa μ)
    (hsum : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n - r₀))
    (hint : Integrable (fun lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam - r₀)) μ) :
    HasDerivAt (spectralGreenDiag E φa μ ℓ χa) (spectralGreenDeriv E φa μ ℓ χa r₀) r₀ := by
  have hr₀ : r₀ ∈ Ioo (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  have hEg : ∀ n, ‖φa n‖ ^ 2 ≠ 0 → 2 * δ ≤ |E n - r₀| :=
    fun n hn ↦ hE_gap n (ne_zero_of_sq_norm_ne_zero hn)
  have hu_sum : Summable fun n ↦ 4 * (‖φa n‖ ^ 2 / (E n - r₀) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ (gap_bounds_regular (sq_nonneg _) hδ (hEg n) hr₀).1) (hsum.norm.mul_left (2 / δ))
  have hdisc := hasDerivAt_tsum_of_isPreconnected (g := fun n t ↦ ‖φa n‖ ^ 2 / (E n - t))
    (g' := fun n t ↦ ‖φa n‖ ^ 2 / (E n - t) ^ 2) hu_sum isOpen_Ioo isPreconnected_Ioo
    (fun n t ht ↦ by
      by_cases h0 : ‖φa n‖ ^ 2 = 0
      · simp only [h0, zero_div]; exact hasDerivAt_const t 0
      exact hasDerivAt_const_div_sub _ ((gap_bounds_regular (sq_nonneg _) hδ (hEg n) ht).2.2 h0))
    (fun n t ht ↦ (gap_bounds_regular (sq_nonneg _) hδ (hEg n) ht).2.1) hr₀ hsum hr₀
  have hnm : AEMeasurable (fun lam ↦ ‖χa lam‖ ^ 2) μ := hχ_meas.norm.aemeasurable.pow_const 2
  have hbi : Integrable (fun lam ↦ 4 * (‖χa lam‖ ^ 2 / (ℓ lam - r₀) ^ 2)) μ := by
    refine (hint.norm.const_mul (2 / δ)).mono'
      ((hnm.div ((hℓ_meas.sub_const r₀).pow_const 2)).const_mul 4).aestronglyMeasurable ?_
    filter_upwards [hℓ_gap] with lam hl
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (gap_bounds_regular (sq_nonneg _) hδ (fun h0 ↦ hl (ne_zero_of_sq_norm_ne_zero h0)) hr₀).1
  have hcont : HasDerivAt (fun t ↦ ∫ lam, ‖χa lam‖ ^ 2 / (ℓ lam - t) ∂μ)
      (∫ lam, ‖χa lam‖ ^ 2 / (ℓ lam - r₀) ^ 2 ∂μ) r₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam - t))
      (F' := fun t lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam - t) ^ 2)
      (Ioo_mem_nhds hr₀.1 hr₀.2)
      (Filter.Eventually.of_forall fun t ↦ (hnm.div (hℓ_meas.sub_const t)).aestronglyMeasurable)
      hint (hnm.div ((hℓ_meas.sub_const r₀).pow_const 2)).aestronglyMeasurable ?_ hbi ?_).2
    · filter_upwards [hℓ_gap] with lam hl t ht
      exact (gap_bounds_regular (sq_nonneg _) hδ
        (fun h0 ↦ hl (ne_zero_of_sq_norm_ne_zero h0)) ht).2.1
    · filter_upwards [hℓ_gap] with lam hl t ht
      by_cases h0 : ‖χa lam‖ ^ 2 = 0
      · simp only [h0, zero_div]; exact hasDerivAt_const t 0
      exact hasDerivAt_const_div_sub _
        ((gap_bounds_regular (sq_nonneg _) hδ (fun h ↦ hl (ne_zero_of_sq_norm_ne_zero h)) ht).2.2
          h0)
  rw [spectralGreenDiag_def, spectralGreenDeriv_apply]; exact hdisc.add hcont

/-- Term-by-term and parametric differentiation of `LinearPMap.renormSpectralGreenDiag` at `r₀`
assuming only `∑ ‖φa n‖² / (E n + s)² < ∞` and `∫ ‖χa lam‖² / (ℓ lam + s)² ∂μ < ∞`. -/
theorem hasDerivAt_renormSpectralGreenDiag {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ}
    {ℓ : Λ → ℝ} {χa : Λ → ℂ} {s r₀ δ : ℝ} (hδ : 0 < δ)
    (hE_gap : ∀ n, φa n ≠ 0 → 2 * δ ≤ |E n - r₀|) (hE_s : ∀ n, φa n ≠ 0 → E n + s ≠ 0)
    (hℓ_gap : ∀ᵐ lam ∂μ, χa lam ≠ 0 → 2 * δ ≤ |ℓ lam - r₀|)
    (hℓ_s : ∀ᵐ lam ∂μ, χa lam ≠ 0 → ℓ lam + s ≠ 0)
    (hℓ_meas : AEMeasurable ℓ μ) (hχ_meas : AEStronglyMeasurable χa μ)
    (hsum : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n + s) ^ 2)
    (hint : Integrable (fun lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam + s) ^ 2) μ) :
    HasDerivAt (renormSpectralGreenDiag E φa μ ℓ χa s) (spectralGreenDeriv E φa μ ℓ χa r₀) r₀ := by
  let C : ℝ := (2 * δ + |r₀ + s|) / δ
  have hr₀ : r₀ ∈ Ioo (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  have hEg : ∀ n, ‖φa n‖ ^ 2 ≠ 0 → 2 * δ ≤ |E n - r₀| :=
    fun n hn ↦ hE_gap n (ne_zero_of_sq_norm_ne_zero hn)
  have hEs : ∀ n, ‖φa n‖ ^ 2 ≠ 0 → E n + s ≠ 0 := fun n hn ↦ hE_s n (ne_zero_of_sq_norm_ne_zero hn)
  have hsum_r₀ := (hsum.mul_left (|r₀ + s| * C)).of_norm_bounded fun n ↦
    (gap_bounds_renorm (sq_nonneg _) hδ (hEg n) (hEs n) hr₀).1
  have hdisc := hasDerivAt_tsum_of_isPreconnected
    (g := fun n t ↦ ‖φa n‖ ^ 2 * (t + s) / ((E n - t) * (E n + s)))
    (g' := fun n t ↦ ‖φa n‖ ^ 2 / (E n - t) ^ 2) (hsum.mul_left (C ^ 2)) isOpen_Ioo
    isPreconnected_Ioo (fun n t ht ↦ by
      by_cases h0 : ‖φa n‖ ^ 2 = 0
      · simp only [h0, zero_mul, zero_div]; exact hasDerivAt_const t 0
      exact hasDerivAt_renorm_term _
        ((gap_bounds_renorm (sq_nonneg _) hδ (hEg n) (hEs n) ht).2.2 h0) (hEs n h0))
    (fun n t ht ↦ (gap_bounds_renorm (sq_nonneg _) hδ (hEg n) (hEs n) ht).2.1) hr₀ hsum_r₀ hr₀
  have hnm : AEMeasurable (fun lam ↦ ‖χa lam‖ ^ 2) μ := hχ_meas.norm.aemeasurable.pow_const 2
  have hFm : ∀ t : ℝ, AEStronglyMeasurable
      (fun lam ↦ ‖χa lam‖ ^ 2 * (t + s) / ((ℓ lam - t) * (ℓ lam + s))) μ := fun t ↦
    ((hnm.mul_const (t + s)).div
      ((hℓ_meas.sub_const t).mul (hℓ_meas.add_const s))).aestronglyMeasurable
  have hint_r₀ : Integrable
      (fun lam ↦ ‖χa lam‖ ^ 2 * (r₀ + s) / ((ℓ lam - r₀) * (ℓ lam + s))) μ := by
    refine (hint.const_mul (|r₀ + s| * C)).mono' (hFm r₀) ?_
    filter_upwards [hℓ_gap, hℓ_s] with lam hg hs
    exact (gap_bounds_renorm (sq_nonneg _) hδ (fun h ↦ hg (ne_zero_of_sq_norm_ne_zero h))
      (fun h ↦ hs (ne_zero_of_sq_norm_ne_zero h)) hr₀).1
  have hcont : HasDerivAt
      (fun t ↦ ∫ lam, ‖χa lam‖ ^ 2 * (t + s) / ((ℓ lam - t) * (ℓ lam + s)) ∂μ)
      (∫ lam, ‖χa lam‖ ^ 2 / (ℓ lam - r₀) ^ 2 ∂μ) r₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t lam ↦ ‖χa lam‖ ^ 2 * (t + s) / ((ℓ lam - t) * (ℓ lam + s)))
      (F' := fun t lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam - t) ^ 2) (Ioo_mem_nhds hr₀.1 hr₀.2)
      (Filter.Eventually.of_forall hFm) hint_r₀
      (hnm.div ((hℓ_meas.sub_const r₀).pow_const 2)).aestronglyMeasurable
      ?_ (hint.const_mul (C ^ 2)) ?_).2
    · filter_upwards [hℓ_gap, hℓ_s] with lam hg hs t ht
      exact (gap_bounds_renorm (sq_nonneg _) hδ (fun h ↦ hg (ne_zero_of_sq_norm_ne_zero h))
        (fun h ↦ hs (ne_zero_of_sq_norm_ne_zero h)) ht).2.1
    · filter_upwards [hℓ_gap, hℓ_s] with lam hg hs t ht
      by_cases h0 : ‖χa lam‖ ^ 2 = 0
      · simp only [h0, zero_mul, zero_div]; exact hasDerivAt_const t 0
      exact hasDerivAt_renorm_term _
        ((gap_bounds_renorm (sq_nonneg _) hδ (fun h ↦ hg (ne_zero_of_sq_norm_ne_zero h))
          (fun h ↦ hs (ne_zero_of_sq_norm_ne_zero h)) ht).2.2 h0)
        (hs (ne_zero_of_sq_norm_ne_zero h0))
  rw [renormSpectralGreenDiag_def, spectralGreenDeriv_apply]; exact hdisc.add hcont

/-- Strict positivity of `LinearPMap.spectralGreenDeriv` when an active mode has `E k ≠ r`. -/
theorem spectralGreenDeriv_pos_of_discrete {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ}
    {ℓ : Λ → ℝ} {χa : Λ → ℂ} {r : ℝ} (hsum : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n - r) ^ 2)
    (hk : ∃ k, φa k ≠ 0 ∧ E k ≠ r) : 0 < spectralGreenDeriv E φa μ ℓ χa r := by
  rcases hk with ⟨k, hφk, hEk⟩; rw [spectralGreenDeriv_apply]
  exact add_pos_of_pos_of_nonneg (hsum.tsum_pos (fun _ ↦ by positivity) k
    (div_pos (pow_pos (norm_pos_iff.mpr hφk) 2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hEk))))
    (integral_nonneg fun _ ↦ by positivity)

private theorem exists_gap_of_mem_Ioo {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ} {ℓ : Λ → ℝ}
    {χa : Λ → ℂ} {u v r : ℝ} (hr : r ∈ Ioo u v) (hE : ∀ n, φa n ≠ 0 → E n ≤ u ∨ v ≤ E n)
    (hℓ : ∀ᵐ lam ∂μ, χa lam ≠ 0 → ℓ lam ≤ u ∨ v ≤ ℓ lam) :
    ∃ δ > 0, (∀ n, φa n ≠ 0 → 2 * δ ≤ |E n - r|) ∧
      (∀ᵐ lam ∂μ, χa lam ≠ 0 → 2 * δ ≤ |ℓ lam - r|) := by
  refine ⟨min (r - u) (v - r) / 2, half_pos (lt_min (by linarith [hr.1]) (by linarith [hr.2])),
    fun n hφ ↦ ?_, ?_⟩
  · rcases hE n hφ with h | h
    · rw [abs_of_neg (by linarith [hr.1])]; linarith [min_le_left (r - u) (v - r)]
    · rw [abs_of_nonneg (by linarith [hr.2])]; linarith [min_le_right (r - u) (v - r)]
  · filter_upwards [hℓ] with lam hl hχ
    rcases hl hχ with h | h
    · rw [abs_of_neg (by linarith [hr.1])]; linarith [min_le_left (r - u) (v - r)]
    · rw [abs_of_nonneg (by linarith [hr.2])]; linarith [min_le_right (r - u) (v - r)]

private theorem inv_abs_sub_le_weight {lam₀ r₀ δ : ℝ} (hδ : 0 < δ) (hgap : 2 * δ ≤ |lam₀ - r₀|) :
    (|lam₀ - r₀|)⁻¹ ≤ ((2 * δ + |r₀| + 1) / (2 * δ)) / (|lam₀| + 1) := by
  have htri : |lam₀| + 1 ≤ |lam₀ - r₀| + |r₀| + 1 := by
    have := abs_add_le (lam₀ - r₀) r₀; simp only [sub_add_cancel] at this; linarith
  have hmul : 2 * δ * (|lam₀| + 1) ≤ (2 * δ + |r₀| + 1) * |lam₀ - r₀| := by
    have := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 2 * δ)
    have := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ |r₀| + 1); linarith
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
  calc 1 * (|lam₀| + 1) = (2 * δ * (|lam₀| + 1)) / (2 * δ) := by field_simp
    _ ≤ ((2 * δ + |r₀| + 1) * |lam₀ - r₀|) / (2 * δ) := by gcongr
    _ = ((2 * δ + |r₀| + 1) / (2 * δ)) * |lam₀ - r₀| := by ring

/-- Strict monotonicity of `LinearPMap.spectralGreenDiag` on a spectral gap `Ioo u v`. -/
theorem strictMonoOn_spectralGreenDiag {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ} {ℓ : Λ → ℝ}
    {χa : Λ → ℂ} {u v : ℝ} (hE : ∀ n, φa n ≠ 0 → E n ≤ u ∨ v ≤ E n)
    (hℓ : ∀ᵐ lam ∂μ, χa lam ≠ 0 → ℓ lam ≤ u ∨ v ≤ ℓ lam)
    (hℓ_meas : AEMeasurable ℓ μ) (hχ_meas : AEStronglyMeasurable χa μ)
    (hsum : Summable fun n ↦ ‖φa n‖ ^ 2 / (|E n| + 1))
    (hint : Integrable (fun lam ↦ ‖χa lam‖ ^ 2 / (|ℓ lam| + 1)) μ) (hk : ∃ k, φa k ≠ 0) :
    StrictMonoOn (spectralGreenDiag E φa μ ℓ χa) (Ioo u v) := by
  have hstep : ∀ r ∈ Ioo u v, Summable (fun n ↦ ‖φa n‖ ^ 2 / (E n - r) ^ 2) ∧
      HasDerivAt (spectralGreenDiag E φa μ ℓ χa) (spectralGreenDeriv E φa μ ℓ χa r) r := by
    intro r hr; obtain ⟨δ, hδ, hE_gap, hℓ_gap⟩ := exists_gap_of_mem_Ioo hr hE hℓ
    let K : ℝ := (2 * δ + |r| + 1) / (2 * δ)
    have hsum_r : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n - r) := by
      refine (hsum.mul_left K).of_norm_bounded fun n ↦ ?_
      by_cases hφ : φa n = 0; · simp [hφ]
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _)]
      calc ‖φa n‖ ^ 2 / |E n - r| = ‖φa n‖ ^ 2 * (|E n - r|)⁻¹ := by ring
        _ ≤ ‖φa n‖ ^ 2 * (K / (|E n| + 1)) := by
            gcongr; exact inv_abs_sub_le_weight hδ (hE_gap n hφ)
        _ = K * (‖φa n‖ ^ 2 / (|E n| + 1)) := by ring
    have hnm : AEMeasurable (fun lam ↦ ‖χa lam‖ ^ 2) μ := hχ_meas.norm.aemeasurable.pow_const 2
    have hint_r : Integrable (fun lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam - r)) μ := by
      refine (hint.const_mul K).mono' (hnm.div (hℓ_meas.sub_const r)).aestronglyMeasurable ?_
      filter_upwards [hℓ_gap] with lam hl
      by_cases hχ : χa lam = 0; · simp [hχ]
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _)]
      calc ‖χa lam‖ ^ 2 / |ℓ lam - r| = ‖χa lam‖ ^ 2 * (|ℓ lam - r|)⁻¹ := by ring
        _ ≤ ‖χa lam‖ ^ 2 * (K / (|ℓ lam| + 1)) := by gcongr; exact inv_abs_sub_le_weight hδ (hl hχ)
        _ = K * (‖χa lam‖ ^ 2 / (|ℓ lam| + 1)) := by ring
    have h4 : Summable fun n ↦ 4 * (‖φa n‖ ^ 2 / (E n - r) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ (gap_bounds_regular (t := r) (sq_nonneg _) hδ
          (fun h ↦ hE_gap n (ne_zero_of_sq_norm_ne_zero h)) ⟨by linarith, by linarith⟩).1)
        (hsum_r.norm.mul_left (2 / δ))
    have hsum_sq : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n - r) ^ 2 := by
      simpa using h4.mul_left (1 / 4 : ℝ)
    exact ⟨hsum_sq, hasDerivAt_spectralGreenDiag hδ hE_gap hℓ_gap hℓ_meas hχ_meas hsum_r hint_r⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioo u v)
    (fun r hr ↦ (hstep r hr).2.differentiableAt.continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]; intro r hr; rcases hk with ⟨k, hφk⟩; rw [(hstep r hr).2.deriv]
  exact spectralGreenDeriv_pos_of_discrete (hstep r hr).1
    ⟨k, hφk, by rcases hE k hφk with h | h <;> linarith [hr.1, hr.2]⟩

/-- Strict monotonicity of `LinearPMap.renormSpectralGreenDiag` on a spectral gap `Ioo u v`. -/
theorem strictMonoOn_renormSpectralGreenDiag {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ}
    {ℓ : Λ → ℝ} {χa : Λ → ℂ} {s u v : ℝ} (hE : ∀ n, φa n ≠ 0 → E n ≤ u ∨ v ≤ E n)
    (hE_s : ∀ n, φa n ≠ 0 → E n + s ≠ 0) (hℓ : ∀ᵐ lam ∂μ, χa lam ≠ 0 → ℓ lam ≤ u ∨ v ≤ ℓ lam)
    (hℓ_s : ∀ᵐ lam ∂μ, χa lam ≠ 0 → ℓ lam + s ≠ 0)
    (hℓ_meas : AEMeasurable ℓ μ) (hχ_meas : AEStronglyMeasurable χa μ)
    (hsum : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n + s) ^ 2)
    (hint : Integrable (fun lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam + s) ^ 2) μ) (hk : ∃ k, φa k ≠ 0) :
    StrictMonoOn (renormSpectralGreenDiag E φa μ ℓ χa s) (Ioo u v) := by
  have hstep : ∀ r ∈ Ioo u v, Summable (fun n ↦ ‖φa n‖ ^ 2 / (E n - r) ^ 2) ∧
      HasDerivAt (renormSpectralGreenDiag E φa μ ℓ χa s) (spectralGreenDeriv E φa μ ℓ χa r) r := by
    intro r hr; obtain ⟨δ, hδ, hE_gap, hℓ_gap⟩ := exists_gap_of_mem_Ioo hr hE hℓ
    let C : ℝ := (2 * δ + |r + s|) / δ
    refine ⟨(hsum.mul_left (C ^ 2)).of_norm_bounded fun n ↦
      (gap_bounds_renorm (t := r) (sq_nonneg _) hδ
        (fun h ↦ hE_gap n (ne_zero_of_sq_norm_ne_zero h))
        (fun h ↦ hE_s n (ne_zero_of_sq_norm_ne_zero h)) ⟨by linarith, by linarith⟩).2.1,
      hasDerivAt_renormSpectralGreenDiag hδ hE_gap hE_s hℓ_gap hℓ_s hℓ_meas hχ_meas hsum hint⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioo u v)
    (fun r hr ↦ (hstep r hr).2.differentiableAt.continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]; intro r hr; rcases hk with ⟨k, hφk⟩; rw [(hstep r hr).2.deriv]
  exact spectralGreenDeriv_pos_of_discrete (hstep r hr).1
    ⟨k, hφk, by rcases hE k hφk with h | h <;> linarith [hr.1, hr.2]⟩

/-- Strict monotonicity of `LinearPMap.spectralGreenDiag` on `Iio E₀`. -/
theorem strictMonoOn_spectralGreenDiag_Iio {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ} {ℓ : Λ → ℝ}
    {χa : Λ → ℂ} {E₀ : ℝ} (hE : ∀ n, φa n ≠ 0 → E₀ ≤ E n)
    (hℓ : ∀ᵐ lam ∂μ, χa lam ≠ 0 → E₀ ≤ ℓ lam)
    (hℓ_meas : AEMeasurable ℓ μ) (hχ_meas : AEStronglyMeasurable χa μ)
    (hsum : Summable fun n ↦ ‖φa n‖ ^ 2 / (|E n| + 1))
    (hint : Integrable (fun lam ↦ ‖χa lam‖ ^ 2 / (|ℓ lam| + 1)) μ) (hk : ∃ k, φa k ≠ 0) :
    StrictMonoOn (spectralGreenDiag E φa μ ℓ χa) (Iio E₀) := fun r₁ hr₁ _ hr₂ hlt ↦
  strictMonoOn_spectralGreenDiag (u := r₁ - 1) (v := E₀) (fun n hφ ↦ Or.inr (hE n hφ))
    (by filter_upwards [hℓ] with lam hl hχ; exact Or.inr (hl hχ)) hℓ_meas hχ_meas hsum hint hk
    ⟨by linarith, hr₁⟩ ⟨by linarith, hr₂⟩ hlt

/-- Strict monotonicity of `LinearPMap.renormSpectralGreenDiag` on `Iio E₀`. -/
theorem strictMonoOn_renormSpectralGreenDiag_Iio {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ}
    {ℓ : Λ → ℝ} {χa : Λ → ℂ} {s E₀ : ℝ} (hE : ∀ n, φa n ≠ 0 → E₀ ≤ E n)
    (hE_s : ∀ n, φa n ≠ 0 → E n + s ≠ 0) (hℓ : ∀ᵐ lam ∂μ, χa lam ≠ 0 → E₀ ≤ ℓ lam)
    (hℓ_s : ∀ᵐ lam ∂μ, χa lam ≠ 0 → ℓ lam + s ≠ 0)
    (hℓ_meas : AEMeasurable ℓ μ) (hχ_meas : AEStronglyMeasurable χa μ)
    (hsum : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n + s) ^ 2)
    (hint : Integrable (fun lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam + s) ^ 2) μ) (hk : ∃ k, φa k ≠ 0) :
    StrictMonoOn (renormSpectralGreenDiag E φa μ ℓ χa s) (Iio E₀) := fun r₁ hr₁ _ hr₂ hlt ↦
  strictMonoOn_renormSpectralGreenDiag (u := r₁ - 1) (v := E₀) (fun n hφ ↦ Or.inr (hE n hφ)) hE_s
    (by filter_upwards [hℓ] with lam hl hχ; exact Or.inr (hl hχ)) hℓ_s hℓ_meas hχ_meas hsum hint hk
    ⟨by linarith, hr₁⟩ ⟨by linarith, hr₂⟩ hlt

end Monotonicity

section PolesAndInterlacing

variable {ι Λ : Type*} [MeasurableSpace Λ]

private theorem tsum_eq_single_add_subtype_ne {f : ι → ℝ} (k : ι)
    (hsum : Summable fun n : {n : ι // n ≠ k} ↦ f n) :
    (∑' n : ι, f n) = f k + ∑' n : {n : ι // n ≠ k}, f n := by
  classical
  let e : {n : ι // n ≠ k} ≃ ↑(({k} : Finset ι) : Set ι)ᶜ := Equiv.subtypeEquivRight (by simp)
  have hf : Summable f := ({k} : Finset ι).summable_compl_iff.mp (e.symm.summable_iff.mpr hsum)
  have hsplit := hf.sum_add_tsum_compl (s := {k})
  rw [Finset.sum_singleton] at hsplit
  rw [← hsplit, ← e.tsum_eq (fun n : ↑(({k} : Finset ι) : Set ι)ᶜ ↦ f n)]; rfl

/-- Pole-isolation splitting of `LinearPMap.spectralGreenDiag` at index `k : ι`. -/
theorem spectralGreenDiag_eq_pole_add {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ} {ℓ : Λ → ℝ}
    {χa : Λ → ℂ} (k : ι) {r : ℝ}
    (hsum : Summable fun n : {n : ι // n ≠ k} ↦ ‖φa n‖ ^ 2 / (E n - r)) :
    spectralGreenDiag E φa μ ℓ χa r = ‖φa k‖ ^ 2 / (E k - r) +
      spectralGreenDiag (fun n : {n : ι // n ≠ k} ↦ E n) (fun n ↦ φa n) μ ℓ χa r := by
  rw [spectralGreenDiag_apply, spectralGreenDiag_apply,
    tsum_eq_single_add_subtype_ne k hsum, add_assoc]

/-- Pole-isolation splitting of `LinearPMap.renormSpectralGreenDiag` at index `k : ι`. -/
theorem renormSpectralGreenDiag_eq_pole_add {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ}
    {ℓ : Λ → ℝ} {χa : Λ → ℂ} (k : ι) {s r : ℝ} (hsum : Summable fun n : {n : ι // n ≠ k} ↦
      ‖φa n‖ ^ 2 * (r + s) / ((E n - r) * (E n + s))) :
    renormSpectralGreenDiag E φa μ ℓ χa s r =
      ‖φa k‖ ^ 2 * (r + s) / ((E k - r) * (E k + s)) +
        renormSpectralGreenDiag (fun n : {n : ι // n ≠ k} ↦ E n) (fun n ↦ φa n) μ ℓ χa s r := by
  rw [renormSpectralGreenDiag_apply, renormSpectralGreenDiag_apply,
    tsum_eq_single_add_subtype_ne k hsum, add_assoc]

private theorem tendsto_pos_div_sub_nhdsLT_atTop {c lam₀ : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ c / (lam₀ - r)) (𝓝[<] lam₀) atTop := by
  have h0 : Tendsto (fun r : ℝ ↦ lam₀ - r) (𝓝 lam₀) (𝓝 0) := by
    simpa only [Pi.sub_apply, id_eq, sub_self] using
      (tendsto_const_nhds (x := lam₀)).sub (tendsto_id (x := 𝓝 lam₀))
  have hsub : Tendsto (fun r : ℝ ↦ lam₀ - r) (𝓝[<] lam₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hr ↦ sub_pos.mpr hr⟩
  simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop hc

private theorem tendsto_pos_div_sub_nhdsGT_atBot {c lam₀ : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ c / (lam₀ - r)) (𝓝[>] lam₀) atBot := by
  have h0 : Tendsto (fun r : ℝ ↦ lam₀ - r) (𝓝 lam₀) (𝓝 0) := by
    simpa only [Pi.sub_apply, id_eq, sub_self] using
      (tendsto_const_nhds (x := lam₀)).sub (tendsto_id (x := 𝓝 lam₀))
  have hsub : Tendsto (fun r : ℝ ↦ lam₀ - r) (𝓝[>] lam₀) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hr ↦ sub_neg.mpr hr⟩
  simpa [div_eq_mul_inv] using (tendsto_inv_nhdsLT_zero.comp hsub).const_mul_atBot hc

/-- Left-hand pole blow-up `spectralGreenDiag r → +∞` as `r → (E k)⁻`. -/
theorem tendsto_spectralGreenDiag_nhdsLT_atTop {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ}
    {ℓ : Λ → ℝ} {χa : Λ → ℂ} {k : ι} {R : ℝ} (hφk : φa k ≠ 0)
    (hsum : ∀ᶠ r in 𝓝[<] (E k), Summable fun n : {n : ι // n ≠ k} ↦ ‖φa n‖ ^ 2 / (E n - r))
    (hrem : Tendsto (spectralGreenDiag (fun n : {n : ι // n ≠ k} ↦ E n) (fun n ↦ φa n) μ ℓ χa)
      (𝓝[<] (E k)) (𝓝 R)) : Tendsto (spectralGreenDiag E φa μ ℓ χa) (𝓝[<] (E k)) atTop :=
  ((tendsto_pos_div_sub_nhdsLT_atTop (pow_pos (norm_pos_iff.mpr hφk) 2)).atTop_add hrem).congr'
    (hsum.mono fun _ hr ↦ (spectralGreenDiag_eq_pole_add k hr).symm)

/-- Right-hand pole blow-up `spectralGreenDiag r → -∞` as `r → (E k)⁺`. -/
theorem tendsto_spectralGreenDiag_nhdsGT_atBot {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ}
    {ℓ : Λ → ℝ} {χa : Λ → ℂ} {k : ι} {R : ℝ} (hφk : φa k ≠ 0)
    (hsum : ∀ᶠ r in 𝓝[>] (E k), Summable fun n : {n : ι // n ≠ k} ↦ ‖φa n‖ ^ 2 / (E n - r))
    (hrem : Tendsto (spectralGreenDiag (fun n : {n : ι // n ≠ k} ↦ E n) (fun n ↦ φa n) μ ℓ χa)
      (𝓝[>] (E k)) (𝓝 R)) : Tendsto (spectralGreenDiag E φa μ ℓ χa) (𝓝[>] (E k)) atBot :=
  ((tendsto_pos_div_sub_nhdsGT_atBot (pow_pos (norm_pos_iff.mpr hφk) 2)).atBot_add hrem).congr'
    (hsum.mono fun _ hr ↦ (spectralGreenDiag_eq_pole_add k hr).symm)

/-- Left-hand pole blow-up `renormSpectralGreenDiag r → +∞` as `r → (E k)⁻` when `E k + s ≠ 0`. -/
theorem tendsto_renormSpectralGreenDiag_nhdsLT_atTop {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ}
    {ℓ : Λ → ℝ} {χa : Λ → ℂ} {k : ι} {s R : ℝ} (hφk : φa k ≠ 0) (hs : E k + s ≠ 0)
    (hsum : ∀ᶠ r in 𝓝[<] (E k), Summable fun n : {n : ι // n ≠ k} ↦
      ‖φa n‖ ^ 2 * (r + s) / ((E n - r) * (E n + s)))
    (hrem : Tendsto
      (renormSpectralGreenDiag (fun n : {n : ι // n ≠ k} ↦ E n) (fun n ↦ φa n) μ ℓ χa s)
      (𝓝[<] (E k)) (𝓝 R)) :
    Tendsto (renormSpectralGreenDiag E φa μ ℓ χa s) (𝓝[<] (E k)) atTop := by
  have hpole : Tendsto (fun r : ℝ ↦ ‖φa k‖ ^ 2 * (r + s) / ((E k - r) * (E k + s)))
      (𝓝[<] (E k)) atTop :=
    ((tendsto_pos_div_sub_nhdsLT_atTop (pow_pos (norm_pos_iff.mpr hφk) 2)).atTop_add
      (tendsto_const_nhds (x := -(‖φa k‖ ^ 2 / (E k - -s))))).congr'
      (eventually_mem_nhdsWithin.mono fun r (hr : r < E k) ↦ by
        rw [← sub_eq_add_neg]; exact (scalar_renorm_eq_sub fun _ ↦ ⟨hr.ne', hs⟩).symm)
  exact (hpole.atTop_add hrem).congr'
    (hsum.mono fun _ hr ↦ (renormSpectralGreenDiag_eq_pole_add k hr).symm)

/-- Right-hand pole blow-up `renormSpectralGreenDiag r → -∞` as `r → (E k)⁺` when `E k + s ≠ 0`. -/
theorem tendsto_renormSpectralGreenDiag_nhdsGT_atBot {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ}
    {ℓ : Λ → ℝ} {χa : Λ → ℂ} {k : ι} {s R : ℝ} (hφk : φa k ≠ 0) (hs : E k + s ≠ 0)
    (hsum : ∀ᶠ r in 𝓝[>] (E k), Summable fun n : {n : ι // n ≠ k} ↦
      ‖φa n‖ ^ 2 * (r + s) / ((E n - r) * (E n + s)))
    (hrem : Tendsto
      (renormSpectralGreenDiag (fun n : {n : ι // n ≠ k} ↦ E n) (fun n ↦ φa n) μ ℓ χa s)
      (𝓝[>] (E k)) (𝓝 R)) :
    Tendsto (renormSpectralGreenDiag E φa μ ℓ χa s) (𝓝[>] (E k)) atBot := by
  have hpole : Tendsto (fun r : ℝ ↦ ‖φa k‖ ^ 2 * (r + s) / ((E k - r) * (E k + s)))
      (𝓝[>] (E k)) atBot :=
    ((tendsto_pos_div_sub_nhdsGT_atBot (pow_pos (norm_pos_iff.mpr hφk) 2)).atBot_add
      (tendsto_const_nhds (x := -(‖φa k‖ ^ 2 / (E k - -s))))).congr'
      (eventually_mem_nhdsWithin.mono fun r (hr : E k < r) ↦ by
        rw [← sub_eq_add_neg]; exact (scalar_renorm_eq_sub fun _ ↦ ⟨hr.ne, hs⟩).symm)
  exact (hpole.atBot_add hrem).congr'
    (hsum.mono fun _ hr ↦ (renormSpectralGreenDiag_eq_pole_add k hr).symm)

/-- Below the spectral lower bound `B`, `LinearPMap.spectralGreenDiag` is nonnegative. -/
theorem spectralGreenDiag_nonneg_of_lt {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ} {ℓ : Λ → ℝ}
    {χa : Λ → ℂ} {B r : ℝ} (hr : r < B) (hE : ∀ n, φa n ≠ 0 → B ≤ E n)
    (hℓ : ∀ᵐ lam ∂μ, χa lam ≠ 0 → B ≤ ℓ lam) : 0 ≤ spectralGreenDiag E φa μ ℓ χa r := by
  rw [spectralGreenDiag_apply]
  refine add_nonneg (tsum_nonneg fun n ↦ ?_) (integral_nonneg_of_ae ?_)
  · by_cases hφ : φa n = 0; · simp [hφ]
    exact div_nonneg (by positivity) (by linarith [hE n hφ])
  · filter_upwards [hℓ] with lam hl
    by_cases hχ : χa lam = 0; · simp [hχ]
    exact div_nonneg (by positivity) (by linarith [hl hχ])

/-- In the regular case bounded below by `B`, `spectralGreenDiag r → 0` as `r → -∞`. -/
theorem tendsto_spectralGreenDiag_atBot_zero {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ}
    {ℓ : Λ → ℝ} {χa : Λ → ℂ} {B : ℝ} (hE : ∀ n, φa n ≠ 0 → B ≤ E n)
    (hℓ : ∀ᵐ lam ∂μ, χa lam ≠ 0 → B ≤ ℓ lam)
    (hℓ_meas : AEMeasurable ℓ μ) (hχ_meas : AEStronglyMeasurable χa μ)
    (hsum : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n - B + 1))
    (hint : Integrable (fun lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam - B + 1)) μ) :
    Tendsto (spectralGreenDiag E φa μ ℓ χa) atBot (𝓝 0) := by
  have hpt : ∀ c lam₀ : ℝ, Tendsto (fun r : ℝ ↦ c / (lam₀ - r)) atBot (𝓝 0) := fun c lam₀ ↦ by
    have hsub : Tendsto (fun r : ℝ ↦ lam₀ - r) atBot atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_left atBot lam₀
        tendsto_neg_atBot_atTop
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp hsub)
  have hdisc : Tendsto (fun r ↦ ∑' n : ι, ‖φa n‖ ^ 2 / (E n - r)) atBot (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hsum (fun n ↦ hpt (‖φa n‖ ^ 2) (E n))
      ((eventually_le_atBot (B - 1)).mono fun r hr n ↦ by
        by_cases hφ : φa n = 0; · simp [hφ]
        have := hE n hφ
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))
  have hnm : AEMeasurable (fun lam ↦ ‖χa lam‖ ^ 2) μ := hχ_meas.norm.aemeasurable.pow_const 2
  have hcont : Tendsto (fun r ↦ ∫ lam, ‖χa lam‖ ^ 2 / (ℓ lam - r) ∂μ) atBot (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (fun lam ↦ ‖χa lam‖ ^ 2 / (ℓ lam - B + 1))
      (Filter.Eventually.of_forall fun r ↦ (hnm.div (hℓ_meas.sub_const r)).aestronglyMeasurable)
      ((eventually_le_atBot (B - 1)).mono fun r hr ↦ by
        filter_upwards [hℓ] with lam hl
        by_cases hχ : χa lam = 0; · simp [hχ]
        have := hl hχ
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))
      hint (Filter.Eventually.of_forall fun lam ↦ hpt (‖χa lam‖ ^ 2) (ℓ lam))
  simpa [spectralGreenDiag_def] using hdisc.add hcont

/-- In the singular renormalized regime where `0 < E n + s` on active modes,
`∑ ‖φa n‖² / (E n + s)² < ∞`, and `∑ ‖φa n‖² / (E n + s)` diverges,
`renormSpectralGreenDiag r → -∞` as `r → -∞`. -/
theorem tendsto_renormSpectralGreenDiag_atBot_atBot {E : ι → ℝ} {φa : ι → ℂ} {μ : Measure Λ}
    {ℓ : Λ → ℝ} {χa : Λ → ℂ} {s : ℝ} (hE : ∀ n, φa n ≠ 0 → 0 < E n + s)
    (hℓ : ∀ᵐ lam ∂μ, χa lam ≠ 0 → 0 < ℓ lam + s)
    (hsum2 : Summable fun n ↦ ‖φa n‖ ^ 2 / (E n + s) ^ 2)
    (hdiv : ¬ Summable fun n ↦ ‖φa n‖ ^ 2 / (E n + s)) :
    Tendsto (renormSpectralGreenDiag E φa μ ℓ χa s) atBot atBot := by
  rw [tendsto_atBot]; intro M; let K : ℝ := max (-M) 0 + 1
  have ha_nn : ∀ n : ι, 0 ≤ ‖φa n‖ ^ 2 / (E n + s) := fun n ↦ by
    by_cases hφ : φa n = 0
    · simp [hφ]
    · exact div_nonneg (by positivity) (hE n hφ).le
  obtain ⟨F, hF⟩ : ∃ F : Finset ι, 2 * K < ∑ n ∈ F, ‖φa n‖ ^ 2 / (E n + s) := by
    by_contra! hle; exact hdiv (summable_of_sum_le ha_nn hle)
  filter_upwards [eventually_le_atBot (min (-s - 1) (-(∑ m ∈ F, |E m + 2 * s|)))] with r hr
  have hrs : r ≤ -s - 1 := hr.trans (min_le_left _ _)
  have hrs_nn : 0 ≤ -(r + s) := by linarith
  let fr : ι → ℝ := fun n ↦ (-(r + s)) * ‖φa n‖ ^ 2 / ((E n - r) * (E n + s))
  have hfr_eq : ∀ n, fr n = -(‖φa n‖ ^ 2 * (r + s) / ((E n - r) * (E n + s))) := fun _ ↦ by ring
  have hfr_nn : ∀ n, 0 ≤ fr n := fun n ↦ by
    by_cases hφ : φa n = 0; · simp [fr, hφ]
    have := hE n hφ
    exact div_nonneg (mul_nonneg hrs_nn (by positivity)) (mul_nonneg (by linarith) (by linarith))
  have hfr_sum : Summable fr := by
    refine Summable.of_nonneg_of_le hfr_nn (fun n ↦ ?_) (hsum2.mul_left (-(r + s)))
    by_cases hφ : φa n = 0; · simp [fr, hφ]
    have hEs := hE n hφ
    calc fr n = (-(r + s)) * (‖φa n‖ ^ 2 / ((E n - r) * (E n + s))) := by dsimp [fr]; ring
      _ ≤ (-(r + s)) * (‖φa n‖ ^ 2 / ((E n + s) * (E n + s))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (by linarith) hEs.le)) hrs_nn
      _ = (-(r + s)) * (‖φa n‖ ^ 2 / (E n + s) ^ 2) := by ring
  have hF_le : K ≤ ∑ n ∈ F, fr n := by
    have hterm : ∀ n ∈ F, (1 / 2) * (‖φa n‖ ^ 2 / (E n + s)) ≤ fr n := fun n hn ↦ by
      by_cases hφ : φa n = 0; · simp [fr, hφ]
      have hEs := hE n hφ
      have hsle : |E n + 2 * s| ≤ ∑ m ∈ F, |E m + 2 * s| :=
        Finset.single_le_sum (f := fun m ↦ |E m + 2 * s|) (fun _ _ ↦ abs_nonneg _) hn
      have hrn : r ≤ -(E n + 2 * s) := by
        linarith [hr.trans (min_le_right _ _), le_abs_self (E n + 2 * s)]
      have hrat : 1 / 2 ≤ -(r + s) / (E n - r) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
      have hEr : E n - r ≠ 0 := by linarith
      calc (1 / 2) * (‖φa n‖ ^ 2 / (E n + s))
          ≤ (-(r + s) / (E n - r)) * (‖φa n‖ ^ 2 / (E n + s)) :=
            mul_le_mul_of_nonneg_right hrat (ha_nn n)
        _ = fr n := by dsimp [fr]; field_simp [hEr, hEs.ne']
    calc K = (1 / 2) * (2 * K) := by ring
      _ ≤ (1 / 2) * ∑ n ∈ F, ‖φa n‖ ^ 2 / (E n + s) := by linarith
      _ = ∑ n ∈ F, (1 / 2) * (‖φa n‖ ^ 2 / (E n + s)) := Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ F, fr n := Finset.sum_le_sum hterm
  have htsum_le : (∑' n : ι, ‖φa n‖ ^ 2 * (r + s) / ((E n - r) * (E n + s))) ≤ -K := by
    have h1 : K ≤ ∑' n : ι, fr n := hF_le.trans (hfr_sum.sum_le_tsum F fun n _ ↦ hfr_nn n)
    simp_rw [hfr_eq] at h1; rw [tsum_neg] at h1; linarith
  have hint_le : (∫ lam, ‖χa lam‖ ^ 2 * (r + s) / ((ℓ lam - r) * (ℓ lam + s)) ∂μ) ≤ 0 := by
    have hnn : 0 ≤ ∫ lam, -(‖χa lam‖ ^ 2 * (r + s) / ((ℓ lam - r) * (ℓ lam + s))) ∂μ := by
      refine integral_nonneg_of_ae ?_; filter_upwards [hℓ] with lam hl
      by_cases hχ : χa lam = 0; · simp [hχ]
      have := hl hχ; exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        (mul_nonneg (by linarith) (by linarith)))
    rw [integral_neg] at hnn; linarith
  rw [renormSpectralGreenDiag_apply]; linarith [le_max_left (-M) 0]

/-- On `(u, v)` with `u < v`, a continuous strictly increasing function diverging to `-∞` at `u⁺`
and `+∞` at `v⁻` takes every real value `c` at a unique point. -/
theorem existsUnique_eq_in_Ioo_of_strictMonoOn {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Ioo u v)) (hmono : StrictMonoOn f (Ioo u v))
    (hu : Tendsto f (𝓝[>] u) atBot) (hv : Tendsto f (𝓝[<] v) atTop) (c : ℝ) :
    ∃! r : ℝ, r ∈ Ioo u v ∧ f r = c := by
  obtain ⟨r, hr, hfr⟩ := isPreconnected_Ioo.intermediate_value_Iii
    (le_principal_iff.mpr (Ioo_mem_nhdsGT huv)) (le_principal_iff.mpr (Ioo_mem_nhdsLT huv))
    hcont hu hv (mem_univ c)
  exact ⟨r, ⟨hr, hfr⟩, fun r' ⟨hr', hfr'⟩ ↦ hmono.injOn hr' hr (hfr'.trans hfr.symm)⟩

/-- On `(-∞, E₀)`, a continuous strictly increasing function tending to `0` at `-∞` and `+∞` at
`E₀⁻` has a unique root for every `c > 0` and no root for `c ≤ 0`. -/
theorem existsUnique_eq_lt_of_tendsto_zero {f : ℝ → ℝ} {E₀ : ℝ}
    (hcont : ContinuousOn f (Iio E₀)) (hmono : StrictMonoOn f (Iio E₀))
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f (𝓝[<] E₀) atTop) :
    (∀ c > 0, ∃! r : ℝ, r < E₀ ∧ f r = c) ∧ (∀ c ≤ 0, ¬ ∃ r < E₀, f r = c) := by
  refine ⟨fun c hc ↦ ?_, fun c hc ⟨r, hr, hfr⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hfr⟩ := isPreconnected_Iio.intermediate_value_Ioi
      (le_principal_iff.mpr (Iio_mem_atBot E₀)) (le_principal_iff.mpr self_mem_nhdsWithin)
      hcont hbot htop hc
    exact ⟨r, ⟨hr, hfr⟩, fun r' ⟨hr', hfr'⟩ ↦ hmono.injOn hr' hr (hfr'.trans hfr.symm)⟩
  · have hr1 : r - 1 < E₀ := by linarith
    have hlt0 : f (r - 1) < 0 := (hmono hr1 hr (by linarith)).trans_le (hfr.trans_le hc)
    linarith [le_of_tendsto hbot ((eventually_le_atBot (r - 1)).mono
      fun t ht ↦ hmono.monotoneOn (by linarith : t < E₀) hr1 ht)]

/-- On `(-∞, E₀)`, a continuous strictly increasing function diverging to `-∞` at `-∞` and `+∞`
at `E₀⁻` has a unique root for every `c : ℝ`. -/
theorem existsUnique_eq_lt_of_tendsto_atBot {f : ℝ → ℝ} {E₀ : ℝ}
    (hcont : ContinuousOn f (Iio E₀)) (hmono : StrictMonoOn f (Iio E₀))
    (hbot : Tendsto f atBot atBot) (htop : Tendsto f (𝓝[<] E₀) atTop) (c : ℝ) :
    ∃! r : ℝ, r < E₀ ∧ f r = c := by
  obtain ⟨r, hr, hfr⟩ := isPreconnected_Iio.intermediate_value_Iii
    (le_principal_iff.mpr (Iio_mem_atBot E₀)) (le_principal_iff.mpr self_mem_nhdsWithin)
    hcont hbot htop (mem_univ c)
  exact ⟨r, ⟨hr, hfr⟩, fun r' ⟨hr', hfr'⟩ ↦ hmono.injOn hr' hr (hfr'.trans hfr.symm)⟩

/-- If `f (-s) = 0` with `-s < E₀` under `LinearPMap.existsUnique_eq_lt_of_tendsto_atBot`, then
for every `c < 0` the unique root lies strictly below `-s`. -/
theorem existsUnique_eq_lt_neg_of_tendsto_atBot {f : ℝ → ℝ} {E₀ s c : ℝ}
    (hcont : ContinuousOn f (Iio E₀)) (hmono : StrictMonoOn f (Iio E₀))
    (hbot : Tendsto f atBot atBot) (htop : Tendsto f (𝓝[<] E₀) atTop)
    (hs : -s < E₀) (hzero : f (-s) = 0) (hc : c < 0) :
    ∃! r : ℝ, r < -s ∧ f r = c := by
  obtain ⟨r, ⟨hr, hfr⟩, huniq⟩ := existsUnique_eq_lt_of_tendsto_atBot hcont hmono hbot htop c
  have hr_lt : r < -s := by by_contra! hle; linarith [hzero ▸ hmono.monotoneOn hs hr hle]
  exact ⟨r, ⟨hr_lt, hfr⟩, fun r' ⟨hr', hfr'⟩ ↦ huniq r' ⟨hr'.trans hs, hfr'⟩⟩

end PolesAndInterlacing

section Witnesses

/-- Concrete two-pole regular diagonal Green function on `Fin 2` with poles `1` and `3`. -/
def twoPoleSpectralGreenDiag (r : ℝ) : ℝ :=
  spectralGreenDiag ![1, 3] ![1, 1] (0 : Measure Unit) (fun _ ↦ 0) (fun _ ↦ 0) r

/-- Unapplied definitional unfolding of `LinearPMap.twoPoleSpectralGreenDiag`. -/
theorem twoPoleSpectralGreenDiag_def : twoPoleSpectralGreenDiag =
    spectralGreenDiag ![1, 3] ![1, 1] (0 : Measure Unit) (fun _ ↦ 0) (fun _ ↦ 0) := by rfl

@[simp, grind =] theorem twoPoleSpectralGreenDiag_apply (r : ℝ) :
    twoPoleSpectralGreenDiag r = 1 / (1 - r) + 1 / (3 - r) := by
  simp [twoPoleSpectralGreenDiag_def, spectralGreenDiag_apply, tsum_fintype, Fin.sum_univ_two]

private theorem twoPole_continuousAt {r : ℝ} (h1 : r ≠ 1) (h3 : r ≠ 3) :
    ContinuousAt twoPoleSpectralGreenDiag r := by
  rw [funext twoPoleSpectralGreenDiag_apply]
  exact (continuousAt_const.div ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id)
    (sub_ne_zero.mpr h1.symm)).add
    (continuousAt_const.div ((continuousAt_const (y := (3 : ℝ))).sub continuousAt_id)
      (sub_ne_zero.mpr h3.symm))

private theorem twoPole_rem_zero_eq :
    spectralGreenDiag (fun n : {n : Fin 2 // n ≠ 0} ↦ (![1, 3] : Fin 2 → ℝ) n)
      (fun n : {n : Fin 2 // n ≠ 0} ↦ (![1, 1] : Fin 2 → ℂ) n)
      (0 : Measure Unit) (fun _ ↦ 0) (fun _ ↦ 0) = fun r ↦ 1 / (3 - r) := by
  ext r; rw [spectralGreenDiag_apply, integral_zero_measure, add_zero, tsum_fintype]
  have huniv : (Finset.univ : Finset {n : Fin 2 // n ≠ 0}) = {⟨1, by decide⟩} := by
    ext ⟨n, hn⟩; fin_cases n <;> simp at hn ⊢
  rw [huniv, Finset.sum_singleton]; simp

private theorem twoPole_rem_one_eq :
    spectralGreenDiag (fun n : {n : Fin 2 // n ≠ 1} ↦ (![1, 3] : Fin 2 → ℝ) n)
      (fun n : {n : Fin 2 // n ≠ 1} ↦ (![1, 1] : Fin 2 → ℂ) n)
      (0 : Measure Unit) (fun _ ↦ 0) (fun _ ↦ 0) = fun r ↦ 1 / (1 - r) := by
  ext r; rw [spectralGreenDiag_apply, integral_zero_measure, add_zero, tsum_fintype]
  have huniv : (Finset.univ : Finset {n : Fin 2 // n ≠ 1}) = {⟨0, by decide⟩} := by
    ext ⟨n, hn⟩; fin_cases n <;> simp at hn ⊢
  rw [huniv, Finset.sum_singleton]; simp

/-- For every `α > 0`, `twoPoleSpectralGreenDiag r = α⁻¹` has a unique root `< 1`. -/
theorem existsUnique_twoPoleSpectralGreenDiag_lt_one {α : ℝ} (hα : 0 < α) :
    ∃! r : ℝ, r < 1 ∧ twoPoleSpectralGreenDiag r = α⁻¹ := by
  have hmono : StrictMonoOn twoPoleSpectralGreenDiag (Iio 1) := by
    rw [twoPoleSpectralGreenDiag_def]
    exact strictMonoOn_spectralGreenDiag_Iio (fun n _ ↦ by fin_cases n <;> norm_num)
      (by simp) (by simp) (by simp) (hasSum_fintype _ |>.summable) integrable_zero_measure
      ⟨0, by simp⟩
  have hbot : Tendsto twoPoleSpectralGreenDiag atBot (𝓝 0) := by
    rw [twoPoleSpectralGreenDiag_def]
    exact tendsto_spectralGreenDiag_atBot_zero (B := 1) (fun n _ ↦ by fin_cases n <;> norm_num)
      (by simp) (by simp) (by simp) (hasSum_fintype _ |>.summable) integrable_zero_measure
  have htop : Tendsto twoPoleSpectralGreenDiag (𝓝[<] 1) atTop := by
    rw [twoPoleSpectralGreenDiag_def]
    refine tendsto_spectralGreenDiag_nhdsLT_atTop (k := (0 : Fin 2)) (R := 1 / (3 - 1))
      (by simp) (Filter.Eventually.of_forall fun _ ↦ hasSum_fintype _ |>.summable) ?_
    rw [twoPole_rem_zero_eq]
    exact (continuousAt_const.div ((continuousAt_const (y := (3 : ℝ))).sub continuousAt_id)
      (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  exact (existsUnique_eq_lt_of_tendsto_zero
    (fun r (hr : r < 1) ↦ (twoPole_continuousAt hr.ne (by linarith)).continuousWithinAt)
    hmono hbot htop).1 α⁻¹ (inv_pos.mpr hα)

/-- For every `α ≤ 0`, `twoPoleSpectralGreenDiag r = α⁻¹` has no root `< 1`. -/
theorem not_exists_twoPoleSpectralGreenDiag_lt_one {α : ℝ} (hα : α ≤ 0) :
    ¬ ∃ r < 1, twoPoleSpectralGreenDiag r = α⁻¹ := by
  rintro ⟨r, hr, hfr⟩
  have : 0 < twoPoleSpectralGreenDiag r := by
    rw [twoPoleSpectralGreenDiag_apply]
    exact add_pos (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith))
  linarith [inv_nonpos.mpr hα]

/-- On `(1, 3)`, `twoPoleSpectralGreenDiag r = c` has a unique interlacing root for every `c`. -/
theorem existsUnique_twoPoleSpectralGreenDiag_Ioo_one_three (c : ℝ) :
    ∃! r : ℝ, r ∈ Ioo 1 3 ∧ twoPoleSpectralGreenDiag r = c := by
  have hmono : StrictMonoOn twoPoleSpectralGreenDiag (Ioo 1 3) := by
    rw [twoPoleSpectralGreenDiag_def]
    exact strictMonoOn_spectralGreenDiag (fun n _ ↦ by fin_cases n <;> simp)
      (by simp) (by simp) (by simp) (hasSum_fintype _ |>.summable) integrable_zero_measure
      ⟨0, by simp⟩
  have hgt : Tendsto twoPoleSpectralGreenDiag (𝓝[>] 1) atBot := by
    rw [twoPoleSpectralGreenDiag_def]
    refine tendsto_spectralGreenDiag_nhdsGT_atBot (k := (0 : Fin 2)) (R := 1 / (3 - 1))
      (by simp) (Filter.Eventually.of_forall fun _ ↦ hasSum_fintype _ |>.summable) ?_
    rw [twoPole_rem_zero_eq]
    exact (continuousAt_const.div ((continuousAt_const (y := (3 : ℝ))).sub continuousAt_id)
      (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  have hlt : Tendsto twoPoleSpectralGreenDiag (𝓝[<] 3) atTop := by
    rw [twoPoleSpectralGreenDiag_def]
    refine tendsto_spectralGreenDiag_nhdsLT_atTop (k := (1 : Fin 2)) (R := 1 / (1 - 3))
      (by simp) (Filter.Eventually.of_forall fun _ ↦ hasSum_fintype _ |>.summable) ?_
    rw [twoPole_rem_one_eq]
    exact (continuousAt_const.div ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id)
      (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  exact existsUnique_eq_in_Ioo_of_strictMonoOn (by norm_num)
    (fun r hr ↦ (twoPole_continuousAt hr.1.ne' hr.2.ne).continuousWithinAt) hmono hgt hlt c

/-- Singular renormalized diagonal Green function with harmonic poles `E n = n + 1`, `s = 0`. -/
def harmonicRenormGreenDiag (r : ℝ) : ℝ :=
  renormSpectralGreenDiag (fun n : ℕ ↦ (n : ℝ) + 1) (fun _ : ℕ ↦ (1 : ℂ))
    (0 : Measure Unit) (fun _ ↦ 0) (fun _ ↦ 0) 0 r

/-- Unapplied definitional unfolding of `LinearPMap.harmonicRenormGreenDiag`. -/
theorem harmonicRenormGreenDiag_def : harmonicRenormGreenDiag =
    renormSpectralGreenDiag (fun n : ℕ ↦ (n : ℝ) + 1) (fun _ : ℕ ↦ (1 : ℂ))
      (0 : Measure Unit) (fun _ ↦ 0) (fun _ ↦ 0) 0 := by rfl

@[simp, grind =] theorem harmonicRenormGreenDiag_apply (r : ℝ) :
    harmonicRenormGreenDiag r = ∑' n : ℕ, r / (((n : ℝ) + 1 - r) * ((n : ℝ) + 1)) := by
  simp [harmonicRenormGreenDiag_def, renormSpectralGreenDiag_apply]

private theorem summable_harmonic_inv_sq :
    Summable fun n : ℕ ↦ ‖(1 : ℂ)‖ ^ 2 / ((n : ℝ) + 1 + 0) ^ 2 :=
  ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun _ ↦ by
    simp

private theorem not_summable_harmonic_inv :
    ¬ Summable fun n : ℕ ↦ ‖(1 : ℂ)‖ ^ 2 / ((n : ℝ) + 1 + 0) := fun h ↦
  Real.not_summable_natCast_inv <| (summable_nat_add_iff 1).mp <| h.congr fun _ ↦ by simp [one_div]

/-- The singular renormalized harmonic Green function diverges to `-∞` as `r → -∞`. -/
theorem tendsto_harmonicRenormGreenDiag_atBot :
    Tendsto harmonicRenormGreenDiag atBot atBot := by
  rw [harmonicRenormGreenDiag_def]
  exact tendsto_renormSpectralGreenDiag_atBot_atBot
    (fun _ _ ↦ by positivity) (by simp) summable_harmonic_inv_sq not_summable_harmonic_inv

private theorem harmonicRenorm_props :
    ContinuousOn harmonicRenormGreenDiag (Iio 1) ∧
      StrictMonoOn harmonicRenormGreenDiag (Iio 1) ∧
      Tendsto harmonicRenormGreenDiag (𝓝[<] 1) atTop := by
  have hcont : ContinuousOn harmonicRenormGreenDiag (Iio 1) := fun r (hr : r < 1) ↦ by
    rw [harmonicRenormGreenDiag_def]
    refine (hasDerivAt_renormSpectralGreenDiag (δ := (1 - r) / 2) (by linarith) (fun n _ ↦ ?_)
      (fun _ _ ↦ by positivity) (by simp) (by simp) (by simp) (by simp) summable_harmonic_inv_sq
      integrable_zero_measure).differentiableAt.continuousAt.continuousWithinAt
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; rw [abs_of_nonneg (by linarith)]; linarith
  have hmono : StrictMonoOn harmonicRenormGreenDiag (Iio 1) := by
    rw [harmonicRenormGreenDiag_def]
    exact strictMonoOn_renormSpectralGreenDiag_Iio
      (fun n _ ↦ by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      (fun _ _ ↦ by positivity) (by simp) (by simp) (by simp) (by simp)
      summable_harmonic_inv_sq integrable_zero_measure ⟨0, by simp⟩
  let E₀ : ℝ := ((0 : ℕ) : ℝ) + 1
  have hE₀ : E₀ = 1 := by simp [E₀]
  let E' : {n : ℕ // n ≠ 0} → ℝ := fun n ↦ (n.1 : ℝ) + 1
  let φ' : {n : ℕ // n ≠ 0} → ℂ := fun _ ↦ 1
  have hsum2' : Summable fun n : {n : ℕ // n ≠ 0} ↦ ‖φ' n‖ ^ 2 / (E' n + 0) ^ 2 :=
    summable_harmonic_inv_sq.subtype _
  have hgap1 : ∀ n : {n : ℕ // n ≠ 0}, φ' n ≠ 0 → 2 * (1 / 4 : ℝ) ≤ |E' n - E₀| := by
    rintro ⟨n, hn⟩ _; have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    dsimp only [E']; rw [hE₀, abs_of_nonneg (by linarith)]; linarith
  have hrem := (hasDerivAt_renormSpectralGreenDiag (E := E') (φa := φ')
    (μ := (0 : Measure Unit)) (ℓ := fun _ ↦ 0) (χa := fun _ ↦ 0) (s := 0) (r₀ := E₀)
    (δ := 1 / 4) (by norm_num) hgap1 (fun ⟨_, _⟩ _ ↦ by dsimp only [E']; positivity)
    (by simp) (by simp) (by simp) (by simp) hsum2' integrable_zero_measure).differentiableAt
    |>.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio E₀))
  have hsum_ev : ∀ᶠ r in 𝓝[<] E₀, Summable fun n : {n : ℕ // n ≠ 0} ↦
      ‖φ' n‖ ^ 2 * (r + 0) / ((E' n - r) * (E' n + 0)) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < E₀)
    have hr1 : r < 1 := hE₀ ▸ hr
    exact (hsum2'.mul_left (|r + 0| * ((2 * ((2 - r) / 2) + |r + 0|) / ((2 - r) / 2))))
      |>.of_norm_bounded fun ⟨n, hn⟩ ↦
        (gap_bounds_renorm (c := ‖φ' ⟨n, hn⟩‖ ^ 2) (lam₀ := E' ⟨n, hn⟩) (r₀ := r) (t := r)
          (s := 0) (δ := (2 - r) / 2) (sq_nonneg _) (by linarith)
          (fun _ ↦ by
            have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
            dsimp only [E']; rw [abs_of_nonneg (by linarith)]; linarith)
          (fun _ ↦ by dsimp only [E']; positivity) ⟨by linarith, by linarith⟩).1
  have htop : Tendsto harmonicRenormGreenDiag (𝓝[<] E₀) atTop := by
    rw [harmonicRenormGreenDiag_def]
    exact tendsto_renormSpectralGreenDiag_nhdsLT_atTop (k := 0) (by simp) (by positivity)
      hsum_ev hrem
  rw [hE₀] at htop; exact ⟨hcont, hmono, htop⟩

/-- For every real target `c : ℝ`, `harmonicRenormGreenDiag r = c` has a unique root `< 1`. -/
theorem existsUnique_harmonicRenormGreenDiag_lt_one (c : ℝ) :
    ∃! r : ℝ, r < 1 ∧ harmonicRenormGreenDiag r = c :=
  existsUnique_eq_lt_of_tendsto_atBot harmonicRenorm_props.1 harmonicRenorm_props.2.1
    tendsto_harmonicRenormGreenDiag_atBot harmonicRenorm_props.2.2 c

/-- Even for negative target values `c < 0`, `harmonicRenormGreenDiag r = c` admits a unique root
strictly below `0`. -/
theorem existsUnique_harmonicRenormGreenDiag_lt_zero {c : ℝ} (hc : c < 0) :
    ∃! r : ℝ, r < 0 ∧ harmonicRenormGreenDiag r = c := by
  have hzero : harmonicRenormGreenDiag (-0) = 0 := by simp [harmonicRenormGreenDiag_def]
  simpa using existsUnique_eq_lt_neg_of_tendsto_atBot (s := 0) harmonicRenorm_props.1
    harmonicRenorm_props.2.1 tendsto_harmonicRenormGreenDiag_atBot harmonicRenorm_props.2.2
    (by norm_num) hzero hc

end Witnesses

end LinearPMap
