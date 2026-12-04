module

public import PaperLib.Analysis.Fourier.NeuralOperator.SobolevOps
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Smooth Four-Neuron Mixed-Difference Bilinear Product Gadget

This module constructs and analyzes the smooth four-neuron mixed-difference bilinear product
approximation gadget underlying universal approximation for multi-layer Fourier neural operators
on periodic Sobolev spaces under standard Lean axioms:

1. **Second-derivative nonvanishing witness**: every smooth (`C^∞`) scalar activation function
   `σ : ℝ → ℝ` that does not coincide globally with any polynomial admits a basepoint `t₂ : ℝ`
   satisfying `deriv (deriv σ) t₂ ≠ 0`
   (`Real.exists_iteratedDeriv_two_ne_zero_of_contDiff_not_polynomial`).
2. **Mixed-difference bilinear product gadget (`UnitAddTorus.bilinearDiff`)**: exact
   double-integral remainder identity (`UnitAddTorus.bilinearDiff_sub_mul_eq_integral`) and
   uniform `L^∞` convergence to `(u, v) ↦ u * v` on bounded scalar inputs as `h → 0⁺`
   (`UnitAddTorus.exists_abs_bilinearDiff_sub_lt`).
3. **Periodic Sobolev modulation & smooth bias-shift continuity**: uniform `H^{s'}` convergence
   for products of a spatially constant scalar `z ∈ [-B, B]` with a fixed smooth `ℤ^d`-periodic
   carrier wave (`UnitAddTorus.exists_sobolev_norm_bilinearDiff_sub_lt`), together with global
   `H^{s'}` continuity of scalar translations through smooth spatial biases
   (`UnitAddTorus.continuous_ofSmooth_comp_add_bias`).

## Main declarations

* `Real.exists_iteratedDeriv_two_ne_zero_of_contDiff_not_polynomial`: nonvanishing second
  derivative witness for smooth non-polynomial activations.
* `UnitAddTorus.bilinearDiff`, `UnitAddTorus.bilinearDiff_def`,
  `UnitAddTorus.bilinearDiff_zero_left`, `UnitAddTorus.bilinearDiff_zero_right`: four-neuron
  mixed-difference bilinear product gadget.
* `UnitAddTorus.bilinearDiff_sub_mul_eq_integral`,
  `UnitAddTorus.exists_abs_bilinearDiff_sub_lt`: double-integral remainder representation and
  uniform bounded-input scalar convergence.
* `UnitAddTorus.contDiff_bilinearDiff_smul`,
  `UnitAddTorus.exists_sobolev_norm_bilinearDiff_sub_lt`,
  `UnitAddTorus.continuous_ofSmooth_comp_add_bias`: smooth periodic Sobolev carrier-wave
  modulation bound and bias-translation continuity in `PeriodicEuclideanSobolev`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Polynomial

/-! ### 1. Second-Derivative Witness for Smooth Non-Polynomial Activations -/

namespace Real

/-- Every `C^∞` activation `σ : ℝ → ℝ` that does not coincide globally on `ℝ` with any polynomial
`P : ℝ[X]` admits a point `t₂ : ℝ` with `deriv (deriv σ) t₂ ≠ 0`. -/
theorem exists_iteratedDeriv_two_ne_zero_of_contDiff_not_polynomial
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hnp : ∀ P : Polynomial ℝ, ∃ t : ℝ, σ t ≠ P.eval t) :
    ∃ t₂ : ℝ, deriv (deriv σ) t₂ ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hd0 : Differentiable ℝ σ := hσ.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv σ) := by
    simpa only [iteratedDeriv_one] using
      (hσ.differentiable_iteratedDeriv 1 (by simp : ((1 : ℕ) : ℕ∞ω) < ∞))
  have hconst1 : ∀ t : ℝ, deriv σ t = deriv σ 0 :=
    fun t ↦ is_const_of_deriv_eq_zero hd1 hzero t 0
  let φ : ℝ → ℝ := fun t ↦ σ t - (σ 0 + deriv σ 0 * t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ 0 t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ σ 0 + deriv σ 0 * u) (deriv σ 0) t := by
      simpa only [mul_one, zero_add] using
        ((hasDerivAt_id' t).const_mul (deriv σ 0)).const_add (σ 0)
    have hsub := (hd0 t).hasDerivAt.sub hlin
    rwa [hconst1 t, sub_self] at hsub
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_deriv t).differentiableAt
  have hφ_eq : ∀ t : ℝ, φ t = φ 0 :=
    fun t ↦ is_const_of_deriv_eq_zero hφ_diff (fun u ↦ (hφ_deriv u).deriv) t 0
  obtain ⟨t, ht⟩ := hnp (Polynomial.C (σ 0) + Polynomial.C (deriv σ 0) * Polynomial.X)
  apply ht
  have ht0 : φ t = 0 := by
    simpa [φ] using hφ_eq t
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  linarith [show σ t - (σ 0 + deriv σ 0 * t) = 0 from ht0]

end Real

/-! ### 2. Mixed-Difference Bilinear Product Gadget and `L^∞` Convergence -/

namespace UnitAddTorus

/-- **Four-neuron mixed-difference bilinear product gadget**:
`(σ(t₂ + h u + h v) - σ(t₂ + h u - h v) - σ(t₂ + h v) + σ(t₂ - h v)) / (2 h² σ''(t₂))`. -/
def bilinearDiff (σ : ℝ → ℝ) (t₂ h u v : ℝ) : ℝ :=
  (σ (t₂ + h * u + h * v) - σ (t₂ + h * u - h * v) -
    σ (t₂ + h * v) + σ (t₂ - h * v)) / (2 * h ^ 2 * deriv (deriv σ) t₂)

/-- Definitional unfolding of `UnitAddTorus.bilinearDiff`. -/
theorem bilinearDiff_def (σ : ℝ → ℝ) (t₂ h u v : ℝ) :
    bilinearDiff σ t₂ h u v =
      (σ (t₂ + h * u + h * v) - σ (t₂ + h * u - h * v) -
        σ (t₂ + h * v) + σ (t₂ - h * v)) / (2 * h ^ 2 * deriv (deriv σ) t₂) := by
  rfl

/-- `bilinearDiff` vanishes identically when the first factor is `0`. -/
@[simp, grind =]
theorem bilinearDiff_zero_left (σ : ℝ → ℝ) (t₂ h v : ℝ) :
    bilinearDiff σ t₂ h 0 v = 0 := by
  simp [bilinearDiff_def]

/-- `bilinearDiff` vanishes identically when the second factor is `0`. -/
@[simp, grind =]
theorem bilinearDiff_zero_right (σ : ℝ → ℝ) (t₂ h u : ℝ) :
    bilinearDiff σ t₂ h u 0 = 0 := by
  simp [bilinearDiff_def]

private theorem contDiff_deriv_of_contDiff {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ (deriv σ) := by
  rw [contDiff_infty] at hσ ⊢
  intro k
  exact (contDiff_succ_iff_deriv.mp (hσ (k + 1))).2.2

private theorem sub_symm_eq_integral_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a b : ℝ) :
    g (a + b) - g (a - b) = b * ∫ θ in (-1 : ℝ)..1, deriv g (a + θ * b) := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hcont : Continuous (fun θ : ℝ ↦ deriv g (a + θ * b) * b) :=
    ((contDiff_deriv_of_contDiff hg).continuous.comp
      (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
  have hderiv : ∀ θ ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ g (a + s * b)) (deriv g (a + θ * b) * b) θ := fun θ _ ↦ by
    have haff : HasDerivAt (fun s : ℝ ↦ a + s * b) b θ := by
      simpa only [one_mul, zero_add] using ((hasDerivAt_id' θ).mul_const b).const_add a
    exact (hd (a + θ * b)).hasDerivAt.comp θ haff
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (-1) 1)
  have hmul : (∫ θ in (-1 : ℝ)..1, deriv g (a + θ * b) * b) =
      b * ∫ θ in (-1 : ℝ)..1, deriv g (a + θ * b) := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
  linarith [show g (a + 1 * b) - g (a + (-1) * b) = g (a + b) - g (a - b) by
    congr 1 <;> congr 1 <;> ring]

private theorem sub_add_eq_integral_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a b : ℝ) :
    g (a + b) - g a = b * ∫ τ in (0 : ℝ)..1, deriv g (a + τ * b) := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hcont : Continuous (fun τ : ℝ ↦ deriv g (a + τ * b) * b) :=
    ((contDiff_deriv_of_contDiff hg).continuous.comp
      (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ g (a + s * b)) (deriv g (a + τ * b) * b) τ := fun τ _ ↦ by
    have haff : HasDerivAt (fun s : ℝ ↦ a + s * b) b τ := by
      simpa only [one_mul, zero_add] using ((hasDerivAt_id' τ).mul_const b).const_add a
    exact (hd (a + τ * b)).hasDerivAt.comp τ haff
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)
  have hmul : (∫ τ in (0 : ℝ)..1, deriv g (a + τ * b) * b) =
      b * ∫ τ in (0 : ℝ)..1, deriv g (a + τ * b) := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
  linarith [show g (a + 1 * b) - g (a + 0 * b) = g (a + b) - g a by
    congr 1 <;> congr 1 <;> ring]

/-- **Double-integral remainder identity** for `bilinearDiff`: for `σ ∈ C^∞(ℝ)`, `h ≠ 0`, and
`deriv (deriv σ) t₂ ≠ 0`, the approximation error `bilinearDiff σ t₂ h u v - u * v` equals the
normalized average of `σ''(t₂ + h τ u + h θ v) - σ''(t₂)` over `(θ, τ) ∈ [-1, 1] × [0, 1]`. -/
theorem bilinearDiff_sub_mul_eq_integral
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {t₂ h : ℝ} (hh : h ≠ 0)
    (ht₂ : deriv (deriv σ) t₂ ≠ 0) (u v : ℝ) :
    bilinearDiff σ t₂ h u v - u * v =
      (u * v / (2 * deriv (deriv σ) t₂)) *
        ∫ θ in (-1 : ℝ)..1, ∫ τ in (0 : ℝ)..1,
          (deriv (deriv σ) (t₂ + h * τ * u + h * θ * v) - deriv (deriv σ) t₂) := by
  have hσ' : ContDiff ℝ ∞ (deriv σ) := contDiff_deriv_of_contDiff hσ
  have hσ''_cont : Continuous (deriv (deriv σ)) :=
    (contDiff_deriv_of_contDiff hσ').continuous
  have hnum1 :
      (σ (t₂ + h * u + h * v) - σ (t₂ + h * u - h * v)) -
        (σ (t₂ + h * v) - σ (t₂ - h * v)) =
      h * v * ∫ θ in (-1 : ℝ)..1,
        (deriv σ (t₂ + h * θ * v + h * u) - deriv σ (t₂ + h * θ * v)) := by
    rw [sub_symm_eq_integral_deriv hσ (t₂ + h * u) (h * v),
      sub_symm_eq_integral_deriv hσ t₂ (h * v), ← mul_sub]
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ deriv σ (t₂ + h * u + θ * (h * v))) volume (-1) 1 :=
      (hσ'.continuous.comp (continuous_const.add (continuous_id.mul continuous_const)))
        |>.intervalIntegrable (-1) 1
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ deriv σ (t₂ + θ * (h * v))) volume (-1) 1 :=
      (hσ'.continuous.comp (continuous_const.add (continuous_id.mul continuous_const)))
        |>.intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_sub hi1 hi2]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 1 <;> congr 1 <;> ring
  have hinner (θ : ℝ) :
      deriv σ (t₂ + h * θ * v + h * u) - deriv σ (t₂ + h * θ * v) =
        h * u * ∫ τ in (0 : ℝ)..1, deriv (deriv σ) (t₂ + h * τ * u + h * θ * v) := by
    rw [sub_add_eq_integral_deriv hσ' (t₂ + h * θ * v) (h * u)]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    congr 1; ring
  have hnum2 :
      σ (t₂ + h * u + h * v) - σ (t₂ + h * u - h * v) - σ (t₂ + h * v) + σ (t₂ - h * v) =
        h ^ 2 * u * v * ∫ θ in (-1 : ℝ)..1, ∫ τ in (0 : ℝ)..1,
          deriv (deriv σ) (t₂ + h * τ * u + h * θ * v) := by
    have lhs_eq :
        σ (t₂ + h * u + h * v) - σ (t₂ + h * u - h * v) - σ (t₂ + h * v) + σ (t₂ - h * v) =
          (σ (t₂ + h * u + h * v) - σ (t₂ + h * u - h * v)) -
            (σ (t₂ + h * v) - σ (t₂ - h * v)) := by ring
    rw [lhs_eq, hnum1]
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    ring
  have hconst_int :
      (∫ θ in (-1 : ℝ)..1, ∫ τ in (0 : ℝ)..1,
        (deriv (deriv σ) (t₂ + h * τ * u + h * θ * v) - deriv (deriv σ) t₂)) =
      (∫ θ in (-1 : ℝ)..1, ∫ τ in (0 : ℝ)..1,
        deriv (deriv σ) (t₂ + h * τ * u + h * θ * v)) - 2 * deriv (deriv σ) t₂ := by
    have hτ (θ : ℝ) :
        (∫ τ in (0 : ℝ)..1,
          (deriv (deriv σ) (t₂ + h * τ * u + h * θ * v) - deriv (deriv σ) t₂)) =
        (∫ τ in (0 : ℝ)..1, deriv (deriv σ) (t₂ + h * τ * u + h * θ * v)) -
          deriv (deriv σ) t₂ := by
      have hi : IntervalIntegrable
          (fun τ : ℝ ↦ deriv (deriv σ) (t₂ + h * τ * u + h * θ * v)) volume 0 1 :=
        (hσ''_cont.comp ((continuous_const.add
          ((continuous_const.mul continuous_id).mul continuous_const)).add continuous_const))
            |>.intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp
    simp_rw [hτ]
    have houter_cont : Continuous
        (fun θ : ℝ ↦ ∫ τ in (0 : ℝ)..1, deriv (deriv σ) (t₂ + h * τ * u + h * θ * v)) := by
      have hjoint : Continuous
          (fun p : ℝ × ℝ ↦ deriv (deriv σ) (t₂ + h * p.2 * u + h * p.1 * v)) :=
        hσ''_cont.comp (((continuous_const.add
          ((continuous_const.mul continuous_snd).mul continuous_const)).add
            ((continuous_const.mul continuous_fst).mul continuous_const)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1
    rw [intervalIntegral.integral_sub (houter_cont.intervalIntegrable (-1) 1)
      intervalIntegrable_const, intervalIntegral.integral_const]
    norm_num [smul_eq_mul]
  rw [bilinearDiff_def, hnum2, hconst_int]
  have hden : 2 * h ^ 2 * deriv (deriv σ) t₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hh)) ht₂
  have hden2 : 2 * deriv (deriv σ) t₂ ≠ 0 := mul_ne_zero two_ne_zero ht₂
  field_simp [hden, hden2]

private theorem exists_bound_iteratedDeriv_on_Icc {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (m : ℕ) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc a b, |iteratedDeriv m σ x| ≤ M := by
  have hc : Continuous (iteratedDeriv m σ) :=
    hσ.continuous_iteratedDeriv m (by simp : ((m : ℕ) : ℕ∞ω) ≤ ∞)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun x hx ↦ ?_⟩
  exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left M 0)

private theorem abs_sub_le_of_deriv_le_Icc {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {a b L : ℝ} (hL : ∀ x ∈ Set.Icc a b, |deriv g x| ≤ L)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |g y - g x| ≤ L * |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun z _ ↦ hg z)
    (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hL z hz)
    (convex_Icc a b) hx hy
  simpa only [Real.norm_eq_abs] using h

private theorem abs_iteratedDeriv_two_eq (σ : ℝ → ℝ) :
    iteratedDeriv 2 σ = deriv (deriv σ) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private theorem abs_iteratedDeriv_three_eq (σ : ℝ → ℝ) :
    iteratedDeriv 3 σ = deriv (deriv (deriv σ)) := by
  ext x
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, abs_iteratedDeriv_two_eq]

private theorem bilinearDiff_rem_zero_one_two_bound
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {t₂ : ℝ} (ht₂ : deriv (deriv σ) t₂ ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ C₀₁₂ : ℝ, 0 ≤ C₀₁₂ ∧ ∀ {h z y : ℝ}, 0 < h → h ≤ 1 → |z| ≤ R → |y| ≤ R →
      |bilinearDiff σ t₂ h z y - z * y| ≤ C₀₁₂ * h ∧
      |deriv (fun s ↦ bilinearDiff σ t₂ h z s - z * s) y| ≤ C₀₁₂ * h ∧
      |deriv (deriv (fun s ↦ bilinearDiff σ t₂ h z s - z * s)) y| ≤ C₀₁₂ * h := by
  obtain ⟨M₃, hM₃_nn, hM₃⟩ :=
    exists_bound_iteratedDeriv_on_Icc hσ 3 (t₂ - 2 * R) (t₂ + 2 * R)
  have hd0 : Differentiable ℝ σ := hσ.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv σ) := (contDiff_deriv_of_contDiff hσ).differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv (deriv σ)) :=
    (contDiff_deriv_of_contDiff (contDiff_deriv_of_contDiff hσ)).differentiable (by simp)
  have hM₃' : ∀ x ∈ Set.Icc (t₂ - 2 * R) (t₂ + 2 * R), |deriv (deriv (deriv σ)) x| ≤ M₃ := by
    intro x hx
    simpa only [← abs_iteratedDeriv_three_eq] using hM₃ x hx
  have ht₂_pos : 0 < |deriv (deriv σ) t₂| := abs_pos.mpr ht₂
  let C : ℝ := (2 * M₃ * (R ^ 3 + R ^ 2 + R)) / |deriv (deriv σ) t₂|
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun {h z y} hh0 hh1 hz hy ↦ ?_⟩
  have hmem2 : ∀ u v : ℝ, |u| ≤ R → |v| ≤ R →
      t₂ + h * u + h * v ∈ Set.Icc (t₂ - 2 * R) (t₂ + 2 * R) := fun u v hu hv ↦ by
    have hu' : |h * u| ≤ R := by
      rw [abs_mul, abs_of_pos hh0]
      nlinarith [abs_nonneg u]
    have hv' : |h * v| ≤ R := by
      rw [abs_mul, abs_of_pos hh0]
      nlinarith [abs_nonneg v]
    rw [abs_le] at hu' hv'
    exact ⟨by linarith, by linarith⟩
  have ht₂_mem : t₂ ∈ Set.Icc (t₂ - 2 * R) (t₂ + 2 * R) := ⟨by linarith, by linarith⟩
  -- Helper: |σ'(a + h * z) - σ'(a) - h * z * σ''(t₂)| ≤ 2 * M₃ * R ^ 2 * h ^ 2 for a = t₂ ± h * v
  have hfirst_diff : ∀ v : ℝ, |v| ≤ R →
      |(deriv σ (t₂ + h * z + h * v) - deriv σ (t₂ + h * v)) -
        h * z * deriv (deriv σ) t₂| ≤ 2 * M₃ * R ^ 2 * h ^ 2 := fun v hv ↦ by
    let φ : ℝ → ℝ := fun s ↦ deriv σ (t₂ + h * s + h * v) - h * s * deriv (deriv σ) t₂
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ
        (h * (deriv (deriv σ) (t₂ + h * s + h * v) - deriv (deriv σ) t₂)) s := fun s ↦ by
      have haff : HasDerivAt (fun u : ℝ ↦ t₂ + h * u + h * v) h s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ t₂ + h * u) h s := by
          simpa only [mul_one, zero_add] using ((hasDerivAt_id' s).const_mul h).const_add t₂
        simpa only [add_zero] using h1.add_const (h * v)
      have hd_part := (hd1 (t₂ + h * s + h * v)).hasDerivAt.comp s haff
      have hlin : HasDerivAt (fun u : ℝ ↦ h * u * deriv (deriv σ) t₂)
          (h * deriv (deriv σ) t₂) s := by
        simpa only [mul_one, mul_assoc] using
          ((hasDerivAt_id' s).const_mul h).mul_const (deriv (deriv σ) t₂)
      exact (hd_part.sub hlin).congr_deriv (by ring)
    have hφ_diff : Differentiable ℝ φ := fun s ↦ (hφ_deriv s).differentiableAt
    have hφ_bound : ∀ s ∈ Set.Icc (-R) R, |deriv φ s| ≤ 2 * M₃ * R * h ^ 2 := fun s hs ↦ by
      have hs_abs : |s| ≤ R := abs_le.mpr hs
      rw [(hφ_deriv s).deriv, abs_mul, abs_of_pos hh0]
      have hd2_lip := abs_sub_le_of_deriv_le_Icc hd2 hM₃' ht₂_mem (hmem2 s v hs_abs hv)
      have hdist : |(t₂ + h * s + h * v) - t₂| ≤ 2 * R * h := by
        rw [show (t₂ + h * s + h * v) - t₂ = h * (s + v) by ring, abs_mul, abs_of_pos hh0]
        have hsv : |s + v| ≤ 2 * R := by linarith [abs_add_le s v]
        nlinarith
      calc
        h * |deriv (deriv σ) (t₂ + h * s + h * v) - deriv (deriv σ) t₂|
            ≤ h * (M₃ * |(t₂ + h * s + h * v) - t₂|) := mul_le_mul_of_nonneg_left hd2_lip hh0.le
        _ ≤ h * (M₃ * (2 * R * h)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hM₃_nn) hh0.le
        _ = 2 * M₃ * R * h ^ 2 := by ring
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
    have hz_mem : z ∈ Set.Icc (-R) R := abs_le.mp hz
    have hmvt := abs_sub_le_of_deriv_le_Icc hφ_diff hφ_bound h0_mem hz_mem
    have hφz : φ z - φ 0 =
        (deriv σ (t₂ + h * z + h * v) - deriv σ (t₂ + h * v)) -
          h * z * deriv (deriv σ) t₂ := by
      dsimp only [φ]; simp only [mul_zero, zero_mul, add_zero]; ring
    rw [hφz, sub_zero] at hmvt
    calc
      |(deriv σ (t₂ + h * z + h * v) - deriv σ (t₂ + h * v)) - h * z * deriv (deriv σ) t₂|
          ≤ 2 * M₃ * R * h ^ 2 * |z| := hmvt
      _ ≤ 2 * M₃ * R * h ^ 2 * R := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = 2 * M₃ * R ^ 2 * h ^ 2 := by ring
  let ψ : ℝ → ℝ := fun v ↦
    σ (t₂ + h * z + h * v) - σ (t₂ + h * z - h * v) - σ (t₂ + h * v) + σ (t₂ - h * v) -
      2 * h ^ 2 * deriv (deriv σ) t₂ * z * v
  have hψ_deriv : ∀ v : ℝ, HasDerivAt ψ
      (h * ((deriv σ (t₂ + h * z + h * v) - deriv σ (t₂ + h * v)) +
        (deriv σ (t₂ + h * z - h * v) - deriv σ (t₂ - h * v)) -
        2 * h * z * deriv (deriv σ) t₂)) v := fun v ↦ by
    have ha1 : HasDerivAt (fun s : ℝ ↦ t₂ + h * z + h * s) h v := by
      simpa only [mul_one, zero_add] using
        ((hasDerivAt_id' v).const_mul h).const_add (t₂ + h * z)
    have ha2 : HasDerivAt (fun s : ℝ ↦ t₂ + h * z - h * s) (-h) v := by
      have hm : HasDerivAt (fun s : ℝ ↦ t₂ + h * z + (-h) * s) (-h) v := by
        simpa only [mul_one, zero_add] using
          ((hasDerivAt_id' v).const_mul (-h)).const_add (t₂ + h * z)
      simpa only [neg_mul, ← sub_eq_add_neg] using hm
    have ha3 : HasDerivAt (fun s : ℝ ↦ t₂ + h * s) h v := by
      simpa only [mul_one, zero_add] using ((hasDerivAt_id' v).const_mul h).const_add t₂
    have ha4 : HasDerivAt (fun s : ℝ ↦ t₂ - h * s) (-h) v := by
      have hm : HasDerivAt (fun s : ℝ ↦ t₂ + (-h) * s) (-h) v := by
        simpa only [mul_one, zero_add] using ((hasDerivAt_id' v).const_mul (-h)).const_add t₂
      simpa only [neg_mul, ← sub_eq_add_neg] using hm
    have hd_1 := (hd0 (t₂ + h * z + h * v)).hasDerivAt.comp v ha1
    have hd_2 := (hd0 (t₂ + h * z - h * v)).hasDerivAt.comp v ha2
    have hd_3 := (hd0 (t₂ + h * v)).hasDerivAt.comp v ha3
    have hd_4 := (hd0 (t₂ - h * v)).hasDerivAt.comp v ha4
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * h ^ 2 * deriv (deriv σ) t₂ * z * s)
        (2 * h ^ 2 * deriv (deriv σ) t₂ * z) v := by
      simpa only [mul_one] using (hasDerivAt_id' v).const_mul (2 * h ^ 2 * deriv (deriv σ) t₂ * z)
    exact ((((hd_1.sub hd_2).sub hd_3).add hd_4).sub hlin).congr_deriv (by ring)
  have hψ'_bound : ∀ v : ℝ, |v| ≤ R → |deriv ψ v| ≤ 4 * M₃ * R ^ 2 * h ^ 3 := fun v hv ↦ by
    rw [(hψ_deriv v).deriv, abs_mul, abs_of_pos hh0]
    have hb1 := hfirst_diff v hv
    have hb2 := hfirst_diff (-v) (by simpa only [abs_neg] using hv)
    have hrew : (t₂ + h * z + h * (-v)) = t₂ + h * z - h * v ∧
        (t₂ + h * (-v)) = t₂ - h * v := ⟨by ring, by ring⟩
    rw [hrew.1, hrew.2] at hb2
    have hsplit :
        (deriv σ (t₂ + h * z + h * v) - deriv σ (t₂ + h * v)) +
          (deriv σ (t₂ + h * z - h * v) - deriv σ (t₂ - h * v)) -
          2 * h * z * deriv (deriv σ) t₂ =
        ((deriv σ (t₂ + h * z + h * v) - deriv σ (t₂ + h * v)) - h * z * deriv (deriv σ) t₂) +
          ((deriv σ (t₂ + h * z - h * v) - deriv σ (t₂ - h * v)) - h * z * deriv (deriv σ) t₂) := by
      ring
    rw [hsplit]
    have htri := abs_add_le
      ((deriv σ (t₂ + h * z + h * v) - deriv σ (t₂ + h * v)) - h * z * deriv (deriv σ) t₂)
      ((deriv σ (t₂ + h * z - h * v) - deriv σ (t₂ - h * v)) - h * z * deriv (deriv σ) t₂)
    calc
      h * |((deriv σ (t₂ + h * z + h * v) - deriv σ (t₂ + h * v)) - h * z * deriv (deriv σ) t₂) +
            ((deriv σ (t₂ + h * z - h * v) - deriv σ (t₂ - h * v)) - h * z * deriv (deriv σ) t₂)|
          ≤ h * (4 * M₃ * R ^ 2 * h ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hh0.le
      _ = 4 * M₃ * R ^ 2 * h ^ 3 := by ring
  have hψ_bound_y : |ψ y| ≤ 4 * M₃ * R ^ 3 * h ^ 3 := by
    have hψ_diff : Differentiable ℝ ψ := fun v ↦ (hψ_deriv v).differentiableAt
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
    have hy_mem : y ∈ Set.Icc (-R) R := abs_le.mp hy
    have hmvt := abs_sub_le_of_deriv_le_Icc hψ_diff
      (fun v hv ↦ hψ'_bound v (abs_le.mpr hv)) h0_mem hy_mem
    have hψ0 : ψ 0 = 0 := by
      dsimp only [ψ]; simp only [mul_zero, add_zero, sub_zero]; ring
    rw [hψ0, sub_zero, sub_zero] at hmvt
    calc
      |ψ y| ≤ 4 * M₃ * R ^ 2 * h ^ 3 * |y| := hmvt
      _ ≤ 4 * M₃ * R ^ 2 * h ^ 3 * R := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = 4 * M₃ * R ^ 3 * h ^ 3 := by ring
  have hden_ne : 2 * h ^ 2 * deriv (deriv σ) t₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hh0.ne')) ht₂
  have hden_abs : |2 * h ^ 2 * deriv (deriv σ) t₂| = 2 * h ^ 2 * |deriv (deriv σ) t₂| := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (sq_pos_of_pos hh0)]
  let f : ℝ → ℝ := fun s ↦ bilinearDiff σ t₂ h z s - z * s
  have hf_eq : f = fun s ↦ ψ s / (2 * h ^ 2 * deriv (deriv σ) t₂) := by
    ext s; dsimp only [f, ψ]; rw [bilinearDiff_def]; field_simp [hden_ne]
  have hb0 : |f y| ≤ C * h := by
    rw [hf_eq, abs_div, hden_abs, div_le_iff₀ (by positivity)]
    have hle_C : 2 * M₃ * R ^ 3 / |deriv (deriv σ) t₂| ≤ C := by
      dsimp only [C]
      refine div_le_div_of_nonneg_right ?_ ht₂_pos.le
      nlinarith [sq_nonneg R]
    calc
      |ψ y| ≤ 4 * M₃ * R ^ 3 * h ^ 3 := hψ_bound_y
      _ = (2 * M₃ * R ^ 3 / |deriv (deriv σ) t₂|) * h * (2 * h ^ 2 * |deriv (deriv σ) t₂|) := by
            field_simp [ht₂_pos.ne']; ring
      _ ≤ C * h * (2 * h ^ 2 * |deriv (deriv σ) t₂|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_C hh0.le) (by positivity)
  have hf_deriv : ∀ s : ℝ, deriv f s = deriv ψ s / (2 * h ^ 2 * deriv (deriv σ) t₂) := fun s ↦ by
    rw [hf_eq]
    have hd := (hψ_deriv s).div_const (2 * h ^ 2 * deriv (deriv σ) t₂)
    exact hd.deriv.trans (by rw [(hψ_deriv s).deriv])
  have hb1 : |deriv f y| ≤ C * h := by
    rw [hf_deriv y, abs_div, hden_abs, div_le_iff₀ (by positivity)]
    have hle_C : 2 * M₃ * R ^ 2 / |deriv (deriv σ) t₂| ≤ C := by
      dsimp only [C]
      refine div_le_div_of_nonneg_right ?_ ht₂_pos.le
      nlinarith [pow_pos hR 3]
    calc
      |deriv ψ y| ≤ 4 * M₃ * R ^ 2 * h ^ 3 := hψ'_bound y hy
      _ = (2 * M₃ * R ^ 2 / |deriv (deriv σ) t₂|) * h * (2 * h ^ 2 * |deriv (deriv σ) t₂|) := by
            field_simp [ht₂_pos.ne']; ring
      _ ≤ C * h * (2 * h ^ 2 * |deriv (deriv σ) t₂|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_C hh0.le) (by positivity)
  have hf_deriv2 : deriv (deriv f) y =
      ((deriv (deriv σ) (t₂ + h * z + h * y) - deriv (deriv σ) (t₂ + h * y)) -
        (deriv (deriv σ) (t₂ + h * z - h * y) - deriv (deriv σ) (t₂ - h * y))) /
        (2 * deriv (deriv σ) t₂) := by
    have ha1 : HasDerivAt (fun s : ℝ ↦ t₂ + h * z + h * s) h y := by
      simpa only [mul_one, zero_add] using
        ((hasDerivAt_id' y).const_mul h).const_add (t₂ + h * z)
    have ha2 : HasDerivAt (fun s : ℝ ↦ t₂ + h * s) h y := by
      simpa only [mul_one, zero_add] using ((hasDerivAt_id' y).const_mul h).const_add t₂
    have ha3 : HasDerivAt (fun s : ℝ ↦ t₂ + h * z - h * s) (-h) y := by
      have hm : HasDerivAt (fun s : ℝ ↦ t₂ + h * z + (-h) * s) (-h) y := by
        simpa only [mul_one, zero_add] using
          ((hasDerivAt_id' y).const_mul (-h)).const_add (t₂ + h * z)
      simpa only [neg_mul, ← sub_eq_add_neg] using hm
    have ha4 : HasDerivAt (fun s : ℝ ↦ t₂ - h * s) (-h) y := by
      have hm : HasDerivAt (fun s : ℝ ↦ t₂ + (-h) * s) (-h) y := by
        simpa only [mul_one, zero_add] using ((hasDerivAt_id' y).const_mul (-h)).const_add t₂
      simpa only [neg_mul, ← sub_eq_add_neg] using hm
    have hd_1 := (hd1 (t₂ + h * z + h * y)).hasDerivAt.comp y ha1
    have hd_2 := (hd1 (t₂ + h * y)).hasDerivAt.comp y ha2
    have hd_3 := (hd1 (t₂ + h * z - h * y)).hasDerivAt.comp y ha3
    have hd_4 := (hd1 (t₂ - h * y)).hasDerivAt.comp y ha4
    have hd_quo :=
      (((hd_1.sub hd_2).add (hd_3.sub hd_4)).sub_const (2 * h * z * deriv (deriv σ) t₂)).div_const
        (2 * h * deriv (deriv σ) t₂)
    have hd1_ne : 2 * h * deriv (deriv σ) t₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hh0.ne') ht₂
    have hd0_ne : 2 * deriv (deriv σ) t₂ ≠ 0 := mul_ne_zero two_ne_zero ht₂
    have hf'_eq : deriv (deriv f) y = _ :=
      (congrArg (fun g ↦ deriv g y) (by
        ext s
        dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]
        rw [hf_deriv s, (hψ_deriv s).deriv]
        field_simp [hden_ne, hd1_ne])).trans hd_quo.deriv
    rw [hf'_eq]
    field_simp [hd1_ne, hd0_ne]
    ring
  have hb2 : |deriv (deriv f) y| ≤ C * h := by
    have hden2_abs : |2 * deriv (deriv σ) t₂| = 2 * |deriv (deriv σ) t₂| := by
      rw [abs_mul, abs_of_pos zero_lt_two]
    rw [hf_deriv2, abs_div, hden2_abs, div_le_iff₀ (by positivity)]
    have hy0_mem : t₂ + h * y ∈ Set.Icc (t₂ - 2 * R) (t₂ + 2 * R) := by
      simpa only [mul_zero, add_zero] using hmem2 0 y (by simp [hR.le]) hy
    have hny0_mem : t₂ - h * y ∈ Set.Icc (t₂ - 2 * R) (t₂ + 2 * R) := by
      simpa only [mul_zero, add_zero, mul_neg, ← sub_eq_add_neg] using
        hmem2 0 (-y) (by simp [hR.le]) (by simpa only [abs_neg] using hy)
    have hnyz_mem : t₂ + h * z - h * y ∈ Set.Icc (t₂ - 2 * R) (t₂ + 2 * R) := by
      simpa only [mul_neg, ← sub_eq_add_neg] using
        hmem2 z (-y) hz (by simpa only [abs_neg] using hy)
    have hm1 := abs_sub_le_of_deriv_le_Icc hd2 hM₃' hy0_mem (hmem2 z y hz hy)
    have hm2 := abs_sub_le_of_deriv_le_Icc hd2 hM₃' hny0_mem hnyz_mem
    have hhz : |h * z| ≤ R * h := by
      rw [abs_mul, abs_of_pos hh0, mul_comm]
      exact mul_le_mul_of_nonneg_right hz hh0.le
    have hd_pos : |deriv (deriv σ) (t₂ + h * z + h * y) - deriv (deriv σ) (t₂ + h * y)| ≤
        M₃ * R * h := by
      rw [show (t₂ + h * z + h * y) - (t₂ + h * y) = h * z by ring] at hm1
      exact hm1.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hhz hM₃_nn)
    have hd_neg : |deriv (deriv σ) (t₂ + h * z - h * y) - deriv (deriv σ) (t₂ - h * y)| ≤
        M₃ * R * h := by
      rw [show (t₂ + h * z - h * y) - (t₂ - h * y) = h * z by ring] at hm2
      exact hm2.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hhz hM₃_nn)
    have hnum_le :
        |(deriv (deriv σ) (t₂ + h * z + h * y) - deriv (deriv σ) (t₂ + h * y)) -
          (deriv (deriv σ) (t₂ + h * z - h * y) - deriv (deriv σ) (t₂ - h * y))| ≤
          2 * M₃ * R * h := by
      have htri := abs_sub
        (deriv (deriv σ) (t₂ + h * z + h * y) - deriv (deriv σ) (t₂ + h * y))
        (deriv (deriv σ) (t₂ + h * z - h * y) - deriv (deriv σ) (t₂ - h * y))
      linarith
    have hle_C : M₃ * R / |deriv (deriv σ) t₂| ≤ C := by
      dsimp only [C]
      refine div_le_div_of_nonneg_right ?_ ht₂_pos.le
      nlinarith [pow_pos hR 3, sq_nonneg R]
    calc
      |(deriv (deriv σ) (t₂ + h * z + h * y) - deriv (deriv σ) (t₂ + h * y)) -
          (deriv (deriv σ) (t₂ + h * z - h * y) - deriv (deriv σ) (t₂ - h * y))|
          ≤ 2 * M₃ * R * h := hnum_le
      _ = (M₃ * R / |deriv (deriv σ) t₂|) * h * (2 * |deriv (deriv σ) t₂|) := by
            field_simp [ht₂_pos.ne']
      _ ≤ C * h * (2 * |deriv (deriv σ) t₂|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_C hh0.le) (by positivity)
  exact ⟨hb0, hb1, hb2⟩

/-- **Uniform `L^∞` convergence of `bilinearDiff` on bounded scalar inputs**: for any `σ ∈ C^∞(ℝ)`
with `deriv (deriv σ) t₂ ≠ 0`, any bound `B : ℝ`, and any `ε > 0`, there exists `h₀ > 0` such that
`|bilinearDiff σ t₂ h u v - u * v| < ε` for all `h ∈ (0, h₀)` and `|u| ≤ B`, `|v| ≤ B`. -/
theorem exists_abs_bilinearDiff_sub_lt
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {t₂ : ℝ} (ht₂ : deriv (deriv σ) t₂ ≠ 0)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀, ∀ u v : ℝ, |u| ≤ B → |v| ≤ B →
      |bilinearDiff σ t₂ h u v - u * v| < ε := by
  let R : ℝ := max B 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨C, hC_nn, hC⟩ := bilinearDiff_rem_zero_one_two_bound hσ ht₂ hR
  let h₀ : ℝ := min 1 (ε / (C + 1))
  have hh₀ : 0 < h₀ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine ⟨h₀, hh₀, fun h hh u v hu hv ↦ ?_⟩
  have hh0 : 0 < h := hh.1
  have hh1 : h ≤ 1 := hh.2.le.trans (min_le_left _ _)
  have hh_lt : h < ε / (C + 1) := hh.2.trans_le (min_le_right _ _)
  have hb := (hC hh0 hh1 (hu.trans (le_max_left B 1)) (hv.trans (le_max_left B 1))).1
  have hlt : h * (C + 1) < ε := (lt_div_iff₀ (by linarith)).mp hh_lt
  linarith

/-! ### 3. Periodic Sobolev Carrier-Wave Modulation and Smooth Bias-Shift Continuity -/

private theorem iteratedDeriv_comp_affine {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a c : ℝ) :
    ∀ (m : ℕ) (y : ℝ),
      iteratedDeriv m (fun s : ℝ ↦ g (a + c * s)) y = c ^ m * iteratedDeriv m g (a + c * y)
  | 0, y => by simp
  | m + 1, y => by
      have ih := fun s ↦ iteratedDeriv_comp_affine hg a c m s
      rw [iteratedDeriv_succ, show iteratedDeriv m (fun s : ℝ ↦ g (a + c * s)) =
        fun s ↦ c ^ m * iteratedDeriv m g (a + c * s) from funext ih]
      have hdm : Differentiable ℝ (iteratedDeriv m g) :=
        hg.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))
      have haff : HasDerivAt (fun s : ℝ ↦ a + c * s) c y := by
        simpa only [mul_one, zero_add] using ((hasDerivAt_id' y).const_mul c).const_add a
      have hcomp : HasDerivAt (fun s : ℝ ↦ c ^ m * iteratedDeriv m g (a + c * s))
          (c ^ m * (deriv (iteratedDeriv m g) (a + c * y) * c)) y :=
        ((hdm (a + c * y)).hasDerivAt.comp y haff).const_mul (c ^ m)
      rw [hcomp.deriv, ← iteratedDeriv_succ]
      ring

private theorem iteratedDeriv_linear_eq_zero_of_three_le (z : ℝ) :
    ∀ {m : ℕ}, 3 ≤ m → ∀ y : ℝ, iteratedDeriv m (fun s : ℝ ↦ z * s) y = 0
  | 0, hm, _ => by omega
  | 1, hm, _ => by omega
  | 2, hm, _ => by omega
  | m + 3, _, y => by
      have hd1 : deriv (fun s : ℝ ↦ z * s) = fun _ ↦ z :=
        funext fun s ↦ by simpa only [mul_one] using ((hasDerivAt_id' s).const_mul z).deriv
      have hd2 : deriv (deriv (fun s : ℝ ↦ z * s)) = 0 := by
        rw [hd1]; ext s; simp
      have hall : ∀ p : ℕ, iteratedDeriv (p + 2) (fun s : ℝ ↦ z * s) = 0 := by
        intro p
        induction p with
        | zero =>
            ext s
            rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]
        | succ p ih =>
            ext s
            rw [show p + 1 + 2 = (p + 2) + 1 by omega, iteratedDeriv_succ, ih]
            simp
      exact congrFun (hall (m + 1)) y

private theorem exists_iteratedDeriv_bilinearDiff_rem_le
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {t₂ : ℝ} (ht₂ : deriv (deriv σ) t₂ ≠ 0)
    {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ k, ∀ {h z y : ℝ}, 0 < h → h ≤ 1 → |z| ≤ R → |y| ≤ R →
      ‖iteratedFDeriv ℝ m (fun s : ℝ ↦ bilinearDiff σ t₂ h z s - z * s) y‖ ≤ C * h := by
  obtain ⟨C₀₁₂, hC₀₁₂_nn, hC₀₁₂⟩ := bilinearDiff_rem_zero_one_two_bound hσ ht₂ hR
  have hhigh (m : ℕ) :
      ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ {h z y : ℝ}, 0 < h → h ≤ 1 → |z| ≤ R → |y| ≤ R →
        |iteratedDeriv (m + 3) (fun s : ℝ ↦ bilinearDiff σ t₂ h z s - z * s) y| ≤ Cm * h := by
    obtain ⟨Mm, hMm_nn, hMm⟩ :=
      exists_bound_iteratedDeriv_on_Icc hσ (m + 3) (t₂ - 2 * R) (t₂ + 2 * R)
    have ht₂_pos : 0 < |deriv (deriv σ) t₂| := abs_pos.mpr ht₂
    refine ⟨2 * Mm / |deriv (deriv σ) t₂|, by positivity, fun {h z y} hh0 hh1 hz hy ↦ ?_⟩
    let g1 : ℝ → ℝ := fun s ↦ σ (t₂ + h * z + h * s)
    let g2 : ℝ → ℝ := fun s ↦ σ (t₂ + h * z + (-h) * s)
    let g3 : ℝ → ℝ := fun s ↦ σ (t₂ + h * s)
    let g4 : ℝ → ℝ := fun s ↦ σ (t₂ + (-h) * s)
    have hg1 : ContDiff ℝ ∞ g1 :=
      hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hg2 : ContDiff ℝ ∞ g2 :=
      hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hg3 : ContDiff ℝ ∞ g3 :=
      hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hg4 : ContDiff ℝ ∞ g4 :=
      hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    let num : ℝ → ℝ := (g1 - g2) - g3 + g4
    have hnum_cd : ContDiff ℝ ∞ num := ((hg1.sub hg2).sub hg3).add hg4
    have hlin_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ z * s) := contDiff_const.mul contDiff_id
    have hf_eq : (fun s : ℝ ↦ bilinearDiff σ t₂ h z s - z * s) =
        fun s ↦ (2 * h ^ 2 * deriv (deriv σ) t₂)⁻¹ * num s - z * s := by
      ext s
      rw [bilinearDiff_def, div_eq_inv_mul]
      dsimp only [num, g1, g2, g3, g4, Pi.add_apply, Pi.sub_apply]
      have ha : t₂ + h * z - h * s = t₂ + h * z + (-h) * s := by ring
      have hb : t₂ - h * s = t₂ + (-h) * s := by ring
      rw [ha, hb]
    rw [hf_eq]
    have hsub_d := iteratedDeriv_sub (n := m + 3)
      (((hnum_cd.const_smul (2 * h ^ 2 * deriv (deriv σ) t₂)⁻¹).contDiffAt).of_le (by simp))
      (hlin_cd.contDiffAt.of_le (by simp)) (x := y)
    change iteratedDeriv (m + 3)
        (fun s ↦ (2 * h ^ 2 * deriv (deriv σ) t₂)⁻¹ * num s - z * s) y =
      iteratedDeriv (m + 3) (fun s ↦ (2 * h ^ 2 * deriv (deriv σ) t₂)⁻¹ * num s) y -
        iteratedDeriv (m + 3) (fun s ↦ z * s) y at hsub_d
    rw [hsub_d, iteratedDeriv_linear_eq_zero_of_three_le z (by omega) y, sub_zero,
      iteratedDeriv_const_mul_field]
    have hnum_d : iteratedDeriv (m + 3) num y =
        iteratedDeriv (m + 3) g1 y - iteratedDeriv (m + 3) g2 y -
          iteratedDeriv (m + 3) g3 y + iteratedDeriv (m + 3) g4 y := by
      have d1 := iteratedDeriv_add (n := m + 3)
        (((hg1.sub hg2).sub hg3).contDiffAt.of_le (by simp)) (hg4.contDiffAt.of_le (by simp))
        (x := y)
      have d2 := iteratedDeriv_sub (n := m + 3)
        ((hg1.sub hg2).contDiffAt.of_le (by simp)) (hg3.contDiffAt.of_le (by simp)) (x := y)
      have d3 := iteratedDeriv_sub (n := m + 3)
        (hg1.contDiffAt.of_le (by simp)) (hg2.contDiffAt.of_le (by simp)) (x := y)
      change iteratedDeriv (m + 3) (fun x ↦ g1 x - g2 x - g3 x) y =
        iteratedDeriv (m + 3) (fun x ↦ g1 x - g2 x) y - iteratedDeriv (m + 3) g3 y at d2
      change iteratedDeriv (m + 3) (fun x ↦ g1 x - g2 x) y =
        iteratedDeriv (m + 3) g1 y - iteratedDeriv (m + 3) g2 y at d3
      exact d1.trans (by rw [d2, d3])
    rw [hnum_d,
      iteratedDeriv_comp_affine hσ (t₂ + h * z) h (m + 3) y,
      iteratedDeriv_comp_affine hσ (t₂ + h * z) (-h) (m + 3) y,
      iteratedDeriv_comp_affine hσ t₂ h (m + 3) y,
      iteratedDeriv_comp_affine hσ t₂ (-h) (m + 3) y]
    have hmem_pt : ∀ u v : ℝ, |u| ≤ R → |v| ≤ 1 →
        t₂ + h * u + v * y ∈ Set.Icc (t₂ - 2 * R) (t₂ + 2 * R) := fun u v hu hv ↦ by
      have hu' : |h * u| ≤ R := by rw [abs_mul, abs_of_pos hh0]; nlinarith [abs_nonneg u]
      have hv' : |v * y| ≤ R := by rw [abs_mul]; nlinarith [abs_nonneg v, abs_nonneg y]
      rw [abs_le] at hu' hv'
      exact ⟨by linarith, by linarith⟩
    have hh_abs : |h| ≤ 1 := by rw [abs_of_pos hh0]; exact hh1
    have h0R : |(0 : ℝ)| ≤ R := by simp [hR.le]
    have hnh_abs : |-h| ≤ 1 := by simpa only [abs_neg] using hh_abs
    have hb1 := hMm _ (hmem_pt z h hz hh_abs)
    have hb2 := hMm _ (hmem_pt z (-h) hz hnh_abs)
    have hb3 := hMm _ (by simpa only [mul_zero, add_zero] using hmem_pt 0 h h0R hh_abs)
    have hb4 := hMm _ (by simpa only [mul_zero, add_zero] using hmem_pt 0 (-h) h0R hnh_abs)
    have hpow_abs : |(-h) ^ (m + 3)| = h ^ (m + 3) := by
      rw [abs_pow, abs_neg, abs_of_pos hh0]
    have hsum4 :
        |h ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + h * y) -
            (-h) ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + -h * y) -
            h ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * y) +
            (-h) ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + -h * y)| ≤
          4 * Mm * h ^ (m + 3) := by
      have t1 : |h ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + h * y)| ≤
          Mm * h ^ (m + 3) := by
        rw [abs_mul, abs_of_pos (pow_pos hh0 _), mul_comm]; exact mul_le_mul_of_nonneg_right hb1
          (pow_pos hh0 _).le
      have t2 : |(-h) ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + -h * y)| ≤
          Mm * h ^ (m + 3) := by
        rw [abs_mul, hpow_abs, mul_comm]; exact mul_le_mul_of_nonneg_right hb2 (pow_pos hh0 _).le
      have t3 : |h ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * y)| ≤ Mm * h ^ (m + 3) := by
        rw [abs_mul, abs_of_pos (pow_pos hh0 _), mul_comm]; exact mul_le_mul_of_nonneg_right hb3
          (pow_pos hh0 _).le
      have t4 : |(-h) ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + -h * y)| ≤ Mm * h ^ (m + 3) := by
        rw [abs_mul, hpow_abs, mul_comm]; exact mul_le_mul_of_nonneg_right hb4 (pow_pos hh0 _).le
      have tri1 := abs_add_le
        (h ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + h * y) -
          (-h) ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + -h * y) -
          h ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * y))
        ((-h) ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + -h * y))
      have tri2 := abs_sub
        (h ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + h * y) -
          (-h) ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + -h * y))
        (h ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * y))
      have tri3 := abs_sub
        (h ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + h * y))
        ((-h) ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + -h * y))
      linarith
    rw [abs_mul, abs_inv, abs_mul, abs_mul, abs_of_pos zero_lt_two,
      abs_of_pos (sq_pos_of_pos hh0)]
    have hpow_le : h ^ (m + 1) ≤ h := by
      simpa only [pow_one] using pow_le_pow_of_le_one hh0.le hh1 (Nat.le_add_left 1 m)
    calc
      (2 * h ^ 2 * |deriv (deriv σ) t₂|)⁻¹ *
          |h ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + h * y) -
            (-h) ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * z + -h * y) -
            h ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + h * y) +
            (-h) ^ (m + 3) * iteratedDeriv (m + 3) σ (t₂ + -h * y)|
          ≤ (2 * h ^ 2 * |deriv (deriv σ) t₂|)⁻¹ * (4 * Mm * h ^ (m + 3)) :=
            mul_le_mul_of_nonneg_left hsum4 (by positivity)
      _ = (2 * Mm / |deriv (deriv σ) t₂|) * h ^ (m + 1) := by
            have hh2_ne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh0.ne'
            have hpow_split : h ^ (m + 3) = h ^ 2 * h ^ (m + 1) := by ring
            rw [hpow_split]
            field_simp [hh2_ne, ht₂_pos.ne']
            ring
      _ ≤ (2 * Mm / |deriv (deriv σ) t₂|) * h :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
  choose Cm hCm_nn hCm using hhigh
  let Ctot : ℝ := C₀₁₂ + ∑ j ∈ Finset.range k, Cm j
  have hCtot_nn : 0 ≤ Ctot := add_nonneg hC₀₁₂_nn (Finset.sum_nonneg fun j _ ↦ hCm_nn j)
  refine ⟨Ctot, hCtot_nn, fun m hm {h z y} hh0 hh1 hz hy ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  obtain ⟨hb0, hb1, hb2⟩ := hC₀₁₂ hh0 hh1 hz hy
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, Cm j := Finset.sum_nonneg fun j _ ↦ hCm_nn j
  match m with
  | 0 =>
      rw [iteratedDeriv_zero]
      exact hb0.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum_nn) hh0.le)
  | 1 =>
      rw [iteratedDeriv_one]
      exact hb1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum_nn) hh0.le)
  | 2 =>
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hb2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum_nn) hh0.le)
  | p + 3 =>
      have hp_lt : p < k := by omega
      have hle_sum : Cm p ≤ Ctot := by
        dsimp only [Ctot]
        exact (Finset.single_le_sum (fun j _ ↦ hCm_nn j) (Finset.mem_range.mpr hp_lt)).trans
          (le_add_of_nonneg_left hC₀₁₂_nn)
      exact (hCm p hh0 hh1 hz hy).trans (mul_le_mul_of_nonneg_right hle_sum hh0.le)

/-- Smoothness (`C^∞`) of the `ℤ^d`-periodic lift `x ↦ bilinearDiff σ t₂ h z (w x) • v₀` when
`σ ∈ C^∞(ℝ)` and `w` has a `C^∞` lift to `Fin d → ℝ`. -/
theorem contDiff_bilinearDiff_smul
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (t₂ h z : ℝ)
    {d m : ℕ} {w : UnitAddTorus (Fin d) → ℝ}
    (hw : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ w (fun i ↦ (x i : UnitAddCircle)))
    (v₀ : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ ∞ fun x : Fin d → ℝ ↦
      bilinearDiff σ t₂ h z (w (fun i ↦ (x i : UnitAddCircle))) • v₀ := by
  have hg : ContDiff ℝ ∞ (fun s : ℝ ↦ bilinearDiff σ t₂ h z s) := by
    have h1 : ContDiff ℝ ∞ (fun s : ℝ ↦ σ (t₂ + h * z + h * s)) :=
      hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have h2 : ContDiff ℝ ∞ (fun s : ℝ ↦ σ (t₂ + h * z - h * s)) :=
      hσ.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
    have h3 : ContDiff ℝ ∞ (fun s : ℝ ↦ σ (t₂ + h * s)) :=
      hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have h4 : ContDiff ℝ ∞ (fun s : ℝ ↦ σ (t₂ - h * s)) :=
      hσ.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
    exact (((h1.sub h2).sub h3).add h4).div_const (2 * h ^ 2 * deriv (deriv σ) t₂)
  exact (hg.comp hw).smul contDiff_const

private theorem exists_periodic_lift_bounds {d : ℕ} {w : UnitAddTorus (Fin d) → ℝ}
    (hw : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ w (fun i ↦ (x i : UnitAddCircle))) (k : ℕ) :
    ∃ (Mw Dw : ℝ), 0 ≤ Mw ∧ 1 ≤ Dw ∧
      (∀ x : Fin d → ℝ, |w (fun i ↦ (x i : UnitAddCircle))| ≤ Mw) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ x : Fin d → ℝ,
        ‖iteratedFDeriv ℝ i (fun y : Fin d → ℝ ↦ w (fun i ↦ (y i : UnitAddCircle))) x‖ ≤
          Dw ^ i := by
  let W : (Fin d → ℝ) → ℝ := fun x ↦ w (fun i ↦ (x i : UnitAddCircle))
  have hwc : Continuous w :=
    (TauCeti.UnitAddTorus.isOpenQuotientMap_coe (d := Fin d)).isQuotientMap.continuous_iff.2
      hw.continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hwc.continuousOn
  have hper : ∀ m' : Fin d → ℤ, Function.Periodic W (fun i ↦ (m' i : ℝ)) :=
    TauCeti.UnitAddTorus.periodic_comp_coe w
  have hderiv_bdd (i : ℕ) : ∃ Di : ℝ, 0 ≤ Di ∧ ∀ x : Fin d → ℝ, ‖iteratedFDeriv ℝ i W x‖ ≤ Di := by
    obtain ⟨gi, hgic, hgi⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
      (hw.continuous_iteratedFDeriv (mod_cast le_top : (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
      (fun m' ↦ Function.Periodic.iteratedFDeriv (hper m') i)
    obtain ⟨Di, hDi⟩ := isCompact_univ.exists_bound_of_continuousOn hgic.continuousOn
    refine ⟨max Di 0, le_max_right Di 0, fun x ↦ ?_⟩
    rw [← hgi x]
    exact (hDi _ (mem_univ _)).trans (le_max_left Di 0)
  choose Di hDi_nn hDi using hderiv_bdd
  let Dw : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), Di i
  have hDw_one : 1 ≤ Dw :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hDi_nn i)
  refine ⟨max M₀ 0, Dw, le_max_right M₀ 0, hDw_one,
    fun x ↦ (Real.norm_eq_abs _ ▸ hM₀ _ (mem_univ _)).trans (le_max_left M₀ 0),
    fun i hi1 hik x ↦ ?_⟩
  have hi_le : Di i ≤ Dw := by
    dsimp only [Dw]
    exact (Finset.single_le_sum (fun j _ ↦ hDi_nn j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))).trans (le_add_of_nonneg_left zero_le_one)
  have hpow : Dw ≤ Dw ^ i := by
    simpa only [pow_one] using pow_le_pow_right₀ hDw_one hi1
  exact (hDi i x).trans (hi_le.trans hpow)

private theorem ofSmooth_smul_sub_smul_eq {d m : ℕ} (s' : ℝ)
    {a₁ a₂ : UnitAddTorus (Fin d) → ℝ} (v₀ : EuclideanSpace ℝ (Fin m))
    (hf₁ : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ a₁ (fun i ↦ (x i : UnitAddCircle)) • v₀)
    (hf₂ : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ a₂ (fun i ↦ (x i : UnitAddCircle)) • v₀)
    (z : ℝ)
    (hg : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀)
        (a₁ (fun i ↦ (x i : UnitAddCircle)) - z * a₂ (fun i ↦ (x i : UnitAddCircle)))) :
    PeriodicVectorSobolev.ofSmooth s' (fun x ↦ a₁ x • v₀) hf₁ -
        z • PeriodicVectorSobolev.ofSmooth s' (fun x ↦ a₂ x • v₀) hf₂ =
      PeriodicVectorSobolev.ofSmooth s'
        (fun x ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀) (a₁ x - z * a₂ x)) hg := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀
  apply PeriodicVectorSobolev.ext
  apply Lp.ext_iff.2
  filter_upwards [Lp.coeFn_sub (PeriodicVectorSobolev.ofSmooth s' (fun x ↦ a₁ x • v₀) hf₁).val
      (z • (PeriodicVectorSobolev.ofSmooth s' (fun x ↦ a₂ x • v₀) hf₂).val),
    PeriodicVectorSobolev.coeFn_ofSmooth s' (fun x ↦ a₁ x • v₀) hf₁,
    Lp.coeFn_smul z (PeriodicVectorSobolev.ofSmooth s' (fun x ↦ a₂ x • v₀) hf₂).val,
    PeriodicVectorSobolev.coeFn_ofSmooth s' (fun x ↦ a₂ x • v₀) hf₂,
    PeriodicVectorSobolev.coeFn_ofSmooth s' (fun x ↦ L (a₁ x - z * a₂ x)) hg]
    with x hsub h1 hsmul h2 hrhs
  rw [PeriodicVectorSobolev.val_sub, PeriodicVectorSobolev.val_smul, hsub, Pi.sub_apply, h1, hsmul,
    Pi.smul_apply, h2, hrhs]
  simp [L, sub_smul, smul_smul]

private theorem ofSmooth_smul_sub_eq {d m : ℕ} (s' : ℝ)
    {a₁ a₂ : UnitAddTorus (Fin d) → ℝ} (v₀ : EuclideanSpace ℝ (Fin m))
    (hf₁ : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ a₁ (fun i ↦ (x i : UnitAddCircle)) • v₀)
    (hf₂ : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ a₂ (fun i ↦ (x i : UnitAddCircle)) • v₀)
    (hg : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀)
        (a₁ (fun i ↦ (x i : UnitAddCircle)) - a₂ (fun i ↦ (x i : UnitAddCircle)))) :
    PeriodicVectorSobolev.ofSmooth s' (fun x ↦ a₁ x • v₀) hf₁ -
        PeriodicVectorSobolev.ofSmooth s' (fun x ↦ a₂ x • v₀) hf₂ =
      PeriodicVectorSobolev.ofSmooth s'
        (fun x ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀) (a₁ x - a₂ x)) hg := by
  let S : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀
  apply PeriodicVectorSobolev.ext
  apply Lp.ext_iff.2
  filter_upwards [Lp.coeFn_sub (PeriodicVectorSobolev.ofSmooth s' (fun x ↦ a₁ x • v₀) hf₁).val
      (PeriodicVectorSobolev.ofSmooth s' (fun x ↦ a₂ x • v₀) hf₂).val,
    PeriodicVectorSobolev.coeFn_ofSmooth s' (fun x ↦ a₁ x • v₀) hf₁,
    PeriodicVectorSobolev.coeFn_ofSmooth s' (fun x ↦ a₂ x • v₀) hf₂,
    PeriodicVectorSobolev.coeFn_ofSmooth s' (fun x ↦ S (a₁ x - a₂ x)) hg]
    with x hsub h1 h2 hrhs
  rw [PeriodicVectorSobolev.val_sub, hsub, Pi.sub_apply, h1, h2, hrhs]
  simp [S, sub_smul]

/-- **Uniform `H^{s'}` convergence for spatially constant scalar × smooth carrier wave**: for any
`σ ∈ C^∞(ℝ)` with `deriv (deriv σ) t₂ ≠ 0`, any regularity `s' : ℝ`, any smooth `ℤ^d`-periodic
wave `w : UnitAddTorus (Fin d) → ℝ`, any channel vector `v₀ : EuclideanSpace ℝ (Fin m)`, any
scalar bound `B : ℝ`, and any `ε > 0`, there exists `h₀ > 0` such that
`‖ofSmooth s' (fun x ↦ bilinearDiff σ t₂ h z (w x) • v₀) - z • ofSmooth s' (fun x ↦ w x • v₀)‖ < ε`
uniformly for all `h ∈ (0, h₀)` and `|z| ≤ B`. -/
theorem exists_sobolev_norm_bilinearDiff_sub_lt
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {t₂ : ℝ} (ht₂ : deriv (deriv σ) t₂ ≠ 0)
    {d m : ℕ} (s' : ℝ) {w : UnitAddTorus (Fin d) → ℝ}
    (hw : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ w (fun i ↦ (x i : UnitAddCircle)))
    (v₀ : EuclideanSpace ℝ (Fin m)) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀, ∀ z : ℝ, |z| ≤ B →
      ‖PeriodicVectorSobolev.ofSmooth s'
          (fun x ↦ bilinearDiff σ t₂ h z (w x) • v₀)
          (contDiff_bilinearDiff_smul hσ t₂ h z hw v₀) -
        z • PeriodicVectorSobolev.ofSmooth s'
          (fun x ↦ w x • v₀) (hw.smul contDiff_const)‖ < ε := by
  obtain ⟨k, Csob, hCsob_pos, hsob⟩ :=
    PeriodicVectorSobolev.exists_norm_ofSmooth_le d s' (EuclideanSpace ℝ (Fin m))
  obtain ⟨Mw, Dw, hMw_nn, hDw_one, hMw, hDw⟩ := exists_periodic_lift_bounds hw k
  let R : ℝ := max (max B Mw) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hB_le_R : B ≤ R := (le_max_left B Mw).trans (le_max_left _ 1)
  have hMw_le_R : Mw ≤ R := (le_max_right B Mw).trans (le_max_left _ 1)
  obtain ⟨Crem, hCrem_nn, hCrem⟩ := exists_iteratedDeriv_bilinearDiff_rem_le hσ ht₂ hR_pos k
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀
  let Ktot : ℝ := Csob * (‖L‖ * Crem + ‖L‖ * ((k.factorial : ℝ) * Crem * Dw ^ k))
  have hKtot_nn : 0 ≤ Ktot := by positivity
  let h₀ : ℝ := min 1 (ε / (Ktot + 1))
  have hh₀_pos : 0 < h₀ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine ⟨h₀, hh₀_pos, fun h hh z hz ↦ ?_⟩
  have hh0 : 0 < h := hh.1
  have hh1 : h ≤ 1 := hh.2.le.trans (min_le_left _ _)
  have hh_lt : h < ε / (Ktot + 1) := hh.2.trans_le (min_le_right _ _)
  have hzR : |z| ≤ R := hz.trans hB_le_R
  let g : ℝ → ℝ := fun s ↦ bilinearDiff σ t₂ h z s - z * s
  have hg_cd : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ (fun s : ℝ ↦ σ (t₂ + h * z + h * s)) :=
      hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have h2 : ContDiff ℝ ∞ (fun s : ℝ ↦ σ (t₂ + h * z - h * s)) :=
      hσ.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
    have h3 : ContDiff ℝ ∞ (fun s : ℝ ↦ σ (t₂ + h * s)) :=
      hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have h4 : ContDiff ℝ ∞ (fun s : ℝ ↦ σ (t₂ - h * s)) :=
      hσ.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
    exact ((((h1.sub h2).sub h3).add h4).div_const (2 * h ^ 2 * deriv (deriv σ) t₂)).sub
      (contDiff_const.mul contDiff_id)
  let W : (Fin d → ℝ) → ℝ := fun x ↦ w (fun i ↦ (x i : UnitAddCircle))
  have hgw_cd : ContDiff ℝ ∞ (g ∘ W) := hg_cd.comp hw
  have hLgw_cd : ContDiff ℝ ∞ (L ∘ (g ∘ W)) := L.contDiff.comp hgw_cd
  have hsub_eq := ofSmooth_smul_sub_smul_eq s'
    (a₁ := fun x ↦ bilinearDiff σ t₂ h z (w x)) (a₂ := w) v₀
    (contDiff_bilinearDiff_smul hσ t₂ h z hw v₀) (hw.smul contDiff_const) z hLgw_cd
  rw [hsub_eq]
  have hM₀_bound : ∀ x : Fin d → ℝ, ‖L (g (W x))‖ ≤ (‖L‖ * Crem) * h := fun x ↦ by
    have hg0 := hCrem 0 (Nat.zero_le k) hh0 hh1 hzR ((hMw x).trans hMw_le_R)
    rw [norm_iteratedFDeriv_zero] at hg0
    calc
      ‖L (g (W x))‖ ≤ ‖L‖ * ‖g (W x)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (Crem * h) := mul_le_mul_of_nonneg_left hg0 (norm_nonneg L)
      _ = (‖L‖ * Crem) * h := by ring
  have hMₖ_bound : ∀ x : Fin d → ℝ,
      ‖iteratedFDeriv ℝ k (L ∘ (g ∘ W)) x‖ ≤
        (‖L‖ * ((k.factorial : ℝ) * Crem * Dw ^ k)) * h := fun x ↦ by
    have hL_le := L.norm_iteratedFDeriv_comp_left hgw_cd.contDiffAt
      (WithTop.coe_le_coe.mpr le_top : ((k : ℕ) : ℕ∞ω) ≤ ∞) (x := x)
    have hcomp_le := norm_iteratedFDeriv_comp_le hg_cd hw
      (WithTop.coe_le_coe.mpr le_top : ((k : ℕ) : ℕ∞ω) ≤ ∞) x
      (C := Crem * h) (D := Dw)
      (fun i hi ↦ hCrem i hi hh0 hh1 hzR ((hMw x).trans hMw_le_R))
      (fun i hi1 hik ↦ hDw i hi1 hik x)
    calc
      ‖iteratedFDeriv ℝ k (L ∘ (g ∘ W)) x‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (g ∘ W) x‖ := hL_le
      _ ≤ ‖L‖ * ((k.factorial : ℝ) * (Crem * h) * Dw ^ k) :=
            mul_le_mul_of_nonneg_left hcomp_le (norm_nonneg L)
      _ = (‖L‖ * ((k.factorial : ℝ) * Crem * Dw ^ k)) * h := by ring
  have hnorm_le := hsob (fun x ↦ L (g (w x))) hLgw_cd hM₀_bound hMₖ_bound
  have hrhs_eq : Csob * ((‖L‖ * Crem) * h + (‖L‖ * ((k.factorial : ℝ) * Crem * Dw ^ k)) * h) =
      Ktot * h := by
    dsimp only [Ktot]; ring
  rw [hrhs_eq] at hnorm_le
  have hlt : h * (Ktot + 1) < ε := (lt_div_iff₀ (by linarith [hKtot_nn])).mp hh_lt
  exact hnorm_le.trans_lt (by nlinarith [hh0, hlt])

private theorem exists_iteratedFDeriv_shift_sub_le
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (z₀ Mb : ℝ) (k : ℕ) :
    ∃ Lmax : ℝ, 0 ≤ Lmax ∧ ∀ i ≤ k, ∀ {z y : ℝ}, |z - z₀| ≤ 1 → |y| ≤ Mb →
      ‖iteratedFDeriv ℝ i (fun s : ℝ ↦ σ (z + s) - σ (z₀ + s)) y‖ ≤ Lmax * |z - z₀| := by
  let R : ℝ := |z₀| + 1 + Mb
  have hlip_i (i : ℕ) :
      ∃ Li : ℝ, 0 ≤ Li ∧ ∀ {z y : ℝ}, |z - z₀| ≤ 1 → |y| ≤ Mb →
        ‖iteratedFDeriv ℝ i (fun s : ℝ ↦ σ (z + s) - σ (z₀ + s)) y‖ ≤ Li * |z - z₀| := by
    obtain ⟨Li, hLi_nn, hLi⟩ := exists_bound_iteratedDeriv_on_Icc hσ (i + 1) (-R) R
    refine ⟨Li, hLi_nn, fun {z y} hz hy ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have h1 : ContDiff ℝ ∞ (fun s : ℝ ↦ σ (z + s)) := hσ.comp (contDiff_const.add contDiff_id)
    have h2 : ContDiff ℝ ∞ (fun s : ℝ ↦ σ (z₀ + s)) := hσ.comp (contDiff_const.add contDiff_id)
    have hsub_d := iteratedDeriv_sub (n := i)
      (h1.contDiffAt.of_le (by simp)) (h2.contDiffAt.of_le (by simp)) (x := y)
    change iteratedDeriv i (fun s : ℝ ↦ σ (z + s) - σ (z₀ + s)) y =
      iteratedDeriv i (fun s : ℝ ↦ σ (z + s)) y -
        iteratedDeriv i (fun s : ℝ ↦ σ (z₀ + s)) y at hsub_d
    have ha1 : (fun s : ℝ ↦ σ (z + s)) = fun s ↦ σ (z + 1 * s) := by ext s; simp
    have ha2 : (fun s : ℝ ↦ σ (z₀ + s)) = fun s ↦ σ (z₀ + 1 * s) := by ext s; simp
    rw [hsub_d, ha1, ha2, iteratedDeriv_comp_affine hσ z 1 i y,
      iteratedDeriv_comp_affine hσ z₀ 1 i y]
    simp only [one_pow, one_mul]
    have hdi : Differentiable ℝ (iteratedDeriv i σ) :=
      hσ.differentiable_iteratedDeriv i (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top i))
    have hLi' : ∀ u ∈ Set.Icc (-R) R, |deriv (iteratedDeriv i σ) u| ≤ Li := fun u hu ↦ by
      rw [← iteratedDeriv_succ]
      exact hLi u hu
    have hz_abs : |z| ≤ |z₀| + 1 := by linarith [abs_sub_abs_le_abs_sub z z₀]
    have hzy_mem : z + y ∈ Set.Icc (-R) R := by
      have : |z + y| ≤ R := by dsimp only [R]; linarith [abs_add_le z y]
      exact abs_le.mp this
    have hz0y_mem : z₀ + y ∈ Set.Icc (-R) R := by
      have : |z₀ + y| ≤ R := by dsimp only [R]; linarith [abs_add_le z₀ y]
      exact abs_le.mp this
    have hmvt := abs_sub_le_of_deriv_le_Icc hdi hLi' hz0y_mem hzy_mem
    simpa only [show (z + y) - (z₀ + y) = z - z₀ by ring] using hmvt
  choose Li hLi_nn hLi using hlip_i
  let Lmax : ℝ := ∑ i ∈ Finset.range (k + 1), Li i
  refine ⟨Lmax, Finset.sum_nonneg fun i _ ↦ hLi_nn i, fun i hik {z y} hz hy ↦ ?_⟩
  exact (hLi i hz hy).trans <| mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ hLi_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hik)))
    (abs_nonneg _)

/-- **Global `H^{s'}` continuity of scalar translations through a smooth spatial bias**: for any
`σ ∈ C^∞(ℝ)`, regularity `s' : ℝ`, smooth `ℤ^d`-periodic bias `b : UnitAddTorus (Fin d) → ℝ`, and
channel vector `v₀ : EuclideanSpace ℝ (Fin m)`, the map
`z ↦ ofSmooth s' (fun x ↦ σ (z + b x) • v₀)` is globally continuous from `ℝ` into
`PeriodicEuclideanSobolev d s' m`. -/
theorem continuous_ofSmooth_comp_add_bias
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {d m : ℕ} (s' : ℝ)
    {b : UnitAddTorus (Fin d) → ℝ}
    (hb : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ b (fun i ↦ (x i : UnitAddCircle)))
    (v₀ : EuclideanSpace ℝ (Fin m)) :
    Continuous fun z : ℝ ↦
      PeriodicVectorSobolev.ofSmooth s'
        (fun x ↦ σ (z + b x) • v₀)
        ((hσ.comp (contDiff_const.add hb)).smul contDiff_const) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨k, Csob, hCsob_pos, hsob⟩ :=
    PeriodicVectorSobolev.exists_norm_ofSmooth_le d s' (EuclideanSpace ℝ (Fin m))
  obtain ⟨Mb, Db, _, _, hMb, hDb⟩ := exists_periodic_lift_bounds hb k
  obtain ⟨Lmax, hLmax_nn, hg_le⟩ := exists_iteratedFDeriv_shift_sub_le hσ z₀ Mb k
  let S : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀
  let Ktot : ℝ := Csob * (‖S‖ * Lmax + ‖S‖ * ((k.factorial : ℝ) * Lmax * Db ^ k))
  have hKtot_nn : 0 ≤ Ktot := by positivity
  let δ : ℝ := min 1 (ε / (Ktot + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine ⟨δ, hδ_pos, fun z hz_dist ↦ ?_⟩
  rw [Real.dist_eq] at hz_dist
  rw [dist_eq_norm]
  have hz1 : |z - z₀| ≤ 1 := hz_dist.le.trans (min_le_left _ _)
  have hz_lt : |z - z₀| < ε / (Ktot + 1) := hz_dist.trans_le (min_le_right _ _)
  let g : ℝ → ℝ := fun s ↦ σ (z + s) - σ (z₀ + s)
  have hg_cd : ContDiff ℝ ∞ g :=
    (hσ.comp (contDiff_const.add contDiff_id)).sub (hσ.comp (contDiff_const.add contDiff_id))
  let Bfn : (Fin d → ℝ) → ℝ := fun x ↦ b (fun i ↦ (x i : UnitAddCircle))
  have hgb_cd : ContDiff ℝ ∞ (g ∘ Bfn) := hg_cd.comp hb
  have hSgb_cd : ContDiff ℝ ∞ (S ∘ (g ∘ Bfn)) := S.contDiff.comp hgb_cd
  have hsub_eq := ofSmooth_smul_sub_eq s'
    (a₁ := fun x ↦ σ (z + b x)) (a₂ := fun x ↦ σ (z₀ + b x)) v₀
    ((hσ.comp (contDiff_const.add hb)).smul contDiff_const)
    ((hσ.comp (contDiff_const.add hb)).smul contDiff_const) hSgb_cd
  rw [hsub_eq]
  have hM₀ : ∀ x : Fin d → ℝ, ‖S (g (Bfn x))‖ ≤ (‖S‖ * Lmax) * |z - z₀| := fun x ↦ by
    have hg0 := hg_le 0 (Nat.zero_le k) hz1 (hMb x)
    rw [norm_iteratedFDeriv_zero] at hg0
    calc
      ‖S (g (Bfn x))‖ ≤ ‖S‖ * ‖g (Bfn x)‖ := S.le_opNorm _
      _ ≤ ‖S‖ * (Lmax * |z - z₀|) := mul_le_mul_of_nonneg_left hg0 (norm_nonneg S)
      _ = (‖S‖ * Lmax) * |z - z₀| := by ring
  have hMₖ : ∀ x : Fin d → ℝ,
      ‖iteratedFDeriv ℝ k (S ∘ (g ∘ Bfn)) x‖ ≤
        (‖S‖ * ((k.factorial : ℝ) * Lmax * Db ^ k)) * |z - z₀| := fun x ↦ by
    have hS_le := S.norm_iteratedFDeriv_comp_left hgb_cd.contDiffAt
      (WithTop.coe_le_coe.mpr le_top : ((k : ℕ) : ℕ∞ω) ≤ ∞) (x := x)
    have hcomp_le := norm_iteratedFDeriv_comp_le hg_cd hb
      (WithTop.coe_le_coe.mpr le_top : ((k : ℕ) : ℕ∞ω) ≤ ∞) x
      (C := Lmax * |z - z₀|) (D := Db)
      (fun i hik ↦ hg_le i hik hz1 (hMb x))
      (fun i hi1 hik ↦ hDb i hi1 hik x)
    calc
      ‖iteratedFDeriv ℝ k (S ∘ (g ∘ Bfn)) x‖
          ≤ ‖S‖ * ‖iteratedFDeriv ℝ k (g ∘ Bfn) x‖ := hS_le
      _ ≤ ‖S‖ * ((k.factorial : ℝ) * (Lmax * |z - z₀|) * Db ^ k) :=
            mul_le_mul_of_nonneg_left hcomp_le (norm_nonneg S)
      _ = (‖S‖ * ((k.factorial : ℝ) * Lmax * Db ^ k)) * |z - z₀| := by ring
  have hnorm_le := hsob (fun x ↦ S (g (b x))) hSgb_cd hM₀ hMₖ
  have hrhs_eq :
      Csob * ((‖S‖ * Lmax) * |z - z₀| + (‖S‖ * ((k.factorial : ℝ) * Lmax * Db ^ k)) * |z - z₀|) =
        Ktot * |z - z₀| := by
    dsimp only [Ktot]; ring
  rw [hrhs_eq] at hnorm_le
  have hlt : |z - z₀| * (Ktot + 1) < ε := (lt_div_iff₀ (by linarith [hKtot_nn])).mp hz_lt
  exact hnorm_le.trans_lt (by nlinarith [abs_nonneg (z - z₀), hlt])

end UnitAddTorus
