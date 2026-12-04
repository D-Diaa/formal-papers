/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Upper-Truncated Godement–Jacquet Zeta Integrals and Entire Holomorphicity

Measure-theoretic and complex-analytic foundations for upper-truncated and global Godement–Jacquet
zeta integrals over an arbitrary measurable space `(X, μ)` equipped with a measurable norm map
`N : X → ℝ` (Godement–Jacquet 1972, Section 13, and Bump 1997, Section 3.3).

We study the complex norm-power kernel `normPower t s = exp (s * log t)`, the integration domains
`posRegion N = {x | 0 < N x}`, `upperRegion N = {x | 1 ≤ N x}`, and
`lowerRegion N = {x | 0 < N x ∧ N x < 1}`, together with the upper-truncated zeta integral
`upperZetaIntegral` and the global zeta integral `globalZetaIntegral`. Under Schwartz-type rapid
norm decay of `K : X → ℂ` on `upperRegion N` (`HasRapidNormDecay μ N K`) and uniform boundedness
of the matrix-coefficient test function `φ : X → ℂ`, parametric complex differentiation under the
integral sign establishes that `upperZetaIntegral μ N K φ` is entire on all of `ℂ` with explicit
vertical half-space norm bounds. Finally, we instantiate `HasRapidNormDecay` unconditionally on
`(ℝ, volume)` for the Archimedean Gaussian kernel `x ↦ exp (-π x²)` with norm `N x = |x|`.

## Main declarations

- `GodementJacquet.MellinContinuation.normPower`,
  `GodementJacquet.MellinContinuation.normPower_eq_cpow`,
  `GodementJacquet.MellinContinuation.norm_normPower`,
  `GodementJacquet.MellinContinuation.hasDerivAt_normPower`,
  `GodementJacquet.MellinContinuation.normPower_inv`,
  `GodementJacquet.MellinContinuation.norm_log_mul_normPower_le_of_one_le`
- `GodementJacquet.MellinContinuation.posRegion`,
  `GodementJacquet.MellinContinuation.upperRegion`,
  `GodementJacquet.MellinContinuation.lowerRegion`,
  `GodementJacquet.MellinContinuation.halfPlane`
- `GodementJacquet.MellinContinuation.upperZetaIntegral`,
  `GodementJacquet.MellinContinuation.globalZetaIntegral`,
  `GodementJacquet.MellinContinuation.HasRapidNormDecay`
- `GodementJacquet.MellinContinuation.integrableOn_upperZetaIntegrand`,
  `GodementJacquet.MellinContinuation.integrableOn_upperZetaDerivIntegrand`,
  `GodementJacquet.MellinContinuation.hasDerivAt_upperZetaIntegral`,
  `GodementJacquet.MellinContinuation.differentiable_upperZetaIntegral`,
  `GodementJacquet.MellinContinuation.analyticOnNhd_upperZetaIntegral`,
  `GodementJacquet.MellinContinuation.norm_upperZetaIntegral_le`
- `GodementJacquet.MellinContinuation.archimedeanGaussian`,
  `GodementJacquet.MellinContinuation.hasRapidNormDecay_archimedeanGaussian`,
  `GodementJacquet.MellinContinuation.re_upperZetaIntegral_archimedeanGaussian_pos`,
  `GodementJacquet.MellinContinuation.upperZetaIntegral_archimedeanGaussian_ne_zero`
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace PaperLib.GodementJacquet.MellinContinuation

/-! ### Complex norm-power kernel and elementary calculus -/

/-- The complex norm-power kernel `t ↦ exp (s * log t)` for `t : ℝ` and `s : ℂ`, agreeing with
the principal complex power `(t : ℂ) ^ s` for `0 < t` and holomorphic in `s` on all of `ℂ`. -/
@[expose]
noncomputable def normPower (t : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log t : ℂ))

/-- Definitional unfolding of `normPower`. -/
theorem normPower_def (t : ℝ) (s : ℂ) :
    normPower t s = Complex.exp (s * (Real.log t : ℂ)) := rfl

/-- At `s = 0`, `normPower t 0 = 1` for every `t : ℝ`. -/
@[simp]
theorem normPower_zero_right (t : ℝ) : normPower t 0 = 1 := by simp [normPower]

/-- At `t = 1`, `normPower 1 s = 1` for every `s : ℂ`. -/
@[simp]
theorem normPower_one_left (s : ℂ) : normPower 1 s = 1 := by simp [normPower]

/-- `normPower t s` never vanishes. -/
theorem normPower_ne_zero (t : ℝ) (s : ℂ) : normPower t s ≠ 0 :=
  Complex.exp_ne_zero _

/-- Exponential addition law in the complex exponent `s` for `normPower`. -/
theorem normPower_add (t : ℝ) (s₁ s₂ : ℂ) :
    normPower t (s₁ + s₂) = normPower t s₁ * normPower t s₂ := by
  rw [normPower_def, normPower_def, normPower_def, add_mul, Complex.exp_add]

/-- Negating the complex exponent inverts `normPower t s`. -/
theorem normPower_neg (t : ℝ) (s : ℂ) :
    normPower t (-s) = (normPower t s)⁻¹ := by
  rw [normPower_def, normPower_def, neg_mul, Complex.exp_neg]

/-- Subtraction in the complex exponent divides `normPower` values. -/
theorem normPower_sub (t : ℝ) (s₁ s₂ : ℂ) :
    normPower t (s₁ - s₂) = normPower t s₁ / normPower t s₂ := by
  rw [sub_eq_add_neg, normPower_add, normPower_neg, div_eq_mul_inv]

/-- For `0 < t`, `normPower t s` agrees with the complex power `(t : ℂ) ^ s`. -/
theorem normPower_eq_cpow {t : ℝ} (ht : 0 < t) (s : ℂ) :
    normPower t s = (t : ℂ) ^ s := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.ofReal_log ht.le, normPower_def, mul_comm]

/-- For `0 < t`, the complex norm of `normPower t s` is the real power `t ^ s.re`. -/
theorem norm_normPower {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖normPower t s‖ = t ^ s.re := by
  rw [normPower_def, Complex.norm_exp]
  have hre : (s * (Real.log t : ℂ)).re = Real.log t * s.re := by
    simp [Complex.mul_re, mul_comm]
  rw [hre, Real.rpow_def_of_pos ht]

/-- At a real exponent `r : ℝ` and `0 < t`, `normPower t r` is `(t ^ r : ℝ)` cast to `ℂ`. -/
theorem normPower_ofReal {t : ℝ} (ht : 0 < t) (r : ℝ) :
    normPower t (r : ℂ) = ((t ^ r : ℝ) : ℂ) := by
  rw [normPower_def, Real.rpow_def_of_pos ht, Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]

/-- Complex derivative of `s ↦ normPower t s` with respect to `s`. -/
theorem hasDerivAt_normPower (t : ℝ) (s : ℂ) :
    HasDerivAt (normPower t) ((Real.log t : ℂ) * normPower t s) s := by
  have hlin : HasDerivAt (fun z : ℂ ↦ z * (Real.log t : ℂ)) (1 * (Real.log t : ℂ)) s :=
    (hasDerivAt_id s).mul_const (Real.log t : ℂ)
  have hexp : HasDerivAt (normPower t) (normPower t s * (1 * (Real.log t : ℂ))) s :=
    hlin.cexp
  rwa [one_mul, mul_comm] at hexp

/-- For every `t : ℝ`, `s ↦ normPower t s` is entire on `ℂ`. -/
theorem differentiable_normPower (t : ℝ) : Differentiable ℂ (normPower t) :=
  fun s ↦ (hasDerivAt_normPower t s).differentiableAt

/-- Inversion law `normPower t⁻¹ s = normPower t (-s)` for `0 < t`. -/
theorem normPower_inv {t : ℝ} (ht : 0 < t) (s : ℂ) :
    normPower t⁻¹ s = normPower t (-s) := by
  have hmul : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hlog : Real.log (t * t⁻¹) = Real.log 1 := congrArg Real.log hmul
  rw [Real.log_mul ht.ne' (inv_ne_zero ht.ne'), Real.log_one] at hlog
  have hinv_log : Real.log t⁻¹ = -Real.log t := eq_neg_of_add_eq_zero_right hlog
  rw [normPower_def, normPower_def, hinv_log, Complex.ofReal_neg, mul_neg, neg_mul]

/-- Monotonicity of `‖normPower t s‖` in `s.re` on the upper region `1 ≤ t`. -/
theorem norm_normPower_le_of_one_le {t : ℝ} (ht : 1 ≤ t) {s : ℂ} {B : ℝ} (hB : s.re ≤ B) :
    ‖normPower t s‖ ≤ t ^ B := by
  rw [norm_normPower (lt_of_lt_of_le zero_lt_one ht)]
  exact Real.rpow_le_rpow_of_exponent_le ht hB

/-- Local uniform domination of the `s`-derivative `log t * normPower t s` on `Metric.ball s₀ 1`
for `1 ≤ t` by the single polynomial moment `t ^ (s₀.re + 2)`. -/
theorem norm_log_mul_normPower_le_of_one_le {t : ℝ} (ht : 1 ≤ t) {s₀ s : ℂ}
    (hs : s ∈ Metric.ball s₀ 1) :
    ‖(Real.log t : ℂ) * normPower t s‖ ≤ t ^ (s₀.re + 2) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
  have hre_le : s.re ≤ s₀.re + 1 := by
    have hsub : s.re - s₀.re ≤ 1 := by
      rw [← Complex.sub_re]
      exact (Complex.re_le_norm (s - s₀)).trans hdist.le
    linarith
  have hpow_le : t ^ s.re ≤ t ^ (s₀.re + 1) := Real.rpow_le_rpow_of_exponent_le ht hre_le
  calc
    ‖(Real.log t : ℂ) * normPower t s‖
        = Real.log t * t ^ s.re := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht),
            norm_normPower ht_pos]
    _ ≤ t * t ^ (s₀.re + 1) :=
          mul_le_mul (Real.log_le_self ht_pos.le) hpow_le
            (Real.rpow_nonneg ht_pos.le s.re) ht_pos.le
    _ = t ^ (1 : ℝ) * t ^ (s₀.re + 1) := by rw [Real.rpow_one]
    _ = t ^ (s₀.re + 2) := by
          rw [← Real.rpow_add ht_pos]
          ring_nf

/-! ### Integration regions, truncated and global zeta integrals, and rapid norm decay -/

section Regions

variable {X : Type*}

/-- The positive-norm region `{x : X | 0 < N x}` carrying the global zeta integral. -/
@[expose]
def posRegion (N : X → ℝ) : Set X := {x : X | 0 < N x}

/-- The upper-truncated Godement–Jacquet region `{x : X | 1 ≤ N x}`. -/
@[expose]
def upperRegion (N : X → ℝ) : Set X := {x : X | 1 ≤ N x}

/-- The lower positive-norm region `{x : X | 0 < N x ∧ N x < 1}` complementing `upperRegion N`
inside `posRegion N`. -/
@[expose]
def lowerRegion (N : X → ℝ) : Set X := {x : X | 0 < N x ∧ N x < 1}

/-- The open right half-plane `{s : ℂ | σ < s.re}` with abscissa `σ : ℝ`. -/
@[expose]
def halfPlane (σ : ℝ) : Set ℂ := {s : ℂ | σ < s.re}

@[simp]
theorem mem_posRegion_iff {N : X → ℝ} {x : X} : x ∈ posRegion N ↔ 0 < N x := Iff.rfl

@[simp]
theorem mem_upperRegion_iff {N : X → ℝ} {x : X} : x ∈ upperRegion N ↔ 1 ≤ N x := Iff.rfl

@[simp]
theorem mem_lowerRegion_iff {N : X → ℝ} {x : X} :
    x ∈ lowerRegion N ↔ 0 < N x ∧ N x < 1 := Iff.rfl

@[simp]
theorem mem_halfPlane_iff {σ : ℝ} {s : ℂ} : s ∈ halfPlane σ ↔ σ < s.re := Iff.rfl

/-- Every point of `upperRegion N` has strictly positive norm. -/
theorem upperRegion_subset_posRegion (N : X → ℝ) :
    upperRegion N ⊆ posRegion N := by
  intro x hx
  exact mem_posRegion_iff.mpr (lt_of_lt_of_le zero_lt_one (mem_upperRegion_iff.mp hx))

/-- Every point of `lowerRegion N` has strictly positive norm. -/
theorem lowerRegion_subset_posRegion (N : X → ℝ) :
    lowerRegion N ⊆ posRegion N := by
  intro x hx
  exact mem_posRegion_iff.mpr (mem_lowerRegion_iff.mp hx).1

/-- `lowerRegion N` and `upperRegion N` are disjoint. -/
theorem disjoint_lowerRegion_upperRegion (N : X → ℝ) :
    Disjoint (lowerRegion N) (upperRegion N) := by
  rw [Set.disjoint_left]
  intro x hx_low hx_up
  exact not_le_of_gt (mem_lowerRegion_iff.mp hx_low).2 (mem_upperRegion_iff.mp hx_up)

/-- `posRegion N` decomposes as the disjoint union `lowerRegion N ∪ upperRegion N`. -/
theorem lowerRegion_union_upperRegion (N : X → ℝ) :
    lowerRegion N ∪ upperRegion N = posRegion N := by
  ext x
  simp only [Set.mem_union, mem_lowerRegion_iff, mem_upperRegion_iff, mem_posRegion_iff]
  constructor
  · rintro (hx | hx)
    · exact hx.1
    · exact lt_of_lt_of_le zero_lt_one hx
  · intro hx
    rcases lt_or_ge (N x) 1 with hlt | hge
    · exact Or.inl ⟨hx, hlt⟩
    · exact Or.inr hge

/-- `halfPlane σ` is an open subset of `ℂ`. -/
theorem isOpen_halfPlane (σ : ℝ) : IsOpen (halfPlane σ) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- `(σ : ℂ) + 1` belongs to `halfPlane σ`. -/
theorem ofReal_add_one_mem_halfPlane (σ : ℝ) : ((σ : ℂ) + 1) ∈ halfPlane σ := by
  simp [halfPlane]

/-- For `n : ℕ`, `(n : ℂ) + 1` belongs to the convergence half-plane `halfPlane (n : ℝ)`. -/
theorem natCast_add_one_mem_halfPlane (n : ℕ) : ((n : ℂ) + 1) ∈ halfPlane (n : ℝ) := by
  simp [halfPlane]

section MeasurableRegions

variable [MeasurableSpace X]

/-- `posRegion N` is measurable whenever `N` is measurable. -/
theorem measurableSet_posRegion {N : X → ℝ} (hN : Measurable N) :
    MeasurableSet (posRegion N) :=
  measurableSet_lt measurable_const hN

/-- `upperRegion N` is measurable whenever `N` is measurable. -/
theorem measurableSet_upperRegion {N : X → ℝ} (hN : Measurable N) :
    MeasurableSet (upperRegion N) :=
  measurableSet_le measurable_const hN

/-- `lowerRegion N` is measurable whenever `N` is measurable. -/
theorem measurableSet_lowerRegion {N : X → ℝ} (hN : Measurable N) :
    MeasurableSet (lowerRegion N) :=
  (measurableSet_lt measurable_const hN).inter (measurableSet_lt hN measurable_const)

end MeasurableRegions

end Regions

section UpperEntirety

variable {X : Type*} [MeasurableSpace X]

/-- The upper-truncated Godement–Jacquet zeta integral
`∫_{1 ≤ N x} K(x) φ(x) N(x)^s dμ(x)`. -/
@[expose]
noncomputable def upperZetaIntegral (μ : Measure X) (N : X → ℝ) (K φ : X → ℂ) (s : ℂ) : ℂ :=
  ∫ x in upperRegion N, K x * φ x * normPower (N x) s ∂μ

/-- Definitional unfolding of `upperZetaIntegral`. -/
theorem upperZetaIntegral_def (μ : Measure X) (N : X → ℝ) (K φ : X → ℂ) (s : ℂ) :
    upperZetaIntegral μ N K φ s =
      ∫ x in upperRegion N, K x * φ x * normPower (N x) s ∂μ := rfl

/-- The full global Godement–Jacquet zeta integral
`∫_{0 < N x} K(x) φ(x) N(x)^s dμ(x)`. -/
@[expose]
noncomputable def globalZetaIntegral (μ : Measure X) (N : X → ℝ) (K φ : X → ℂ) (s : ℂ) : ℂ :=
  ∫ x in posRegion N, K x * φ x * normPower (N x) s ∂μ

/-- Definitional unfolding of `globalZetaIntegral`. -/
theorem globalZetaIntegral_def (μ : Measure X) (N : X → ℝ) (K φ : X → ℂ) (s : ℂ) :
    globalZetaIntegral μ N K φ s =
      ∫ x in posRegion N, K x * φ x * normPower (N x) s ∂μ := rfl

/-- Domain splitting of `globalZetaIntegral` into the lower integral over `{0 < N x < 1}` plus
`upperZetaIntegral` over `{1 ≤ N x}`. -/
theorem globalZetaIntegral_eq_lower_add_upper {μ : Measure X} {N : X → ℝ} {K φ : X → ℂ} {s : ℂ}
    (hN : Measurable N)
    (h_low : IntegrableOn (fun x ↦ K x * φ x * normPower (N x) s) (lowerRegion N) μ)
    (h_up : IntegrableOn (fun x ↦ K x * φ x * normPower (N x) s) (upperRegion N) μ) :
    globalZetaIntegral μ N K φ s =
      (∫ x in lowerRegion N, K x * φ x * normPower (N x) s ∂μ) +
        upperZetaIntegral μ N K φ s := by
  rw [globalZetaIntegral_def, upperZetaIntegral_def, ← lowerRegion_union_upperRegion N]
  exact setIntegral_union (disjoint_lowerRegion_upperRegion N)
    (measurableSet_upperRegion hN) h_low h_up

/-- Pullback of `upperZetaIntegral` along a measure-preserving measurable equivalence `e : Y ≃ᵐ X`
from `(Y, ν)` to `(X, μ)`. -/
theorem upperZetaIntegral_comp_equiv {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {μ : Measure X} (e : Y ≃ᵐ X) (he : MeasurePreserving e ν μ)
    (N : X → ℝ) (K φ : X → ℂ) (s : ℂ) :
    upperZetaIntegral μ N K φ s =
      ∫ y in e ⁻¹' upperRegion N, K (e y) * φ (e y) * normPower (N (e y)) s ∂ν := by
  rw [upperZetaIntegral_def]
  exact (he.setIntegral_preimage_emb e.measurableEmbedding
    (fun x ↦ K x * φ x * normPower (N x) s) (upperRegion N)).symm

/-- Schwartz-type rapid polynomial decay of `K : X → ℂ` with respect to the norm `N : X → ℝ` on
`upperRegion N`: `N` is measurable, `K` is `μ`-a.e. strongly measurable, and every real power
moment `‖K x‖ * (N x) ^ B` is integrable on `{x | 1 ≤ N x}`. -/
@[expose]
def HasRapidNormDecay (μ : Measure X) (N : X → ℝ) (K : X → ℂ) : Prop :=
  Measurable N ∧
    AEStronglyMeasurable K μ ∧
    ∀ B : ℝ, IntegrableOn (fun x ↦ ‖K x‖ * (N x) ^ B) (upperRegion N) μ

/-- Definitional unfolding of `HasRapidNormDecay`. -/
theorem hasRapidNormDecay_def (μ : Measure X) (N : X → ℝ) (K : X → ℂ) :
    HasRapidNormDecay μ N K =
      (Measurable N ∧
        AEStronglyMeasurable K μ ∧
        ∀ B : ℝ, IntegrableOn (fun x ↦ ‖K x‖ * (N x) ^ B) (upperRegion N) μ) := rfl

@[grind =]
theorem hasRapidNormDecay_iff {μ : Measure X} {N : X → ℝ} {K : X → ℂ} :
    HasRapidNormDecay μ N K ↔
      Measurable N ∧
        AEStronglyMeasurable K μ ∧
        ∀ B : ℝ, IntegrableOn (fun x ↦ ‖K x‖ * (N x) ^ B) (upperRegion N) μ := Iff.rfl

/-- Scalar multiples preserve `HasRapidNormDecay`. -/
theorem HasRapidNormDecay.const_mul {μ : Measure X} {N : X → ℝ} {K : X → ℂ}
    (hK : HasRapidNormDecay μ N K) (c : ℂ) :
    HasRapidNormDecay μ N (fun x ↦ c * K x) := by
  refine ⟨hK.1, hK.2.1.const_mul c, fun B ↦ ?_⟩
  have hint : IntegrableOn (fun x ↦ ‖c‖ * (‖K x‖ * (N x) ^ B)) (upperRegion N) μ :=
    (hK.2.2 B).const_mul ‖c‖
  refine IntegrableOn.congr_fun hint (fun x _ ↦ ?_) (measurableSet_upperRegion hK.1)
  dsimp only
  rw [norm_mul, mul_assoc]

private lemma aestronglyMeasurable_normPower_comp {μ : Measure X} {N : X → ℝ}
    (hN : Measurable N) (s : ℂ) :
    AEStronglyMeasurable (fun x : X ↦ normPower (N x) s) μ := by
  have hlog : Measurable (fun x : X ↦ (Real.log (N x) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp hN)
  exact (Complex.continuous_exp.measurable.comp (measurable_const.mul hlog)).aestronglyMeasurable

/-- Under `HasRapidNormDecay μ N K` and uniform boundedness `∀ x, ‖φ x‖ ≤ M`, the upper-truncated
zeta integrand `x ↦ K x * φ x * normPower (N x) s` is integrable on `upperRegion N` for every
complex parameter `s : ℂ`. -/
theorem integrableOn_upperZetaIntegrand {μ : Measure X} {N : X → ℝ} {K φ : X → ℂ} {M : ℝ}
    (hK : HasRapidNormDecay μ N K) (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_bdd : ∀ x, ‖φ x‖ ≤ M) (s : ℂ) :
    IntegrableOn (fun x ↦ K x * φ x * normPower (N x) s) (upperRegion N) μ := by
  let C : ℝ := max M 0
  have hdom : Integrable (fun x ↦ C * (‖K x‖ * (N x) ^ s.re)) (μ.restrict (upperRegion N)) :=
    (hK.2.2 s.re).const_mul C
  have hmeas_prod : AEStronglyMeasurable
      (fun x ↦ K x * φ x * normPower (N x) s) (μ.restrict (upperRegion N)) :=
    ((hK.2.1.mul hφ_meas).mul (aestronglyMeasurable_normPower_comp hK.1 s)).restrict
  refine hdom.mono' hmeas_prod ?_
  filter_upwards [ae_restrict_mem (measurableSet_upperRegion hK.1)] with x hx
  have hNx_pos : 0 < N x := lt_of_lt_of_le zero_lt_one (mem_upperRegion_iff.mp hx)
  have hφC : ‖φ x‖ ≤ C := (hφ_bdd x).trans (le_max_left M 0)
  calc
    ‖K x * φ x * normPower (N x) s‖
        = ‖K x‖ * ‖φ x‖ * (N x) ^ s.re := by
          rw [norm_mul, norm_mul, norm_normPower hNx_pos]
    _ ≤ ‖K x‖ * C * (N x) ^ s.re :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hφC (norm_nonneg (K x)))
            (Real.rpow_nonneg hNx_pos.le s.re)
    _ = C * (‖K x‖ * (N x) ^ s.re) := by ring

private lemma upperZetaIntegral_deriv_core {μ : Measure X} {N : X → ℝ} {K φ : X → ℂ} {M : ℝ}
    (hK : HasRapidNormDecay μ N K) (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_bdd : ∀ x, ‖φ x‖ ≤ M) (s : ℂ) :
    IntegrableOn
      (fun x ↦ K x * φ x * (Real.log (N x) : ℂ) * normPower (N x) s) (upperRegion N) μ ∧
    HasDerivAt (upperZetaIntegral μ N K φ)
      (∫ x in upperRegion N, K x * φ x * (Real.log (N x) : ℂ) * normPower (N x) s ∂μ) s := by
  let ν : Measure X := μ.restrict (upperRegion N)
  let C : ℝ := max M 0
  let F : ℂ → X → ℂ := fun z x ↦ K x * φ x * normPower (N x) z
  let F' : ℂ → X → ℂ := fun z x ↦ K x * φ x * (Real.log (N x) : ℂ) * normPower (N x) z
  let bound : X → ℝ := fun x ↦ C * (‖K x‖ * (N x) ^ (s.re + 2))
  have hs_nhds : Metric.ball s 1 ∈ 𝓝 s := Metric.ball_mem_nhds s zero_lt_one
  have hF_meas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (F z) ν :=
    Eventually.of_forall (fun z ↦
      ((hK.2.1.mul hφ_meas).mul (aestronglyMeasurable_normPower_comp hK.1 z)).restrict)
  have hF_int : Integrable (F s) ν :=
    integrableOn_upperZetaIntegrand hK hφ_meas hφ_bdd s
  have hlog_meas : Measurable (fun x : X ↦ (Real.log (N x) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp hK.1)
  have hF'_meas : AEStronglyMeasurable (F' s) ν :=
    (((hK.2.1.mul hφ_meas).mul hlog_meas.aestronglyMeasurable).mul
      (aestronglyMeasurable_normPower_comp hK.1 s)).restrict
  have hbound_int : Integrable bound ν := (hK.2.2 (s.re + 2)).const_mul C
  have h_bound : ∀ᵐ x ∂ν, ∀ z ∈ Metric.ball s 1, ‖F' z x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem (measurableSet_upperRegion hK.1)] with x hx z hz
    have hφC : ‖φ x‖ ≤ C := (hφ_bdd x).trans (le_max_left M 0)
    have hlog_pow : ‖(Real.log (N x) : ℂ) * normPower (N x) z‖ ≤ (N x) ^ (s.re + 2) :=
      norm_log_mul_normPower_le_of_one_le (mem_upperRegion_iff.mp hx) hz
    have hF'_eq : F' z x = (K x * φ x) * ((Real.log (N x) : ℂ) * normPower (N x) z) := by
      dsimp [F']
      ring
    calc
      ‖F' z x‖
          = (‖K x‖ * ‖φ x‖) * ‖(Real.log (N x) : ℂ) * normPower (N x) z‖ := by
            rw [hF'_eq, norm_mul, norm_mul]
      _ ≤ (‖K x‖ * C) * (N x) ^ (s.re + 2) := by
            refine mul_le_mul ?_ hlog_pow (norm_nonneg _)
              (mul_nonneg (norm_nonneg (K x)) (le_max_right M 0))
            exact mul_le_mul_of_nonneg_left hφC (norm_nonneg (K x))
      _ = bound x := by
            dsimp [bound]
            ring
  have h_diff : ∀ᵐ x ∂ν, ∀ z ∈ Metric.ball s 1, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    refine Eventually.of_forall (fun x z _ ↦ ?_)
    have hd : HasDerivAt (fun w ↦ (K x * φ x) * normPower (N x) w)
        ((K x * φ x) * ((Real.log (N x) : ℂ) * normPower (N x) z)) z :=
      (hasDerivAt_normPower (N x) z).const_mul (K x * φ x)
    have hval : (K x * φ x) * ((Real.log (N x) : ℂ) * normPower (N x) z) = F' z x := by
      dsimp [F']
      ring
    rwa [hval] at hd
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hF_meas hF_int hF'_meas h_bound hbound_int h_diff

/-- Integrability of the `s`-differentiated upper-truncated zeta integrand for every `s : ℂ`. -/
theorem integrableOn_upperZetaDerivIntegrand {μ : Measure X} {N : X → ℝ} {K φ : X → ℂ} {M : ℝ}
    (hK : HasRapidNormDecay μ N K) (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_bdd : ∀ x, ‖φ x‖ ≤ M) (s : ℂ) :
    IntegrableOn
      (fun x ↦ K x * φ x * (Real.log (N x) : ℂ) * normPower (N x) s) (upperRegion N) μ :=
  (upperZetaIntegral_deriv_core hK hφ_meas hφ_bdd s).1

/-- Complex derivative of `upperZetaIntegral μ N K φ` at every `s : ℂ` via differentiation under
the integral sign. -/
theorem hasDerivAt_upperZetaIntegral {μ : Measure X} {N : X → ℝ} {K φ : X → ℂ} {M : ℝ}
    (hK : HasRapidNormDecay μ N K) (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_bdd : ∀ x, ‖φ x‖ ≤ M) (s : ℂ) :
    HasDerivAt (upperZetaIntegral μ N K φ)
      (∫ x in upperRegion N, K x * φ x * (Real.log (N x) : ℂ) * normPower (N x) s ∂μ) s :=
  (upperZetaIntegral_deriv_core hK hφ_meas hφ_bdd s).2

/-- Under `HasRapidNormDecay μ N K` and uniform boundedness of `φ`, `upperZetaIntegral μ N K φ`
is complex differentiable on all of `ℂ` (entire). -/
theorem differentiable_upperZetaIntegral {μ : Measure X} {N : X → ℝ} {K φ : X → ℂ} {M : ℝ}
    (hK : HasRapidNormDecay μ N K) (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_bdd : ∀ x, ‖φ x‖ ≤ M) :
    Differentiable ℂ (upperZetaIntegral μ N K φ) :=
  fun s ↦ (hasDerivAt_upperZetaIntegral hK hφ_meas hφ_bdd s).differentiableAt

/-- Under `HasRapidNormDecay μ N K` and uniform boundedness of `φ`, `upperZetaIntegral μ N K φ`
is complex analytic on every open neighborhood (`AnalyticOnNhd ℂ _ Set.univ`). -/
theorem analyticOnNhd_upperZetaIntegral {μ : Measure X} {N : X → ℝ} {K φ : X → ℂ} {M : ℝ}
    (hK : HasRapidNormDecay μ N K) (hφ_meas : AEStronglyMeasurable φ μ)
    (hφ_bdd : ∀ x, ‖φ x‖ ≤ M) :
    AnalyticOnNhd ℂ (upperZetaIntegral μ N K φ) Set.univ :=
  fun s _ ↦ (differentiable_upperZetaIntegral hK hφ_meas hφ_bdd).analyticAt s

/-- Uniform vertical half-space / vertical-strip norm bound for `upperZetaIntegral μ N K φ s`:
whenever `s.re ≤ B` and `∀ x, ‖φ x‖ ≤ M` (with `0 ≤ M`),
`‖upperZetaIntegral μ N K φ s‖ ≤ M * ∫_{upperRegion N} ‖K x‖ * (N x) ^ B dμ`. -/
theorem norm_upperZetaIntegral_le {μ : Measure X} {N : X → ℝ} {K φ : X → ℂ} {M B : ℝ}
    (hK : HasRapidNormDecay μ N K) (hM : 0 ≤ M)
    (hφ_bdd : ∀ x, ‖φ x‖ ≤ M) {s : ℂ} (hs : s.re ≤ B) :
    ‖upperZetaIntegral μ N K φ s‖ ≤ M * ∫ x in upperRegion N, ‖K x‖ * (N x) ^ B ∂μ := by
  have hdom : IntegrableOn (fun x ↦ M * (‖K x‖ * (N x) ^ B)) (upperRegion N) μ :=
    (hK.2.2 B).const_mul M
  have hnorm_le : ∀ᵐ x ∂μ.restrict (upperRegion N),
      ‖K x * φ x * normPower (N x) s‖ ≤ M * (‖K x‖ * (N x) ^ B) := by
    filter_upwards [ae_restrict_mem (measurableSet_upperRegion hK.1)] with x hx
    have hpow : ‖normPower (N x) s‖ ≤ (N x) ^ B :=
      norm_normPower_le_of_one_le (mem_upperRegion_iff.mp hx) hs
    calc
      ‖K x * φ x * normPower (N x) s‖
          = (‖K x‖ * ‖φ x‖) * ‖normPower (N x) s‖ := by rw [norm_mul, norm_mul]
      _ ≤ (‖K x‖ * M) * (N x) ^ B := by
            refine mul_le_mul ?_ hpow (norm_nonneg _) (mul_nonneg (norm_nonneg (K x)) hM)
            exact mul_le_mul_of_nonneg_left (hφ_bdd x) (norm_nonneg (K x))
      _ = M * (‖K x‖ * (N x) ^ B) := by ring
  have hint_le :
      ‖∫ x in upperRegion N, K x * φ x * normPower (N x) s ∂μ‖ ≤
        ∫ x in upperRegion N, M * (‖K x‖ * (N x) ^ B) ∂μ :=
    norm_integral_le_of_norm_le hdom hnorm_le
  rwa [integral_const_mul] at hint_le

end UpperEntirety

/-! ### Concrete Archimedean Gaussian witness on `(ℝ, volume)` -/

section ArchimedeanGaussian

private lemma setIntegral_pos_of_Icc_lower_bound {f : ℝ → ℝ} {S : Set ℝ} {a b c : ℝ}
    (hab : a < b) (hc : 0 < c) (hsub : Set.Icc a b ⊆ S)
    (hf_int : IntegrableOn f S MeasureTheory.volume)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hf_low : ∀ x ∈ Set.Icc a b, c ≤ f x) :
    0 < ∫ x in S, f x := by
  have h_ae_nonneg : (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume.restrict S] f :=
    Eventually.of_forall hf_nonneg
  have hmono_set : (∫ x in Set.Icc a b, f x) ≤ ∫ x in S, f x :=
    setIntegral_mono_set hf_int h_ae_nonneg (Eventually.of_forall hsub)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc a b) MeasureTheory.volume := by
    rw [integrableOn_const_iff]
    right
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hmono_pt : (∫ _ in Set.Icc a b, c) ≤ ∫ x in Set.Icc a b, f x :=
    setIntegral_mono_on hconst_int (hf_int.mono_set hsub) measurableSet_Icc hf_low
  have hval : (∫ _ in Set.Icc a b, c) = (b - a) * c := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
  have hpos_val : 0 < (b - a) * c := mul_pos (sub_pos.mpr hab) hc
  linarith

/-- The standard Archimedean Gaussian kernel `x ↦ exp (-π x²)` on `ℝ`. -/
@[expose]
noncomputable def archimedeanGaussian (x : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)

/-- Definitional unfolding of `archimedeanGaussian`. -/
theorem archimedeanGaussian_def (x : ℝ) :
    archimedeanGaussian x = Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := rfl

/-- `archimedeanGaussian` is an even function on `ℝ`. -/
@[simp]
theorem archimedeanGaussian_neg (x : ℝ) :
    archimedeanGaussian (-x) = archimedeanGaussian x := by simp [archimedeanGaussian]

/-- Real-exponential form of `archimedeanGaussian x`. -/
theorem archimedeanGaussian_eq_ofReal_exp (x : ℝ) :
    archimedeanGaussian x = ((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) := by
  rw [archimedeanGaussian_def, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Exact complex norm of `archimedeanGaussian x`. -/
@[simp]
theorem norm_archimedeanGaussian (x : ℝ) :
    ‖archimedeanGaussian x‖ = Real.exp (-Real.pi * x ^ 2) := by
  rw [archimedeanGaussian_eq_ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- `archimedeanGaussian` is continuous on `ℝ`. -/
theorem continuous_archimedeanGaussian : Continuous archimedeanGaussian :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))

private lemma upperRegion_abs_eq_union :
    upperRegion (abs : ℝ → ℝ) = Set.Iic (-1 : ℝ) ∪ Set.Ici (1 : ℝ) := by
  ext x
  simp only [mem_upperRegion_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
  constructor
  · rintro (hx | hx)
    · exact Or.inr hx
    · exact Or.inl (by linarith)
  · rintro (hx | hx)
    · exact Or.inr (by linarith)
    · exact Or.inl hx

/-- Unconditional proof under standard Lean axioms that the Archimedean Gaussian kernel
`x ↦ exp (-π x²)` satisfies `HasRapidNormDecay` on `(ℝ, volume)` with norm `N x = |x|`. -/
theorem hasRapidNormDecay_archimedeanGaussian :
    HasRapidNormDecay (MeasureTheory.volume : Measure ℝ) abs archimedeanGaussian := by
  refine ⟨continuous_abs.measurable,
    continuous_archimedeanGaussian.aestronglyMeasurable, fun B ↦ ?_⟩
  let m : ℝ := max B 0
  have hm_gt : -1 < m := lt_of_lt_of_le (by norm_num) (le_max_right B 0)
  have hint_Ici_dom : IntegrableOn
      (fun x : ℝ ↦ x ^ m * Real.exp (-Real.pi * x ^ 2)) (Set.Ici 1) MeasureTheory.volume :=
    (integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos hm_gt).mono_set
      (fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx)
  have hmeas_fun : Measurable (fun x : ℝ ↦ ‖archimedeanGaussian x‖ * |x| ^ B) :=
    continuous_archimedeanGaussian.norm.measurable.mul (continuous_abs.measurable.pow_const B)
  have hint_Ici : IntegrableOn
      (fun x : ℝ ↦ ‖archimedeanGaussian x‖ * |x| ^ B) (Set.Ici 1) MeasureTheory.volume := by
    refine hint_Ici_dom.mono' hmeas_fun.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hnonneg : 0 ≤ ‖archimedeanGaussian x‖ * |x| ^ B :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg x) B)
    rw [Real.norm_of_nonneg hnonneg, norm_archimedeanGaussian, abs_of_pos hx_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hx (le_max_left B 0)) (Real.exp_pos _).le
  have hint_Iic : IntegrableOn
      (fun x : ℝ ↦ ‖archimedeanGaussian x‖ * |x| ^ B) (Set.Iic (-1)) MeasureTheory.volume := by
    have hmp : MeasurePreserving (Homeomorph.neg ℝ) MeasureTheory.volume MeasureTheory.volume :=
      Measure.measurePreserving_neg MeasureTheory.volume
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (-1 : ℝ) := by
      ext x
      simp [Homeomorph.neg, le_neg]
    have hcomp : IntegrableOn
        (fun x : ℝ ↦ ‖archimedeanGaussian (-x)‖ * |-x| ^ B)
        (Set.Iic (-1)) MeasureTheory.volume := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hint_Ici
    refine IntegrableOn.congr_fun hcomp (fun x _ ↦ ?_) measurableSet_Iic
    rw [archimedeanGaussian_neg, abs_neg]
  rw [upperRegion_abs_eq_union]
  exact hint_Iic.union hint_Ici

/-- For any non-negative real argument `0 ≤ r`, the real part of
`upperZetaIntegral volume abs archimedeanGaussian 1 (r : ℂ)` is strictly positive. -/
theorem re_upperZetaIntegral_archimedeanGaussian_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < (upperZetaIntegral MeasureTheory.volume abs
      archimedeanGaussian (fun _ ↦ 1) (r : ℂ)).re := by
  have h_int : IntegrableOn
      (fun x : ℝ ↦ archimedeanGaussian x * (1 : ℂ) * normPower |x| (r : ℂ))
      (upperRegion abs) MeasureTheory.volume :=
    integrableOn_upperZetaIntegrand (M := 1) hasRapidNormDecay_archimedeanGaussian
      aestronglyMeasurable_const (fun _ ↦ by norm_num) (r : ℂ)
  have h_re_int :
      (upperZetaIntegral MeasureTheory.volume abs archimedeanGaussian (fun _ ↦ 1) (r : ℂ)).re =
        ∫ x in upperRegion abs, Real.exp (-Real.pi * x ^ 2) * |x| ^ r := by
    rw [upperZetaIntegral_def, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h_int]
    refine setIntegral_congr_fun
      (measurableSet_upperRegion continuous_abs.measurable) (fun x hx ↦ ?_)
    have hx_pos : 0 < |x| := lt_of_lt_of_le zero_lt_one (mem_upperRegion_iff.mp hx)
    change (archimedeanGaussian x * 1 * normPower |x| (r : ℂ)).re =
      Real.exp (-Real.pi * x ^ 2) * |x| ^ r
    rw [archimedeanGaussian_eq_ofReal_exp, normPower_ofReal hx_pos, mul_one, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  rw [h_re_int]
  have hreal_int : IntegrableOn
      (fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) * |x| ^ r) (upperRegion abs) MeasureTheory.volume :=
    IntegrableOn.congr_fun (hasRapidNormDecay_archimedeanGaussian.2.2 r)
      (fun x _ ↦ by simp) (measurableSet_upperRegion continuous_abs.measurable)
  refine setIntegral_pos_of_Icc_lower_bound (a := 1) (b := 2) (c := Real.exp (-Real.pi * 4))
    (by norm_num) (Real.exp_pos _)
    (fun x hx ↦ mem_upperRegion_iff.mpr (le_trans hx.1 (le_abs_self x)))
    hreal_int
    (fun x ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg x) r))
    (fun x hx ↦ ?_)
  have hrpow_ge1 : 1 ≤ |x| ^ r := Real.one_le_rpow (le_trans hx.1 (le_abs_self x)) hr
  have hexp_ge : Real.exp (-Real.pi * 4) ≤ Real.exp (-Real.pi * x ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq_le : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    nlinarith [Real.pi_pos, hsq_le]
  calc
    Real.exp (-Real.pi * 4) = Real.exp (-Real.pi * 4) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-Real.pi * x ^ 2) * |x| ^ r :=
      mul_le_mul hexp_ge hrpow_ge1 zero_le_one (Real.exp_pos _).le

/-- Entirety and non-vanishing at `s = 0` of the upper-truncated Archimedean Gaussian zeta
integral. -/
theorem upperZetaIntegral_archimedeanGaussian_ne_zero :
    Differentiable ℂ
      (upperZetaIntegral MeasureTheory.volume abs archimedeanGaussian (fun _ ↦ 1)) ∧
    upperZetaIntegral MeasureTheory.volume abs archimedeanGaussian (fun _ ↦ 1) 0 ≠ 0 := by
  refine ⟨differentiable_upperZetaIntegral (M := 1) hasRapidNormDecay_archimedeanGaussian
    aestronglyMeasurable_const (fun _ ↦ by norm_num), ?_⟩
  intro hzero
  have hre0 :
      (upperZetaIntegral MeasureTheory.volume abs archimedeanGaussian (fun _ ↦ 1) 0).re = 0 := by
    rw [hzero, Complex.zero_re]
  have hpos := re_upperZetaIntegral_archimedeanGaussian_pos (r := 0) le_rfl
  simp only [Complex.ofReal_zero] at hpos
  linarith

end ArchimedeanGaussian

end PaperLib.GodementJacquet.MellinContinuation

end
