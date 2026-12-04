module

public import PaperLib.Analysis.Sobolev.DampedRiemannLiouville
public import Mathlib.Analysis.Distribution.Sobolev

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Causal Bessel Multipliers and Half-Line Support Preservation

This module develops the one-dimensional causal shifted power multiplier
`(1 + 2π i ξ) ^ r` on `ℝ`, its quotient against the Bessel weight `(1 + ξ ^ 2) ^ (s / 2)`,
Mihlin–Hörmander `Lᵖ` boundedness, damped Riemann–Liouville representation for negative orders,
and half-line support preservation on `(-∞, 0)`.

1. **Causal shifted power symbol (`MeasureTheory.causalShiftSymbol`)**:
   the symbol `ξ ↦ (1 + 2π i ξ) ^ r` on `ℝ`, its algebraic properties (`causalShiftSymbol_zero`,
   `causalShiftSymbol_add`, `causalShiftSymbol_mul_neg`), norm evaluations and bracket bounds
   (`norm_one_add_two_pi_I_mul`, `norm_causalShiftSymbol_eq`, `norm_causalShiftSymbol_le`),
   smoothness (`hasDerivAt_causalShiftSymbol`, `contDiff_causalShiftSymbol`), and temperate growth
   (`hasTemperateGrowth_causalShiftSymbol`).
2. **Causal–Bessel quotient and Mihlin–Hörmander bounds (`MeasureTheory.causalBesselQuotient`)**:
   the quotient symbol `ξ ↦ (1 + 2π i ξ) ^ r * (1 + ξ ^ 2) ^ (s / 2)` satisfies the
   one-dimensional Mihlin condition of order `1` whenever `r + s ≤ 0`
   (`mihlin_causalBesselQuotient`). Consequently,
   `fourierMultiplierCLM X (causalBesselQuotient r s)` maps `Lᵖ(ℝ, X)` into `Lᵖ(ℝ, X)` for
   `1 < p < ∞` (`TemperedDistribution.exists_lp_eq_fourierMultiplierCLM_causalBesselQuotient`), and
   `fourierMultiplierCLM X (causalShiftSymbol γ)` maps any `W ∈ Lᵖ(ℝ, X)` satisfying
   `MemSobolev γ p (W : 𝓢'(ℝ, X))` into `Lᵖ(ℝ, X)`
   (`TemperedDistribution.exists_lp_eq_fourierMultiplierCLM_causalShiftSymbol_of_memSobolev`).
3. **Damped Riemann–Liouville representation and half-line causal support preservation**:
   for `α > 0`, `𝓕 (dampedRLKernel α) = causalShiftSymbol (-α)`
   (`MeasureTheory.fourier_dampedRLKernel_eq_causalShiftSymbol`), so
   `fourierMultiplierCLM X (causalShiftSymbol (-α))` maps `Lᵖ(ℝ, X)` into `Lᵖ(ℝ, X)` via
   convolution with `dampedRLKernel α`
   (`TemperedDistribution.exists_lp_eq_fourierMultiplierCLM_causalShiftSymbol_neg`), yielding
   `MemSobolev γ p` regularity for `W = T_{-γ} H` when `1 < p < ∞`
   (`TemperedDistribution.memSobolev_of_fourierMultiplierCLM_causalShiftSymbol_neg`).
   Combining negative-order convolution with the integer shift factorisation
   `T_1 U = U + ∂_1 U` proves half-line support preservation on `(-∞, 0)` for all `r : ℝ`
   and `1 ≤ p ≤ ∞`
   (`TemperedDistribution.ae_eq_zero_Iio_of_fourierMultiplierCLM_causalShiftSymbol`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MeasureTheory.causalShiftSymbol`, `PaperLib.MeasureTheory.causalShiftSymbol_def`,
  `PaperLib.MeasureTheory.causalShiftSymbol_apply`
* `PaperLib.MeasureTheory.causalBesselQuotient`,
  `PaperLib.MeasureTheory.causalBesselQuotient_def`,
  `PaperLib.MeasureTheory.causalBesselQuotient_apply`

## Main results

* `PaperLib.MeasureTheory.causalShiftSymbol_zero`, `PaperLib.MeasureTheory.causalShiftSymbol_add`,
  `PaperLib.MeasureTheory.causalShiftSymbol_mul_neg`
* `PaperLib.MeasureTheory.norm_one_add_two_pi_I_mul`,
  `PaperLib.MeasureTheory.norm_causalShiftSymbol_eq`,
  `PaperLib.MeasureTheory.norm_causalShiftSymbol_le`
* `PaperLib.MeasureTheory.hasDerivAt_causalShiftSymbol`,
  `PaperLib.MeasureTheory.contDiff_causalShiftSymbol`,
  `PaperLib.MeasureTheory.hasTemperateGrowth_causalShiftSymbol`
* `PaperLib.MeasureTheory.causalBesselQuotient_hasTemperateGrowth`,
  `PaperLib.MeasureTheory.mihlin_causalBesselQuotient`
* `PaperLib.TemperedDistribution.exists_lp_eq_fourierMultiplierCLM_causalBesselQuotient`,
  `PaperLib.TemperedDistribution.exists_lp_eq_fourierMultiplierCLM_causalShiftSymbol_of_memSobolev`
* `PaperLib.MeasureTheory.fourier_dampedRLKernel_eq_causalShiftSymbol`
* `PaperLib.TemperedDistribution.exists_lp_eq_fourierMultiplierCLM_causalShiftSymbol_neg`,
  `PaperLib.TemperedDistribution.memSobolev_of_fourierMultiplierCLM_causalShiftSymbol_neg`,
  `PaperLib.TemperedDistribution.ae_eq_zero_Iio_of_fourierMultiplierCLM_causalShiftSymbol`

## References

* R. Zacher, *Maximal regularity of type $L_p$ for abstract parabolic Volterra equations*,
  J. Evol. Equ. 5 (2005), no. 1, 79–103, Section 2.
* J. Prüss, *Evolutionary Integral Equations and Applications*, Monographs in Mathematics,
  vol. 87, Birkhäuser, Basel, 1993, Chapter I.
-/

public noncomputable section

open MeasureTheory TemperedDistribution Real Set Filter
open scoped ContDiff Topology FourierTransform SchwartzMap ENNReal NNReal Convolution LineDeriv

namespace PaperLib

namespace MeasureTheory

section CausalShiftSymbol

/-- The one-dimensional causal shifted power symbol `ξ ↦ (1 + 2π i ξ) ^ r` on `ℝ`. -/
def causalShiftSymbol (r ξ : ℝ) : ℂ :=
  (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (r : ℂ)

/-- Function-level unfolding of `causalShiftSymbol`. -/
theorem causalShiftSymbol_def (r : ℝ) :
    causalShiftSymbol r =
      fun ξ : ℝ ↦ (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (r : ℂ) := by
  rfl

/-- Pointwise evaluation of `causalShiftSymbol`. -/
theorem causalShiftSymbol_apply (r ξ : ℝ) :
    causalShiftSymbol r ξ = (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (r : ℂ) := by
  rfl

private lemma causalShiftBase_re (ξ : ℝ) :
    (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)).re = 1 := by
  simp [Complex.mul_re]

private lemma causalShiftBase_im (ξ : ℝ) :
    (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)).im = 2 * Real.pi * ξ := by
  simp [Complex.mul_im]

private lemma causalShiftBase_mem_slitPlane (ξ : ℝ) :
    (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (.inl (by rw [causalShiftBase_re]; exact one_pos))

private lemma causalShiftBase_ne_zero (ξ : ℝ) :
    (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ≠ 0 :=
  Complex.slitPlane_ne_zero (causalShiftBase_mem_slitPlane ξ)

/-- At order `0`, the causal shifted power symbol is identically `1`. -/
theorem causalShiftSymbol_zero (ξ : ℝ) : causalShiftSymbol 0 ξ = 1 := by
  simp [causalShiftSymbol_apply]

/-- Exponent additivity for `causalShiftSymbol`. -/
theorem causalShiftSymbol_add (r₁ r₂ ξ : ℝ) :
    causalShiftSymbol (r₁ + r₂) ξ = causalShiftSymbol r₁ ξ * causalShiftSymbol r₂ ξ := by
  simp only [causalShiftSymbol_apply, Complex.ofReal_add]
  exact Complex.cpow_add _ _ (causalShiftBase_ne_zero ξ)

/-- Multiplying `causalShiftSymbol r ξ` by `causalShiftSymbol (-r) ξ` equals `1`. -/
theorem causalShiftSymbol_mul_neg (r ξ : ℝ) :
    causalShiftSymbol r ξ * causalShiftSymbol (-r) ξ = 1 := by
  rw [← causalShiftSymbol_add, add_neg_cancel, causalShiftSymbol_zero]

/-- Explicit norm of the causal frequency affine base `1 + 2π i ξ`. -/
theorem norm_one_add_two_pi_I_mul (ξ : ℝ) :
    ‖1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ = Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, causalShiftBase_re, causalShiftBase_im]
  ring_nf

/-- Explicit norm of `causalShiftSymbol r ξ` in terms of `1 + (2π ξ)^2`. -/
theorem norm_causalShiftSymbol_eq (r ξ : ℝ) :
    ‖causalShiftSymbol r ξ‖ = (1 + (2 * Real.pi * ξ) ^ 2) ^ (r / 2) := by
  rw [causalShiftSymbol_apply, Complex.norm_cpow_real, norm_one_add_two_pi_I_mul,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- Comparison bound between `‖causalShiftSymbol r ξ‖` and `(1 + ξ ^ 2) ^ (r / 2)`. -/
theorem norm_causalShiftSymbol_le (r ξ : ℝ) :
    ‖causalShiftSymbol r ξ‖ ≤ max 1 ((2 * Real.pi) ^ r) * (1 + ξ ^ 2) ^ (r / 2) := by
  rw [norm_causalShiftSymbol_eq]
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hpi2 : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith
  have hlo : 1 + ξ ^ 2 ≤ 1 + (2 * Real.pi * ξ) ^ 2 := by
    have hsq : ξ ^ 2 ≤ (2 * Real.pi) ^ 2 * ξ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg ξ) hpi2
    linarith [show (2 * Real.pi * ξ) ^ 2 = (2 * Real.pi) ^ 2 * ξ ^ 2 by ring]
  have hhi : 1 + (2 * Real.pi * ξ) ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + ξ ^ 2) := by
    nlinarith [show (2 * Real.pi * ξ) ^ 2 = (2 * Real.pi) ^ 2 * ξ ^ 2 by ring]
  rcases le_total 0 r with hr | hr
  · calc (1 + (2 * Real.pi * ξ) ^ 2) ^ (r / 2)
        ≤ ((2 * Real.pi) ^ 2 * (1 + ξ ^ 2)) ^ (r / 2) :=
          Real.rpow_le_rpow (by positivity) hhi (by positivity)
      _ = ((2 * Real.pi) ^ 2) ^ (r / 2) * (1 + ξ ^ 2) ^ (r / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 * Real.pi) ^ r * (1 + ξ ^ 2) ^ (r / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 2
          push_cast
          ring
      _ ≤ max 1 ((2 * Real.pi) ^ r) * (1 + ξ ^ 2) ^ (r / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · calc (1 + (2 * Real.pi * ξ) ^ 2) ^ (r / 2)
        ≤ (1 + ξ ^ 2) ^ (r / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
      _ = 1 * (1 + ξ ^ 2) ^ (r / 2) := (one_mul _).symm
      _ ≤ max 1 ((2 * Real.pi) ^ r) * (1 + ξ ^ 2) ^ (r / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Derivative of `causalShiftSymbol r` at any `ξ : ℝ`. -/
theorem hasDerivAt_causalShiftSymbol (r ξ : ℝ) :
    HasDerivAt (causalShiftSymbol r)
      ((r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * causalShiftSymbol (r - 1) ξ) ξ := by
  have hbase : HasDerivAt
      (fun t : ℝ ↦ 1 + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I) ξ := by
    have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ξ := (hasDerivAt_id ξ).ofReal_comp
    simpa using (hid.const_mul (2 * (Real.pi : ℂ) * Complex.I)).const_add 1
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ (r : ℂ))
      ((r : ℂ) * (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ ((r : ℂ) - 1))
      (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) :=
    (Complex.hasStrictDerivAt_cpow_const (causalShiftBase_mem_slitPlane ξ)).hasDerivAt
  have hcomp := hpow.scomp ξ hbase
  rw [causalShiftSymbol_def]
  refine hcomp.congr_deriv ?_
  rw [smul_eq_mul, causalShiftSymbol_apply, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- `causalShiftSymbol r` is smooth (`ContDiff ℝ ⊤`) for every `r : ℝ`. -/
theorem contDiff_causalShiftSymbol (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞ω) (causalShiftSymbol r) := by
  rw [causalShiftSymbol_def, contDiff_iff_contDiffAt]
  intro ξ
  have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (r : ℂ))
      (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) :=
    analyticAt_id.cpow analyticAt_const (causalShiftBase_mem_slitPlane ξ)
  have hpow_cd : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun z : ℂ ↦ z ^ (r : ℂ))
      (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) :=
    (hpow_an.contDiffAt.of_le le_top).restrict_scalars ℝ
  have hbase_cd : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun t : ℝ ↦ 1 + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  exact hpow_cd.comp ξ hbase_cd.contDiffAt

private lemma iteratedDeriv_causalShiftSymbol (n : ℕ) (r : ℝ) :
    ∃ c : ℂ, ∀ ξ : ℝ,
      iteratedDeriv n (causalShiftSymbol r) ξ = c * causalShiftSymbol (r - n) ξ := by
  induction n generalizing r with
  | zero =>
    refine ⟨1, fun ξ ↦ ?_⟩
    simp
  | succ n ih =>
    have hderiv : deriv (causalShiftSymbol r) = fun ξ : ℝ ↦
        ((r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * causalShiftSymbol (r - 1) ξ := by
      ext ξ
      exact (hasDerivAt_causalShiftSymbol r ξ).deriv
    obtain ⟨c, hc⟩ := ih (r - 1)
    refine ⟨(r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * c, fun ξ ↦ ?_⟩
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, hc ξ]
    rw [Nat.cast_succ, show r - 1 - (n : ℝ) = r - ((n : ℝ) + 1) by ring]
    ring

/-- The causal shifted power symbol `causalShiftSymbol r` has temperate growth on `ℝ` for every
`r : ℝ`. -/
@[fun_prop]
theorem hasTemperateGrowth_causalShiftSymbol (r : ℝ) :
    (causalShiftSymbol r).HasTemperateGrowth := by
  refine Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow
    (m := r) ((contDiff_causalShiftSymbol r).of_le le_top) fun k ↦ ?_
  obtain ⟨c, hc⟩ := iteratedDeriv_causalShiftSymbol k r
  refine ⟨‖c‖ * max 1 ((2 * Real.pi) ^ (r - k)), fun ξ ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hc ξ, norm_mul]
  calc ‖c‖ * ‖causalShiftSymbol (r - k) ξ‖
      ≤ ‖c‖ * (max 1 ((2 * Real.pi) ^ (r - k)) * (1 + ξ ^ 2) ^ ((r - k) / 2)) :=
        mul_le_mul_of_nonneg_left (norm_causalShiftSymbol_le (r - k) ξ) (norm_nonneg c)
    _ = ‖c‖ * max 1 ((2 * Real.pi) ^ (r - k)) * (1 + ‖ξ‖ ^ 2) ^ ((r - k) / 2) := by
        rw [Real.norm_eq_abs, sq_abs, mul_assoc]

end CausalShiftSymbol

section CausalBesselQuotient

/-- The causal–Bessel quotient symbol `ξ ↦ (1 + 2π i ξ) ^ r * (1 + ξ ^ 2) ^ (s / 2)` on `ℝ`. -/
def causalBesselQuotient (r s ξ : ℝ) : ℂ :=
  causalShiftSymbol r ξ * (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ)

/-- Function-level unfolding of `causalBesselQuotient`. -/
theorem causalBesselQuotient_def (r s : ℝ) :
    causalBesselQuotient r s =
      fun ξ : ℝ ↦ causalShiftSymbol r ξ * (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `causalBesselQuotient`. -/
theorem causalBesselQuotient_apply (r s ξ : ℝ) :
    causalBesselQuotient r s ξ = causalShiftSymbol r ξ * (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) := by
  rfl

/-- The causal–Bessel quotient symbol `causalBesselQuotient r s` has temperate growth on `ℝ`. -/
@[fun_prop]
theorem causalBesselQuotient_hasTemperateGrowth (r s : ℝ) :
    (causalBesselQuotient r s).HasTemperateGrowth := by
  have heq : causalBesselQuotient r s = fun ξ : ℝ ↦
      causalShiftSymbol r ξ * Complex.ofRealCLM ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) := by
    ext ξ
    simp [causalBesselQuotient_apply, Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact (hasTemperateGrowth_causalShiftSymbol r).mul
    (Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (s / 2)))

private lemma hasDerivAt_causalBesselQuotient (r s ξ : ℝ) :
    HasDerivAt (causalBesselQuotient r s)
      (((r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * causalShiftSymbol (r - 1) ξ) *
          (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) +
        causalShiftSymbol r ξ *
          (((s * ξ * (1 + ξ ^ 2) ^ (s / 2 - 1) : ℝ) : ℂ))) ξ := by
  have hbessel_r : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ (s / 2))
      (s * ξ * (1 + ξ ^ 2) ^ (s / 2 - 1)) ξ := by
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * ξ) ξ := by
      simpa using ((hasDerivAt_pow 2 ξ).const_add 1)
    have hpow := hinner.rpow_const (p := s / 2) (Or.inl (by positivity))
    refine hpow.congr_deriv ?_
    ring
  have hbessel_c : HasDerivAt (fun x : ℝ ↦ (((1 + x ^ 2) ^ (s / 2) : ℝ) : ℂ))
      (((s * ξ * (1 + ξ ^ 2) ^ (s / 2 - 1) : ℝ) : ℂ)) ξ := hbessel_r.ofReal_comp
  rw [causalBesselQuotient_def]
  exact (hasDerivAt_causalShiftSymbol r ξ).mul hbessel_c

/-- **1D Mihlin–Hörmander estimate for the causal–Bessel quotient.** Whenever `r + s ≤ 0`,
`causalBesselQuotient r s` satisfies `‖D^k (causalBesselQuotient r s) ξ‖ ≤ A / ‖ξ‖ ^ k`
for `k ≤ 1` and all `ξ ≠ 0`. -/
theorem mihlin_causalBesselQuotient {r s : ℝ} (hrs : r + s ≤ 0) :
    ∃ A : ℝ≥0, ∀ k ≤ 1, ∀ ξ : ℝ, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (causalBesselQuotient r s) ξ‖ ≤ A / ‖ξ‖ ^ k := by
  let C0 : ℝ := max 1 ((2 * Real.pi) ^ r)
  let C1 : ℝ := |r| * (2 * Real.pi) * max 1 ((2 * Real.pi) ^ (r - 1))
  let C2 : ℝ := max 1 ((2 * Real.pi) ^ r) * |s|
  have hC0 : 0 ≤ C0 := le_max_of_le_left zero_le_one
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  refine ⟨⟨max C0 (C1 + C2), le_max_of_le_left hC0⟩, fun k hk ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hone_le : 1 ≤ 1 + ξ ^ 2 := le_add_of_nonneg_right (sq_nonneg ξ)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · rw [norm_iteratedFDeriv_zero, pow_zero, div_one, causalBesselQuotient_apply, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖causalShiftSymbol r ξ‖ * (1 + ξ ^ 2) ^ (s / 2)
        ≤ (C0 * (1 + ξ ^ 2) ^ (r / 2)) * (1 + ξ ^ 2) ^ (s / 2) :=
          mul_le_mul_of_nonneg_right (norm_causalShiftSymbol_le r ξ) (by positivity)
      _ = C0 * ((1 + ξ ^ 2) ^ (r / 2) * (1 + ξ ^ 2) ^ (s / 2)) := mul_assoc _ _ _
      _ = C0 * (1 + ξ ^ 2) ^ ((r + s) / 2) := by
          rw [← Real.rpow_add (by positivity), add_div]
      _ ≤ C0 * 1 :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hone_le (by linarith)) hC0
      _ = C0 := mul_one C0
      _ ≤ max C0 (C1 + C2) := le_max_left _ _
  · rw [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, pow_one,
      (hasDerivAt_causalBesselQuotient r s ξ).deriv]
    have hT1 :
        ‖((r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * causalShiftSymbol (r - 1) ξ) *
            (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ)‖ ≤ C1 / ‖ξ‖ := by
      have hconst_norm :
          ‖(r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ = |r| * (2 * Real.pi) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
      rw [norm_mul, norm_mul, hconst_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hinv : (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) ≤ 1 / ‖ξ‖ := by
        rw [neg_div, Real.rpow_neg (by positivity), one_div ‖ξ‖,
          inv_le_inv₀ (by positivity) hξ_pos, ← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs, sq_abs]; linarith)
      calc |r| * (2 * Real.pi) * ‖causalShiftSymbol (r - 1) ξ‖ * (1 + ξ ^ 2) ^ (s / 2)
          ≤ |r| * (2 * Real.pi) *
              (max 1 ((2 * Real.pi) ^ (r - 1)) * (1 + ξ ^ 2) ^ ((r - 1) / 2)) *
              (1 + ξ ^ 2) ^ (s / 2) := by
            gcongr
            exact norm_causalShiftSymbol_le (r - 1) ξ
        _ = C1 * ((1 + ξ ^ 2) ^ ((r - 1) / 2) * (1 + ξ ^ 2) ^ (s / 2)) := by
            dsimp only [C1]; ring
        _ = C1 * (1 + ξ ^ 2) ^ ((r + s - 1) / 2) := by
            rw [← Real.rpow_add (by positivity)]
            congr 2
            ring
        _ ≤ C1 * (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hone_le (by linarith)) hC1
        _ ≤ C1 * (1 / ‖ξ‖) := mul_le_mul_of_nonneg_left hinv hC1
        _ = C1 / ‖ξ‖ := mul_one_div C1 ‖ξ‖
    have hT2 :
        ‖causalShiftSymbol r ξ * (((s * ξ * (1 + ξ ^ 2) ^ (s / 2 - 1) : ℝ) : ℂ))‖ ≤
          C2 / ‖ξ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      have hquot : |ξ| * (1 + ξ ^ 2) ^ (-1 : ℝ) ≤ 1 / ‖ξ‖ := by
        rw [Real.rpow_neg_one, Real.norm_eq_abs, mul_inv_le_iff₀ (by positivity),
          one_div, le_inv_mul_iff₀ (abs_pos.mpr hξ)]
        calc |ξ| * |ξ| = ξ ^ 2 := by rw [← sq, sq_abs]
          _ ≤ 1 + ξ ^ 2 := le_add_of_nonneg_left zero_le_one
      calc ‖causalShiftSymbol r ξ‖ * (|s| * |ξ| * (1 + ξ ^ 2) ^ (s / 2 - 1))
          ≤ (C0 * (1 + ξ ^ 2) ^ (r / 2)) * (|s| * |ξ| * (1 + ξ ^ 2) ^ (s / 2 - 1)) := by
            gcongr
            exact norm_causalShiftSymbol_le r ξ
        _ = C2 * ((1 + ξ ^ 2) ^ (r / 2) * (1 + ξ ^ 2) ^ (s / 2 - 1)) * |ξ| := by
            dsimp only [C2, C0]; ring
        _ = C2 * ((1 + ξ ^ 2) ^ ((r + s) / 2) * (1 + ξ ^ 2) ^ (-1 : ℝ)) * |ξ| := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
            congr 3
            ring
        _ ≤ C2 * (1 * (1 + ξ ^ 2) ^ (-1 : ℝ)) * |ξ| := by
            gcongr
            exact Real.rpow_le_one_of_one_le_of_nonpos hone_le (by linarith)
        _ = C2 * (|ξ| * (1 + ξ ^ 2) ^ (-1 : ℝ)) := by ring
        _ ≤ C2 * (1 / ‖ξ‖) := mul_le_mul_of_nonneg_left hquot hC2
        _ = C2 / ‖ξ‖ := mul_one_div C2 ‖ξ‖
    calc ‖((r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * causalShiftSymbol (r - 1) ξ) *
            (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) +
          causalShiftSymbol r ξ * (((s * ξ * (1 + ξ ^ 2) ^ (s / 2 - 1) : ℝ) : ℂ))‖
        ≤ ‖((r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * causalShiftSymbol (r - 1) ξ) *
              (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ)‖ +
            ‖causalShiftSymbol r ξ * (((s * ξ * (1 + ξ ^ 2) ^ (s / 2 - 1) : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ C1 / ‖ξ‖ + C2 / ‖ξ‖ := add_le_add hT1 hT2
      _ = (C1 + C2) / ‖ξ‖ := (add_div C1 C2 ‖ξ‖).symm
      _ ≤ max C0 (C1 + C2) / ‖ξ‖ := by gcongr; exact le_max_right _ _

end CausalBesselQuotient

end MeasureTheory

namespace TemperedDistribution

section LpBoundedness

/-- For `1 < p < ∞` and `r + s ≤ 0`, the causal–Bessel quotient multiplier maps `Lᵖ(ℝ, X)`
into `Lᵖ(ℝ, X)`. -/
theorem exists_lp_eq_fourierMultiplierCLM_causalBesselQuotient
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {r s : ℝ} (hrs : r + s ≤ 0) (u : Lp X p (volume : Measure ℝ)) :
    ∃ v : Lp X p (volume : Measure ℝ),
      fourierMultiplierCLM X (MeasureTheory.causalBesselQuotient r s) (u : 𝓢'(ℝ, X)) =
        (v : 𝓢'(ℝ, X)) := by
  obtain ⟨A, hA⟩ := MeasureTheory.mihlin_causalBesselQuotient hrs
  obtain ⟨_, hC⟩ :=
    TauCeti.exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le (V := ℝ) (F := X)
      (N := 1) (by simp) hp1 hptop
  obtain ⟨v, hv, -⟩ := hC (MeasureTheory.causalBesselQuotient_hasTemperateGrowth r s) hA u
  exact ⟨v, hv⟩

/-- For `1 < p < ∞`, if `W : Lp X p volume` satisfies `MemSobolev γ p (W : 𝓢'(ℝ, X))`, then
`fourierMultiplierCLM X (causalShiftSymbol γ) (W : 𝓢'(ℝ, X))` is represented by an element of
`Lp X p volume`. -/
theorem exists_lp_eq_fourierMultiplierCLM_causalShiftSymbol_of_memSobolev
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {γ : ℝ} {W : Lp X p (volume : Measure ℝ)}
    (hW : MemSobolev γ p (W : 𝓢'(ℝ, X))) :
    ∃ H : Lp X p (volume : Measure ℝ),
      fourierMultiplierCLM X (MeasureTheory.causalShiftSymbol γ) (W : 𝓢'(ℝ, X)) =
        (H : 𝓢'(ℝ, X)) := by
  obtain ⟨u, hu⟩ := hW
  have hfactor : MeasureTheory.causalShiftSymbol γ =
      (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (γ / 2) : ℝ) : ℂ)) *
        MeasureTheory.causalBesselQuotient γ (-γ) := by
    ext ξ
    rw [Pi.mul_apply, MeasureTheory.causalBesselQuotient_apply]
    have hsq : 1 + ‖ξ‖ ^ 2 = 1 + ξ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [hsq, mul_left_comm]
    have hprod : (((1 + ξ ^ 2) ^ (γ / 2) : ℝ) : ℂ) * (((1 + ξ ^ 2) ^ (-γ / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
      ring_nf
      simp
    rw [hprod, mul_one]
  have hbg_temp : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (γ / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (γ / 2))
  have hfac_eq :
      fourierMultiplierCLM X (MeasureTheory.causalShiftSymbol γ) (W : 𝓢'(ℝ, X)) =
        fourierMultiplierCLM X (MeasureTheory.causalBesselQuotient γ (-γ)) (u : 𝓢'(ℝ, X)) := by
    rw [← hu, besselPotential, hfactor, fourierMultiplierCLM_fourierMultiplierCLM_apply
      hbg_temp (MeasureTheory.causalBesselQuotient_hasTemperateGrowth γ (-γ))]
  rw [hfac_eq]
  exact exists_lp_eq_fourierMultiplierCLM_causalBesselQuotient hp1 hptop (by linarith) u

end LpBoundedness

end TemperedDistribution

namespace MeasureTheory

/-- The Fourier transform of the damped Riemann–Liouville kernel `dampedRLKernel α` (`0 < α`)
equals the negative-order causal shifted power symbol `causalShiftSymbol (-α)`. -/
theorem fourier_dampedRLKernel_eq_causalShiftSymbol {α : ℝ} (hα : 0 < α) :
    𝓕 (dampedRLKernel α) = causalShiftSymbol (-α) := by
  ext ξ
  rw [fourier_dampedRLKernel hα ξ, causalShiftSymbol_apply, Complex.ofReal_neg]

end MeasureTheory

namespace TemperedDistribution

section HalfLineSupport

/-- For `0 < α`, the Fourier multiplier with symbol `causalShiftSymbol (-α)` maps
`H ∈ Lᵖ(ℝ, X)` to an element of `Lᵖ(ℝ, X)` represented almost everywhere by the convolution
`dampedRLKernel α ⋆ H`. -/
theorem exists_lp_eq_fourierMultiplierCLM_causalShiftSymbol_neg
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα : 0 < α) (H : Lp X p (volume : Measure ℝ)) :
    ∃ u : Lp X p (volume : Measure ℝ),
      fourierMultiplierCLM X (MeasureTheory.causalShiftSymbol (-α)) (H : 𝓢'(ℝ, X)) =
        (u : 𝓢'(ℝ, X)) ∧
      u =ᵐ[volume]
        MeasureTheory.dampedRLKernel α ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
          (H : ℝ → X) := by
  obtain ⟨u, hu_eq, hu_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq_of_eLpNorm_le
      (MeasureTheory.integrable_dampedRLKernel hα)
      (MeasureTheory.hasTemperateGrowth_causalShiftSymbol (-α))
      (MeasureTheory.fourier_dampedRLKernel_eq_causalShiftSymbol hα)
      H (q := p) (Lp.eLpNorm_ne_top H)
      (MeasureTheory.eLpNorm_dampedRLKernel_convolution_le hα Fact.out H)
  exact ⟨u, hu_eq, hu_ae⟩

/-- For `1 < p < ∞`, if `(W : 𝓢'(ℝ, X)) = fourierMultiplierCLM X (causalShiftSymbol (-γ)) H`
for some `H ∈ Lᵖ(ℝ, X)`, then `W` belongs to the Sobolev space `MemSobolev γ p`. -/
theorem memSobolev_of_fourierMultiplierCLM_causalShiftSymbol_neg
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {γ : ℝ} {W H : Lp X p (volume : Measure ℝ)}
    (hWH : (W : 𝓢'(ℝ, X)) =
      fourierMultiplierCLM X (MeasureTheory.causalShiftSymbol (-γ)) (H : 𝓢'(ℝ, X))) :
    MemSobolev γ p (W : 𝓢'(ℝ, X)) := by
  have hbg_temp : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (γ / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (γ / 2))
  have hfactor :
      MeasureTheory.causalShiftSymbol (-γ) *
        (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (γ / 2) : ℝ) : ℂ)) =
        MeasureTheory.causalBesselQuotient (-γ) γ := by
    ext ξ
    rw [Pi.mul_apply, MeasureTheory.causalBesselQuotient_apply]
    simp [Real.norm_eq_abs, sq_abs]
  rw [MemSobolev, hWH, besselPotential,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (MeasureTheory.hasTemperateGrowth_causalShiftSymbol (-γ)) hbg_temp,
    hfactor]
  exact exists_lp_eq_fourierMultiplierCLM_causalBesselQuotient hp1 hptop (by linarith) H

private lemma isVanishingOn_Iio_fourierMultiplierCLM_causalShiftSymbol_neg
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {θ : ℝ} (hθ : 0 < θ) {W : Lp X p (volume : Measure ℝ)}
    (hW : ∀ᵐ t ∂volume.restrict (Set.Iio 0), W t = 0) :
    Distribution.IsVanishingOn
      (fourierMultiplierCLM X (MeasureTheory.causalShiftSymbol (-θ)) (W : 𝓢'(ℝ, X)))
      (Set.Iio 0) := by
  obtain ⟨u, hu_eq, hu_ae⟩ := exists_lp_eq_fourierMultiplierCLM_causalShiftSymbol_neg hθ W
  intro φ hφ
  rw [hu_eq, Lp.toTemperedDistribution_apply]
  have hae : (fun t : ℝ ↦ φ t • u t) =ᵐ[volume] fun _ ↦ (0 : X) := by
    filter_upwards [hu_ae] with t ht
    rw [ht]
    by_cases ht0 : t < 0
    · rw [MeasureTheory.dampedRLKernel_convolution_eq_zero_of_neg hW ht0, smul_zero]
    · have hnot : t ∉ tsupport (φ : ℝ → ℂ) := fun h ↦ ht0 (hφ h)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
  rw [integral_congr_ae hae, integral_zero]

private lemma fourierMultiplierCLM_causalShiftSymbol_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (U : 𝓢'(ℝ, X)) :
    fourierMultiplierCLM X (MeasureTheory.causalShiftSymbol 1) U = U + ∂_{(1 : ℝ)} U := by
  have h1_temp : (fun _ : ℝ ↦ (1 : ℂ)).HasTemperateGrowth := by fun_prop
  have hinner_temp : (fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hlin_temp :
      ((2 * (Real.pi : ℂ) * Complex.I) •
        fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hsym :
      MeasureTheory.causalShiftSymbol 1 =
        (fun _ : ℝ ↦ (1 : ℂ)) +
          (2 * (Real.pi : ℂ) * Complex.I) •
            (fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)) := by
    ext ξ
    rw [MeasureTheory.causalShiftSymbol_apply, Complex.ofReal_one, Complex.cpow_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [RCLike.inner_apply, conj_trivial]
  rw [hsym, fourierMultiplierCLM_add h1_temp hlin_temp, add_apply,
    fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply,
    fourierMultiplierCLM_smul hinner_temp, smul_apply,
    ← lineDeriv_eq_fourierMultiplierCLM (1 : ℝ) U]

private lemma isVanishingOn_Iio_fourierMultiplierCLM_causalShiftSymbol_nat
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {U : 𝓢'(ℝ, X)} (hU : Distribution.IsVanishingOn U (Set.Iio 0)) (k : ℕ) :
    Distribution.IsVanishingOn
      (fourierMultiplierCLM X (MeasureTheory.causalShiftSymbol (k : ℝ)) U) (Set.Iio 0) := by
  induction k with
  | zero =>
    have h0 : MeasureTheory.causalShiftSymbol ((0 : ℕ) : ℝ) = fun _ ↦ 1 := by
      ext ξ
      simp [MeasureTheory.causalShiftSymbol_zero]
    rw [h0, fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply]
    exact hU
  | succ k ih =>
    have hsucc :
        MeasureTheory.causalShiftSymbol ((k + 1 : ℕ) : ℝ) =
          MeasureTheory.causalShiftSymbol (k : ℝ) * MeasureTheory.causalShiftSymbol 1 := by
      ext ξ
      rw [Pi.mul_apply, Nat.cast_succ, MeasureTheory.causalShiftSymbol_add]
    rw [hsucc,
      ← fourierMultiplierCLM_fourierMultiplierCLM_apply
        (MeasureTheory.hasTemperateGrowth_causalShiftSymbol (k : ℝ))
        (MeasureTheory.hasTemperateGrowth_causalShiftSymbol 1) U,
      fourierMultiplierCLM_causalShiftSymbol_one]
    intro φ hφ
    have hV1 : (fourierMultiplierCLM X (MeasureTheory.causalShiftSymbol (k : ℝ)) U) φ = 0 :=
      ih φ hφ
    have hV2 :
        (∂_{(1 : ℝ)} (fourierMultiplierCLM X (MeasureTheory.causalShiftSymbol (k : ℝ)) U) :
          𝓢'(ℝ, X)) φ = 0 :=
      Distribution.TemperedDistribution.IsVanishingOn.lineDerivOp ih (1 : ℝ) φ hφ
    simp [hV1, hV2]

/-- **Half-line causal support preservation on `Lᵖ(ℝ, X)`**: if `W ∈ Lᵖ(ℝ, X)` vanishes almost
everywhere on `(-∞, 0)` and `(H : 𝓢'(ℝ, X)) = fourierMultiplierCLM X (causalShiftSymbol r) W`,
then `H` also vanishes almost everywhere on `(-∞, 0)`. -/
theorem ae_eq_zero_Iio_of_fourierMultiplierCLM_causalShiftSymbol
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ} {W H : Lp X p (volume : Measure ℝ)}
    (hW : ∀ᵐ t ∂volume.restrict (Set.Iio 0), W t = 0)
    (hHW : (H : 𝓢'(ℝ, X)) =
      fourierMultiplierCLM X (MeasureTheory.causalShiftSymbol r) (W : 𝓢'(ℝ, X))) :
    ∀ᵐ t ∂volume.restrict (Set.Iio 0), H t = 0 := by
  by_cases hr : r < 0
  · obtain ⟨u, hu_eq, hu_ae⟩ :=
      exists_lp_eq_fourierMultiplierCLM_causalShiftSymbol_neg (α := -r) (by linarith) W
    have hHu : H = u :=
      Lp.toTemperedDistribution_injective (by dsimp only; rw [hHW, ← hu_eq, neg_neg])
    rw [hHu, ae_restrict_iff' measurableSet_Iio]
    filter_upwards [hu_ae] with t ht ht0
    rw [ht]
    exact MeasureTheory.dampedRLKernel_convolution_eq_zero_of_neg hW ht0
  · let n : ℕ := Nat.floor r + 1
    let θ : ℝ := (n : ℝ) - r
    have hθ : 0 < θ := by
      dsimp only [θ, n]
      have hlt : r < (Nat.floor r : ℝ) + 1 := Nat.lt_floor_add_one r
      push_cast
      linarith
    have hfac :
        MeasureTheory.causalShiftSymbol r =
          MeasureTheory.causalShiftSymbol (-θ) * MeasureTheory.causalShiftSymbol (n : ℝ) := by
      ext ξ
      rw [Pi.mul_apply, ← MeasureTheory.causalShiftSymbol_add]
      congr 1
      dsimp only [θ]
      ring
    have hH_van : Distribution.IsVanishingOn (H : 𝓢'(ℝ, X)) (Set.Iio 0) := by
      rw [hHW, hfac,
        ← fourierMultiplierCLM_fourierMultiplierCLM_apply
          (MeasureTheory.hasTemperateGrowth_causalShiftSymbol (-θ))
          (MeasureTheory.hasTemperateGrowth_causalShiftSymbol (n : ℝ)) (W : 𝓢'(ℝ, X))]
      exact isVanishingOn_Iio_fourierMultiplierCLM_causalShiftSymbol_nat
        (isVanishingOn_Iio_fourierMultiplierCLM_causalShiftSymbol_neg hθ hW) n
    rw [ae_restrict_iff' measurableSet_Iio]
    have hloc : LocallyIntegrableOn (H : ℝ → X) (Set.Iio 0) volume :=
      ((Lp.memLp H).locallyIntegrable Fact.out).locallyIntegrableOn _
    refine isOpen_Iio.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun g hg_diff hg_supp hg_tsupp ↦ ?_
    have hφ_supp : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_supp.comp_left rfl
    have hφ_diff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) :=
      Complex.ofRealCLM.contDiff.comp hg_diff
    let φ : 𝓢(ℝ, ℂ) := hφ_supp.toSchwartzMap hφ_diff
    have hφ_tsupp : tsupport (φ : ℝ → ℂ) ⊆ Set.Iio 0 := by
      have hsupp_eq : Function.support (φ : ℝ → ℂ) = Function.support g := by
        ext t
        simp [φ, Function.mem_support]
      rw [tsupport, hsupp_eq]
      exact hg_tsupp
    have hint_g : (∫ t : ℝ, g t • H t) = (H : 𝓢'(ℝ, X)) φ := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      change g t • H t = ((g t : ℂ)) • H t
      rw [Complex.coe_smul]
    rw [hint_g]
    exact hH_van φ hφ_tsupp

end HalfLineSupport

end TemperedDistribution

end PaperLib
