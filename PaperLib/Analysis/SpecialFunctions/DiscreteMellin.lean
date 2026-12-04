module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Winding.StarConvex
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GammaPairResidues

/-!
# Gamma Residues, Standard Mellin Transforms, and Discrete Mellin Inversion

This module develops reusable complex-analytic infrastructure around Euler's Gamma function,
classical continuous Mellin transforms of Gamma and Beta densities, and the discrete Mellin
transform on a finite lattice `{0, ..., N}` together with its contour-integral inversion theorem:

1. **Meromorphy and simple-pole residues of `Complex.Gamma`**:
   `Complex.meromorphicAt_Gamma`, `Complex.tendsto_sub_mul_Gamma_neg_nat`, and
   `Complex.residue_Gamma_neg_nat` evaluate the residue `(-1)^k / k!` of `Complex.Gamma` at every
   nonpositive integer `-k` (`k : ℕ`), together with shifted and analytic-product generalizations
   `Complex.residue_Gamma_add_mul_of_analyticAt` and `Complex.residue_Gamma_mul_of_analyticAt`.
2. **Standard continuous Mellin transforms and weighted Gamma/Beta integrals**:
   exact `HasMellin` / `mellin` evaluations for the exponential density `x ↦ exp (-x)` on `(0, ∞)`
   and the Beta density `(1 - x)^β 1_{(0, 1)}(x)`, along with their shifted complex-exponent
   integral forms on `(0, ∞)` and `(0, 1)`.
3. **Discrete Mellin transform on `{0, ..., N}`**:
   `Complex.discreteMellin N f s = ∑ k ∈ Finset.range (N + 1), (f k / k!) * Γ(s + k)`, with full
   linearity and shift API, Dirac-measure integral representations on `ℝ` and `[0, ∞)`, and
   meromorphy/holomorphy off the nonpositive integers.
4. **Inversion kernel residues and discrete Mellin inversion**:
   exact Pochhammer normal forms and simple-pole residues of `s ↦ Γ(s + k) / Γ(x + s + 1)` at all
   points of `ℂ`, the binomial-cancellation identity for the residue sum over `l ∈ {0, ..., x}`,
   the winding-weighted contour integral identity, the general discrete Mellin inversion theorem
   for arbitrary closed piecewise-`C¹` loops avoiding `ℤ_{\le 0}`, its rectangular specialization
   along `Complex.rectBoundary`, and concrete non-vacuity and sharpness witnesses.

## Main declarations

* `Complex.meromorphicAt_Gamma`, `Complex.meromorphicAt_Gamma_add`,
  `Complex.tendsto_sub_mul_Gamma_neg_nat`, `Complex.residue_Gamma_neg_nat`,
  `Complex.residue_Gamma_of_ne_neg_nat`, `Complex.residue_Gamma_add_mul_of_analyticAt`,
  `Complex.residue_Gamma_mul_of_analyticAt`, `Complex.residue_Gamma_add`:
  meromorphy and simple-pole residues of `Complex.Gamma` and its shifted products.
* `Complex.hasMellin_cexp_neg`, `Complex.mellin_cexp_neg`,
  `Complex.integral_cexp_neg_mul_cpow_Ioi`, `Complex.integrableOn_cpow_mul_cexp_neg_Ioi`,
  `Complex.integral_cpow_mul_cexp_neg_Ioi`:
  continuous Mellin transform and power-weighted integral of `exp (-x)` on `(0, ∞)`.
* `Complex.hasMellin_betaDensity`, `Complex.mellin_betaDensity`,
  `Complex.integrableOn_cpow_mul_one_sub_cpow_Ioo`,
  `Complex.integral_cpow_mul_one_sub_cpow_Ioo`:
  continuous Mellin transform and power-weighted integral of `(1 - x)^β` on `(0, 1)`.
* `Complex.discreteMellin`, `Complex.discreteMellin_def`, `Complex.discreteMellin_apply`,
  `Complex.discreteMellin_zero_fun`, `Complex.discreteMellin_add`, `Complex.discreteMellin_neg`,
  `Complex.discreteMellin_sub`, `Complex.discreteMellin_const_smul`,
  `Complex.discreteMellin_congr`, `Complex.discreteMellin_zero_lattice`,
  `Complex.discreteMellin_succ`, `Complex.discreteMellin_apply_nat_shift`,
  `Complex.discreteMellin_apply_nat_add_one`, `Complex.integral_diracSum_eq_discreteMellin`,
  `Complex.setIntegral_Ici_diracSum_eq_discreteMellin`,
  `Complex.discreteMellin_eq_integral_diracSum`, `Complex.meromorphicAt_discreteMellin`,
  `Complex.differentiableAt_discreteMellin`:
  discrete Mellin transform on `{0, ..., N}`, linearity, Dirac-sum bridge, and analytic regularity.
* `Complex.Gamma_add_div_Gamma_add_succ_eq_ascPochhammer`,
  `Complex.Gamma_add_div_Gamma_add_succ_eq_inv_ascPochhammer`,
  `Complex.meromorphicAt_Gamma_add_div_Gamma_add_succ`,
  `Complex.residue_Gamma_add_div_Gamma_add_succ_neg_nat`,
  `Complex.residue_Gamma_add_div_Gamma_add_succ_of_ne_neg_nat`,
  `Complex.sum_residue_Gamma_add_div_Gamma_add_succ_neg_nat`:
  Pochhammer identities, simple-pole residues, and binomial cancellation for the inversion kernel.
* `Complex.discreteMellin_contourIntegral_eq_sum_windingNumber`,
  `Complex.discreteMellin_inversion_ite`, `Complex.discreteMellin_inversion`,
  `Complex.discreteMellin_inversion_of_gt`, `Complex.discreteMellin_inversion_rectBoundary`:
  contour-integral inversion for the discrete Mellin transform on arbitrary piecewise-`C¹` loops
  and axis-parallel rectangles.
* `Complex.discreteMellin_inversion_witness_two`,
  `Complex.discreteMellin_inversion_sharp_beyond_lattice`,
  `Complex.discreteMellin_inversion_sharp_omitting_zero`:
  nontrivial positive witness and sharpness counterexamples for the lattice and winding hypotheses.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Complex

/-! ### Meromorphy and simple-pole residues of `Complex.Gamma` -/

section GammaResidue

/-- `Complex.Gamma` is meromorphic at every complex number `s`. -/
@[scoped fun_prop]
theorem meromorphicAt_Gamma (s : ℂ) : MeromorphicAt Gamma s :=
  Meromorphic.Gamma s

/-- The shifted Gamma function `z ↦ Complex.Gamma (z + a)` is meromorphic at every `s : ℂ`. -/
theorem meromorphicAt_Gamma_add (a s : ℂ) : MeromorphicAt (fun z : ℂ ↦ Gamma (z + a)) s :=
  (Meromorphic.Gamma (s + a)).comp_analyticAt (g := fun z : ℂ ↦ z + a) (by fun_prop)

/-- At each nonpositive integer `-k`, `(s - (-k)) * Γ(s)` tends to `(-1)^k / k!` along the
punctured neighborhood `𝓝[≠] (-k)`. -/
theorem tendsto_sub_mul_Gamma_neg_nat (k : ℕ) :
    Tendsto (fun s : ℂ ↦ (s - -(k : ℂ)) * Gamma s) (𝓝[≠] (-(k : ℂ)))
      (𝓝 ((-1 : ℂ) ^ k / (k.factorial : ℂ))) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_inv_Gamma_neg_nat k)
  have hne : (-1 : ℂ) ^ k * (k.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hinv := hslope.inv₀ hne
  have hval : ((-1 : ℂ) ^ k * (k.factorial : ℂ))⁻¹ = (-1 : ℂ) ^ k / (k.factorial : ℂ) := by
    rw [mul_inv, ← inv_pow, inv_neg, inv_one, div_eq_mul_inv]
  rw [hval] at hinv
  refine hinv.congr fun s ↦ ?_
  simp only [slope_def_field, Gamma_neg_nat_eq_zero, inv_zero, sub_zero, div_eq_mul_inv,
    mul_inv_rev, inv_inv]

theorem residue_Gamma_of_ne_neg_nat {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    TauCeti.Contour.residue Gamma s = 0 :=
  TauCeti.Contour.residue_eq_zero_of_analyticAt (analyticAt_Gamma hs)

/-- **Shifted simple-pole residue of `Γ(s + a) * g s`**: if `g : ℂ → ℂ` is analytic at `-k - a`,
then `Res_{s = -k - a} (Γ(s + a) * g s) = ((-1)^k / k!) * g (-k - a)`. -/
theorem residue_Gamma_add_mul_of_analyticAt {g : ℂ → ℂ} {a : ℂ} {k : ℕ}
    (hg : AnalyticAt ℂ g (-(k : ℂ) - a)) :
    TauCeti.Contour.residue (fun s : ℂ ↦ Gamma (s + a) * g s) (-(k : ℂ) - a) =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * g (-(k : ℂ) - a) := by
  have hmero : MeromorphicAt (fun s : ℂ ↦ Gamma (s + a) * g s) (-(k : ℂ) - a) :=
    (meromorphicAt_Gamma_add a _).mul hg.meromorphicAt
  have hshift : Tendsto (fun s : ℂ ↦ s + a) (𝓝[≠] (-(k : ℂ) - a)) (𝓝[≠] (-(k : ℂ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hcont : ContinuousAt (fun s : ℂ ↦ s + a) (-(k : ℂ) - a) := by fun_prop
        simpa [sub_add_cancel] using hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with s hs hEq; exact hs (eq_sub_of_add_eq hEq))
  have hgam : Tendsto (fun s : ℂ ↦ (s - (-(k : ℂ) - a)) * Gamma (s + a))
      (𝓝[≠] (-(k : ℂ) - a)) (𝓝 ((-1 : ℂ) ^ k / (k.factorial : ℂ))) :=
    ((tendsto_sub_mul_Gamma_neg_nat k).comp hshift).congr fun s ↦ by
      simp only [Function.comp_apply]; congr 1; ring
  have hprod : Tendsto (fun s : ℂ ↦ (s - (-(k : ℂ) - a)) * (Gamma (s + a) * g s))
      (𝓝[≠] (-(k : ℂ) - a)) (𝓝 (((-1 : ℂ) ^ k / (k.factorial : ℂ)) * g (-(k : ℂ) - a))) :=
    (hgam.mul (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr fun s ↦ by ring
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hprod

/-- **Simple-pole residue of `Γ(s) * g s`**: if `g : ℂ → ℂ` is analytic at `-k`, then
`Res_{s = -k} (Γ(s) * g s) = ((-1)^k / k!) * g (-k)`. -/
theorem residue_Gamma_mul_of_analyticAt {g : ℂ → ℂ} {k : ℕ} (hg : AnalyticAt ℂ g (-(k : ℂ))) :
    TauCeti.Contour.residue (fun s : ℂ ↦ Gamma s * g s) (-(k : ℂ)) =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * g (-(k : ℂ)) := by
  simpa only [add_zero, sub_zero] using
    residue_Gamma_add_mul_of_analyticAt (a := (0 : ℂ)) (k := k) (by simpa only [sub_zero] using hg)

/-- **Shifted simple-pole residue of `Γ(s + a)`**: `Res_{s = -k - a} Γ(s + a) = (-1)^k / k!`. -/
theorem residue_Gamma_add (a : ℂ) (k : ℕ) :
    TauCeti.Contour.residue (fun s : ℂ ↦ Gamma (s + a)) (-(k : ℂ) - a) =
      (-1 : ℂ) ^ k / (k.factorial : ℂ) := by
  simpa only [mul_one] using
    residue_Gamma_add_mul_of_analyticAt (g := fun _ ↦ (1 : ℂ)) (a := a) (k := k) analyticAt_const

end GammaResidue

/-! ### Standard continuous Mellin transforms of Gamma and Beta densities -/

section ContinuousMellin

/-- **Mellin transform of the exponential density**: for `0 < s.re`,
`x ↦ exp (-x)` is Mellin convergent at `s` with transform `Γ(s)`. -/
theorem hasMellin_cexp_neg {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x : ℝ ↦ exp (-(x : ℂ))) s (Gamma s) := by
  have hfun : (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • exp (-(x : ℂ))) =
      fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
    ext x; rw [smul_eq_mul, mul_comm, ofReal_exp, ofReal_neg]
  exact ⟨by rw [MellinConvergent, hfun]; exact GammaIntegral_convergent hs,
    by rw [mellin, hfun, Gamma_eq_integral hs, GammaIntegral]⟩

/-- For `0 < s.re`, `mellin (fun x : ℝ ↦ exp (-x)) s = Γ(s)`. -/
theorem mellin_cexp_neg {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ ↦ exp (-(x : ℂ))) s = Gamma s :=
  (hasMellin_cexp_neg hs).2

/-- For `0 < s.re`, `∫ x in Ioi 0, exp (-x) * x ^ (s - 1) = Γ(s)`. -/
private theorem integral_cexp_neg_mul_cpow_Ioi {s : ℂ} (hs : 0 < s.re) :
    ∫ x : ℝ in Ioi (0 : ℝ), exp (-(x : ℂ)) * (x : ℂ) ^ (s - 1) = Gamma s := by
  rw [← mellin_cexp_neg hs, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [smul_eq_mul, mul_comm]

/-- For `-1 < t.re`, `x ↦ x ^ t * exp (-x)` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_cpow_mul_cexp_neg_Ioi {t : ℂ} (ht : -1 < t.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ t * exp (-(x : ℂ))) (Ioi (0 : ℝ)) := by
  simpa only [MellinConvergent, add_sub_cancel_right, smul_eq_mul] using
    (hasMellin_cexp_neg (show 0 < (t + 1).re by simp only [add_re, one_re]; linarith)).1

/-- **Power-weighted exponential integral on `(0, ∞)`**: for `-1 < t.re`,
`∫ x in Ioi 0, x ^ t * exp (-x) = Γ(t + 1)`. -/
theorem integral_cpow_mul_cexp_neg_Ioi {t : ℂ} (ht : -1 < t.re) :
    ∫ x : ℝ in Ioi (0 : ℝ), (x : ℂ) ^ t * exp (-(x : ℂ)) = Gamma (t + 1) := by
  simpa only [mellin, add_sub_cancel_right, smul_eq_mul] using
    mellin_cexp_neg (show 0 < (t + 1).re by simp only [add_re, one_re]; linarith)

/-- **Mellin transform of the Beta density**: for `0 < s.re` and `-1 < β.re`,
`x ↦ 1_{(0, 1)}(x) (1 - x)^β` is Mellin convergent at `s` with transform
`Γ(s) * Γ(β + 1) / Γ(s + β + 1)`. -/
theorem hasMellin_betaDensity {s β : ℂ} (hs : 0 < s.re) (hβ : -1 < β.re) :
    HasMellin (Set.indicator (Ioo (0 : ℝ) 1) (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ β)) s
      (Gamma s * Gamma (β + 1) / Gamma (s + β + 1)) := by
  have hβ1 : 0 < (β + 1).re := by simp only [add_re, one_re]; linarith
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hx.1
  have hind : (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) •
        Set.indicator (Ioo (0 : ℝ) 1) (fun y : ℝ ↦ ((1 - y : ℝ) : ℂ) ^ β) x) =
      Set.indicator (Ioo (0 : ℝ) 1)
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (β + 1 - 1)) := by
    ext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, ofReal_sub, ofReal_one,
        add_sub_cancel_right]
    · simp only [Set.indicator_of_notMem hx, smul_zero]
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent, hind, IntegrableOn, integrable_indicator_iff measurableSet_Ioo,
      IntegrableOn, Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent hs hβ1)
  · rw [mellin, hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    change betaIntegral s (β + 1) = Gamma s * Gamma (β + 1) / Gamma (s + β + 1)
    rw [betaIntegral_eq_Gamma_mul_div s (β + 1) hs hβ1, add_assoc]

/-- For `0 < s.re` and `-1 < β.re`,
`mellin (Set.indicator (Ioo 0 1) (fun x ↦ ((1 - x : ℝ) : ℂ) ^ β)) s =
  Γ(s) * Γ(β + 1) / Γ(s + β + 1)`. -/
theorem mellin_betaDensity {s β : ℂ} (hs : 0 < s.re) (hβ : -1 < β.re) :
    mellin (Set.indicator (Ioo (0 : ℝ) 1) (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ β)) s =
      Gamma s * Gamma (β + 1) / Gamma (s + β + 1) :=
  (hasMellin_betaDensity hs hβ).2

/-- For `-1 < t.re` and `-1 < β.re`, `x ↦ x ^ t * (1 - x) ^ β` is integrable on `(0, 1)`. -/
theorem integrableOn_cpow_mul_one_sub_cpow_Ioo {t β : ℂ} (ht : -1 < t.re) (hβ : -1 < β.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ t * ((1 - x : ℝ) : ℂ) ^ β) (Ioo (0 : ℝ) 1) := by
  have ht1 : 0 < (t + 1).re := by simp only [add_re, one_re]; linarith
  have hβ1 : 0 < (β + 1).re := by simp only [add_re, one_re]; linarith
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (betaIntegral_convergent ht1 hβ1)
  refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
  simp only [add_sub_cancel_right, ofReal_sub, ofReal_one]

/-- **Complex Beta integral on `(0, 1)`**: for `-1 < t.re` and `-1 < β.re`,
`∫ x in Ioo 0 1, x ^ t * (1 - x) ^ β = Γ(t + 1) * Γ(β + 1) / Γ(t + β + 2)`. -/
theorem integral_cpow_mul_one_sub_cpow_Ioo {t β : ℂ} (ht : -1 < t.re) (hβ : -1 < β.re) :
    ∫ x : ℝ in Ioo (0 : ℝ) 1, (x : ℂ) ^ t * ((1 - x : ℝ) : ℂ) ^ β =
      Gamma (t + 1) * Gamma (β + 1) / Gamma (t + β + 2) := by
  have ht1 : 0 < (t + 1).re := by simp only [add_re, one_re]; linarith
  have hβ1 : 0 < (β + 1).re := by simp only [add_re, one_re]; linarith
  have hval := betaIntegral_eq_Gamma_mul_div (t + 1) (β + 1) ht1 hβ1
  have hadd : (t + 1) + (β + 1) = t + β + 2 := by ring
  rw [hadd] at hval
  rw [← hval, betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  simp only [add_sub_cancel_right, ofReal_sub, ofReal_one]

end ContinuousMellin

/-! ### Discrete Mellin transform on the finite lattice `{0, ..., N}` -/

section DiscreteMellinDef

/-- The discrete Mellin transform of `f : ℕ → ℂ` on the finite lattice `{0, ..., N}`, defined by
`(ℳ_N f)(s) = ∑ k ∈ Finset.range (N + 1), (f k / k!) * Γ(s + k)`. -/
def discreteMellin (N : ℕ) (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), (f k / (k.factorial : ℂ)) * Gamma (s + k)

/-- Function-level unfolding of `Complex.discreteMellin`. -/
theorem discreteMellin_def (N : ℕ) (f : ℕ → ℂ) :
    discreteMellin N f =
      fun s ↦ ∑ k ∈ Finset.range (N + 1), (f k / (k.factorial : ℂ)) * Gamma (s + k) := by
  rfl

/-- Pointwise evaluation of `Complex.discreteMellin`. -/
@[simp, grind =]
theorem discreteMellin_apply (N : ℕ) (f : ℕ → ℂ) (s : ℂ) :
    discreteMellin N f s =
      ∑ k ∈ Finset.range (N + 1), (f k / (k.factorial : ℂ)) * Gamma (s + k) := by
  rfl

/-- The discrete Mellin transform of the zero function vanishes identically. -/
@[simp]
theorem discreteMellin_zero_fun (N : ℕ) : discreteMellin N 0 = 0 := by
  ext s; simp [discreteMellin_apply]

/-- Additivity of `Complex.discreteMellin` in the function argument. -/
@[simp]
theorem discreteMellin_add (N : ℕ) (f g : ℕ → ℂ) :
    discreteMellin N (f + g) = discreteMellin N f + discreteMellin N g := by
  ext s
  simp only [discreteMellin_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Negation equivariance of `Complex.discreteMellin`. -/
@[simp]
theorem discreteMellin_neg (N : ℕ) (f : ℕ → ℂ) :
    discreteMellin N (-f) = -discreteMellin N f := by
  ext s
  simp only [discreteMellin_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Compatibility of `Complex.discreteMellin` with subtraction. -/
@[simp]
theorem discreteMellin_sub (N : ℕ) (f g : ℕ → ℂ) :
    discreteMellin N (f - g) = discreteMellin N f - discreteMellin N g := by
  ext s
  simp only [discreteMellin_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Scalar-multiplication equivariance of `Complex.discreteMellin`. -/
@[simp]
theorem discreteMellin_const_smul (N : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    discreteMellin N (c • f) = c • discreteMellin N f := by
  ext s
  simp only [discreteMellin_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- `Complex.discreteMellin N f s` depends only on the values of `f` on `{0, ..., N}`. -/
theorem discreteMellin_congr {N : ℕ} {f g : ℕ → ℂ} (h : ∀ k ≤ N, f k = g k) (s : ℂ) :
    discreteMellin N f s = discreteMellin N g s := by
  simp only [discreteMellin_apply]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- On the singleton lattice `{0}`, `discreteMellin 0 f s = f 0 * Γ(s)`. -/
theorem discreteMellin_zero_lattice (f : ℕ → ℂ) (s : ℂ) :
    discreteMellin 0 f s = f 0 * Gamma s := by
  simp [discreteMellin_apply]

/-- Stepping the lattice size from `N` to `N + 1` appends the `(N + 1)`-th Gamma term. -/
theorem discreteMellin_succ (N : ℕ) (f : ℕ → ℂ) (s : ℂ) :
    discreteMellin (N + 1) f s =
      discreteMellin N f s +
        (f (N + 1) / ((N + 1).factorial : ℂ)) * Gamma (s + ((N + 1 : ℕ) : ℂ)) := by
  simp only [discreteMellin_apply, Finset.sum_range_succ]

/-- Shifting the spectral parameter `s` by a natural number `m` shifts every Gamma argument
by `m`. -/
theorem discreteMellin_apply_nat_shift (N : ℕ) (f : ℕ → ℂ) (s : ℂ) (m : ℕ) :
    discreteMellin N f (s + m) =
      ∑ k ∈ Finset.range (N + 1),
        (f k / (k.factorial : ℂ)) * Gamma (s + ((m + k : ℕ) : ℂ)) := by
  simp only [discreteMellin_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_add, add_assoc]

/-- At positive integers `m + 1`, the discrete Mellin transform evaluates to a finite factorial
sum `∑ k ≤ N, (f k / k!) * (m + k)!`. -/
theorem discreteMellin_apply_nat_add_one (N : ℕ) (f : ℕ → ℂ) (m : ℕ) :
    discreteMellin N f ((m : ℂ) + 1) =
      ∑ k ∈ Finset.range (N + 1), (f k / (k.factorial : ℂ)) * ((m + k).factorial : ℂ) := by
  simp only [discreteMellin_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show (m : ℂ) + 1 + (k : ℂ) = ((m + k : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]

/-- **Dirac-sum integral representation of `Complex.discreteMellin`**: integrating
`x ↦ g x * Γ(x + s) / Γ(x + 1)` against the discrete counting measure `∑ k ≤ N, δ_k` on `ℝ`
yields `discreteMellin N (fun k ↦ g k) s`. -/
theorem integral_diracSum_eq_discreteMellin (N : ℕ) (g : ℝ → ℂ) (s : ℂ) :
    (∫ x : ℝ, g x * (Gamma ((x : ℂ) + s) / Gamma ((x : ℂ) + 1))
        ∂(∑ k ∈ Finset.range (N + 1), Measure.dirac (k : ℝ))) =
      discreteMellin N (fun k ↦ g k) s := by
  rw [integral_finsetSum_measure (fun k _ ↦ integrable_dirac (eNorm_lt_top)), discreteMellin_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_dirac, ofReal_natCast, Gamma_nat_eq_factorial, add_comm (k : ℂ) s]
  ring

/-- Restricted to `[0, ∞)`, integrating `x ↦ g x * Γ(x + s) / Γ(x + 1)` against the discrete
counting measure `∑ k ≤ N, δ_k` yields `discreteMellin N (fun k ↦ g k) s`. -/
theorem setIntegral_Ici_diracSum_eq_discreteMellin (N : ℕ) (g : ℝ → ℂ) (s : ℂ) :
    (∫ x : ℝ in Ici (0 : ℝ), g x * (Gamma ((x : ℂ) + s) / Gamma ((x : ℂ) + 1))
        ∂(∑ k ∈ Finset.range (N + 1), Measure.dirac (k : ℝ))) =
      discreteMellin N (fun k ↦ g k) s := by
  have hdirac : ∀ k : ℕ, (Measure.dirac (k : ℝ)).restrict (Ici (0 : ℝ)) = Measure.dirac (k : ℝ) :=
    fun k ↦ by
      rw [restrict_dirac, ite_eq_left (Set.mem_Ici.mpr (Nat.cast_nonneg k))]
  have hres : (∑ k ∈ Finset.range (N + 1), Measure.dirac (k : ℝ)).restrict (Ici (0 : ℝ)) =
      ∑ k ∈ Finset.range (N + 1), Measure.dirac (k : ℝ) := by
    induction N with
    | zero =>
      rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      exact hdirac 0
    | succ n ih =>
      rw [Finset.sum_range_succ, Measure.restrict_add, ih, Finset.sum_range_succ, hdirac]
  rw [hres, integral_diracSum_eq_discreteMellin]

/-- Representing `discreteMellin N f s` as an integral against `∑ k ≤ N, δ_k` using the
natural-floor extension of `f : ℕ → ℂ` to `ℝ`. -/
theorem discreteMellin_eq_integral_diracSum (N : ℕ) (f : ℕ → ℂ) (s : ℂ) :
    discreteMellin N f s =
      ∫ x : ℝ,
        (if (Nat.floor x : ℝ) = x then f (Nat.floor x) else 0) *
          (Gamma ((x : ℂ) + s) / Gamma ((x : ℂ) + 1))
        ∂(∑ k ∈ Finset.range (N + 1), Measure.dirac (k : ℝ)) := by
  rw [integral_diracSum_eq_discreteMellin]
  refine discreteMellin_congr (fun k _ ↦ ?_) s
  simp

/-- For every lattice size `N` and `f : ℕ → ℂ`, `discreteMellin N f` is meromorphic at every
complex number `s`. -/
theorem meromorphicAt_discreteMellin (N : ℕ) (f : ℕ → ℂ) (s : ℂ) :
    MeromorphicAt (discreteMellin N f) s := by
  rw [discreteMellin_def]
  exact MeromorphicAt.fun_sum fun k _ ↦
    MeromorphicAt.fun_mul (MeromorphicAt.const _ _) (meromorphicAt_Gamma_add (k : ℂ) s)

/-- Away from the nonpositive integers, `discreteMellin N f` is complex differentiable. -/
theorem differentiableAt_discreteMellin (N : ℕ) (f : ℕ → ℂ) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    DifferentiableAt ℂ (discreteMellin N f) s := by
  rw [discreteMellin_def]
  refine DifferentiableAt.fun_sum fun k _ ↦ (differentiableAt_const _).mul ?_
  have hsk : ∀ m : ℕ, s + (k : ℂ) ≠ -(m : ℂ) := fun m hm ↦
    hs (m + k) (by push_cast; linear_combination hm)
  exact (differentiableAt_Gamma (s + k) hsk).comp s (differentiableAt_id.add_const (k : ℂ))

end DiscreteMellinDef

/-! ### Inversion kernel normal forms, residues, and discrete Mellin inversion -/

section DiscreteMellinInversion

/-- Every point `z₀ : ℂ` has a punctured neighborhood disjoint from all nonpositive integers. -/
private lemma eventually_ne_neg_nat_nhdsNE (z₀ : ℂ) :
    ∀ᶠ s in 𝓝[≠] z₀, ∀ m : ℕ, s ≠ -(m : ℂ) := by
  set M : ℕ := ⌈‖z₀‖⌉₊ + 2
  have hball : ∀ᶠ s in 𝓝[≠] z₀, s ∈ Metric.ball z₀ 1 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ zero_lt_one)
  have hfin : ∀ᶠ s in 𝓝[≠] z₀, ∀ m ∈ Finset.range M, s ≠ -(m : ℂ) :=
    (Filter.eventually_all_finset (Finset.range M)).mpr fun m _ ↦ by
      by_cases hEq : z₀ = -(m : ℂ)
      · rw [← hEq]; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hEq)
  filter_upwards [hball, hfin] with s hs_ball hs_fin m
  by_cases hm : m < M
  · exact hs_fin m (Finset.mem_range.mpr hm)
  · intro hsm
    have hnorm_s : ‖s‖ < ‖z₀‖ + 1 := by
      have hd : ‖s - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
      have htri := norm_add_le (s - z₀) z₀
      rw [sub_add_cancel] at htri
      linarith
    have hnorm_m : ‖s‖ = (m : ℝ) := by rw [hsm, norm_neg, norm_natCast]
    have hceil : ‖z₀‖ ≤ (⌈‖z₀‖⌉₊ : ℝ) := Nat.le_ceil ‖z₀‖
    have hmM : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (not_lt.mp hm)
    simp only [M, Nat.cast_add, Nat.cast_ofNat] at hmM
    linarith

/-- For `x + 1 ≤ k` and `s ∉ ℤ_{\le 0}`, the inversion kernel `Γ(s + k) / Γ(x + s + 1)` equals the
ascending Pochhammer polynomial `(x + s + 1)_{k - (x + 1)}`. -/
theorem Gamma_add_div_Gamma_add_succ_eq_ascPochhammer {k x : ℕ} (hkx : x + 1 ≤ k) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    Gamma (s + k) / Gamma ((x : ℂ) + s + 1) =
      (ascPochhammer ℂ (k - (x + 1))).eval ((x : ℂ) + s + 1) := by
  have hne : ∀ m : ℕ, (x : ℂ) + s + 1 ≠ -(m : ℂ) := fun m hm ↦
    hs (m + x + 1) (by push_cast; linear_combination hm)
  have harg : (x : ℂ) + s + 1 + ((k - (x + 1) : ℕ) : ℂ) = s + k := by
    rw [Nat.cast_sub hkx]; push_cast; ring
  rw [← harg, Gamma_add_nat_div_Gamma_eq _ hne]

/-- For `k ≤ x` and `s ∉ ℤ_{\le 0}`, the inversion kernel `Γ(s + k) / Γ(x + s + 1)` equals the
reciprocal ascending Pochhammer polynomial `((s + k)_{x + 1 - k})⁻¹`. -/
theorem Gamma_add_div_Gamma_add_succ_eq_inv_ascPochhammer {k x : ℕ} (hkx : k ≤ x) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    Gamma (s + k) / Gamma ((x : ℂ) + s + 1) =
      ((ascPochhammer ℂ (x + 1 - k)).eval (s + k))⁻¹ := by
  have hne : ∀ m : ℕ, s + (k : ℂ) ≠ -(m : ℂ) := fun m hm ↦
    hs (m + k) (by push_cast; linear_combination hm)
  have harg : s + (k : ℂ) + ((x + 1 - k : ℕ) : ℂ) = (x : ℂ) + s + 1 := by
    rw [Nat.cast_sub (by omega : k ≤ x + 1)]; push_cast; ring
  rw [← inv_div, ← harg, Gamma_add_nat_div_Gamma_eq _ hne]

/-- `s ↦ (Γ(x + s + 1))⁻¹` is entire, hence analytic at every complex number `s`. -/
private lemma analyticAt_inv_Gamma_add_succ (x : ℕ) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (Gamma ((x : ℂ) + z + 1))⁻¹) s :=
  (differentiable_one_div_Gamma.comp
    ((differentiable_const (x : ℂ)).add differentiable_id |>.add_const 1)).analyticAt s

/-- The inversion kernel `s ↦ Γ(s + k) / Γ(x + s + 1)` is meromorphic at every point of `ℂ`. -/
theorem meromorphicAt_Gamma_add_div_Gamma_add_succ (k x : ℕ) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ Gamma (z + k) / Gamma ((x : ℂ) + z + 1)) s := by
  simpa only [div_eq_mul_inv] using
    (meromorphicAt_Gamma_add (k : ℂ) s).fun_mul (analyticAt_inv_Gamma_add_succ x s).meromorphicAt

/-- **Residue of the inversion kernel at a nonpositive integer `-l`**:
for `k, x, l : ℕ`, `Res_{s = -l} (Γ(s + k) / Γ(x + s + 1))` equals
`(-1)^(l - k) / ((l - k)! * (x - l)!)` when `k ≤ l ≤ x`, and `0` otherwise. -/
theorem residue_Gamma_add_div_Gamma_add_succ_neg_nat (k x l : ℕ) :
    TauCeti.Contour.residue (fun s : ℂ ↦ Gamma (s + k) / Gamma ((x : ℂ) + s + 1)) (-(l : ℂ)) =
      if k ≤ l ∧ l ≤ x then
        (-1 : ℂ) ^ (l - k) / (((l - k).factorial : ℂ) * ((x - l).factorial : ℂ))
      else 0 := by
  by_cases hmem : k ≤ l ∧ l ≤ x
  · rw [ite_eq_left hmem]
    rcases hmem with ⟨hkl, hlx⟩
    have hpt : -(l : ℂ) = -((l - k : ℕ) : ℂ) - (k : ℂ) := by rw [Nat.cast_sub hkl]; ring
    have hres := residue_Gamma_add_mul_of_analyticAt (a := (k : ℂ)) (k := l - k)
      (hpt ▸ analyticAt_inv_Gamma_add_succ x (-(l : ℂ)))
    rw [← hpt] at hres
    have hsub : (x : ℂ) + -(l : ℂ) + 1 = ((x - l : ℕ) : ℂ) + 1 := by rw [Nat.cast_sub hlx]; ring
    simpa only [div_eq_mul_inv, hsub, Gamma_nat_eq_factorial, mul_inv, mul_assoc] using hres
  · rw [ite_eq_right hmem]
    rcases lt_or_ge l k with hlk | hkl
    · have hne : ∀ m : ℕ, -(l : ℂ) + (k : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [add_re, neg_re, natCast_re] at hre
        have : (l : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hlk
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hnum : AnalyticAt ℂ (fun s : ℂ ↦ Gamma (s + k)) (-(l : ℂ)) :=
        AnalyticAt.comp (g := Gamma) (f := fun s : ℂ ↦ s + k) (analyticAt_Gamma hne) (by fun_prop)
      simpa only [div_eq_mul_inv] using TauCeti.Contour.residue_eq_zero_of_analyticAt
        (hnum.fun_mul (analyticAt_inv_Gamma_add_succ x _))
    · have hxl : x < l := not_le.mp fun hlx ↦ hmem ⟨hkl, hlx⟩
      rcases le_or_gt (x + 1) k with hxk | hkx
      · have heq : (fun s : ℂ ↦ Gamma (s + k) / Gamma ((x : ℂ) + s + 1)) =ᶠ[𝓝[≠] (-(l : ℂ))]
            fun s : ℂ ↦ (ascPochhammer ℂ (k - (x + 1))).eval ((x : ℂ) + s + 1) := by
          filter_upwards [eventually_ne_neg_nat_nhdsNE (-(l : ℂ))] with s hs
          exact Gamma_add_div_Gamma_add_succ_eq_ascPochhammer hxk hs
        have hpoly : AnalyticAt ℂ
            (fun s : ℂ ↦ (ascPochhammer ℂ (k - (x + 1))).eval ((x : ℂ) + s + 1)) (-(l : ℂ)) :=
          ((ascPochhammer ℂ (k - (x + 1))).differentiable.analyticAt _).comp
            (show AnalyticAt ℂ (fun s : ℂ ↦ (x : ℂ) + s + 1) (-(l : ℂ)) by fun_prop)
        rw [TauCeti.Contour.residue_congr_nhdsNE heq]
        exact TauCeti.Contour.residue_eq_zero_of_analyticAt hpoly
      · have hkx' : k ≤ x := Nat.lt_succ_iff.mp hkx
        have heq : (fun s : ℂ ↦ Gamma (s + k) / Gamma ((x : ℂ) + s + 1)) =ᶠ[𝓝[≠] (-(l : ℂ))]
            fun s : ℂ ↦ ((ascPochhammer ℂ (x + 1 - k)).eval (s + k))⁻¹ := by
          filter_upwards [eventually_ne_neg_nat_nhdsNE (-(l : ℂ))] with s hs
          exact Gamma_add_div_Gamma_add_succ_eq_inv_ascPochhammer hkx' hs
        have hne_poch : (ascPochhammer ℂ (x + 1 - k)).eval (-(l : ℂ) + k) ≠ 0 := by
          rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
          rintro ⟨j, hj, hjk⟩
          have hnat : j + k = l := Nat.cast_injective
            (show ((j + k : ℕ) : ℂ) = (l : ℂ) by push_cast; linear_combination hjk)
          omega
        have hana : AnalyticAt ℂ
            (fun s : ℂ ↦ ((ascPochhammer ℂ (x + 1 - k)).eval (s + k))⁻¹) (-(l : ℂ)) :=
          (((ascPochhammer ℂ (x + 1 - k)).differentiable.analyticAt _).comp
            (show AnalyticAt ℂ (fun s : ℂ ↦ s + k) (-(l : ℂ)) by fun_prop)).inv hne_poch
        rw [TauCeti.Contour.residue_congr_nhdsNE heq]
        exact TauCeti.Contour.residue_eq_zero_of_analyticAt hana

/-- Away from the nonpositive integers, the inversion kernel `s ↦ Γ(s + k) / Γ(x + s + 1)` has
vanishing residue. -/
theorem residue_Gamma_add_div_Gamma_add_succ_of_ne_neg_nat {k x : ℕ} {z : ℂ}
    (hz : ∀ l : ℕ, z ≠ -(l : ℂ)) :
    TauCeti.Contour.residue (fun s : ℂ ↦ Gamma (s + k) / Gamma ((x : ℂ) + s + 1)) z = 0 := by
  have hne : ∀ m : ℕ, z + (k : ℂ) ≠ -(m : ℂ) := fun m hm ↦
    hz (m + k) (by push_cast; linear_combination hm)
  have hnum : AnalyticAt ℂ (fun s : ℂ ↦ Gamma (s + k)) z :=
    AnalyticAt.comp (g := Gamma) (f := fun s : ℂ ↦ s + k) (analyticAt_Gamma hne) (by fun_prop)
  simpa only [div_eq_mul_inv] using
    TauCeti.Contour.residue_eq_zero_of_analyticAt (hnum.fun_mul (analyticAt_inv_Gamma_add_succ x z))

/-- Alternating inverse-factorial identity behind discrete Mellin inversion:
`∑ j ≤ m, (-1)^j / (j! * (m - j)!) = 1` if `m = 0` and `0` otherwise. -/
private lemma sum_alternating_inv_factorial (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ j / ((j.factorial : ℂ) * ((m - j).factorial : ℂ))) =
      if m = 0 then 1 else 0 := by
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hbin : (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (m.choose j : ℂ)) =
      if m = 0 then 1 else 0 := by
    have hpow := add_pow (-1 : ℂ) 1 m
    simp only [neg_add_cancel, one_pow, mul_one] at hpow
    rw [← hpow]
    split_ifs with hm0 <;> simp [hm0]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (-1 : ℂ) ^ j / ((j.factorial : ℂ) * ((m - j).factorial : ℂ)) =
        (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ j * (m.choose j : ℂ)) := fun j hj ↦ by
    have hch : (m.choose j : ℂ) * (j.factorial : ℂ) * ((m - j).factorial : ℂ) =
        (m.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))))]
    calc (-1 : ℂ) ^ j
        = (m.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ j * (m.factorial : ℂ) := by
          rw [mul_right_comm, inv_mul_cancel₀ hm_ne, one_mul]
      _ = (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ j * (m.choose j : ℂ)) *
            ((j.factorial : ℂ) * ((m - j).factorial : ℂ)) := by rw [← hch]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbin]
  split_ifs with hm0 <;> simp [hm0]

/-- **Binomial cancellation for the inversion kernel**: summing the residues of
`s ↦ Γ(s + k) / Γ(x + s + 1)` over the poles `s = -l` (`l ≤ x`) yields the Kronecker delta
`δ_{k, x}`. -/
theorem sum_residue_Gamma_add_div_Gamma_add_succ_neg_nat (k x : ℕ) :
    (∑ l ∈ Finset.range (x + 1),
        TauCeti.Contour.residue (fun s : ℂ ↦ Gamma (s + k) / Gamma ((x : ℂ) + s + 1)) (-(l : ℂ))) =
      if k = x then 1 else 0 := by
  have hrew : (∑ l ∈ Finset.range (x + 1),
        TauCeti.Contour.residue (fun s : ℂ ↦ Gamma (s + k) / Gamma ((x : ℂ) + s + 1)) (-(l : ℂ))) =
      ∑ l ∈ Finset.range (x + 1),
        if k ≤ l then
          (-1 : ℂ) ^ (l - k) / (((l - k).factorial : ℂ) * ((x - l).factorial : ℂ))
        else 0 :=
    Finset.sum_congr rfl fun l hl ↦ by
      have hlx : l ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [residue_Gamma_add_div_Gamma_add_succ_neg_nat]
      simp [hlx]
  rw [hrew]
  rcases lt_or_ge x k with hxk | hkx
  · rw [ite_eq_right (by omega)]
    exact Finset.sum_eq_zero fun l hl ↦
      ite_eq_right (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl); omega)
  · have hfilt : (∑ l ∈ Finset.range (x + 1),
          if k ≤ l then
            (-1 : ℂ) ^ (l - k) / (((l - k).factorial : ℂ) * ((x - l).factorial : ℂ))
          else 0) =
        ∑ j ∈ Finset.range (x - k + 1),
          (-1 : ℂ) ^ j / ((j.factorial : ℂ) * ((x - k - j).factorial : ℂ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun l _ ↦ l - k)
        (fun l hl ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢; omega)
        (fun l₁ hl₁ l₂ hl₂ _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hl₁ hl₂; omega)
        (fun j hj ↦ ⟨j + k, by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega,
          by omega⟩)
        (fun l hl ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hl
          rw [show x - k - (l - k) = x - l by omega])
    rw [hfilt, sum_alternating_inv_factorial (x - k)]
    have hiff : x - k = 0 ↔ k = x := by omega
    simp [hiff]

/-- **Winding-weighted contour integral of the discrete Mellin inversion integrand**:
for any closed piecewise-`C¹` contour `γ` on `[a, b]` avoiding all nonpositive integers,
`(2πi)⁻¹ ∫_γ (ℳ_N f)(s) (Γ(x + 1) / Γ(x + s + 1)) ds` equals the winding-weighted sum of
residues at `s = -l` (`l ≤ x`). -/
theorem discreteMellin_contourIntegral_eq_sum_windingNumber (N : ℕ) (f : ℕ → ℂ) (x : ℕ)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ Set.uIcc a b, ∀ m : ℕ, γ t ≠ -(m : ℂ)) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ t in a..b,
          deriv γ t * (discreteMellin N f (γ t) *
            (Gamma ((x : ℂ) + 1) / Gamma ((x : ℂ) + γ t + 1))) =
      ∑ l ∈ Finset.range (x + 1),
        TauCeti.Contour.windingNumber γ a b (-(l : ℂ)) *
          ∑ k ∈ Finset.range (N + 1),
            if k ≤ l then
              (f k / (k.factorial : ℂ)) * (x.factorial : ℂ) *
                ((-1 : ℂ) ^ (l - k) / (((l - k).factorial : ℂ) * ((x - l).factorial : ℂ)))
            else 0 := by
  classical
  let F : ℂ → ℂ := fun s ↦ discreteMellin N f s * (Gamma ((x : ℂ) + 1) / Gamma ((x : ℂ) + s + 1))
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isBounded.subset_closedBall (0 : ℂ)
  let M : ℕ := max x (⌈max R₀ 0⌉₊ + 1)
  let R : ℝ := (M : ℝ) + 1
  let U : Set ℂ := Metric.ball (0 : ℂ) R
  let S : Finset ℂ := (Finset.range (M + 1)).image (fun l : ℕ ↦ -(l : ℂ))
  have hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U := fun t ht ↦ by
    have hmem : ‖γ t‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ ⟨t, ht, rfl⟩
    have h1 : R₀ ≤ (⌈max R₀ 0⌉₊ : ℝ) := (le_max_left R₀ 0).trans (Nat.le_ceil _)
    have h2 : ((⌈max R₀ 0⌉₊ + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right x _)
    simp only [Nat.cast_add, Nat.cast_one] at h2
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hoffS : ∀ t ∈ Set.uIcc a b, γ t ∉ (↑S : Set ℂ) := fun t ht hmem ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨l, _, hl⟩
    exact hoff t ht l hl.symm
  have hnull : TauCeti.Contour.IsNullHomologous γ a b U :=
    TauCeti.Contour.isNullHomologous_of_starConvex
      ((convex_ball (0 : ℂ) R).starConvex (Metric.mem_ball_self (by positivity))) hγ hclosed hγU
  have hF_diff : DifferentiableOn ℂ F (U \ (↑S : Set ℂ)) := fun s ⟨hsU, hsS⟩ ↦ by
    have hs_ne : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m hm ↦ by
      refine hsS (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, hm.symm⟩))
      rw [Metric.mem_ball, dist_zero_right, hm, norm_neg, norm_natCast] at hsU
      exact Nat.cast_lt.mp (by simpa [R] using hsU : (m : ℝ) < ((M + 1 : ℕ) : ℝ))
    have hden : DifferentiableAt ℂ
        (fun z : ℂ ↦ Gamma ((x : ℂ) + 1) * (Gamma ((x : ℂ) + z + 1))⁻¹) s :=
      (analyticAt_const.mul (analyticAt_inv_Gamma_add_succ x s)).differentiableAt
    have hF_at : DifferentiableAt ℂ F s := by
      simpa only [F, div_eq_mul_inv] using (differentiableAt_discreteMellin N f hs_ne).fun_mul hden
    exact hF_at.differentiableWithinAt
  have hF_mero : ∀ z : ℂ, MeromorphicAt F z := fun z ↦ by
    have hden : AnalyticAt ℂ (fun w : ℂ ↦ Gamma ((x : ℂ) + 1) * (Gamma ((x : ℂ) + w + 1))⁻¹) z :=
      analyticAt_const.mul (analyticAt_inv_Gamma_add_succ x z)
    simpa only [F, div_eq_mul_inv] using
      (meromorphicAt_discreteMellin N f z).fun_mul hden.meromorphicAt
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (f := F) (S := S) (U := U) Metric.isOpen_ball hF_diff (fun s _ _ ↦ hF_mero s)
    hγ hγU hclosed hoffS hnull
  have hdiv : (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ t in a..b, deriv γ t * F (γ t) =
      ∑ s ∈ S, TauCeti.Contour.windingNumber γ a b s * TauCeti.Contour.residue F s := by
    have hsmul : (∫ t in a..b, deriv γ t * F (γ t)) = ∫ t in a..b, deriv γ t • F (γ t) := by
      simp only [smul_eq_mul]
    rw [hsmul, hres_thm, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]),
      one_mul]
  have hresF : ∀ l : ℕ, TauCeti.Contour.residue F (-(l : ℂ)) =
      ∑ k ∈ Finset.range (N + 1),
        ((f k / (k.factorial : ℂ)) * (x.factorial : ℂ)) *
          TauCeti.Contour.residue (fun s : ℂ ↦ Gamma (s + k) / Gamma ((x : ℂ) + s + 1))
            (-(l : ℂ)) := fun l ↦ by
    have hF_sum : F = ∑ k ∈ Finset.range (N + 1), fun s : ℂ ↦
        ((f k / (k.factorial : ℂ)) * (x.factorial : ℂ)) *
          (Gamma (s + k) / Gamma ((x : ℂ) + s + 1)) := by
      ext s
      simp only [F, discreteMellin_apply, Finset.sum_apply, Finset.sum_mul, Gamma_nat_eq_factorial]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hF_sum, TauCeti.Contour.residue_sum _ fun k _ ↦
      MeromorphicAt.fun_mul (MeromorphicAt.const _ _)
        (meromorphicAt_Gamma_add_div_Gamma_add_succ k x _)]
    exact Finset.sum_congr rfl fun k _ ↦ TauCeti.Contour.residue_const_mul _
  have hinj : Set.InjOn (fun l : ℕ ↦ -(l : ℂ)) (Finset.range (M + 1)) := fun _ _ _ _ h ↦
    Nat.cast_injective (neg_inj.mp h)
  change (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ t in a..b, deriv γ t * F (γ t) = _
  rw [hdiv, Finset.sum_image hinj,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left x _)))]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlx : l ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [hresF l]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [residue_Gamma_add_div_Gamma_add_succ_neg_nat]
    by_cases hkl : k ≤ l <;> simp [hkl, hlx]
  · intro l _ hl_not
    have hxl : x < l := by simp only [Finset.mem_range] at hl_not; omega
    rw [hresF l, Finset.sum_eq_zero fun k _ ↦ by
      rw [residue_Gamma_add_div_Gamma_add_succ_neg_nat, ite_eq_right (by omega), mul_zero],
      mul_zero]

/-- **Discrete Mellin inversion (indicator form)**: if `γ` is a closed piecewise-`C¹` contour
avoiding `ℤ_{\le 0}` with winding number `1` around `-l` for every `l ≤ x`, then the inversion
contour integral equals `f x` if `x ≤ N` and `0` otherwise. -/
theorem discreteMellin_inversion_ite (N : ℕ) (f : ℕ → ℂ) (x : ℕ)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ Set.uIcc a b, ∀ m : ℕ, γ t ≠ -(m : ℂ))
    (hwind : ∀ l ≤ x, TauCeti.Contour.windingNumber γ a b (-(l : ℂ)) = 1) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ t in a..b,
          deriv γ t * (discreteMellin N f (γ t) *
            (Gamma ((x : ℂ) + 1) / Gamma ((x : ℂ) + γ t + 1))) =
      if x ≤ N then f x else 0 := by
  rw [discreteMellin_contourIntegral_eq_sum_windingNumber N f x hγ hclosed hoff]
  have h1 : (∑ l ∈ Finset.range (x + 1),
        TauCeti.Contour.windingNumber γ a b (-(l : ℂ)) *
          ∑ k ∈ Finset.range (N + 1),
            if k ≤ l then
              (f k / (k.factorial : ℂ)) * (x.factorial : ℂ) *
                ((-1 : ℂ) ^ (l - k) / (((l - k).factorial : ℂ) * ((x - l).factorial : ℂ)))
            else 0) =
      ∑ l ∈ Finset.range (x + 1), ∑ k ∈ Finset.range (N + 1),
        ((f k / (k.factorial : ℂ)) * (x.factorial : ℂ)) *
          TauCeti.Contour.residue (fun s : ℂ ↦ Gamma (s + k) / Gamma ((x : ℂ) + s + 1))
            (-(l : ℂ)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlx : l ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [hwind l hlx, one_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [residue_Gamma_add_div_Gamma_add_succ_neg_nat]
    by_cases hkl : k ≤ l <;> simp [hkl, hlx]
  rw [h1, Finset.sum_comm]
  have h2 : (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (x + 1),
        ((f k / (k.factorial : ℂ)) * (x.factorial : ℂ)) *
          TauCeti.Contour.residue (fun s : ℂ ↦ Gamma (s + k) / Gamma ((x : ℂ) + s + 1))
            (-(l : ℂ))) =
      ∑ k ∈ Finset.range (N + 1),
        if k = x then (f k / (k.factorial : ℂ)) * (x.factorial : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, sum_residue_Gamma_add_div_Gamma_add_succ_neg_nat]
    split_ifs <;> simp
  rw [h2, Finset.sum_ite_eq']
  by_cases hx : x ≤ N
  · have hmem : x ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hx)
    rw [ite_eq_left hmem, ite_eq_left hx,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x))]
  · have hmem : x ∉ Finset.range (N + 1) := by simp only [Finset.mem_range]; omega
    rw [ite_eq_right hmem, ite_eq_right hx]

/-- **Discrete Mellin Inversion Theorem**: if `γ` is a closed piecewise-`C¹` contour on `[a, b]`
avoiding the nonpositive integers and winding once around every `-l` (`l ≤ x`), then for every
lattice point `x ≤ N`,
`(2πi)⁻¹ ∫_γ (ℳ_N f)(s) (Γ(x + 1) / Γ(x + s + 1)) ds = f x`. -/
theorem discreteMellin_inversion (N : ℕ) (f : ℕ → ℂ) {x : ℕ} (hx : x ≤ N)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ Set.uIcc a b, ∀ m : ℕ, γ t ≠ -(m : ℂ))
    (hwind : ∀ l ≤ x, TauCeti.Contour.windingNumber γ a b (-(l : ℂ)) = 1) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ t in a..b,
          deriv γ t * (discreteMellin N f (γ t) *
            (Gamma ((x : ℂ) + 1) / Gamma ((x : ℂ) + γ t + 1))) = f x := by
  rw [discreteMellin_inversion_ite N f x hγ hclosed hoff hwind, ite_eq_left hx]

/-- Beyond the finite lattice `{0, ..., N}`, the discrete Mellin inversion contour integral
vanishes whenever `γ` winds once around `-l` for all `l ≤ x`. -/
theorem discreteMellin_inversion_of_gt (N : ℕ) (f : ℕ → ℂ) {x : ℕ} (hx : N < x)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ Set.uIcc a b, ∀ m : ℕ, γ t ≠ -(m : ℂ))
    (hwind : ∀ l ≤ x, TauCeti.Contour.windingNumber γ a b (-(l : ℂ)) = 1) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ t in a..b,
          deriv γ t * (discreteMellin N f (γ t) *
            (Gamma ((x : ℂ) + 1) / Gamma ((x : ℂ) + γ t + 1))) = 0 := by
  rw [discreteMellin_inversion_ite N f x hγ hclosed hoff hwind, ite_eq_right (not_le.mpr hx)]

/-- A counterclockwise rectangle boundary with `z.im < 0 < w.im`, `z.re ∉ -ℕ`, and `w.re ∉ -ℕ`
avoids every nonpositive integer `-m`. -/
private lemma rectBoundary_ne_neg_nat {z w : ℂ} (hzim : z.im < 0) (hwim : 0 < w.im)
    (hz_ne : ∀ m : ℕ, z.re ≠ -(m : ℝ)) (hw_ne : ∀ m : ℕ, w.re ≠ -(m : ℝ))
    {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 4) (m : ℕ) :
    rectBoundary z w t ≠ -(m : ℂ) := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
  intro hEq
  rcases le_total t 2 with ht2 | ht2
  · rcases le_total t 1 with ht1 | ht1
    · have him := congrArg Complex.im
        (hEq.symm.trans (rectBoundary_of_mem_Icc_zero_one ⟨ht.1, ht1⟩))
      simp at him; linarith
    · have hre := congrArg Complex.re
        (hEq.symm.trans (rectBoundary_of_mem_Icc_one_two ⟨ht1, ht2⟩))
      simp at hre; exact hw_ne m hre.symm
  · rcases le_total t 3 with ht3 | ht3
    · have him := congrArg Complex.im
        (hEq.symm.trans (rectBoundary_of_mem_Icc_two_three ⟨ht2, ht3⟩))
      simp at him; linarith
    · have hre := congrArg Complex.re
        (hEq.symm.trans (rectBoundary_of_mem_Icc_three_four ⟨ht3, ht.2⟩))
      simp at hre; exact hz_ne m hre.symm

/-- **Rectangular specialization of Discrete Mellin Inversion**: for any counterclockwise rectangle
`Complex.rectBoundary z w` enclosing `[-N, 0]` with `z.re ∉ -ℕ`, `0 < w.re`, `z.im < 0 < w.im`,
the contour integral over `[0, 4]` recovers `f x` for every `x ≤ N`. -/
theorem discreteMellin_inversion_rectBoundary (N : ℕ) (f : ℕ → ℂ) {x : ℕ} (hx : x ≤ N)
    {z w : ℂ} (hz : z.re < -(N : ℝ)) (hz_ne : ∀ m : ℕ, z.re ≠ -(m : ℝ))
    (hw : 0 < w.re) (hzim : z.im < 0) (hwim : 0 < w.im) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ t in (0 : ℝ)..4,
          deriv (rectBoundary z w) t * (discreteMellin N f (rectBoundary z w t) *
            (Gamma ((x : ℂ) + 1) / Gamma ((x : ℂ) + rectBoundary z w t + 1))) = f x := by
  have hw_ne : ∀ m : ℕ, w.re ≠ -(m : ℝ) := fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine discreteMellin_inversion N f hx (isPiecewiseC1On_rectBoundary z w) (by simp)
    (fun t ht m ↦ rectBoundary_ne_neg_nat hzim hwim hz_ne hw_ne ht m) ?_
  intro l hl
  refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
  simp only [mem_reProdIm, neg_re, natCast_re, neg_im, natCast_im, neg_zero, Set.mem_Ioo]
  have hlN : (l : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hl.trans hx)
  exact ⟨⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) l]⟩, hzim, hwim⟩

end DiscreteMellinInversion

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- If `2 * z.re = -(2 * k + 1)` for some `k : ℕ`, then `z.re` is not a nonpositive integer. -/
private lemma re_ne_neg_nat_of_two_mul_eq {z : ℂ} (k : ℕ) (hz : 2 * z.re = -((2 * k + 1 : ℕ) : ℝ))
    (m : ℕ) : z.re ≠ -(m : ℝ) := by
  intro hm
  have h2 : (2 * k + 1 : ℕ) = 2 * m := by
    exact_mod_cast (show ((2 * k + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) by
      push_cast at hz ⊢; linarith)
  omega

/-- **Nontrivial positive witness (`N = 2`)**: on the lattice `{0, 1, 2}` with nontrivial function
`f k = k + 1` and counterclockwise rectangle `[-5/2, 1/2] × [-1, 1]`, discrete Mellin inversion
recovers `f x = x + 1` for every `x ≤ 2` (in particular, `3 ≠ 0` at `x = 2`). -/
theorem discreteMellin_inversion_witness_two :
    let z : ℂ := (-5 / 2 : ℝ) + (-1 : ℝ) * I
    let w : ℂ := (1 / 2 : ℝ) + (1 : ℝ) * I
    let f : ℕ → ℂ := fun k ↦ (k : ℂ) + 1
    (∀ x : ℕ, x ≤ 2 →
      (2 * (Real.pi : ℂ) * I)⁻¹ *
          ∫ t in (0 : ℝ)..4,
            deriv (rectBoundary z w) t * (discreteMellin 2 f (rectBoundary z w t) *
              (Gamma ((x : ℂ) + 1) / Gamma ((x : ℂ) + rectBoundary z w t + 1))) = f x) ∧
      f 2 ≠ 0 := by
  intro z w f
  refine ⟨fun x hx ↦ ?_, by norm_num [f]⟩
  refine discreteMellin_inversion_rectBoundary 2 f hx (by simp [z]; norm_num)
    (re_ne_neg_nat_of_two_mul_eq 2 (by simp [z]; norm_num))
    (by simp [w]) (by simp [z]) (by simp [w])

/-- **Sharpness witness for the lattice bound `x ≤ N`**: for `N = 1`, `f k = 1`, and `x = 2 = N + 1`
with rectangle `[-5/2, 1/2] × [-1, 1]` enclosing `[-2, 0]`, the inversion contour integral equals
`0 ≠ f 2`. -/
theorem discreteMellin_inversion_sharp_beyond_lattice :
    let z : ℂ := (-5 / 2 : ℝ) + (-1 : ℝ) * I
    let w : ℂ := (1 / 2 : ℝ) + (1 : ℝ) * I
    let f : ℕ → ℂ := fun _ ↦ 1
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ t in (0 : ℝ)..4,
          deriv (rectBoundary z w) t * (discreteMellin 1 f (rectBoundary z w t) *
            (Gamma ((2 : ℕ) + 1) / Gamma ((2 : ℕ) + rectBoundary z w t + 1))) = 0 ∧
      (0 : ℂ) ≠ f 2 := by
  intro z w f
  refine ⟨?_, by simp [f]⟩
  have hz_ne : ∀ m : ℕ, z.re ≠ -(m : ℝ) := re_ne_neg_nat_of_two_mul_eq 2 (by simp [z]; norm_num)
  have hw_ne : ∀ m : ℕ, w.re ≠ -(m : ℝ) := fun m hm ↦ by
    simp only [w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero] at hm
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine discreteMellin_inversion_of_gt 1 f (by omega : 1 < 2) (isPiecewiseC1On_rectBoundary z w)
    (by simp) (fun t ht m ↦ rectBoundary_ne_neg_nat (by simp [z]) (by simp [w]) hz_ne hw_ne ht m) ?_
  intro l hl
  refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
  simp only [z, w, mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_zero, add_zero, add_im, mul_im, zero_add, neg_re, natCast_re, neg_im, natCast_im,
    neg_zero, Set.mem_Ioo]
  have hl2 : (l : ℝ) ≤ 2 := by exact_mod_cast hl
  exact ⟨⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) l]⟩, by norm_num, by norm_num⟩

/-- **Sharpness witness for the winding hypothesis**: omitting `0` from the contour via the
rectangle `[-3/2, -1/2] × [-1, 1]` yields `0 ≠ f 0` for `N = 1`, `f k = 1`, and `x = 0`. -/
theorem discreteMellin_inversion_sharp_omitting_zero :
    let z : ℂ := (-3 / 2 : ℝ) + (-1 : ℝ) * I
    let w : ℂ := (-1 / 2 : ℝ) + (1 : ℝ) * I
    let f : ℕ → ℂ := fun _ ↦ 1
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ t in (0 : ℝ)..4,
          deriv (rectBoundary z w) t * (discreteMellin 1 f (rectBoundary z w t) *
            (Gamma ((0 : ℕ) + 1) / Gamma ((0 : ℕ) + rectBoundary z w t + 1))) = 0 ∧
      (0 : ℂ) ≠ f 0 := by
  intro z w f
  refine ⟨?_, by simp [f]⟩
  have hz_ne : ∀ m : ℕ, z.re ≠ -(m : ℝ) := re_ne_neg_nat_of_two_mul_eq 1 (by simp [z]; norm_num)
  have hw_ne : ∀ m : ℕ, w.re ≠ -(m : ℝ) := re_ne_neg_nat_of_two_mul_eq 0 (by simp [w]; norm_num)
  rw [discreteMellin_contourIntegral_eq_sum_windingNumber 1 f 0 (isPiecewiseC1On_rectBoundary z w)
    (by simp) (fun t ht m ↦ rectBoundary_ne_neg_nat (by simp [z]) (by simp [w]) hz_ne hw_ne ht m)]
  have hzero_out : (0 : ℂ) ∉ Rectangle z w := by
    intro hmem
    have hre : (0 : ℝ) ∈ Set.uIcc z.re w.re := hmem.1
    rw [Set.uIcc_of_le (by simp [z, w]; norm_num)] at hre
    simp [w] at hre
    linarith
  have hwind0 : TauCeti.Contour.windingNumber (rectBoundary z w) 0 4 0 = 0 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_zero hzero_out
  simp [hwind0]

end Witnesses

end Complex
