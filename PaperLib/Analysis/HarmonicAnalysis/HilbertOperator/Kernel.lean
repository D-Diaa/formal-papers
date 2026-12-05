/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HilbertOperator.SequenceLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.IntegralOperator.WeightedSchur
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Half-Discrete Integral Operators `L^p(0, ∞) → ℓ^p(ℕ+)`

This module develops bounded half-discrete integral operators acting from `L^p(0, ∞)` (equipped
with `PaperLib.MeasureTheory.posLebesgueMeasure`) into `ℓ^p(ℕ+)`, with applications to weighted
Schur boundedness, domination monotonicity, compactness by tail domination, and dual `L^q(0, ∞)`
regularity of kernel slices:

1. **Measure and predicate API**: `PaperLib.MeasureTheory.posLebesgueMeasure` is Lebesgue measure
   restricted to `Set.Ioi (0 : ℝ)`. `PaperLib.MeasureTheory.IsBoundedLpToEllp` asserts the
   existence of a continuous linear operator
   `T : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)`
   whose coordinates agree with the Bochner integrals `∫ x in Set.Ioi 0, (K x n : 𝕜) * f x` with
   fiberwise integrability; `PaperLib.MeasureTheory.boundedLpToEllp` extracts this unique operator
   with `@[simp]` evaluation `boundedLpToEllp_apply`.
2. **Half-discrete weighted Schur's test**:
   `PaperLib.MeasureTheory.isBoundedLpToEllp_of_weightedSchur` combines
   `MeasureTheory.lintegral_rpow_lintegral_mul_le_weighted` and
   `PaperLib.MeasureTheory.lpCountEquiv` to deduce `IsBoundedLpToEllp 𝕜 p K` and the operator norm
   bound `‖boundedLpToEllp hK‖ ≤ C₁ ^ (1 / q) * C₂ ^ (1 / p)` from weighted row integrals and
   column series.
3. **Domination and compactness**: `IsBoundedLpToEllp.mono` transfers boundedness and operator-norm
   domination under `0 ≤ K₁ x n ≤ K₂ x n`;
   `PaperLib.MeasureTheory.isCompactOperator_boundedLpToEllp_of_tail_domination` shows that uniform
   tail domination `0 ≤ K x n ≤ ε * K₀ x n` for `n > N` implies
   `‖T - (lpTruncCLM N).comp T‖ ≤ ε * ‖T₀‖` and hence compactness of `T`.
4. **Dual slice regularity**: `PaperLib.MeasureTheory.memLp_kernel_of_isBoundedLpToEllp` proves by
   `L^p` duality (`TauCeti.MeasureTheory.Function.Lp.Duality`) that every slice `fun x ↦ K x n` of
   a bounded half-discrete kernel belongs to `L^q(0, ∞)`.

## Main definitions

* `PaperLib.MeasureTheory.posLebesgueMeasure`,
  `PaperLib.MeasureTheory.instSigmaFinitePosLebesgueMeasure`
* `PaperLib.MeasureTheory.IsBoundedLpToEllp`, `PaperLib.MeasureTheory.boundedLpToEllp`

## Main results

* `PaperLib.MeasureTheory.posLebesgueMeasure_def`,
  `PaperLib.MeasureTheory.isBoundedLpToEllp_def`,
  `PaperLib.MeasureTheory.isBoundedLpToEllp_iff`,
  `PaperLib.MeasureTheory.boundedLpToEllp_spec`,
  `PaperLib.MeasureTheory.boundedLpToEllp_unique`,
  `PaperLib.MeasureTheory.eq_boundedLpToEllp`,
  `PaperLib.MeasureTheory.boundedLpToEllp_apply`,
  `PaperLib.MeasureTheory.integrableOn_of_isBoundedLpToEllp`
* `PaperLib.MeasureTheory.isBoundedLpToEllp_of_weightedSchur`
* `PaperLib.MeasureTheory.IsBoundedLpToEllp.mono`,
  `PaperLib.MeasureTheory.norm_sub_lpTruncCLM_comp_boundedLpToEllp_le`,
  `PaperLib.MeasureTheory.isCompactOperator_boundedLpToEllp_of_tail_domination`
* `PaperLib.MeasureTheory.eLpNorm_kernel_le_of_isBoundedLpToEllp`,
  `PaperLib.MeasureTheory.memLp_kernel_of_isBoundedLpToEllp`
* `PaperLib.MeasureTheory.not_isBoundedLpToEllp_const_one`

## References

* I. Schur (1911), *Bemerkungen zur Theorie der beschränkten Bilinearformen mit unendlich vielen
  Veränderlichen*, Journal für die reine und angewandte Mathematik, doi:10.1515/crll.1911.140.1.
* E. F. Beckenbach and R. Bellman (1961), *Inequalities*, Springer-Verlag, Berlin,
  doi:10.1007/978-3-642-64971-4.
* D. S. Mitrinović (1970), *Analytic Inequalities*, Springer-Verlag, Berlin,
  doi:10.1007/978-3-642-99970-3.
* E. M. Stein (1971), *Singular Integrals and Differentiability Properties of Functions*,
  Princeton University Press, doi:10.1515/9781400883882.
* L. Grafakos (2014), *Classical Fourier Analysis*, Springer, doi:10.1007/978-1-4939-1194-3.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Section 1: Positive half-line measure and half-discrete boundedness -/

/-- Lebesgue measure restricted to the positive half-line `(0, ∞)`. -/
def posLebesgueMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

/-- Definitional expansion of `PaperLib.MeasureTheory.posLebesgueMeasure`. -/
theorem posLebesgueMeasure_def :
    posLebesgueMeasure = volume.restrict (Set.Ioi (0 : ℝ)) := by
  rfl

instance instSigmaFinitePosLebesgueMeasure : SigmaFinite posLebesgueMeasure :=
  inferInstanceAs (SigmaFinite (volume.restrict (Set.Ioi (0 : ℝ))))

section BoundedLpToEllp

/-- A real kernel `K : ℝ → ℕ+ → ℝ` defines a bounded half-discrete operator
`L^p(0, ∞) → ℓ^p(ℕ+)` over `𝕜` if there exists a continuous `𝕜`-linear operator
`T : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)`
such that for every `f` and `n : ℕ+`, `x ↦ (K x n : 𝕜) * f x` is integrable on `(0, ∞)` and
`T f n = ∫ x in Set.Ioi 0, (K x n : 𝕜) * f x`. -/
def IsBoundedLpToEllp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (K : ℝ → ℕ+ → ℝ) : Prop :=
  ∃ T : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜]
      lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p),
    ∀ (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+),
      IntegrableOn (fun x ↦ (K x n : 𝕜) * f x) (Set.Ioi 0) ∧
        T f n = ∫ x in Set.Ioi 0, (K x n : 𝕜) * f x

/-- Definitional expansion of `PaperLib.MeasureTheory.IsBoundedLpToEllp`. -/
theorem isBoundedLpToEllp_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (K : ℝ → ℕ+ → ℝ) :
    IsBoundedLpToEllp 𝕜 p K =
      (∃ T : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜]
          lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p),
        ∀ (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+),
          IntegrableOn (fun x ↦ (K x n : 𝕜) * f x) (Set.Ioi 0) ∧
            T f n = ∫ x in Set.Ioi 0, (K x n : 𝕜) * f x) := by
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsBoundedLpToEllp`. -/
theorem isBoundedLpToEllp_iff (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (K : ℝ → ℕ+ → ℝ) :
    IsBoundedLpToEllp 𝕜 p K ↔
      ∃ T : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜]
          lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p),
        ∀ (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+),
          IntegrableOn (fun x ↦ (K x n : 𝕜) * f x) (Set.Ioi 0) ∧
            T f n = ∫ x in Set.Ioi 0, (K x n : 𝕜) * f x := by
  exact Iff.rfl

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {K : ℝ → ℕ+ → ℝ}

/-- The unique continuous linear operator `L^p(0, ∞) → ℓ^p(ℕ+)` witnessing
`IsBoundedLpToEllp 𝕜 p K`. -/
def boundedLpToEllp (hK : IsBoundedLpToEllp 𝕜 p K) :
    Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p) :=
  Classical.choose hK

/-- Defining specification of `PaperLib.MeasureTheory.boundedLpToEllp`. -/
theorem boundedLpToEllp_spec (hK : IsBoundedLpToEllp 𝕜 p K)
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+) :
    IntegrableOn (fun x ↦ (K x n : 𝕜) * f x) (Set.Ioi 0) ∧
      boundedLpToEllp hK f n = ∫ x in Set.Ioi 0, (K x n : 𝕜) * f x :=
  Classical.choose_spec hK f n

/-- Uniqueness of the operator representing a half-discrete kernel `K`. -/
theorem boundedLpToEllp_unique
    {T₁ T₂ : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜]
      lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)}
    (h₁ : ∀ (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+),
      T₁ f n = ∫ x in Set.Ioi 0, (K x n : 𝕜) * f x)
    (h₂ : ∀ (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+),
      T₂ f n = ∫ x in Set.Ioi 0, (K x n : 𝕜) * f x) :
    T₁ = T₂ := by
  ext f n
  exact (h₁ f n).trans (h₂ f n).symm

/-- Any bounded linear operator acting coordinatewise by `∫_{Ioi 0} K(x, n) f(x)` equals
`PaperLib.MeasureTheory.boundedLpToEllp hK`. -/
theorem eq_boundedLpToEllp (hK : IsBoundedLpToEllp 𝕜 p K)
    {T : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜]
      lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)}
    (hT : ∀ (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+),
      T f n = ∫ x in Set.Ioi 0, (K x n : 𝕜) * f x) :
    T = boundedLpToEllp hK :=
  boundedLpToEllp_unique hT fun f n ↦ (boundedLpToEllp_spec hK f n).2

/-- Coordinate evaluation of `PaperLib.MeasureTheory.boundedLpToEllp`. -/
@[simp]
theorem boundedLpToEllp_apply (hK : IsBoundedLpToEllp 𝕜 p K)
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+) :
    boundedLpToEllp hK f n = ∫ x in Set.Ioi 0, (K x n : 𝕜) * f x :=
  (boundedLpToEllp_spec hK f n).2

/-- Fiberwise integrability extracted from `PaperLib.MeasureTheory.IsBoundedLpToEllp`. -/
theorem integrableOn_of_isBoundedLpToEllp (hK : IsBoundedLpToEllp 𝕜 p K)
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+) :
    IntegrableOn (fun x ↦ (K x n : 𝕜) * f x) (Set.Ioi 0) :=
  (boundedLpToEllp_spec hK f n).1

end BoundedLpToEllp

/-! ### Section 2: Half-discrete weighted Schur's test -/

section WeightedSchurHalfDiscrete

private local instance instMeasurableSpacePNatLocal : MeasurableSpace ℕ+ := ⊤

private local instance instMeasurableSingletonClassPNatLocal : MeasurableSingletonClass ℕ+ :=
  ⟨fun _ ↦ trivial⟩

private lemma measurable_uncurry_pnat {K : ℝ → ℕ+ → ℝ}
    (hK : ∀ n : ℕ+, Measurable (fun x ↦ K x n)) :
    Measurable (Function.uncurry fun (n : ℕ+) (x : ℝ) ↦ K x n) := by
  intro s hs
  have heq : (Function.uncurry fun (n : ℕ+) (x : ℝ) ↦ K x n) ⁻¹' s =
      ⋃ n : ℕ+, ({n} : Set ℕ+) ×ˢ ((fun x ↦ K x n) ⁻¹' s) := by
    ext ⟨n, x⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (measurableSet_singleton n).prod (hK n hs)

private lemma ae_posLebesgueMeasure_mem_Ioi :
    ∀ᵐ x ∂posLebesgueMeasure, x ∈ Ioi (0 : ℝ) := by
  rw [posLebesgueMeasure_def]
  exact ae_restrict_mem measurableSet_Ioi

private lemma norm_ofReal_cast {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : 𝕜)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg hr]

/-- **Half-discrete weighted Schur's test**: for `1 < p` with Hölder conjugate `q`, a measurable
nonnegative kernel `K : ℝ → ℕ+ → ℝ`, measurable weights `h₁ : ℝ → ℝ` (positive on `(0, ∞)`) and
`h₂ : ℕ+ → ℝ` (nonnegative), and constants `C₁, C₂ ≥ 0` satisfying the row integral bounds on
`(0, ∞)` and column series bounds on `ℕ+`, `K` defines a bounded half-discrete operator
`L^p(0, ∞) → ℓ^p(ℕ+)` with operator norm at most `C₁ ^ (1 / q) * C₂ ^ (1 / p)`. -/
theorem isBoundedLpToEllp_of_weightedSchur {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hpq : p.HolderConjugate q)
    {K : ℝ → ℕ+ → ℝ} (hK_meas : ∀ n : ℕ+, Measurable (fun x ↦ K x n))
    (hK_nn : ∀ x : ℝ, ∀ n : ℕ+, 0 ≤ K x n)
    {h₁ : ℝ → ℝ} (hh₁_meas : Measurable h₁) (hh₁_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < h₁ x)
    {h₂ : ℕ+ → ℝ} (hh₂_nn : ∀ n : ℕ+, 0 ≤ h₂ n)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrow : ∀ n : ℕ+, IntegrableOn (fun x ↦ K x n * h₁ x ^ q) (Ioi 0) ∧
      ∫ x in Ioi 0, K x n * h₁ x ^ q ≤ C₁ * h₂ n ^ q)
    (hcol : ∀ x ∈ Ioi (0 : ℝ), Summable (fun n : ℕ+ ↦ K x n * h₂ n ^ p) ∧
      ∑' n : ℕ+, K x n * h₂ n ^ p ≤ C₂ * h₁ x ^ p) :
    IsBoundedLpToEllp 𝕜 p K ∧
      ∀ (hK : IsBoundedLpToEllp 𝕜 p K), ‖boundedLpToEllp hK‖ ≤ C₁ ^ (1 / q) * C₂ ^ (1 / p) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hpe_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let K_enn : ℕ+ → ℝ → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (K x n)
  let h₁_enn : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h₁ x)
  let h₂_enn : ℕ+ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (h₂ n)
  have hK_aem : AEMeasurable (Function.uncurry K_enn) (Measure.count.prod posLebesgueMeasure) :=
    (measurable_uncurry_pnat hK_meas).ennreal_ofReal.aemeasurable
  have hh₁_aem : AEMeasurable h₁_enn posLebesgueMeasure := hh₁_meas.ennreal_ofReal.aemeasurable
  have hh₁_pos_ae : ∀ᵐ x ∂posLebesgueMeasure, 0 < h₁_enn x :=
    ae_posLebesgueMeasure_mem_Ioi.mono fun x hx ↦ ENNReal.ofReal_pos.2 (hh₁_pos x hx)
  have hh₁_top_ae : ∀ᵐ x ∂posLebesgueMeasure, h₁_enn x ≠ ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_ne_top
  have hh₂_aem : AEMeasurable h₂_enn Measure.count :=
    (measurable_of_countable h₂_enn).aemeasurable
  have hrow_enn : ∀ᵐ n ∂Measure.count,
      ∫⁻ x, K_enn n x ^ (1 / q * q) * h₁_enn x ^ q ∂posLebesgueMeasure ≤
        ENNReal.ofReal C₁ * h₂_enn n ^ q := by
    refine .of_forall fun n ↦ ?_
    have hq_one : (1 / q * q : ℝ) = 1 := one_div_mul_cancel hq0.ne'
    simp_rw [hq_one, ENNReal.rpow_one]
    obtain ⟨hint, hle⟩ := hrow n
    have heq_integrand :
        (fun x ↦ K_enn n x * h₁_enn x ^ q) =ᵐ[posLebesgueMeasure]
          fun x ↦ ENNReal.ofReal (K x n * h₁ x ^ q) := by
      filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
      have hx_pos := (hh₁_pos x hx).le
      simp only [K_enn, h₁_enn]
      rw [ENNReal.ofReal_rpow_of_nonneg hx_pos hq0.le, ← ENNReal.ofReal_mul (hK_nn x n)]
    have hnn_ae : 0 ≤ᵐ[posLebesgueMeasure] fun x ↦ K x n * h₁ x ^ q := by
      filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
      exact mul_nonneg (hK_nn x n) (Real.rpow_nonneg (hh₁_pos x hx).le q)
    rw [lintegral_congr_ae heq_integrand, posLebesgueMeasure_def,
      ← ofReal_integral_eq_lintegral_ofReal hint (by rwa [← posLebesgueMeasure_def])]
    calc ENNReal.ofReal (∫ x in Ioi 0, K x n * h₁ x ^ q)
        ≤ ENNReal.ofReal (C₁ * h₂ n ^ q) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal C₁ * h₂_enn n ^ q := by
          rw [ENNReal.ofReal_mul hC₁, ENNReal.ofReal_rpow_of_nonneg (hh₂_nn n) hq0.le]
  have hcol_enn : ∀ᵐ x ∂posLebesgueMeasure,
      ∫⁻ n, K_enn n x ^ (1 / p * p) * h₂_enn n ^ p ∂Measure.count ≤
        ENNReal.ofReal C₂ * h₁_enn x ^ p := by
    filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
    have hp_one : (1 / p * p : ℝ) = 1 := one_div_mul_cancel hp0.ne'
    simp_rw [hp_one, ENNReal.rpow_one]
    rw [lintegral_count]
    obtain ⟨hsum, hle⟩ := hcol x hx
    have heq_term (n : ℕ+) :
        K_enn n x * h₂_enn n ^ p = ENNReal.ofReal (K x n * h₂ n ^ p) := by
      simp only [K_enn, h₂_enn]
      rw [ENNReal.ofReal_rpow_of_nonneg (hh₂_nn n) hp0.le, ← ENNReal.ofReal_mul (hK_nn x n)]
    simp_rw [heq_term]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hK_nn x n)
      (Real.rpow_nonneg (hh₂_nn n) p)) hsum]
    calc ENNReal.ofReal (∑' n : ℕ+, K x n * h₂ n ^ p)
        ≤ ENNReal.ofReal (C₂ * h₁ x ^ p) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal C₂ * h₁_enn x ^ p := by
          rw [ENNReal.ofReal_mul hC₂, ENNReal.ofReal_rpow_of_nonneg (hh₁_pos x hx).le hp0.le]
  have hδ : 1 / q + 1 / p = 1 := by
    simpa only [one_div, add_comm] using hpq.inv_add_inv_eq_one
  let C : ℝ := C₁ ^ (1 / q) * C₂ ^ (1 / p)
  have hC_nn : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hC₁ _) (Real.rpow_nonneg hC₂ _)
  have hC_enn :
      (ENNReal.ofReal C₁) ^ (1 / q) * (ENNReal.ofReal C₂) ^ (1 / p) = ENNReal.ofReal C := by
    dsimp only [C]
    rw [ENNReal.ofReal_rpow_of_nonneg hC₁ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hC₂ (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hC₁ _)]
  have hschur (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
      (∫⁻ n : ℕ+, (∫⁻ x, K_enn n x * ‖f x‖ₑ ∂posLebesgueMeasure) ^ p ∂Measure.count) ^ (1 / p) ≤
        ENNReal.ofReal C * ‖f‖ₑ := by
    have hf_aem : AEMeasurable (fun x ↦ ‖f x‖ₑ) posLebesgueMeasure :=
      (Lp.aestronglyMeasurable f).eNorm
    have hbound := lintegral_rpow_lintegral_mul_le_weighted hK_aem hp hpq le_rfl
      (by positivity) (by positivity) hδ hh₁_aem hh₁_pos_ae hh₁_top_ae hh₂_aem
      hrow_enn hcol_enn hf_aem
    have hnorm : (∫⁻ x, ‖f x‖ₑ ^ p ∂posLebesgueMeasure) ^ (1 / p) = ‖f‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 hpe_top
        (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp0.le]
    simpa only [hC_enn, hnorm] using hbound
  have hint_f (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+) :
      IntegrableOn (fun x ↦ (K x n : 𝕜) * f x) (Ioi 0) := by
    have hfin_prod :
        (∫⁻ n' : ℕ+, (∫⁻ x, K_enn n' x * ‖f x‖ₑ ∂posLebesgueMeasure) ^ p ∂Measure.count) ^
          (1 / p) < ∞ :=
      (hschur f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)
    have hsum_lt : ∑' n' : ℕ+, (∫⁻ x, K_enn n' x * ‖f x‖ₑ ∂posLebesgueMeasure) ^ p < ∞ := by
      rwa [lintegral_count, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp0)] at hfin_prod
    have hterm_lt : (∫⁻ x, K_enn n x * ‖f x‖ₑ ∂posLebesgueMeasure) ^ p < ∞ :=
      (le_tsum _ n).trans_lt hsum_lt
    have hF_lt : ∫⁻ x, K_enn n x * ‖f x‖ₑ ∂posLebesgueMeasure < ∞ :=
      (ENNReal.rpow_lt_top_iff_of_pos hp0).1 hterm_lt
    have hmeas : AEStronglyMeasurable (fun x ↦ (K x n : 𝕜) * f x) posLebesgueMeasure :=
      (RCLike.continuous_ofReal.measurable.comp (hK_meas n)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)
    refine ⟨by rwa [← posLebesgueMeasure_def], ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← posLebesgueMeasure_def]
    have heq : (fun x ↦ ‖(K x n : 𝕜) * f x‖ₑ) = fun x ↦ K_enn n x * ‖f x‖ₑ := by
      ext x
      rw [eNorm_mul, norm_ofReal_cast (hK_nn x n)]
    rwa [heq]
  have hmem_count (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
      MemLp (fun n : ℕ+ ↦ ∫ x in Ioi 0, (K x n : 𝕜) * f x) (ENNReal.ofReal p) Measure.count := by
    rw [memLp_iff, eLpNorm_count_eq_tsum hpe0 hpe_top, ENNReal.toReal_ofReal hp0.le]
    have hmono :
        (∑' n : ℕ+, ‖∫ x in Ioi 0, (K x n : 𝕜) * f x‖ₑ ^ p) ^ (1 / p) ≤
          (∫⁻ n : ℕ+, (∫⁻ x, K_enn n x * ‖f x‖ₑ ∂posLebesgueMeasure) ^ p ∂Measure.count) ^
            (1 / p) := by
      rw [lintegral_count]
      refine ENNReal.rpow_le_rpow (_root_.tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow ?_ hp0.le)
        (by positivity)
      rw [← posLebesgueMeasure_def]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun x ↦ ?_)
      rw [eNorm_mul, norm_ofReal_cast (hK_nn x n)]
    exact (hmono.trans (hschur f)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)
  let T₀ : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜]
      Lp 𝕜 (ENNReal.ofReal p) Measure.count :=
    LinearMap.mkContinuous
      { toFun f := (hmem_count f).toLp (fun n : ℕ+ ↦ ∫ x in Ioi 0, (K x n : 𝕜) * f x)
        map_add' f g := by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ (Measure.ae_count_iff.2 fun n ↦ ?_)
          rw [Pi.add_apply, ← integral_add (hint_f f n) (hint_f g n), ← posLebesgueMeasure_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f g] with x hx
          rw [hx, Pi.add_apply, mul_add]
        map_smul' c f := by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ (Measure.ae_count_iff.2 fun n ↦ ?_)
          rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul, ← posLebesgueMeasure_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c f] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
      C fun f ↦ by
        refine (Lp.norm_toLp _ (hmem_count f)).trans_le
          (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC_nn (norm_nonneg f)) ?_)
        rw [ENNReal.ofReal_mul hC_nn, ofReal_norm, eLpNorm_count_eq_tsum hpe0 hpe_top,
          ENNReal.toReal_ofReal hp0.le]
        calc (∑' n : ℕ+, ‖∫ x in Ioi 0, (K x n : 𝕜) * f x‖ₑ ^ p) ^ (1 / p)
            ≤ (∫⁻ n : ℕ+, (∫⁻ x, K_enn n x * ‖f x‖ₑ ∂posLebesgueMeasure) ^ p ∂Measure.count) ^
                (1 / p) := by
              rw [lintegral_count]
              refine ENNReal.rpow_le_rpow (_root_.tsum_le_tsum fun n ↦
                ENNReal.rpow_le_rpow ?_ hp0.le) (by positivity)
              rw [← posLebesgueMeasure_def]
              refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun x ↦ ?_)
              rw [eNorm_mul, norm_ofReal_cast (hK_nn x n)]
          _ ≤ ENNReal.ofReal C * ‖f‖ₑ := hschur f
  let E := lpCountEquiv 𝕜 (ENNReal.ofReal p) (ι := ℕ+)
  let T : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜]
      lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p) :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.comp T₀
  have hT_spec (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+) :
      IntegrableOn (fun x ↦ (K x n : 𝕜) * f x) (Ioi 0) ∧
        T f n = ∫ x in Ioi 0, (K x n : 𝕜) * f x := by
    refine ⟨hint_f f n, ?_⟩
    change E (T₀ f) n = _
    rw [lpCountEquiv_apply]
    exact Measure.ae_count_iff.1 ((hmem_count f).coeFn_toLp) n
  have hIs : IsBoundedLpToEllp 𝕜 p K := ⟨T, hT_spec⟩
  refine ⟨hIs, fun hK ↦ ?_⟩
  rw [← eq_boundedLpToEllp hK fun f n ↦ (hT_spec f n).2]
  refine ContinuousLinearMap.opNorm_le_bound T hC_nn fun f ↦ ?_
  change ‖E (T₀ f)‖ ≤ C * ‖f‖
  rw [E.norm_map]
  have hT₀ : ‖T₀‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC_nn _
  exact (T₀.le_opNorm f).trans (mul_le_mul_of_nonneg_right hT₀ (norm_nonneg f))

end WeightedSchurHalfDiscrete

/-! ### Section 3: Domination, compactness by tail domination, and dual slice regularity -/

section DominationAndRegularity

private lemma abs_Lp_memLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
    MemLp (fun x ↦ (‖f x‖ : 𝕜)) (ENNReal.ofReal p) posLebesgueMeasure := by
  rw [memLp_iff]
  have hmeas : AEStronglyMeasurable (fun x ↦ (‖f x‖ : 𝕜)) posLebesgueMeasure :=
    RCLike.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm
  have hle : eLpNorm (fun x ↦ (‖f x‖ : 𝕜)) (ENNReal.ofReal p) posLebesgueMeasure ≤
      eLpNorm (⇑f) (ENNReal.ofReal p) posLebesgueMeasure := by
    refine eLpNorm_mono_eNorm hmeas fun x ↦ ?_
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), ofReal_norm]
  exact hle.trans_lt (Lp.eLpNorm_lt_top f)

private lemma norm_abs_Lp_eq {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
    ‖(abs_Lp_memLp f).toLp (fun x ↦ (‖f x‖ : 𝕜))‖ = ‖f‖ := by
  rw [Lp.norm_toLp _ (abs_Lp_memLp f), Lp.norm_def]
  congr 1
  have hmeas : AEStronglyMeasurable (fun x ↦ (‖f x‖ : 𝕜)) posLebesgueMeasure :=
    RCLike.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm
  refine le_antisymm ?_ ?_
  · refine eLpNorm_mono_eNorm hmeas fun x ↦ ?_
    simp only [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), le_rfl]
  · refine eLpNorm_mono_eNorm (Lp.aestronglyMeasurable f) fun x ↦ ?_
    simp only [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), le_rfl]

private lemma integrableOn_mul_abs_Lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {K : ℝ → ℕ+ → ℝ} (hK : IsBoundedLpToEllp 𝕜 p K)
    (hK_nn : ∀ x ∈ Ioi (0 : ℝ), ∀ n : ℕ+, 0 ≤ K x n)
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+) :
    IntegrableOn (fun x ↦ K x n * ‖f x‖) (Ioi 0) := by
  let f_abs := (abs_Lp_memLp f).toLp (fun x ↦ (‖f x‖ : 𝕜))
  have hint := integrableOn_of_isBoundedLpToEllp hK f_abs n
  have h_ae : (fun x ↦ (K x n : 𝕜) * f_abs x) =ᵐ[posLebesgueMeasure]
      fun x ↦ ((K x n * ‖f x‖ : ℝ) : 𝕜) := by
    filter_upwards [(abs_Lp_memLp f).coeFn_toLp] with x hx
    rw [hx]
    simp [RCLike.ofReal_mul]
  dsimp only [IntegrableOn] at hint ⊢
  rw [← posLebesgueMeasure_def] at hint ⊢
  have hnorm : Integrable (fun x ↦ ‖((K x n * ‖f x‖ : ℝ) : 𝕜)‖) posLebesgueMeasure :=
    (hint.congr h_ae).norm
  refine hnorm.congr ?_
  filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
  rw [RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg (hK_nn x hx n) (norm_nonneg _))]

private lemma integral_mul_abs_Lp_eq_norm {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {K : ℝ → ℕ+ → ℝ} (hK : IsBoundedLpToEllp 𝕜 p K)
    (hK_nn : ∀ x ∈ Ioi (0 : ℝ), ∀ n : ℕ+, 0 ≤ K x n)
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+) :
    ∫ x in Ioi 0, K x n * ‖f x‖ =
      ‖boundedLpToEllp hK ((abs_Lp_memLp f).toLp (fun x ↦ (‖f x‖ : 𝕜))) n‖ := by
  let f_abs := (abs_Lp_memLp f).toLp (fun x ↦ (‖f x‖ : 𝕜))
  rw [boundedLpToEllp_apply]
  have h_ae : (fun x ↦ (K x n : 𝕜) * f_abs x) =ᵐ[posLebesgueMeasure]
      fun x ↦ ((K x n * ‖f x‖ : ℝ) : 𝕜) := by
    filter_upwards [(abs_Lp_memLp f).coeFn_toLp] with x hx
    rw [hx]
    simp [RCLike.ofReal_mul]
  rw [← posLebesgueMeasure_def]
  rw [integral_congr_ae h_ae, integral_ofReal, RCLike.norm_ofReal, abs_of_nonneg]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
  exact mul_nonneg (hK_nn x hx n) (norm_nonneg _)

/-- **Domination monotonicity** for half-discrete kernels: if `0 ≤ K₁ x n ≤ K₂ x n` on `(0, ∞)`
and `K₂` is bounded `L^p(0, ∞) → ℓ^p(ℕ+)`, then `K₁` is also bounded with operator norm at most
that of `K₂`. -/
theorem IsBoundedLpToEllp.mono {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {K₁ K₂ : ℝ → ℕ+ → ℝ} (hK₂ : IsBoundedLpToEllp 𝕜 p K₂)
    (hK₁_meas : ∀ n : ℕ+, Measurable (fun x ↦ K₁ x n))
    (hK_le : ∀ x ∈ Ioi (0 : ℝ), ∀ n : ℕ+, 0 ≤ K₁ x n ∧ K₁ x n ≤ K₂ x n) :
    IsBoundedLpToEllp 𝕜 p K₁ ∧
      ∀ (hK₁ : IsBoundedLpToEllp 𝕜 p K₁), ‖boundedLpToEllp hK₁‖ ≤ ‖boundedLpToEllp hK₂‖ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
    exact (zero_lt_one.trans_le h).ne'
  have hK₂_nn : ∀ x ∈ Ioi (0 : ℝ), ∀ n : ℕ+, 0 ≤ K₂ x n := fun x hx n ↦
    (hK_le x hx n).1.trans (hK_le x hx n).2
  have hint₁ (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+) :
      IntegrableOn (fun x ↦ (K₁ x n : 𝕜) * f x) (Ioi 0) := by
    let f_abs := (abs_Lp_memLp f).toLp (fun x ↦ (‖f x‖ : 𝕜))
    have hint₂ := integrableOn_of_isBoundedLpToEllp hK₂ f_abs n
    have hmeas : AEStronglyMeasurable (fun x ↦ (K₁ x n : 𝕜) * f x) posLebesgueMeasure :=
      (RCLike.continuous_ofReal.measurable.comp (hK₁_meas n)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)
    dsimp only [IntegrableOn] at hint₂ ⊢
    rw [← posLebesgueMeasure_def] at hint₂ ⊢
    refine hint₂.mono hmeas ?_
    filter_upwards [ae_posLebesgueMeasure_mem_Ioi, (abs_Lp_memLp f).coeFn_toLp] with x hx hfx
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hK_le x hx n).1,
      norm_mul, hfx, RCLike.norm_ofReal, abs_of_nonneg (hK₂_nn x hx n),
      RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hK_le x hx n).2 (norm_nonneg _)
  have hcoord_norm (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+) :
      ‖∫ x in Ioi 0, (K₁ x n : 𝕜) * f x‖ ≤
        ‖boundedLpToEllp hK₂ ((abs_Lp_memLp f).toLp (fun x ↦ (‖f x‖ : 𝕜))) n‖ := by
    let f_abs := (abs_Lp_memLp f).toLp (fun x ↦ (‖f x‖ : 𝕜))
    have hint₂_abs : IntegrableOn (fun x ↦ K₂ x n * ‖f x‖) (Ioi 0) :=
      integrableOn_mul_abs_Lp hK₂ hK₂_nn f n
    have hnorm₁ : IntegrableOn (fun x ↦ K₁ x n * ‖f x‖) (Ioi 0) := by
      have hn := (hint₁ f n).norm
      have h_ae : (fun x ↦ ‖(K₁ x n : 𝕜) * f x‖) =ᵐ[posLebesgueMeasure]
          fun x ↦ K₁ x n * ‖f x‖ := by
        filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hK_le x hx n).1]
      dsimp only [IntegrableOn] at hn ⊢
      rw [← posLebesgueMeasure_def] at hn ⊢
      exact hn.congr h_ae
    calc ‖∫ x in Ioi 0, (K₁ x n : 𝕜) * f x‖
        ≤ ∫ x in Ioi 0, ‖(K₁ x n : 𝕜) * f x‖ := norm_integral_le_integral_norm _
      _ = ∫ x in Ioi 0, K₁ x n * ‖f x‖ := by
          rw [← posLebesgueMeasure_def]
          refine integral_congr_ae ?_
          filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hK_le x hx n).1]
      _ ≤ ∫ x in Ioi 0, K₂ x n * ‖f x‖ := by
          rw [← posLebesgueMeasure_def]
          refine integral_mono_ae hnorm₁ hint₂_abs ?_
          filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
          exact mul_le_mul_of_nonneg_right (hK_le x hx n).2 (norm_nonneg _)
      _ = ‖boundedLpToEllp hK₂ f_abs n‖ := integral_mul_abs_Lp_eq_norm hK₂ hK₂_nn f n
  have hmem (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
      Memℓp (fun n : ℕ+ ↦ ∫ x in Ioi 0, (K₁ x n : 𝕜) * f x) (ENNReal.ofReal p) :=
    (lp.memℓp (boundedLpToEllp hK₂ ((abs_Lp_memLp f).toLp (fun x ↦ (‖f x‖ : 𝕜))))).mono'
      (hcoord_norm f)
  let T₁ : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜]
      lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p) :=
    LinearMap.mkContinuous
      { toFun f := ⟨fun n ↦ ∫ x in Ioi 0, (K₁ x n : 𝕜) * f x, hmem f⟩
        map_add' f g := by
          ext n
          change ∫ x in Ioi 0, (K₁ x n : 𝕜) * (f + g) x =
            (∫ x in Ioi 0, (K₁ x n : 𝕜) * f x) + ∫ x in Ioi 0, (K₁ x n : 𝕜) * g x
          rw [← integral_add (hint₁ f n) (hint₁ g n), ← posLebesgueMeasure_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f g] with x hx
          rw [hx, Pi.add_apply, mul_add]
        map_smul' c f := by
          ext n
          change ∫ x in Ioi 0, (K₁ x n : 𝕜) * (c • f) x =
            c * ∫ x in Ioi 0, (K₁ x n : 𝕜) * f x
          rw [← integral_const_mul, ← posLebesgueMeasure_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c f] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
      ‖boundedLpToEllp hK₂‖ fun f ↦ by
        let f_abs := (abs_Lp_memLp f).toLp (fun x ↦ (‖f x‖ : 𝕜))
        calc ‖(⟨fun n ↦ ∫ x in Ioi 0, (K₁ x n : 𝕜) * f x, hmem f⟩ :
                lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))‖
            ≤ ‖boundedLpToEllp hK₂ f_abs‖ := lp.norm_mono hp0 (hcoord_norm f)
          _ ≤ ‖boundedLpToEllp hK₂‖ * ‖f_abs‖ := (boundedLpToEllp hK₂).le_opNorm f_abs
          _ = ‖boundedLpToEllp hK₂‖ * ‖f‖ := by rw [norm_abs_Lp_eq f]
  have hT₁_eq (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) (n : ℕ+) :
      T₁ f n = ∫ x in Ioi 0, (K₁ x n : 𝕜) * f x := rfl
  have hIs : IsBoundedLpToEllp 𝕜 p K₁ := ⟨T₁, fun f n ↦ ⟨hint₁ f n, hT₁_eq f n⟩⟩
  refine ⟨hIs, fun hK₁ ↦ ?_⟩
  rw [← eq_boundedLpToEllp hK₁ hT₁_eq]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- **Quantitative tail-domination estimate**: if `0 ≤ K x n ≤ ε * K₀ x n` on `(0, ∞)` for
`n > N` where `K₀` is bounded `L^p(0, ∞) → ℓ^p(ℕ+)`, then
`‖T - (lpTruncCLM 𝕜 (ENNReal.ofReal p) N).comp T‖ ≤ ε * ‖T₀‖`. -/
theorem norm_sub_lpTruncCLM_comp_boundedLpToEllp_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {K K₀ : ℝ → ℕ+ → ℝ}
    (hK : IsBoundedLpToEllp 𝕜 p K) (hK₀ : IsBoundedLpToEllp 𝕜 p K₀)
    {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ)
    (hK_nn : ∀ x ∈ Ioi (0 : ℝ), ∀ n : ℕ+, N < (n : ℕ) → 0 ≤ K x n ∧ K x n ≤ ε * K₀ x n) :
    ‖boundedLpToEllp hK - (lpTruncCLM 𝕜 (ENNReal.ofReal p) N).comp (boundedLpToEllp hK)‖ ≤
      ε * ‖boundedLpToEllp hK₀‖ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
    exact (zero_lt_one.trans_le h).ne'
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε (norm_nonneg _)) fun f ↦ ?_
  let f_abs := (abs_Lp_memLp f).toLp (fun x ↦ (‖f x‖ : 𝕜))
  have hcoord (n : ℕ+) :
      ‖(boundedLpToEllp hK f - lpTruncCLM 𝕜 (ENNReal.ofReal p) N (boundedLpToEllp hK f)) n‖ ≤
        ‖(ε : 𝕜) • boundedLpToEllp hK₀ f_abs n‖ := by
    rw [lp.coeFn_sub, Pi.sub_apply, lpTruncCLM_apply]
    by_cases hn : (n : ℕ) ≤ N
    · simp only [hn, ↓reduceIte, sub_self, norm_zero]
      exact norm_nonneg _
    · have hn_gt : N < (n : ℕ) := Nat.lt_of_not_le hn
      simp only [hn, ↓reduceIte, sub_zero]
      rw [boundedLpToEllp_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hε]
      rcases eq_or_lt_of_le hε with rfl | hε_pos
      · have hzero : (fun x ↦ (K x n : 𝕜) * f x) =ᵐ[posLebesgueMeasure] 0 := by
          filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
          have h0 : K x n = 0 := le_antisymm (by simpa using (hK_nn x hx n hn_gt).2)
            (hK_nn x hx n hn_gt).1
          simp [h0]
        rw [← posLebesgueMeasure_def, integral_congr_ae hzero]
        simp only [Pi.zero_apply, integral_zero, norm_zero, zero_mul, le_rfl]
      · have hK₀_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ K₀ x n := fun x hx ↦
          nonneg_of_mul_nonneg_right ((hK_nn x hx n hn_gt).1.trans (hK_nn x hx n hn_gt).2) hε_pos
        have hint_Knorm : IntegrableOn (fun x ↦ K x n * ‖f x‖) (Ioi 0) := by
          have hn := (integrableOn_of_isBoundedLpToEllp hK f n).norm
          have h_ae : (fun x ↦ ‖(K x n : 𝕜) * f x‖) =ᵐ[posLebesgueMeasure]
              fun x ↦ K x n * ‖f x‖ := by
            filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
            rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hK_nn x hx n hn_gt).1]
          dsimp only [IntegrableOn] at hn ⊢
          rw [← posLebesgueMeasure_def] at hn ⊢
          exact hn.congr h_ae
        have hint_K₀ : IntegrableOn (fun x ↦ ε * (K₀ x n * ‖f x‖)) (Ioi 0) := by
          have hint₂ := integrableOn_of_isBoundedLpToEllp hK₀ f_abs n
          have h_ae : (fun x ↦ (K₀ x n : 𝕜) * f_abs x) =ᵐ[posLebesgueMeasure]
              fun x ↦ ((K₀ x n * ‖f x‖ : ℝ) : 𝕜) := by
            filter_upwards [(abs_Lp_memLp f).coeFn_toLp] with x hx
            rw [hx]; simp [RCLike.ofReal_mul]
          dsimp only [IntegrableOn] at hint₂ ⊢
          rw [← posLebesgueMeasure_def] at hint₂ ⊢
          have hnorm := ((hint₂.congr h_ae).norm).const_mul ε
          refine hnorm.congr ?_
          filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
          rw [RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg (hK₀_nn x hx) (norm_nonneg _))]
        have hK₀_eq : ∫ x in Ioi 0, K₀ x n * ‖f x‖ = ‖boundedLpToEllp hK₀ f_abs n‖ := by
          rw [boundedLpToEllp_apply]
          have h_ae : (fun x ↦ (K₀ x n : 𝕜) * f_abs x) =ᵐ[posLebesgueMeasure]
              fun x ↦ ((K₀ x n * ‖f x‖ : ℝ) : 𝕜) := by
            filter_upwards [(abs_Lp_memLp f).coeFn_toLp] with x hx
            rw [hx]; simp [RCLike.ofReal_mul]
          rw [← posLebesgueMeasure_def, integral_congr_ae h_ae, integral_ofReal,
            RCLike.norm_ofReal, abs_of_nonneg]
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
          exact mul_nonneg (hK₀_nn x hx) (norm_nonneg _)
        calc ‖∫ x in Ioi 0, (K x n : 𝕜) * f x‖
            ≤ ∫ x in Ioi 0, ‖(K x n : 𝕜) * f x‖ := norm_integral_le_integral_norm _
          _ = ∫ x in Ioi 0, K x n * ‖f x‖ := by
              rw [← posLebesgueMeasure_def]
              refine integral_congr_ae ?_
              filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
              rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hK_nn x hx n hn_gt).1]
          _ ≤ ∫ x in Ioi 0, ε * (K₀ x n * ‖f x‖) := by
              rw [← posLebesgueMeasure_def]
              refine integral_mono_ae hint_Knorm hint_K₀ ?_
              filter_upwards [ae_posLebesgueMeasure_mem_Ioi] with x hx
              calc K x n * ‖f x‖ ≤ (ε * K₀ x n) * ‖f x‖ :=
                    mul_le_mul_of_nonneg_right (hK_nn x hx n hn_gt).2 (norm_nonneg _)
                _ = ε * (K₀ x n * ‖f x‖) := by ring
          _ = ε * ∫ x in Ioi 0, K₀ x n * ‖f x‖ := integral_const_mul _ _
          _ = ε * ‖boundedLpToEllp hK₀ f_abs n‖ := by rw [hK₀_eq]
  calc ‖(boundedLpToEllp hK - (lpTruncCLM 𝕜 (ENNReal.ofReal p) N).comp (boundedLpToEllp hK)) f‖
      ≤ ‖(ε : 𝕜) • boundedLpToEllp hK₀ f_abs‖ := by
        refine lp.norm_mono hp0 fun n ↦ ?_
        rw [sub_apply, ContinuousLinearMap.comp_apply]
        simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hcoord n
    _ = ε * ‖boundedLpToEllp hK₀ f_abs‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hε]
    _ ≤ ε * (‖boundedLpToEllp hK₀‖ * ‖f_abs‖) := by
        gcongr
        exact (boundedLpToEllp hK₀).le_opNorm f_abs
    _ = ε * ‖boundedLpToEllp hK₀‖ * ‖f‖ := by rw [norm_abs_Lp_eq f, mul_assoc]

/-- **Compactness by tail domination**: if `K` is bounded `L^p(0, ∞) → ℓ^p(ℕ+)` and for every
`ε > 0` there exists `N : ℕ` such that `0 ≤ K x n ≤ ε * K₀ x n` on `(0, ∞)` for `n > N` where
`K₀` is bounded `L^p(0, ∞) → ℓ^p(ℕ+)`, then `PaperLib.MeasureTheory.boundedLpToEllp hK` is a
compact operator. -/
theorem isCompactOperator_boundedLpToEllp_of_tail_domination {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {K K₀ : ℝ → ℕ+ → ℝ}
    (hK : IsBoundedLpToEllp 𝕜 p K) (hK₀ : IsBoundedLpToEllp 𝕜 p K₀)
    (htail : ∀ ε > 0, ∃ N : ℕ,
      ∀ x ∈ Ioi (0 : ℝ), ∀ n : ℕ+, N < (n : ℕ) → 0 ≤ K x n ∧ K x n ≤ ε * K₀ x n) :
    IsCompactOperator (boundedLpToEllp hK) := by
  refine isCompactOperator_of_forall_norm_sub_lpTruncCLM_le 𝕜 (ENNReal.ofReal p)
    (boundedLpToEllp hK) fun η hη ↦ ?_
  let ε : ℝ := η / (‖boundedLpToEllp hK₀‖ + 1)
  have hε : 0 < ε := div_pos hη (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)
  obtain ⟨N, hN⟩ := htail ε hε
  refine ⟨N, (norm_sub_lpTruncCLM_comp_boundedLpToEllp_le hK hK₀ hε.le N hN).trans ?_⟩
  calc ε * ‖boundedLpToEllp hK₀‖
      ≤ ε * (‖boundedLpToEllp hK₀‖ + 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
    _ = η := div_mul_cancel₀ η (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one).ne'

private lemma holderConjugate_ennreal_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos, ← ENNReal.ofReal_inv_of_pos hpq.pos,
    ← ENNReal.ofReal_add (by have := hpq.symm.pos; positivity) (by have := hpq.pos; positivity),
    hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

/-- Dual `L^q(0, ∞)` seminorm bound for every slice `fun x ↦ K x n` of a bounded half-discrete
kernel operator. -/
theorem eLpNorm_kernel_le_of_isBoundedLpToEllp {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hpq : p.HolderConjugate q)
    {K : ℝ → ℕ+ → ℝ} (hK : IsBoundedLpToEllp 𝕜 p K)
    (hK_meas : ∀ n : ℕ+, Measurable (fun x ↦ K x n)) (n : ℕ+) :
    eLpNorm (fun x ↦ K x n) (ENNReal.ofReal q) posLebesgueMeasure ≤ ‖boundedLpToEllp hK‖ₑ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hpq.pos).ne'
  let h : ℝ → 𝕜 := fun x ↦ (K x n : 𝕜)
  have hh_meas : AEStronglyMeasurable h posLebesgueMeasure :=
    (RCLike.continuous_ofReal.measurable.comp (hK_meas n)).aestronglyMeasurable
  have := holderConjugate_ennreal_ofReal hpq
  have hbound : eLpNorm h (ENNReal.ofReal q) posLebesgueMeasure ≤ ‖boundedLpToEllp hK‖ₑ := by
    refine hh_meas.eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := 𝕜) (H := 𝕜)
      (q' := ENNReal.ofReal p) ENNReal.ofReal_ne_top
      fun g s hs_fin hg_supp hg_top ↦ ?_
    have hg_mem : MemLp g (ENNReal.ofReal p) posLebesgueMeasure :=
      hg_top.mono_exponent_of_measure_support_ne_top hg_supp hs_fin le_top
    let f := hg_mem.toLp g
    have hint_eq : ∫ x, ⟪h x, g x⟫_𝕜 ∂posLebesgueMeasure =
        ∫ x in Ioi 0, (K x n : 𝕜) * f x := by
      have hcongr : ∫ x, ⟪h x, g x⟫_𝕜 ∂posLebesgueMeasure =
          ∫ x, (K x n : 𝕜) * f x ∂posLebesgueMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply]
        simp [h, RCLike.conj_ofReal, mul_comm]
      rw [hcongr]
      exact congrArg (fun μ ↦ ∫ x, (K x n : 𝕜) * f x ∂μ) posLebesgueMeasure_def
    rw [hint_eq, ← boundedLpToEllp_apply hK f n]
    calc ‖boundedLpToEllp hK f n‖ₑ
        ≤ ‖boundedLpToEllp hK f‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm hp0 _ n)
      _ ≤ ‖boundedLpToEllp hK‖ₑ * ‖f‖ₑ := (boundedLpToEllp hK).le_opENorm f
      _ = ‖boundedLpToEllp hK‖ₑ * eLpNorm g (ENNReal.ofReal p) posLebesgueMeasure := by
          rw [Lp.eNorm_toLp hg_mem]
  have heq_norm : eLpNorm (fun x ↦ K x n) (ENNReal.ofReal q) posLebesgueMeasure =
      eLpNorm h (ENNReal.ofReal q) posLebesgueMeasure := by
    refine le_antisymm ?_ ?_
    · refine eLpNorm_mono_eNorm (hK_meas n).aestronglyMeasurable fun x ↦ ?_
      simp only [h, ← ofReal_norm, RCLike.norm_ofReal, Real.norm_eq_abs, le_rfl]
    · refine eLpNorm_mono_eNorm hh_meas fun x ↦ ?_
      simp only [h, ← ofReal_norm, RCLike.norm_ofReal, Real.norm_eq_abs, le_rfl]
  rwa [heq_norm]

/-- **Dual slice regularity**: if `1 < p`, `p.HolderConjugate q`, and `K` induces a bounded
half-discrete operator `L^p(0, ∞) → ℓ^p(ℕ+)`, then every slice `fun x ↦ K x n` belongs to
`MemLp _ (ENNReal.ofReal q) posLebesgueMeasure`. -/
theorem memLp_kernel_of_isBoundedLpToEllp {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (_hp : 1 < p) (hpq : p.HolderConjugate q)
    {K : ℝ → ℕ+ → ℝ} (hK : IsBoundedLpToEllp 𝕜 p K)
    (hK_meas : ∀ n : ℕ+, Measurable (fun x ↦ K x n))
    (_hK_nn : ∀ x : ℝ, ∀ n : ℕ+, 0 ≤ K x n) (n : ℕ+) :
    MemLp (fun x ↦ K x n) (ENNReal.ofReal q) posLebesgueMeasure := by
  rw [memLp_iff]
  exact (eLpNorm_kernel_le_of_isBoundedLpToEllp hpq hK hK_meas n).trans_lt eNorm_lt_top

end DominationAndRegularity

/-! ### Section 4: Positive and negative witnesses -/

section Witnesses

private local instance instFactOneLeOfRealTwo : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) :=
  ⟨by norm_num⟩

-- Positive witness: the kernel `K(x, n) = 1_{(0, 1)}(x) * 4^{-n}` defines a bounded,
-- compact half-discrete operator `L^2(0, ∞) → ℓ^2(ℕ+)` via weighted Schur's test and tail
-- domination against `K₀(x, n) = 1_{(0, 1)}(x) * 2^{-n}`.
example (𝕜 : Type*) [RCLike 𝕜] :
    let K : ℝ → ℕ+ → ℝ := fun x n ↦
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (4 : ℝ)⁻¹ ^ (n : ℕ)) x
    IsBoundedLpToEllp 𝕜 2 K ∧
      ∀ (hK : IsBoundedLpToEllp 𝕜 2 K), IsCompactOperator (boundedLpToEllp hK) := by
  intro K
  have h2_conj : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  let K₀ : ℝ → ℕ+ → ℝ := fun x n ↦
    (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)⁻¹ ^ (n : ℕ)) x
  have h_aux (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
      IsBoundedLpToEllp 𝕜 2
        (fun x n ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ r ^ (n : ℕ)) x) := by
    let Kr : ℝ → ℕ+ → ℝ := fun x n ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ r ^ (n : ℕ)) x
    have hKr_meas : ∀ n : ℕ+, Measurable (fun x ↦ Kr x n) := fun n ↦
      measurable_const.indicator measurableSet_Ioo
    have hKr_nn : ∀ x (n : ℕ+), 0 ≤ Kr x n := fun x n ↦ by
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · simp only [Kr, Set.indicator_of_mem hx]
        positivity
      · simp only [Kr, Set.indicator_of_notMem hx, le_rfl]
    have hrow (n : ℕ+) : IntegrableOn (fun x ↦ Kr x n * (1 : ℝ) ^ (2 : ℝ)) (Ioi 0) ∧
        ∫ x in Ioi 0, Kr x n * (1 : ℝ) ^ (2 : ℝ) ≤ 1 * (r ^ ((n : ℝ) / 2)) ^ (2 : ℝ) := by
      simp only [Real.one_rpow, mul_one, one_mul]
      have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi 0 := fun _ hx ↦ hx.1
      have heq : (Ioi (0 : ℝ)).indicator (Kr · n) = (Ioo (0 : ℝ) 1).indicator
          (fun _ ↦ r ^ (n : ℕ)) := by
        ext x
        by_cases hx : x ∈ Ioo (0 : ℝ) 1
        · simp [Kr, hx, hsub hx]
        · by_cases hx' : x ∈ Ioi (0 : ℝ) <;> simp [Kr, hx, hx']
      have hint : IntegrableOn (Kr · n) (Ioi 0) := by
        rw [← integrable_indicator_iff measurableSet_Ioi, heq,
          integrable_indicator_iff measurableSet_Ioo]
        exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
      refine ⟨hint, ?_⟩
      rw [← integral_indicator measurableSet_Ioi, heq, integral_indicator measurableSet_Ioo,
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_mul, ← Real.rpow_mul hr0,
        div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    have hcol (x : ℝ) (_hx : x ∈ Ioi (0 : ℝ)) :
        Summable (fun n : ℕ+ ↦ Kr x n * (r ^ ((n : ℝ) / 2)) ^ (2 : ℝ)) ∧
          ∑' n : ℕ+, Kr x n * (r ^ ((n : ℝ) / 2)) ^ (2 : ℝ) ≤
            (1 - r)⁻¹ * (1 : ℝ) ^ (2 : ℝ) := by
      have hpow (n : ℕ+) : (r ^ ((n : ℝ) / 2)) ^ (2 : ℝ) = r ^ (n : ℕ) := by
        rw [← Real.rpow_mul hr0, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      simp_rw [hpow]
      have hr2_lt : r ^ 2 < 1 := by
        rw [sq]
        nlinarith [mul_nonneg hr0 hr0]
      have hgeom : Summable (fun n : ℕ+ ↦ r ^ (n : ℕ) * r ^ (n : ℕ)) := by
        have hnat : Summable fun m : ℕ ↦ r ^ m * r ^ m :=
          (summable_geometric_of_lt_one (by positivity) hr2_lt).congr fun m ↦ by
            rw [← pow_two, ← pow_mul, mul_comm 2 m, pow_mul]
        exact hnat.comp_injective Subtype.val_injective
      have hsum : Summable (fun n : ℕ+ ↦ Kr x n * r ^ (n : ℕ)) := by
        refine hgeom.of_nonneg_of_le (fun n ↦ mul_nonneg (hKr_nn x n) (by positivity)) fun n ↦ ?_
        by_cases hx : x ∈ Ioo (0 : ℝ) 1
        · simp only [Kr, Set.indicator_of_mem hx, le_rfl]
        · simp only [Kr, Set.indicator_of_notMem hx, zero_mul]
          positivity
      refine ⟨hsum, ?_⟩
      simp only [Real.one_rpow, mul_one]
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · have hle : ∀ n : ℕ+, Kr x n * r ^ (n : ℕ) ≤ r ^ (n : ℕ) := fun n ↦ by
          simp only [Kr, Set.indicator_of_mem hx]
          have h1 : r ^ (n : ℕ) ≤ 1 := pow_le_one₀ hr0 hr1.le
          exact mul_le_of_le_one_left (pow_nonneg hr0 _) h1
        have hgeom1 : Summable (fun n : ℕ+ ↦ r ^ (n : ℕ)) :=
          (summable_geometric_of_lt_one hr0 hr1).comp_injective Subtype.val_injective
        refine (hsum.tsum_le_tsum hle hgeom1).trans ?_
        let e : ℕ+ ≃ ℕ :=
          { toFun n := (n : ℕ) - 1
            invFun := Nat.succPNat
            left_inv n := Subtype.ext (by
              change (n : ℕ) - 1 + 1 = (n : ℕ)
              have := n.pos
              omega)
            right_inv k := by simp [Nat.succPNat] }
        rw [← e.symm.tsum_eq fun n : ℕ+ ↦ r ^ (n : ℕ)]
        have hval : ∑' k : ℕ, r ^ ((e.symm k : ℕ+) : ℕ) = r * (1 - r)⁻¹ := by
          have heq : (fun k : ℕ ↦ r ^ ((e.symm k : ℕ+) : ℕ)) = fun k : ℕ ↦ r * r ^ k := by
            ext k
            change r ^ (k + 1) = _
            rw [pow_succ']
          rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
        rw [hval]
        exact mul_le_of_le_one_left (inv_nonneg.2 (sub_nonneg.2 hr1.le)) hr1.le
      · simp only [Kr, Set.indicator_of_notMem hx, zero_mul, tsum_zero]
        exact inv_nonneg.2 (sub_nonneg.2 hr1.le)
    exact (isBoundedLpToEllp_of_weightedSchur (𝕜 := 𝕜) (p := 2) (q := 2) (by norm_num) h2_conj
      hKr_meas hKr_nn measurable_const (fun _ _ ↦ zero_lt_one) (fun _ ↦ by positivity) zero_le_one
      (inv_nonneg.2 (sub_nonneg.2 hr1.le)) hrow hcol).1
  have hK : IsBoundedLpToEllp 𝕜 2 K := h_aux (4 : ℝ)⁻¹ (by positivity) (by norm_num)
  have hK₀ : IsBoundedLpToEllp 𝕜 2 K₀ := h_aux (2 : ℝ)⁻¹ (by positivity) (by norm_num)
  refine ⟨hK, fun hK' ↦ isCompactOperator_boundedLpToEllp_of_tail_domination hK' hK₀ ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨N, fun x _ n hn ↦ ?_⟩
  by_cases hx' : x ∈ Ioo (0 : ℝ) 1
  · simp only [K, K₀, Set.indicator_of_mem hx']
    refine ⟨by positivity, ?_⟩
    have h4 : (4 : ℝ)⁻¹ ^ (n : ℕ) = (2 : ℝ)⁻¹ ^ (n : ℕ) * (2 : ℝ)⁻¹ ^ (n : ℕ) := by
      rw [← mul_pow]; norm_num
    have hpow_le : (2 : ℝ)⁻¹ ^ (n : ℕ) ≤ ε :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) hn.le).trans hN.le
    rw [h4]
    exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  · simp [K, K₀, hx']

/-- Negative witness: the constant kernel `K(x, n) = 1` does not belong to `L^q(0, ∞)`, hence
cannot satisfy `IsBoundedLpToEllp 𝕜 p (fun _ _ ↦ 1)` for any `1 < p`. -/
theorem not_isBoundedLpToEllp_const_one (𝕜 : Type*) [RCLike 𝕜] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ¬ IsBoundedLpToEllp 𝕜 p (fun _ _ ↦ 1) := by
  intro hK
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hmem := memLp_kernel_of_isBoundedLpToEllp hp hpq hK (fun _ ↦ measurable_const)
    (fun _ _ ↦ zero_le_one) 1
  have hq_pos : 0 < q := hpq.symm.pos
  have hqe0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  have hvol : posLebesgueMeasure (univ : Set ℝ) = ∞ := by
    rw [posLebesgueMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioi]
  have hμ0 : posLebesgueMeasure ≠ 0 := by
    intro h0
    rw [h0] at hvol
    simp at hvol
  rw [memLp_iff, eLpNorm_const (1 : ℝ) hqe0 hμ0, hvol, ENNReal.toReal_ofReal hq_pos.le,
    ENNReal.top_rpow_of_pos (one_div_pos.2 hq_pos), ENNReal.mul_top (by simp)] at hmem
  exact lt_irrefl ∞ hmem

end Witnesses

end PaperLib.MeasureTheory
