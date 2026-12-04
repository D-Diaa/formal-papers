module

public import PaperLib.MeasureTheory.Function.MaximalRearrangement
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Convex.Continuous

/-!
# Hardy–Littlewood–Pólya–Chong Convex Integral Majorization

For arbitrary measure spaces `(α, μ)` and `(β, ν)` and nonnegative measurable functions `f : α → ℝ`
and `g : β → ℝ`, Hardy–Littlewood–Pólya submajorization
`Submajorizes (fun x ↦ ENNReal.ofReal (f x)) μ (fun y ↦ ENNReal.ofReal (g y)) ν` is equivalent by
Chong–Rice level-truncation duality (`MeasureTheory.submajorizes_iff_forall_lintegral_sub_le`) to
`∫⁻ x, (ENNReal.ofReal (f x) - c) ∂μ ≤ ∫⁻ y, (ENNReal.ofReal (g y) - c) ∂ν` for all `c : ℝ≥0∞`.

Building on `PaperLib.MeasureTheory.Function.MaximalRearrangement`, this module proves the
convex integral majorization theorem of Karamata, Hardy–Littlewood–Pólya, and Chong (1974):

1. **Monotone convex functions on `[0, ∞)` and dyadic step-slope approximation**: any `Φ : ℝ → ℝ`
   with `MonotoneOn Φ (Set.Ici 0)`, `ConvexOn ℝ (Set.Ici 0) Φ`, and `Φ 0 = 0` is nonnegative and
   continuous on `Set.Ici 0`, extends continuously by `0` on `(-∞, 0]`, and is the monotone
   pointwise limit on `[0, ∞)` of explicit dyadic hinge sums `dyadicConvexApprox Φ n` (primitives
   of the piecewise-constant lower slope functions `dyadicLowerSlope Φ n`).
2. **Cross-space convex integral majorization**: `Submajorizes` transfers
   `∫⁻ x, ENNReal.ofReal (Φ (f x)) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (Φ (g y)) ∂ν` across arbitrary
   measure spaces, together with Bochner integrability (`Submajorizes.integrable_comp_convex`),
   Bochner integral comparison (`Submajorizes.integral_comp_convex_le`), and `r`-th power
   specializations (`1 ≤ r`) for `ℝ≥0∞`-valued and real-valued functions.
3. **Antitone profiles on `(0, ∞)` and Chong's theorem**: any antitone function on `(0, ∞)` agrees
   almost everywhere on `(0, ∞)` with its decreasing rearrangement under restricted Lebesgue
   measure, yielding Chong's majorization principle on `(0, ∞)` and `[0, ∞)`.
4. **Sharpness and non-vacuity witnesses**: positive strict witness (`Φ u = u ^ 2`), concavity
   reversal (`Φ u = Real.sqrt u`), and failure without `Φ 0 = 0` (`Φ u = u + 1`).

## Main declarations

* `MeasureTheory.convexOn_Ici_nonneg`, `MeasureTheory.convexOn_Ici_le_mul_of_mem_Icc`,
  `MeasureTheory.convexOn_Ici_continuousWithinAt_zero`, `MeasureTheory.convexOn_Ici_continuousOn`,
  `MeasureTheory.convexOn_Ici_continuous_ite`, `MeasureTheory.convexOn_Ici_measurable_subtype`,
  `MeasureTheory.convexOn_Ici_aestronglyMeasurable_comp`.
* `MeasureTheory.dyadicSlope`, `MeasureTheory.dyadicSlopeJump`,
  `MeasureTheory.dyadicLowerSlope`, `MeasureTheory.dyadicConvexApprox`,
  `MeasureTheory.setIntegral_Ioc_dyadicLowerSlope_eq_dyadicConvexApprox`,
  `MeasureTheory.ofReal_dyadicConvexApprox`, `MeasureTheory.dyadicConvexApprox_mono`,
  `MeasureTheory.dyadicConvexApprox_le`, `MeasureTheory.tendsto_dyadicConvexApprox`,
  `MeasureTheory.iSup_ofReal_dyadicConvexApprox`.
* `MeasureTheory.Submajorizes.lintegral_ofReal_comp_convex_le`,
  `MeasureTheory.Submajorizes.integrable_comp_convex`,
  `MeasureTheory.Submajorizes.integral_comp_convex_le`,
  `MeasureTheory.Submajorizes.lintegral_rpow_le`, `MeasureTheory.Submajorizes.integrable_rpow`,
  `MeasureTheory.Submajorizes.integral_rpow_le`.
* `MeasureTheory.Measure.decreasingRearrangement_le_of_antitoneOn_Ioi`,
  `MeasureTheory.Measure.le_decreasingRearrangement_of_antitoneOn_Ioi`,
  `MeasureTheory.Measure.decreasingRearrangement_ae_eq_of_antitoneOn_Ioi`,
  `MeasureTheory.Measure.setLIntegral_Ioc_decreasingRearrangement_eq_of_antitoneOn_Ioi`,
  `MeasureTheory.Measure.decreasingRearrangement_ofReal_le_of_antitoneOn_Ioi`,
  `MeasureTheory.Measure.ofReal_le_decreasingRearrangement_of_antitoneOn_Ioi`,
  `MeasureTheory.Measure.decreasingRearrangement_ofReal_ae_eq_of_antitoneOn_Ioi`,
  `MeasureTheory.Measure.setLIntegral_Ioc_decreasingRearrangement_ofReal_eq_of_antitoneOn_Ioi`,
  `MeasureTheory.Measure.setLIntegral_Ioc_le_lintegral_decreasingRearrangement`,
  `MeasureTheory.lintegral_comp_convex_le_of_antitoneOn_Ioi`,
  `MeasureTheory.integrableOn_comp_convex_of_antitoneOn_Ici`,
  `MeasureTheory.integral_comp_convex_le_of_antitoneOn_Ici`,
  `MeasureTheory.integrableOn_comp_convex_of_antitoneOn_Ioi`,
  `MeasureTheory.integral_comp_convex_le_of_antitoneOn_Ioi`.
* `MeasureTheory.convexMajorizationWitnessF`, `MeasureTheory.convexMajorizationWitnessG`,
  `MeasureTheory.integral_convexMajorizationWitnessF_sq_lt_witnessG`,
  `MeasureTheory.not_convexOn_sqrt_Ici`,
  `MeasureTheory.integral_sqrt_convexMajorizationWitnessG_lt_witnessF`,
  `MeasureTheory.submajorizes_const_one_Ioc_two_const_two_Ioc_one`,
  `MeasureTheory.integral_add_one_const_two_Ioc_one_lt_const_one_Ioc_two`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### Regularity and Measurability of Monotone Convex Functions on `[0, ∞)` -/

section MonotoneConvex

/-- A monotone function `Φ : ℝ → ℝ` on `Set.Ici 0` with `Φ 0 = 0` is nonnegative on `[0, ∞)`. -/
theorem convexOn_Ici_nonneg {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_zero : Φ 0 = 0)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Φ u :=
  hΦ_zero ▸ hΦ_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu

/-- A convex function `Φ : ℝ → ℝ` on `Set.Ici 0` with `Φ 0 = 0` is bounded above by `u * Φ 1` on
`[0, 1]`. -/
theorem convexOn_Ici_le_mul_of_mem_Icc {Φ : ℝ → ℝ} (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ)
    (hΦ_zero : Φ 0 = 0) {u : ℝ} (hu : u ∈ Icc 0 1) : Φ u ≤ u * Φ 1 := by
  have h := hΦ_cvx.2 (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) (sub_nonneg.2 hu.2) hu.1
    (sub_add_cancel 1 u)
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, sub_add_cancel, hΦ_zero] using h

/-- A monotone convex function `Φ : ℝ → ℝ` on `Set.Ici 0` with `Φ 0 = 0` is right-continuous at
`0`. -/
theorem convexOn_Ici_continuousWithinAt_zero {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (hΦ_zero : Φ 0 = 0) : ContinuousWithinAt Φ (Ici 0) 0 := by
  have h_le : ∀ᶠ u in 𝓝[Ici (0 : ℝ)] 0, (0 : ℝ) ≤ Φ u :=
    eventually_nhdsWithin_of_forall fun _ hu ↦ convexOn_Ici_nonneg hΦ_mono hΦ_zero hu
  have h_ge : ∀ᶠ u in 𝓝[Ici (0 : ℝ)] 0, Φ u ≤ u * Φ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with u h0 h1
    exact convexOn_Ici_le_mul_of_mem_Icc hΦ_cvx hΦ_zero ⟨h0, h1.le⟩
  have h_lim : Tendsto (fun u : ℝ ↦ u * Φ 1) (𝓝[Ici 0] 0) (𝓝 (Φ 0)) := by
    rw [hΦ_zero]
    simpa only [zero_mul] using
      (Tendsto.mul continuousWithinAt_id continuousWithinAt_const :
        Tendsto (fun u : ℝ ↦ u * Φ 1) (𝓝[Ici 0] 0) (𝓝 (0 * Φ 1)))
  have h_zero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[Ici 0] 0) (𝓝 (Φ 0)) := by
    rw [hΦ_zero]; exact tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_zero h_lim h_le h_ge

/-- Any monotone convex function `Φ : ℝ → ℝ` on `Set.Ici 0` with `Φ 0 = 0` is continuous on
`Set.Ici 0`. -/
theorem convexOn_Ici_continuousOn {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (hΦ_zero : Φ 0 = 0) : ContinuousOn Φ (Ici 0) :=
  hΦ_cvx.continuousOn_Ici (convexOn_Ici_continuousWithinAt_zero hΦ_mono hΦ_cvx hΦ_zero)

/-- Extending `Φ` by `0` on `(-∞, 0)` gives a globally continuous function on `ℝ`. -/
theorem convexOn_Ici_continuous_ite {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (hΦ_zero : Φ 0 = 0) :
    Continuous (fun u : ℝ ↦ if 0 ≤ u then Φ u else 0) := by
  have hIci : ContinuousOn (fun u : ℝ ↦ if 0 ≤ u then Φ u else 0) (Ici 0) :=
    (convexOn_Ici_continuousOn hΦ_mono hΦ_cvx hΦ_zero).congr
      fun _ hu ↦ ite_eq_left_iff.2 fun h ↦ (h hu).elim
  have hIic : ContinuousOn (fun u : ℝ ↦ if 0 ≤ u then Φ u else 0) (Iic 0) :=
    ContinuousOn.congr (f := fun _ : ℝ ↦ (0 : ℝ)) continuousOn_const fun u (hu : u ≤ 0) ↦ by
      rcases hu.eq_or_lt with rfl | hlt
      · simp [hΦ_zero]
      · simp [not_le.2 hlt]
  have huniv : Ici (0 : ℝ) ∪ Iic 0 = univ := by ext u; simp
  rw [← continuousOn_univ, ← huniv]
  exact hIci.union_of_isClosed hIic isClosed_Ici isClosed_Iic

/-- Borel measurability on `Set.Ici 0` (as a subtype) of a monotone convex function `Φ` vanishing at
`0`. -/
theorem convexOn_Ici_measurable_subtype {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (hΦ_zero : Φ 0 = 0) :
    Measurable (fun u : Ici (0 : ℝ) ↦ Φ u) :=
  (continuousOn_iff_continuous_domRestrict.1
    (convexOn_Ici_continuousOn hΦ_mono hΦ_cvx hΦ_zero)).measurable

/-- Composition with a monotone convex function `Φ` on `Set.Ici 0` vanishing at `0` preserves
almost-everywhere strong measurability for `μ`-a.e. nonnegative measurable functions `f : α → ℝ`. -/
theorem convexOn_Ici_aestronglyMeasurable_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f) {Φ : ℝ → ℝ}
    (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (hΦ_zero : Φ 0 = 0) :
    AEStronglyMeasurable (fun x ↦ Φ (f x)) μ :=
  ((convexOn_Ici_continuous_ite hΦ_mono hΦ_cvx hΦ_zero).measurable.comp_aemeasurable
    hf).aestronglyMeasurable.congr (hf0.mono fun _ hx ↦ ite_eq_left_iff.2 fun h ↦ (h hx).elim)

end MonotoneConvex

/-! ### Dyadic Step-Slope Approximation from Below -/

section DyadicApproximation

/-- The `k`-th dyadic secant slope of `Φ : ℝ → ℝ` at level `n : ℕ` over `[k/2^n, (k+1)/2^n]`. -/
def dyadicSlope (Φ : ℝ → ℝ) (n k : ℕ) : ℝ :=
  (Φ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - Φ ((k : ℝ) / (2 : ℝ) ^ n)) * (2 : ℝ) ^ n

/-- Definitional unfolding of `MeasureTheory.dyadicSlope`. -/
theorem dyadicSlope_def (Φ : ℝ → ℝ) (n k : ℕ) :
    dyadicSlope Φ n k =
      (Φ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - Φ ((k : ℝ) / (2 : ℝ) ^ n)) * (2 : ℝ) ^ n :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.dyadicSlope`. -/
@[simp, grind =] theorem dyadicSlope_apply (Φ : ℝ → ℝ) (n k : ℕ) :
    dyadicSlope Φ n k =
      (Φ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - Φ ((k : ℝ) / (2 : ℝ) ^ n)) * (2 : ℝ) ^ n :=
  (rfl)

/-- The slope jump coefficient `a_{n, k}` at dyadic node `k / 2^n` (`k ≥ 1`). -/
def dyadicSlopeJump (Φ : ℝ → ℝ) (n k : ℕ) : ℝ :=
  if k = 1 then dyadicSlope Φ n 0 else dyadicSlope Φ n (k - 1) - dyadicSlope Φ n (k - 2)

/-- Definitional unfolding of `MeasureTheory.dyadicSlopeJump`. -/
theorem dyadicSlopeJump_def (Φ : ℝ → ℝ) (n k : ℕ) :
    dyadicSlopeJump Φ n k =
      if k = 1 then dyadicSlope Φ n 0 else dyadicSlope Φ n (k - 1) - dyadicSlope Φ n (k - 2) :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.dyadicSlopeJump`. -/
@[simp, grind =] theorem dyadicSlopeJump_apply (Φ : ℝ → ℝ) (n k : ℕ) :
    dyadicSlopeJump Φ n k =
      if k = 1 then dyadicSlope Φ n 0 else dyadicSlope Φ n (k - 1) - dyadicSlope Φ n (k - 2) :=
  (rfl)

/-- Piecewise-constant lower slope approximation to the right derivative of `Φ` at scale `n`. -/
def dyadicLowerSlope (Φ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
    dyadicSlopeJump Φ n k * (Ici ((k : ℝ) / (2 : ℝ) ^ n)).indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `MeasureTheory.dyadicLowerSlope`. -/
theorem dyadicLowerSlope_def (Φ : ℝ → ℝ) (n : ℕ) :
    dyadicLowerSlope Φ n = fun x ↦ ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
      dyadicSlopeJump Φ n k * (Ici ((k : ℝ) / (2 : ℝ) ^ n)).indicator (fun _ ↦ (1 : ℝ)) x :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.dyadicLowerSlope`. -/
@[simp, grind =] theorem dyadicLowerSlope_apply (Φ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    dyadicLowerSlope Φ n x = ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
      dyadicSlopeJump Φ n k * (Ici ((k : ℝ) / (2 : ℝ) ^ n)).indicator (fun _ ↦ (1 : ℝ)) x :=
  (rfl)

/-- Explicit dyadic convex hinge approximation from below to `Φ`:
`dyadicConvexApprox Φ n u = ∑ k ∈ Finset.Icc 1 (n * 2 ^ n), a_{n, k} * max (u - k / 2 ^ n) 0`. -/
def dyadicConvexApprox (Φ : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
    dyadicSlopeJump Φ n k * max (u - (k : ℝ) / (2 : ℝ) ^ n) 0

/-- Definitional unfolding of `MeasureTheory.dyadicConvexApprox`. -/
theorem dyadicConvexApprox_def (Φ : ℝ → ℝ) (n : ℕ) :
    dyadicConvexApprox Φ n = fun u ↦ ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
      dyadicSlopeJump Φ n k * max (u - (k : ℝ) / (2 : ℝ) ^ n) 0 :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.dyadicConvexApprox`. -/
@[simp, grind =] theorem dyadicConvexApprox_apply (Φ : ℝ → ℝ) (n : ℕ) (u : ℝ) :
    dyadicConvexApprox Φ n u = ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
      dyadicSlopeJump Φ n k * max (u - (k : ℝ) / (2 : ℝ) ^ n) 0 :=
  (rfl)

private def shiftedDyadicSlope (Φ : ℝ → ℝ) (n j : ℕ) : ℝ :=
  if j = 0 then 0 else dyadicSlope Φ n (j - 1)

private lemma dyadicSlopeJump_eq_sub_shifted (Φ : ℝ → ℝ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    dyadicSlopeJump Φ n k = shiftedDyadicSlope Φ n k - shiftedDyadicSlope Φ n (k - 1) := by
  rw [dyadicSlopeJump_apply]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · simp [shiftedDyadicSlope]
  · have hsub : k - 1 - 1 = k - 2 := by omega
    have hk0 : k ≠ 0 := (zero_lt_one.trans hgt).ne'
    have hk1 : k - 1 ≠ 0 := by omega
    rw [ite_eq_right_iff.2 (fun h ↦ (hgt.ne' h).elim), shiftedDyadicSlope,
      ite_eq_right_iff.2 (fun h ↦ (hk0 h).elim), shiftedDyadicSlope,
      ite_eq_right_iff.2 (fun h ↦ (hk1 h).elim), hsub]

private lemma dyadicGrid_lt_succ (n k : ℕ) :
    (k : ℝ) / (2 : ℝ) ^ n < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  rw [div_lt_div_iff_of_pos_right (by positivity)]; push_cast; linarith

private lemma dyadicSlope_eq_div (Φ : ℝ → ℝ) (n k : ℕ) :
    dyadicSlope Φ n k =
      (Φ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - Φ ((k : ℝ) / (2 : ℝ) ^ n)) /
        (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n) := by
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hdiff : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    push_cast; field_simp; ring
  rw [dyadicSlope_apply, hdiff, div_inv_eq_mul]

/-- All dyadic secant slopes of a monotone function on `Set.Ici 0` are nonnegative. -/
theorem dyadicSlope_nonneg {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0)) (n k : ℕ) :
    0 ≤ dyadicSlope Φ n k := by
  rw [dyadicSlope_apply]
  exact mul_nonneg (sub_nonneg.2 (hΦ_mono (mem_Ici.2 (by positivity))
    (mem_Ici.2 (by positivity)) (dyadicGrid_lt_succ n k).le)) (by positivity)

/-- The dyadic secant slopes of a convex function on `Set.Ici 0` are monotone nondecreasing. -/
theorem monotone_dyadicSlope {Φ : ℝ → ℝ} (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (n : ℕ) :
    Monotone (dyadicSlope Φ n) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [dyadicSlope_eq_div, dyadicSlope_eq_div]
  exact hΦ_cvx.slope_mono_adjacent (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity))
    (dyadicGrid_lt_succ n k) (dyadicGrid_lt_succ n (k + 1))

private lemma monotone_shiftedDyadicSlope {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (n : ℕ) : Monotone (shiftedDyadicSlope Φ n) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [shiftedDyadicSlope, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      tsub_self]
    exact dyadicSlope_nonneg hΦ_mono n 0
  · simp only [shiftedDyadicSlope, hj, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    exact monotone_dyadicSlope hΦ_cvx n (Nat.sub_le j 1)

/-- All dyadic slope jump coefficients `dyadicSlopeJump Φ n k` (`1 ≤ k`) are nonnegative. -/
theorem dyadicSlopeJump_nonneg {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ dyadicSlopeJump Φ n k := by
  rw [dyadicSlopeJump_eq_sub_shifted Φ n hk]
  exact sub_nonneg.2 (monotone_shiftedDyadicSlope hΦ_mono hΦ_cvx n (Nat.sub_le k 1))

private def dyadicSlot (n : ℕ) (x : ℝ) : ℕ :=
  if x < 0 then 0 else min ⌊x * (2 : ℝ) ^ n⌋₊ (n * 2 ^ n)

private lemma mem_Ici_dyadicGrid_iff {n : ℕ} {x : ℝ} {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ n * 2 ^ n) : x ∈ Ici ((k : ℝ) / (2 : ℝ) ^ n) ↔ k ≤ dyadicSlot n x := by
  rw [dyadicSlot, mem_Ici]
  split_ifs with hx
  · have hkpos : (0 : ℝ) < (k : ℝ) / (2 : ℝ) ^ n := by
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    exact iff_of_false (not_le.2 (hx.trans hkpos)) (by omega)
  · push Not at hx
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ hpow, le_min_iff, Nat.le_floor_iff (mul_nonneg hx hpow.le)]
    exact ⟨fun h ↦ ⟨h, hkN⟩, fun h ↦ h.1⟩

private lemma filter_Icc_le (N m : ℕ) (hmN : m ≤ N) :
    (Finset.Icc 1 N).filter (fun k ↦ k ≤ m) = Finset.Icc 1 m := by
  ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h1, _⟩, hm⟩ ↦ ⟨h1, hm⟩, fun ⟨h1, hm⟩ ↦ ⟨⟨h1, hm.trans hmN⟩, hm⟩⟩

private lemma dyadicLowerSlope_eq_shifted (Φ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    dyadicLowerSlope Φ n x = shiftedDyadicSlope Φ n (dyadicSlot n x) := by
  rw [dyadicLowerSlope_apply]
  have hmN : dyadicSlot n x ≤ n * 2 ^ n := by rw [dyadicSlot]; split_ifs <;> simp
  have hzero : ∀ k ∈ (Finset.Icc 1 (n * 2 ^ n)).filter (fun k ↦ ¬ k ≤ dyadicSlot n x),
      dyadicSlopeJump Φ n k * (Ici ((k : ℝ) / (2 : ℝ) ^ n)).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
    fun k hk ↦ by
      have hk' := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
      rw [indicator_of_notMem (mt (mem_Ici_dyadicGrid_iff hk'.1 hk'.2).1
        (Finset.mem_filter.1 hk).2), mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n * 2 ^ n))
      (fun k ↦ k ≤ dyadicSlot n x),
    Finset.sum_eq_zero hzero, add_zero, filter_Icc_le _ _ hmN]
  have hmain : ∑ k ∈ Finset.Icc 1 (dyadicSlot n x),
        dyadicSlopeJump Φ n k * (Ici ((k : ℝ) / (2 : ℝ) ^ n)).indicator (fun _ ↦ (1 : ℝ)) x =
      ∑ k ∈ Finset.Icc 1 (dyadicSlot n x),
        (shiftedDyadicSlope Φ n k - shiftedDyadicSlope Φ n (k - 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.1 hk).1
    have hmem := (mem_Ici_dyadicGrid_iff hk1 ((Finset.mem_Icc.1 hk).2.trans hmN)).2
      (Finset.mem_Icc.1 hk).2
    rw [indicator_of_mem hmem, mul_one, dyadicSlopeJump_eq_sub_shifted Φ n hk1]
  rw [hmain]
  induction dyadicSlot n x with
  | zero => simp [shiftedDyadicSlope]
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]; simp

/-- On `[0, 2^{-n})`, `dyadicLowerSlope Φ n` vanishes identically. -/
theorem dyadicLowerSlope_eq_zero_of_lt (Φ : ℝ → ℝ) (n : ℕ) {x : ℝ}
    (hx : x < 1 / (2 : ℝ) ^ n) : dyadicLowerSlope Φ n x = 0 := by
  rw [dyadicLowerSlope_eq_shifted]
  have hslot : dyadicSlot n x = 0 := by
    rw [dyadicSlot]; split_ifs with hx0
    · rfl
    · simp [Nat.floor_eq_zero.2 ((lt_div_iff₀ (by positivity)).1 hx)]
  rw [hslot]; rfl

/-- On `[k / 2^n, (k + 1) / 2^n)` (`1 ≤ k ≤ n * 2^n`), `dyadicLowerSlope Φ n` equals
`dyadicSlope Φ n (k - 1)`. -/
theorem dyadicLowerSlope_eq_of_mem_Ico (Φ : ℝ → ℝ) (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ n * 2 ^ n) {x : ℝ}
    (hx : x ∈ Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) :
    dyadicLowerSlope Φ n x = dyadicSlope Φ n (k - 1) := by
  rw [dyadicLowerSlope_eq_shifted]
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfl : ⌊x * (2 : ℝ) ^ n⌋₊ = k := (Nat.floor_eq_iff (mul_nonneg hx0 hpow.le)).2
    ⟨(div_le_iff₀ hpow).1 hx.1, by exact_mod_cast (lt_div_iff₀ hpow).1 hx.2⟩
  have hslot : dyadicSlot n x = k := by
    rw [dyadicSlot, ite_eq_right_iff.2 (fun h ↦ (h.not_ge hx0).elim), hfl, min_eq_left hkN]
  rw [hslot, shiftedDyadicSlope, ite_eq_right_iff.2 (fun h ↦ by omega)]

/-- On `[(n * 2^n + 1) / 2^n, ∞)` (`1 ≤ n`), `dyadicLowerSlope Φ n` equals
`dyadicSlope Φ n (n * 2^n - 1)`. -/
theorem dyadicLowerSlope_eq_of_le (Φ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : ((n * 2 ^ n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ x) :
    dyadicLowerSlope Φ n x = dyadicSlope Φ n (n * 2 ^ n - 1) := by
  rw [dyadicLowerSlope_eq_shifted]
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hle_fl : n * 2 ^ n ≤ ⌊x * (2 : ℝ) ^ n⌋₊ :=
    (Nat.le_floor_iff (mul_nonneg hx0 hpow.le)).2 <|
      le_trans (by push_cast; linarith) ((div_le_iff₀ hpow).1 hx)
  have hslot : dyadicSlot n x = n * 2 ^ n := by
    rw [dyadicSlot, ite_eq_right_iff.2 (fun h ↦ (h.not_ge hx0).elim), min_eq_right hle_fl]
  have hpos : n * 2 ^ n ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero n two_ne_zero)
  rw [hslot, shiftedDyadicSlope, ite_eq_right_iff.2 (fun h ↦ (hpos h).elim)]

private lemma dyadicSlope_eq_avg_succ (Φ : ℝ → ℝ) (n k : ℕ) :
    dyadicSlope Φ n k =
      (dyadicSlope Φ (n + 1) (2 * k) + dyadicSlope Φ (n + 1) (2 * k + 1)) / 2 := by
  have hgrid (j : ℕ) : ((j : ℝ) / (2 : ℝ) ^ n) = ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    push_cast; rw [pow_succ]; field_simp
  have h2 : (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) = ((2 * k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    simpa [Nat.mul_add] using hgrid (k + 1)
  rw [dyadicSlope_apply, dyadicSlope_apply, dyadicSlope_apply, hgrid k, h2, pow_succ]; ring

/-- Refining the dyadic grid increases `dyadicLowerSlope Φ n x` pointwise everywhere on `ℝ`. -/
theorem dyadicLowerSlope_mono {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (n : ℕ) (x : ℝ) :
    dyadicLowerSlope Φ n x ≤ dyadicLowerSlope Φ (n + 1) x := by
  rw [dyadicLowerSlope_eq_shifted, dyadicLowerSlope_eq_shifted]
  set m := dyadicSlot n x
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [hm0, shiftedDyadicSlope, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim)]
    by_cases hslot : dyadicSlot (n + 1) x = 0
    · rw [hslot, shiftedDyadicSlope, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim)]
    · rw [shiftedDyadicSlope, ite_eq_right_iff.2 (fun h ↦ (hslot h).elim)]
      exact dyadicSlope_nonneg hΦ_mono (n + 1) _
  · have hx0 : 0 ≤ x := by by_contra hlt; simp [m, dyadicSlot, hlt] at hm0
    have hm_eq : m = min ⌊x * (2 : ℝ) ^ n⌋₊ (n * 2 ^ n) := by simp [m, dyadicSlot, hx0.not_gt]
    have h2m_fl : 2 * m ≤ ⌊x * (2 : ℝ) ^ (n + 1)⌋₊ := by
      rw [Nat.le_floor_iff (mul_nonneg hx0 (by positivity))]
      have hmr : (m : ℝ) ≤ x * (2 : ℝ) ^ n :=
        (Nat.le_floor_iff (mul_nonneg hx0 (by positivity))).1 (hm_eq ▸ min_le_left _ _)
      push_cast; rw [pow_succ]; linarith
    have h2m_N : 2 * m ≤ (n + 1) * 2 ^ (n + 1) := by
      calc 2 * m ≤ 2 * (n * 2 ^ n) := Nat.mul_le_mul_left 2 (hm_eq ▸ min_le_right _ _)
        _ = n * 2 ^ (n + 1) := by rw [pow_succ]; ring
        _ ≤ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul_right _ (Nat.le_succ n)
    have h2m_slot : 2 * m ≤ dyadicSlot (n + 1) x := by
      simp [dyadicSlot, hx0.not_gt, le_min_iff, h2m_fl, h2m_N]
    have h1 : shiftedDyadicSlope Φ n m ≤ shiftedDyadicSlope Φ (n + 1) (2 * m) := by
      rw [shiftedDyadicSlope, ite_eq_right_iff.2 (fun h ↦ (hm0 h).elim), shiftedDyadicSlope,
        ite_eq_right_iff.2 (fun h ↦ by omega)]
      have hm1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
      rw [← hm1, dyadicSlope_eq_avg_succ]
      linarith [monotone_dyadicSlope hΦ_cvx (n + 1) (Nat.le_succ (2 * (m - 1)))]
    exact h1.trans (monotone_shiftedDyadicSlope hΦ_mono hΦ_cvx (n + 1) h2m_slot)

private lemma integrableOn_dyadicLowerSlope (Φ : ℝ → ℝ) (m : ℕ) (u : ℝ) :
    IntegrableOn (dyadicLowerSlope Φ m) (Ioc 0 u) volume := by
  rw [dyadicLowerSlope_def]
  exact integrable_finsetSum _ fun k _ ↦
    ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator
      measurableSet_Ici).const_mul _

/-- On `Set.Ioc 0 u` (`0 ≤ u`), the Bochner integral of `dyadicLowerSlope Φ n` equals
`dyadicConvexApprox Φ n u`. -/
theorem setIntegral_Ioc_dyadicLowerSlope_eq_dyadicConvexApprox (Φ : ℝ → ℝ) (n : ℕ) {u : ℝ}
    (_hu : 0 ≤ u) : ∫ x in Ioc 0 u, dyadicLowerSlope Φ n x = dyadicConvexApprox Φ n u := by
  simp_rw [dyadicLowerSlope_apply, dyadicConvexApprox_apply]
  rw [integral_finsetSum _ fun k _ ↦
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ici).const_mul _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_const_mul]
  congr 1
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
  have hkpos : (0 : ℝ) < (k : ℝ) / (2 : ℝ) ^ n := by
    have hk1 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    positivity
  have hinter : Ioc 0 u ∩ Ici ((k : ℝ) / (2 : ℝ) ^ n) = Icc ((k : ℝ) / (2 : ℝ) ^ n) u := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    exact ⟨fun ⟨⟨_, hxu⟩, hkx⟩ ↦ ⟨hkx, hxu⟩, fun ⟨hkx, hxu⟩ ↦ ⟨⟨hkpos.trans_le hkx, hxu⟩, hkx⟩⟩
  rw [hinter, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal']

/-- In `ℝ≥0∞`, `ENNReal.ofReal (dyadicConvexApprox Φ n u)` is an explicit finite nonnegative linear
combination of `ENNReal.ofReal u - ENNReal.ofReal (k / 2^n)`. -/
theorem ofReal_dyadicConvexApprox {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (n : ℕ) (u : ℝ) :
    ENNReal.ofReal (dyadicConvexApprox Φ n u) =
      ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
        ENNReal.ofReal (dyadicSlopeJump Φ n k) *
          (ENNReal.ofReal u - ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n)) := by
  rw [dyadicConvexApprox_apply, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ENNReal.ofReal_mul (dyadicSlopeJump_nonneg hΦ_mono hΦ_cvx n (Finset.mem_Icc.1 hk).1),
      ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le,
      ENNReal.ofReal_sub u (by positivity)]
  · exact fun k hk ↦ mul_nonneg (dyadicSlopeJump_nonneg hΦ_mono hΦ_cvx n (Finset.mem_Icc.1 hk).1)
      (le_max_right _ _)

/-- The dyadic approximations `dyadicConvexApprox Φ n u` are monotone nondecreasing in `n` for
every `u ≥ 0`. -/
theorem dyadicConvexApprox_mono {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    dyadicConvexApprox Φ n u ≤ dyadicConvexApprox Φ (n + 1) u := by
  rw [← setIntegral_Ioc_dyadicLowerSlope_eq_dyadicConvexApprox Φ n hu,
    ← setIntegral_Ioc_dyadicLowerSlope_eq_dyadicConvexApprox Φ (n + 1) hu]
  exact setIntegral_mono_on (integrableOn_dyadicLowerSlope Φ n u)
    (integrableOn_dyadicLowerSlope Φ (n + 1) u) measurableSet_Ioc
    fun x _ ↦ dyadicLowerSlope_mono hΦ_mono hΦ_cvx n x

private lemma sum_Icc_dyadicSlopeJump_mul_sub {Φ : ℝ → ℝ} (hΦ_zero : Φ 0 = 0) (n : ℕ) (u : ℝ) :
    ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 1 m, dyadicSlopeJump Φ n k * (u - (k : ℝ) / (2 : ℝ) ^ n) =
        Φ (((m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) +
          dyadicSlope Φ n (m - 1) * (u - (m : ℝ) / (2 : ℝ) ^ n) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [dyadicSlopeJump_apply, hΦ_zero]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, dyadicSlopeJump_eq_sub_shifted Φ n (by omega)]
    have hm0 : m ≠ 0 := by omega
    have hm_sub : m + 1 - 1 = m := by omega
    simp only [shiftedDyadicSlope, hm0, ↓reduceIte, hm_sub, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hdiff : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (m : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
      push_cast; field_simp; ring
    have hm_succ : (((m - 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) = (m : ℝ) / (2 : ℝ) ^ n := by
      congr 1; exact_mod_cast Nat.sub_add_cancel hm
    have hstep : dyadicSlope Φ n (m - 1) * (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n -
        (m : ℝ) / (2 : ℝ) ^ n) =
        Φ ((m : ℝ) / (2 : ℝ) ^ n) - Φ (((m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      rw [dyadicSlope_apply, hdiff, hm_succ]; field_simp
    linear_combination hstep

private lemma dyadicConvexApprox_eq_linear (Φ : ℝ → ℝ) (hΦ_zero : Φ 0 = 0) (n : ℕ) {u : ℝ}
    (hu : 0 ≤ u) :
    let m := min ⌊u * (2 : ℝ) ^ n⌋₊ (n * 2 ^ n)
    dyadicConvexApprox Φ n u =
      if m = 0 then 0
      else Φ (((m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) +
        dyadicSlope Φ n (m - 1) * (u - (m : ℝ) / (2 : ℝ) ^ n) := by
  intro m
  have hmN : m ≤ n * 2 ^ n := min_le_right _ _
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hle : ∀ k ∈ Finset.Icc 1 (n * 2 ^ n), k ≤ m → (k : ℝ) / (2 : ℝ) ^ n ≤ u := fun k _ hkm ↦
    (div_le_iff₀ hpow).2
      ((Nat.le_floor_iff (mul_nonneg hu hpow.le)).1 (hkm.trans (min_le_left _ _)))
  have hgt : ∀ k ∈ Finset.Icc 1 (n * 2 ^ n), m < k → u ≤ (k : ℝ) / (2 : ℝ) ^ n := by
    intro k hk hmk
    have hm_lt_N : m < n * 2 ^ n := hmk.trans_le (Finset.mem_Icc.1 hk).2
    have hm_fl : m = ⌊u * (2 : ℝ) ^ n⌋₊ :=
      min_eq_left (Nat.le_of_not_gt fun h ↦ by simp [m, min_eq_right h.le] at hm_lt_N)
    have h1 : u * (2 : ℝ) ^ n < ((⌊u * (2 : ℝ) ^ n⌋₊ + 1 : ℕ) : ℝ) := by
      simpa using Nat.lt_floor_add_one (u * (2 : ℝ) ^ n)
    exact ((lt_div_iff₀ hpow).2
      (h1.trans_le (by exact_mod_cast (by omega : ⌊u * (2 : ℝ) ^ n⌋₊ + 1 ≤ k)))).le
  rw [dyadicConvexApprox_apply]
  split_ifs with hm0
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.1 hk).1
    rw [max_eq_right (sub_nonpos.2 (hgt k hk (by omega))), mul_zero]
  · have htail : ∑ k ∈ (Finset.Icc 1 (n * 2 ^ n)).filter (fun k ↦ ¬ k ≤ m),
        dyadicSlopeJump Φ n k * max (u - (k : ℝ) / (2 : ℝ) ^ n) 0 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [max_eq_right (sub_nonpos.2 (hgt k (Finset.mem_filter.1 hk).1
          (not_le.1 (Finset.mem_filter.1 hk).2))), mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n * 2 ^ n)) (fun k ↦ k ≤ m),
      htail, add_zero, filter_Icc_le _ _ hmN]
    have hsum : ∑ k ∈ Finset.Icc 1 m, dyadicSlopeJump Φ n k * max (u - (k : ℝ) / (2 : ℝ) ^ n) 0 =
        ∑ k ∈ Finset.Icc 1 m, dyadicSlopeJump Φ n k * (u - (k : ℝ) / (2 : ℝ) ^ n) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_mem := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1,
          (Finset.mem_Icc.1 hk).2.trans hmN⟩
        rw [max_eq_left (sub_nonneg.2 (hle k hk_mem (Finset.mem_Icc.1 hk).2))]
    rw [hsum, sum_Icc_dyadicSlopeJump_mul_sub hΦ_zero n u m (Nat.one_le_iff_ne_zero.2 hm0)]

/-- For every `n : ℕ` and `u ≥ 0`, `dyadicConvexApprox Φ n u ≤ Φ u`. -/
theorem dyadicConvexApprox_le {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (hΦ_zero : Φ 0 = 0) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    dyadicConvexApprox Φ n u ≤ Φ u := by
  rw [dyadicConvexApprox_eq_linear Φ hΦ_zero n hu]
  set m := min ⌊u * (2 : ℝ) ^ n⌋₊ (n * 2 ^ n)
  split_ifs with hm0
  · exact convexOn_Ici_nonneg hΦ_mono hΦ_zero hu
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmu : (m : ℝ) / (2 : ℝ) ^ n ≤ u :=
      (div_le_iff₀ hpow).2 ((Nat.le_floor_iff (mul_nonneg hu hpow.le)).1 (min_le_left _ _))
    have hm_succ : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    have hgrid_lt : ((m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n < (m : ℝ) / (2 : ℝ) ^ n := by
      simpa only [hm_succ] using dyadicGrid_lt_succ n (m - 1)
    have hΦ_m : Φ (((m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ Φ ((m : ℝ) / (2 : ℝ) ^ n) :=
      hΦ_mono (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) hgrid_lt.le
    rcases hmu.eq_or_lt with heq | hlt
    · rw [heq, sub_self, mul_zero, add_zero]
      exact hΦ_m.trans_eq (congrArg Φ heq)
    · have hslope_le : dyadicSlope Φ n (m - 1) ≤
          (Φ u - Φ ((m : ℝ) / (2 : ℝ) ^ n)) / (u - (m : ℝ) / (2 : ℝ) ^ n) := by
        rw [dyadicSlope_eq_div]
        simpa only [hm_succ] using hΦ_cvx.slope_mono_adjacent (mem_Ici.2 (by positivity))
          (mem_Ici.2 hu) hgrid_lt hlt
      have hmul := (le_div_iff₀ (sub_pos.2 hlt)).1 hslope_le
      linarith

/-- For every `u ≥ 0`, `dyadicConvexApprox Φ n u` converges to `Φ u` as `n → ∞`. -/
theorem tendsto_dyadicConvexApprox {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (hΦ_zero : Φ 0 = 0) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n ↦ dyadicConvexApprox Φ n u) atTop (𝓝 (Φ u)) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · have hzero : ∀ n : ℕ, dyadicConvexApprox Φ n 0 = 0 := fun n ↦ by
      rw [dyadicConvexApprox_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [zero_sub, max_eq_right (neg_nonpos.2 (by positivity)), mul_zero]
    simp_rw [hzero, hΦ_zero]; exact tendsto_const_nhds
  · let seq : ℕ → ℝ := fun n ↦ (((⌊u * (2 : ℝ) ^ n⌋₊ - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt u
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / u)
    have hmul_ge : ∀ n : ℕ, N₂ ≤ n → 1 ≤ u * (2 : ℝ) ^ n := fun n hn ↦ by
      have h1 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      rw [mul_comm]; exact (div_le_iff₀ hu_pos).1 (by linarith)
    have h_ev : ∀ᶠ n : ℕ in atTop, Φ (seq n) ≤ dyadicConvexApprox Φ n u := by
      filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
      have hn1 : u < (n : ℝ) := hN₁.trans_le (by exact_mod_cast (le_max_left N₁ N₂).trans hn)
      have hfl1 : 1 ≤ ⌊u * (2 : ℝ) ^ n⌋₊ := (Nat.le_floor_iff (mul_nonneg hu_pos.le
        (by positivity))).2 (by simpa using hmul_ge n ((le_max_right N₁ N₂).trans hn))
      have hflN : ⌊u * (2 : ℝ) ^ n⌋₊ ≤ n * 2 ^ n := by
        have hlt : (⌊u * (2 : ℝ) ^ n⌋₊ : ℝ) < ((n * 2 ^ n : ℕ) : ℝ) := by
          push_cast
          exact (Nat.floor_le (mul_nonneg hu_pos.le (by positivity))).trans_lt
            (mul_lt_mul_of_pos_right hn1 (by positivity))
        exact_mod_cast hlt.le
      rw [dyadicConvexApprox_eq_linear Φ hΦ_zero n hu_pos.le, min_eq_left hflN,
        ite_eq_right_iff.2 (fun h ↦ ((Nat.one_le_iff_ne_zero.1 hfl1) h).elim)]
      have hmu : (⌊u * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n ≤ u :=
        (div_le_iff₀ (by positivity)).2 (Nat.floor_le (mul_nonneg hu_pos.le (by positivity)))
      linarith [mul_nonneg (dyadicSlope_nonneg hΦ_mono n (⌊u * (2 : ℝ) ^ n⌋₊ - 1))
        (sub_nonneg.2 hmu)]
    have h_seq_tendsto : Tendsto seq atTop (𝓝[Ici 0] u) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun _ ↦ mem_Ici.2 (by positivity)⟩
      have h_sub_le : ∀ n : ℕ, 1 ≤ ⌊u * (2 : ℝ) ^ n⌋₊ →
          u - 2 / (2 : ℝ) ^ n < seq n ∧ seq n ≤ u := fun n hn ↦ by
        have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h1 : ((⌊u * (2 : ℝ) ^ n⌋₊ - 1 : ℕ) : ℝ) = (⌊u * (2 : ℝ) ^ n⌋₊ : ℝ) - 1 := by
          rw [Nat.cast_sub hn, Nat.cast_one]
        have hlt : u * (2 : ℝ) ^ n < (⌊u * (2 : ℝ) ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hle := Nat.floor_le (mul_nonneg hu_pos.le hpow.le)
        refine ⟨?_, ?_⟩
        · dsimp only [seq]; rw [h1, lt_div_iff₀ hpow]
          linarith [sub_mul u (2 / (2 : ℝ) ^ n) ((2 : ℝ) ^ n), div_mul_cancel₀ (2 : ℝ) hpow.ne']
        · dsimp only [seq]; rw [h1, div_le_iff₀ hpow]; linarith
      have h_ev1 : ∀ᶠ n : ℕ in atTop, u - 2 / (2 : ℝ) ^ n ≤ seq n := by
        filter_upwards [eventually_ge_atTop N₂] with n hn
        exact (h_sub_le n ((Nat.le_floor_iff (mul_nonneg hu_pos.le (by positivity))).2
          (by simpa using hmul_ge n hn))).1.le
      have h_ev2 : ∀ᶠ n : ℕ in atTop, seq n ≤ u := by
        filter_upwards [eventually_ge_atTop 0] with n _
        by_cases hfl1 : 1 ≤ ⌊u * (2 : ℝ) ^ n⌋₊
        · exact (h_sub_le n hfl1).2
        · have hfl0 : ⌊u * (2 : ℝ) ^ n⌋₊ = 0 := by omega
          simp [seq, hfl0, hu_pos.le]
      have h_pow : Tendsto (fun n : ℕ ↦ u - 2 / (2 : ℝ) ^ n) atTop (𝓝 u) := by
        have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
        simpa only [sub_zero] using tendsto_const_nhds.sub ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_pow tendsto_const_nhds h_ev1 h_ev2
    have h_phi := ((convexOn_Ici_continuousOn hΦ_mono hΦ_cvx hΦ_zero) u hu_pos.le).tendsto.comp
      h_seq_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_phi tendsto_const_nhds h_ev
      (Eventually.of_forall fun n ↦ dyadicConvexApprox_le hΦ_mono hΦ_cvx hΦ_zero n hu)

/-- Pointwise supremum representation in `ℝ≥0∞`: for every `u ≥ 0`,
`⨆ n : ℕ, ENNReal.ofReal (dyadicConvexApprox Φ n u) = ENNReal.ofReal (Φ u)`. -/
theorem iSup_ofReal_dyadicConvexApprox {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0))
    (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (hΦ_zero : Φ 0 = 0) {u : ℝ} (hu : 0 ≤ u) :
    ⨆ n : ℕ, ENNReal.ofReal (dyadicConvexApprox Φ n u) = ENNReal.ofReal (Φ u) := by
  have hmono : Monotone fun n ↦ ENNReal.ofReal (dyadicConvexApprox Φ n u) :=
    monotone_nat_of_le_succ fun n ↦
      ENNReal.ofReal_le_ofReal (dyadicConvexApprox_mono hΦ_mono hΦ_cvx n hu)
  have htend : Tendsto (fun n ↦ ENNReal.ofReal (dyadicConvexApprox Φ n u)) atTop
      (𝓝 (ENNReal.ofReal (Φ u))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_dyadicConvexApprox hΦ_mono hΦ_cvx hΦ_zero hu)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) htend

end DyadicApproximation

/-! ### Cross-Space Karamata–Hardy–Littlewood–Pólya–Chong Convex Submajorization -/

section SubmajorizesConvex

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma lintegral_ofReal_dyadicConvexApprox_le
    {f : α → ℝ} {μ : Measure α} {g : β → ℝ} {ν : Measure β}
    (hsub : Submajorizes (fun x ↦ ENNReal.ofReal (f x)) μ (fun y ↦ ENNReal.ofReal (g y)) ν)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (dyadicConvexApprox Φ n (f x)) ∂μ ≤
      ∫⁻ y, ENNReal.ofReal (dyadicConvexApprox Φ n (g y)) ∂ν := by
  have htrunc :=
    (submajorizes_iff_forall_lintegral_sub_le hf.ennreal_ofReal hg.ennreal_ofReal).1 hsub
  simp_rw [ofReal_dyadicConvexApprox hΦ_mono hΦ_cvx n]
  rw [lintegral_finsetSum' _ (fun k _ ↦ (hf.ennreal_ofReal.sub_const _).const_mul _),
    lintegral_finsetSum' _ (fun k _ ↦ (hg.ennreal_ofReal.sub_const _).const_mul _)]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [lintegral_const_mul'' _ (hf.ennreal_ofReal.sub_const _),
    lintegral_const_mul'' _ (hg.ennreal_ofReal.sub_const _)]
  exact mul_le_mul_right (htrunc _) _

/-- **Cross-space Karamata–Hardy–Littlewood–Pólya–Chong convex submajorization (`lintegral` form).**
If `ENNReal.ofReal ∘ f` is submajorized by `ENNReal.ofReal ∘ g`, then
`∫⁻ x, ENNReal.ofReal (Φ (f x)) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (Φ (g y)) ∂ν` for every monotone convex
`Φ : ℝ → ℝ` on `Set.Ici 0` with `Φ 0 = 0`. -/
theorem Submajorizes.lintegral_ofReal_comp_convex_le
    {f : α → ℝ} {μ : Measure α} {g : β → ℝ} {ν : Measure β}
    (hsub : Submajorizes (fun x ↦ ENNReal.ofReal (f x)) μ (fun y ↦ ENNReal.ofReal (g y)) ν)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[ν] g)
    {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ)
    (hΦ_zero : Φ 0 = 0) :
    ∫⁻ x, ENNReal.ofReal (Φ (f x)) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (Φ (g y)) ∂ν := by
  have h_meas_f (n : ℕ) :
      AEMeasurable (fun x ↦ ENNReal.ofReal (dyadicConvexApprox Φ n (f x))) μ := by
    simp_rw [ofReal_dyadicConvexApprox hΦ_mono hΦ_cvx n]
    exact Finset.aemeasurable_fun_sum _ fun k _ ↦ (hf.ennreal_ofReal.sub_const _).const_mul _
  have h_meas_g (n : ℕ) :
      AEMeasurable (fun y ↦ ENNReal.ofReal (dyadicConvexApprox Φ n (g y))) ν := by
    simp_rw [ofReal_dyadicConvexApprox hΦ_mono hΦ_cvx n]
    exact Finset.aemeasurable_fun_sum _ fun k _ ↦ (hg.ennreal_ofReal.sub_const _).const_mul _
  calc ∫⁻ x, ENNReal.ofReal (Φ (f x)) ∂μ
      = ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (dyadicConvexApprox Φ n (f x)) ∂μ :=
        lintegral_congr_ae (hf0.mono fun _ hx ↦
          (iSup_ofReal_dyadicConvexApprox hΦ_mono hΦ_cvx hΦ_zero hx).symm)
    _ = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (dyadicConvexApprox Φ n (f x)) ∂μ :=
        lintegral_iSup' h_meas_f (hf0.mono fun _ hx ↦ monotone_nat_of_le_succ fun n ↦
          ENNReal.ofReal_le_ofReal (dyadicConvexApprox_mono hΦ_mono hΦ_cvx n hx))
    _ ≤ ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (dyadicConvexApprox Φ n (g y)) ∂ν :=
        iSup_mono fun n ↦ lintegral_ofReal_dyadicConvexApprox_le hsub hf hg hΦ_mono hΦ_cvx n
    _ = ∫⁻ y, ⨆ n : ℕ, ENNReal.ofReal (dyadicConvexApprox Φ n (g y)) ∂ν :=
        (lintegral_iSup' h_meas_g (hg0.mono fun _ hy ↦ monotone_nat_of_le_succ fun n ↦
          ENNReal.ofReal_le_ofReal (dyadicConvexApprox_mono hΦ_mono hΦ_cvx n hy))).symm
    _ = ∫⁻ y, ENNReal.ofReal (Φ (g y)) ∂ν :=
        lintegral_congr_ae (hg0.mono fun _ hy ↦
          iSup_ofReal_dyadicConvexApprox hΦ_mono hΦ_cvx hΦ_zero hy)

/-- **Integrability transfer under submajorization.** If `ENNReal.ofReal ∘ f` is submajorized by
`ENNReal.ofReal ∘ g` and `y ↦ Φ (g y)` is Bochner integrable, then `x ↦ Φ (f x)` is Bochner
integrable. -/
theorem Submajorizes.integrable_comp_convex
    {f : α → ℝ} {μ : Measure α} {g : β → ℝ} {ν : Measure β}
    (hsub : Submajorizes (fun x ↦ ENNReal.ofReal (f x)) μ (fun y ↦ ENNReal.ofReal (g y)) ν)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[ν] g)
    {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ)
    (hΦ_zero : Φ 0 = 0) (hgΦ : Integrable (fun y ↦ Φ (g y)) ν) :
    Integrable (fun x ↦ Φ (f x)) μ := by
  have hfΦ_nn : 0 ≤ᵐ[μ] fun x ↦ Φ (f x) :=
    hf0.mono fun _ hx ↦ convexOn_Ici_nonneg hΦ_mono hΦ_zero hx
  have hgΦ_nn : 0 ≤ᵐ[ν] fun y ↦ Φ (g y) :=
    hg0.mono fun _ hy ↦ convexOn_Ici_nonneg hΦ_mono hΦ_zero hy
  have hfΦ_meas := convexOn_Ici_aestronglyMeasurable_comp hf hf0 hΦ_mono hΦ_cvx hΦ_zero
  have hgΦ_top : ∫⁻ y, ENNReal.ofReal (Φ (g y)) ∂ν ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hgΦ.aestronglyMeasurable hgΦ_nn).2 hgΦ
  exact (lintegral_ofReal_ne_top_iff_integrable hfΦ_meas hfΦ_nn).1
    (ne_top_of_le_ne_top hgΦ_top
      (hsub.lintegral_ofReal_comp_convex_le hf hg hf0 hg0 hΦ_mono hΦ_cvx hΦ_zero))

/-- **Cross-space Karamata–Hardy–Littlewood–Pólya–Chong convex submajorization (Bochner integral
form).** If `ENNReal.ofReal ∘ f` is submajorized by `ENNReal.ofReal ∘ g` and `y ↦ Φ (g y)` is
Bochner integrable, then `∫ x, Φ (f x) ∂μ ≤ ∫ y, Φ (g y) ∂ν`. -/
theorem Submajorizes.integral_comp_convex_le
    {f : α → ℝ} {μ : Measure α} {g : β → ℝ} {ν : Measure β}
    (hsub : Submajorizes (fun x ↦ ENNReal.ofReal (f x)) μ (fun y ↦ ENNReal.ofReal (g y)) ν)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[ν] g)
    {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ)
    (hΦ_zero : Φ 0 = 0) (hgΦ : Integrable (fun y ↦ Φ (g y)) ν) :
    ∫ x, Φ (f x) ∂μ ≤ ∫ y, Φ (g y) ∂ν := by
  have hfΦ := hsub.integrable_comp_convex hf hg hf0 hg0 hΦ_mono hΦ_cvx hΦ_zero hgΦ
  have hfΦ_nn : 0 ≤ᵐ[μ] fun x ↦ Φ (f x) :=
    hf0.mono fun _ hx ↦ convexOn_Ici_nonneg hΦ_mono hΦ_zero hx
  have hgΦ_nn : 0 ≤ᵐ[ν] fun y ↦ Φ (g y) :=
    hg0.mono fun _ hy ↦ convexOn_Ici_nonneg hΦ_mono hΦ_zero hy
  have h_le : ENNReal.ofReal (∫ x, Φ (f x) ∂μ) ≤ ENNReal.ofReal (∫ y, Φ (g y) ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfΦ hfΦ_nn,
      ofReal_integral_eq_lintegral_ofReal hgΦ hgΦ_nn]
    exact hsub.lintegral_ofReal_comp_convex_le hf hg hf0 hg0 hΦ_mono hΦ_cvx hΦ_zero
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hgΦ_nn)).1 h_le

/-- **Power specialization of convex submajorization (`ℝ≥0∞` form).** For `1 ≤ r` and almost
everywhere measurable `f : α → ℝ≥0∞` and `g : β → ℝ≥0∞` with `Submajorizes f μ g ν`,
`∫⁻ x, f x ^ r ∂μ ≤ ∫⁻ y, g y ^ r ∂ν` without finiteness assumptions on `f`, `g`, `μ`, or `ν`. -/
theorem Submajorizes.lintegral_rpow_le
    {f : α → ℝ≥0∞} {μ : Measure α} {g : β → ℝ≥0∞} {ν : Measure β}
    (hsub : Submajorizes f μ g ν) (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    {r : ℝ} (hr : 1 ≤ r) : ∫⁻ x, f x ^ r ∂μ ≤ ∫⁻ y, g y ^ r ∂ν := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rcases eq_or_ne (ν {y | g y = ∞}) 0 with hnull | hnull
  · have hg_fin : ∀ᵐ y ∂ν, g y ≠ ∞ := by rw [ae_iff]; simpa using hnull
    let gR : β → ℝ := fun y ↦ (g y).toReal
    have hg_eq : g =ᵐ[ν] fun y ↦ ENNReal.ofReal (gR y) :=
      hg_fin.mono fun y hy ↦ (ENNReal.ofReal_toReal hy).symm
    have h_trunc : ∀ N : ℕ, ∫⁻ x, (min (f x) (N : ℝ≥0∞)) ^ r ∂μ ≤ ∫⁻ y, g y ^ r ∂ν := fun N ↦ by
      let fN : α → ℝ := fun x ↦ (min (f x) (N : ℝ≥0∞)).toReal
      have hfN_eq : ∀ x : α, ENNReal.ofReal (fN x) = min (f x) (N : ℝ≥0∞) := fun x ↦
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))
      have hsub_N : Submajorizes (fun x ↦ ENNReal.ofReal (fN x)) μ
          (fun y ↦ ENNReal.ofReal (gR y)) ν := submajorizes_iff.2 fun t ht ↦
        calc ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal (fN x)) s
            ≤ ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s := lintegral_mono fun s ↦
              μ.decreasingRearrangement_mono (fun x ↦ (hfN_eq x).symm ▸ min_le_left _ _) s
          _ ≤ ∫⁻ s in Ioc 0 t, ν.decreasingRearrangement g s := (submajorizes_iff.1 hsub) t ht
          _ = ∫⁻ s in Ioc 0 t, ν.decreasingRearrangement (fun y ↦ ENNReal.ofReal (gR y)) s := by
              rw [ν.decreasingRearrangement_congr_ae hg_eq]
      have h_comp := hsub_N.lintegral_ofReal_comp_convex_le
        (hf.min aemeasurable_const).ennreal_toReal hg.ennreal_toReal
        (ae_of_all μ fun _ ↦ ENNReal.toReal_nonneg) (ae_of_all ν fun _ ↦ ENNReal.toReal_nonneg)
        (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hr_pos.le) (convexOn_rpow hr)
        (Real.zero_rpow hr_pos.ne')
      have hL : ∫⁻ x, ENNReal.ofReal (fN x ^ r) ∂μ = ∫⁻ x, (min (f x) (N : ℝ≥0∞)) ^ r ∂μ :=
        lintegral_congr fun x ↦ by
          dsimp only [fN]
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr_pos.le, hfN_eq]
      have hR : ∫⁻ y, ENNReal.ofReal (gR y ^ r) ∂ν = ∫⁻ y, g y ^ r ∂ν :=
        lintegral_congr_ae (hg_fin.mono fun y hy ↦ by
          dsimp only [gR]
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr_pos.le,
            ENNReal.ofReal_toReal hy])
      rwa [hL, hR] at h_comp
    have h_iSup : ∀ x : α, f x ^ r = ⨆ N : ℕ, (min (f x) (N : ℝ≥0∞)) ^ r := fun x ↦ by
      refine le_antisymm ?_ (iSup_le fun N ↦ ENNReal.rpow_le_rpow (min_le_left _ _) hr_pos.le)
      rcases eq_or_ne (f x) ∞ with htop | hfin
      · rw [htop, ENNReal.top_rpow_of_pos hr_pos]
        refine top_le_iff.2 (iSup_eq_top.2 fun b hb ↦ ?_)
        obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hb.ne
        refine ⟨max N 1, hN.trans_le ?_⟩
        rw [min_eq_right le_top]
        exact le_trans (by exact_mod_cast le_max_left N 1)
          (ENNReal.le_rpow_self_of_one_le (by exact_mod_cast le_max_right N 1) hr)
      · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hfin
        exact le_iSup_of_le N (by rw [min_eq_left hN.le])
    calc ∫⁻ x, f x ^ r ∂μ
        = ∫⁻ x, ⨆ N : ℕ, (min (f x) (N : ℝ≥0∞)) ^ r ∂μ := by simp_rw [h_iSup]
      _ = ⨆ N : ℕ, ∫⁻ x, (min (f x) (N : ℝ≥0∞)) ^ r ∂μ := lintegral_iSup'
          (fun N ↦ (hf.min aemeasurable_const).pow_const r)
          (ae_of_all μ fun x _ _ hij ↦
            ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.2 hij)) hr_pos.le)
      _ ≤ ∫⁻ y, g y ^ r ∂ν := iSup_le h_trunc
  · have htop : ∫⁻ y, g y ^ r ∂ν = ∞ := lintegral_eq_top_of_measure_eq_top_ne_zero
      (hg.pow_const r) (by rwa [show {y | g y ^ r = ∞} = {y | g y = ∞} from
        Set.ext fun y ↦ ENNReal.rpow_eq_top_iff_of_pos hr_pos])
    rw [htop]; exact le_top

/-- **Power integrability transfer under submajorization (`1 ≤ r`).** -/
theorem Submajorizes.integrable_rpow
    {f : α → ℝ} {μ : Measure α} {g : β → ℝ} {ν : Measure β}
    (hsub : Submajorizes (fun x ↦ ENNReal.ofReal (f x)) μ (fun y ↦ ENNReal.ofReal (g y)) ν)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[ν] g)
    {r : ℝ} (hr : 1 ≤ r) (hg_int : Integrable (fun y ↦ g y ^ r) ν) :
    Integrable (fun x ↦ f x ^ r) μ :=
  hsub.integrable_comp_convex hf hg hf0 hg0
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (zero_le_one.trans hr))
    (convexOn_rpow hr) (Real.zero_rpow (zero_lt_one.trans_le hr).ne') hg_int

/-- **Power specialization of convex submajorization (Bochner integral form, `1 ≤ r`).** -/
theorem Submajorizes.integral_rpow_le
    {f : α → ℝ} {μ : Measure α} {g : β → ℝ} {ν : Measure β}
    (hsub : Submajorizes (fun x ↦ ENNReal.ofReal (f x)) μ (fun y ↦ ENNReal.ofReal (g y)) ν)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[ν] g)
    {r : ℝ} (hr : 1 ≤ r) (hg_int : Integrable (fun y ↦ g y ^ r) ν) :
    ∫ x, f x ^ r ∂μ ≤ ∫ y, g y ^ r ∂ν :=
  hsub.integral_comp_convex_le hf hg hf0 hg0
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (zero_le_one.trans hr))
    (convexOn_rpow hr) (Real.zero_rpow (zero_lt_one.trans_le hr).ne') hg_int

end SubmajorizesConvex

/-! ### Decreasing Rearrangement of Antitone Profiles and Chong's Theorem -/

section AntitoneRearrangement

/-- Upper sandwich for the decreasing rearrangement of an antitone function `h : ℝ → ℝ≥0∞` on
`Set.Ioi 0`: at every `t > 0`, `(volume.restrict (Set.Ioi 0)).decreasingRearrangement h t ≤ h t`. -/
theorem Measure.decreasingRearrangement_le_of_antitoneOn_Ioi {h : ℝ → ℝ≥0∞}
    (hh : AntitoneOn h (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement h t ≤ h t := by
  rw [Measure.decreasingRearrangement_le_iff, Measure.restrict_apply' measurableSet_Ioi]
  have hsub : {y | h t < h y} ∩ Ioi 0 ⊆ Ioo 0 t := by
    rintro y ⟨hy_lt, hy0⟩; refine ⟨hy0, ?_⟩
    by_contra hty; push Not at hty; exact (hh ht hy0 hty).not_gt hy_lt
  exact (measure_mono hsub).trans (by rw [Real.volume_Ioo, sub_zero])

/-- Lower sandwich for the decreasing rearrangement of an antitone function `h : ℝ → ℝ≥0∞` on
`Set.Ioi 0`: for `0 < s < t`, `h t ≤ (volume.restrict (Set.Ioi 0)).decreasingRearrangement h s`. -/
theorem Measure.le_decreasingRearrangement_of_antitoneOn_Ioi {h : ℝ → ℝ≥0∞}
    (hh : AntitoneOn h (Ioi 0)) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    h t ≤ (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement h s := by
  refine le_of_forall_lt fun c hc ↦ ?_
  rw [Measure.lt_decreasingRearrangement_iff, Measure.restrict_apply' measurableSet_Ioi]
  have hsub : Ioo 0 t ⊆ {y | c < h y} ∩ Ioi 0 := fun y hy ↦
    ⟨hc.trans_le (hh hy.1 (hs.trans hst) hy.2.le), hy.1⟩
  have hvol : ENNReal.ofReal s < volume (Ioo 0 t) := by
    rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_lt_ofReal_iff (hs.trans hst)).2 hst
  exact hvol.trans_le (measure_mono hsub)

/-- Any antitone function `h : ℝ → ℝ≥0∞` on `Set.Ioi 0` agrees `volume.restrict (Set.Ioi 0)`-almost
everywhere with its decreasing rearrangement. -/
theorem Measure.decreasingRearrangement_ae_eq_of_antitoneOn_Ioi {h : ℝ → ℝ≥0∞}
    (hh : AntitoneOn h (Ioi 0)) :
    (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement h =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      h := by
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  set g := μ.decreasingRearrangement h
  have hnull : μ {t : ℝ | ¬ ContinuousAt g t} = 0 := le_antisymm
    ((Measure.restrict_apply_le _ _).trans
      ((μ.antitone_decreasingRearrangement h).countable_not_continuousAt.measure_zero volume).le)
    zero_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi, measure_eq_zero_iff_ae_notMem.1 hnull] with
    t ht hcont
  push Not at hcont
  have hge : h t ≤ g t := ge_of_tendsto hcont.continuousWithinAt <| by
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact Measure.le_decreasingRearrangement_of_antitoneOn_Ioi hh hs.1 hs.2
  exact le_antisymm (Measure.decreasingRearrangement_le_of_antitoneOn_Ioi hh ht) hge

/-- For any antitone function `h : ℝ → ℝ≥0∞` on `Set.Ioi 0` and every `T : ℝ`, the cumulative
integral over `Set.Ioc 0 T` of `(volume.restrict (Set.Ioi 0)).decreasingRearrangement h` equals
that of `h`. -/
theorem Measure.setLIntegral_Ioc_decreasingRearrangement_eq_of_antitoneOn_Ioi {h : ℝ → ℝ≥0∞}
    (hh : AntitoneOn h (Ioi 0)) (T : ℝ) :
    ∫⁻ x in Ioc 0 T, (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement h x =
      ∫⁻ x in Ioc 0 T, h x :=
  lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
    (Measure.decreasingRearrangement_ae_eq_of_antitoneOn_Ioi hh))

/-- Upper sandwich for an antitone real-valued function `f` on `Set.Ioi 0`: at every `t > 0`,
`(volume.restrict (Set.Ioi 0)).decreasingRearrangement (ENNReal.ofReal ∘ f) t ≤
  ENNReal.ofReal (f t)`. -/
theorem Measure.decreasingRearrangement_ofReal_le_of_antitoneOn_Ioi {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement (fun y ↦ ENNReal.ofReal (f y)) t ≤
      ENNReal.ofReal (f t) :=
  Measure.decreasingRearrangement_le_of_antitoneOn_Ioi
    (fun _ hx _ hy hxy ↦ ENNReal.ofReal_le_ofReal (hf hx hy hxy)) ht

/-- Lower sandwich for an antitone real-valued function `f` on `Set.Ioi 0`: for `0 < s < t`,
`ENNReal.ofReal (f t) ≤
  (volume.restrict (Set.Ioi 0)).decreasingRearrangement (ENNReal.ofReal ∘ f) s`. -/
theorem Measure.ofReal_le_decreasingRearrangement_of_antitoneOn_Ioi {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ioi 0)) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ENNReal.ofReal (f t) ≤
      (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement (fun y ↦ ENNReal.ofReal (f y)) s :=
  Measure.le_decreasingRearrangement_of_antitoneOn_Ioi
    (fun _ hx _ hy hxy ↦ ENNReal.ofReal_le_ofReal (hf hx hy hxy)) hs hst

/-- An antitone real-valued function `f` on `Set.Ioi 0` satisfies
`(volume.restrict (Set.Ioi 0)).decreasingRearrangement (ENNReal.ofReal ∘ f)
  =ᵐ[volume.restrict (Set.Ioi 0)] ENNReal.ofReal ∘ f`. -/
theorem Measure.decreasingRearrangement_ofReal_ae_eq_of_antitoneOn_Ioi {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ioi 0)) :
    (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement (fun y ↦ ENNReal.ofReal (f y))
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun y ↦ ENNReal.ofReal (f y) :=
  Measure.decreasingRearrangement_ae_eq_of_antitoneOn_Ioi
    fun _ hx _ hy hxy ↦ ENNReal.ofReal_le_ofReal (hf hx hy hxy)

/-- For an antitone real-valued function `f` on `Set.Ioi 0` and every `T : ℝ`,
`∫⁻ x in Set.Ioc 0 T, (volume.restrict (Set.Ioi 0)).decreasingRearrangement (ENNReal.ofReal ∘ f) x
  = ∫⁻ x in Set.Ioc 0 T, ENNReal.ofReal (f x)`. -/
theorem Measure.setLIntegral_Ioc_decreasingRearrangement_ofReal_eq_of_antitoneOn_Ioi {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ioi 0)) (T : ℝ) :
    ∫⁻ x in Ioc 0 T,
        (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement (fun y ↦ ENNReal.ofReal (f y)) x =
      ∫⁻ x in Ioc 0 T, ENNReal.ofReal (f x) :=
  Measure.setLIntegral_Ioc_decreasingRearrangement_eq_of_antitoneOn_Ioi
    (fun _ hx _ hy hxy ↦ ENNReal.ofReal_le_ofReal (hf hx hy hxy)) T

private lemma aemeasurable_of_antitoneOn_Ioi {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Ioi 0))
    (hf0 : ∀ x > 0, 0 ≤ f x) : AEMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hae_eq : (fun x ↦ (μ.decreasingRearrangement (fun y ↦ ENNReal.ofReal (f y)) x).toReal)
      =ᵐ[μ] f := by
    filter_upwards [Measure.decreasingRearrangement_ofReal_ae_eq_of_antitoneOn_Ioi hf_anti,
      ae_restrict_mem measurableSet_Ioi] with x hx hxp
    rw [hx, ENNReal.toReal_ofReal (hf0 x hxp)]
  exact ((μ.measurable_decreasingRearrangement _).ennreal_toReal.aemeasurable).congr hae_eq

/-- For any function `h : ℝ → ℝ≥0∞` and any `t : ℝ`,
`∫⁻ x in Set.Ioc 0 t, h x ≤
  ∫⁻ x in Set.Ioc 0 t, (volume.restrict (Set.Ioi 0)).decreasingRearrangement h x`. -/
theorem Measure.setLIntegral_Ioc_le_lintegral_decreasingRearrangement (h : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ x in Ioc 0 t, h x ≤
      ∫⁻ x in Ioc 0 t, (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement h x := by
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hrest : μ.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
  have hmeas_case : ∀ {g : ℝ → ℝ≥0∞}, Measurable g →
      ∫⁻ x in Ioc 0 t, g x ≤ ∫⁻ x in Ioc 0 t, μ.decreasingRearrangement g x := fun {g} hg ↦ by
    rw [μ.lintegral_decreasingRearrangement_eq_iInf_lintegral_sub hg.aemeasurable t]
    refine le_iInf fun c ↦ ?_
    calc ∫⁻ x in Ioc 0 t, g x
        = ∫⁻ x in Ioc 0 t, g x ∂μ := by rw [hrest]
      _ ≤ ∫⁻ x in Ioc 0 t, (g x - c + c) ∂μ := lintegral_mono fun _ ↦ le_tsub_add
      _ = (∫⁻ x in Ioc 0 t, (g x - c) ∂μ) + c * μ (Ioc 0 t) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ (∫⁻ x, (g x - c) ∂μ) + ENNReal.ofReal t * c := by
          have hμt : μ (Ioc 0 t) = ENNReal.ofReal t := by
            dsimp only [μ]
            rw [Measure.restrict_apply' measurableSet_Ioi, inter_eq_left.2 Ioc_subset_Ioi_self,
              Real.volume_Ioc, sub_zero]
          rw [mul_comm c, hμt]
          exact add_le_add (setLIntegral_le_lintegral (Ioc 0 t) _) le_rfl
  rw [lintegral_def]
  refine iSup₂_le fun φ hφ ↦ ?_
  rw [← SimpleFunc.lintegral_eq_lintegral]
  exact (hmeas_case φ.measurable).trans (lintegral_mono fun s ↦ μ.decreasingRearrangement_mono hφ s)

private lemma submajorizes_Ioi_of_antitoneOn_Ioi {f g : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hg_anti : AntitoneOn g (Ioi 0))
    (hle : ∀ t > 0, ∫⁻ x in Ioc 0 t, ENNReal.ofReal (f x) ≤
      ∫⁻ x in Ioc 0 t, ENNReal.ofReal (g x)) :
    Submajorizes (fun x ↦ ENNReal.ofReal (f x)) (volume.restrict (Ioi 0))
      (fun y ↦ ENNReal.ofReal (g y)) (volume.restrict (Ioi 0)) := by
  rw [submajorizes_iff]; intro t ht
  rw [Measure.setLIntegral_Ioc_decreasingRearrangement_ofReal_eq_of_antitoneOn_Ioi hf_anti t,
    Measure.setLIntegral_Ioc_decreasingRearrangement_ofReal_eq_of_antitoneOn_Ioi hg_anti t]
  exact hle t ht

private lemma submajorizes_Ioi_of_integral_Ioc_le {f g : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hg_anti : AntitoneOn g (Ioi 0))
    (hf0 : ∀ x > 0, 0 ≤ f x) (hg0 : ∀ x > 0, 0 ≤ g x)
    (hle : ∀ t > 0, IntegrableOn f (Ioc 0 t) volume ∧ IntegrableOn g (Ioc 0 t) volume ∧
      ∫ x in Ioc 0 t, f x ≤ ∫ x in Ioc 0 t, g x) :
    Submajorizes (fun x ↦ ENNReal.ofReal (f x)) (volume.restrict (Ioi 0))
      (fun y ↦ ENNReal.ofReal (g y)) (volume.restrict (Ioi 0)) := by
  refine submajorizes_Ioi_of_antitoneOn_Ioi hf_anti hg_anti fun t ht ↦ ?_
  obtain ⟨hfi, hgi, hle_t⟩ := hle t ht
  rw [← ofReal_integral_eq_lintegral_ofReal hfi
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hf0 x hx.1),
    ← ofReal_integral_eq_lintegral_ofReal hgi
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hg0 x hx.1)]
  exact ENNReal.ofReal_le_ofReal hle_t

private lemma integrableOn_Ioc_of_antitoneOn_Ici {f : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ici 0)) (hf0 : ∀ x ≥ 0, 0 ≤ f x) (t : ℝ) :
    IntegrableOn f (Ioc 0 t) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := ⟨by simp⟩
  have hf_meas : AEMeasurable f (volume.restrict (Ioc 0 t)) :=
    (aemeasurable_of_antitoneOn_Ioi (hf_anti.mono Ioi_subset_Ici_self)
      (fun x hx ↦ hf0 x hx.le)).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  exact Integrable.of_mem_Icc 0 (f 0) hf_meas
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦
      ⟨hf0 _ hx.1.le, hf_anti (mem_Ici.2 le_rfl) (mem_Ici.2 hx.1.le) hx.1.le⟩)

private lemma submajorizes_Ioi_of_antitoneOn_Ici {f g : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ici 0)) (hg_anti : AntitoneOn g (Ici 0))
    (hf0 : ∀ x ≥ 0, 0 ≤ f x) (hg0 : ∀ x ≥ 0, 0 ≤ g x)
    (hle : ∀ t > 0, ∫ x in Ioc 0 t, f x ≤ ∫ x in Ioc 0 t, g x) :
    Submajorizes (fun x ↦ ENNReal.ofReal (f x)) (volume.restrict (Ioi 0))
      (fun y ↦ ENNReal.ofReal (g y)) (volume.restrict (Ioi 0)) :=
  submajorizes_Ioi_of_integral_Ioc_le (hf_anti.mono Ioi_subset_Ici_self)
    (hg_anti.mono Ioi_subset_Ici_self) (fun x hx ↦ hf0 x hx.le) (fun x hx ↦ hg0 x hx.le)
    fun t ht ↦ ⟨integrableOn_Ioc_of_antitoneOn_Ici hf_anti hf0 t,
      integrableOn_Ioc_of_antitoneOn_Ici hg_anti hg0 t, hle t ht⟩

/-- **Chong's Hardy–Littlewood–Pólya majorization principle (`lintegral` form on `(0, ∞)`).** -/
theorem lintegral_comp_convex_le_of_antitoneOn_Ioi {f g : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hg_anti : AntitoneOn g (Ioi 0))
    (hf0 : ∀ x > 0, 0 ≤ f x) (hg0 : ∀ x > 0, 0 ≤ g x)
    (hle : ∀ t > 0, ∫⁻ x in Ioc 0 t, ENNReal.ofReal (f x) ≤
      ∫⁻ x in Ioc 0 t, ENNReal.ofReal (g x))
    {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ)
    (hΦ_zero : Φ 0 = 0) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (Φ (f x)) ≤ ∫⁻ x in Ioi 0, ENNReal.ofReal (Φ (g x)) :=
  (submajorizes_Ioi_of_antitoneOn_Ioi hf_anti hg_anti hle).lintegral_ofReal_comp_convex_le
    (aemeasurable_of_antitoneOn_Ioi hf_anti hf0) (aemeasurable_of_antitoneOn_Ioi hg_anti hg0)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hf0 x hx)
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ hg0 y hy)
    hΦ_mono hΦ_cvx hΦ_zero

/-- **Chong's Hardy–Littlewood–Pólya majorization principle (integrability on `(0, ∞)` from
antitone profiles on `[0, ∞)`).** -/
theorem integrableOn_comp_convex_of_antitoneOn_Ici {f g : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ici 0)) (hg_anti : AntitoneOn g (Ici 0))
    (hf0 : ∀ x ≥ 0, 0 ≤ f x) (hg0 : ∀ x ≥ 0, 0 ≤ g x)
    (hle : ∀ t > 0, ∫ x in Ioc 0 t, f x ≤ ∫ x in Ioc 0 t, g x)
    {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ)
    (hΦ_zero : Φ 0 = 0) (hgΦ : IntegrableOn (fun x ↦ Φ (g x)) (Ioi 0) volume) :
    IntegrableOn (fun x ↦ Φ (f x)) (Ioi 0) volume :=
  (submajorizes_Ioi_of_antitoneOn_Ici hf_anti hg_anti hf0 hg0 hle).integrable_comp_convex
    (aemeasurable_of_antitoneOn_Ioi (hf_anti.mono Ioi_subset_Ici_self) (fun x hx ↦ hf0 x hx.le))
    (aemeasurable_of_antitoneOn_Ioi (hg_anti.mono Ioi_subset_Ici_self) (fun x hx ↦ hg0 x hx.le))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hf0 x hx.le)
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ hg0 y hy.le)
    hΦ_mono hΦ_cvx hΦ_zero hgΦ

/-- **Chong's Hardy–Littlewood–Pólya majorization principle (Bochner integral form on `[0, ∞)`).**
-/
theorem integral_comp_convex_le_of_antitoneOn_Ici {f g : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ici 0)) (hg_anti : AntitoneOn g (Ici 0))
    (hf0 : ∀ x ≥ 0, 0 ≤ f x) (hg0 : ∀ x ≥ 0, 0 ≤ g x)
    (hle : ∀ t > 0, ∫ x in Ioc 0 t, f x ≤ ∫ x in Ioc 0 t, g x)
    {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ)
    (hΦ_zero : Φ 0 = 0) (hgΦ : IntegrableOn (fun x ↦ Φ (g x)) (Ioi 0) volume) :
    ∫ x in Ioi 0, Φ (f x) ≤ ∫ x in Ioi 0, Φ (g x) :=
  (submajorizes_Ioi_of_antitoneOn_Ici hf_anti hg_anti hf0 hg0 hle).integral_comp_convex_le
    (aemeasurable_of_antitoneOn_Ioi (hf_anti.mono Ioi_subset_Ici_self) (fun x hx ↦ hf0 x hx.le))
    (aemeasurable_of_antitoneOn_Ioi (hg_anti.mono Ioi_subset_Ici_self) (fun x hx ↦ hg0 x hx.le))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hf0 x hx.le)
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ hg0 y hy.le)
    hΦ_mono hΦ_cvx hΦ_zero hgΦ

/-- **Chong's Hardy–Littlewood–Pólya majorization principle (integrability on `(0, ∞)` from
antitone profiles on `(0, ∞)`).** -/
theorem integrableOn_comp_convex_of_antitoneOn_Ioi {f g : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hg_anti : AntitoneOn g (Ioi 0))
    (hf0 : ∀ x > 0, 0 ≤ f x) (hg0 : ∀ x > 0, 0 ≤ g x)
    (hle : ∀ t > 0,
      IntegrableOn f (Ioc 0 t) volume ∧ IntegrableOn g (Ioc 0 t) volume ∧
        ∫ x in Ioc 0 t, f x ≤ ∫ x in Ioc 0 t, g x)
    {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ)
    (hΦ_zero : Φ 0 = 0) (hgΦ : IntegrableOn (fun x ↦ Φ (g x)) (Ioi 0) volume) :
    IntegrableOn (fun x ↦ Φ (f x)) (Ioi 0) volume :=
  (submajorizes_Ioi_of_integral_Ioc_le hf_anti hg_anti hf0 hg0 hle).integrable_comp_convex
    (aemeasurable_of_antitoneOn_Ioi hf_anti hf0) (aemeasurable_of_antitoneOn_Ioi hg_anti hg0)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hf0 x hx)
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ hg0 y hy)
    hΦ_mono hΦ_cvx hΦ_zero hgΦ

/-- **Chong's Hardy–Littlewood–Pólya majorization principle (Bochner integral form on `(0, ∞)`).**
-/
theorem integral_comp_convex_le_of_antitoneOn_Ioi {f g : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Ioi 0)) (hg_anti : AntitoneOn g (Ioi 0))
    (hf0 : ∀ x > 0, 0 ≤ f x) (hg0 : ∀ x > 0, 0 ≤ g x)
    (hle : ∀ t > 0,
      IntegrableOn f (Ioc 0 t) volume ∧ IntegrableOn g (Ioc 0 t) volume ∧
        ∫ x in Ioc 0 t, f x ≤ ∫ x in Ioc 0 t, g x)
    {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_cvx : ConvexOn ℝ (Ici 0) Φ)
    (hΦ_zero : Φ 0 = 0) (hgΦ : IntegrableOn (fun x ↦ Φ (g x)) (Ioi 0) volume) :
    ∫ x in Ioi 0, Φ (f x) ≤ ∫ x in Ioi 0, Φ (g x) :=
  (submajorizes_Ioi_of_integral_Ioc_le hf_anti hg_anti hf0 hg0 hle).integral_comp_convex_le
    (aemeasurable_of_antitoneOn_Ioi hf_anti hf0) (aemeasurable_of_antitoneOn_Ioi hg_anti hg0)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hf0 x hx)
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ hg0 y hy)
    hΦ_mono hΦ_cvx hΦ_zero hgΦ

end AntitoneRearrangement

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Step profile `1_{(0, 2]}` used for non-vacuity and sharpness witnesses on `(0, ∞)`. -/
def convexMajorizationWitnessF (x : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `MeasureTheory.convexMajorizationWitnessF`. -/
theorem convexMajorizationWitnessF_def :
    convexMajorizationWitnessF = (Ioc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) := (rfl)

/-- Pointwise evaluation of `MeasureTheory.convexMajorizationWitnessF`. -/
@[simp, grind =] theorem convexMajorizationWitnessF_apply (x : ℝ) :
    convexMajorizationWitnessF x = (Ioc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x := (rfl)

/-- Step profile `2 · 1_{(0, 1]}` used for non-vacuity and sharpness witnesses on `(0, ∞)`. -/
def convexMajorizationWitnessG (x : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)) x

/-- Definitional unfolding of `MeasureTheory.convexMajorizationWitnessG`. -/
theorem convexMajorizationWitnessG_def :
    convexMajorizationWitnessG = (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)) := (rfl)

/-- Pointwise evaluation of `MeasureTheory.convexMajorizationWitnessG`. -/
@[simp, grind =] theorem convexMajorizationWitnessG_apply (x : ℝ) :
    convexMajorizationWitnessG x = (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)) x := (rfl)

private lemma antitoneOn_indicator_Ioc {b c : ℝ} (hc : 0 ≤ c) :
    AntitoneOn ((Ioc (0 : ℝ) b).indicator (fun _ ↦ c)) (Ioi 0) := by
  intro x hx y _ hxy
  rw [indicator_apply, indicator_apply]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (⟨hx, hxy.trans h1.2⟩ : x ∈ Ioc 0 b) h2
  · exact hc
  · exact le_rfl

private lemma witness_majorization_Ioc {t : ℝ} (ht : 0 < t) :
    IntegrableOn convexMajorizationWitnessF (Ioc 0 t) volume ∧
      IntegrableOn convexMajorizationWitnessG (Ioc 0 t) volume ∧
      ∫ x in Ioc 0 t, convexMajorizationWitnessF x ≤
        ∫ x in Ioc 0 t, convexMajorizationWitnessG x := by
  have hf_int : IntegrableOn convexMajorizationWitnessF (Ioc 0 t) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc
  have hg_int : IntegrableOn convexMajorizationWitnessG (Ioc 0 t) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc
  have hf_val : ∫ x in Ioc 0 t, convexMajorizationWitnessF x = min t 2 := by
    rw [convexMajorizationWitnessF_def, setIntegral_indicator measurableSet_Ioc,
      setIntegral_const, smul_eq_mul, mul_one, Ioc_inter_Ioc, max_self, Measure.real,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min ht.le (by norm_num))]
  have hg_val : ∫ x in Ioc 0 t, convexMajorizationWitnessG x = 2 * min t 1 := by
    rw [convexMajorizationWitnessG_def, setIntegral_indicator measurableSet_Ioc,
      setIntegral_const, smul_eq_mul, mul_comm, Ioc_inter_Ioc, max_self, Measure.real,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min ht.le zero_le_one)]
  refine ⟨hf_int, hg_int, ?_⟩
  rw [hf_val, hg_val]
  rcases le_total t 1 with ht1 | ht1
  · rw [min_eq_left (ht1.trans (by norm_num)), min_eq_left ht1]; linarith
  · rw [min_eq_right ht1]; exact (min_le_right t 2).trans (by norm_num)

private lemma setIntegral_Ioi_indicator_Ioc (b c : ℝ) (hb : 0 ≤ b) :
    ∫ x in Ioi 0, (Ioc (0 : ℝ) b).indicator (fun _ ↦ c) x = b * c := by
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hb]

/-- **Positive strict witness for convex majorization on `(0, ∞)`.** The step profiles
`f = 1_{(0, 2]}` and `g = 2 · 1_{(0, 1]}` satisfy every hypothesis of Chong's theorem on `(0, ∞)`
and exhibit strict inequality `∫_0^∞ f(x)^2 dx = 2 < 4 = ∫_0^∞ g(x)^2 dx`. -/
theorem integral_convexMajorizationWitnessF_sq_lt_witnessG :
    AntitoneOn convexMajorizationWitnessF (Ioi 0) ∧
      AntitoneOn convexMajorizationWitnessG (Ioi 0) ∧
      (∀ t > 0, IntegrableOn convexMajorizationWitnessF (Ioc 0 t) volume ∧
        IntegrableOn convexMajorizationWitnessG (Ioc 0 t) volume ∧
        ∫ x in Ioc 0 t, convexMajorizationWitnessF x ≤
          ∫ x in Ioc 0 t, convexMajorizationWitnessG x) ∧
      (∫ x in Ioi 0, convexMajorizationWitnessF x ^ 2) = 2 ∧
      (∫ x in Ioi 0, convexMajorizationWitnessG x ^ 2) = 4 ∧
      ∫ x in Ioi 0, convexMajorizationWitnessF x ^ 2 <
        ∫ x in Ioi 0, convexMajorizationWitnessG x ^ 2 := by
  have hfsq : (fun x ↦ convexMajorizationWitnessF x ^ 2) =
      (Ioc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp only [convexMajorizationWitnessF_apply, indicator_apply]; split_ifs <;> norm_num
  have hgsq : (fun x ↦ convexMajorizationWitnessG x ^ 2) =
      (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (4 : ℝ)) := by
    ext x; simp only [convexMajorizationWitnessG_apply, indicator_apply]; split_ifs <;> norm_num
  have hIf : (∫ x in Ioi 0, convexMajorizationWitnessF x ^ 2) = 2 := by
    rw [hfsq, setIntegral_Ioi_indicator_Ioc 2 1 (by norm_num), mul_one]
  have hIg : (∫ x in Ioi 0, convexMajorizationWitnessG x ^ 2) = 4 := by
    rw [hgsq, setIntegral_Ioi_indicator_Ioc 1 4 zero_le_one, one_mul]
  exact ⟨antitoneOn_indicator_Ioc zero_le_one, antitoneOn_indicator_Ioc zero_le_two,
    fun _ ht ↦ witness_majorization_Ioc ht, hIf, hIg, by linarith⟩

/-- `Real.sqrt` is not convex on `Set.Ici 0`. -/
theorem not_convexOn_sqrt_Ici : ¬ ConvexOn ℝ (Ici (0 : ℝ)) Real.sqrt := by
  intro hcvx
  have h := hcvx.2 (mem_Ici.2 le_rfl) (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 4))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sqrt_zero] at h
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [show (1 / 2 : ℝ) * 4 = 2 by norm_num, hsqrt4] at h
  have hsq : Real.sqrt 2 ^ 2 ≤ 1 ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [Real.sq_sqrt zero_le_two] at hsq; norm_num at hsq

/-- **Sharpness of convexity (`Φ(u) = √u`).** For `Real.sqrt`, the step profiles `f = 1_{(0, 2]}`
and `g = 2 · 1_{(0, 1]}` satisfy every majorization hypothesis on `(0, ∞)` yet strictly reverse
Chong's inequality: `∫_0^∞ √(g(x)) dx = √2 < 2 = ∫_0^∞ √(f(x)) dx`. -/
theorem integral_sqrt_convexMajorizationWitnessG_lt_witnessF :
    AntitoneOn convexMajorizationWitnessF (Ioi 0) ∧
      AntitoneOn convexMajorizationWitnessG (Ioi 0) ∧
      (∀ t > 0, IntegrableOn convexMajorizationWitnessF (Ioc 0 t) volume ∧
        IntegrableOn convexMajorizationWitnessG (Ioc 0 t) volume ∧
        ∫ x in Ioc 0 t, convexMajorizationWitnessF x ≤
          ∫ x in Ioc 0 t, convexMajorizationWitnessG x) ∧
      MonotoneOn Real.sqrt (Ici 0) ∧ Real.sqrt 0 = 0 ∧ ¬ ConvexOn ℝ (Ici (0 : ℝ)) Real.sqrt ∧
      (∫ x in Ioi 0, Real.sqrt (convexMajorizationWitnessG x)) = Real.sqrt 2 ∧
      (∫ x in Ioi 0, Real.sqrt (convexMajorizationWitnessF x)) = 2 ∧
      ∫ x in Ioi 0, Real.sqrt (convexMajorizationWitnessG x) <
        ∫ x in Ioi 0, Real.sqrt (convexMajorizationWitnessF x) := by
  have hmono : MonotoneOn Real.sqrt (Ici 0) := fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy
  have hsf : (fun x ↦ Real.sqrt (convexMajorizationWitnessF x)) =
      (Ioc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp only [convexMajorizationWitnessF_apply, indicator_apply]; split_ifs <;> simp
  have hsg : (fun x ↦ Real.sqrt (convexMajorizationWitnessG x)) =
      (Ioc (0 : ℝ) 1).indicator (fun _ ↦ Real.sqrt 2) := by
    ext x; simp only [convexMajorizationWitnessG_apply, indicator_apply]; split_ifs <;> simp
  have hIf : (∫ x in Ioi 0, Real.sqrt (convexMajorizationWitnessF x)) = 2 := by
    rw [hsf, setIntegral_Ioi_indicator_Ioc 2 1 (by norm_num), mul_one]
  have hIg : (∫ x in Ioi 0, Real.sqrt (convexMajorizationWitnessG x)) = Real.sqrt 2 := by
    rw [hsg, setIntegral_Ioi_indicator_Ioc 1 (Real.sqrt 2) zero_le_one, one_mul]
  have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  exact ⟨antitoneOn_indicator_Ioc zero_le_one, antitoneOn_indicator_Ioc zero_le_two,
    fun _ ht ↦ witness_majorization_Ioc ht, hmono, Real.sqrt_zero, not_convexOn_sqrt_Ici,
    hIg, hIf, by rw [hIg, hIf]; exact hlt⟩

/-- On `(Ioc 0 2, volume)` vs `(Ioc 0 1, volume)`, the constant profile `1` is submajorized by
`2`. -/
theorem submajorizes_const_one_Ioc_two_const_two_Ioc_one :
    Submajorizes (fun _ : ℝ ↦ ENNReal.ofReal 1) (volume.restrict (Ioc 0 2))
      (fun _ : ℝ ↦ ENNReal.ofReal 2) (volume.restrict (Ioc 0 1)) := by
  rw [submajorizes_iff_forall_lintegral_sub_le aemeasurable_const aemeasurable_const]
  intro c
  rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioc, Real.volume_Ioc, sub_zero, sub_zero,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rcases le_or_gt 1 c with hc | hc
  · rw [tsub_eq_zero_of_le hc, zero_mul]; exact zero_le
  · have h2 : (2 : ℝ≥0∞) * (1 - c) = 2 - 2 * c := by
      refine ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ne_top_of_lt hc)) ?_
      rw [← mul_add, tsub_add_cancel_of_le hc.le, mul_one]
    rw [mul_comm, h2, mul_one]
    exact tsub_le_tsub_left (le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)) 2

/-- **Sharpness of `Φ 0 = 0`.** The affine monotone convex function `Φ(u) = u + 1` has
`Φ 0 = 1 ≠ 0`, and across `Ioc 0 2` vs `Ioc 0 1` (`1` vs `2`) submajorization holds while the
integral inequality reverses strictly: `∫ x in Ioc 0 1, (2 + 1) = 3 < 4 = ∫ x in Ioc 0 2, (1 + 1)`.
-/
theorem integral_add_one_const_two_Ioc_one_lt_const_one_Ioc_two :
    let Φ : ℝ → ℝ := fun u ↦ u + 1
    MonotoneOn Φ (Ici 0) ∧ ConvexOn ℝ (Ici 0) Φ ∧ Φ 0 ≠ 0 ∧
      Submajorizes (fun _ : ℝ ↦ ENNReal.ofReal 1) (volume.restrict (Ioc 0 2))
        (fun _ : ℝ ↦ ENNReal.ofReal 2) (volume.restrict (Ioc 0 1)) ∧
      (∫ _ in Ioc (0 : ℝ) 1, Φ 2) = 3 ∧
      (∫ _ in Ioc (0 : ℝ) 2, Φ 1) = 4 ∧
      (∫ _ in Ioc (0 : ℝ) 1, Φ 2) < ∫ _ in Ioc (0 : ℝ) 2, Φ 1 := by
  intro Φ
  have hmono : MonotoneOn Φ (Ici 0) := fun _ _ _ _ hxy ↦ add_le_add_left hxy 1
  have hcvx : ConvexOn ℝ (Ici 0) Φ :=
    (convexOn_id (convex_Ici 0)).add (convexOn_const 1 (convex_Ici 0))
  have h1 : (∫ _ in Ioc (0 : ℝ) 1, Φ 2) = 3 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one]
    norm_num [Φ]
  have h2 : (∫ _ in Ioc (0 : ℝ) 2, Φ 1) = 4 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num [Φ]
  exact ⟨hmono, hcvx, by norm_num [Φ], submajorizes_const_one_Ioc_two_const_two_Ioc_one, h1, h2,
    by linarith⟩

end Witnesses

end MeasureTheory
