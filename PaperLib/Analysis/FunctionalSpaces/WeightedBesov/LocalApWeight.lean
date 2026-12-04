module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Local Muckenhoupt Weights, Weighted $L^p$ Spaces, and Convolution Estimates

This module develops local Muckenhoupt $A_p^{\mathrm{loc}}$ weights (Rychkov 2001) on
`EuclideanSpace ℝ (Fin d)`, exponential weights $w_\mu(x) = e^{-\mu \|x\|}$, polynomial weights
$P(x) = (1 + \|x\|^{d+1})^{-1}$, weighted $L^p$ measures `weightedVolume`, weight comparisons,
weighted Hölder and interpolation inequalities, and weighted convolution compatibility estimates.

## Main declarations

* `MeasureTheory.expWeight`, `MeasureTheory.rychkovPolyWeight`, `MeasureTheory.weightedVolume`:
  exponential and polynomial spatial weights on `EuclideanSpace ℝ (Fin d)` and the weighted
  Lebesgue measure `volume.withDensity (fun x ↦ ENNReal.ofReal (w x))`.
* `MeasureTheory.expWeight_div_le`, `MeasureTheory.rychkovPolyWeight_div_le`,
  `MeasureTheory.integrable_rychkovPolyWeight`, `MeasureTheory.expWeight_le_rychkovPolyWeight_mul`:
  submultiplicative ratio bounds, global integrability of the polynomial weight, and the
  quantitative exponential-to-polynomial domination estimate.
* `MeasureTheory.apLocCube`, `MeasureTheory.volume_apLocCube`, `MeasureTheory.apLocConst`,
  `MeasureTheory.IsApLocWeight`:
  axis-aligned cubes of side length at most `1`, the local Muckenhoupt $A_p^{\mathrm{loc}}$
  characteristic, and the `IsApLocWeight` predicate.
* `MeasureTheory.apLocConst_expWeight_le`, `MeasureTheory.isApLocWeight_expWeight`,
  `MeasureTheory.isApLocWeight_rychkovPolyWeight`:
  positive $A_p^{\mathrm{loc}}$ witnesses for exponential and polynomial weights.
* `MeasureTheory.not_isApLocWeight_zero`, `MeasureTheory.not_isApLocWeight_expSq`:
  negative $A_p^{\mathrm{loc}}$ witnesses on `EuclideanSpace ℝ (Fin 1)`.
* `MeasureTheory.eLpNorm_weightedVolume_eq_mul_rpow`,
  `MeasureTheory.eLpNorm_weightedVolume_top_eq`,
  `MeasureTheory.eLpNorm_weightedVolume_mono_weight`,
  `MeasureTheory.eLpNorm_expWeight_mono`, `MeasureTheory.eLpNorm_expWeight_le_volume`,
  `MeasureTheory.eLpNorm_expWeight_le_rychkovPolyWeight`,
  `MeasureTheory.eLpNorm_mul_expWeight_le`, `MeasureTheory.eLpNorm_weightedVolume_interpol_le`:
  weighted $L^p$ norm calculus, weight-comparison bounds, weighted Hölder inequality, and
  logarithmic convexity / interpolation.
* `MeasureTheory.eLpNorm_convolution_expWeight_le_abs`,
  `MeasureTheory.eLpNorm_convolution_expWeight_le_young`,
  `MeasureTheory.eLpNorm_convolution_expWeight_le`,
  `MeasureTheory.eLpNorm_convolution_rychkovPolyWeight_le`,
  `MeasureTheory.eLpNorm_convolution_rychkovPolyWeight_le_of_support`:
  weighted convolution compatibility and Young inequalities for exponential and polynomial weights.
-/

@[expose] public section

open scoped ENNReal NNReal Convolution

namespace MeasureTheory

noncomputable section

/-! ### Exponential and polynomial spatial weights -/

section Weights

/-- Exponential spatial weight $w_\mu(x) = e^{-\mu \|x\|}$ on `EuclideanSpace ℝ (Fin d)`. -/
def expWeight {d : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-μ * ‖x‖)

lemma expWeight_def {d : ℕ} (μ : ℝ) : expWeight (d := d) μ = fun x ↦ Real.exp (-μ * ‖x‖) := rfl

@[simp, grind =]
lemma expWeight_apply {d : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    expWeight μ x = Real.exp (-μ * ‖x‖) := rfl

/-- Polynomial spatial weight $P(x) = (1 + \|x\|^{d+1})^{-1}$ on `EuclideanSpace ℝ (Fin d)`. -/
def rychkovPolyWeight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := (1 + ‖x‖ ^ (d + 1))⁻¹

lemma rychkovPolyWeight_def (d : ℕ) : rychkovPolyWeight d = fun x ↦ (1 + ‖x‖ ^ (d + 1))⁻¹ := rfl

@[simp, grind =]
lemma rychkovPolyWeight_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rychkovPolyWeight d x = (1 + ‖x‖ ^ (d + 1))⁻¹ := rfl

/-- The measure obtained by weighting Lebesgue measure `volume` by a real-valued density `w`
via `ENNReal.ofReal ∘ w`. -/
def weightedVolume {E : Type*} [MeasureSpace E] (w : E → ℝ) : Measure E :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (w x))

lemma weightedVolume_def {E : Type*} [MeasureSpace E] (w : E → ℝ) :
    weightedVolume w = volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) := rfl

@[simp, grind =]
lemma weightedVolume_apply {E : Type*} [MeasureSpace E] (w : E → ℝ) {s : Set E}
    (hs : MeasurableSet s) :
    weightedVolume w s = ∫⁻ x in s, ENNReal.ofReal (w x) ∂volume := by
  rw [weightedVolume_def, withDensity_apply _ hs]

/-- The exponential weight `expWeight μ x` is strictly positive everywhere. -/
theorem expWeight_pos {d : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 < expWeight μ x :=
  Real.exp_pos _

/-- The exponential weight `expWeight μ x` is nonnegative everywhere. -/
theorem expWeight_nonneg {d : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ expWeight μ x :=
  (expWeight_pos μ x).le

/-- The exponential weight is continuous. -/
theorem continuous_expWeight {d : ℕ} (μ : ℝ) : Continuous (expWeight (d := d) μ) := by
  rw [expWeight_def]; fun_prop

/-- The exponential weight is measurable. -/
theorem measurable_expWeight {d : ℕ} (μ : ℝ) : Measurable (expWeight (d := d) μ) :=
  (continuous_expWeight μ).measurable

@[grind =]
theorem expWeight_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : expWeight (0 : ℝ) x = 1 := by
  simp [expWeight_apply]

@[grind =]
theorem expWeight_at_zero {d : ℕ} (μ : ℝ) : expWeight μ (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [expWeight_apply]

/-- For `0 ≤ μ`, the exponential weight `expWeight μ x` is bounded above by `1`. -/
theorem expWeight_le_one {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ (Fin d)) :
    expWeight μ x ≤ 1 := by
  rw [expWeight_apply, Real.exp_le_one_iff]; nlinarith [norm_nonneg x]

/-- `expWeight μ x` is antitone in the decay parameter `μ`. -/
theorem expWeight_anti {d : ℕ} {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (x : EuclideanSpace ℝ (Fin d)) :
    expWeight μ₂ x ≤ expWeight μ₁ x := by
  rw [expWeight_apply, expWeight_apply, Real.exp_le_exp]; nlinarith [norm_nonneg x]

/-- Submultiplicative ratio bound `w_μ(x) / w_μ(y) ≤ exp(|μ| ‖x - y‖)`. -/
theorem expWeight_div_le {d : ℕ} (μ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    expWeight μ x / expWeight μ y ≤ Real.exp (|μ| * ‖x - y‖) := by
  rw [expWeight_apply, expWeight_apply, ← Real.exp_sub, Real.exp_le_exp,
    show -μ * ‖x‖ - -μ * ‖y‖ = μ * (‖y‖ - ‖x‖) by ring]
  calc μ * (‖y‖ - ‖x‖) ≤ |μ * (‖y‖ - ‖x‖)| := le_abs_self _
    _ = |μ| * |‖y‖ - ‖x‖| := abs_mul _ _
    _ ≤ |μ| * ‖y - x‖ := by gcongr; exact abs_norm_sub_norm_le y x
    _ = |μ| * ‖x - y‖ := by rw [norm_sub_rev]

/-- Power identity `(w_μ(x))^r = w_{r μ}(x)`. -/
theorem expWeight_rpow_eq {d : ℕ} (μ r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    expWeight μ x ^ r = expWeight (r * μ) x := by
  rw [expWeight_apply, expWeight_apply, ← Real.exp_mul]; congr 1; ring

/-- Product identity `w_{μ₁}(x) * w_{μ₂}(x) = w_{μ₁ + μ₂}(x)`. -/
theorem expWeight_mul_eq {d : ℕ} (μ₁ μ₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    expWeight μ₁ x * expWeight μ₂ x = expWeight (μ₁ + μ₂) x := by
  rw [expWeight_apply, expWeight_apply, expWeight_apply, ← Real.exp_add]; congr 1; ring

/-- The polynomial weight `rychkovPolyWeight d x` is strictly positive everywhere. -/
theorem rychkovPolyWeight_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < rychkovPolyWeight d x := by
  rw [rychkovPolyWeight_apply]; positivity

/-- The polynomial weight `rychkovPolyWeight d x` is nonnegative everywhere. -/
theorem rychkovPolyWeight_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rychkovPolyWeight d x :=
  (rychkovPolyWeight_pos d x).le

/-- The polynomial weight `rychkovPolyWeight d x` is bounded above by `1`. -/
theorem rychkovPolyWeight_le_one (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rychkovPolyWeight d x ≤ 1 := by
  rw [rychkovPolyWeight_apply]
  exact inv_le_one_of_one_le₀ (by linarith [pow_nonneg (norm_nonneg x) (d + 1)])

/-- The polynomial weight is continuous. -/
theorem continuous_rychkovPolyWeight (d : ℕ) : Continuous (rychkovPolyWeight d) := by
  rw [rychkovPolyWeight_def]
  exact Continuous.inv₀ (continuous_const.add (continuous_norm.pow (d + 1))) fun _ ↦ by positivity

/-- The polynomial weight is measurable. -/
theorem measurable_rychkovPolyWeight (d : ℕ) : Measurable (rychkovPolyWeight d) :=
  (continuous_rychkovPolyWeight d).measurable

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ (n + 1) ≤ (2 : ℝ) ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by
  have hmid := (convexOn_pow (n + 1)).2 ha hb
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring, div_pow,
    div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))] at hmid
  calc (a + b) ^ (n + 1)
      ≤ (1 / 2 * a ^ (n + 1) + 1 / 2 * b ^ (n + 1)) * (2 : ℝ) ^ (n + 1) := hmid
    _ = (2 : ℝ) ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by rw [pow_succ]; ring

/-- The polynomial weight `rychkovPolyWeight d` is globally integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_rychkovPolyWeight (d : ℕ) :
    Integrable (rychkovPolyWeight d) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; push_cast; linarith
  refine ((integrable_one_add_norm (E := EuclideanSpace ℝ (Fin d)) (μ := volume)
      (r := ((d + 1 : ℕ) : ℝ)) hdim).const_mul ((2 : ℝ) ^ d)).mono'
    (continuous_rychkovPolyWeight d).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (rychkovPolyWeight_pos d x), rychkovPolyWeight_apply,
    Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    inv_le_iff_one_le_mul₀' (by positivity : 0 < 1 + ‖x‖ ^ (d + 1)), mul_div_assoc',
    one_le_div (by positivity : 0 < (1 + ‖x‖) ^ (d + 1)), mul_comm]
  simpa [one_pow] using add_pow_le_two_pow_mul zero_le_one (norm_nonneg x) d

/-- Submultiplicative ratio bound for the polynomial weight:
`P(x) / P(y) ≤ 2^d (1 + ‖x - y‖^(d + 1))`. -/
theorem rychkovPolyWeight_div_le (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    rychkovPolyWeight d x / rychkovPolyWeight d y ≤ (2 : ℝ) ^ d * (1 + ‖x - y‖ ^ (d + 1)) := by
  rw [rychkovPolyWeight_apply, rychkovPolyWeight_apply, div_inv_eq_mul, inv_mul_eq_div,
    div_le_iff₀ (by positivity : 0 < 1 + ‖x‖ ^ (d + 1))]
  have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    have := norm_add_le x (y - x); rwa [add_sub_cancel, norm_sub_rev] at this
  have hpow : ‖y‖ ^ (d + 1) ≤ (2 : ℝ) ^ d * (‖x‖ ^ (d + 1) + ‖x - y‖ ^ (d + 1)) :=
    (pow_le_pow_left₀ (norm_nonneg y) htri (d + 1)).trans
      (add_pow_le_two_pow_mul (norm_nonneg x) (norm_nonneg (x - y)) d)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hprod : 0 ≤ ‖x‖ ^ (d + 1) * ‖x - y‖ ^ (d + 1) := by positivity
  nlinarith [hprod]

/-- Quantitative domination of the exponential weight by the polynomial weight:
for `0 < μ ≤ μ_star`,
`expWeight μ x ≤ 2 * (μ_star ^ (d + 1) + (d + 1)!) * μ ^ (-(d + 1)) * rychkovPolyWeight d x`. -/
theorem expWeight_le_rychkovPolyWeight_mul {d : ℕ} {μ μ_star : ℝ} (hμ : 0 < μ) (hμle : μ ≤ μ_star)
    (x : EuclideanSpace ℝ (Fin d)) :
    expWeight μ x ≤
      2 * (μ_star ^ (d + 1) + ((d + 1).factorial : ℝ)) * μ ^ (-((d + 1 : ℕ) : ℝ)) *
        rychkovPolyWeight d x := by
  rw [expWeight_apply, rychkovPolyWeight_apply, Real.rpow_neg hμ.le, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + ‖x‖ ^ (d + 1)), mul_comm]
  have hμpow : (0 : ℝ) < μ ^ (d + 1) := pow_pos hμ (d + 1)
  have hμs : 0 ≤ μ_star := hμ.le.trans hμle
  have hterm1 : Real.exp (-μ * ‖x‖) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [norm_nonneg x]
  have hterm2 : ‖x‖ ^ (d + 1) * Real.exp (-μ * ‖x‖) ≤
      ((d + 1).factorial : ℝ) * (μ ^ (d + 1))⁻¹ := by
    rw [show Real.exp (-μ * ‖x‖) = (Real.exp (μ * ‖x‖))⁻¹ by rw [← Real.exp_neg]; ring_nf,
      mul_inv_le_iff₀ (Real.exp_pos _)]
    have h1 : μ ^ (d + 1) * ‖x‖ ^ (d + 1) ≤ ((d + 1).factorial : ℝ) * Real.exp (μ * ‖x‖) := by
      rw [← mul_pow]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (d + 1).factorial)).mp
        (Real.pow_div_factorial_le_exp (μ * ‖x‖) (mul_nonneg hμ.le (norm_nonneg x)) (d + 1))]
    calc ‖x‖ ^ (d + 1) = (μ ^ (d + 1))⁻¹ * (μ ^ (d + 1) * ‖x‖ ^ (d + 1)) := by
          field_simp [hμpow.ne']
      _ ≤ (μ ^ (d + 1))⁻¹ * (((d + 1).factorial : ℝ) * Real.exp (μ * ‖x‖)) := by gcongr
      _ = ((d + 1).factorial : ℝ) * (μ ^ (d + 1))⁻¹ * Real.exp (μ * ‖x‖) := by ring
  have h1_bound : (1 : ℝ) ≤ μ_star ^ (d + 1) * (μ ^ (d + 1))⁻¹ := by
    rw [le_mul_inv_iff₀ hμpow, one_mul]; exact pow_le_pow_left₀ hμ.le hμle (d + 1)
  have hnn : 0 ≤ (μ_star ^ (d + 1) + ((d + 1).factorial : ℝ)) * (μ ^ (d + 1))⁻¹ := by positivity
  linarith [hterm1.trans h1_bound, hterm2]

end Weights

/-! ### Local Muckenhoupt $A_p^{\mathrm{loc}}$ weights -/

section LocalAp

/-- Closed axis-aligned cube `[a_0, a_0 + r] × ⋯ × [a_{d-1}, a_{d-1} + r]` in
`EuclideanSpace ℝ (Fin d)`. -/
def apLocCube {d : ℕ} (a : Fin d → ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (a i + r)}

lemma apLocCube_def {d : ℕ} (a : Fin d → ℝ) (r : ℝ) :
    apLocCube a r = {x | ∀ i, x i ∈ Set.Icc (a i) (a i + r)} := rfl

@[simp, grind =]
lemma mem_apLocCube_iff {d : ℕ} (a : Fin d → ℝ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ apLocCube a r ↔ ∀ i, x i ∈ Set.Icc (a i) (a i + r) := Iff.rfl

/-- Every `apLocCube a r` is measurable. -/
theorem measurableSet_apLocCube {d : ℕ} (a : Fin d → ℝ) (r : ℝ) :
    MeasurableSet (apLocCube a r) := by
  have h : apLocCube a r = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) |
      x i ∈ Set.Icc (a i) (a i + r)} := by ext x; simp [mem_apLocCube_iff]
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma isCompact_apLocCube {d : ℕ} (a : Fin d → ℝ) (r : ℝ) : IsCompact (apLocCube a r) := by
  have h : apLocCube a r = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
      Set.univ.pi (fun i ↦ Set.Icc (a i) (a i + r)) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩,
      fun ⟨_, hy, hx⟩ i ↦ hx ▸ hy i (Set.mem_univ i)⟩
  rw [h]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- The Lebesgue measure of `apLocCube a r` equals `ENNReal.ofReal (r ^ d)` for `0 ≤ r`. -/
theorem volume_apLocCube {d : ℕ} (a : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (apLocCube a r) = ENNReal.ofReal (r ^ d) := by
  have hpre : apLocCube a r =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun i ↦ Set.Icc (a i) (a i + r)) := by
    ext x; exact ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i (Set.mem_univ i)⟩
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_pow hr]

private lemma norm_sub_le_of_mem_apLocCube {d : ℕ} {a : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ apLocCube a r) (hy : y ∈ apLocCube a r) :
    ‖x - y‖ ≤ r * Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  have hcoord : ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ r ^ 2 := fun i ↦ by
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have habs : |x i - y i| ≤ r :=
      abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc √(∑ i : Fin d, ‖(x - y) i‖ ^ 2)
      ≤ √(∑ _i : Fin d, r ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hcoord i)
    _ = √((d : ℝ) * r ^ 2) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = r * √(d : ℝ) := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr, mul_comm]

/-- The local Muckenhoupt $A_p^{\mathrm{loc}}$ characteristic (Rychkov 2001) of a weight `w`
on `EuclideanSpace ℝ (Fin d)`, taking the supremum over cubes of side length `0 < r ≤ 1`. -/
def apLocConst {d : ℕ} (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (a : Fin d → ℝ) (r : ℝ) (_ : 0 < r) (_ : r ≤ 1),
    (ENNReal.ofReal (r ^ d))⁻¹ ^ p *
      (∫⁻ x in apLocCube a r, ENNReal.ofReal (w x)) *
      (∫⁻ x in apLocCube a r, ENNReal.ofReal (w x) ^ (-(1 / (p - 1)))) ^ (p - 1)

lemma apLocConst_def {d : ℕ} (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    apLocConst p w =
      ⨆ (a : Fin d → ℝ) (r : ℝ) (_ : 0 < r) (_ : r ≤ 1),
        (ENNReal.ofReal (r ^ d))⁻¹ ^ p *
          (∫⁻ x in apLocCube a r, ENNReal.ofReal (w x)) *
          (∫⁻ x in apLocCube a r, ENNReal.ofReal (w x) ^ (-(1 / (p - 1)))) ^ (p - 1) := rfl

/-- Predicate stating that `w : EuclideanSpace ℝ (Fin d) → ℝ` is a local Muckenhoupt
$A_p^{\mathrm{loc}}$ weight (Rychkov 2001, Definition 1.1). -/
def IsApLocWeight {d : ℕ} (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  1 < p ∧ LocallyIntegrable w volume ∧ (∀ x, 0 < w x) ∧ apLocConst p w < ∞

@[simp, grind =]
lemma isApLocWeight_iff {d : ℕ} (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsApLocWeight p w ↔
      1 < p ∧ LocallyIntegrable w volume ∧ (∀ x, 0 < w x) ∧ apLocConst p w < ∞ := Iff.rfl

private lemma apLocConst_le_of_ratio_bound {d : ℕ} {p C : ℝ} (hp : 1 < p) (hC : 0 < C)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (hratio : ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      ∀ x ∈ apLocCube a r, ∀ y ∈ apLocCube a r, w x / w y ≤ C) :
    apLocConst p w ≤ ENNReal.ofReal C := by
  rw [apLocConst_def]
  refine iSup_le fun a ↦ iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun hr1 ↦ ?_
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (isCompact_apLocCube a r).exists_isMinOn
    ⟨WithLp.toLp 2 a, fun _ ↦ ⟨le_rfl, by linarith⟩⟩ hw_cont.continuousOn
  have hwy₀ : 0 < w y₀ := hw_pos y₀
  set V : ℝ≥0∞ := ENNReal.ofReal (r ^ d)
  have hV_pos : 0 < V := ENNReal.ofReal_pos.mpr (pow_pos hr d)
  have hvol : volume (apLocCube a r) = V := volume_apLocCube a hr.le
  have hupper : ∫⁻ x in apLocCube a r, ENNReal.ofReal (w x) ≤
      ENNReal.ofReal C * ENNReal.ofReal (w y₀) * V :=
    (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal C * ENNReal.ofReal (w y₀))
      (measurableSet_apLocCube a r) fun x hx ↦ by
      rw [← ENNReal.ofReal_mul hC.le]
      exact ENNReal.ofReal_le_ofReal
        ((div_le_iff₀ hwy₀).mp (hratio a r hr hr1 x hx y₀ hy₀_mem))).trans_eq
      (by rw [setLIntegral_const, hvol])
  have hlower : ∫⁻ x in apLocCube a r, ENNReal.ofReal (w x) ^ (-(1 / (p - 1))) ≤
      ENNReal.ofReal (w y₀) ^ (-(1 / (p - 1))) * V :=
    (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (w y₀) ^ (-(1 / (p - 1))))
      (measurableSet_apLocCube a r) fun x hx ↦ by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hy₀_min hx)) (by positivity))).trans_eq
      (by rw [setLIntegral_const, hvol])
  have hlower_pow : (∫⁻ x in apLocCube a r, ENNReal.ofReal (w x) ^ (-(1 / (p - 1)))) ^ (p - 1) ≤
      (ENNReal.ofReal (w y₀))⁻¹ * V ^ (p - 1) :=
    (ENNReal.rpow_le_rpow hlower hp1.le).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul, neg_mul,
        one_div_mul_cancel hp1.ne', ENNReal.rpow_neg_one]
  calc V⁻¹ ^ p * (∫⁻ x in apLocCube a r, ENNReal.ofReal (w x)) *
        (∫⁻ x in apLocCube a r, ENNReal.ofReal (w x) ^ (-(1 / (p - 1)))) ^ (p - 1)
      ≤ V⁻¹ ^ p * (ENNReal.ofReal C * ENNReal.ofReal (w y₀) * V) *
        ((ENNReal.ofReal (w y₀))⁻¹ * V ^ (p - 1)) := by gcongr
    _ = ENNReal.ofReal C * (ENNReal.ofReal (w y₀) * (ENNReal.ofReal (w y₀))⁻¹) *
        (V⁻¹ ^ p * (V * V ^ (p - 1))) := by ring
    _ = ENNReal.ofReal C := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hwy₀).ne' ENNReal.ofReal_ne_top, mul_one]
        have hVpow : V * V ^ (p - 1) = V ^ p := by
          nth_rw 1 [← ENNReal.rpow_one V]
          rw [← ENNReal.rpow_add 1 (p - 1) hV_pos.ne' ENNReal.ofReal_ne_top]; ring_nf
        rw [hVpow, ENNReal.inv_rpow, ENNReal.inv_mul_cancel
          (ENNReal.rpow_pos hV_pos ENNReal.ofReal_ne_top).ne'
          (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top), mul_one]

/-- Quantitative local Muckenhoupt bound for the exponential weight:
`apLocConst p (expWeight μ) ≤ ENNReal.ofReal (Real.exp (|μ| * √d))`. -/
theorem apLocConst_expWeight_le {d : ℕ} {p : ℝ} (hp : 1 < p) (μ : ℝ) :
    apLocConst p (expWeight (d := d) μ) ≤ ENNReal.ofReal (Real.exp (|μ| * Real.sqrt d)) := by
  refine apLocConst_le_of_ratio_bound hp (Real.exp_pos _) (continuous_expWeight μ)
    (expWeight_pos μ) fun a r hr hr1 x hx y hy ↦ (expWeight_div_le μ x y).trans ?_
  apply Real.exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_left ((norm_sub_le_of_mem_apLocCube hr.le hx hy).trans ?_)
    (abs_nonneg μ)
  simpa using mul_le_mul_of_nonneg_right hr1 (Real.sqrt_nonneg d)

/-- Every exponential weight `expWeight μ` lies in the local Muckenhoupt class `IsApLocWeight p`
for `1 < p`. -/
theorem isApLocWeight_expWeight {d : ℕ} {p : ℝ} (hp : 1 < p) (μ : ℝ) :
    IsApLocWeight p (expWeight (d := d) μ) :=
  ⟨hp, (continuous_expWeight μ).locallyIntegrable, expWeight_pos μ,
    (apLocConst_expWeight_le hp μ).trans_lt ENNReal.ofReal_lt_top⟩

/-- Every polynomial weight `rychkovPolyWeight d` lies in the local Muckenhoupt class
`IsApLocWeight p` for `1 < p`. -/
theorem isApLocWeight_rychkovPolyWeight {d : ℕ} {p : ℝ} (hp : 1 < p) :
    IsApLocWeight p (rychkovPolyWeight d) := by
  refine ⟨hp, (continuous_rychkovPolyWeight d).locallyIntegrable, rychkovPolyWeight_pos d, ?_⟩
  refine (apLocConst_le_of_ratio_bound (C := (2 : ℝ) ^ d * (1 + (Real.sqrt d) ^ (d + 1))) hp
    (by positivity) (continuous_rychkovPolyWeight d) (rychkovPolyWeight_pos d)
    fun a r hr hr1 x hx y hy ↦ ?_).trans_lt ENNReal.ofReal_lt_top
  have hdist : ‖x - y‖ ≤ Real.sqrt d :=
    (norm_sub_le_of_mem_apLocCube hr.le hx hy).trans
      (by simpa using mul_le_mul_of_nonneg_right hr1 (Real.sqrt_nonneg d))
  exact (rychkovPolyWeight_div_le d x y).trans (by gcongr)

/-- Negative witness: the identically zero function on `EuclideanSpace ℝ (Fin 1)` is not a local
Muckenhoupt weight. -/
theorem not_isApLocWeight_zero (p : ℝ) :
    ¬ IsApLocWeight p (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) := by
  rintro ⟨_, _, hpos, _⟩; exact lt_irrefl (0 : ℝ) (hpos 0)

private lemma expSq_apLocConst_ge {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (p - 1) * Real.exp ((n : ℝ) / 2)) ≤
      apLocConst p (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (‖x‖ ^ 2)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [apLocConst_def]
  let a : Fin 1 → ℝ := fun _ ↦ (n : ℝ)
  refine le_iSup_of_le a <| le_iSup_of_le (1 : ℝ) <|
    le_iSup_of_le zero_lt_one <| le_iSup_of_le le_rfl ?_
  simp only [one_pow, ENNReal.ofReal_one, inv_one, ENNReal.one_rpow, one_mul]
  let Qhi : Set (EuclideanSpace ℝ (Fin 1)) := apLocCube (fun _ ↦ (n : ℝ) + 1 / 2) (1 / 2)
  let Qlo : Set (EuclideanSpace ℝ (Fin 1)) := apLocCube (fun _ ↦ (n : ℝ)) (1 / 4)
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 = (x 0) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, sq_abs]
  have hI1 : ENNReal.ofReal (Real.exp (((n : ℝ) + 1 / 2) ^ 2)) * ENNReal.ofReal (1 / 2) ≤
      ∫⁻ x in apLocCube a 1, ENNReal.ofReal (Real.exp (‖x‖ ^ 2)) :=
    (by rw [setLIntegral_const, volume_apLocCube _ (by norm_num), pow_one] :
      _ = ∫⁻ _x in Qhi, ENNReal.ofReal (Real.exp (((n : ℝ) + 1 / 2) ^ 2))).trans_le <|
      (setLIntegral_mono' (measurableSet_apLocCube _ _) fun x hx ↦
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (by rw [hnorm_sq]; exact pow_le_pow_left₀ (by positivity) (hx 0).1 2))).trans
        (lintegral_mono_set fun x hx i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩)
  have hI2 : ENNReal.ofReal (Real.exp (((n : ℝ) + 1 / 4) ^ 2)) ^ (-(1 / (p - 1))) *
        ENNReal.ofReal (1 / 4) ≤
      ∫⁻ x in apLocCube a 1, ENNReal.ofReal (Real.exp (‖x‖ ^ 2)) ^ (-(1 / (p - 1))) :=
    (by rw [setLIntegral_const, volume_apLocCube _ (by norm_num), pow_one] :
      _ = ∫⁻ _x in Qlo,
        ENNReal.ofReal (Real.exp (((n : ℝ) + 1 / 4) ^ 2)) ^ (-(1 / (p - 1)))).trans_le <|
      (setLIntegral_mono' (measurableSet_apLocCube _ _) fun x hx ↦ by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        refine ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (by positivity))
        rw [hnorm_sq]
        exact pow_le_pow_left₀ (le_trans (Nat.cast_nonneg n) (hx 0).1) (hx 0).2 2).trans
        (lintegral_mono_set fun x hx i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩)
  have hI2_pow : (ENNReal.ofReal (Real.exp (((n : ℝ) + 1 / 4) ^ 2)))⁻¹ *
        ENNReal.ofReal ((1 / 4 : ℝ) ^ (p - 1)) ≤
      (∫⁻ x in apLocCube a 1,
        ENNReal.ofReal (Real.exp (‖x‖ ^ 2)) ^ (-(1 / (p - 1)))) ^ (p - 1) :=
    (by rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul, neg_mul,
          one_div_mul_cancel hp1.ne', ENNReal.rpow_neg_one,
          ENNReal.ofReal_rpow_of_pos (by norm_num)] :
        (ENNReal.ofReal (Real.exp (((n : ℝ) + 1 / 4) ^ 2)) ^ (-(1 / (p - 1))) *
          ENNReal.ofReal (1 / 4)) ^ (p - 1) = _).symm.trans_le (ENNReal.rpow_le_rpow hI2 hp1.le)
  refine le_trans ?_ (mul_le_mul' hI1 hI2_pow)
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_diff : Real.exp ((n : ℝ) / 2) ≤
      Real.exp (((n : ℝ) + 1 / 2) ^ 2) * (Real.exp (((n : ℝ) + 1 / 4) ^ 2))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]; nlinarith
  linarith [mul_le_mul_of_nonneg_left hexp_diff
    (by positivity : (0 : ℝ) ≤ (1 / 2) * (1 / 4) ^ (p - 1))]

/-- Negative witness: the super-exponential weight `x ↦ exp(‖x‖ ^ 2)` on
`EuclideanSpace ℝ (Fin 1)` is not a local Muckenhoupt weight for any `p : ℝ`. -/
theorem not_isApLocWeight_expSq (p : ℝ) :
    ¬ IsApLocWeight p (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (‖x‖ ^ 2)) := by
  rintro ⟨hp, _, _, hlt⟩
  set M := (apLocConst p (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (‖x‖ ^ 2))).toReal
  have hc_pos : 0 < (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (p - 1) := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (M / ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (p - 1)) + 1))
  have hle_real : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (p - 1) * Real.exp ((n : ℝ) / 2) ≤ M := by
    have := ENNReal.toReal_mono hlt.ne (expSq_apLocConst_ge hp n)
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hdiv : (n : ℝ) / 2 + 1 ≤ M / ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (p - 1)) :=
    (le_div_iff₀' hc_pos).mpr
      ((mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc_pos.le).trans hle_real)
  linarith

end LocalAp

/-! ### Weighted $L^p$ calculus -/

section WeightedLp

variable {E : Type*} [MeasureSpace E]

private lemma ae_weightedVolume_iff {w : E → ℝ} (hw : AEMeasurable w volume)
    (hw_pos : ∀ x, 0 < w x) {P : E → Prop} :
    (∀ᵐ x ∂weightedVolume w, P x) ↔ ∀ᵐ x ∂volume, P x := by
  rw [weightedVolume_def, ae_withDensity_iff' hw.ennreal_ofReal]
  exact Filter.eventually_congr
    (Filter.Eventually.of_forall fun x ↦ by simp [(ENNReal.ofReal_pos.mpr (hw_pos x)).ne'])

private lemma aestronglyMeasurable_weightedVolume_iff {F : Type*} [TopologicalSpace F]
    {w : E → ℝ} (hw : AEMeasurable w volume) (hw_pos : ∀ x, 0 < w x) {f : E → F} :
    AEStronglyMeasurable f (weightedVolume w) ↔ AEStronglyMeasurable f volume :=
  ⟨fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, (ae_weightedVolume_iff hw hw_pos).mp hfg⟩,
   fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, (ae_weightedVolume_iff hw hw_pos).mpr hfg⟩⟩

private lemma aestronglyMeasurable_mul_rpow_iff {w : E → ℝ} (hw : AEMeasurable w volume)
    (hw_pos : ∀ x, 0 < w x) (r : ℝ) {f : E → ℝ} :
    AEStronglyMeasurable (fun x ↦ w x ^ r * f x) volume ↔ AEStronglyMeasurable f volume := by
  refine ⟨fun h ↦ ((hw.pow_const (-r)).aestronglyMeasurable.mul h).congr
    (Filter.Eventually.of_forall fun x ↦ ?_),
    fun h ↦ (hw.pow_const r).aestronglyMeasurable.mul h⟩
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← Real.rpow_add (hw_pos x), neg_add_cancel, Real.rpow_zero, one_mul]

/-- Weighted `L^p` norm identity for finite `0 < p < ∞`:
`eLpNorm f p (weightedVolume w) = eLpNorm (fun x ↦ w x ^ (1 / p.toReal) * f x) p volume`. -/
theorem eLpNorm_weightedVolume_eq_mul_rpow {w : E → ℝ} (hw : AEMeasurable w volume)
    (hw_pos : ∀ x, 0 < w x) {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞) (f : E → ℝ) :
    eLpNorm f p (weightedVolume w) =
      eLpNorm (fun x ↦ w x ^ (1 / p.toReal) * f x) p volume := by
  have hp_r : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  by_cases hf : AEStronglyMeasurable f volume
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hp_top
        ((aestronglyMeasurable_weightedVolume_iff hw hw_pos).mpr hf),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hp_top
        ((aestronglyMeasurable_mul_rpow_iff hw hw_pos (1 / p.toReal)).mpr hf),
      weightedVolume_def,
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply]
    have hwr_pos : 0 < w x ^ (1 / p.toReal) := Real.rpow_pos_of_pos (hw_pos x) _
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_r.le]; congr 1
    rw [Real.eNorm_eq_ofReal hwr_pos.le, ENNReal.ofReal_rpow_of_pos hwr_pos,
      ← Real.rpow_mul (hw_pos x).le, one_div_mul_cancel hp_r.ne', Real.rpow_one]
  · rw [eLpNorm_of_not_aestronglyMeasurable
        (by rwa [aestronglyMeasurable_weightedVolume_iff hw hw_pos]),
      eLpNorm_of_not_aestronglyMeasurable
        (by rwa [aestronglyMeasurable_mul_rpow_iff hw hw_pos (1 / p.toReal)])]

/-- Weighted `L^∞` norm equals the unweighted `L^∞` norm whenever `w > 0` is `AEMeasurable`. -/
theorem eLpNorm_weightedVolume_top_eq {w : E → ℝ} (hw : AEMeasurable w volume)
    (hw_pos : ∀ x, 0 < w x) {F : Type*} [TopologicalSpace F] [ENorm F] (f : E → F) :
    eLpNorm f ∞ (weightedVolume w) = eLpNorm f ∞ volume := by
  by_cases hf : AEStronglyMeasurable f volume
  · rw [eLpNorm_exponent_top ((aestronglyMeasurable_weightedVolume_iff hw hw_pos).mpr hf),
      eLpNorm_exponent_top hf]
    exact le_antisymm
      (eLpNormEssSup_le_of_ae_eNorm_bound
        ((ae_weightedVolume_iff hw hw_pos).mpr ae_le_eLpNormEssSup))
      (eLpNormEssSup_le_of_ae_eNorm_bound
        ((ae_weightedVolume_iff hw hw_pos).mp ae_le_eLpNormEssSup))
  · rw [eLpNorm_of_not_aestronglyMeasurable
        (by rwa [aestronglyMeasurable_weightedVolume_iff hw hw_pos]),
      eLpNorm_of_not_aestronglyMeasurable hf]

/-- Monotonicity of `eLpNorm` under pointwise weight domination `w₁ x ≤ C * w₂ x`. -/
theorem eLpNorm_weightedVolume_mono_weight {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x, w₁ x ≤ C * w₂ x)
    {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] {p : ℝ≥0∞} (f : E → F) :
    eLpNorm f p (weightedVolume w₁) ≤
      ENNReal.ofReal (C ^ (1 / p.toReal)) * eLpNorm f p (weightedVolume w₂) := by
  have hmeas_le : weightedVolume w₁ ≤ ENNReal.ofReal C • weightedVolume w₂ := by
    rw [weightedVolume_def, weightedVolume_def,
      ← withDensity_smul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
    refine withDensity_mono (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hC]; exact ENNReal.ofReal_le_ofReal (hle x)
  refine (eLpNorm_le_of_measure_le_smul hmeas_le (f := f) (p := p)).trans ?_
  rw [smul_eq_mul]
  have hexp : ENNReal.ofReal C ^ (1 / p).toReal ≤ ENNReal.ofReal (C ^ (1 / p.toReal)) := by
    rw [one_div, ENNReal.toReal_inv, one_div]
    rcases eq_or_lt_of_le hC with rfl | hCpos
    · rcases eq_or_ne p.toReal⁻¹ 0 with h0 | h0
      · simp [h0]
      · have hpos : 0 < p.toReal⁻¹ :=
          lt_of_le_of_ne (inv_nonneg.mpr ENNReal.toReal_nonneg) (Ne.symm h0)
        simp [ENNReal.zero_rpow_of_pos hpos, Real.zero_rpow hpos.ne']
    · rw [ENNReal.ofReal_rpow_of_pos hCpos]
  gcongr

/-- Monotonicity of `eLpNorm` under `weightedVolume (expWeight μ)` in the decay parameter `μ`. -/
theorem eLpNorm_expWeight_mono {d : ℕ} {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]
    {p : ℝ≥0∞} (f : EuclideanSpace ℝ (Fin d) → F) :
    eLpNorm f p (weightedVolume (expWeight μ₂)) ≤
      eLpNorm f p (weightedVolume (expWeight μ₁)) := by
  have h := eLpNorm_weightedVolume_mono_weight (C := 1) zero_le_one
    (fun x ↦ (expWeight_anti hμ x).trans_eq (one_mul _).symm) (p := p) f
  rwa [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h

/-- For `0 ≤ μ`, the `expWeight μ`-weighted `L^p` norm is bounded by the unweighted `L^p` norm. -/
theorem eLpNorm_expWeight_le_volume {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]
    {p : ℝ≥0∞} (f : EuclideanSpace ℝ (Fin d) → F) :
    eLpNorm f p (weightedVolume (expWeight μ)) ≤ eLpNorm f p volume := by
  refine eLpNorm_mono_measure f ?_
  rw [weightedVolume_def]
  calc (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          (fun x ↦ ENNReal.ofReal (expWeight μ x))
      ≤ volume.withDensity (fun _ ↦ 1) :=
        withDensity_mono (Filter.Eventually.of_forall fun x ↦ by
          simpa using ENNReal.ofReal_le_ofReal (expWeight_le_one hμ x))
    _ = volume := by simp

/-- Quantitative weight-change inequality from exponential weight to polynomial weight:
for `0 < μ ≤ μ_star`,
`eLpNorm f p (weightedVolume (expWeight μ)) ≤
  ENNReal.ofReal ((2 * (μ_star ^ (d + 1) + (d + 1)!) * μ ^ (-(d + 1))) ^ (1 / p.toReal)) *
    eLpNorm f p (weightedVolume (rychkovPolyWeight d))`. -/
theorem eLpNorm_expWeight_le_rychkovPolyWeight {d : ℕ} {μ μ_star : ℝ}
    (hμ : 0 < μ) (hμle : μ ≤ μ_star)
    {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]
    {p : ℝ≥0∞} (f : EuclideanSpace ℝ (Fin d) → F) :
    eLpNorm f p (weightedVolume (expWeight μ)) ≤
      ENNReal.ofReal
        ((2 * (μ_star ^ (d + 1) + ((d + 1).factorial : ℝ)) * μ ^ (-((d + 1 : ℕ) : ℝ))) ^
          (1 / p.toReal)) *
        eLpNorm f p (weightedVolume (rychkovPolyWeight d)) := by
  have hμ_star : 0 ≤ μ_star := hμ.le.trans hμle
  exact eLpNorm_weightedVolume_mono_weight (by positivity)
    (fun x ↦ expWeight_le_rychkovPolyWeight_mul hμ hμle x) f

/-- Weighted Hölder inequality for exponential weights: for `1 ≤ p, p₁, p₂ < ∞` with
`p⁻¹ = p₁⁻¹ + p₂⁻¹` and `μ / p.toReal = μ₁ / p₁.toReal + μ₂ / p₂.toReal`,
`‖f * g‖_{L^p(w_μ)} ≤ ‖f‖_{L^{p₁}(w_{μ₁})} * ‖g‖_{L^{p₂}(w_{μ₂})}`. -/
theorem eLpNorm_mul_expWeight_le {d : ℕ} {p p₁ p₂ : ℝ≥0∞}
    (hp : 1 ≤ p) (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hp_top : p ≠ ∞) (hp₁_top : p₁ ≠ ∞) (hp₂_top : p₂ ≠ ∞)
    (hinv : p⁻¹ = p₁⁻¹ + p₂⁻¹)
    {μ μ₁ μ₂ : ℝ} (hμ : μ / p.toReal = μ₁ / p₁.toReal + μ₂ / p₂.toReal)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    eLpNorm (fun x ↦ f x * g x) p (weightedVolume (expWeight μ)) ≤
      eLpNorm f p₁ (weightedVolume (expWeight μ₁)) *
        eLpNorm g p₂ (weightedVolume (expWeight μ₂)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [eLpNorm_weightedVolume_eq_mul_rpow (measurable_expWeight μ).aemeasurable (expWeight_pos μ)
      hp0 hp_top,
    eLpNorm_weightedVolume_eq_mul_rpow (measurable_expWeight μ₁).aemeasurable (expWeight_pos μ₁)
      (zero_lt_one.trans_le hp₁) hp₁_top,
    eLpNorm_weightedVolume_eq_mul_rpow (measurable_expWeight μ₂).aemeasurable (expWeight_pos μ₂)
      (zero_lt_one.trans_le hp₂) hp₂_top]
  have htriple : ENNReal.HolderTriple p₁ p₂ p := ⟨hinv.symm⟩
  have heq : (fun x ↦ expWeight μ x ^ (1 / p.toReal) * (f x * g x)) =
      fun x ↦ (expWeight μ₁ x ^ (1 / p₁.toReal) * f x) *
        (expWeight μ₂ x ^ (1 / p₂.toReal) * g x) := by
    ext x
    have hw : expWeight μ x ^ (1 / p.toReal) =
        expWeight μ₁ x ^ (1 / p₁.toReal) * expWeight μ₂ x ^ (1 / p₂.toReal) := by
      rw [expWeight_rpow_eq, expWeight_rpow_eq, expWeight_rpow_eq, expWeight_mul_eq]
      congr 1; linarith [show 1 / p.toReal * μ = μ / p.toReal by ring,
        show 1 / p₁.toReal * μ₁ = μ₁ / p₁.toReal by ring,
        show 1 / p₂.toReal * μ₂ = μ₂ / p₂.toReal by ring]
    rw [hw]; ring
  rw [heq]
  simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (p := p₁) (q := p₂) (r := p) (fun a b : ℝ ↦ a * b) 1 continuous_mul
    (f := fun x ↦ expWeight μ₁ x ^ (1 / p₁.toReal) * f x)
    (g := fun x ↦ expWeight μ₂ x ^ (1 / p₂.toReal) * g x)
    (Filter.Eventually.of_forall fun _ ↦ by simp) hp0

/-- Logarithmic convexity / interpolation inequality for weighted `L^p` norms: for
`1 ≤ p₀, p₁, p < ∞`, `θ ∈ [0, 1]`, and `p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹`,
`‖f‖_{L^p(w)} ≤ ‖f‖_{L^{p₀}(w)}^(1 - θ) * ‖f‖_{L^{p₁}(w)}^θ`. -/
theorem eLpNorm_weightedVolume_interpol_le {w : E → ℝ}
    {p₀ p₁ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp : 1 ≤ p)
    (hp₀_top : p₀ ≠ ∞) (hp₁_top : p₁ ≠ ∞) (hp_top : p ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hinv : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹)
    {F : Type*} [TopologicalSpace F] [ContinuousENorm F] (f : E → F) :
    eLpNorm f p (weightedVolume w) ≤
      eLpNorm f p₀ (weightedVolume w) ^ (1 - θ) * eLpNorm f p₁ (weightedVolume w) ^ θ := by
  have hp₀_r : 0 < p₀.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp₀).ne' hp₀_top
  have hp₁_r : 0 < p₁.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp₁).ne' hp₁_top
  have hp_r : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hinv_enn : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
    rw [show p⁻¹ = ENNReal.ofReal p.toReal⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos hp_r, ENNReal.ofReal_toReal hp_top],
      show p₀⁻¹ = ENNReal.ofReal p₀.toReal⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos hp₀_r, ENNReal.ofReal_toReal hp₀_top],
      show p₁⁻¹ = ENNReal.ofReal p₁.toReal⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos hp₁_r, ENNReal.ofReal_toReal hp₁_top],
      hinv, ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ.2) (by positivity))
        (mul_nonneg hθ.1 (by positivity)),
      ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2), ENNReal.ofReal_mul hθ.1]
  exact eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ hinv_enn

end WeightedLp

/-! ### Weighted convolution compatibility and Young inequalities -/

section WeightedConvolution

private lemma expWeight_rpow_le_of_norm_lt {d : ℕ} {μ μ_star K q : ℝ}
    (hμ : 0 ≤ μ) (hμle : μ ≤ μ_star) (hq : 0 < q)
    {x t : EuclideanSpace ℝ (Fin d)} (ht : ‖t‖ < K) :
    expWeight μ x ^ (1 / q) ≤ Real.exp (μ_star * K / q) * expWeight μ (x - t) ^ (1 / q) := by
  have hdiv := expWeight_div_le μ x (x - t)
  rw [sub_sub_cancel, abs_of_nonneg hμ, div_le_iff₀ (expWeight_pos μ (x - t))] at hdiv
  have hexp_le : Real.exp (μ * ‖t‖) ≤ Real.exp (μ_star * K) := Real.exp_le_exp.mpr <|
    (mul_le_mul_of_nonneg_right hμle (norm_nonneg t)).trans
      (mul_le_mul_of_nonneg_left ht.le (hμ.trans hμle))
  calc expWeight μ x ^ (1 / q)
      ≤ (Real.exp (μ_star * K) * expWeight μ (x - t)) ^ (1 / q) := Real.rpow_le_rpow
        (expWeight_nonneg μ x)
        (hdiv.trans (mul_le_mul_of_nonneg_right hexp_le (expWeight_nonneg μ (x - t))))
        (by positivity)
    _ = Real.exp (μ_star * K / q) * expWeight μ (x - t) ^ (1 / q) := by
        rw [Real.mul_rpow (Real.exp_pos _).le (expWeight_nonneg μ _), ← Real.exp_mul]; congr 2; ring

private lemma enorm_convolution_weight_le {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {w v φ ψ f : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (hbound : ∀ x t, w x * |φ t| ≤ C * |ψ t| * v (x - t)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖w x * (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x‖ₑ ≤
      ENNReal.ofReal C * ((fun t ↦ ‖ψ t‖ₑ) ⋆ₗ[volume] fun y ↦ ‖v y * f y‖ₑ) x := by
  rw [eNorm_mul, Real.eNorm_eq_ofReal (hw x), lconvolution_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (w x) * ‖(φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x‖ₑ
      ≤ ENNReal.ofReal (w x) *
        ∫⁻ t, ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * ‖φ t‖ₑ * ‖f (x - t)‖ₑ ∂volume := by
          gcongr; exact enorm_convolution_le_lintegral (ContinuousLinearMap.mul ℝ ℝ) volume x
    _ = ∫⁻ t, ENNReal.ofReal (w x) *
          (‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * ‖φ t‖ₑ * ‖f (x - t)‖ₑ) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ t, ENNReal.ofReal C * (‖ψ t‖ₑ * ‖v (-t + x) * f (-t + x)‖ₑ) ∂volume := by
          refine lintegral_mono fun t ↦ ?_
          have hmul_le : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by rw [← ofReal_norm]; simp
          rw [show -t + x = x - t by abel, eNorm_mul, Real.eNorm_eq_ofReal (hv (x - t))]
          have hstep : ENNReal.ofReal (w x) * ‖φ t‖ₑ ≤
              ENNReal.ofReal C * ‖ψ t‖ₑ * ENNReal.ofReal (v (x - t)) := by
            rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (hw x),
              ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC (abs_nonneg _))]
            exact ENNReal.ofReal_le_ofReal (hbound x t)
          calc ENNReal.ofReal (w x) * (‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * ‖φ t‖ₑ * ‖f (x - t)‖ₑ)
              ≤ ENNReal.ofReal (w x) * (1 * ‖φ t‖ₑ * ‖f (x - t)‖ₑ) := by gcongr
            _ = (ENNReal.ofReal (w x) * ‖φ t‖ₑ) * ‖f (x - t)‖ₑ := by ring
            _ ≤ (ENNReal.ofReal C * ‖ψ t‖ₑ * ENNReal.ofReal (v (x - t))) * ‖f (x - t)‖ₑ := by gcongr
            _ = ENNReal.ofReal C * (‖ψ t‖ₑ * (ENNReal.ofReal (v (x - t)) * ‖f (x - t)‖ₑ)) := by ring

private lemma eLpNorm_convolution_weight_le_young {d : ℕ} {r p p' : ℝ≥0∞}
    (hr : 1 ≤ r) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hp_top : p ≠ ∞) (hp'_top : p' ≠ ∞)
    (hyoung : r⁻¹ + p⁻¹ = 1 + p'⁻¹) {C : ℝ} (hC : 0 ≤ C)
    {w₁ w₂ φ ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw₁ : AEMeasurable w₁ volume) (hw₁_pos : ∀ x, 0 < w₁ x)
    (hw₂ : AEMeasurable w₂ volume) (hw₂_pos : ∀ x, 0 < w₂ x)
    (hφ : AEStronglyMeasurable φ volume) (hψ : AEStronglyMeasurable ψ volume)
    (hf : AEStronglyMeasurable f volume)
    (hbound : ∀ x t, w₁ x ^ (1 / p'.toReal) * |φ t| ≤ C * |ψ t| * w₂ (x - t) ^ (1 / p.toReal)) :
    eLpNorm (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) p' (weightedVolume w₁) ≤
      ENNReal.ofReal C * eLpNorm ψ r volume * eLpNorm f p (weightedVolume w₂) := by
  rw [eLpNorm_weightedVolume_eq_mul_rpow hw₁ hw₁_pos (zero_lt_one.trans_le hp') hp'_top,
    eLpNorm_weightedVolume_eq_mul_rpow hw₂ hw₂_pos (zero_lt_one.trans_le hp) hp_top]
  have hconv_meas : AEStronglyMeasurable
      (fun x ↦ w₁ x ^ (1 / p'.toReal) * (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x) volume :=
    (hw₁.pow_const _).aestronglyMeasurable.mul (hφ.convolution (ContinuousLinearMap.mul ℝ ℝ) hf)
  have hwf_meas : AEStronglyMeasurable (fun y ↦ w₂ y ^ (1 / p.toReal) * f y) volume :=
    (hw₂.pow_const _).aestronglyMeasurable.mul hf
  calc eLpNorm (fun x ↦ w₁ x ^ (1 / p'.toReal) *
        (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x) p' volume
      ≤ ENNReal.ofReal C * eLpNorm ((fun t ↦ ‖ψ t‖ₑ) ⋆ₗ[volume]
          fun y ↦ ‖w₂ y ^ (1 / p.toReal) * f y‖ₑ) p' volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p' hconv_meas <|
          Filter.Eventually.of_forall fun x ↦ by
            rw [eNorm_eq_self]
            exact enorm_convolution_weight_le (w := fun y ↦ w₁ y ^ (1 / p'.toReal))
              (v := fun y ↦ w₂ y ^ (1 / p.toReal)) (φ := φ) (ψ := ψ) (f := f) hC
              (fun _ ↦ Real.rpow_nonneg (hw₁_pos _).le _)
              (fun _ ↦ Real.rpow_nonneg (hw₂_pos _).le _) hbound x
    _ ≤ ENNReal.ofReal C * (eLpNorm (fun t ↦ ‖ψ t‖ₑ) r volume *
          eLpNorm (fun y ↦ ‖w₂ y ^ (1 / p.toReal) * f y‖ₑ) p volume) := by
        gcongr; exact eLpNorm_lconvolution_le hr hp hyoung hψ.eNorm hwf_meas.eNorm
    _ = ENNReal.ofReal C * eLpNorm ψ r volume *
        eLpNorm (fun y ↦ w₂ y ^ (1 / p.toReal) * f y) p volume := by
        rw [eLpNorm_eNorm ψ hψ, eLpNorm_eNorm _ hwf_meas, mul_assoc]

private lemma expWeight_rpow_mul_abs_le {d : ℕ} {μ μ_star K q : ℝ}
    (hμ : 0 ≤ μ) (hμle : μ ≤ μ_star) (hq : 0 < q)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hsupp : ∀ x, K ≤ ‖x‖ → φ x = 0)
    (x t : EuclideanSpace ℝ (Fin d)) :
    expWeight μ x ^ (1 / q) * |φ t| ≤
      Real.exp (μ_star * K / q) * |φ t| * expWeight μ (x - t) ^ (1 / q) := by
  by_cases ht : K ≤ ‖t‖
  · simp [hsupp t ht]
  · push Not at ht
    linarith [mul_le_mul_of_nonneg_right
      (expWeight_rpow_le_of_norm_lt hμ hμle hq (x := x) ht) (abs_nonneg (φ t))]

/-- Weighted convolution compatibility for exponential weights (absolute-value form):
for `1 ≤ p < ∞`, `0 ≤ μ ≤ μ_star`, and `φ` vanishing for `‖x‖ ≥ K`,
`‖φ ⋆ f‖_{L^p(w_μ)} ≤ exp(μ_star * K / p) * ‖|φ| ⋆ (w_μ^(1/p) * |f|)‖_{L^p}`. -/
theorem eLpNorm_convolution_expWeight_le_abs {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {μ μ_star K : ℝ} (hμ : 0 ≤ μ) (hμle : μ ≤ μ_star)
    {φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hf : AEStronglyMeasurable f volume)
    (hsupp : ∀ x, K ≤ ‖x‖ → φ x = 0) :
    eLpNorm (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) p (weightedVolume (expWeight μ)) ≤
      ENNReal.ofReal (Real.exp (μ_star * K / p.toReal)) *
        eLpNorm ((fun x ↦ |φ x|) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (fun y ↦ expWeight μ y ^ (1 / p.toReal) * |f y|)) p volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_r : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  rw [eLpNorm_weightedVolume_eq_mul_rpow (measurable_expWeight μ).aemeasurable (expWeight_pos μ)
    hp0 hp_top]
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ expWeight μ y ^ (1 / p.toReal) * |f y|
  have hg_meas : AEStronglyMeasurable g volume :=
    ((measurable_expWeight μ).pow_const _).aestronglyMeasurable.mul hf.norm
  have hconv_lhs : AEStronglyMeasurable
      (fun x ↦ expWeight μ x ^ (1 / p.toReal) *
        (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x) volume :=
    ((measurable_expWeight μ).pow_const _).aestronglyMeasurable.mul
      (hφ.convolution (ContinuousLinearMap.mul ℝ ℝ) hf)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hconv_lhs (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hint : Integrable (fun t ↦ φ t * f (x - t)) volume
  · have hterm_nn : ∀ t, 0 ≤ |φ t| * g (x - t) := fun t ↦
      mul_nonneg (abs_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (expWeight_nonneg μ _) _) (abs_nonneg _))
    have hint_rhs : Integrable (fun t ↦ |φ t| * g (x - t)) volume := by
      refine (hint.norm.const_mul
        (Real.exp (μ * K / p.toReal) * expWeight μ x ^ (1 / p.toReal))).mono'
        (hφ.norm.mul (hg_meas.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nn t), Real.norm_eq_abs, abs_mul]
      by_cases ht : K ≤ ‖t‖
      · simp [hsupp t ht]
      · push Not at ht
        have hle := expWeight_rpow_le_of_norm_lt hμ le_rfl hp_r (x := x - t) (t := -t)
          (by simpa using ht)
        rw [sub_neg_eq_add, sub_add_cancel] at hle; dsimp only [g]
        linarith [mul_le_mul_of_nonneg_right hle
          (mul_nonneg (abs_nonneg (φ t)) (abs_nonneg (f (x - t))))]
    have hboch_eq :
        ‖((fun x ↦ |φ x|) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x‖ₑ =
          ((fun t ↦ ‖φ t‖ₑ) ⋆ₗ[volume] fun y ↦ ‖expWeight μ y ^ (1 / p.toReal) * f y‖ₑ) x := by
      have hconv_nn : 0 ≤ ((fun x ↦ |φ x|) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x := by
        rw [convolution_def]; exact integral_nonneg hterm_nn
      rw [Real.eNorm_eq_ofReal hconv_nn, convolution_def]
      simp only [ContinuousLinearMap.mul_apply']
      rw [ofReal_integral_eq_lintegral_ofReal hint_rhs (Filter.Eventually.of_forall hterm_nn),
        lconvolution_def]
      refine lintegral_congr fun t ↦ ?_
      rw [show -t + x = x - t by abel]; dsimp only [g]
      rw [ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (expWeight_nonneg μ _) _),
        Real.eNorm_eq_ofReal_abs, eNorm_mul,
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (expWeight_nonneg μ _) _), Real.eNorm_eq_ofReal_abs]
    rw [hboch_eq]
    exact enorm_convolution_weight_le (w := fun y ↦ expWeight μ y ^ (1 / p.toReal))
      (v := fun y ↦ expWeight μ y ^ (1 / p.toReal)) (φ := φ) (ψ := φ) (f := f)
      (Real.exp_pos _).le (fun _ ↦ Real.rpow_nonneg (expWeight_nonneg μ _) _)
      (fun _ ↦ Real.rpow_nonneg (expWeight_nonneg μ _) _)
      (expWeight_rpow_mul_abs_le hμ hμle hp_r hsupp) x
  · have hzero : (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x = 0 := by
      rw [convolution_def]
      exact integral_undef (by simpa [ContinuousLinearMap.mul_apply'] using hint)
    simp [hzero]

/-- General weighted Young convolution inequality for exponential weights:
for `1 ≤ r, p, p'`, `p ≠ ∞`, `p' ≠ ∞`, `r⁻¹ + p⁻¹ = 1 + p'⁻¹`,
`0 ≤ μ' ≤ μ_star`, `μ' / p'.toReal = μ / p.toReal`, and `φ` vanishing for `‖x‖ ≥ K`,
`‖φ ⋆ f‖_{L^{p'}(w_{μ'})} ≤ exp(μ_star * K / p') * ‖φ‖_{L^r} * ‖f‖_{L^p(w_μ)}`. -/
theorem eLpNorm_convolution_expWeight_le_young {d : ℕ} {r p p' : ℝ≥0∞}
    (hr : 1 ≤ r) (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (hp_top : p ≠ ∞) (hp'_top : p' ≠ ∞) (hyoung : r⁻¹ + p⁻¹ = 1 + p'⁻¹)
    {μ μ' μ_star K : ℝ} (hμ' : 0 ≤ μ') (hμ'le : μ' ≤ μ_star)
    (hμ_eq : μ' / p'.toReal = μ / p.toReal)
    {φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hf : AEStronglyMeasurable f volume)
    (hsupp : ∀ x, K ≤ ‖x‖ → φ x = 0) :
    eLpNorm (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) p' (weightedVolume (expWeight μ')) ≤
      ENNReal.ofReal (Real.exp (μ_star * K / p'.toReal)) *
        eLpNorm φ r volume * eLpNorm f p (weightedVolume (expWeight μ)) := by
  have hp'_r : 0 < p'.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp').ne' hp'_top
  refine eLpNorm_convolution_weight_le_young hr hp hp' hp_top hp'_top hyoung (Real.exp_pos _).le
    (measurable_expWeight μ').aemeasurable (expWeight_pos μ')
    (measurable_expWeight μ).aemeasurable (expWeight_pos μ) hφ hφ hf fun x t ↦ ?_
  have hweight_eq :
      expWeight μ' (x - t) ^ (1 / p'.toReal) = expWeight μ (x - t) ^ (1 / p.toReal) := by
    rw [expWeight_rpow_eq, expWeight_rpow_eq]
    congr 1; linarith [show 1 / p'.toReal * μ' = μ' / p'.toReal by ring,
      show 1 / p.toReal * μ = μ / p.toReal by ring]
  rw [← hweight_eq]
  exact expWeight_rpow_mul_abs_le hμ' hμ'le hp'_r hsupp x t

/-- Special case `r = 1, p' = p, μ' = μ` of weighted convolution compatibility for exponential
weights: `‖φ ⋆ f‖_{L^p(w_μ)} ≤ exp(μ_star * K / p) * ‖φ‖_{L^1} * ‖f‖_{L^p(w_μ)}`. -/
theorem eLpNorm_convolution_expWeight_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {μ μ_star K : ℝ} (hμ : 0 ≤ μ) (hμle : μ ≤ μ_star)
    {φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hf : AEStronglyMeasurable f volume)
    (hsupp : ∀ x, K ≤ ‖x‖ → φ x = 0) :
    eLpNorm (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) p (weightedVolume (expWeight μ)) ≤
      ENNReal.ofReal (Real.exp (μ_star * K / p.toReal)) *
        eLpNorm φ 1 volume * eLpNorm f p (weightedVolume (expWeight μ)) :=
  eLpNorm_convolution_expWeight_le_young le_rfl hp hp hp_top hp_top
    (by simp) hμ hμle rfl hφ hf hsupp

/-- Weighted convolution inequality for `rychkovPolyWeight d`: for `1 ≤ p < ∞`,
`‖φ ⋆ f‖_{L^p(P)} ≤ 2^(d / p) * ‖(1 + ‖·‖^(d + 1))^(1/p) * |φ|‖_{L^1} * ‖f‖_{L^p(P)}`. -/
theorem eLpNorm_convolution_rychkovPolyWeight_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) p (weightedVolume (rychkovPolyWeight d)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / p.toReal)) *
        eLpNorm (fun x ↦ (1 + ‖x‖ ^ (d + 1)) ^ (1 / p.toReal) * |φ x|) 1 volume *
        eLpNorm f p (weightedVolume (rychkovPolyWeight d)) := by
  have hp_r : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hψ_meas : AEStronglyMeasurable
      (fun x ↦ (1 + ‖x‖ ^ (d + 1)) ^ (1 / p.toReal) * |φ x|) volume :=
    ((continuous_const.add (continuous_norm.pow (d + 1))).rpow_const
      fun x ↦ Or.inl (by positivity : (1 + ‖x‖ ^ (d + 1)) ≠ 0)).aestronglyMeasurable.mul hφ.norm
  refine eLpNorm_convolution_weight_le_young le_rfl hp hp hp_top hp_top (by simp) (by positivity)
    (measurable_rychkovPolyWeight d).aemeasurable (rychkovPolyWeight_pos d)
    (measurable_rychkovPolyWeight d).aemeasurable (rychkovPolyWeight_pos d)
    hφ hψ_meas hf fun x t ↦ ?_
  have hdiv := rychkovPolyWeight_div_le d x (x - t)
  rw [sub_sub_cancel, div_le_iff₀ (rychkovPolyWeight_pos d (x - t))] at hdiv
  have hrpow : rychkovPolyWeight d x ^ (1 / p.toReal) ≤
      (2 : ℝ) ^ ((d : ℝ) / p.toReal) * (1 + ‖t‖ ^ (d + 1)) ^ (1 / p.toReal) *
        rychkovPolyWeight d (x - t) ^ (1 / p.toReal) := by
    calc rychkovPolyWeight d x ^ (1 / p.toReal)
        ≤ ((2 : ℝ) ^ d * (1 + ‖t‖ ^ (d + 1)) * rychkovPolyWeight d (x - t)) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (rychkovPolyWeight_nonneg d x) hdiv (by positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) / p.toReal) * (1 + ‖t‖ ^ (d + 1)) ^ (1 / p.toReal) *
            rychkovPolyWeight d (x - t) ^ (1 / p.toReal) := by
          rw [Real.mul_rpow (by positivity) (rychkovPolyWeight_nonneg d _),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) d,
            ← Real.rpow_mul (by norm_num), mul_one_div]
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _))]
  linarith [mul_le_mul_of_nonneg_right hrpow (abs_nonneg (φ t))]

/-- Compact-support corollary of `eLpNorm_convolution_rychkovPolyWeight_le`: for `1 ≤ p < ∞`,
`0 ≤ K`, and `φ` vanishing for `‖x‖ ≥ K`,
`‖φ ⋆ f‖_{L^p(P)} ≤ (2^d * (1 + K^(d + 1)))^(1/p) * ‖φ‖_{L^1} * ‖f‖_{L^p(P)}`. -/
theorem eLpNorm_convolution_rychkovPolyWeight_le_of_support {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {K : ℝ} (hK : 0 ≤ K)
    {φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hf : AEStronglyMeasurable f volume)
    (hsupp : ∀ x, K ≤ ‖x‖ → φ x = 0) :
    eLpNorm (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) p (weightedVolume (rychkovPolyWeight d)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ d * (1 + K ^ (d + 1))) ^ (1 / p.toReal)) *
        eLpNorm φ 1 volume * eLpNorm f p (weightedVolume (rychkovPolyWeight d)) := by
  have hp_r : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hψ_meas : AEStronglyMeasurable
      (fun x ↦ (1 + ‖x‖ ^ (d + 1)) ^ (1 / p.toReal) * |φ x|) volume :=
    ((continuous_const.add (continuous_norm.pow (d + 1))).rpow_const
      fun x ↦ Or.inl (by positivity : (1 + ‖x‖ ^ (d + 1)) ≠ 0)).aestronglyMeasurable.mul hφ.norm
  have hL1 : eLpNorm (fun x ↦ (1 + ‖x‖ ^ (d + 1)) ^ (1 / p.toReal) * |φ x|) 1 volume ≤
      ENNReal.ofReal ((1 + K ^ (d + 1)) ^ (1 / p.toReal)) * eLpNorm φ 1 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 1 hψ_meas (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : K ≤ ‖x‖
    · simp [hsupp x hx]
    · push Not at hx
      rw [eNorm_mul, Real.eNorm_eq_ofReal (by positivity),
        Real.eNorm_eq_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]; gcongr
  have hconst : ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / p.toReal)) *
      ENNReal.ofReal ((1 + K ^ (d + 1)) ^ (1 / p.toReal)) =
      ENNReal.ofReal (((2 : ℝ) ^ d * (1 + K ^ (d + 1))) ^ (1 / p.toReal)) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num), mul_one_div]
  calc eLpNorm (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) p (weightedVolume (rychkovPolyWeight d))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / p.toReal)) *
        eLpNorm (fun x ↦ (1 + ‖x‖ ^ (d + 1)) ^ (1 / p.toReal) * |φ x|) 1 volume *
        eLpNorm f p (weightedVolume (rychkovPolyWeight d)) :=
        eLpNorm_convolution_rychkovPolyWeight_le hp hp_top hφ hf
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / p.toReal)) *
        (ENNReal.ofReal ((1 + K ^ (d + 1)) ^ (1 / p.toReal)) * eLpNorm φ 1 volume) *
        eLpNorm f p (weightedVolume (rychkovPolyWeight d)) := by gcongr
    _ = _ := by rw [← mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / p.toReal))), hconst]

end WeightedConvolution

end

end MeasureTheory
