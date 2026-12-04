module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Upper Half-Plane Hardy Spaces and Boundary Cauchy Formulas

This module develops the domain definitions and `H²(ℂ⁺)` boundary-value theory on the upper
half-plane `{z : ℂ | 0 < z.im}` needed for de Branges spaces:

1. **Domains & Upper Half-Plane Hardy Spaces (`PaperLib.Complex.openUpperHalfPlane`,
   `PaperLib.Complex.openLowerHalfPlane`, `PaperLib.Complex.IsInUpperHalfPlaneHardy`)**:
   analytic functions on `{z : ℂ | 0 < z.im}` with uniform horizontal `L^p` bounds, closure under
   addition, negation, subtraction, scalar multiplication, and bounded analytic multiplication.
2. **`H²(ℂ⁺)` Cauchy Theory & Poisson Monotonicity**:
   shifted-line and continuous-boundary Cauchy integral formulas (via weak `L²` boundary limits and
   Fatou's lemma), sharp pointwise evaluation bound `‖G w‖ ≤ M / √(4 π w.im)`, and Poisson
   monotonicity `∫ ‖G (x + i y)‖² ≤ ∫ ‖G x‖²`.

## Main declarations

* `PaperLib.Complex.openUpperHalfPlane`, `PaperLib.Complex.openLowerHalfPlane`,
  `PaperLib.Complex.IsInUpperHalfPlaneHardy`: upper/lower half-planes and upper half-plane Hardy
  spaces `H^p(ℂ⁺)`.
* `PaperLib.Complex.IsInUpperHalfPlaneHardy.integral_div_sub_eq_of_lt_im`,
  `PaperLib.Complex.IsInUpperHalfPlaneHardy.integral_div_sub_eq_zero_of_im_lt`,
  `PaperLib.Complex.IsInUpperHalfPlaneHardy.norm_le_of_mem_openUpperHalfPlane`,
  `PaperLib.Complex.IsInUpperHalfPlaneHardy.memLp_boundary_of_continuousOn`,
  `PaperLib.Complex.IsInUpperHalfPlaneHardy.integral_div_sub_eq_of_mem_openUpperHalfPlane`,
  `PaperLib.Complex.IsInUpperHalfPlaneHardy.integral_div_sub_eq_zero_of_mem_openLowerHalfPlane`,
  `PaperLib.Complex.IsInUpperHalfPlaneHardy.integral_norm_sq_horizontal_le_boundary`:
  `H²(ℂ⁺)` Cauchy formulas, pointwise evaluation bound, Fatou boundary integrability, weak
  `L²` boundary limits, and Poisson monotonicity.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

open Complex

namespace PaperLib.Complex

/-! ### Upper and lower half-planes and upper half-plane Hardy spaces -/

section UpperHalfPlaneHardy

/-- The open upper half-plane `{z : ℂ | 0 < z.im}`. -/
def openUpperHalfPlane : Set ℂ := {z | 0 < z.im}

/-- The open lower half-plane `{z : ℂ | z.im < 0}`. -/
def openLowerHalfPlane : Set ℂ := {z | z.im < 0}

/-- Definitional unfolding of `PaperLib.Complex.openUpperHalfPlane`. -/
theorem openUpperHalfPlane_def : openUpperHalfPlane = {z : ℂ | 0 < z.im} := by
  rw [openUpperHalfPlane]

/-- Definitional unfolding of `PaperLib.Complex.openLowerHalfPlane`. -/
theorem openLowerHalfPlane_def : openLowerHalfPlane = {z : ℂ | z.im < 0} := by
  rw [openLowerHalfPlane]

/-- Membership characterization for `PaperLib.Complex.openUpperHalfPlane`. -/
@[simp, grind =]
theorem mem_openUpperHalfPlane_iff {z : ℂ} : z ∈ openUpperHalfPlane ↔ 0 < z.im := by
  rw [openUpperHalfPlane_def, Set.mem_ofPred_eq]

/-- Membership characterization for `PaperLib.Complex.openLowerHalfPlane`. -/
@[simp, grind =]
theorem mem_openLowerHalfPlane_iff {z : ℂ} : z ∈ openLowerHalfPlane ↔ z.im < 0 := by
  rw [openLowerHalfPlane_def, Set.mem_ofPred_eq]

/-- `PaperLib.Complex.openUpperHalfPlane` is open in `ℂ`. -/
theorem isOpen_openUpperHalfPlane : IsOpen openUpperHalfPlane := by
  rw [openUpperHalfPlane_def]; exact isOpen_lt continuous_const Complex.continuous_im

/-- `PaperLib.Complex.openLowerHalfPlane` is open in `ℂ`. -/
theorem isOpen_openLowerHalfPlane : IsOpen openLowerHalfPlane := by
  rw [openLowerHalfPlane_def]; exact isOpen_lt Complex.continuous_im continuous_const

/-- Complex conjugation maps `openUpperHalfPlane` to `openLowerHalfPlane`. -/
theorem star_mem_openLowerHalfPlane_iff {z : ℂ} :
    starRingEnd ℂ z ∈ openLowerHalfPlane ↔ z ∈ openUpperHalfPlane := by
  simp [mem_openLowerHalfPlane_iff, mem_openUpperHalfPlane_iff]

/-- Complex conjugation maps `openLowerHalfPlane` to `openUpperHalfPlane`. -/
theorem star_mem_openUpperHalfPlane_iff {z : ℂ} :
    starRingEnd ℂ z ∈ openUpperHalfPlane ↔ z ∈ openLowerHalfPlane := by
  simp [mem_openLowerHalfPlane_iff, mem_openUpperHalfPlane_iff]

/-- Membership in the upper half-plane Hardy space `H^p(ℂ⁺)`: `G` is analytic on
`openUpperHalfPlane` and the horizontal slices `x ↦ G (x + i y)` (`y > 0`) are uniformly bounded in
`L^p(ℝ)`. -/
def IsInUpperHalfPlaneHardy (p : ℝ≥0∞) (G : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ G openUpperHalfPlane ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y →
      MemLp (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) p volume ∧
        eLpNorm (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) p volume ≤ ENNReal.ofReal M

/-- Definitional unfolding of `PaperLib.Complex.IsInUpperHalfPlaneHardy`. -/
theorem isInUpperHalfPlaneHardy_def (p : ℝ≥0∞) (G : ℂ → ℂ) :
    IsInUpperHalfPlaneHardy p G ↔ AnalyticOnNhd ℂ G openUpperHalfPlane ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y →
        MemLp (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) p volume ∧
          eLpNorm (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) p volume ≤ ENNReal.ofReal M :=
  Iff.rfl

/-- `IsInUpperHalfPlaneHardy` functions are analytic on `openUpperHalfPlane`. -/
theorem IsInUpperHalfPlaneHardy.analyticOnNhd {p : ℝ≥0∞} {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy p G) : AnalyticOnNhd ℂ G openUpperHalfPlane := hG.1

/-- `IsInUpperHalfPlaneHardy` functions are complex differentiable on `openUpperHalfPlane`. -/
theorem IsInUpperHalfPlaneHardy.differentiableOn {p : ℝ≥0∞} {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy p G) : DifferentiableOn ℂ G openUpperHalfPlane :=
  hG.1.differentiableOn

/-- `IsInUpperHalfPlaneHardy` functions admit a uniform horizontal `L^p` bound. -/
theorem IsInUpperHalfPlaneHardy.exists_bound {p : ℝ≥0∞} {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy p G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y →
      MemLp (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) p volume ∧
        eLpNorm (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) p volume ≤ ENNReal.ofReal M := hG.2

/-- The zero function belongs to `IsInUpperHalfPlaneHardy p` for every `p : ℝ≥0∞`. -/
theorem isInUpperHalfPlaneHardy_zero (p : ℝ≥0∞) : IsInUpperHalfPlaneHardy p (0 : ℂ → ℂ) :=
  ⟨analyticOnNhd_const, ⟨0, le_rfl, fun _ _ ↦ ⟨MemLp.zero, by simp⟩⟩⟩

/-- `IsInUpperHalfPlaneHardy p` is closed under addition for `1 ≤ p`. -/
theorem IsInUpperHalfPlaneHardy.add {p : ℝ≥0∞} (hp : 1 ≤ p) {G₁ G₂ : ℂ → ℂ}
    (h₁ : IsInUpperHalfPlaneHardy p G₁) (h₂ : IsInUpperHalfPlaneHardy p G₂) :
    IsInUpperHalfPlaneHardy p (G₁ + G₂) := by
  obtain ⟨M₁, hM₁, hb₁⟩ := h₁.exists_bound; obtain ⟨M₂, hM₂, hb₂⟩ := h₂.exists_bound
  refine ⟨h₁.1.add h₂.1, ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun y hy ↦ ⟨(hb₁ y hy).1.add (hb₂ y hy).1,
    (eLpNorm_add_le hp).trans ?_⟩⟩⟩
  rw [ENNReal.ofReal_add hM₁ hM₂]; exact add_le_add (hb₁ y hy).2 (hb₂ y hy).2

/-- `IsInUpperHalfPlaneHardy p` is closed under scalar multiplication. -/
theorem IsInUpperHalfPlaneHardy.smul {p : ℝ≥0∞} (c : ℂ) {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy p G) : IsInUpperHalfPlaneHardy p (fun z ↦ c * G z) := by
  obtain ⟨M, hM, hb⟩ := hG.exists_bound
  refine ⟨analyticOnNhd_const.mul hG.1, ⟨‖c‖ * M, by positivity, fun y hy ↦
    ⟨(hb y hy).1.const_mul c, ?_⟩⟩⟩
  have hrew : (fun x : ℝ ↦ c * G ((x : ℂ) + I * (y : ℂ))) =
      c • (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) := rfl
  rw [hrew, eLpNorm_const_smul, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg c)]
  exact mul_le_mul_of_nonneg_left (hb y hy).2 (by positivity)

/-- `IsInUpperHalfPlaneHardy p` is closed under negation. -/
theorem IsInUpperHalfPlaneHardy.neg {p : ℝ≥0∞} {G : ℂ → ℂ} (hG : IsInUpperHalfPlaneHardy p G) :
    IsInUpperHalfPlaneHardy p (-G) := by
  simpa only [Pi.neg_def, neg_mul, one_mul] using hG.smul (-1 : ℂ)

/-- `IsInUpperHalfPlaneHardy p` is closed under subtraction for `1 ≤ p`. -/
theorem IsInUpperHalfPlaneHardy.sub {p : ℝ≥0∞} (hp : 1 ≤ p) {G₁ G₂ : ℂ → ℂ}
    (h₁ : IsInUpperHalfPlaneHardy p G₁) (h₂ : IsInUpperHalfPlaneHardy p G₂) :
    IsInUpperHalfPlaneHardy p (G₁ - G₂) := by rw [sub_eq_add_neg]; exact h₁.add hp h₂.neg

/-- Membership in `IsInUpperHalfPlaneHardy p` depends only on the values on `openUpperHalfPlane`. -/
theorem IsInUpperHalfPlaneHardy.congr {p : ℝ≥0∞} {G₁ G₂ : ℂ → ℂ}
    (h₁ : IsInUpperHalfPlaneHardy p G₁) (hEq : EqOn G₁ G₂ openUpperHalfPlane) :
    IsInUpperHalfPlaneHardy p G₂ := by
  obtain ⟨M, hM, hb⟩ := h₁.exists_bound
  refine ⟨h₁.1.congr isOpen_openUpperHalfPlane hEq, ⟨M, hM, fun y hy ↦ ?_⟩⟩
  have hslice : (fun x : ℝ ↦ G₁ ((x : ℂ) + I * (y : ℂ))) =
      fun x : ℝ ↦ G₂ ((x : ℂ) + I * (y : ℂ)) := funext fun x ↦ hEq (by simp [hy])
  rw [← hslice]; exact hb y hy

end UpperHalfPlaneHardy

/-! ### `H²(ℂ⁺)` Cauchy formulas, pointwise evaluation bound, Fatou, and weak boundary limits -/

section HardyTwoTheory

/-- On `L²(ℝ)`, `eLpNorm f 2 volume ≤ ENNReal.ofReal M` (`0 ≤ M`) is equivalent to
`∫ x : ℝ, ‖f x‖ ^ 2 ≤ M ^ 2`. -/
theorem eLpNorm_two_le_iff_integral_sq_le {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal M ↔ ∫ x : ℝ, ‖f x‖ ^ 2 ≤ M ^ 2 := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have he : eLpNorm f 2 volume = ENNReal.ofReal (Real.sqrt (∫ x : ℝ, ‖f x‖ ^ 2)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, one_div]
    have hlin : (∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal (∫ x : ℝ, ‖f x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; norm_cast
    rw [hlin, ← one_div, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]
  rw [he, ENNReal.ofReal_le_ofReal_iff hM, Real.sqrt_le_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hM, h⟩⟩

/-- On any horizontal line `y > 0`, `x ↦ ‖G (x + i y)‖ ^ 2` is integrable for `G ∈ H²(ℂ⁺)`. -/
theorem IsInUpperHalfPlaneHardy.integrable_sq_horizontal {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy 2 G) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ ‖G ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume := by
  obtain ⟨_, _, hb⟩ := hG.exists_bound
  exact (memLp_two_iff_integrable_sq_norm (hb y hy).1.aestronglyMeasurable).mp (hb y hy).1

/-- Uniform `L²` energy bound on horizontal lines for `G ∈ H²(ℂ⁺)`. -/
theorem IsInUpperHalfPlaneHardy.integral_sq_horizontal_le {M : ℝ} (hM : 0 ≤ M) {G : ℂ → ℂ}
    (hb : ∀ y : ℝ, 0 < y → MemLp (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) 2 volume ∧
      eLpNorm (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) 2 volume ≤ ENNReal.ofReal M)
    {y : ℝ} (hy : 0 < y) : ∫ x : ℝ, ‖G ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M ^ 2 :=
  (eLpNorm_two_le_iff_integral_sq_le hM (hb y hy).1).mp (hb y hy).2

/-- Bounded analytic multiplication preserves `IsInUpperHalfPlaneHardy p`. -/
theorem IsInUpperHalfPlaneHardy.mul_bounded {p : ℝ≥0∞} {H G : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H openUpperHalfPlane) {C : ℝ} (hC : 0 ≤ C)
    (hH_bd : ∀ z ∈ openUpperHalfPlane, ‖H z‖ ≤ C) (hG : IsInUpperHalfPlaneHardy p G) :
    IsInUpperHalfPlaneHardy p (fun z ↦ H z * G z) := by
  obtain ⟨M, hM, hb⟩ := hG.exists_bound
  refine ⟨hH.mul hG.1, ⟨C * M, mul_nonneg hC hM, fun y hy ↦ ?_⟩⟩
  obtain ⟨hm, he⟩ := hb y hy
  have hcont_H : Continuous (fun x : ℝ ↦ H ((x : ℂ) + I * (y : ℂ))) :=
    hH.continuousOn.comp_continuous (continuous_ofReal.add continuous_const) fun _ ↦ by simp [hy]
  have hle_pt : ∀ x : ℝ, ‖H ((x : ℂ) + I * (y : ℂ)) * G ((x : ℂ) + I * (y : ℂ))‖ ≤
      ‖(C : ℂ) * G ((x : ℂ) + I * (y : ℂ))‖ := fun x ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hH_bd _ (by simp [hy])) (norm_nonneg _)
  have hm_mul : MemLp (fun x : ℝ ↦ H ((x : ℂ) + I * (y : ℂ)) * G ((x : ℂ) + I * (y : ℂ))) p
      volume :=
    (hm.const_mul (C : ℂ)).mono (hcont_H.aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (ae_of_all _ hle_pt)
  refine ⟨hm_mul, ?_⟩
  have he1 : eLpNorm (fun x : ℝ ↦ H ((x : ℂ) + I * (y : ℂ)) * G ((x : ℂ) + I * (y : ℂ))) p volume ≤
      eLpNorm (fun x : ℝ ↦ (C : ℂ) * G ((x : ℂ) + I * (y : ℂ))) p volume :=
    eLpNorm_mono hm_mul.aestronglyMeasurable hle_pt
  have hrew : (fun x : ℝ ↦ (C : ℂ) * G ((x : ℂ) + I * (y : ℂ))) =
      (C : ℂ) • (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) := rfl
  rw [hrew, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC] at he1
  rw [ENNReal.ofReal_mul hC]
  exact he1.trans (mul_le_mul_of_nonneg_left he (by positivity))

private lemma continuous_horizontal_uhp {G : ℂ → ℂ} (hG : IsInUpperHalfPlaneHardy 2 G)
    {y : ℝ} (hy : 0 < y) : Continuous (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) :=
  hG.differentiableOn.continuousOn.comp_continuous (continuous_ofReal.add continuous_const)
    fun _ ↦ by simp [hy]

private lemma inv_sq_horizontal_eq {y : ℝ} {w : ℂ} (hy : y ≠ w.im) :
    (fun x : ℝ ↦ ‖((x : ℂ) + I * (y : ℂ) - w)⁻¹‖ ^ 2) =
      fun x : ℝ ↦ ((y - w.im) ^ 2)⁻¹ * (1 + ((x - w.re) / (y - w.im)) ^ 2)⁻¹ := by
  ext x
  have hnorm : ‖(x : ℂ) + I * (y : ℂ) - w‖ ^ 2 = (x - w.re) ^ 2 + (y - w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.sub_im,
      Complex.add_im, one_mul, zero_mul, zero_add]; ring
  rw [norm_inv, inv_pow, hnorm]; field_simp [pow_ne_zero 2 (sub_ne_zero.mpr hy)]; ring

private lemma integrable_inv_sq_horizontal {y : ℝ} {w : ℂ} (hy : y ≠ w.im) :
    Integrable (fun x : ℝ ↦ ‖((x : ℂ) + I * (y : ℂ) - w)⁻¹‖ ^ 2) volume := by
  rw [inv_sq_horizontal_eq hy]
  exact ((integrable_inv_one_add_sq.comp_div (sub_ne_zero.mpr hy)).comp_sub_right w.re).const_mul _

private lemma integral_inv_sq_horizontal {y : ℝ} {w : ℂ} (hy : y ≠ w.im) :
    ∫ x : ℝ, ‖((x : ℂ) + I * (y : ℂ) - w)⁻¹‖ ^ 2 = Real.pi / |y - w.im| := by
  set δ : ℝ := y - w.im
  rw [inv_sq_horizontal_eq hy, integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ ↦ (1 + (t / δ) ^ 2)⁻¹) w.re,
    Measure.integral_comp_div (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) δ, smul_eq_mul,
    integral_univ_inv_one_add_sq, ← sq_abs δ]
  field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hy)]

private lemma integrable_mul_of_sq_integrable_uhp {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ :=
  ((hf2.add hg2).div_const 2).mono' (hf.mul hg) (ae_of_all _ fun x ↦ by
    change ‖f x * g x‖ ≤ (f x ^ 2 + g x ^ 2) / 2
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)])

private lemma integral_mul_le_sqrt_mul_sqrt_uhp {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hfm := (memLp_two_iff_integrable_sq_norm hf).mpr (by simpa [sq_abs] using hf2)
  have hgm := (memLp_two_iff_integrable_sq_norm hg).mpr (by simpa [sq_abs] using hg2)
  have hinner : ∫ x, f x * g x ∂μ = ⟪hfm.toLp f, hgm.toLp g⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hfm.coeFn_toLp, hgm.coeFn_toLp] with x hx hy; simp [hx, hy, mul_comm]
  have hns : ∀ {u : ℝ → ℝ} (hu : MemLp u 2 μ), ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := fun hu ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ by simp [hx, sq])
  refine (le_of_eq_of_le hinner (real_inner_le_norm (hfm.toLp f) (hgm.toLp g))).trans_eq ?_
  rw [← Real.sqrt_sq (norm_nonneg (hfm.toLp f)), ← Real.sqrt_sq (norm_nonneg (hgm.toLp g)),
    hns hfm, hns hgm]

private lemma integrable_div_sub_of_l2 {f : ℝ → ℂ} {y : ℝ} {w : ℂ} (hyw : y ≠ w.im)
    (hf_m : AEStronglyMeasurable f volume) (hf2 : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume) :
    Integrable (fun x : ℝ ↦ f x / ((x : ℂ) + I * (y : ℂ) - w)) volume := by
  have hc : Continuous (fun x : ℝ ↦ ((x : ℂ) + I * (y : ℂ) - w)⁻¹) :=
    ((continuous_ofReal.add continuous_const).sub continuous_const).inv₀ fun _ h0 ↦
      hyw (by simpa [sub_eq_zero] using congrArg Complex.im h0)
  have h1 := integrable_mul_of_sq_integrable_uhp hc.norm.aestronglyMeasurable
    hf_m.norm (integrable_inv_sq_horizontal hyw) hf2
  refine h1.mono' ((hf_m.mul hc.aestronglyMeasurable).congr
    (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)) (ae_of_all _ fun x ↦ ?_)
  rw [norm_div, div_eq_mul_inv, mul_comm, ← norm_inv ((x : ℂ) + I * (y : ℂ) - w)]

private lemma norm_integral_div_sub_le_set {s : Set ℝ} {f : ℝ → ℂ} {y : ℝ} {w : ℂ}
    (hyw : y ≠ w.im) (hf_m : AEStronglyMeasurable f volume)
    (hf2 : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume) :
    ‖∫ x in s, f x / ((x : ℂ) + I * (y : ℂ) - w)‖ ≤
      Real.sqrt (∫ x in s, ‖f x‖ ^ 2) *
        Real.sqrt (∫ x in s, ‖((x : ℂ) + I * (y : ℂ) - w)⁻¹‖ ^ 2) := by
  have h1 := norm_integral_le_integral_norm (μ := volume.restrict s)
    (fun x : ℝ ↦ f x / ((x : ℂ) + I * (y : ℂ) - w))
  have heq : ∫ x in s, ‖f x / ((x : ℂ) + I * (y : ℂ) - w)‖ =
      ∫ x in s, ‖f x‖ * ‖((x : ℂ) + I * (y : ℂ) - w)⁻¹‖ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [norm_div, div_eq_mul_inv, norm_inv])
  have hK_c : Continuous (fun x : ℝ ↦ ‖((x : ℂ) + I * (y : ℂ) - w)⁻¹‖) :=
    ((continuous_ofReal.add continuous_const).sub continuous_const).inv₀ (fun _ h0 ↦
      hyw (by simpa [sub_eq_zero] using congrArg Complex.im h0)) |>.norm
  exact (h1.trans_eq heq).trans (integral_mul_le_sqrt_mul_sqrt_uhp hf_m.norm.restrict
    hK_c.aestronglyMeasurable.restrict hf2.integrableOn
    (integrable_inv_sq_horizontal hyw).integrableOn)

private lemma norm_integral_div_sub_le {f : ℝ → ℂ} {y : ℝ} {w : ℂ} (hyw : y ≠ w.im)
    (hf_m : AEStronglyMeasurable f volume) (hf2 : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume) :
    ‖∫ x : ℝ, f x / ((x : ℂ) + I * (y : ℂ) - w)‖ ≤
      Real.sqrt (∫ x : ℝ, ‖f x‖ ^ 2) * Real.sqrt (Real.pi / |y - w.im|) := by
  simpa only [Measure.restrict_univ, integral_inv_sq_horizontal hyw] using
    norm_integral_div_sub_le_set (s := univ) hyw hf_m hf2

private lemma integrable_vertical_energy_uhp {G : ℂ → ℂ} (hG : IsInUpperHalfPlaneHardy 2 G)
    {ε S : ℝ} (hε : 0 < ε) :
    Integrable (fun x : ℝ ↦ ∫ y in Icc ε S, ‖G ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) volume := by
  obtain ⟨M, hM, hb⟩ := hG.exists_bound
  let g : ℝ × ℝ → ℝ := fun p ↦ ‖G ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2
  have hcont : ContinuousOn g (univ ×ˢ Icc ε S) :=
    ((hG.differentiableOn.continuousOn.comp
      ((continuous_ofReal.comp continuous_fst).add
        ((continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn fun _ hp ↦ by
        simpa [mem_openUpperHalfPlane_iff] using hε.trans_le hp.2.1).norm).pow 2
  have haes : AEStronglyMeasurable g ((volume : Measure ℝ).prod (volume.restrict (Icc ε S))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Icc)
  have hprod : Integrable g ((volume : Measure ℝ).prod (volume.restrict (Icc ε S))) := by
    refine ⟨haes, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _),
      lintegral_prod_symm (fun p ↦ ENNReal.ofReal (g p))
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable haes.aemeasurable)]
    calc ∫⁻ y in Icc ε S, ∫⁻ x : ℝ, ENNReal.ofReal (g (x, y))
        ≤ ∫⁻ _ in Icc ε S, ENNReal.ofReal (M ^ 2) := setLIntegral_mono_ae aemeasurable_const
          (ae_of_all _ fun y hy ↦ by
            have hy0 : 0 < y := hε.trans_le hy.1
            have heq : (fun x : ℝ ↦ ENNReal.ofReal (g (x, y))) =
                fun x : ℝ ↦ ENNReal.ofReal (‖G ((x : ℂ) + I * (y : ℂ))‖ ^ 2) := by
              ext x; simp [g, mul_comm]
            rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hG.integrable_sq_horizontal hy0)
              (ae_of_all _ fun _ ↦ sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal
              (IsInUpperHalfPlaneHardy.integral_sq_horizontal_le hM hb hy0))
      _ = ENNReal.ofReal (M ^ 2) * volume (Icc ε S) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Icc])
  exact hprod.integral_prod_left

private lemma exists_gt_lt_of_integrable_nonneg_uhp {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) (hφ0 : ∀ x, 0 ≤ φ x) (M₀ : ℝ) : ∃ R > M₀, φ R < 1 := by
  by_contra h; push Not at h
  have hI0 : 0 ≤ ∫ x, φ x := integral_nonneg hφ0
  set L : ℝ := M₀ + (∫ x, φ x) + 1
  have hvol : ∫ _ in Ioc M₀ L, (1 : ℝ) = L - M₀ := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
  linarith [hvol ▸ setIntegral_mono_on (integrableOn_const (by simp)) hφ.integrableOn
    measurableSet_Ioc fun x hx ↦ h x hx.1,
    setIntegral_le_integral (s := Ioc M₀ L) hφ (ae_of_all _ hφ0)]

private lemma horizontal_strip_cauchy_uhp {G : ℂ → ℂ} (hG : IsInUpperHalfPlaneHardy 2 G)
    {w : ℂ} {ε S : ℝ} (hε : 0 < ε) (hεS : ε < S) (hw_ne : w.im ≠ ε) (hwS_ne : w.im ≠ S) :
    (∫ x : ℝ, G ((x : ℂ) + I * (ε : ℂ)) / ((x : ℂ) + I * (ε : ℂ) - w)) -
      (∫ x : ℝ, G ((x : ℂ) + I * (S : ℂ)) / ((x : ℂ) + I * (S : ℂ) - w)) =
      if ε < w.im ∧ w.im < S then 2 * (Real.pi : ℂ) * I * G w else 0 := by
  have hS0 : 0 < S := hε.trans hεS
  let hE : ℝ → ℝ := fun x ↦ ∫ y in Icc ε S, ‖G ((x : ℂ) + (y : ℂ) * I)‖ ^ 2
  have hhE : Integrable hE volume := integrable_vertical_energy_uhp hG hε
  choose R hRgt hRφ using fun n : ℕ ↦ exists_gt_lt_of_integrable_nonneg_uhp (hhE.add hhE.comp_neg)
    (fun _ ↦ add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (max (n : ℝ) (|w.re| + 1))
  have hR_top : Tendsto R atTop atTop := tendsto_atTop_mono
    (fun n ↦ (le_max_left (n : ℝ) _).trans (hRgt n).le) tendsto_natCast_atTop_atTop
  have hvert : ∀ (n : ℕ) (x : ℝ), (x = R n ∨ x = -R n) →
      ‖∫ y : ℝ in ε..S, ((x : ℂ) + (y : ℂ) * I - w)⁻¹ * G ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (R n - |w.re|)⁻¹ * ((S - ε + 1) / 2) := fun n x hx ↦ by
    have hRn : |w.re| + 1 < R n := (le_max_right _ _).trans_lt (hRgt n)
    have hden_pos : 0 < R n - |w.re| := by linarith
    have hx_ne : x ≠ w.re := by
      rcases hx with rfl | rfl <;> linarith [le_abs_self w.re, neg_abs_le w.re]
    have hinv_le : ∀ y ∈ Icc ε S, ‖((x : ℂ) + (y : ℂ) * I - w)⁻¹‖ ≤ (R n - |w.re|)⁻¹ := fun y _ ↦ by
      have hre : R n - |w.re| ≤ |((x : ℂ) + (y : ℂ) * I - w).re| := by
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero]
        rcases hx with rfl | rfl
        · exact (show _ ≤ R n - w.re by linarith [le_abs_self w.re]).trans (le_abs_self _)
        · exact (show _ ≤ -(-R n - w.re) by linarith [neg_abs_le w.re]).trans (neg_le_abs _)
      rw [norm_inv]; exact inv_anti₀ hden_pos (hre.trans (Complex.abs_re_le_norm _))
    have hGc : ContinuousOn (fun y : ℝ ↦ G ((x : ℂ) + (y : ℂ) * I)) (Icc ε S) :=
      hG.differentiableOn.continuousOn.comp (continuous_const.add
        (continuous_ofReal.mul continuous_const)).continuousOn fun _ hy ↦ by
          simpa [mem_openUpperHalfPlane_iff] using hε.trans_le hy.1
    have hinv_c : ContinuousOn (fun y : ℝ ↦ ‖((x : ℂ) + (y : ℂ) * I - w)⁻¹‖) (Icc ε S) :=
      (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const).inv₀
        fun _ h0 ↦ hx_ne (by simpa [sub_eq_zero] using congrArg Complex.re h0)).norm.continuousOn
    have hE_le : hE x ≤ 1 := by
      have hlt : hE (R n) + hE (-R n) < 1 := hRφ n
      rcases hx with rfl | rfl <;> linarith [show 0 ≤ hE (R n) from integral_nonneg fun _ ↦
        sq_nonneg _, show 0 ≤ hE (-R n) from integral_nonneg fun _ ↦ sq_nonneg _]
    have hvol : ∫ _ in Icc ε S, (1 : ℝ) = S - ε := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hεS.le)]
    calc ‖∫ y : ℝ in ε..S, ((x : ℂ) + (y : ℂ) * I - w)⁻¹ * G ((x : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y : ℝ in ε..S, ‖((x : ℂ) + (y : ℂ) * I - w)⁻¹ * G ((x : ℂ) + (y : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hεS.le
      _ = ∫ y in Icc ε S, ‖((x : ℂ) + (y : ℂ) * I - w)⁻¹‖ * ‖G ((x : ℂ) + (y : ℂ) * I)‖ := by
          rw [intervalIntegral.integral_of_le hεS.le, ← integral_Icc_eq_integral_Ioc]
          simp only [norm_mul]
      _ ≤ ∫ y in Icc ε S, (R n - |w.re|)⁻¹ * ((1 + ‖G ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) / 2) :=
          setIntegral_mono_on (hinv_c.mul hGc.norm).integrableOn_Icc
            (((continuousOn_const.add (hGc.norm.pow 2)).div_const 2).const_mul _).integrableOn_Icc
            measurableSet_Icc fun y hy ↦ mul_le_mul (hinv_le y hy)
              (by nlinarith [sq_nonneg (‖G ((x : ℂ) + (y : ℂ) * I)‖ - 1)]) (norm_nonneg _)
              (inv_nonneg.mpr hden_pos.le)
      _ = (R n - |w.re|)⁻¹ * ((S - ε + hE x) / 2) := by
          have hGc2 : IntegrableOn (fun y : ℝ ↦ ‖G ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) (Icc ε S) volume :=
            (hGc.norm.pow 2).integrableOn_Icc
          rw [integral_const_mul, integral_div, integral_add
            (integrableOn_const (C := (1 : ℝ)) (hs := by simp)) hGc2, hvol]
      _ ≤ (R n - |w.re|)⁻¹ * ((S - ε + 1) / 2) := by gcongr
  have hinv_t : Tendsto (fun n ↦ (R n - |w.re|)⁻¹ * ((S - ε + 1) / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ((hR_top.atTop_add tendsto_const_nhds).congr fun _ ↦
      (sub_eq_add_neg _ _).symm)).mul_const ((S - ε + 1) / 2)
  have h_hint : ∀ {t : ℝ}, 0 < t → w.im ≠ t →
      Integrable (fun x : ℝ ↦ ((x : ℂ) + (t : ℂ) * I - w)⁻¹ * G ((x : ℂ) + (t : ℂ) * I)) volume :=
    fun ht hwt ↦ by
      simpa only [mul_comm _ I, div_eq_mul_inv, mul_comm (G _)] using
        integrable_div_sub_of_l2 hwt.symm (continuous_horizontal_uhp hG ht).aestronglyMeasurable
          (hG.integrable_sq_horizontal ht)
  have htot := (((intervalIntegral_tendsto_integral (h_hint hε hw_ne)
      (tendsto_neg_atTop_atBot.comp hR_top) hR_top).sub (intervalIntegral_tendsto_integral
      (h_hint hS0 hwS_ne) (tendsto_neg_atTop_atBot.comp hR_top) hR_top)).add
    ((squeeze_zero_norm (fun n ↦ hvert n (R n) (Or.inl rfl)) hinv_t).const_smul I)).sub
    ((squeeze_zero_norm (fun n ↦ hvert n (-R n) (Or.inr rfl)) hinv_t).const_smul I)
  have hrect_eq : ∀ n : ℕ,
      (∫ x : ℝ in (-R n)..(R n), ((x : ℂ) + (ε : ℂ) * I - w)⁻¹ * G ((x : ℂ) + (ε : ℂ) * I)) -
        (∫ x : ℝ in (-R n)..(R n), ((x : ℂ) + (S : ℂ) * I - w)⁻¹ * G ((x : ℂ) + (S : ℂ) * I)) +
        I * (∫ y : ℝ in ε..S, ((R n : ℂ) + (y : ℂ) * I - w)⁻¹ * G ((R n : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in ε..S, ((-R n : ℂ) + (y : ℂ) * I - w)⁻¹ * G ((-R n : ℂ) + (y : ℂ) * I)) =
      if ε < w.im ∧ w.im < S then 2 * (Real.pi : ℂ) * I * G w else 0 := fun n ↦ by
    have hRn : |w.re| + 1 < R n := (le_max_right _ _).trans_lt (hRgt n)
    have ha : -R n < w.re := by linarith [neg_abs_le w.re]
    have hb : w.re < R n := by linarith [le_abs_self w.re]
    split_ifs with hw_in
    · simpa only [smul_eq_mul, ofReal_neg] using integral_boundary_rect_sub_inv_smul (a := -R n)
        (b := R n) (c := ε) (d := S) ha hb hw_in.1 hw_in.2 fun z hz ↦
        hG.differentiableOn.differentiableAt
          (isOpen_openUpperHalfPlane.mem_nhds (hε.trans_le hz.2.1))
    · have hw_out : w ∉ (Icc (-R n) (R n)) ×ℂ (Icc ε S) := fun hmem ↦
        hw_in ⟨lt_of_le_of_ne hmem.2.1 hw_ne.symm, lt_of_le_of_ne hmem.2.2 hwS_ne⟩
      have hf_diff : ∀ z ∈ (Icc (-R n) (R n)) ×ℂ (Icc ε S),
          DifferentiableAt ℂ (fun u : ℂ ↦ (u - w)⁻¹ * G u) z := fun z hz ↦
        ((differentiableAt_id.sub_const w).inv (sub_ne_zero.mpr fun h0 ↦ hw_out (h0 ▸ hz))).mul
          (hG.differentiableOn.differentiableAt
            (isOpen_openUpperHalfPlane.mem_nhds (hε.trans_le hz.2.1)))
      have hcont' : ContinuousOn (fun u : ℂ ↦ (u - w)⁻¹ * G u) (uIcc (-R n) (R n) ×ℂ uIcc ε S) := by
        rw [uIcc_of_le (ha.le.trans hb.le), uIcc_of_le hεS.le]
        exact fun z hz ↦ (hf_diff z hz).continuousAt.continuousWithinAt
      have hzero := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        (fun u : ℂ ↦ (u - w)⁻¹ * G u) ⟨-R n, ε⟩ ⟨R n, S⟩ ∅ countable_empty hcont'
        fun z hz ↦ hf_diff z ⟨Ioo_subset_Icc_self (by
            rw [min_eq_left (ha.le.trans hb.le), max_eq_right (ha.le.trans hb.le)] at hz
            exact hz.1.1),
          Ioo_subset_Icc_self (by
            rw [min_eq_left hεS.le, max_eq_right hεS.le] at hz
            exact hz.1.2)⟩
      simpa only [smul_eq_mul, ofReal_neg] using hzero
  have hlim_eq := tendsto_nhds_unique (htot.congr fun n ↦ by
    simpa only [Function.comp_apply, smul_eq_mul, ofReal_neg] using hrect_eq n) tendsto_const_nhds
  simp only [smul_zero, add_zero, sub_zero] at hlim_eq
  simpa only [mul_comm _ I, div_eq_mul_inv, mul_comm (G _)] using hlim_eq

private lemma tendsto_horizontal_cauchy_tail_zero {G : ℂ → ℂ} (hG : IsInUpperHalfPlaneHardy 2 G)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y : ℝ, 0 < y → MemLp (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) 2 volume ∧
      eLpNorm (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) 2 volume ≤ ENNReal.ofReal M)
    (w : ℂ) :
    Tendsto (fun S : ℝ ↦
        ∫ x : ℝ, G ((x : ℂ) + I * (S : ℂ)) / ((x : ℂ) + I * (S : ℂ) - w)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun S : ℝ ↦ M * Real.sqrt (Real.pi / (S - w.im))) ?_ ?_
  · filter_upwards [eventually_gt_atTop (max 0 w.im)] with S hS
    have hS0 : 0 < S := (le_max_left 0 w.im).trans_lt hS
    have hSw : w.im < S := (le_max_right 0 w.im).trans_lt hS
    have hbd := norm_integral_div_sub_le (f := fun x ↦ G ((x : ℂ) + I * (S : ℂ))) hSw.ne'
      (continuous_horizontal_uhp hG hS0).aestronglyMeasurable (hG.integrable_sq_horizontal hS0)
    rw [abs_of_pos (sub_pos.mpr hSw)] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt
      (IsInUpperHalfPlaneHardy.integral_sq_horizontal_le hM hb hS0)).trans_eq (Real.sqrt_sq hM))
      (Real.sqrt_nonneg _))
  · have hsub : Tendsto (fun S : ℝ ↦ S - w.im) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).congr fun _ ↦ (sub_eq_add_neg _ _).symm
    simpa using ((tendsto_const_nhds.div_atTop hsub).sqrt).const_mul M

/-- **Shifted-line Cauchy integral formula on `H²(ℂ⁺)`**: for `G ∈ H²(ℂ⁺)` and `0 < ε < w.im`,
`∫ x : ℝ, G (x + i ε) / (x + i ε - w) = 2 π i * G w`. -/
theorem IsInUpperHalfPlaneHardy.integral_div_sub_eq_of_lt_im {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy 2 G) {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ε < w.im) :
    Integrable (fun x : ℝ ↦ G ((x : ℂ) + I * (ε : ℂ)) / ((x : ℂ) + I * (ε : ℂ) - w)) volume ∧
      ∫ x : ℝ, G ((x : ℂ) + I * (ε : ℂ)) / ((x : ℂ) + I * (ε : ℂ) - w) =
        2 * (Real.pi : ℂ) * I * G w := by
  obtain ⟨M, hM, hb⟩ := hG.exists_bound
  refine ⟨integrable_div_sub_of_l2 hw.ne (continuous_horizontal_uhp hG hε).aestronglyMeasurable
    (hG.integrable_sq_horizontal hε), ?_⟩
  have hS_zero := tendsto_horizontal_cauchy_tail_zero hG hM hb w
  have hev : ∀ᶠ S : ℝ in atTop,
      (∫ x : ℝ, G ((x : ℂ) + I * (ε : ℂ)) / ((x : ℂ) + I * (ε : ℂ) - w)) -
        (∫ x : ℝ, G ((x : ℂ) + I * (S : ℂ)) / ((x : ℂ) + I * (S : ℂ) - w)) =
        2 * (Real.pi : ℂ) * I * G w := by
    filter_upwards [eventually_gt_atTop w.im] with S hS
    simpa [hw, hS] using horizontal_strip_cauchy_uhp hG hε (hw.trans hS) hw.ne' hS.ne
  simpa only [sub_zero] using
    tendsto_nhds_unique ((tendsto_const_nhds.sub hS_zero).congr' hev) tendsto_const_nhds

/-- **Shifted-line Cauchy vanishing formula on `H²(ℂ⁺)`**: for `G ∈ H²(ℂ⁺)` and `w.im < ε` with
`0 < ε`, `∫ x : ℝ, G (x + i ε) / (x + i ε - w) = 0`. -/
theorem IsInUpperHalfPlaneHardy.integral_div_sub_eq_zero_of_im_lt {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy 2 G) {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : w.im < ε) :
    Integrable (fun x : ℝ ↦ G ((x : ℂ) + I * (ε : ℂ)) / ((x : ℂ) + I * (ε : ℂ) - w)) volume ∧
      ∫ x : ℝ, G ((x : ℂ) + I * (ε : ℂ)) / ((x : ℂ) + I * (ε : ℂ) - w) = 0 := by
  obtain ⟨M, hM, hb⟩ := hG.exists_bound
  refine ⟨integrable_div_sub_of_l2 hw.ne' (continuous_horizontal_uhp hG hε).aestronglyMeasurable
    (hG.integrable_sq_horizontal hε), ?_⟩
  have hS_zero := tendsto_horizontal_cauchy_tail_zero hG hM hb w
  have hev : ∀ᶠ S : ℝ in atTop,
      (∫ x : ℝ, G ((x : ℂ) + I * (ε : ℂ)) / ((x : ℂ) + I * (ε : ℂ) - w)) -
        (∫ x : ℝ, G ((x : ℂ) + I * (S : ℂ)) / ((x : ℂ) + I * (S : ℂ) - w)) = 0 := by
    filter_upwards [eventually_gt_atTop ε] with S hS
    simpa [hw.not_gt] using horizontal_strip_cauchy_uhp hG hε hS hw.ne (hw.trans hS).ne
  simpa only [sub_zero] using
    tendsto_nhds_unique ((tendsto_const_nhds.sub hS_zero).congr' hev) tendsto_const_nhds

/-- **Sharp pointwise evaluation bound on `H²(ℂ⁺)`**: if `G ∈ H²(ℂ⁺)` has uniform horizontal
`L²` bound `M ≥ 0`, then `‖G w‖ ≤ M / √(4 π w.im)` for every `w ∈ openUpperHalfPlane`. -/
theorem IsInUpperHalfPlaneHardy.norm_le_of_mem_openUpperHalfPlane {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy 2 G) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y : ℝ, 0 < y → MemLp (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) 2 volume ∧
      eLpNorm (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) 2 volume ≤ ENNReal.ofReal M)
    {w : ℂ} (hw : w ∈ openUpperHalfPlane) :
    ‖G w‖ ≤ M / Real.sqrt (4 * Real.pi * w.im) := by
  have hw0 : 0 < w.im := hw
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε < w.im →
      ‖G w‖ ≤ M / Real.sqrt (4 * Real.pi * (w.im - ε)) := fun ε hε hεw ↦ by
    have h2pi : 2 * Real.pi * ‖G w‖ =
        ‖∫ x : ℝ, G ((x : ℂ) + I * (ε : ℂ)) / ((x : ℂ) + I * (ε : ℂ) - w)‖ := by
      rw [(hG.integral_div_sub_eq_of_lt_im hε hεw).2, norm_mul, norm_mul, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hbd := norm_integral_div_sub_le (f := fun x ↦ G ((x : ℂ) + I * (ε : ℂ))) hεw.ne
      (continuous_horizontal_uhp hG hε).aestronglyMeasurable (hG.integrable_sq_horizontal hε)
    rw [abs_of_neg (sub_neg.mpr hεw), neg_sub] at hbd
    have hnorm_le := hbd.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt
      (IsInUpperHalfPlaneHardy.integral_sq_horizontal_le hM hb hε)).trans_eq (Real.sqrt_sq hM))
      (Real.sqrt_nonneg _))
    have hsq : M * Real.sqrt (Real.pi / (w.im - ε)) / (2 * Real.pi) =
        M / Real.sqrt (4 * Real.pi * (w.im - ε)) := by
      have hpi := Real.pi_pos
      have hwe : 0 < w.im - ε := sub_pos.mpr hεw
      rw [Real.sqrt_div hpi.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
        show 2 * Real.pi = 2 * Real.sqrt Real.pi * Real.sqrt Real.pi by
          rw [mul_assoc, Real.mul_self_sqrt hpi.le]]
      field_simp [Real.sqrt_pos.mpr hpi, Real.sqrt_pos.mpr hwe]
    exact ((le_div_iff₀' Real.two_pi_pos).mpr (h2pi ▸ hnorm_le)).trans_eq hsq
  have htend : Tendsto (fun ε : ℝ ↦ M / Real.sqrt (4 * Real.pi * (w.im - ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (M / Real.sqrt (4 * Real.pi * w.im))) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ M / Real.sqrt (4 * Real.pi * (w.im - ε))) 0 :=
      continuousAt_const.div
        (ContinuousAt.sqrt (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)))
        (Real.sqrt_ne_zero'.mpr (by rw [sub_zero]; positivity))
    simpa only [sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT hw0) fun ε hε ↦ hε_bound ε hε.1 hε.2)

/-- **Fatou boundary `L²` membership**: if `G ∈ H²(ℂ⁺)` with uniform horizontal `L²` bound `M`
extends continuously to `{z | 0 ≤ z.im}`, then `G|ℝ` belongs to `L²(ℝ)` with
`eLpNorm (fun x : ℝ ↦ G x) 2 volume ≤ ENNReal.ofReal M`. -/
theorem IsInUpperHalfPlaneHardy.memLp_boundary_of_continuousOn {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy 2 G) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y : ℝ, 0 < y → MemLp (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) 2 volume ∧
      eLpNorm (fun x : ℝ ↦ G ((x : ℂ) + I * (y : ℂ))) 2 volume ≤ ENNReal.ofReal M)
    (hcont : ContinuousOn G {z | 0 ≤ z.im}) :
    MemLp (fun x : ℝ ↦ G (x : ℂ)) 2 volume ∧
      eLpNorm (fun x : ℝ ↦ G (x : ℂ)) 2 volume ≤ ENNReal.ofReal M := by
  have haes : AEStronglyMeasurable (fun x : ℝ ↦ G (x : ℂ)) volume :=
    (hcont.comp_continuous continuous_ofReal fun _ ↦ by simp).aestronglyMeasurable
  let y : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hy_pos : ∀ n : ℕ, 0 < y n := fun n ↦ by positivity
  have hlim_pt : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ ‖G ((x : ℂ) + I * (y n : ℂ))‖ₑ ^ 2)
      atTop (𝓝 (‖G (x : ℂ)‖ₑ ^ 2)) := fun x ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ (x : ℂ) + I * (y n : ℂ)) atTop (𝓝 (x : ℂ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (y n : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
    have hmap : Tendsto (fun n : ℕ ↦ (x : ℂ) + I * (y n : ℂ)) atTop
        (𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun n : ℕ ↦ (x : ℂ) + I * (y n : ℂ))
        h0 (Eventually.of_forall fun n ↦ by
          change 0 ≤ ((x : ℂ) + I * (y n : ℂ)).im; simp [(hy_pos n).le])
    have hr := (((hcont (x : ℂ) (by change 0 ≤ (x : ℂ).im; simp)).tendsto.comp hmap).norm.pow 2)
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr).congr'
      (Eventually.of_forall fun n ↦ ?_) |>.trans_eq ?_
    · simp only [Function.comp_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    · simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hfatou := MeasureTheory.lintegral_liminf_le (u := atTop) (μ := (volume : Measure ℝ))
    (fun n : ℕ ↦ (continuous_horizontal_uhp hG (hy_pos n)).eNorm.measurable.pow_const 2)
  simp_rw [fun x : ℝ ↦ (hlim_pt x).liminf_eq] at hfatou
  have hle_n : ∀ n : ℕ, (∫⁻ x : ℝ, ‖G ((x : ℂ) + I * (y n : ℂ))‖ₑ ^ 2) ≤
      ENNReal.ofReal (M ^ 2) := fun n ↦ by
    have hlin : (∫⁻ x : ℝ, ‖G ((x : ℂ) + I * (y n : ℂ))‖ₑ ^ 2) =
        ENNReal.ofReal (∫ x : ℝ, ‖G ((x : ℂ) + I * (y n : ℂ))‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hG.integrable_sq_horizontal (hy_pos n))
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hlin]
    exact ENNReal.ofReal_le_ofReal
      (IsInUpperHalfPlaneHardy.integral_sq_horizontal_le hM hb (hy_pos n))
  have htot : (∫⁻ x : ℝ, ‖G (x : ℂ)‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal (M ^ 2) := by
    have hliminf := liminf_le_of_frequently_le (f := (atTop : Filter ℕ))
      (Frequently.of_forall hle_n)
    simpa only [ENNReal.rpow_two] using hfatou.trans hliminf
  have heLp : eLpNorm (fun x : ℝ ↦ G (x : ℂ)) 2 volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haes,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, one_div]
    calc (∫⁻ x : ℝ, ‖G (x : ℂ)‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹
        ≤ (ENNReal.ofReal (M ^ 2)) ^ (2 : ℝ)⁻¹ := ENNReal.rpow_le_rpow htot (by norm_num)
      _ = ENNReal.ofReal ((M ^ 2) ^ (2 : ℝ)⁻¹) :=
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg M) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      _ = ENNReal.ofReal M := by rw [← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq hM]
  exact ⟨heLp.trans_lt ENNReal.ofReal_lt_top, heLp⟩

private lemma tendsto_boundary_cauchy_weak {G : ℂ → ℂ} (hG : IsInUpperHalfPlaneHardy 2 G)
    (hcont : ContinuousOn G {z | 0 ≤ z.im}) {w : ℂ} (hw : w.im ≠ 0) :
    Integrable (fun x : ℝ ↦ G (x : ℂ) / ((x : ℂ) - w)) volume ∧
      Tendsto (fun n : ℕ ↦
          ∫ x : ℝ, G ((x : ℂ) + I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) /
            ((x : ℂ) + I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - w))
        atTop (𝓝 (∫ x : ℝ, G (x : ℂ) / ((x : ℂ) - w))) := by
  obtain ⟨M, hM, hb⟩ := hG.exists_bound
  obtain ⟨hmem0, he0⟩ := hG.memLp_boundary_of_continuousOn hM hb hcont
  have hsq0 := (memLp_two_iff_integrable_sq_norm hmem0.aestronglyMeasurable).mp hmem0
  have hsq0_le := (eLpNorm_two_le_iff_integral_sq_le hM hmem0).mp he0
  let y : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hy_pos : ∀ n : ℕ, 0 < y n := fun n ↦ by positivity
  have hy_lim : Tendsto y atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hK0_c : Continuous (fun x : ℝ ↦ ((x : ℂ) - w)⁻¹) :=
    (continuous_ofReal.sub continuous_const).inv₀ fun _ h0 ↦
      hw (by simpa [sub_eq_zero] using congrArg Complex.im h0)
  have hK0_sq : Integrable (fun x : ℝ ↦ ‖((x : ℂ) - w)⁻¹‖ ^ 2) volume := by
    simpa using integrable_inv_sq_horizontal (y := 0) (w := w) hw.symm
  have hint0 : Integrable (fun x : ℝ ↦ G (x : ℂ) / ((x : ℂ) - w)) volume := by
    simpa using integrable_div_sub_of_l2 (y := 0) hw.symm hmem0.aestronglyMeasurable hsq0
  have hint_n : ∀ n : ℕ, Integrable (fun x : ℝ ↦ G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w))
      volume := fun n ↦ by
    simpa using integrable_div_sub_of_l2 (y := 0) hw.symm
      (continuous_horizontal_uhp hG (hy_pos n)).aestronglyMeasurable
      (hG.integrable_sq_horizontal (hy_pos n))
  refine ⟨hint0, ?_⟩
  have hker_zero : Tendsto (fun n : ℕ ↦
      ∫ x : ℝ, (G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) + I * (y n : ℂ) - w) -
        G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w))) atTop (𝓝 0) := by
    let B₀ : ℝ := Real.sqrt (Real.pi / |w.im|)
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ y n * (2 / |w.im|) * M * B₀) ?_ ?_
    · filter_upwards [hy_lim.eventually (gt_mem_nhds (half_pos (abs_pos.mpr hw)))] with n hyn
      have hyw_ne : y n ≠ w.im := fun heq ↦ by
        have hw_pos : 0 < w.im := heq ▸ hy_pos n
        rw [abs_of_pos hw_pos] at hyn; linarith
      have hyw_ge : |w.im| / 2 ≤ |y n - w.im| := by
        have htri := abs_sub_abs_le_abs_sub w.im (y n)
        rw [abs_of_pos (hy_pos n), abs_sub_comm] at htri; linarith
      have hint_a := integrable_div_sub_of_l2 hyw_ne
        (continuous_horizontal_uhp hG (hy_pos n)).aestronglyMeasurable
        (hG.integrable_sq_horizontal (hy_pos n))
      have hpt : ∀ x : ℝ,
          ‖G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) + I * (y n : ℂ) - w) -
            G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w)‖ ≤
          (y n * (2 / |w.im|)) * (‖G ((x : ℂ) + I * (y n : ℂ))‖ * ‖((x : ℂ) - w)⁻¹‖) := fun x ↦ by
        have h1 : (x : ℂ) + I * (y n : ℂ) - w ≠ 0 := fun h0 ↦
          hyw_ne (by simpa [sub_eq_zero] using congrArg Complex.im h0)
        have h2 : (x : ℂ) - w ≠ 0 := fun h0 ↦
          hw (by simpa [sub_eq_zero] using congrArg Complex.im h0)
        have hdiff_eq : G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) + I * (y n : ℂ) - w) -
            G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w) = G ((x : ℂ) + I * (y n : ℂ)) *
              (-(I * (y n : ℂ)) / (((x : ℂ) + I * (y n : ℂ) - w) * ((x : ℂ) - w))) := by
          field_simp [h1, h2]; ring
        rw [hdiff_eq, norm_mul, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (hy_pos n).le, norm_mul]
        have hinv_le : ‖(x : ℂ) + I * (y n : ℂ) - w‖⁻¹ ≤ 2 / |w.im| := by
          have hden_ge : |w.im| / 2 ≤ ‖(x : ℂ) + I * (y n : ℂ) - w‖ :=
            hyw_ge.trans (by simpa using Complex.abs_im_le_norm ((x : ℂ) + I * (y n : ℂ) - w))
          rw [← one_div, div_le_div_iff₀ (lt_of_lt_of_le (half_pos (abs_pos.mpr hw)) hden_ge)
            (abs_pos.mpr hw)]; linarith
        calc ‖G ((x : ℂ) + I * (y n : ℂ))‖ * (y n /
              (‖(x : ℂ) + I * (y n : ℂ) - w‖ * ‖(x : ℂ) - w‖))
            = y n * ‖(x : ℂ) + I * (y n : ℂ) - w‖⁻¹ *
                (‖G ((x : ℂ) + I * (y n : ℂ))‖ * ‖((x : ℂ) - w)⁻¹‖) := by rw [norm_inv]; ring
          _ ≤ (y n * (2 / |w.im|)) *
                (‖G ((x : ℂ) + I * (y n : ℂ))‖ * ‖((x : ℂ) - w)⁻¹‖) := by gcongr
      have hint_rhs := integrable_mul_of_sq_integrable_uhp
        (continuous_horizontal_uhp hG (hy_pos n)).norm.aestronglyMeasurable
        hK0_c.norm.aestronglyMeasurable (hG.integrable_sq_horizontal (hy_pos n)) hK0_sq
      have hnorm_le := (norm_integral_le_integral_norm _).trans ((integral_mono
        (hint_a.sub (hint_n n)).norm (hint_rhs.const_mul _) hpt).trans_eq (integral_const_mul _ _))
      have hcs := integral_mul_le_sqrt_mul_sqrt_uhp
        (continuous_horizontal_uhp hG (hy_pos n)).norm.aestronglyMeasurable
        hK0_c.norm.aestronglyMeasurable (hG.integrable_sq_horizontal (hy_pos n)) hK0_sq
      rw [show (fun x : ℝ ↦ ‖((x : ℂ) - w)⁻¹‖ ^ 2) = fun x : ℝ ↦ ‖((x : ℂ) - w)⁻¹‖ ^ 2 from rfl,
        show ∫ x : ℝ, ‖((x : ℂ) - w)⁻¹‖ ^ 2 = Real.pi / |w.im| by
          simpa using integral_inv_sq_horizontal (y := 0) (w := w) hw.symm] at hcs
      have hsq_M : Real.sqrt (∫ x : ℝ, ‖G ((x : ℂ) + I * (y n : ℂ))‖ ^ 2) ≤ M :=
        (Real.sqrt_le_sqrt
          (IsInUpperHalfPlaneHardy.integral_sq_horizontal_le hM hb (hy_pos n))).trans_eq
          (Real.sqrt_sq hM)
      exact hnorm_le.trans ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans (by
        calc y n * (2 / |w.im|) * (Real.sqrt (∫ x : ℝ, ‖G ((x : ℂ) + I * (y n : ℂ))‖ ^ 2) * B₀)
            ≤ y n * (2 / |w.im|) * (M * B₀) := by gcongr
          _ = y n * (2 / |w.im|) * M * B₀ := by ring))
    · simpa using (((hy_lim.mul_const (2 / |w.im|)).mul_const M).mul_const B₀)
  have hweak : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w))
      atTop (𝓝 (∫ x : ℝ, G (x : ℂ) / ((x : ℂ) - w))) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    have htail_lim : Tendsto (fun R : ℝ ↦ ∫ x in (Icc (-R) R)ᶜ, ‖((x : ℂ) - w)⁻¹‖ ^ 2)
        atTop (𝓝 0) := by
      have hcompl : (fun R : ℝ ↦ ∫ x in (Icc (-R) R)ᶜ, ‖((x : ℂ) - w)⁻¹‖ ^ 2) =
          fun R : ℝ ↦ (∫ x : ℝ, ‖((x : ℂ) - w)⁻¹‖ ^ 2) -
            ∫ x in Icc (-R) R, ‖((x : ℂ) - w)⁻¹‖ ^ 2 := funext fun R ↦
        eq_sub_of_add_eq' (integral_add_compl measurableSet_Icc hK0_sq)
      rw [hcompl]
      have hmono := tendsto_setIntegral_of_monotone (f := fun x : ℝ ↦ ‖((x : ℂ) - w)⁻¹‖ ^ 2)
        (μ := volume) (fun _ : ℝ ↦ measurableSet_Icc)
        (fun _ _ hR ↦ Icc_subset_Icc (neg_le_neg hR) hR) hK0_sq.integrableOn
      have hunion : (⋃ R : ℝ, Icc (-R) R) = univ := by
        ext x; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
        exact ⟨|x|, neg_abs_le x, le_abs_self x⟩
      rw [hunion, setIntegral_univ] at hmono
      exact (tendsto_const_nhds.sub hmono).trans_eq (by rw [sub_self])
    obtain ⟨R, _, hR_tail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (htail_lim.eventually (gt_mem_nhds (by positivity : 0 < (δ / (4 * (M + 1))) ^ 2)))).exists
    have hR_tail_sqrt : Real.sqrt (∫ x in (Icc (-R) R)ᶜ, ‖((x : ℂ) - w)⁻¹‖ ^ 2) <
        δ / (4 * (M + 1)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ δ / (4 * (M + 1)))]
      exact Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) hR_tail
    obtain ⟨B_R, hBR⟩ := (isCompact_Icc.reProdIm isCompact_Icc).bddAbove_image
      (hcont.norm.mono (fun (_ : ℂ) (hz : _ ∈ Icc (-R) R ×ℂ Icc 0 1) ↦ hz.2.1))
    obtain ⟨C_K, _, hCK⟩ : ∃ C_K > 0, ∀ x : ℝ, ‖((x : ℂ) - w)⁻¹‖ ≤ C_K :=
      ⟨|w.im|⁻¹, inv_pos.mpr (abs_pos.mpr hw), fun x ↦ by
        rw [norm_inv]; exact inv_anti₀ (abs_pos.mpr hw)
          (by simpa using Complex.abs_im_le_norm ((x : ℂ) - w))⟩
    have hdct : Tendsto (fun n : ℕ ↦
        ∫ x in Icc (-R) R, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w))
        atTop (𝓝 (∫ x in Icc (-R) R, G (x : ℂ) / ((x : ℂ) - w))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ max B_R 0 * C_K) ?_
        (integrableOn_const (C := max B_R 0 * C_K) (hs := by simp)) ?_ ?_
      · intro n
        exact ((continuous_horizontal_uhp hG (hy_pos n)).div
          (continuous_ofReal.sub continuous_const) fun _ h0 ↦
            hw (by simpa [sub_eq_zero] using congrArg Complex.im h0)).aestronglyMeasurable.restrict
      · intro n
        refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
        have hy1 : y n ≤ 1 := div_le_one_of_le₀
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        have hmem : (x : ℂ) + I * (y n : ℂ) ∈ (Icc (-R) R) ×ℂ (Icc 0 1) :=
          ⟨by simpa using hx, by simp [(hy_pos n).le, hy1]⟩
        rw [norm_div, div_eq_mul_inv, ← norm_inv]
        exact mul_le_mul ((hBR ⟨_, hmem, rfl⟩).trans (le_max_left _ _)) (hCK x)
          (norm_nonneg _) (le_max_right _ _)
      · refine ae_restrict_of_forall_mem measurableSet_Icc fun x _ ↦ ?_
        have h0 : Tendsto (fun n : ℕ ↦ (x : ℂ) + I * (y n : ℂ)) atTop (𝓝 (x : ℂ)) := by
          have h1 : Tendsto (fun n : ℕ ↦ (y n : ℂ)) atTop (𝓝 (0 : ℂ)) :=
            (Complex.continuous_ofReal.tendsto 0).comp hy_lim
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
        have hmap : Tendsto (fun n : ℕ ↦ (x : ℂ) + I * (y n : ℂ)) atTop
            (𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
            (fun n : ℕ ↦ (x : ℂ) + I * (y n : ℂ)) h0
            (Eventually.of_forall fun n ↦ by
              change 0 ≤ ((x : ℂ) + I * (y n : ℂ)).im; simp [(hy_pos n).le])
        exact ((hcont (x : ℂ) (by change 0 ≤ (x : ℂ).im; simp)).tendsto.comp hmap).div_const
          ((x : ℂ) - w)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdct (δ / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsp1 := (integral_add_compl (measurableSet_Icc (a := -R) (b := R)) (hint_n n)).symm
    have hsp0 := (integral_add_compl (measurableSet_Icc (a := -R) (b := R)) hint0).symm
    rw [hsp1, hsp0, dist_eq_norm]
    have htail_bd : ∀ (f : ℝ → ℂ), AEStronglyMeasurable f volume →
        Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume → ∫ x : ℝ, ‖f x‖ ^ 2 ≤ M ^ 2 →
        ‖∫ x in (Icc (-R) R)ᶜ, f x / ((x : ℂ) - w)‖ ≤ δ / 4 := fun f hf_m hf_sq hf_le ↦ by
      have hcs := norm_integral_div_sub_le_set (s := (Icc (-R) R)ᶜ) (y := 0) hw.symm hf_m hf_sq
      simp only [ofReal_zero, mul_zero, add_zero] at hcs
      have hf_tail : Real.sqrt (∫ x in (Icc (-R) R)ᶜ, ‖f x‖ ^ 2) ≤ M :=
        (Real.sqrt_le_sqrt ((setIntegral_le_integral hf_sq (ae_of_all _ fun _ ↦
          sq_nonneg _)).trans hf_le)).trans_eq (Real.sqrt_sq hM)
      calc ‖∫ x in (Icc (-R) R)ᶜ, f x / ((x : ℂ) - w)‖
          ≤ Real.sqrt (∫ x in (Icc (-R) R)ᶜ, ‖f x‖ ^ 2) *
              Real.sqrt (∫ x in (Icc (-R) R)ᶜ, ‖((x : ℂ) - w)⁻¹‖ ^ 2) := hcs
        _ ≤ (M + 1) * (δ / (4 * (M + 1))) :=
            mul_le_mul (hf_tail.trans (by linarith)) hR_tail_sqrt.le
              (Real.sqrt_nonneg _) (by positivity)
        _ = δ / 4 := by field_simp [show M + 1 ≠ 0 by linarith]
    have h1 := hN n hn; rw [dist_eq_norm] at h1
    have h2 := htail_bd _ (continuous_horizontal_uhp hG (hy_pos n)).aestronglyMeasurable
      (hG.integrable_sq_horizontal (hy_pos n))
      (IsInUpperHalfPlaneHardy.integral_sq_horizontal_le hM hb (hy_pos n))
    have h3 := htail_bd _ hmem0.aestronglyMeasurable hsq0 hsq0_le
    rw [show (∫ x in Icc (-R) R, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w)) +
          (∫ x in (Icc (-R) R)ᶜ, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w)) -
          ((∫ x in Icc (-R) R, G (x : ℂ) / ((x : ℂ) - w)) +
            ∫ x in (Icc (-R) R)ᶜ, G (x : ℂ) / ((x : ℂ) - w)) =
        ((∫ x in Icc (-R) R, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w)) -
          ∫ x in Icc (-R) R, G (x : ℂ) / ((x : ℂ) - w)) +
          (∫ x in (Icc (-R) R)ᶜ, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w)) -
          ∫ x in (Icc (-R) R)ᶜ, G (x : ℂ) / ((x : ℂ) - w) by ring]
    have htri : ‖((∫ x in Icc (-R) R, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w)) -
          ∫ x in Icc (-R) R, G (x : ℂ) / ((x : ℂ) - w)) +
          (∫ x in (Icc (-R) R)ᶜ, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w)) -
          ∫ x in (Icc (-R) R)ᶜ, G (x : ℂ) / ((x : ℂ) - w)‖ ≤
        ‖(∫ x in Icc (-R) R, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w)) -
          ∫ x in Icc (-R) R, G (x : ℂ) / ((x : ℂ) - w)‖ +
          ‖∫ x in (Icc (-R) R)ᶜ, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w)‖ +
          ‖∫ x in (Icc (-R) R)ᶜ, G (x : ℂ) / ((x : ℂ) - w)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    linarith
  have hev_eq : ∀ᶠ n : ℕ in atTop,
      (∫ x : ℝ, (G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) + I * (y n : ℂ) - w) -
        G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w))) +
      (∫ x : ℝ, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) - w)) =
      ∫ x : ℝ, G ((x : ℂ) + I * (y n : ℂ)) / ((x : ℂ) + I * (y n : ℂ) - w) := by
    filter_upwards [hy_lim.eventually (gt_mem_nhds (abs_pos.mpr hw))] with n hyn
    have hyw_ne : y n ≠ w.im := fun heq ↦ by
      have hw_pos : 0 < w.im := heq ▸ hy_pos n
      rw [abs_of_pos hw_pos] at hyn; linarith
    have hint_a := integrable_div_sub_of_l2 hyw_ne
      (continuous_horizontal_uhp hG (hy_pos n)).aestronglyMeasurable
      (hG.integrable_sq_horizontal (hy_pos n))
    rw [integral_sub hint_a (hint_n n), sub_add_cancel]
  simpa only [zero_add] using (hker_zero.add hweak).congr' hev_eq

/-- **Continuous-boundary Cauchy integral formula on `H²(ℂ⁺)`**: if `G ∈ H²(ℂ⁺)` extends
continuously to `{z | 0 ≤ z.im}`, then for every `w ∈ openUpperHalfPlane`,
`∫ x : ℝ, G x / (x - w) = 2 π i * G w`. -/
theorem IsInUpperHalfPlaneHardy.integral_div_sub_eq_of_mem_openUpperHalfPlane {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy 2 G) (hcont : ContinuousOn G {z | 0 ≤ z.im})
    {w : ℂ} (hw : w ∈ openUpperHalfPlane) :
    Integrable (fun x : ℝ ↦ G (x : ℂ) / ((x : ℂ) - w)) volume ∧
      ∫ x : ℝ, G (x : ℂ) / ((x : ℂ) - w) = 2 * (Real.pi : ℂ) * I * G w := by
  have hw0 : 0 < w.im := hw
  obtain ⟨hint0, hlim⟩ := tendsto_boundary_cauchy_weak hG hcont hw0.ne'
  refine ⟨hint0, ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop,
      ∫ x : ℝ, G ((x : ℂ) + I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) /
        ((x : ℂ) + I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - w) = 2 * (Real.pi : ℂ) * I * G w := by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hw0)] with n hn
    exact (hG.integral_div_sub_eq_of_lt_im (by positivity) hn).2
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- **Continuous-boundary Cauchy vanishing formula on `H²(ℂ⁺)`**: if `G ∈ H²(ℂ⁺)` extends
continuously to `{z | 0 ≤ z.im}`, then for every `w ∈ openLowerHalfPlane`,
`∫ x : ℝ, G x / (x - w) = 0`. -/
theorem IsInUpperHalfPlaneHardy.integral_div_sub_eq_zero_of_mem_openLowerHalfPlane {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy 2 G) (hcont : ContinuousOn G {z | 0 ≤ z.im})
    {w : ℂ} (hw : w ∈ openLowerHalfPlane) :
    Integrable (fun x : ℝ ↦ G (x : ℂ) / ((x : ℂ) - w)) volume ∧
      ∫ x : ℝ, G (x : ℂ) / ((x : ℂ) - w) = 0 := by
  have hw0 : w.im < 0 := hw
  obtain ⟨hint0, hlim⟩ := tendsto_boundary_cauchy_weak hG hcont hw0.ne
  refine ⟨hint0, ?_⟩
  have heq : ∀ n : ℕ,
      ∫ x : ℝ, G ((x : ℂ) + I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) /
        ((x : ℂ) + I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - w) = 0 := fun n ↦
    (hG.integral_div_sub_eq_zero_of_im_lt (div_pos one_pos (by positivity))
      (hw0.trans (div_pos one_pos (by positivity)))).2
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n : ℕ ↦ (heq n).symm)

private lemma integrable_poisson_kernel_uhp {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Integrable (fun t : ℝ ↦ y / (Real.pi * ((t - x) ^ 2 + y ^ 2))) volume :=
  (((integrable_inv_one_add_sq.comp_div hy.ne').comp_sub_right x).const_mul (Real.pi * y)⁻¹).congr
    (ae_of_all _ fun t ↦ by
      have _h1 : Real.pi * ((t - x) ^ 2 + y ^ 2) ≠ 0 := by
        nlinarith [Real.pi_pos, sq_nonneg (t - x), sq_pos_of_pos hy]
      have _h2 : 1 + ((t - x) / y) ^ 2 ≠ 0 := by nlinarith [sq_nonneg ((t - x) / y)]
      field_simp [Real.pi_ne_zero, hy.ne']; ring)

private lemma integral_poisson_kernel_uhp {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ∫ t : ℝ, y / (Real.pi * ((t - x) ^ 2 + y ^ 2)) = 1 := by
  have heq : (fun t : ℝ ↦ y / (Real.pi * ((t - x) ^ 2 + y ^ 2))) =
      fun t : ℝ ↦ (Real.pi * y)⁻¹ * (1 + ((t - x) / y) ^ 2)⁻¹ := funext fun t ↦ by
    have _h1 : Real.pi * ((t - x) ^ 2 + y ^ 2) ≠ 0 := by
      nlinarith [Real.pi_pos, sq_nonneg (t - x), sq_pos_of_pos hy]
    have _h2 : 1 + ((t - x) / y) ^ 2 ≠ 0 := by nlinarith [sq_nonneg ((t - x) / y)]
    field_simp [Real.pi_ne_zero, hy.ne']; ring
  rw [heq, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ (1 + (u / y) ^ 2)⁻¹) x,
    Measure.integral_comp_div (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) y, smul_eq_mul,
    integral_univ_inv_one_add_sq, abs_of_pos hy]
  field_simp [Real.pi_ne_zero, hy.ne']

private lemma integrable_poisson_mul_sq {y : ℝ} (hy : 0 < y) (x : ℝ) {f : ℝ → ℝ}
    (hf : Integrable (fun t : ℝ ↦ f t ^ 2) volume) :
    Integrable (fun t : ℝ ↦ (y / (Real.pi * ((t - x) ^ 2 + y ^ 2))) * f t ^ 2) volume := by
  refine (hf.const_mul (Real.pi * y)⁻¹).mono' ?_ (ae_of_all _ fun t ↦ ?_)
  · exact ((continuous_const.div (continuous_const.mul
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)) fun s ↦ by
        change Real.pi * ((s - x) ^ 2 + y ^ 2) ≠ 0
        nlinarith [Real.pi_pos, sq_nonneg (s - x), sq_pos_of_pos hy]).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  · have hden : 0 < Real.pi * ((t - x) ^ 2 + y ^ 2) := by
      nlinarith [Real.pi_pos, sq_nonneg (t - x), sq_pos_of_pos hy]
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hy.le hden.le) (sq_nonneg _)),
      mul_comm, mul_comm (_⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← one_div, div_le_div_iff₀ hden (mul_pos Real.pi_pos hy)]
    nlinarith [Real.pi_pos, sq_nonneg (t - x)]

/-- **Poisson monotonicity on `H²(ℂ⁺)`**: if `G ∈ H²(ℂ⁺)` extends continuously to `{z | 0 ≤ z.im}`,
then for every `y > 0`, `∫ x : ℝ, ‖G (x + i y)‖ ^ 2 ≤ ∫ x : ℝ, ‖G x‖ ^ 2`. -/
theorem IsInUpperHalfPlaneHardy.integral_norm_sq_horizontal_le_boundary {G : ℂ → ℂ}
    (hG : IsInUpperHalfPlaneHardy 2 G) (hcont : ContinuousOn G {z | 0 ≤ z.im})
    {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, ‖G ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ ∫ x : ℝ, ‖G (x : ℂ)‖ ^ 2 := by
  obtain ⟨M, hM, hb⟩ := hG.exists_bound
  obtain ⟨hmem0, _⟩ := hG.memLp_boundary_of_continuousOn hM hb hcont
  have hsq0 := (memLp_two_iff_integrable_sq_norm hmem0.aestronglyMeasurable).mp hmem0
  have hpt : ∀ x : ℝ, ‖G ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤
      ∫ t : ℝ, (y / (Real.pi * ((t - x) ^ 2 + y ^ 2))) * ‖G (t : ℂ)‖ ^ 2 := fun x ↦ by
    let w : ℂ := (x : ℂ) + I * (y : ℂ)
    have hw_u : w ∈ openUpperHalfPlane := by simp [w, hy]
    obtain ⟨h1_int, h1_eq⟩ := hG.integral_div_sub_eq_of_mem_openUpperHalfPlane hcont hw_u
    obtain ⟨h2_int, h2_eq⟩ := hG.integral_div_sub_eq_zero_of_mem_openLowerHalfPlane hcont
      (star_mem_openLowerHalfPlane_iff.mpr hw_u)
    have hsub : ∫ t : ℝ, (G (t : ℂ) / ((t : ℂ) - w) -
        G (t : ℂ) / ((t : ℂ) - starRingEnd ℂ w)) = 2 * (Real.pi : ℂ) * I * G w := by
      rw [integral_sub h1_int h2_int, h1_eq, h2_eq, sub_zero]
    have hker : ∀ t : ℝ, G (t : ℂ) / ((t : ℂ) - w) - G (t : ℂ) / ((t : ℂ) - starRingEnd ℂ w) =
        (2 * (Real.pi : ℂ) * I) * (((y / (Real.pi * ((t - x) ^ 2 + y ^ 2)) : ℝ) : ℂ) *
          G (t : ℂ)) := fun t ↦ by
      have hden1 : (t : ℂ) - w ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp [w] at this; linarith
      have hden2 : (t : ℂ) - starRingEnd ℂ w ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp [w] at this; linarith
      have hprod : ((t : ℂ) - w) * ((t : ℂ) - starRingEnd ℂ w) =
          (((t - x) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
        have hws : starRingEnd ℂ w = (x : ℂ) - I * (y : ℂ) := by
          simp [w, sub_eq_add_neg]
        rw [hws]
        dsimp [w]
        push_cast
        ring_nf
        rw [I_sq]
        ring
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hdenR : (((t - x) ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by nlinarith [sq_nonneg (t - x), sq_pos_of_pos hy])
      rw [div_sub_div _ _ hden1 hden2, hprod]
      have hnum : G (t : ℂ) * ((t : ℂ) - starRingEnd ℂ w) - G (t : ℂ) * ((t : ℂ) - w) =
          G (t : ℂ) * (2 * I * (y : ℂ)) := by
        have hw_sub : w - starRingEnd ℂ w = 2 * I * (y : ℂ) := by
          apply Complex.ext
          · simp [w]
          · simp [w]; ring
        rw [← mul_sub, sub_sub_sub_cancel_left, hw_sub]
      rw [mul_comm ((t : ℂ) - w) (G (t : ℂ)), hnum]
      push_cast; field_simp [hpi, hdenR, I_ne_zero]
    simp_rw [hker, integral_const_mul] at hsub
    have hG_eq : G w = ∫ t : ℝ, ((y / (Real.pi * ((t - x) ^ 2 + y ^ 2)) : ℝ) : ℂ) * G (t : ℂ) :=
      mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hsub.symm
    let K : ℝ → ℝ := fun t ↦ y / (Real.pi * ((t - x) ^ 2 + y ^ 2))
    have hK_pos : ∀ t : ℝ, 0 ≤ K t := fun t ↦
      div_nonneg hy.le (by nlinarith [Real.pi_pos, sq_nonneg (t - x), sq_pos_of_pos hy])
    have hK_c : Continuous K := continuous_const.div (continuous_const.mul
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)) fun s ↦ by
        change Real.pi * ((s - x) ^ 2 + y ^ 2) ≠ 0
        nlinarith [Real.pi_pos, sq_nonneg (s - x), sq_pos_of_pos hy]
    have hcs := integral_mul_le_sqrt_mul_sqrt_uhp
      ((hK_c.sqrt).aestronglyMeasurable.mul hmem0.norm.aestronglyMeasurable)
      (hK_c.sqrt).aestronglyMeasurable
      ((integrable_poisson_mul_sq hy x hsq0).congr (ae_of_all _ fun t ↦ by
        simp only [Pi.mul_apply, mul_pow, Real.sq_sqrt (hK_pos t)]; rfl))
      ((integrable_poisson_kernel_uhp hy x).congr
        (ae_of_all _ fun t ↦ (Real.sq_sqrt (hK_pos t)).symm))
    have hnorm_G : ‖G w‖ ≤ ∫ t : ℝ, (Real.sqrt (K t) * ‖G (t : ℂ)‖) * Real.sqrt (K t) := by
      rw [hG_eq]
      refine (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_pos t)]
      calc K t * ‖G (t : ℂ)‖ = (Real.sqrt (K t) * Real.sqrt (K t)) * ‖G (t : ℂ)‖ := by
            rw [Real.mul_self_sqrt (hK_pos t)]
        _ = (Real.sqrt (K t) * ‖G (t : ℂ)‖) * Real.sqrt (K t) := by ring
    have hcs' : ‖G w‖ ≤ Real.sqrt (∫ t : ℝ, K t * ‖G (t : ℂ)‖ ^ 2) * Real.sqrt (∫ t : ℝ, K t) := by
      refine hnorm_G.trans (hcs.trans_eq ?_)
      congr 2
      · refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [Pi.mul_apply, mul_pow, Real.sq_sqrt (hK_pos t)]
      · refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [Real.sq_sqrt (hK_pos t)]
    rw [show ∫ t : ℝ, K t = 1 from integral_poisson_kernel_uhp hy x, Real.sqrt_one, mul_one] at hcs'
    have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hcs' 2
    rwa [Real.sq_sqrt (integral_nonneg fun t ↦ mul_nonneg (hK_pos t) (sq_nonneg _))] at hsq_le
  have hl_lhs : (∫⁻ x : ℝ, ENNReal.ofReal (‖G ((x : ℂ) + I * (y : ℂ))‖ ^ 2)) ≤
      ∫⁻ x : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal
        ((y / (Real.pi * ((t - x) ^ 2 + y ^ 2))) * ‖G (t : ℂ)‖ ^ 2) :=
    lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (hpt x)).trans_eq
      (ofReal_integral_eq_lintegral_ofReal (integrable_poisson_mul_sq hy x hsq0)
        (ae_of_all _ fun t ↦ mul_nonneg (div_nonneg hy.le (by
          nlinarith [Real.pi_pos, sq_nonneg (t - x), sq_pos_of_pos hy])) (sq_nonneg _)))
  have hmeas_F : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((y / (Real.pi * ((p.2 - p.1) ^ 2 + y ^ 2))) * ‖G (p.2 : ℂ)‖ ^ 2)) := by
    have hG_c := ((hcont.comp_continuous continuous_ofReal fun _ ↦ by simp).norm).pow 2
    exact ENNReal.continuous_ofReal.measurable.comp (((continuous_const.div (continuous_const.mul
      (((continuous_snd.sub continuous_fst).pow 2).add continuous_const)) fun p ↦ by
        change Real.pi * ((p.2 - p.1) ^ 2 + y ^ 2) ≠ 0
        nlinarith [Real.pi_pos, sq_nonneg (p.2 - p.1), sq_pos_of_pos hy]).mul
      (hG_c.comp continuous_snd)).measurable)
  rw [lintegral_lintegral_swap hmeas_F.aemeasurable] at hl_lhs
  have hrhs_swap : (∫⁻ t : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal
        ((y / (Real.pi * ((t - x) ^ 2 + y ^ 2))) * ‖G (t : ℂ)‖ ^ 2)) =
      ∫⁻ t : ℝ, ENNReal.ofReal (‖G (t : ℂ)‖ ^ 2) := by
    refine lintegral_congr fun t ↦ ?_
    have h1 : (∫⁻ x : ℝ, ENNReal.ofReal
        ((y / (Real.pi * ((t - x) ^ 2 + y ^ 2))) * ‖G (t : ℂ)‖ ^ 2)) =
        ENNReal.ofReal (∫ x : ℝ, (y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * ‖G (t : ℂ)‖ ^ 2) := by
      simp_rw [sub_sq_comm t]
      exact (ofReal_integral_eq_lintegral_ofReal ((integrable_poisson_kernel_uhp hy t).mul_const _)
        (ae_of_all _ fun x ↦ mul_nonneg (div_nonneg hy.le (by
          nlinarith [Real.pi_pos, sq_nonneg (x - t), sq_pos_of_pos hy])) (sq_nonneg _))).symm
    rw [h1, integral_mul_const, integral_poisson_kernel_uhp hy t, one_mul]
  rw [hrhs_swap, ← ofReal_integral_eq_lintegral_ofReal (hG.integrable_sq_horizontal hy)
    (ae_of_all _ fun _ ↦ sq_nonneg _), ← ofReal_integral_eq_lintegral_ofReal hsq0
    (ae_of_all _ fun _ ↦ sq_nonneg _)] at hl_lhs
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hl_lhs

end HardyTwoTheory

end PaperLib.Complex
