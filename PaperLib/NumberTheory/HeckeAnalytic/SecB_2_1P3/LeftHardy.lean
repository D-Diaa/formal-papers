module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Left-Half-Plane Hardy Spaces and Split `L^p` Tail Bounds

This module defines the open left half-plane `ℂ_{<a} = {s : ℂ | s.re < a}` and the associated
left-half-plane Hardy space `H^p(ℂ_{<a})`, evaluates the exact tail integral of `|y|^{-α}` over
`{y : ℝ | r ≤ |y|}` for `α > 1` and `r > 0`, and establishes the exact split `L^p(ℝ, dy)`
inequality for functions satisfying a uniform bound and a power-law vertical decay bound.

## Main declarations

- `Complex.openLeftHalfPlaneOf`, `Complex.openLeftHalfPlaneOf_def`,
  `Complex.mem_openLeftHalfPlaneOf_iff`, `Complex.isOpen_openLeftHalfPlaneOf`:
  the open left half-plane `{s : ℂ | s.re < a}` and its basic properties.
- `Complex.IsLeftHalfPlaneHardy`, `Complex.isLeftHalfPlaneHardy_def`,
  `Complex.isLeftHalfPlaneHardy_iff`, `Complex.IsLeftHalfPlaneHardy.differentiableOn`,
  `Complex.IsLeftHalfPlaneHardy.analyticOnNhd`, `Complex.IsLeftHalfPlaneHardy.memLp_vertical`,
  `Complex.IsLeftHalfPlaneHardy.exists_lpNorm_le`,
  `Complex.isLeftHalfPlaneHardy_iff_exists_integral_le`, `Complex.isLeftHalfPlaneHardy_zero`,
  `Complex.IsLeftHalfPlaneHardy.add`, `Complex.IsLeftHalfPlaneHardy.neg`,
  `Complex.IsLeftHalfPlaneHardy.sub`, `Complex.IsLeftHalfPlaneHardy.const_mul`,
  `Complex.IsLeftHalfPlaneHardy.mono_abscissa`:
  definition, integral characterization, and vector-space/monotonicity closure of `H^p(ℂ_{<a})`.
- `Complex.integrableOn_inv_abs_rpow_of_one_lt`, `Complex.integral_inv_abs_rpow_of_one_lt`,
  `Complex.integral_inv_abs_rpow_half_pos`:
  integrability and exact evaluation of `∫_{|y| ≥ r} |y|^{-α} dy` for `α > 1` and `r > 0`.
- `Complex.integrable_norm_rpow_of_le_and_inv_pow`,
  `Complex.integral_norm_rpow_le_of_le_and_inv_pow`, `Complex.memLp_of_le_and_inv_pow`,
  `Complex.lpNorm_le_of_le_and_inv_pow`, `Complex.eLpNorm_le_of_le_and_inv_pow`,
  `Complex.isLeftHalfPlaneHardy_of_uniform_bound_and_inv_pow`:
  exact split `L^p(ℝ, dy)` bounds on `(-1/2, 1/2)` and `{y | 1/2 ≤ |y|}` and the resulting
  uniform-bound + vertical-decay criterion for membership in `H^p(ℂ_{<a})`.
- `Complex.isLeftHalfPlaneHardy_inv_sub_sq`, `Complex.exists_isLeftHalfPlaneHardy_ne_zero`,
  `Complex.not_isLeftHalfPlaneHardy_const_one`:
  non-vacuity and sharpness witnesses showing `H^p(ℂ_{<a})` contains nonzero functions and
  excludes the constant function `1`.

## Source correspondence

Reusable Hardy-space and split `L^p` vertical-slice estimates supporting analytic Mellin and
Hecke-type transform bounds.
-/

public section

namespace Complex

open MeasureTheory Set

/-! ### Open left half-plane and left-half-plane Hardy space -/

/-- The open left half-plane `{s : ℂ | s.re < a}` of complex numbers with real part strictly
less than `a`. -/
def openLeftHalfPlaneOf (a : ℝ) : Set ℂ :=
  {s : ℂ | s.re < a}

/-- Unfolding identity for `openLeftHalfPlaneOf`. -/
lemma openLeftHalfPlaneOf_def (a : ℝ) : openLeftHalfPlaneOf a = {s : ℂ | s.re < a} := by
  rfl

@[simp, grind =]
lemma mem_openLeftHalfPlaneOf_iff {a : ℝ} {s : ℂ} : s ∈ openLeftHalfPlaneOf a ↔ s.re < a := by
  rfl

/-- The open left half-plane `openLeftHalfPlaneOf a` is open in `ℂ`. -/
theorem isOpen_openLeftHalfPlaneOf (a : ℝ) : IsOpen (openLeftHalfPlaneOf a) := by
  exact isOpen_lt continuous_re continuous_const

/-- Membership in the left-half-plane Hardy space `H^p(ℂ_{<a})`: `F` is holomorphic on the
open left half-plane `{s : ℂ | s.re < a}`, and the `L^p(ℝ)` seminorms of its vertical slices
`y ↦ F (σ + y * I)` are uniformly bounded by a finite constant over all `σ < a`. -/
def IsLeftHalfPlaneHardy (p a : ℝ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (openLeftHalfPlaneOf a) ∧
    ∃ M : NNReal, ∀ σ : ℝ, σ < a →
      MeasureTheory.eLpNorm (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I))
        (ENNReal.ofReal p) MeasureTheory.volume ≤ M

/-- Unfolding identity for `IsLeftHalfPlaneHardy`. -/
lemma isLeftHalfPlaneHardy_def (p a : ℝ) (F : ℂ → ℂ) :
    IsLeftHalfPlaneHardy p a F =
      (DifferentiableOn ℂ F (openLeftHalfPlaneOf a) ∧
        ∃ M : NNReal, ∀ σ : ℝ, σ < a →
          MeasureTheory.eLpNorm (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I))
            (ENNReal.ofReal p) MeasureTheory.volume ≤ M) := by
  rfl

@[simp, grind =]
lemma isLeftHalfPlaneHardy_iff {p a : ℝ} {F : ℂ → ℂ} :
    IsLeftHalfPlaneHardy p a F ↔
      DifferentiableOn ℂ F (openLeftHalfPlaneOf a) ∧
        ∃ M : NNReal, ∀ σ : ℝ, σ < a →
          MeasureTheory.eLpNorm (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I))
            (ENNReal.ofReal p) MeasureTheory.volume ≤ M := by
  rfl

/-- A function in `H^p(ℂ_{<a})` is complex differentiable on `openLeftHalfPlaneOf a`. -/
lemma IsLeftHalfPlaneHardy.differentiableOn {p a : ℝ} {F : ℂ → ℂ}
    (hF : IsLeftHalfPlaneHardy p a F) :
    DifferentiableOn ℂ F (openLeftHalfPlaneOf a) := by
  exact hF.1

/-- A function in `H^p(ℂ_{<a})` is complex analytic on `openLeftHalfPlaneOf a`. -/
theorem IsLeftHalfPlaneHardy.analyticOnNhd {p a : ℝ} {F : ℂ → ℂ}
    (hF : IsLeftHalfPlaneHardy p a F) :
    AnalyticOnNhd ℂ F (openLeftHalfPlaneOf a) := by
  exact hF.differentiableOn.analyticOnNhd (isOpen_openLeftHalfPlaneOf a)

private lemma continuous_vertical_of_differentiableOn {a σ : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (openLeftHalfPlaneOf a)) (hσ : σ < a) :
    Continuous (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I)) := by
  have hline : Continuous (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) := by
    fun_prop
  refine hF.continuousOn.comp_continuous hline fun y ↦ ?_
  simpa using hσ

private lemma aestronglyMeasurable_vertical_of_differentiableOn {a σ : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (openLeftHalfPlaneOf a)) (hσ : σ < a) :
    AEStronglyMeasurable (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I)) volume :=
  (continuous_vertical_of_differentiableOn hF hσ).aestronglyMeasurable

/-- Every vertical slice `y ↦ F (σ + y * I)` with `σ < a` of a function `F ∈ H^p(ℂ_{<a})`
belongs to `L^p(ℝ, volume)`. -/
theorem IsLeftHalfPlaneHardy.memLp_vertical {p a σ : ℝ} {F : ℂ → ℂ}
    (hF : IsLeftHalfPlaneHardy p a F) (hσ : σ < a) :
    MeasureTheory.MemLp (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I))
      (ENNReal.ofReal p) MeasureTheory.volume := by
  obtain ⟨_, M, hM⟩ := hF
  exact (hM σ hσ).trans_lt ENNReal.coe_lt_top

/-- Functions in `H^p(ℂ_{<a})` admit a nonnegative real uniform bound on the real-valued
`L^p(ℝ, volume)` norms of their vertical slices `y ↦ F (σ + y * I)` for `σ < a`. -/
theorem IsLeftHalfPlaneHardy.exists_lpNorm_le {p a : ℝ} {F : ℂ → ℂ}
    (hF : IsLeftHalfPlaneHardy p a F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, σ < a →
      MeasureTheory.lpNorm (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I))
        (ENNReal.ofReal p) MeasureTheory.volume ≤ C := by
  obtain ⟨_, M, hM⟩ := hF
  refine ⟨(M : ℝ), M.coe_nonneg, fun σ hσ ↦ ?_⟩
  rw [← MeasureTheory.toReal_eLpNorm]
  simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hM σ hσ)

/-- Integral characterization of `H^p(ℂ_{<a})` for `p > 0`: membership in `H^p(ℂ_{<a})` is
equivalent to holomorphy on `openLeftHalfPlaneOf a` together with integrability of
`y ↦ ‖F (σ + y * I)‖ ^ p` and a uniform bound on `(∫ y, ‖F (σ + y * I)‖ ^ p) ^ (1 / p)`
over all `σ < a`. -/
theorem isLeftHalfPlaneHardy_iff_exists_integral_le {p a : ℝ} {F : ℂ → ℂ} (hp : 0 < p) :
    IsLeftHalfPlaneHardy p a F ↔
      DifferentiableOn ℂ F (openLeftHalfPlaneOf a) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, σ < a →
          MeasureTheory.Integrable (fun y : ℝ ↦ ‖F ((σ : ℂ) + (y : ℂ) * I)‖ ^ p)
            MeasureTheory.volume ∧
          (∫ y : ℝ, ‖F ((σ : ℂ) + (y : ℂ) * I)‖ ^ p) ^ (1 / p) ≤ C := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hqtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqreal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  constructor
  · intro hF
    refine ⟨hF.differentiableOn, ?_⟩
    obtain ⟨C, hC, hlp⟩ := hF.exists_lpNorm_le
    refine ⟨C, hC, fun σ hσ ↦ ?_⟩
    have hmem := hF.memLp_vertical hσ
    have hint : Integrable (fun y : ℝ ↦ ‖F ((σ : ℂ) + (y : ℂ) * I)‖ ^ p) volume := by
      simpa [hqreal] using hmem.integrable_norm_rpow hq0 hqtop
    have hle : (∫ y : ℝ, ‖F ((σ : ℂ) + (y : ℂ) * I)‖ ^ p) ^ (1 / p) ≤ C := by
      have hlp_eq := MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop
        hmem.aestronglyMeasurable
      rw [hqreal, ← one_div] at hlp_eq
      rw [← hlp_eq]
      exact hlp σ hσ
    exact ⟨hint, hle⟩
  · rintro ⟨hdiff, C, hC, hbd⟩
    refine ⟨hdiff, ⟨C, hC⟩, fun σ hσ ↦ ?_⟩
    obtain ⟨hint, hle⟩ := hbd σ hσ
    have hmeas := aestronglyMeasurable_vertical_of_differentiableOn hdiff hσ
    have hmem : MemLp (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume := by
      rw [← MeasureTheory.integrable_norm_rpow_iff hmeas hq0 hqtop, hqreal]
      exact hint
    have hlp_eq := MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop hmeas
    rw [hqreal, ← one_div] at hlp_eq
    rw [← MeasureTheory.ofReal_lpNorm hmem, hlp_eq]
    have hle' :
        ENNReal.ofReal ((∫ y : ℝ, ‖F ((σ : ℂ) + (y : ℂ) * I)‖ ^ p) ^ (1 / p)) ≤
          ENNReal.ofReal C :=
      ENNReal.ofReal_le_ofReal hle
    rwa [ENNReal.ofReal_eq_coe_nnreal hC] at hle'

/-- The zero function belongs to `H^p(ℂ_{<a})` for every `p` and `a`. -/
theorem isLeftHalfPlaneHardy_zero (p a : ℝ) :
    IsLeftHalfPlaneHardy p a (fun _ : ℂ ↦ (0 : ℂ)) := by
  refine ⟨differentiableOn_const (0 : ℂ), 0, fun _ _ ↦ ?_⟩
  simp

/-- For `p ≥ 1`, `H^p(ℂ_{<a})` is closed under pointwise addition. -/
theorem IsLeftHalfPlaneHardy.add {p a : ℝ} {F G : ℂ → ℂ} (hp : 1 ≤ p)
    (hF : IsLeftHalfPlaneHardy p a F) (hG : IsLeftHalfPlaneHardy p a G) :
    IsLeftHalfPlaneHardy p a (fun s : ℂ ↦ F s + G s) := by
  obtain ⟨hFdiff, MF, hMF⟩ := hF
  obtain ⟨hGdiff, MG, hMG⟩ := hG
  refine ⟨hFdiff.add hGdiff, MF + MG, fun σ hσ ↦ ?_⟩
  have h1 : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  calc
    eLpNorm (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I) + G ((σ : ℂ) + (y : ℂ) * I))
        (ENNReal.ofReal p) volume
      ≤ eLpNorm (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume +
        eLpNorm (fun y : ℝ ↦ G ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume :=
      eLpNorm_add_le h1
    _ ≤ (MF : ENNReal) + (MG : ENNReal) := add_le_add (hMF σ hσ) (hMG σ hσ)
    _ = ((MF + MG : NNReal) : ENNReal) := by simp

/-- `H^p(ℂ_{<a})` is closed under pointwise negation. -/
theorem IsLeftHalfPlaneHardy.neg {p a : ℝ} {F : ℂ → ℂ} (hF : IsLeftHalfPlaneHardy p a F) :
    IsLeftHalfPlaneHardy p a (fun s : ℂ ↦ -F s) := by
  obtain ⟨hdiff, M, hM⟩ := hF
  refine ⟨hdiff.neg, M, fun σ hσ ↦ ?_⟩
  have hneg :
      eLpNorm (fun y : ℝ ↦ -F ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume =
        eLpNorm (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume :=
    eLpNorm_neg (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume
  rw [hneg]
  exact hM σ hσ

/-- For `p ≥ 1`, `H^p(ℂ_{<a})` is closed under pointwise subtraction. -/
theorem IsLeftHalfPlaneHardy.sub {p a : ℝ} {F G : ℂ → ℂ} (hp : 1 ≤ p)
    (hF : IsLeftHalfPlaneHardy p a F) (hG : IsLeftHalfPlaneHardy p a G) :
    IsLeftHalfPlaneHardy p a (fun s : ℂ ↦ F s - G s) := by
  simpa only [sub_eq_add_neg] using hF.add hp hG.neg

/-- `H^p(ℂ_{<a})` is closed under left scalar multiplication by complex constants. -/
theorem IsLeftHalfPlaneHardy.const_mul {p a : ℝ} {F : ℂ → ℂ} (c : ℂ)
    (hF : IsLeftHalfPlaneHardy p a F) :
    IsLeftHalfPlaneHardy p a (fun s : ℂ ↦ c * F s) := by
  obtain ⟨hdiff, M, hM⟩ := hF
  refine ⟨hdiff.const_mul c, ‖c‖₊ * M, fun σ hσ ↦ ?_⟩
  have hsmul :
      eLpNorm (fun y : ℝ ↦ c * F ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume =
        ‖c‖ₑ * eLpNorm (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume := by
    simpa [Pi.smul_def, smul_eq_mul] using
      eLpNorm_const_smul c (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume
  rw [hsmul, ENNReal.coe_mul, eNorm_eq_nnNorm]
  exact mul_le_mul_right (hM σ hσ) (‖c‖₊ : ENNReal)

/-- Decreasing the abscissa preserves membership in `H^p`: if `b ≤ a`, then
`H^p(ℂ_{<a}) ⊆ H^p(ℂ_{<b})`. -/
theorem IsLeftHalfPlaneHardy.mono_abscissa {p a b : ℝ} {F : ℂ → ℂ} (hba : b ≤ a)
    (hF : IsLeftHalfPlaneHardy p a F) :
    IsLeftHalfPlaneHardy p b F := by
  obtain ⟨hdiff, M, hM⟩ := hF
  refine ⟨hdiff.mono fun s hs ↦ hs.trans_le hba, M, fun σ hσ ↦ hM σ (hσ.trans_le hba)⟩

/-! ### Exact tail power integral on `{y : ℝ | r ≤ |y|}` -/

private lemma tail_abs_set_eq_union {r : ℝ} :
    {y : ℝ | r ≤ |y|} = Iic (-r) ∪ Ici r := by
  ext y
  simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl h

private lemma integrableOn_inv_abs_rpow_Ioi {α r : ℝ} (hα : 1 < α) (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ (|y| ^ α)⁻¹) (Ioi r) volume := by
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) hr).congr_fun ?_ measurableSet_Ioi
  intro y hy
  dsimp only
  have hypos : 0 < y := hr.trans hy
  rw [abs_of_pos hypos, Real.rpow_neg hypos.le]

private lemma integrableOn_inv_abs_rpow_Ici {α r : ℝ} (hα : 1 < α) (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ (|y| ^ α)⁻¹) (Ici r) volume :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_inv_abs_rpow_Ioi hα hr)

private lemma integrableOn_inv_abs_rpow_Iic {α r : ℝ} (hα : 1 < α) (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ (|y| ^ α)⁻¹) (Iic (-r)) volume := by
  have hIci := integrableOn_inv_abs_rpow_Ici hα hr
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  have hm : MeasurableEmbedding (fun y : ℝ ↦ -y) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  rw [hm.integrableOn_map_iff]
  simpa [Function.comp_def, abs_neg, neg_preimage, neg_Iic] using hIci

/-- For `α > 1` and `r > 0`, the function `y ↦ (|y| ^ α)⁻¹` is integrable on
`{y : ℝ | r ≤ |y|}`. -/
theorem integrableOn_inv_abs_rpow_of_one_lt {α r : ℝ} (hα : 1 < α) (hr : 0 < r) :
    MeasureTheory.IntegrableOn (fun y : ℝ ↦ (|y| ^ α)⁻¹) {y : ℝ | r ≤ |y|}
      MeasureTheory.volume := by
  rw [tail_abs_set_eq_union]
  exact (integrableOn_inv_abs_rpow_Iic hα hr).union (integrableOn_inv_abs_rpow_Ici hα hr)

/-- Exact evaluation of the two-sided tail integral of `|y|^{-α}` for `α > 1` and `r > 0`:
`∫ y in {y | r ≤ |y|}, (|y| ^ α)⁻¹ = 2 * r ^ (1 - α) / (α - 1)`. -/
theorem integral_inv_abs_rpow_of_one_lt {α r : ℝ} (hα : 1 < α) (hr : 0 < r) :
    (∫ y : ℝ in {y : ℝ | r ≤ |y|}, (|y| ^ α)⁻¹) = 2 * r ^ (1 - α) / (α - 1) := by
  have hpos : (∫ y : ℝ in Ioi r, (|y| ^ α)⁻¹) = r ^ (1 - α) / (α - 1) := by
    have hcongr :
        (∫ y : ℝ in Ioi r, (|y| ^ α)⁻¹) = ∫ y : ℝ in Ioi r, y ^ (-α) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hypos : 0 < y := hr.trans hy
      rw [abs_of_pos hypos, Real.rpow_neg hypos.le]
    rw [hcongr, integral_Ioi_rpow_of_lt (by linarith : -α < -1) hr]
    have h1 : -α + 1 = 1 - α := by ring
    have h2 : -(α - 1) = 1 - α := by ring
    rw [h1, ← h2, neg_div_neg_eq]
  have hIci : (∫ y : ℝ in Ici r, (|y| ^ α)⁻¹) = r ^ (1 - α) / (α - 1) := by
    rw [integral_Ici_eq_integral_Ioi, hpos]
  have hIic : (∫ y : ℝ in Iic (-r), (|y| ^ α)⁻¹) = r ^ (1 - α) / (α - 1) := by
    have hneg := integral_comp_neg_Iic (-r) (fun y : ℝ ↦ (|y| ^ α)⁻¹)
    simpa [abs_neg, hpos] using hneg
  have hdisj : Disjoint (Iic (-r)) (Ici r) := by
    rw [disjoint_left]
    intro y hy1 hy2
    linarith [mem_Iic.mp hy1, mem_Ici.mp hy2]
  rw [tail_abs_set_eq_union,
    setIntegral_union hdisj measurableSet_Ici (integrableOn_inv_abs_rpow_Iic hα hr)
      (integrableOn_inv_abs_rpow_Ici hα hr),
    hIic, hIci]
  ring

/-- Explicit evaluation of the tail integral at cutoff `r = 1 / 2`: for `α > 1`,
`∫ y in {y | 1 / 2 ≤ |y|}, (|y| ^ α)⁻¹ = 2 ^ α / (α - 1)`. -/
theorem integral_inv_abs_rpow_half_pos {α : ℝ} (hα : 1 < α) :
    (∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|}, (|y| ^ α)⁻¹) = 2 ^ α / (α - 1) := by
  rw [integral_inv_abs_rpow_of_one_lt hα (by norm_num : (0 : ℝ) < 1 / 2)]
  have hpow : (2 : ℝ) * (1 / 2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ α := by
    calc
      (2 : ℝ) * (1 / 2 : ℝ) ^ (1 - α)
        = (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ)⁻¹) ^ (1 - α) := by
          rw [Real.rpow_one, one_div]
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 - α)) := by
          rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ ((1 : ℝ) + -(1 - α)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ α := by
          congr 1
          ring
  rw [hpow]

/-! ### Exact split `L^p(ℝ, dy)` inequality and Hardy-space criterion -/

private lemma abs_lt_half_eq_Ioo :
    {y : ℝ | |y| < (1 / 2 : ℝ)} = Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
  ext y
  simp [abs_lt]

private lemma aestronglyMeasurable_norm_rpow {g : ℝ → ℂ} {p : ℝ} {μ : Measure ℝ}
    (hg_meas : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun y : ℝ ↦ ‖g y‖ ^ p) μ :=
  (hg_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable

private lemma integrableOn_norm_rpow_center {g : ℝ → ℂ} {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ M) :
    IntegrableOn (fun y : ℝ ↦ ‖g y‖ ^ p) {y : ℝ | |y| < (1 / 2 : ℝ)} volume := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ M ^ p) {y : ℝ | |y| < (1 / 2 : ℝ)} volume := by
    rw [abs_lt_half_eq_Ioo]
    exact integrableOn_const (by simp)
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ ‖g y‖ ^ p)
      (volume.restrict {y : ℝ | |y| < (1 / 2 : ℝ)}) :=
    aestronglyMeasurable_norm_rpow hg_meas.restrict
  refine Integrable.mono hconst hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
    Real.norm_of_nonneg (Real.rpow_nonneg hM p)]
  exact Real.rpow_le_rpow (norm_nonneg _) (hg_bd y) hp.le

private lemma norm_rpow_le_const_mul_inv_abs_rpow {g : ℝ → ℂ} {p C : ℝ} {N : ℕ}
    (hp : 0 < p) (hC : 0 ≤ C) (hg_decay : ∀ y : ℝ, y ≠ 0 → ‖g y‖ ≤ C / |y| ^ N)
    {y : ℝ} (hy : (1 / 2 : ℝ) ≤ |y|) :
    ‖g y‖ ^ p ≤ C ^ p * (|y| ^ (p * (N : ℝ)))⁻¹ := by
  have hyabs : 0 < |y| := lt_of_lt_of_le (by norm_num) hy
  have hy0 : y ≠ 0 := abs_pos.mp hyabs
  calc
    ‖g y‖ ^ p ≤ (C / |y| ^ N) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (hg_decay y hy0) hp.le
    _ = C ^ p / (|y| ^ N) ^ p :=
      Real.div_rpow hC (by positivity) p
    _ = C ^ p * (|y| ^ (p * (N : ℝ)))⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast |y| N, ← Real.rpow_mul hyabs.le, mul_comm (N : ℝ) p]

private lemma integrableOn_norm_rpow_tail {g : ℝ → ℂ} {p C : ℝ} {N : ℕ}
    (hp : 0 < p) (hpN : 1 < p * (N : ℝ)) (hC : 0 ≤ C)
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_decay : ∀ y : ℝ, y ≠ 0 → ‖g y‖ ≤ C / |y| ^ N) :
    IntegrableOn (fun y : ℝ ↦ ‖g y‖ ^ p) {y : ℝ | (1 / 2 : ℝ) ≤ |y|} volume := by
  have hdom : IntegrableOn (fun y : ℝ ↦ C ^ p * (|y| ^ (p * (N : ℝ)))⁻¹)
      {y : ℝ | (1 / 2 : ℝ) ≤ |y|} volume :=
    (integrableOn_inv_abs_rpow_of_one_lt hpN (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (C ^ p)
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ ‖g y‖ ^ p)
      (volume.restrict {y : ℝ | (1 / 2 : ℝ) ≤ |y|}) :=
    aestronglyMeasurable_norm_rpow hg_meas.restrict
  have hs_meas : MeasurableSet {y : ℝ | (1 / 2 : ℝ) ≤ |y|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hs_meas] with y hy
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  exact norm_rpow_le_const_mul_inv_abs_rpow hp hC hg_decay hy

/-- A measurable function `g : ℝ → ℂ` satisfying a uniform bound `‖g y‖ ≤ M` and a power-law
decay bound `‖g y‖ ≤ C / |y| ^ N` with `p > 0` and `p * N > 1` has `‖g ·‖ ^ p` integrable
on `ℝ`. -/
theorem integrable_norm_rpow_of_le_and_inv_pow {g : ℝ → ℂ} {p M C : ℝ} {N : ℕ}
    (hp : 0 < p) (hpN : 1 < p * (N : ℝ)) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ M) (hg_decay : ∀ y : ℝ, y ≠ 0 → ‖g y‖ ≤ C / |y| ^ N) :
    MeasureTheory.Integrable (fun y : ℝ ↦ ‖g y‖ ^ p) MeasureTheory.volume := by
  have huniv : ({y : ℝ | |y| < (1 / 2 : ℝ)} ∪ {y : ℝ | (1 / 2 : ℝ) ≤ |y|}) = univ := by
    ext y
    simpa using lt_or_ge |y| (1 / 2 : ℝ)
  rw [← integrableOn_univ, ← huniv]
  exact (integrableOn_norm_rpow_center hp hM hg_meas hg_bd).union
    (integrableOn_norm_rpow_tail hp hpN hC hg_meas hg_decay)

/-- Exact split integral inequality on `ℝ = (-1/2, 1/2) ∪ {|y| ≥ 1/2}`: for `g : ℝ → ℂ`
with `‖g y‖ ≤ M` everywhere and `‖g y‖ ≤ C / |y| ^ N` for `y ≠ 0` (`p > 0`, `p * N > 1`),
`∫ y, ‖g y‖ ^ p ≤ M ^ p + C ^ p * ∫_{|y| ≥ 1/2} (|y| ^ (p * N))⁻¹`. -/
theorem integral_norm_rpow_le_of_le_and_inv_pow {g : ℝ → ℂ} {p M C : ℝ} {N : ℕ}
    (hp : 0 < p) (hpN : 1 < p * (N : ℝ)) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ M) (hg_decay : ∀ y : ℝ, y ≠ 0 → ‖g y‖ ≤ C / |y| ^ N) :
    (∫ y : ℝ, ‖g y‖ ^ p) ≤
      M ^ p + C ^ p * ∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|}, (|y| ^ (p * (N : ℝ)))⁻¹ := by
  set s₁ : Set ℝ := {y : ℝ | |y| < (1 / 2 : ℝ)}
  set s₂ : Set ℝ := {y : ℝ | (1 / 2 : ℝ) ≤ |y|}
  have huniv : s₁ ∪ s₂ = univ := by
    ext y
    simpa [s₁, s₂] using lt_or_ge |y| (1 / 2 : ℝ)
  have hdisj : Disjoint s₁ s₂ := by
    rw [disjoint_left]
    intro y hy1 hy2
    simp only [s₁, s₂, mem_ofPred_eq] at hy1 hy2
    exact not_le_of_gt hy1 hy2
  have hs₁_meas : MeasurableSet s₁ := by
    rw [show s₁ = Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) from abs_lt_half_eq_Ioo]
    exact measurableSet_Ioo
  have hs₂_meas : MeasurableSet s₂ :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hint₁ : IntegrableOn (fun y : ℝ ↦ ‖g y‖ ^ p) s₁ volume :=
    integrableOn_norm_rpow_center hp hM hg_meas hg_bd
  have hint₂ : IntegrableOn (fun y : ℝ ↦ ‖g y‖ ^ p) s₂ volume :=
    integrableOn_norm_rpow_tail hp hpN hC hg_meas hg_decay
  have hsplit : (∫ y : ℝ, ‖g y‖ ^ p) =
      (∫ y : ℝ in s₁, ‖g y‖ ^ p) + ∫ y : ℝ in s₂, ‖g y‖ ^ p := by
    rw [← setIntegral_univ, ← huniv, setIntegral_union hdisj hs₂_meas hint₁ hint₂]
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ M ^ p) s₁ volume := by
    rw [show s₁ = Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) from abs_lt_half_eq_Ioo]
    exact integrableOn_const (by simp)
  have hbound₁ : (∫ y : ℝ in s₁, ‖g y‖ ^ p) ≤ M ^ p := by
    calc
      (∫ y : ℝ in s₁, ‖g y‖ ^ p) ≤ ∫ _ : ℝ in s₁, M ^ p :=
        setIntegral_mono_on hint₁ hconst_int hs₁_meas fun y _ ↦
          Real.rpow_le_rpow (norm_nonneg _) (hg_bd y) hp.le
      _ = volume.real s₁ * M ^ p := by
        simp
      _ = M ^ p := by
        have hvol : volume.real s₁ = 1 := by
          rw [show s₁ = Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) from abs_lt_half_eq_Ioo,
            Measure.real_def, Real.volume_Ioo]
          norm_num
        rw [hvol, one_mul]
  have htail_dom : IntegrableOn (fun y : ℝ ↦ C ^ p * (|y| ^ (p * (N : ℝ)))⁻¹) s₂ volume :=
    (integrableOn_inv_abs_rpow_of_one_lt hpN (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (C ^ p)
  have hbound₂ : (∫ y : ℝ in s₂, ‖g y‖ ^ p) ≤
      C ^ p * ∫ y : ℝ in s₂, (|y| ^ (p * (N : ℝ)))⁻¹ := by
    calc
      (∫ y : ℝ in s₂, ‖g y‖ ^ p) ≤
          ∫ y : ℝ in s₂, C ^ p * (|y| ^ (p * (N : ℝ)))⁻¹ :=
        setIntegral_mono_on hint₂ htail_dom hs₂_meas fun y hy ↦
          norm_rpow_le_const_mul_inv_abs_rpow hp hC hg_decay hy
      _ = C ^ p * ∫ y : ℝ in s₂, (|y| ^ (p * (N : ℝ)))⁻¹ :=
        integral_const_mul _ _
  rw [hsplit]
  exact add_le_add hbound₁ hbound₂

/-- Membership in `L^p(ℝ, volume)` for a measurable function satisfying a uniform bound and a
power-law decay bound with `p > 0` and `p * N > 1`. -/
theorem memLp_of_le_and_inv_pow {g : ℝ → ℂ} {p M C : ℝ} {N : ℕ}
    (hp : 0 < p) (hpN : 1 < p * (N : ℝ)) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ M) (hg_decay : ∀ y : ℝ, y ≠ 0 → ‖g y‖ ≤ C / |y| ^ N) :
    MeasureTheory.MemLp g (ENNReal.ofReal p) MeasureTheory.volume := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hqtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← MeasureTheory.integrable_norm_rpow_iff hg_meas hq0 hqtop, ENNReal.toReal_ofReal hp.le]
  exact integrable_norm_rpow_of_le_and_inv_pow hp hpN hM hC hg_meas hg_bd hg_decay

/-- Exact split `L^p(ℝ, volume)` norm bound for a measurable function `g : ℝ → ℂ` satisfying
`‖g y‖ ≤ M` everywhere and `‖g y‖ ≤ C / |y| ^ N` for `y ≠ 0` (`p > 0`, `p * N > 1`). -/
theorem lpNorm_le_of_le_and_inv_pow {g : ℝ → ℂ} {p M C : ℝ} {N : ℕ}
    (hp : 0 < p) (hpN : 1 < p * (N : ℝ)) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ M) (hg_decay : ∀ y : ℝ, y ≠ 0 → ‖g y‖ ≤ C / |y| ^ N) :
    MeasureTheory.lpNorm g (ENNReal.ofReal p) MeasureTheory.volume ≤
      (M ^ p + C ^ p * ∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|},
        (|y| ^ (p * (N : ℝ)))⁻¹) ^ (1 / p) := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hqtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop hg_meas,
    ENNReal.toReal_ofReal hp.le, ← one_div]
  refine Real.rpow_le_rpow ?_ (integral_norm_rpow_le_of_le_and_inv_pow hp hpN hM hC hg_meas
    hg_bd hg_decay) (by positivity)
  exact integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- Exact split extended `L^p(ℝ, volume)` seminorm bound for a measurable function `g : ℝ → ℂ`
satisfying `‖g y‖ ≤ M` everywhere and `‖g y‖ ≤ C / |y| ^ N` for `y ≠ 0` (`p > 0`, `p * N > 1`). -/
theorem eLpNorm_le_of_le_and_inv_pow {g : ℝ → ℂ} {p M C : ℝ} {N : ℕ}
    (hp : 0 < p) (hpN : 1 < p * (N : ℝ)) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ M) (hg_decay : ∀ y : ℝ, y ≠ 0 → ‖g y‖ ≤ C / |y| ^ N) :
    MeasureTheory.eLpNorm g (ENNReal.ofReal p) MeasureTheory.volume ≤
      ENNReal.ofReal ((M ^ p + C ^ p * ∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|},
        (|y| ^ (p * (N : ℝ)))⁻¹) ^ (1 / p)) := by
  rw [← MeasureTheory.ofReal_lpNorm
    (memLp_of_le_and_inv_pow hp hpN hM hC hg_meas hg_bd hg_decay)]
  exact ENNReal.ofReal_le_ofReal
    (lpNorm_le_of_le_and_inv_pow hp hpN hM hC hg_meas hg_bd hg_decay)

/-- Uniform-bound and power-law vertical-decay criterion for membership in `H^p(ℂ_{<a})`:
if `F` is holomorphic on `openLeftHalfPlaneOf a`, `1 ≤ p`, `1 < N`, and every vertical slice
`y ↦ F (σ + y * I)` (`σ < a`) satisfies `‖F (σ + y * I)‖ ≤ M` and
`‖F (σ + y * I)‖ ≤ C / |y| ^ N` (`y ≠ 0`), then `F ∈ H^p(ℂ_{<a})`. -/
theorem isLeftHalfPlaneHardy_of_uniform_bound_and_inv_pow {p a M C : ℝ} {N : ℕ} {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F (openLeftHalfPlaneOf a))
    (hp : 1 ≤ p) (hN : 1 < N) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hbd : ∀ σ : ℝ, σ < a → ∀ y : ℝ, ‖F ((σ : ℂ) + (y : ℂ) * I)‖ ≤ M)
    (hdecay : ∀ σ : ℝ, σ < a → ∀ y : ℝ, y ≠ 0 → ‖F ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C / |y| ^ N) :
    IsLeftHalfPlaneHardy p a F := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hN_real : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpN : 1 < p * (N : ℝ) := by nlinarith
  set B : ℝ :=
    (M ^ p + C ^ p * ∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|}, (|y| ^ (p * (N : ℝ)))⁻¹) ^ (1 / p)
  have hB_nonneg : 0 ≤ B := by
    refine Real.rpow_nonneg ?_ (1 / p)
    have htail_nonneg :
        0 ≤ ∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|}, (|y| ^ (p * (N : ℝ)))⁻¹ :=
      setIntegral_nonneg (isClosed_le continuous_const continuous_abs).measurableSet fun y _ ↦
        inv_nonneg.mpr (Real.rpow_nonneg (abs_nonneg y) _)
    exact add_nonneg (Real.rpow_nonneg hM p) (mul_nonneg (Real.rpow_nonneg hC p) htail_nonneg)
  refine ⟨hdiff, ⟨B, hB_nonneg⟩, fun σ hσ ↦ ?_⟩
  have hmeas := aestronglyMeasurable_vertical_of_differentiableOn hdiff hσ
  have hle := eLpNorm_le_of_le_and_inv_pow hp_pos hpN hM hC hmeas (hbd σ hσ) (hdecay σ hσ)
  rwa [ENNReal.ofReal_eq_coe_nnreal hB_nonneg] at hle

/-! ### Non-vacuity and sharpness witnesses -/

/-- Concrete nonzero witness in `H^p(ℂ_{<a})`: for every `p ≥ 1` and `a : ℝ`, the rational
function `s ↦ ((s - (a + 1)) ^ 2)⁻¹` belongs to `H^p(ℂ_{<a})`. -/
theorem isLeftHalfPlaneHardy_inv_sub_sq {p : ℝ} (hp : 1 ≤ p) (a : ℝ) :
    IsLeftHalfPlaneHardy p a (fun s : ℂ ↦ ((s - ((a + 1 : ℝ) : ℂ)) ^ 2)⁻¹) := by
  have hne : ∀ s ∈ openLeftHalfPlaneOf a, s - ((a + 1 : ℝ) : ℂ) ≠ 0 := by
    intro s hs hzero
    have hre := congrArg Complex.re hzero
    simp only [sub_re, ofReal_re, zero_re] at hre
    linarith [mem_openLeftHalfPlaneOf_iff.mp hs]
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ ((s - ((a + 1 : ℝ) : ℂ)) ^ 2)⁻¹)
      (openLeftHalfPlaneOf a) := by
    refine (((differentiableOn_id.sub (differentiableOn_const _)).pow 2).inv fun s hs ↦ ?_)
    exact pow_ne_zero 2 (hne s hs)
  refine isLeftHalfPlaneHardy_of_uniform_bound_and_inv_pow hdiff hp (N := 2) (M := 1) (C := 1)
    (by decide) zero_le_one zero_le_one ?_ ?_
  · intro σ hσ y
    have hre : 1 ≤ ‖((σ : ℂ) + (y : ℂ) * I) - ((a + 1 : ℝ) : ℂ)‖ := by
      have h1 : 1 ≤ |(((σ : ℂ) + (y : ℂ) * I) - ((a + 1 : ℝ) : ℂ)).re| := by
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        rw [abs_of_neg (by linarith)]
        linarith
      exact h1.trans (abs_re_le_norm _)
    have hsq : 1 ≤ ‖((σ : ℂ) + (y : ℂ) * I) - ((a + 1 : ℝ) : ℂ)‖ ^ 2 := by nlinarith
    rw [norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ hsq
  · intro σ hσ y hy
    have him : |y| ≤ ‖((σ : ℂ) + (y : ℂ) * I) - ((a + 1 : ℝ) : ℂ)‖ := by
      have h1 : |y| = |(((σ : ℂ) + (y : ℂ) * I) - ((a + 1 : ℝ) : ℂ)).im| := by
        simp
      rw [h1]
      exact abs_im_le_norm _
    have hypos : 0 < |y| ^ 2 := sq_pos_of_pos (abs_pos.mpr hy)
    have hsq : |y| ^ 2 ≤ ‖((σ : ℂ) + (y : ℂ) * I) - ((a + 1 : ℝ) : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg y) him 2
    rw [norm_inv, norm_pow, one_div]
    exact inv_anti₀ hypos hsq

/-- For every `p ≥ 1` and `a : ℝ`, `H^p(ℂ_{<a})` contains a function whose value at
`(a - 1 : ℂ)` is nonzero. -/
theorem exists_isLeftHalfPlaneHardy_ne_zero {p : ℝ} (hp : 1 ≤ p) (a : ℝ) :
    ∃ F : ℂ → ℂ, IsLeftHalfPlaneHardy p a F ∧ F ((a - 1 : ℝ) : ℂ) ≠ 0 := by
  refine ⟨fun s : ℂ ↦ ((s - ((a + 1 : ℝ) : ℂ)) ^ 2)⁻¹, isLeftHalfPlaneHardy_inv_sub_sq hp a, ?_⟩
  have hsub : (((a - 1 : ℝ) : ℂ) - ((a + 1 : ℝ) : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [sub_re, ofReal_re, zero_re] at hre
    linarith
  exact inv_ne_zero (pow_ne_zero 2 hsub)

/-- Sharpness witness: for every `p ≥ 1` and `a : ℝ`, the constant function `1` does not belong
to `H^p(ℂ_{<a})`. -/
theorem not_isLeftHalfPlaneHardy_const_one {p : ℝ} (hp : 1 ≤ p) (a : ℝ) :
    ¬ IsLeftHalfPlaneHardy p a (fun _ : ℂ ↦ (1 : ℂ)) := by
  intro h
  have hmem := h.memLp_vertical (σ := a - 1) (by linarith)
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hqtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlt : eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) (ENNReal.ofReal p) volume < ⊤ := hmem.eLpNorm_lt_top
  rw [eLpNorm_const_lt_top_iff hq0 hqtop] at hlt
  rcases hlt with h1 | hvol
  · exact one_ne_zero h1
  · simp at hvol

end Complex
