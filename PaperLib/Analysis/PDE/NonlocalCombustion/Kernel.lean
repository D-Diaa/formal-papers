module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Nonlocal Jump Kernels, Moment Estimates, and Ignition Nonlinearities

Foundational kernel, tail/moment integrability, and reaction-nonlinearity predicates on `ℝ` for
nonlocal combustion and reaction-diffusion equations:

1. **Nonlocal jump kernels (`IsNonlocalJumpKernel`)**: symmetric nonnegative Lebesgue-measurable
   kernels `J : ℝ → ℝ` of fractional order `s ∈ [0, 1 / 2]` with quadratic near-origin moment
   bound `∫_{-1}^1 J(z) z² dz ≤ 2 J₁`, upper tail decay `J(z) ≤ J₀ / |z|^(1 + 2s)` on `|z| ≥ 1`,
   and non-degenerate lower tail bound `J₀⁻¹ / |z|^(1 + 2s) ≤ J(z)` on `|z| ≥ R₀`.
2. **Tail and moment integrability estimates**: exact power-law tail integrals on `(a, ∞)` and
   `(-∞, -a]`, one-sided and two-sided tail `L¹` bounds and lower bounds for
   `IsNonlocalJumpKernel`, truncated second-moment bounds on `[-B, B]`, truncated first-moment
   bounds on `(1, B]`, and the subcritical `s < 1 / 2` bound on `∫_1^B z^(-2s) dz`.
3. **Concrete non-degenerate kernel witnesses**: the singular fractional kernel
   `fractionalJumpKernel` (`|z|^(-(1 + 2s))` away from `0`) and the smooth heavy-tail
   convolution kernel `heavyTailConvKernel` (`(1 + |z|)^(-(1 + 2s))`), together with global
   `L¹(ℝ)` integrability of `heavyTailConvKernel` for `s > 0`.
4. **Ignition nonlinearities (`IsIgnitionNonlinearity`)**: reaction terms `f : ℝ → ℝ` with ignition
   threshold `θ ∈ (0, 1)`, vanishing on `(-∞, θ]` and at `1`, strict positivity on `(θ, 1)`,
   positive uniform lower bounds on compact subintervals `[a, b] ⊂ (θ, 1)`, and the standard
   piecewise-quadratic witness `stdIgnitionNonlinearity`.

## Main declarations

* `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel`,
  `PaperLib.NonlocalCombustion.isNonlocalJumpKernel_def`,
  `PaperLib.NonlocalCombustion.isNonlocalJumpKernel_iff`,
  `PaperLib.NonlocalCombustion.set_abs_le_one_eq_Icc`: jump kernel predicate, unfolding API, and
  projections.
* `PaperLib.NonlocalCombustion.integrableOn_inv_rpow_Ioi`,
  `PaperLib.NonlocalCombustion.integral_inv_rpow_Ioi`,
  `PaperLib.NonlocalCombustion.integrableOn_inv_abs_rpow_Iic`,
  `PaperLib.NonlocalCombustion.integral_inv_abs_rpow_Iic`:
  reference power-law tail integrability and exact integral formulas.
* `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integrableOn_Ioi`,
  `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integral_Ioi_le`,
  `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integrableOn_Iic`,
  `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integral_Iic_le`,
  `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integrableOn_abs_ge`,
  `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integral_abs_ge_le`,
  `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integral_Iic_ge`,
  `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integral_Ioi_ge`,
  `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integrableOn_mul_sq_Icc`,
  `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integral_mul_sq_Icc_le`,
  `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integrableOn_mul_id_Ioc`,
  `PaperLib.NonlocalCombustion.IsNonlocalJumpKernel.integral_mul_id_Ioc_le`,
  `PaperLib.NonlocalCombustion.intervalIntegral_rpow_neg_two_mul_le`:
  tail and truncated moment estimates.
* `PaperLib.NonlocalCombustion.fractionalJumpKernel`,
  `PaperLib.NonlocalCombustion.isNonlocalJumpKernel_fractionalJumpKernel`,
  `PaperLib.NonlocalCombustion.heavyTailConvKernel`,
  `PaperLib.NonlocalCombustion.isNonlocalJumpKernel_heavyTailConvKernel`,
  `PaperLib.NonlocalCombustion.integrable_heavyTailConvKernel`: concrete non-degenerate jump kernel
  witnesses.
* `PaperLib.NonlocalCombustion.IsIgnitionNonlinearity`,
  `PaperLib.NonlocalCombustion.isIgnitionNonlinearity_def`,
  `PaperLib.NonlocalCombustion.isIgnitionNonlinearity_iff`,
  `PaperLib.NonlocalCombustion.IsIgnitionNonlinearity.exists_pos_lower_bound_Icc`,
  `PaperLib.NonlocalCombustion.stdIgnitionNonlinearity`,
  `PaperLib.NonlocalCombustion.isIgnitionNonlinearity_std`,
  `PaperLib.NonlocalCombustion.continuous_stdIgnitionNonlinearity`: ignition nonlinearity predicate
  and witness.
-/

public section

noncomputable section

namespace PaperLib.NonlocalCombustion

open MeasureTheory Set

/-! ### 1. Nonlocal Jump Kernels -/

section JumpKernel

/-- Predicate for a symmetric nonnegative nonlocal jump kernel `J : ℝ → ℝ` of order
`s ∈ [0, 1 / 2]` with quadratic moment bound `∫_{-1}^1 J(z) z² dz ≤ 2 J₁`, upper tail decay
`J(z) ≤ J₀ / |z|^(1 + 2s)` on `|z| ≥ 1`, and lower tail bound `J₀⁻¹ / |z|^(1 + 2s) ≤ J(z)` on
`|z| ≥ R₀` (with `0 < J₀`, `0 < J₁`, `1 ≤ R₀`). -/
def IsNonlocalJumpKernel (s J₀ J₁ R₀ : ℝ) (J : ℝ → ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1 / 2 ∧ 0 < J₀ ∧ 0 < J₁ ∧ 1 ≤ R₀ ∧ AEStronglyMeasurable J volume ∧
    (∀ z, 0 ≤ J z) ∧ (∀ z, J (-z) = J z) ∧
    IntegrableOn (fun z : ℝ ↦ J z * z ^ 2) (Icc (-1) 1) volume ∧
    (∫ z in Icc (-1 : ℝ) 1, J z * z ^ 2 ≤ 2 * J₁) ∧
    (∀ z, 1 ≤ |z| → J z ≤ J₀ / |z| ^ (1 + 2 * s)) ∧
    (∀ z, R₀ ≤ |z| → J₀⁻¹ / |z| ^ (1 + 2 * s) ≤ J z)

/-- Definitional expansion of `IsNonlocalJumpKernel`. -/
theorem isNonlocalJumpKernel_def (s J₀ J₁ R₀ : ℝ) (J : ℝ → ℝ) :
    IsNonlocalJumpKernel s J₀ J₁ R₀ J =
      (0 ≤ s ∧ s ≤ 1 / 2 ∧ 0 < J₀ ∧ 0 < J₁ ∧ 1 ≤ R₀ ∧ AEStronglyMeasurable J volume ∧
        (∀ z, 0 ≤ J z) ∧ (∀ z, J (-z) = J z) ∧
        IntegrableOn (fun z : ℝ ↦ J z * z ^ 2) (Icc (-1) 1) volume ∧
        (∫ z in Icc (-1 : ℝ) 1, J z * z ^ 2 ≤ 2 * J₁) ∧
        (∀ z, 1 ≤ |z| → J z ≤ J₀ / |z| ^ (1 + 2 * s)) ∧
        (∀ z, R₀ ≤ |z| → J₀⁻¹ / |z| ^ (1 + 2 * s) ≤ J z)) := by rfl

/-- Characterization of `IsNonlocalJumpKernel`. -/
@[grind =]
theorem isNonlocalJumpKernel_iff {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ} :
    IsNonlocalJumpKernel s J₀ J₁ R₀ J ↔
      0 ≤ s ∧ s ≤ 1 / 2 ∧ 0 < J₀ ∧ 0 < J₁ ∧ 1 ≤ R₀ ∧ AEStronglyMeasurable J volume ∧
        (∀ z, 0 ≤ J z) ∧ (∀ z, J (-z) = J z) ∧
        IntegrableOn (fun z : ℝ ↦ J z * z ^ 2) (Icc (-1) 1) volume ∧
        (∫ z in Icc (-1 : ℝ) 1, J z * z ^ 2 ≤ 2 * J₁) ∧
        (∀ z, 1 ≤ |z| → J z ≤ J₀ / |z| ^ (1 + 2 * s)) ∧
        (∀ z, R₀ ≤ |z| → J₀⁻¹ / |z| ^ (1 + 2 * s) ≤ J z) := by rfl

/-- Nonnegativity of the fractional order `s` in `IsNonlocalJumpKernel`. -/
theorem IsNonlocalJumpKernel.s_nonneg {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) : 0 ≤ s :=
  hJ.1

/-- Upper bound `s ≤ 1 / 2` on the fractional order in `IsNonlocalJumpKernel`. -/
theorem IsNonlocalJumpKernel.s_le_half {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) : s ≤ 1 / 2 :=
  hJ.2.1

/-- Strict positivity of the tail constant `J₀` in `IsNonlocalJumpKernel`. -/
theorem IsNonlocalJumpKernel.J₀_pos {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) : 0 < J₀ :=
  hJ.2.2.1

/-- Strict positivity of the local second-moment constant `J₁` in `IsNonlocalJumpKernel`. -/
theorem IsNonlocalJumpKernel.J₁_pos {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) : 0 < J₁ :=
  hJ.2.2.2.1

/-- Lower bound `1 ≤ R₀` on the lower-tail threshold radius in `IsNonlocalJumpKernel`. -/
theorem IsNonlocalJumpKernel.one_le_R₀ {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) : 1 ≤ R₀ :=
  hJ.2.2.2.2.1

/-- Almost everywhere strong measurability of a nonlocal jump kernel `J`. -/
theorem IsNonlocalJumpKernel.aestronglyMeasurable {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) : AEStronglyMeasurable J volume :=
  hJ.2.2.2.2.2.1

/-- Pointwise nonnegativity `0 ≤ J z` of a nonlocal jump kernel. -/
theorem IsNonlocalJumpKernel.nonneg {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (z : ℝ) : 0 ≤ J z :=
  hJ.2.2.2.2.2.2.1 z

/-- Even symmetry `J (-z) = J z` of a nonlocal jump kernel. -/
theorem IsNonlocalJumpKernel.symm {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (z : ℝ) : J (-z) = J z :=
  hJ.2.2.2.2.2.2.2.1 z

/-- Local weighted integrability of `z ↦ J z * z ^ 2` on `Icc (-1) 1`. -/
theorem IsNonlocalJumpKernel.integrableOn_mul_sq {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) :
    IntegrableOn (fun z : ℝ ↦ J z * z ^ 2) (Icc (-1) 1) volume :=
  hJ.2.2.2.2.2.2.2.2.1

/-- Local second-moment bound `∫ z in Icc (-1) 1, J z * z ^ 2 ≤ 2 * J₁`. -/
theorem IsNonlocalJumpKernel.integral_mul_sq_le {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) :
    ∫ z in Icc (-1 : ℝ) 1, J z * z ^ 2 ≤ 2 * J₁ :=
  hJ.2.2.2.2.2.2.2.2.2.1

/-- Upper tail bound `J z ≤ J₀ / |z| ^ (1 + 2 * s)` for `1 ≤ |z|`. -/
theorem IsNonlocalJumpKernel.le_upper {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) {z : ℝ} (hz : 1 ≤ |z|) :
    J z ≤ J₀ / |z| ^ (1 + 2 * s) :=
  hJ.2.2.2.2.2.2.2.2.2.2.1 z hz

/-- Lower tail bound `J₀⁻¹ / |z| ^ (1 + 2 * s) ≤ J z` for `R₀ ≤ |z|`. -/
theorem IsNonlocalJumpKernel.lower_le {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) {z : ℝ} (hz : R₀ ≤ |z|) :
    J₀⁻¹ / |z| ^ (1 + 2 * s) ≤ J z :=
  hJ.2.2.2.2.2.2.2.2.2.2.2 z hz

/-- Identification `{z : ℝ | |z| ≤ 1} = Icc (-1) 1`. -/
theorem set_abs_le_one_eq_Icc : {z : ℝ | |z| ≤ 1} = Icc (-1) 1 := by
  ext z
  simp [abs_le]

end JumpKernel

/-! ### 2. Tail and Moment Integrability Estimates -/

section Moments

/-- For `0 < s` and `0 < a`, the power kernel `z ↦ 1 / z ^ (1 + 2 * s)` is integrable on
`Ioi a`. -/
theorem integrableOn_inv_rpow_Ioi {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun z : ℝ ↦ (1 : ℝ) / z ^ (1 + 2 * s)) (Ioi a) volume := by
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) ha).congr_fun
    (fun z hz ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [one_div, Real.rpow_neg (ha.trans hz).le]

/-- Exact right-tail integral `∫ z in Ioi a, 1 / z ^ (1 + 2 * s) = 1 / (2 * s * a ^ (2 * s))`
for `0 < s` and `0 < a`. -/
theorem integral_inv_rpow_Ioi {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ∫ z in Ioi a, (1 : ℝ) / z ^ (1 + 2 * s) = 1 / (2 * s * a ^ (2 * s)) := by
  have hcongr : ∫ z in Ioi a, (1 : ℝ) / z ^ (1 + 2 * s) = ∫ z in Ioi a, z ^ (-(1 + 2 * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [one_div, Real.rpow_neg (ha.trans hz).le]
  have _hs0 : 2 * s ≠ 0 := by linarith
  have ha0 : a ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos ha (2 * s)).ne'
  rw [hcongr, integral_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) ha,
    show -(1 + 2 * s) + 1 = -(2 * s) by ring, Real.rpow_neg ha.le]
  field_simp

/-- For `0 < s` and `0 < a`, the power kernel `z ↦ 1 / |z| ^ (1 + 2 * s)` is integrable on
`Iic (-a)`. -/
theorem integrableOn_inv_abs_rpow_Iic {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun z : ℝ ↦ (1 : ℝ) / |z| ^ (1 + 2 * s)) (Iic (-a)) volume := by
  have hIci : IntegrableOn (fun z : ℝ ↦ (1 : ℝ) / |z| ^ (1 + 2 * s)) (Ici a) volume := by
    refine ((integrableOn_inv_rpow_Ioi hs ha).congr_set_ae Ioi_ae_eq_Ici.symm).congr_fun
      (fun z hz ↦ ?_) measurableSet_Ici
    rw [abs_of_pos (ha.trans_le hz)]
  have hm : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
  have hneg : IntegrableOn ((fun z : ℝ ↦ (1 : ℝ) / |z| ^ (1 + 2 * s)) ∘ Neg.neg)
      (Iic (-a)) volume := by
    rw [show (Iic (-a) : Set ℝ) = Neg.neg ⁻¹' Ici a by ext z; exact le_neg]
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hm.integrableOn_map_iff] at hIci
    exact hIci
  refine hneg.congr_fun (fun z _ ↦ ?_) measurableSet_Iic
  simp [abs_neg]

/-- Exact left-tail integral
`∫ z in Iic (-a), 1 / |z| ^ (1 + 2 * s) = 1 / (2 * s * a ^ (2 * s))` for `0 < s` and `0 < a`. -/
theorem integral_inv_abs_rpow_Iic {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ∫ z in Iic (-a), (1 : ℝ) / |z| ^ (1 + 2 * s) = 1 / (2 * s * a ^ (2 * s)) := by
  have hsymm : ∫ z in Iic (-a), (1 : ℝ) / |z| ^ (1 + 2 * s) =
      ∫ z in Iic (-a), (1 : ℝ) / |-z| ^ (1 + 2 * s) := by
    simp only [abs_neg]
  rw [hsymm, integral_comp_neg_Iic (-a) (fun z : ℝ ↦ (1 : ℝ) / |z| ^ (1 + 2 * s)), neg_neg]
  have hcongr : ∫ z in Ioi a, (1 : ℝ) / |z| ^ (1 + 2 * s) =
      ∫ z in Ioi a, (1 : ℝ) / z ^ (1 + 2 * s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [abs_of_pos (ha.trans hz)]
  rw [hcongr, integral_inv_rpow_Ioi hs ha]

/-- Right-tail integrability of a nonlocal jump kernel `J` on `Ioi a` (`0 < s`, `1 ≤ a`). -/
theorem IsNonlocalJumpKernel.integrableOn_Ioi {s J₀ J₁ R₀ a : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (ha : 1 ≤ a) :
    IntegrableOn J (Ioi a) volume := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  refine ((integrableOn_inv_rpow_Ioi hs ha_pos).const_mul J₀).mono'
    hJ.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hz_pos : 0 < z := ha_pos.trans hz
  have hz1 : 1 ≤ |z| := by rw [abs_of_pos hz_pos]; exact ha.trans hz.le
  rw [Real.norm_of_nonneg (hJ.nonneg z)]
  calc J z ≤ J₀ / |z| ^ (1 + 2 * s) := hJ.le_upper hz1
    _ = J₀ * ((1 : ℝ) / z ^ (1 + 2 * s)) := by rw [abs_of_pos hz_pos, mul_one_div]

/-- Right-tail integral upper bound `∫ z in Ioi a, J z ≤ J₀ / (2 * s * a ^ (2 * s))`
(`0 < s`, `1 ≤ a`). -/
theorem IsNonlocalJumpKernel.integral_Ioi_le {s J₀ J₁ R₀ a : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (ha : 1 ≤ a) :
    ∫ z in Ioi a, J z ≤ J₀ / (2 * s * a ^ (2 * s)) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hbound : ∫ z in Ioi a, J z ≤ ∫ z in Ioi a, J₀ * ((1 : ℝ) / z ^ (1 + 2 * s)) := by
    refine setIntegral_mono_on (hJ.integrableOn_Ioi hs ha)
      ((integrableOn_inv_rpow_Ioi hs ha_pos).const_mul J₀) measurableSet_Ioi fun z hz ↦ ?_
    have hz_pos : 0 < z := ha_pos.trans hz
    have hz1 : 1 ≤ |z| := by rw [abs_of_pos hz_pos]; exact ha.trans hz.le
    calc J z ≤ J₀ / |z| ^ (1 + 2 * s) := hJ.le_upper hz1
      _ = J₀ * ((1 : ℝ) / z ^ (1 + 2 * s)) := by rw [abs_of_pos hz_pos, mul_one_div]
  calc ∫ z in Ioi a, J z ≤ ∫ z in Ioi a, J₀ * ((1 : ℝ) / z ^ (1 + 2 * s)) := hbound
    _ = J₀ * ∫ z in Ioi a, (1 : ℝ) / z ^ (1 + 2 * s) := integral_const_mul _ _
    _ = J₀ / (2 * s * a ^ (2 * s)) := by rw [integral_inv_rpow_Ioi hs ha_pos, mul_one_div]

/-- Left-tail integrability of a nonlocal jump kernel `J` on `Iic (-a)` (`0 < s`, `1 ≤ a`). -/
theorem IsNonlocalJumpKernel.integrableOn_Iic {s J₀ J₁ R₀ a : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (ha : 1 ≤ a) :
    IntegrableOn J (Iic (-a)) volume := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  refine ((integrableOn_inv_abs_rpow_Iic hs ha_pos).const_mul J₀).mono'
    hJ.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
  have hz_neg : z ≤ -a := hz
  have hz1 : 1 ≤ |z| := by
    rw [abs_of_nonpos (hz_neg.trans (neg_nonpos.2 ha_pos.le))]
    linarith
  rw [Real.norm_of_nonneg (hJ.nonneg z)]
  calc J z ≤ J₀ / |z| ^ (1 + 2 * s) := hJ.le_upper hz1
    _ = J₀ * ((1 : ℝ) / |z| ^ (1 + 2 * s)) := by rw [mul_one_div]

/-- Left-tail integral upper bound `∫ z in Iic (-a), J z ≤ J₀ / (2 * s * a ^ (2 * s))`
(`0 < s`, `1 ≤ a`). -/
theorem IsNonlocalJumpKernel.integral_Iic_le {s J₀ J₁ R₀ a : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (ha : 1 ≤ a) :
    ∫ z in Iic (-a), J z ≤ J₀ / (2 * s * a ^ (2 * s)) := by
  have hsymm : ∫ z in Iic (-a), J z = ∫ z in Iic (-a), J (-z) := by
    simp only [hJ.symm]
  rw [hsymm, integral_comp_neg_Iic (-a) J, neg_neg]
  exact hJ.integral_Ioi_le hs ha

private lemma abs_ge_eq_Iic_union_Ici (a : ℝ) : {z : ℝ | a ≤ |z|} = Iic (-a) ∪ Ici a := by
  ext z
  simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs']

/-- Two-sided exterior tail integrability of `J` on `{z : ℝ | a ≤ |z|}` (`0 < s`, `1 ≤ a`). -/
theorem IsNonlocalJumpKernel.integrableOn_abs_ge {s J₀ J₁ R₀ a : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (ha : 1 ≤ a) :
    IntegrableOn J {z : ℝ | a ≤ |z|} volume := by
  rw [abs_ge_eq_Iic_union_Ici]
  exact (hJ.integrableOn_Iic hs ha).union
    ((hJ.integrableOn_Ioi hs ha).congr_set_ae Ioi_ae_eq_Ici.symm)

/-- Two-sided exterior tail integral upper bound
`∫ z in {z : ℝ | a ≤ |z|}, J z ≤ J₀ / (s * a ^ (2 * s))` (`0 < s`, `1 ≤ a`). -/
theorem IsNonlocalJumpKernel.integral_abs_ge_le {s J₀ J₁ R₀ a : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (ha : 1 ≤ a) :
    ∫ z in {z : ℝ | a ≤ |z|}, J z ≤ J₀ / (s * a ^ (2 * s)) := by
  have hdisj : Disjoint (Iic (-a)) (Ici a) := Iic_disjoint_Ici.2 (by linarith)
  have hIci : IntegrableOn J (Ici a) volume :=
    (hJ.integrableOn_Ioi hs ha).congr_set_ae Ioi_ae_eq_Ici.symm
  rw [abs_ge_eq_Iic_union_Ici, setIntegral_union hdisj measurableSet_Ici
    (hJ.integrableOn_Iic hs ha) hIci, integral_Ici_eq_integral_Ioi]
  have h1 := hJ.integral_Iic_le hs ha
  have h2 := hJ.integral_Ioi_le hs ha
  calc (∫ z in Iic (-a), J z) + ∫ z in Ioi a, J z
      ≤ J₀ / (2 * s * a ^ (2 * s)) + J₀ / (2 * s * a ^ (2 * s)) := add_le_add h1 h2
    _ = J₀ / (s * a ^ (2 * s)) := by ring

/-- Left-tail integral lower bound `J₀⁻¹ / (2 * s * a ^ (2 * s)) ≤ ∫ z in Iic (-a), J z`
(`0 < s`, `R₀ ≤ a`). -/
theorem IsNonlocalJumpKernel.integral_Iic_ge {s J₀ J₁ R₀ a : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (ha : R₀ ≤ a) :
    J₀⁻¹ / (2 * s * a ^ (2 * s)) ≤ ∫ z in Iic (-a), J z := by
  have ha1 : 1 ≤ a := hJ.one_le_R₀.trans ha
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have hbound : ∫ z in Iic (-a), J₀⁻¹ * ((1 : ℝ) / |z| ^ (1 + 2 * s)) ≤ ∫ z in Iic (-a), J z := by
    refine setIntegral_mono_on ((integrableOn_inv_abs_rpow_Iic hs ha_pos).const_mul J₀⁻¹)
      (hJ.integrableOn_Iic hs ha1) measurableSet_Iic fun z hz ↦ ?_
    have hzR : R₀ ≤ |z| := by
      rw [abs_of_nonpos (hz.trans (neg_nonpos.2 ha_pos.le))]
      linarith [mem_Iic.1 hz]
    rw [mul_one_div]
    exact hJ.lower_le hzR
  calc J₀⁻¹ / (2 * s * a ^ (2 * s))
      = J₀⁻¹ * ∫ z in Iic (-a), (1 : ℝ) / |z| ^ (1 + 2 * s) := by
        rw [integral_inv_abs_rpow_Iic hs ha_pos, mul_one_div]
    _ = ∫ z in Iic (-a), J₀⁻¹ * ((1 : ℝ) / |z| ^ (1 + 2 * s)) := (integral_const_mul _ _).symm
    _ ≤ ∫ z in Iic (-a), J z := hbound

/-- Right-tail integral lower bound `J₀⁻¹ / (2 * s * a ^ (2 * s)) ≤ ∫ z in Ioi a, J z`
(`0 < s`, `R₀ ≤ a`). -/
theorem IsNonlocalJumpKernel.integral_Ioi_ge {s J₀ J₁ R₀ a : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (ha : R₀ ≤ a) :
    J₀⁻¹ / (2 * s * a ^ (2 * s)) ≤ ∫ z in Ioi a, J z := by
  have _ha1 : 1 ≤ a := hJ.one_le_R₀.trans ha
  have hsymm : ∫ z in Iic (-a), J z = ∫ z in Ioi a, J z := by
    have h1 : ∫ z in Iic (-a), J z = ∫ z in Iic (-a), J (-z) := by simp only [hJ.symm]
    rw [h1, integral_comp_neg_Iic (-a) J, neg_neg]
  rw [← hsymm]
  exact hJ.integral_Iic_ge hs ha

private lemma mul_sq_le_of_one_le {s J₀ J₁ R₀ z : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hz1 : 1 ≤ z) :
    J z * z ^ 2 ≤ J₀ * z ^ (1 - 2 * s) := by
  have hz_pos : 0 < z := zero_lt_one.trans_le hz1
  have habs1 : 1 ≤ |z| := by rwa [abs_of_pos hz_pos]
  calc J z * z ^ 2 ≤ (J₀ / |z| ^ (1 + 2 * s)) * z ^ 2 :=
        mul_le_mul_of_nonneg_right (hJ.le_upper habs1) (sq_nonneg z)
    _ = J₀ * (z ^ (2 : ℝ) * z ^ (-(1 + 2 * s))) := by
        rw [abs_of_pos hz_pos, div_eq_mul_inv, ← Real.rpow_neg hz_pos.le,
          show z ^ (2 : ℕ) = z ^ (2 : ℝ) by norm_cast]
        ring
    _ = J₀ * z ^ (1 - 2 * s) := by
        rw [← Real.rpow_add hz_pos, show (2 : ℝ) + -(1 + 2 * s) = 1 - 2 * s by ring]

private lemma integrableOn_mul_sq_Ioc {s J₀ J₁ R₀ B : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hB : 1 ≤ B) :
    IntegrableOn (fun z : ℝ ↦ J z * z ^ 2) (Ioc 1 B) volume := by
  have hint : IntegrableOn (fun z : ℝ ↦ J₀ * z ^ (1 - 2 * s)) (Ioc 1 B) volume := by
    have h1 : IntervalIntegrable (fun z : ℝ ↦ z ^ (1 - 2 * s)) volume 1 B :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith [hJ.s_le_half])
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB).1 h1).const_mul J₀
  refine hint.mono' (hJ.aestronglyMeasurable.mul (continuous_pow 2).aestronglyMeasurable).restrict
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (hJ.nonneg z) (sq_nonneg z))]
  exact mul_sq_le_of_one_le hJ hz.1.le

private lemma integrableOn_mul_sq_Ico {s J₀ J₁ R₀ B : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hB : 1 ≤ B) :
    IntegrableOn (fun z : ℝ ↦ J z * z ^ 2) (Ico (-B) (-1)) volume := by
  have hIoc := integrableOn_mul_sq_Ioc hJ hB
  have hm : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
  have hneg : IntegrableOn ((fun z : ℝ ↦ J z * z ^ 2) ∘ Neg.neg) (Ico (-B) (-1)) volume := by
    rw [show (Ico (-B) (-1) : Set ℝ) = Neg.neg ⁻¹' Ioc 1 B by
      ext z; simp only [mem_Ico, mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩]
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hm.integrableOn_map_iff] at hIoc
    exact hIoc
  refine hneg.congr_fun (fun z _ ↦ ?_) measurableSet_Ico
  simp [hJ.symm]

private lemma Icc_neg_eq_union {B : ℝ} (hB : 1 ≤ B) :
    Icc (-B) B = Ico (-B) (-1) ∪ Icc (-1) 1 ∪ Ioc 1 B := by
  ext z
  simp only [mem_Icc, mem_union, mem_Ico, mem_Ioc]
  constructor
  · intro ⟨h1, h2⟩
    rcases lt_or_ge z (-1) with hz1 | hz1
    · exact Or.inl (Or.inl ⟨h1, hz1⟩)
    · rcases le_or_gt z 1 with hz2 | hz2
      · exact Or.inl (Or.inr ⟨hz1, hz2⟩)
      · exact Or.inr ⟨hz2, h2⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> constructor <;> linarith

/-- Integrability of `z ↦ J z * z ^ 2` on `Icc (-B) B` for `1 ≤ B`. -/
theorem IsNonlocalJumpKernel.integrableOn_mul_sq_Icc {s J₀ J₁ R₀ B : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hB : 1 ≤ B) :
    IntegrableOn (fun z : ℝ ↦ J z * z ^ 2) (Icc (-B) B) volume := by
  rw [Icc_neg_eq_union hB]
  exact ((integrableOn_mul_sq_Ico hJ hB).union hJ.integrableOn_mul_sq).union
    (integrableOn_mul_sq_Ioc hJ hB)

/-- Truncated second-moment upper bound
`∫ z in Icc (-B) B, J z * z ^ 2 ≤ 2 * (J₁ + J₀ * ∫ z in (1 : ℝ)..B, z ^ (1 - 2 * s))`
for `1 ≤ B`. -/
theorem IsNonlocalJumpKernel.integral_mul_sq_Icc_le {s J₀ J₁ R₀ B : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hB : 1 ≤ B) :
    ∫ z in Icc (-B) B, J z * z ^ 2 ≤
      2 * (J₁ + J₀ * ∫ z in (1 : ℝ)..B, z ^ (1 - 2 * s)) := by
  have hIco := integrableOn_mul_sq_Ico hJ hB
  have hIcc := hJ.integrableOn_mul_sq
  have hIoc := integrableOn_mul_sq_Ioc hJ hB
  have hd1 : Disjoint (Ico (-B) (-1)) (Icc (-1) 1) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ (h1.2.trans_le h2.1).false
  have hd2 : Disjoint (Ico (-B) (-1) ∪ Icc (-1) 1) (Ioc 1 B) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1
      · exact (h1.2.trans (by linarith [h2.1])).false
      · exact (h1.2.trans_lt h2.1).false
  rw [Icc_neg_eq_union hB, setIntegral_union hd2 measurableSet_Ioc (hIco.union hIcc) hIoc,
    setIntegral_union hd1 measurableSet_Icc hIco hIcc]
  have hIco_eq : ∫ z in Ico (-B) (-1), J z * z ^ 2 = ∫ z in Ioc 1 B, J z * z ^ 2 := by
    have hm : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (Ico (-B) (-1) : Set ℝ) = Neg.neg ⁻¹' Ioc 1 B := by
      ext z
      simp only [mem_Ico, mem_preimage, mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hsymm : ∫ z in Ico (-B) (-1), J z * z ^ 2 =
        ∫ z in Neg.neg ⁻¹' Ioc 1 B, J (-z) * (-z) ^ 2 := by
      rw [← hpre]
      refine setIntegral_congr_fun measurableSet_Ico fun z _ ↦ ?_
      rw [hJ.symm, neg_sq]
    have hmap := hm.setIntegral_map (μ := volume) (fun t : ℝ ↦ J t * t ^ 2) (Ioc 1 B)
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
    exact hsymm.trans hmap.symm
  have hIoc_le : ∫ z in Ioc 1 B, J z * z ^ 2 ≤ J₀ * ∫ z in (1 : ℝ)..B, z ^ (1 - 2 * s) := by
    have hrpow : IntegrableOn (fun z : ℝ ↦ z ^ (1 - 2 * s)) (Ioc 1 B) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hJ.s_le_half]))
    have hmono : ∫ z in Ioc 1 B, J z * z ^ 2 ≤ ∫ z in Ioc 1 B, J₀ * z ^ (1 - 2 * s) :=
      setIntegral_mono_on hIoc (hrpow.const_mul J₀) measurableSet_Ioc fun _ hz ↦
        mul_sq_le_of_one_le hJ hz.1.le
    calc ∫ z in Ioc 1 B, J z * z ^ 2 ≤ ∫ z in Ioc 1 B, J₀ * z ^ (1 - 2 * s) := hmono
      _ = J₀ * ∫ z in (1 : ℝ)..B, z ^ (1 - 2 * s) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hB]
  have hmid := hJ.integral_mul_sq_le
  linarith

private lemma integrableOn_rpow_neg_two_mul_Ioc {s B : ℝ} (hB : 1 ≤ B) :
    IntegrableOn (fun z : ℝ ↦ z ^ (-(2 * s))) (Ioc 1 B) volume := by
  have hcont : ContinuousOn (fun z : ℝ ↦ z ^ (-(2 * s))) (uIcc 1 B) := by
    rw [uIcc_of_le hB]
    intro z hz
    exact (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (zero_lt_one.trans_le hz.1).ne')).continuousWithinAt
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).1
    hcont.intervalIntegrable

private lemma mul_id_le_of_one_le {s J₀ J₁ R₀ z : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hz1 : 1 ≤ z) :
    J z * z ≤ J₀ * z ^ (-(2 * s)) := by
  have hz_pos : 0 < z := zero_lt_one.trans_le hz1
  have habs1 : 1 ≤ |z| := by rwa [abs_of_pos hz_pos]
  calc J z * z ≤ (J₀ / |z| ^ (1 + 2 * s)) * z :=
        mul_le_mul_of_nonneg_right (hJ.le_upper habs1) hz_pos.le
    _ = J₀ * (z ^ (1 : ℝ) * z ^ (-(1 + 2 * s))) := by
        rw [abs_of_pos hz_pos, div_eq_mul_inv, ← Real.rpow_neg hz_pos.le, Real.rpow_one]
        ring
    _ = J₀ * z ^ (-(2 * s)) := by
        rw [← Real.rpow_add hz_pos, show (1 : ℝ) + -(1 + 2 * s) = -(2 * s) by ring]

/-- Integrability of `z ↦ J z * z` on `Ioc 1 B` for `1 ≤ B`. -/
theorem IsNonlocalJumpKernel.integrableOn_mul_id_Ioc {s J₀ J₁ R₀ B : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hB : 1 ≤ B) :
    IntegrableOn (fun z : ℝ ↦ J z * z) (Ioc 1 B) volume := by
  have hint : IntegrableOn (fun z : ℝ ↦ J₀ * z ^ (-(2 * s))) (Ioc 1 B) volume :=
    (integrableOn_rpow_neg_two_mul_Ioc hB).const_mul J₀
  refine hint.mono' (hJ.aestronglyMeasurable.mul continuous_id.aestronglyMeasurable).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hz_pos : 0 < z := zero_lt_one.trans_le hz.1.le
  rw [Real.norm_of_nonneg (mul_nonneg (hJ.nonneg z) hz_pos.le)]
  exact mul_id_le_of_one_le hJ hz.1.le

/-- Truncated first-moment upper bound
`∫ z in Ioc 1 B, J z * z ≤ J₀ * ∫ z in (1 : ℝ)..B, z ^ (-(2 * s))` for `1 ≤ B`. -/
theorem IsNonlocalJumpKernel.integral_mul_id_Ioc_le {s J₀ J₁ R₀ B : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hB : 1 ≤ B) :
    ∫ z in Ioc 1 B, J z * z ≤ J₀ * ∫ z in (1 : ℝ)..B, z ^ (-(2 * s)) := by
  have hmono : ∫ z in Ioc 1 B, J z * z ≤ ∫ z in Ioc 1 B, J₀ * z ^ (-(2 * s)) :=
    setIntegral_mono_on (hJ.integrableOn_mul_id_Ioc hB)
      ((integrableOn_rpow_neg_two_mul_Ioc hB).const_mul J₀) measurableSet_Ioc fun _ hz ↦
      mul_id_le_of_one_le hJ hz.1.le
  calc ∫ z in Ioc 1 B, J z * z ≤ ∫ z in Ioc 1 B, J₀ * z ^ (-(2 * s)) := hmono
    _ = J₀ * ∫ z in (1 : ℝ)..B, z ^ (-(2 * s)) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hB]

/-- Subcritical power integral upper bound
`∫ z in (1 : ℝ)..B, z ^ (-(2 * s)) ≤ B ^ (1 - 2 * s) / (1 - 2 * s)` for `s < 1 / 2` and
`1 ≤ B`. -/
theorem intervalIntegral_rpow_neg_two_mul_le {s B : ℝ} (hs : s < 1 / 2)
    (hB : 1 ≤ B) :
    ∫ z in (1 : ℝ)..B, z ^ (-(2 * s)) ≤ B ^ (1 - 2 * s) / (1 - 2 * s) := by
  have h0_notMem : (0 : ℝ) ∉ uIcc 1 B := by
    rw [uIcc_of_le hB]
    intro h0
    linarith [h0.1]
  have hne : -(2 * s) ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hne, h0_notMem⟩), Real.one_rpow,
    show -(2 * s) + 1 = 1 - 2 * s by ring]
  have hden : 0 < 1 - 2 * s := by linarith
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hden.le

end Moments

/-! ### 3. Concrete Non-Degenerate Jump Kernel Witnesses -/

section Witnesses

/-- Standard fractional jump kernel `z ↦ |z| ^ (-(1 + 2 * s))` for `z ≠ 0` (and `0` at `z = 0`). -/
def fractionalJumpKernel (s z : ℝ) : ℝ :=
  if z = 0 then 0 else |z| ^ (-(1 + 2 * s))

/-- Definitional formula for `fractionalJumpKernel`. -/
theorem fractionalJumpKernel_def (s z : ℝ) :
    fractionalJumpKernel s z = if z = 0 then 0 else |z| ^ (-(1 + 2 * s)) := by rfl

/-- Evaluation of `fractionalJumpKernel` at `0`. -/
@[simp, grind =]
theorem fractionalJumpKernel_zero (s : ℝ) : fractionalJumpKernel s 0 = 0 :=
  ite_eq_left_iff.2 fun h ↦ (h rfl).elim

/-- Evaluation of `fractionalJumpKernel` away from `0`. -/
@[simp, grind =]
theorem fractionalJumpKernel_of_ne_zero (s : ℝ) {z : ℝ} (hz : z ≠ 0) :
    fractionalJumpKernel s z = |z| ^ (-(1 + 2 * s)) :=
  ite_eq_right_iff.2 fun h ↦ (hz h).elim

/-- Even symmetry of `fractionalJumpKernel`. -/
@[simp, grind =]
theorem fractionalJumpKernel_neg (s z : ℝ) :
    fractionalJumpKernel s (-z) = fractionalJumpKernel s z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz, neg_ne_zero.2 hz, abs_neg]

/-- Nonnegativity of `fractionalJumpKernel`. -/
theorem fractionalJumpKernel_nonneg (s z : ℝ) : 0 ≤ fractionalJumpKernel s z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [fractionalJumpKernel_of_ne_zero s hz]
    exact Real.rpow_nonneg (abs_nonneg z) _

/-- Borel measurability of `fractionalJumpKernel s`. -/
theorem measurable_fractionalJumpKernel (s : ℝ) : Measurable (fractionalJumpKernel s) := by
  change Measurable (fun z : ℝ ↦ if z = 0 then 0 else |z| ^ (-(1 + 2 * s)))
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (continuous_abs.measurable.pow_const _)

private lemma integrableOn_fractionalJumpKernel_mul_sq_Icc {s : ℝ} (hs : s ≤ 1 / 2) :
    IntegrableOn (fun z : ℝ ↦ fractionalJumpKernel s z * z ^ 2) (Icc (-1) 1) volume := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ fractionalJumpKernel s z * z ^ 2)
      (volume.restrict (Icc (-1) 1)) :=
    ((measurable_fractionalJumpKernel s).mul
      (continuous_pow 2).measurable).aestronglyMeasurable.restrict
  refine (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  have hnn : 0 ≤ fractionalJumpKernel s z * z ^ 2 :=
    mul_nonneg (fractionalJumpKernel_nonneg s z) (sq_nonneg z)
  rw [Real.norm_of_nonneg hnn]
  by_cases hz0 : z = 0
  · simp [hz0]
  · have habs_pos : 0 < |z| := abs_pos.2 hz0
    have habs_le : |z| ≤ 1 := abs_le.2 hz
    rw [fractionalJumpKernel_of_ne_zero s hz0, ← sq_abs z,
      show |z| ^ (2 : ℕ) = |z| ^ (2 : ℝ) by norm_cast, ← Real.rpow_add habs_pos,
      show -(1 + 2 * s) + 2 = 1 - 2 * s by ring]
    exact Real.rpow_le_one habs_pos.le habs_le (by linarith)

/-- `fractionalJumpKernel s` satisfies `IsNonlocalJumpKernel s 1 (1 / (1 - s)) 1` for every
`s ∈ [0, 1 / 2]`. -/
theorem isNonlocalJumpKernel_fractionalJumpKernel {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    IsNonlocalJumpKernel s 1 (1 / (1 - s)) 1 (fractionalJumpKernel s) := by
  refine ⟨hs0, hs, one_pos, one_div_pos.2 (by linarith), le_rfl,
    (measurable_fractionalJumpKernel s).aestronglyMeasurable, fractionalJumpKernel_nonneg s,
    fractionalJumpKernel_neg s, integrableOn_fractionalJumpKernel_mul_sq_Icc hs, ?_, ?_, ?_⟩
  · have hInt := integrableOn_fractionalJumpKernel_mul_sq_Icc hs
    have hI01 : ∫ z in (0 : ℝ)..1, fractionalJumpKernel s z * z ^ 2 = 1 / (2 * (1 - s)) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hcongr : ∫ z in Ioc (0 : ℝ) 1, fractionalJumpKernel s z * z ^ 2 =
          ∫ z in Ioc (0 : ℝ) 1, z ^ (1 - 2 * s) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
        have hz_pos : 0 < z := hz.1
        rw [fractionalJumpKernel_of_ne_zero s hz_pos.ne', abs_of_pos hz_pos,
          show z ^ (2 : ℕ) = z ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hz_pos,
          show -(1 + 2 * s) + 2 = 1 - 2 * s by ring]
      rw [hcongr, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < 1 - 2 * s)),
        Real.one_rpow, Real.zero_rpow (by linarith : 1 - 2 * s + 1 ≠ 0), sub_zero]
      ring
    have hi1 : IntervalIntegrable (fun z : ℝ ↦ fractionalJumpKernel s z * z ^ 2) volume (-1) 0 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 0)).2
        (hInt.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))))
    have hi2 : IntervalIntegrable (fun z : ℝ ↦ fractionalJumpKernel s z * z ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        (hInt.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))))
    have hI10 : ∫ z in (-1 : ℝ)..0, fractionalJumpKernel s z * z ^ 2 =
        ∫ z in (0 : ℝ)..1, fractionalJumpKernel s z * z ^ 2 := by
      have hsymm : ∫ z in (-1 : ℝ)..0, fractionalJumpKernel s z * z ^ 2 =
          ∫ z in (-1 : ℝ)..0, fractionalJumpKernel s (-z) * (-z) ^ 2 := by
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        rw [fractionalJumpKernel_neg, neg_sq]
      rw [hsymm, intervalIntegral.integral_comp_neg (fun z ↦ fractionalJumpKernel s z * z ^ 2),
        neg_zero, neg_neg]
    have h1s : 1 - s ≠ 0 := by linarith
    have hsum : ∫ z in Icc (-1 : ℝ) 1, fractionalJumpKernel s z * z ^ 2 = 1 / (1 - s) := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hI10, hI01]
      field_simp
      ring
    rw [hsum]
    linarith [show (0 : ℝ) < 1 / (1 - s) from one_div_pos.2 (by linarith)]
  · intro z hz
    have hz0 : z ≠ 0 := abs_pos.1 (zero_lt_one.trans_le hz)
    rw [fractionalJumpKernel_of_ne_zero s hz0, one_div,
      Real.rpow_neg (abs_nonneg z)]
  · intro z hz
    have hz0 : z ≠ 0 := abs_pos.1 (zero_lt_one.trans_le hz)
    rw [fractionalJumpKernel_of_ne_zero s hz0, inv_one, one_div,
      Real.rpow_neg (abs_nonneg z)]

/-- Smooth heavy-tail convolution kernel `z ↦ (1 + |z|) ^ (-(1 + 2 * s))` on `ℝ`. -/
def heavyTailConvKernel (s z : ℝ) : ℝ :=
  (1 + |z|) ^ (-(1 + 2 * s))

/-- Definitional formula for `heavyTailConvKernel`. -/
theorem heavyTailConvKernel_def (s z : ℝ) :
    heavyTailConvKernel s z = (1 + |z|) ^ (-(1 + 2 * s)) := by rfl

/-- Evaluation of `heavyTailConvKernel` at `0`. -/
@[simp, grind =]
theorem heavyTailConvKernel_zero (s : ℝ) : heavyTailConvKernel s 0 = 1 := by
  simp [heavyTailConvKernel]

/-- Even symmetry of `heavyTailConvKernel`. -/
@[simp, grind =]
theorem heavyTailConvKernel_neg (s z : ℝ) :
    heavyTailConvKernel s (-z) = heavyTailConvKernel s z := by
  simp [heavyTailConvKernel]

/-- Strict positivity of `heavyTailConvKernel`. -/
theorem heavyTailConvKernel_pos (s z : ℝ) : 0 < heavyTailConvKernel s z :=
  Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (abs_nonneg z)) _

/-- Continuity of `heavyTailConvKernel s` on `ℝ`. -/
theorem continuous_heavyTailConvKernel (s : ℝ) : Continuous (heavyTailConvKernel s) :=
  (continuous_const.add continuous_abs).rpow_const fun z ↦
    Or.inl (add_pos_of_pos_of_nonneg one_pos (abs_nonneg z)).ne'

/-- `heavyTailConvKernel s` satisfies `IsNonlocalJumpKernel s ((2 : ℝ) ^ (1 + 2 * s)) 1 1` for
every `s ∈ [0, 1 / 2]`. -/
theorem isNonlocalJumpKernel_heavyTailConvKernel {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    IsNonlocalJumpKernel s ((2 : ℝ) ^ (1 + 2 * s)) 1 1 (heavyTailConvKernel s) := by
  refine ⟨hs0, hs, by positivity, one_pos, le_rfl,
    (continuous_heavyTailConvKernel s).aestronglyMeasurable,
    fun z ↦ (heavyTailConvKernel_pos s z).le, heavyTailConvKernel_neg s,
    ((continuous_heavyTailConvKernel s).mul (continuous_pow 2)).continuousOn.integrableOn_Icc,
    ?_, ?_, ?_⟩
  · have hmono : ∫ z in Icc (-1 : ℝ) 1, heavyTailConvKernel s z * z ^ 2 ≤
        ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) := by
      refine setIntegral_mono_on
        ((continuous_heavyTailConvKernel s).mul (continuous_pow 2)).continuousOn.integrableOn_Icc
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun z hz ↦ ?_
      have hk_le : heavyTailConvKernel s z ≤ 1 := by
        rw [heavyTailConvKernel_def]
        exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg z))
          (by linarith)
      have hz_sq : z ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one z).2 (abs_le.2 hz)
      calc heavyTailConvKernel s z * z ^ 2 ≤ 1 * z ^ 2 :=
            mul_le_mul_of_nonneg_right hk_le (sq_nonneg z)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hz_sq zero_le_one
        _ = 1 := one_mul 1
    calc ∫ z in Icc (-1 : ℝ) 1, heavyTailConvKernel s z * z ^ 2
        ≤ ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) := hmono
      _ = 2 * 1 := by simp [Real.volume_real_Icc]; norm_num
  · intro z hz
    have h1 : (0 : ℝ) < |z| := zero_lt_one.trans_le hz
    have hk_le : (1 + |z|) ^ (-(1 + 2 * s)) ≤ |z| ^ (-(1 + 2 * s)) :=
      Real.rpow_le_rpow_of_nonpos h1 (le_add_of_nonneg_left zero_le_one) (by linarith)
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (1 + 2 * s) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    calc heavyTailConvKernel s z = (1 + |z|) ^ (-(1 + 2 * s)) := heavyTailConvKernel_def s z
      _ ≤ |z| ^ (-(1 + 2 * s)) := hk_le
      _ = 1 / |z| ^ (1 + 2 * s) := by rw [one_div, Real.rpow_neg h1.le]
      _ ≤ (2 : ℝ) ^ (1 + 2 * s) / |z| ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right hpow_ge (Real.rpow_nonneg h1.le _)
  · intro z hz
    have h1 : (0 : ℝ) < 1 + |z| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg z)
    have h2z : 1 + |z| ≤ 2 * |z| := by linarith
    have hk_ge : (2 * |z|) ^ (-(1 + 2 * s)) ≤ (1 + |z|) ^ (-(1 + 2 * s)) :=
      Real.rpow_le_rpow_of_nonpos h1 h2z (by linarith)
    calc ((2 : ℝ) ^ (1 + 2 * s))⁻¹ / |z| ^ (1 + 2 * s)
        = (2 : ℝ) ^ (-(1 + 2 * s)) * |z| ^ (-(1 + 2 * s)) := by
          rw [div_eq_mul_inv, Real.rpow_neg zero_le_two, Real.rpow_neg (abs_nonneg z)]
      _ = (2 * |z|) ^ (-(1 + 2 * s)) := by
          rw [← Real.mul_rpow zero_le_two (abs_nonneg z)]
      _ ≤ (1 + |z|) ^ (-(1 + 2 * s)) := hk_ge
      _ = heavyTailConvKernel s z := (heavyTailConvKernel_def s z).symm

/-- Global Lebesgue integrability of `heavyTailConvKernel s` on `ℝ` for every `s > 0`. -/
theorem integrable_heavyTailConvKernel {s : ℝ} (hs : 0 < s) :
    Integrable (heavyTailConvKernel s) volume := by
  have hnr : (Module.finrank ℝ ℝ : ℝ) < 1 + 2 * s := by
    rw [Module.finrank_self, Nat.cast_one]
    linarith
  refine (integrable_one_add_norm (E := ℝ) (μ := volume) hnr).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, ← heavyTailConvKernel_def]

end Witnesses

/-! ### 4. Ignition Nonlinearities -/

section Ignition

/-- Predicate for an ignition reaction nonlinearity `f : ℝ → ℝ` with ignition threshold
`θ ∈ (0, 1)`, vanishing on `(-∞, θ]` and at `1`, and strictly positive on `(θ, 1)`. -/
def IsIgnitionNonlinearity (θ : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < θ ∧ θ < 1 ∧ f 1 = 0 ∧ (∀ u ≤ θ, f u = 0) ∧ (∀ u, θ < u → u < 1 → 0 < f u)

/-- Definitional expansion of `IsIgnitionNonlinearity`. -/
theorem isIgnitionNonlinearity_def (θ : ℝ) (f : ℝ → ℝ) :
    IsIgnitionNonlinearity θ f =
      (0 < θ ∧ θ < 1 ∧ f 1 = 0 ∧ (∀ u ≤ θ, f u = 0) ∧ (∀ u, θ < u → u < 1 → 0 < f u)) := by rfl

/-- Characterization of `IsIgnitionNonlinearity`. -/
@[grind =]
theorem isIgnitionNonlinearity_iff {θ : ℝ} {f : ℝ → ℝ} :
    IsIgnitionNonlinearity θ f ↔
      0 < θ ∧ θ < 1 ∧ f 1 = 0 ∧ (∀ u ≤ θ, f u = 0) ∧ (∀ u, θ < u → u < 1 → 0 < f u) := by rfl

/-- Strict positivity of the ignition threshold `θ`. -/
theorem IsIgnitionNonlinearity.theta_pos {θ : ℝ} {f : ℝ → ℝ}
    (hf : IsIgnitionNonlinearity θ f) : 0 < θ :=
  hf.1

/-- Upper bound `θ < 1` on the ignition threshold. -/
theorem IsIgnitionNonlinearity.theta_lt_one {θ : ℝ} {f : ℝ → ℝ}
    (hf : IsIgnitionNonlinearity θ f) : θ < 1 :=
  hf.2.1

/-- Vanishing at the burned equilibrium `f 1 = 0`. -/
theorem IsIgnitionNonlinearity.map_one {θ : ℝ} {f : ℝ → ℝ}
    (hf : IsIgnitionNonlinearity θ f) : f 1 = 0 :=
  hf.2.2.1

/-- Vanishing below the ignition threshold (`u ≤ θ → f u = 0`). -/
theorem IsIgnitionNonlinearity.eq_zero_of_le {θ : ℝ} {f : ℝ → ℝ}
    (hf : IsIgnitionNonlinearity θ f) {u : ℝ} (hu : u ≤ θ) : f u = 0 :=
  hf.2.2.2.1 u hu

/-- Strict positivity on the active interval `Ioo θ 1`. -/
theorem IsIgnitionNonlinearity.pos_of_mem_Ioo {θ : ℝ} {f : ℝ → ℝ}
    (hf : IsIgnitionNonlinearity θ f) {u : ℝ} (hu : u ∈ Ioo θ 1) : 0 < f u :=
  hf.2.2.2.2 u hu.1 hu.2

/-- Nonnegativity of an ignition nonlinearity on `Icc 0 1`. -/
theorem IsIgnitionNonlinearity.nonneg_of_mem_Icc {θ : ℝ} {f : ℝ → ℝ}
    (hf : IsIgnitionNonlinearity θ f) {u : ℝ} (hu : u ∈ Icc 0 1) : 0 ≤ f u := by
  rcases le_or_gt u θ with huθ | huθ
  · rw [hf.eq_zero_of_le huθ]
  · rcases lt_or_eq_of_le hu.2 with hu1 | rfl
    · exact (hf.pos_of_mem_Ioo ⟨huθ, hu1⟩).le
    · rw [hf.map_one]

/-- Existence of a positive lower bound for a continuous ignition nonlinearity on any compact
subinterval `Icc a b ⊆ Ioo θ 1`. -/
theorem IsIgnitionNonlinearity.exists_pos_lower_bound_Icc {θ a b : ℝ} {f : ℝ → ℝ}
    (hf : IsIgnitionNonlinearity θ f) (hcont : ContinuousOn f (Icc 0 1)) (ha : θ < a)
    (hab : a ≤ b) (hb : b < 1) : ∃ m > 0, ∀ u ∈ Icc a b, m ≤ f u := by
  have hsub : Icc a b ⊆ Icc 0 1 := fun u hu ↦
    ⟨(hf.theta_pos.trans ha).le.trans hu.1, hu.2.trans hb.le⟩
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.2 hab⟩ (hcont.mono hsub)
  refine ⟨f u₀, hf.pos_of_mem_Ioo ⟨ha.trans_le hu₀.1, hu₀.2.trans_lt hb⟩, fun u hu ↦ hmin hu⟩

/-- Standard piecewise-quadratic ignition nonlinearity `u ↦ max 0 (u - θ) * max 0 (1 - u)`. -/
def stdIgnitionNonlinearity (θ u : ℝ) : ℝ :=
  max 0 (u - θ) * max 0 (1 - u)

/-- Definitional formula for `stdIgnitionNonlinearity`. -/
theorem stdIgnitionNonlinearity_def (θ u : ℝ) :
    stdIgnitionNonlinearity θ u = max 0 (u - θ) * max 0 (1 - u) := by rfl

/-- Evaluation of `stdIgnitionNonlinearity` at `1`. -/
@[grind =]
theorem stdIgnitionNonlinearity_one (θ : ℝ) : stdIgnitionNonlinearity θ 1 = 0 := by
  simp [stdIgnitionNonlinearity]

/-- Vanishing of `stdIgnitionNonlinearity θ u` for `u ≤ θ`. -/
@[simp, grind =]
theorem stdIgnitionNonlinearity_of_le {θ u : ℝ} (hu : u ≤ θ) :
    stdIgnitionNonlinearity θ u = 0 := by
  simp [stdIgnitionNonlinearity, max_eq_left (sub_nonpos.2 hu)]

/-- Vanishing of `stdIgnitionNonlinearity θ u` for `1 ≤ u`. -/
@[simp, grind =]
theorem stdIgnitionNonlinearity_of_one_le {θ u : ℝ} (hu : 1 ≤ u) :
    stdIgnitionNonlinearity θ u = 0 := by
  simp [stdIgnitionNonlinearity, max_eq_left (sub_nonpos.2 hu)]

/-- Nonnegativity of `stdIgnitionNonlinearity`. -/
theorem stdIgnitionNonlinearity_nonneg (θ u : ℝ) : 0 ≤ stdIgnitionNonlinearity θ u :=
  mul_nonneg (le_max_left 0 _) (le_max_left 0 _)

/-- Explicit polynomial formula for `stdIgnitionNonlinearity θ u` on `Icc θ 1`. -/
theorem stdIgnitionNonlinearity_eq_mul_of_mem_Icc {θ u : ℝ} (hu0 : θ ≤ u) (hu1 : u ≤ 1) :
    stdIgnitionNonlinearity θ u = (u - θ) * (1 - u) := by
  rw [stdIgnitionNonlinearity_def, max_eq_right (sub_nonneg.2 hu0),
    max_eq_right (sub_nonneg.2 hu1)]

/-- `stdIgnitionNonlinearity θ` satisfies `IsIgnitionNonlinearity θ` whenever `0 < θ < 1`. -/
theorem isIgnitionNonlinearity_std {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IsIgnitionNonlinearity θ (stdIgnitionNonlinearity θ) := by
  refine ⟨hθ0, hθ1, stdIgnitionNonlinearity_one θ, fun u hu ↦ stdIgnitionNonlinearity_of_le hu,
    fun u hu0 hu1 ↦ ?_⟩
  rw [stdIgnitionNonlinearity_eq_mul_of_mem_Icc hu0.le hu1.le]
  exact mul_pos (sub_pos.2 hu0) (sub_pos.2 hu1)

/-- Continuity of `stdIgnitionNonlinearity θ` on `ℝ`. -/
theorem continuous_stdIgnitionNonlinearity (θ : ℝ) :
    Continuous (stdIgnitionNonlinearity θ) := by
  change Continuous (fun u : ℝ ↦ max 0 (u - θ) * max 0 (1 - u))
  fun_prop

end Ignition

end PaperLib.NonlocalCombustion
