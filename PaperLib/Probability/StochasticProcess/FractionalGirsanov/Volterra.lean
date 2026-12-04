module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Riemann–Liouville Fractional Calculus and Volterra Kernel Inversion

Analytic infrastructure for Riemann–Liouville fractional integration and explicit left inversion
of the power-law Volterra kernel $(r - \theta)^{H - 1/2}$ ($H \in (0, 1)$):

1. **Riemann–Liouville operators & semigroup law**: `ProbabilityTheory.rlIntegral`,
   `ProbabilityTheory.rlIntegralNeg`, `ProbabilityTheory.integral_rpow_mul_rpow_eq_gamma`,
   and `ProbabilityTheory.rlIntegral_rlIntegral`.
2. **Smooth-drift Volterra inversion**: `ProbabilityTheory.rlDriftDensity`,
   `ProbabilityTheory.lemKRhoConst`, `ProbabilityTheory.integral_volterra_rlDriftDensity`,
   `ProbabilityTheory.memLp_indicator_rlDriftDensity`, and
   `ProbabilityTheory.integral_sq_rlDriftDensity_le`.
3. **Constant-shift Volterra inversion**: `ProbabilityTheory.constShiftDensity`,
   `ProbabilityTheory.integral_volterra_constShiftDensity`,
   `ProbabilityTheory.memLp_indicator_constShiftDensity`,
   `ProbabilityTheory.integral_sq_constShiftDensity_le_of_le_half`, and
   `ProbabilityTheory.integral_sq_constShiftDensity_le`.

## Main declarations

* `ProbabilityTheory.rlIntegral`, `ProbabilityTheory.rlIntegralNeg`,
  `ProbabilityTheory.integral_rpow_mul_rpow_eq_gamma`, `ProbabilityTheory.rlIntegral_rlIntegral`.
* `ProbabilityTheory.rlDriftDensity`, `ProbabilityTheory.lemKRhoConst`,
  `ProbabilityTheory.integral_volterra_rlDriftDensity`,
  `ProbabilityTheory.memLp_indicator_rlDriftDensity`,
  `ProbabilityTheory.integral_sq_rlDriftDensity_le`,
  `ProbabilityTheory.rlDriftDensity_linear_witness`.
* `ProbabilityTheory.constShiftDensity`, `ProbabilityTheory.integral_volterra_constShiftDensity`,
  `ProbabilityTheory.memLp_indicator_constShiftDensity`,
  `ProbabilityTheory.integral_sq_constShiftDensity_le_of_le_half`,
  `ProbabilityTheory.integral_sq_constShiftDensity_le`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

/-- Riemann–Liouville fractional integral of order `α > 0` with basepoint `s`:
`I_{s+}^α f(r) = Γ(α)⁻¹ ∫_s^r (r - θ)^{α - 1} f(θ) dθ`. -/
def rlIntegral (s α : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ θ in s..r, (r - θ) ^ (α - 1) * f θ

/-- Negative-order Riemann–Liouville operator (`α ∈ (-1, 0]`) with basepoint `s`:
`I_{s+}^α f(r) = Γ(1 + α)⁻¹ ∫_s^r (r - θ)^α f'(θ) dθ`. -/
def rlIntegralNeg (s α : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (Real.Gamma (1 + α))⁻¹ * ∫ θ in s..r, (r - θ) ^ α * deriv f θ

/-- Definitional unfolding of `ProbabilityTheory.rlIntegral`. -/
theorem rlIntegral_def (s α : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    rlIntegral s α f r = (Real.Gamma α)⁻¹ * ∫ θ in s..r, (r - θ) ^ (α - 1) * f θ := by rfl

/-- Definitional unfolding of `ProbabilityTheory.rlIntegralNeg`. -/
theorem rlIntegralNeg_def (s α : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    rlIntegralNeg s α f r = (Real.Gamma (1 + α))⁻¹ * ∫ θ in s..r, (r - θ) ^ α * deriv f θ := by
  rfl

/-- At `r = s`, `rlIntegral s α f s = 0`. -/
@[simp] theorem rlIntegral_self (s α : ℝ) (f : ℝ → ℝ) : rlIntegral s α f s = 0 := by
  simp [rlIntegral]

/-- At `r = s`, `rlIntegralNeg s α f s = 0`. -/
@[simp] theorem rlIntegralNeg_self (s α : ℝ) (f : ℝ → ℝ) : rlIntegralNeg s α f s = 0 := by
  simp [rlIntegralNeg]

private lemma ae_ite_lt_eq_indicator_Ioc {s r θ : ℝ} (g : ℝ → ℝ) :
    (fun u ↦ if u < θ then g u else 0) =ᵐ[volume.restrict (Ioc s r)] (Ioc s θ).indicator g := by
  have hne : ∀ᵐ u ∂volume.restrict (Ioc s r), u ≠ θ := by
    rw [ae_iff]
    exact measure_mono_null (show {u | ¬u ≠ θ} ⊆ {θ} from fun _ h ↦ by simpa using h) (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hne'
  by_cases hlt : u < θ
  · have hm : u ∈ Ioc s θ := ⟨hu.1, hlt.le⟩; simp [hlt, Set.indicator_of_mem hm]
  · have hnot : u ∉ Ioc s θ := fun h ↦ hlt (lt_of_le_of_ne h.2 hne')
    simp [hlt, Set.indicator_of_notMem hnot]

private lemma integral_Ioc_ite_lt {s r θ : ℝ} (hθ : θ ∈ Ioc s r) (g : ℝ → ℝ) :
    ∫ u in Ioc s r, (if u < θ then g u else 0) = ∫ u in s..θ, g u := by
  rw [integral_congr_ae (ae_ite_lt_eq_indicator_Ioc g), integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left
      (Ioc_subset_Ioc_right hθ.2), ← intervalIntegral.integral_of_le hθ.1.le]

private lemma memLp_indicator_iff_integrableOn_sq {s t : ℝ} {f : ℝ → ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioc s t))) :
    MemLp (Set.indicator (Ioc s t) f) 2 volume ↔
      IntegrableOn (fun x ↦ (f x) ^ 2) (Ioc s t) volume := by
  rw [memLp_two_iff_integrable_sq ((aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hm),
    show (fun x ↦ (Set.indicator (Ioc s t) f x) ^ 2) =
      Set.indicator (Ioc s t) (fun x ↦ (f x) ^ 2) by ext x; by_cases hx : x ∈ Ioc s t <;> simp [hx],
    integrable_indicator_iff measurableSet_Ioc]

private lemma rpow_half_sub_sq {x H : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 2 - H)) ^ 2 = x ^ ((2 - 2 * H) - 1) := by
  rw [← Real.rpow_two (x ^ (1 / 2 - H)), ← Real.rpow_mul hx]; congr 1; ring

private lemma intervalIntegrable_rpow_sub_left {a b α : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun u ↦ (b - u) ^ (α - 1)) volume a b := by
  simpa only [sub_zero, sub_sub_cancel] using
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) (by linarith)).comp_sub_left
      b).symm

private lemma intervalIntegrable_rpow_sub_right {a b β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (fun u ↦ (u - a) ^ (β - 1)) volume a b := by
  simpa only [zero_add, sub_add_cancel] using
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) (by linarith)).comp_sub_right a

private lemma integrableOn_rpow_sub_right {a b β : ℝ} (hab : a ≤ b) (hβ : 0 < β) :
    IntegrableOn (fun u ↦ (u - a) ^ (β - 1)) (Ioc a b) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (intervalIntegrable_rpow_sub_right hβ)

private lemma intervalIntegrable_rpow_mul_rpow {s r α β : ℝ} (hsr : s < r)
    (hα : 0 < α) (hβ : 0 < β) :
    IntervalIntegrable (fun u ↦ (r - u) ^ (α - 1) * (u - s) ^ (β - 1)) volume s r := by
  let m := (s + r) / 2; have hsm : s < m := by dsimp [m]; linarith
  have hmr : m < r := by dsimp [m]; linarith
  exact ((intervalIntegrable_rpow_sub_right hβ).continuousOn_mul <| by
    rw [uIcc_of_le hsm.le]; exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun _ hu ↦ Or.inl (by linarith [hu.2, hmr])).trans <|
    (intervalIntegrable_rpow_sub_left hα).mul_continuousOn <| by
      rw [uIcc_of_le hmr.le]; exact ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
        fun _ hu ↦ Or.inl (by linarith [hu.1, hsm])

private lemma integral_rpow_sub_left {s r α : ℝ} (hα : 0 < α) :
    ∫ θ in s..r, (r - θ) ^ (α - 1) = (r - s) ^ α / α := by
  rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (α - 1)) r, sub_self,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma integral_rpow_sub_right {s r β : ℝ} (hβ : 0 < β) :
    ∫ θ in s..r, (θ - s) ^ (β - 1) = (r - s) ^ β / β := by
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (β - 1)) s, sub_self,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]

/-- **Beta–Gamma convolution identity**: for `α > 0`, `β > 0`, and `s < r`,
`∫ u in s..r, (r - u)^{α - 1} (u - s)^{β - 1} du = (Γ(α) Γ(β) / Γ(α + β)) (r - s)^{α + β - 1}`. -/
theorem integral_rpow_mul_rpow_eq_gamma {s r α β : ℝ} (hsr : s < r) (hα : 0 < α) (hβ : 0 < β) :
    ∫ u in s..r, (r - u) ^ (α - 1) * (u - s) ^ (β - 1) =
      (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) * (r - s) ^ (α + β - 1) := by
  have hpos := sub_pos.mpr hsr
  have h1 := intervalIntegral.integral_comp_sub_right
    (fun x ↦ (r - s - x) ^ (α - 1) * x ^ (β - 1)) s (a := s) (b := r)
  simp only [sub_self, sub_sub_sub_cancel_right] at h1
  rw [h1, intervalIntegral.integral_congr (g := fun x ↦ x ^ (β - 1) * (r - s - x) ^ (α - 1))
    fun _ _ ↦ mul_comm _ _]
  refine Complex.ofReal_injective ?_; rw [← intervalIntegral.integral_ofReal]
  have hcongr : (∫ x in (0 : ℝ)..(r - s), ((x ^ (β - 1) * (r - s - x) ^ (α - 1) : ℝ) : ℂ)) =
      ∫ x in (0 : ℝ)..(r - s),
        (x : ℂ) ^ ((β : ℂ) - 1) * (((r - s : ℝ) : ℂ) - x) ^ ((α : ℂ) - 1) := by
    rw [intervalIntegral.integral_of_le hpos.le, intervalIntegral.integral_of_le hpos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦ ?_
    push_cast; rw [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
    push_cast; rfl
  rw [hcongr, Complex.betaIntegral_scaled (β : ℂ) (α : ℂ) hpos,
    Complex.betaIntegral_eq_Gamma_mul_div (β : ℂ) (α : ℂ) (by simpa using hβ) (by simpa using hα),
    show (((r - s : ℝ) : ℂ)) ^ ((β : ℂ) + (α : ℂ) - 1) = (((r - s) ^ (α + β - 1) : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow hpos.le]; congr 1; push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, add_comm β α]; push_cast; ring

private lemma integrable_uncurry_rlSemigroup {s r α β : ℝ} {f : ℝ → ℝ}
    (hsr : s < r) (hα : 0 < α) (hβ : 0 < β) (hf : ContinuousOn f (Icc s r)) :
    Integrable (Function.uncurry fun θ u : ℝ ↦
      if u < θ then (r - θ) ^ (α - 1) * ((θ - u) ^ (β - 1) * f u) else 0)
      ((volume.restrict (Ioc s r)).prod (volume.restrict (Ioc s r))) := by
  let μ := volume.restrict (Ioc s r)
  let F : ℝ × ℝ → ℝ := Function.uncurry fun θ u : ℝ ↦
    if u < θ then (r - θ) ^ (α - 1) * ((θ - u) ^ (β - 1) * f u) else 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hMnn := le_trans (norm_nonneg (f s)) (hM s ⟨le_rfl, hsr.le⟩)
  have hF_ae : AEStronglyMeasurable F (μ.prod μ) :=
    ((((measurable_const (a := r)).sub measurable_fst).pow_const (α - 1)).aestronglyMeasurable.mul
      (((measurable_fst.sub measurable_snd).pow_const (β - 1)).aestronglyMeasurable.mul
        ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).comp_snd)).indicator
      (measurableSet_lt measurable_snd measurable_fst) |>.congr
      (ae_of_all _ fun _ ↦ by simp [F, Set.indicator, Function.uncurry])
  rw [integrable_prod_iff hF_ae]
  have hinner : ∀ θ ∈ Ioc s r, Integrable (fun u ↦ F (θ, u)) μ := fun θ hθ ↦
    ((integrable_indicator_iff measurableSet_Ioc).mpr <|
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.1.le).mp <|
        ((intervalIntegrable_rpow_sub_left hβ).mul_continuousOn
          (by rw [uIcc_of_le hθ.1.le]; exact hf.mono (Icc_subset_Icc_right hθ.2))).const_mul
          ((r - θ) ^ (α - 1))).mono_measure Measure.restrict_le_self
      |>.congr (ae_ite_lt_eq_indicator_Ioc _).symm
  refine ⟨ae_restrict_of_forall_mem measurableSet_Ioc hinner,
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hsr.le).mp
      (intervalIntegrable_rpow_mul_rpow hsr hα (by linarith : 0 < β + 1))).const_mul (M / β)).mono'
      hF_ae.norm.integral_prod_right' ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hbound : ∀ᵐ u ∂μ, ‖F (θ, u)‖ ≤
      (Ioc s θ).indicator (fun u ↦ M * (r - θ) ^ (α - 1) * (θ - u) ^ (β - 1)) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    by_cases hlt : u < θ
    · have hm : u ∈ Ioc s θ := ⟨hu.1, hlt.le⟩; rw [Set.indicator_of_mem hm]
      simp only [F, Function.uncurry_apply_pair, hlt, ↓reduceIte, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hθ.2) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _)]
      have hnn := mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hθ.2) (α - 1))
        (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) (β - 1))
      nlinarith [hM u (Set.Ioc_subset_Icc_self hu)]
    · simp only [F, Function.uncurry_apply_pair, hlt, ↓reduceIte, norm_zero]
      exact Set.indicator_nonneg (s := Ioc s θ) (fun u hu' ↦ mul_nonneg (mul_nonneg hMnn
        (Real.rpow_nonneg (sub_nonneg.mpr hθ.2) _)) (Real.rpow_nonneg (sub_nonneg.mpr hu'.2) _)) u
  have hint_rhs : Integrable
      ((Ioc s θ).indicator (fun u ↦ M * (r - θ) ^ (α - 1) * (θ - u) ^ (β - 1))) μ :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr <|
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.1.le).mp
        ((intervalIntegrable_rpow_sub_left (a := s) (b := θ) hβ).const_mul _)).mono_measure
      Measure.restrict_le_self
  calc ∫ u, ‖F (θ, u)‖ ∂μ
      ≤ ∫ u, (Ioc s θ).indicator (fun u ↦ M * (r - θ) ^ (α - 1) * (θ - u) ^ (β - 1)) u ∂μ :=
        integral_mono_ae (hinner θ hθ).norm hint_rhs hbound
    _ = M * (r - θ) ^ (α - 1) * ∫ u in s..θ, (θ - u) ^ (β - 1) := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hθ.2),
          ← intervalIntegral.integral_of_le hθ.1.le, intervalIntegral.integral_const_mul]
    _ = (M / β) * ((r - θ) ^ (α - 1) * (θ - s) ^ ((β + 1) - 1)) := by
        rw [integral_rpow_sub_left hβ, add_sub_cancel_right]; ring

/-- **Semigroup property of Riemann–Liouville fractional integrals**: for `α > 0`, `β > 0`,
`s ≤ r`, and `f` continuous on `[s, r]`, `I_{s+}^α (I_{s+}^β f)(r) = I_{s+}^{α + β} f(r)`. -/
theorem rlIntegral_rlIntegral {s r α β : ℝ} {f : ℝ → ℝ} (hsr : s ≤ r)
    (hα : 0 < α) (hβ : 0 < β) (hf : ContinuousOn f (Icc s r)) :
    rlIntegral s α (rlIntegral s β f) r = rlIntegral s (α + β) f r := by
  rcases hsr.eq_or_lt with rfl | hsr
  · simp
  let μ := volume.restrict (Ioc s r)
  let F : ℝ → ℝ → ℝ := fun θ u ↦
    if u < θ then (r - θ) ^ (α - 1) * ((θ - u) ^ (β - 1) * f u) else 0
  have hGa := (Real.Gamma_pos_of_pos hα).ne'; have hGb := (Real.Gamma_pos_of_pos hβ).ne'
  have hGab := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hlhs : ∫ θ in Ioc s r, ∫ u in Ioc s r, F θ u =
      Real.Gamma β * ∫ θ in s..r, (r - θ) ^ (α - 1) * rlIntegral s β f θ := by
    rw [intervalIntegral.integral_of_le hsr.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    rw [integral_Ioc_ite_lt hθ, intervalIntegral.integral_const_mul, rlIntegral_def]
    field_simp [hGb]
  have hrhs : ∫ u in Ioc s r, ∫ θ in Ioc s r, F θ u =
      (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) *
        ∫ u in s..r, (r - u) ^ (α + β - 1) * f u := by
    rw [intervalIntegral.integral_of_le hsr.le, ← integral_const_mul]
    have hne : ∀ᵐ u ∂μ, u ≠ r := by
      rw [ae_iff]; exact measure_mono_null (show {u | ¬u ≠ r} ⊆ {r} from fun _ h ↦ by simpa using h)
        (by simp [μ])
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hne'
    have hur := lt_of_le_of_ne hu.2 hne'
    have hEq : (fun θ ↦ F θ u) =ᵐ[μ]
        (Ioc u r).indicator (fun θ ↦ (r - θ) ^ (α - 1) * ((θ - u) ^ (β - 1) * f u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      by_cases hlt : u < θ
      · have hm : θ ∈ Ioc u r := ⟨hlt, hθ.2⟩; simp [F, hlt, Set.indicator_of_mem hm]
      · simp [F, hlt]
    rw [integral_congr_ae hEq, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left
        (Ioc_subset_Ioc_left hu.1.le), ← intervalIntegral.integral_of_le hur.le,
      show (∫ θ in u..r, (r - θ) ^ (α - 1) * ((θ - u) ^ (β - 1) * f u)) =
        (∫ θ in u..r, (r - θ) ^ (α - 1) * (θ - u) ^ (β - 1)) * f u by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      integral_rpow_mul_rpow_eq_gamma hur hα hβ]; ring
  have hswap := integral_integral_swap (integrable_uncurry_rlSemigroup hsr hα hβ hf)
  rw [hlhs, hrhs] at hswap; rw [rlIntegral_def, rlIntegral_def]
  have hmul := congrArg (fun x ↦ (Real.Gamma α * Real.Gamma β)⁻¹ * x) hswap
  field_simp [hGa, hGb, hGab] at hmul ⊢; linarith

/-! ### Volterra Kernel Inversion for Smooth Drifts -/

/-- Inverse Volterra density for a `C²` drift `w` vanishing at `s` with Hurst index `H ∈ (0, 1)`. -/
def rlDriftDensity (H s : ℝ) (w : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ *
    (deriv w s * (θ - s) ^ (1 / 2 - H) +
      ∫ u in s..θ, (θ - u) ^ (1 / 2 - H) * deriv (deriv w) u)

/-- Definitional unfolding of `ProbabilityTheory.rlDriftDensity`. -/
theorem rlDriftDensity_def (H s : ℝ) (w : ℝ → ℝ) (θ : ℝ) :
    rlDriftDensity H s w θ =
      (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ *
        (deriv w s * (θ - s) ^ (1 / 2 - H) +
          ∫ u in s..θ, (θ - u) ^ (1 / 2 - H) * deriv (deriv w) u) := by rfl

/-- Constant `b_H = (1 / (4 (1 - H))) (Γ(H + 1/2) Γ(3/2 - H))⁻²` for Hurst index `H ∈ (0, 1)`. -/
def lemKRhoConst (H : ℝ) : ℝ :=
  (1 / (4 * (1 - H))) * (1 / (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.lemKRhoConst`. -/
theorem lemKRhoConst_def (H : ℝ) :
    lemKRhoConst H =
      (1 / (4 * (1 - H))) * (1 / (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))) ^ 2 := by rfl

/-- `lemKRhoConst H` is strictly positive for `H ∈ (0, 1)`. -/
theorem lemKRhoConst_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) : 0 < lemKRhoConst H := by
  rw [lemKRhoConst_def]
  have h1 := Real.Gamma_pos_of_pos (show 0 < H + 1 / 2 by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < 3 / 2 - H by linarith)
  have h3 : 0 < 1 - H := by linarith
  positivity

/-- **Volterra kernel inversion for smooth drifts**: for `H ∈ (0, 1)`, `s ≤ t`, and `w` which is
`C²` on `[s, t]` with `w s = 0`, `∫ θ in s..r, (r - θ)^{H - 1/2} * rlDriftDensity H s w θ = w r`
for every `r ∈ [s, t]`. -/
theorem integral_volterra_rlDriftDensity {H s t r : ℝ} {w : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hr : r ∈ Icc s t) (hws : w s = 0)
    (hw_diff : ∀ u ∈ Icc s t, DifferentiableAt ℝ w u)
    (hw'_diff : ∀ u ∈ Icc s t, DifferentiableAt ℝ (deriv w) u)
    (hw''_cont : ContinuousOn (deriv (deriv w)) (Icc s t)) :
    ∫ θ in s..r, (r - θ) ^ (H - 1 / 2) * rlDriftDensity H s w θ = w r := by
  rcases hr.1.eq_or_lt with rfl | hsr
  · simp [hws]
  let α := H + 1 / 2; let β := 3 / 2 - H
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hGa := (Real.Gamma_pos_of_pos hα).ne'; have hGb := (Real.Gamma_pos_of_pos hβ).ne'
  have hαβ : α + β = 2 := by dsimp [α, β]; ring
  have hw''_sr := hw''_cont.mono (Icc_subset_Icc_right hr.2)
  have hterm1 : IntervalIntegrable
      (fun θ ↦ (r - θ) ^ (α - 1) * (deriv w s * (θ - s) ^ (β - 1))) volume s r := by
    simpa [mul_left_comm] using (intervalIntegrable_rpow_mul_rpow hsr hα hβ).const_mul (deriv w s)
  have hterm2 : IntervalIntegrable
      (fun θ ↦ (r - θ) ^ (α - 1) * ∫ u in s..θ, (θ - u) ^ (β - 1) * deriv (deriv w) u)
      volume s r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsr.le).mpr <|
      (integrable_uncurry_rlSemigroup hsr hα hβ hw''_sr).integral_prod_left.congr <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        dsimp only [Function.uncurry]
        rw [integral_Ioc_ite_lt hθ, intervalIntegral.integral_const_mul]
  have hsplit : (∫ θ in s..r, (r - θ) ^ (H - 1 / 2) * rlDriftDensity H s w θ) =
      (Real.Gamma α * Real.Gamma β)⁻¹ *
        ((∫ θ in s..r, (r - θ) ^ (α - 1) * (deriv w s * (θ - s) ^ (β - 1))) +
         (∫ θ in s..r, (r - θ) ^ (α - 1) *
           ∫ u in s..θ, (θ - u) ^ (β - 1) * deriv (deriv w) u)) := by
    rw [← intervalIntegral.integral_add hterm1 hterm2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      rw [rlDriftDensity_def, show H - 1 / 2 = α - 1 by dsimp [α]; ring,
        show 1 / 2 - H = β - 1 by dsimp [β]; ring]; ring
  have hI1 : ∫ θ in s..r, (r - θ) ^ (α - 1) * (deriv w s * (θ - s) ^ (β - 1)) =
      deriv w s * (Real.Gamma α * Real.Gamma β * (r - s)) := by
    rw [show (fun θ ↦ (r - θ) ^ (α - 1) * (deriv w s * (θ - s) ^ (β - 1))) =
      fun θ ↦ deriv w s * ((r - θ) ^ (α - 1) * (θ - s) ^ (β - 1)) by ext _; ring,
      intervalIntegral.integral_const_mul, integral_rpow_mul_rpow_eq_gamma hsr hα hβ,
      hαβ, Real.Gamma_two, div_one]; norm_num
  have hI2 : ∫ θ in s..r, (r - θ) ^ (α - 1) *
        ∫ u in s..θ, (θ - u) ^ (β - 1) * deriv (deriv w) u =
      Real.Gamma α * Real.Gamma β * ∫ u in s..r, (r - u) * deriv (deriv w) u := by
    have hsemi := rlIntegral_rlIntegral hsr.le hα hβ hw''_sr
    rw [rlIntegral_def, rlIntegral_def, hαβ, Real.Gamma_two, inv_one, one_mul,
      show (∫ θ in s..r, (r - θ) ^ (α - 1) * rlIntegral s β (deriv (deriv w)) θ) =
        (Real.Gamma β)⁻¹ * ∫ θ in s..r, (r - θ) ^ (α - 1) *
          ∫ u in s..θ, (θ - u) ^ (β - 1) * deriv (deriv w) u by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by rw [rlIntegral_def]; ring,
      show (∫ u in s..r, (r - u) ^ ((2 : ℝ) - 1) * deriv (deriv w) u) =
        ∫ u in s..r, (r - u) * deriv (deriv w) u from
        intervalIntegral.integral_congr fun _ _ ↦ by norm_num] at hsemi
    have hmul := congrArg (fun x ↦ Real.Gamma α * Real.Gamma β * x) hsemi
    field_simp [hGa, hGb] at hmul ⊢; linarith
  have hftc : ∫ u in s..r, (r - u) * deriv (deriv w) u = w r - deriv w s * (r - s) := by
    have hderiv : ∀ u ∈ uIcc s r,
        HasDerivAt (fun x ↦ w x + (r - x) * deriv w x) ((r - u) * deriv (deriv w) u) u :=
      fun u hu ↦ by
        rw [uIcc_of_le hsr.le] at hu; have hu_st := Icc_subset_Icc_right hr.2 hu
        have h2 : HasDerivAt (fun x ↦ r - x) (-1) u := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id u).const_sub r
        convert (hw_diff u hu_st).hasDerivAt.add (h2.mul (hw'_diff u hu_st).hasDerivAt) using 1
        ring
    have hint : IntervalIntegrable (fun u ↦ (r - u) * deriv (deriv w) u) volume s r :=
      ((continuousOn_const.sub continuousOn_id).mul (by rwa [uIcc_of_le hsr.le])).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [sub_self, zero_mul, add_zero, hws, zero_add]; ring
  rw [hsplit, hI1, hI2, hftc]; field_simp [hGa, hGb]; ring

private lemma aestronglyMeasurable_rlDriftDensity {H s t : ℝ} {w : ℝ → ℝ}
    (hH1 : H < 1) (hst : s ≤ t) (hw''_cont : ContinuousOn (deriv (deriv w)) (Icc s t)) :
    AEStronglyMeasurable (rlDriftDensity H s w) (volume.restrict (Ioc s t)) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp [Measure.restrict_empty]
  have hInt_ae : AEStronglyMeasurable
      (fun θ ↦ ∫ u in s..θ, (θ - u) ^ (1 / 2 - H) * deriv (deriv w) u)
      (volume.restrict (Ioc s t)) := by
    refine (integrable_uncurry_rlSemigroup hst (show (0 : ℝ) < 1 by norm_num)
      (by linarith : 0 < 3 / 2 - H) hw''_cont).integral_prod_left.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    dsimp only [Function.uncurry]; rw [integral_Ioc_ite_lt hθ]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [sub_self, Real.rpow_zero, one_mul]; congr 2; ring
  have h1 : AEStronglyMeasurable (fun θ ↦ deriv w s * (θ - s) ^ (1 / 2 - H))
      (volume.restrict (Ioc s t)) :=
    (measurable_const.mul ((measurable_id.sub measurable_const).pow_const _)).aestronglyMeasurable
  exact (h1.add hInt_ae).const_mul _

private lemma rlDriftDensity_sq_bound_pointwise {H s t θ : ℝ} {w : ℝ → ℝ}
    (hH1 : H < 1) (hθ : θ ∈ Ioc s t) (hw''_cont : ContinuousOn (deriv (deriv w)) (Icc s t)) :
    (rlDriftDensity H s w θ) ^ 2 ≤
      2 * (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ ^ 2 *
        ((deriv w s) ^ 2 * (θ - s) ^ ((2 - 2 * H) - 1) +
          ((θ - s) ^ ((3 - 2 * H) - 1) / (2 - 2 * H)) * ∫ u in s..t, (deriv (deriv w) u) ^ 2) := by
  let κ := (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹
  let A := deriv w s * (θ - s) ^ (1 / 2 - H)
  let B := ∫ u in s..θ, (θ - u) ^ (1 / 2 - H) * deriv (deriv w) u
  have hθs := sub_pos.mpr hθ.1
  have hAB : (rlDriftDensity H s w θ) ^ 2 ≤ 2 * κ ^ 2 * (A ^ 2 + B ^ 2) := by
    rw [rlDriftDensity_def]
    nlinarith [sq_nonneg (A - B), sq_nonneg κ, show (κ * (A + B)) ^ 2 = κ ^ 2 * (A + B) ^ 2 by ring]
  have hA : A ^ 2 = (deriv w s) ^ 2 * (θ - s) ^ ((2 - 2 * H) - 1) := by
    dsimp [A]; rw [mul_pow, rpow_half_sub_sq hθs.le]
  have hB : B ^ 2 ≤ ((θ - s) ^ ((3 - 2 * H) - 1) / (2 - 2 * H)) *
      ∫ u in s..t, (deriv (deriv w) u) ^ 2 := by
    let φ : ℝ → ℝ := fun u ↦ (θ - u) ^ (1 / 2 - H); let ψ := deriv (deriv w)
    have hφ2 : IntervalIntegrable (fun u ↦ (φ u) ^ 2) volume s θ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.1.le).mpr <|
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.1.le).mp
          (intervalIntegrable_rpow_sub_left (by linarith : 0 < 2 - 2 * H))).congr_fun
          (fun _ hu ↦ (rpow_half_sub_sq (sub_nonneg.mpr hu.2)).symm) measurableSet_Ioc
    have hψ2 : IntervalIntegrable (fun u ↦ (ψ u) ^ 2) volume s θ :=
      ((hw''_cont.mono (Icc_subset_Icc_right hθ.2)).pow 2).intervalIntegrable_of_Icc
        (μ := volume) hθ.1.le
    have hφ : IntervalIntegrable φ volume s θ := by
      have h1 := intervalIntegrable_rpow_sub_left (a := s) (b := θ) (by linarith : 0 < 3 / 2 - H)
      have hEq : (fun u ↦ (θ - u) ^ ((3 / 2 - H) - 1)) = φ := by ext _; dsimp [φ]; congr 1; ring
      rwa [hEq] at h1
    have hφψ := hφ.mul_continuousOn (by
      rw [uIcc_of_le hθ.1.le]; exact hw''_cont.mono (Icc_subset_Icc_right hθ.2))
    let Iφ := ∫ u in s..θ, (φ u) ^ 2
    have hIφ_eq : Iφ = (θ - s) ^ ((3 - 2 * H) - 1) / (2 - 2 * H) := by
      have hcongr : Iφ = ∫ u in s..θ, (θ - u) ^ ((2 - 2 * H) - 1) := by
        dsimp only [Iφ]
        rw [intervalIntegral.integral_of_le hθ.1.le, intervalIntegral.integral_of_le hθ.1.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ hu ↦
          rpow_half_sub_sq (sub_nonneg.mpr hu.2)
      rw [hcongr, integral_rpow_sub_left (by linarith)]; congr 2; ring
    have hIφ_pos : 0 < Iφ := by
      rw [hIφ_eq]; exact div_pos (Real.rpow_pos_of_pos hθs _) (by linarith)
    have hdisc : 0 ≤ ∫ u in s..θ, (B * φ u - Iφ * ψ u) ^ 2 :=
      intervalIntegral.integral_nonneg hθ.1.le fun _ _ ↦ sq_nonneg _
    have hexp : ∫ u in s..θ, (B * φ u - Iφ * ψ u) ^ 2 =
        B ^ 2 * Iφ - 2 * B * Iφ * B + Iφ ^ 2 * ∫ u in s..θ, (ψ u) ^ 2 := by
      have hsub : IntervalIntegrable (fun u ↦ B ^ 2 * (φ u) ^ 2 - 2 * B * Iφ * (φ u * ψ u))
          volume s θ := (hφ2.const_mul _).sub (hφψ.const_mul _)
      rw [show (fun u ↦ (B * φ u - Iφ * ψ u) ^ 2) = fun u ↦
          (B ^ 2 * (φ u) ^ 2 - 2 * B * Iφ * (φ u * ψ u)) + Iφ ^ 2 * (ψ u) ^ 2 by ext _; ring,
        intervalIntegral.integral_add hsub (hψ2.const_mul _),
        intervalIntegral.integral_sub (hφ2.const_mul _) (hφψ.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hIψ : ∫ u in s..θ, (ψ u) ^ 2 ≤ ∫ u in s..t, (ψ u) ^ 2 := by
      rw [intervalIntegral.integral_of_le hθ.1.le,
        intervalIntegral.integral_of_le (hθ.1.le.trans hθ.2)]
      have hw2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (hθ.1.le.trans hθ.2)).mp
        ((hw''_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) (hθ.1.le.trans hθ.2))
      exact setIntegral_mono_set hw2 (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hθ.2))
    exact (show B ^ 2 ≤ Iφ * ∫ u in s..θ, (ψ u) ^ 2 by nlinarith).trans
      (by rw [← hIφ_eq]; exact mul_le_mul_of_nonneg_left hIψ hIφ_pos.le)
  exact hAB.trans (mul_le_mul_of_nonneg_left (by rw [hA]; exact add_le_add_right hB _)
    (by positivity))

/-- Square-integrability of `Set.indicator (Ioc s t) (rlDriftDensity H s w)` on `ℝ`. -/
theorem memLp_indicator_rlDriftDensity {H s t : ℝ} {w : ℝ → ℝ}
    (hH1 : H < 1) (hst : s ≤ t) (hw''_cont : ContinuousOn (deriv (deriv w)) (Icc s t)) :
    MemLp (Set.indicator (Ioc s t) (rlDriftDensity H s w)) 2 volume := by
  have hm := aestronglyMeasurable_rlDriftDensity hH1 hst hw''_cont
  rw [memLp_indicator_iff_integrableOn_sq hm]
  let C₁ := 2 * (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ ^ 2
  let I₂ := ∫ u in s..t, (deriv (deriv w) u) ^ 2
  refine ((((integrableOn_rpow_sub_right hst (by linarith : 0 < 2 - 2 * H)).const_mul
      ((deriv w s) ^ 2)).add (((integrableOn_rpow_sub_right hst
      (by linarith : 0 < 3 - 2 * H)).div_const (2 - 2 * H)).mul_const I₂)).const_mul C₁).mono'
      (hm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with _ hθ
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact rlDriftDensity_sq_bound_pointwise hH1 hθ hw''_cont

/-- **Explicit $L^2$ energy bound for smooth Volterra drift inversion**: for `H ∈ (0, 1)`, `s ≤ t`,
and `w` which is `C²` on `[s, t]`, `∫ θ in s..t, (rlDriftDensity H s w θ)²` is bounded by
`4 * lemKRhoConst H * ((t - s)^{2 - 2H} (w'(s))² + (t - s)^{3 - 2H} ∫_s^t (w''(u))² du)`. -/
theorem integral_sq_rlDriftDensity_le {H s t : ℝ} {w : ℝ → ℝ}
    (hH1 : H < 1) (hst : s ≤ t) (hw''_cont : ContinuousOn (deriv (deriv w)) (Icc s t)) :
    ∫ θ in s..t, (rlDriftDensity H s w θ) ^ 2 ≤
      4 * lemKRhoConst H *
        ((t - s) ^ (2 - 2 * H) * (deriv w s) ^ 2 +
          (t - s) ^ (3 - 2 * H) * ∫ u in s..t, (deriv (deriv w) u) ^ 2) := by
  let C₁ := 2 * (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ ^ 2
  let I₂ := ∫ u in s..t, (deriv (deriv w) u) ^ 2
  have h1 := (intervalIntegrable_rpow_sub_right (a := s) (b := t)
    (by linarith : 0 < 2 - 2 * H)).const_mul ((deriv w s) ^ 2)
  have h2 := ((intervalIntegrable_rpow_sub_right (a := s) (b := t)
    (by linarith : 0 < 3 - 2 * H)).div_const (2 - 2 * H)).mul_const I₂
  rw [intervalIntegral.integral_of_le hst]
  have hmono := setIntegral_mono_on
    ((memLp_indicator_iff_integrableOn_sq (aestronglyMeasurable_rlDriftDensity hH1 hst
      hw''_cont)).mp (memLp_indicator_rlDriftDensity hH1 hst hw''_cont))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp ((h1.add h2).const_mul C₁))
    measurableSet_Ioc fun _ hθ ↦ rlDriftDensity_sq_bound_pointwise hH1 hθ hw''_cont
  refine hmono.trans ?_
  rw [← intervalIntegral.integral_of_le hst, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    integral_rpow_sub_right (by linarith), integral_rpow_sub_right (by linarith)]
  have ht2 : (t - s) ^ (3 - 2 * H) / (3 - 2 * H) / (2 - 2 * H) * I₂ ≤
      (t - s) ^ (3 - 2 * H) / (2 - 2 * H) * I₂ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_self (Real.rpow_nonneg (sub_nonneg.mpr hst) _) (by linarith)) (by linarith))
      (intervalIntegral.integral_nonneg hst fun _ _ ↦ sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (add_le_add_right ht2 _) (by positivity)).trans_eq ?_
  rw [lemKRhoConst_def]
  have h1H : 1 - H ≠ 0 := by linarith
  dsimp only [C₁, I₂]
  field_simp [h1H]

/-! ### Volterra Kernel Inversion for Constant Shifts -/

/-- Inverse Volterra density producing a constant shift `δ` on `[s, t]` while vanishing before `v`.
-/
def constShiftDensity (H v s δ r : ℝ) : ℝ :=
  (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ * (δ / (s - v)) *
    ((r - v) ^ (1 / 2 - H) - if s < r then (r - s) ^ (1 / 2 - H) else 0)

/-- Definitional unfolding of `ProbabilityTheory.constShiftDensity`. -/
theorem constShiftDensity_def (H v s δ r : ℝ) :
    constShiftDensity H v s δ r =
      (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ * (δ / (s - v)) *
        ((r - v) ^ (1 / 2 - H) - if s < r then (r - s) ^ (1 / 2 - H) else 0) := by rfl

/-- **Volterra kernel inversion for constant shifts**: for `H ∈ (0, 1)`, `v < s`, `r ∈ [s, t]`,
and `δ : ℝ`, `∫ u in v..r, (r - u)^{H - 1/2} * constShiftDensity H v s δ u = δ`. -/
theorem integral_volterra_constShiftDensity {H v s t r δ : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hvs : v < s) (hr : r ∈ Icc s t) :
    ∫ u in v..r, (r - u) ^ (H - 1 / 2) * constShiftDensity H v s δ u = δ := by
  let α := H + 1 / 2; let β := 3 / 2 - H
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hvr := lt_of_lt_of_le hvs hr.1
  have hGa := (Real.Gamma_pos_of_pos hα).ne'; have hGb := (Real.Gamma_pos_of_pos hβ).ne'
  have hαβ : α + β = 2 := by dsimp [α, β]; ring
  have hleft : IntervalIntegrable
      (fun u ↦ (r - u) ^ (α - 1) * if s < u then (u - s) ^ (β - 1) else 0) volume v s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hvs.le).mpr <|
      (integrableOn_zero (s := Ioc v s) (μ := volume)).congr_fun
        (fun _ hu ↦ by simp [not_lt.mpr hu.2]) measurableSet_Ioc
  have hright : IntervalIntegrable
      (fun u ↦ (r - u) ^ (α - 1) * if s < u then (u - s) ^ (β - 1) else 0) volume s r := by
    rcases hr.1.eq_or_lt with rfl | hsr
    · exact IntervalIntegrable.refl
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hsr.le).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsr.le).mp
        (intervalIntegrable_rpow_mul_rpow hsr hα hβ)).congr_fun
        (fun _ hu ↦ by simp [hu.1]) measurableSet_Ioc
  have hpull : (∫ u in v..r, (r - u) ^ (H - 1 / 2) * constShiftDensity H v s δ u) =
      (Real.Gamma α * Real.Gamma β)⁻¹ * (δ / (s - v)) *
        ((∫ u in v..r, (r - u) ^ (α - 1) * (u - v) ^ (β - 1)) -
         (∫ u in v..r, (r - u) ^ (α - 1) * if s < u then (u - s) ^ (β - 1) else 0)) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_rpow_mul_rpow hvr hα hβ)
      (hleft.trans hright), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      rw [constShiftDensity_def, show H - 1 / 2 = α - 1 by dsimp [α]; ring,
        show 1 / 2 - H = β - 1 by dsimp [β]; ring]; ring
  have hI1 : ∫ u in v..r, (r - u) ^ (α - 1) * (u - v) ^ (β - 1) =
      Real.Gamma α * Real.Gamma β * (r - v) := by
    rw [integral_rpow_mul_rpow_eq_gamma hvr hα hβ, hαβ, Real.Gamma_two, div_one]; norm_num
  have hI2 : ∫ u in v..r, (r - u) ^ (α - 1) * (if s < u then (u - s) ^ (β - 1) else 0) =
      Real.Gamma α * Real.Gamma β * (r - s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright,
      show (∫ u in v..s, (r - u) ^ (α - 1) * (if s < u then (u - s) ^ (β - 1) else 0)) = 0 by
        rw [intervalIntegral.integral_of_le hvs.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun _ hu ↦ by simp [not_lt.mpr hu.2], zero_add]
    rcases hr.1.eq_or_lt with rfl | hsr
    · simp
    rw [show (∫ u in s..r, (r - u) ^ (α - 1) * (if s < u then (u - s) ^ (β - 1) else 0)) =
        ∫ u in s..r, (r - u) ^ (α - 1) * (u - s) ^ (β - 1) by
        rw [intervalIntegral.integral_of_le hsr.le, intervalIntegral.integral_of_le hsr.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ hu ↦ by simp [hu.1],
      integral_rpow_mul_rpow_eq_gamma hsr hα hβ, hαβ, Real.Gamma_two, div_one]; norm_num
  rw [hpull, hI1, hI2]; have hsv := (sub_pos.mpr hvs).ne'; field_simp [hGa, hGb, hsv]; ring

private lemma measurable_constShiftDensity (H v s δ : ℝ) :
    Measurable (constShiftDensity H v s δ) := by
  unfold constShiftDensity
  exact measurable_const.mul (((measurable_id.sub measurable_const).pow_const _).sub
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((measurable_id.sub measurable_const).pow_const _) measurable_const))

private lemma constShiftDensity_sq_le_sum {H v s t δ r : ℝ} (hr : r ∈ Ioc v t) :
    (constShiftDensity H v s δ r) ^ 2 ≤
      ((Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ * (δ / (s - v))) ^ 2 *
        ((r - v) ^ ((2 - 2 * H) - 1) +
          (Ioc s t).indicator (fun x ↦ (x - s) ^ ((2 - 2 * H) - 1)) r) := by
  rw [constShiftDensity_def, mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have ha := Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) (1 / 2 - H)
  have hb : 0 ≤ if s < r then (r - s) ^ (1 / 2 - H) else 0 := by
    split_ifs with hsr
    · exact Real.rpow_nonneg (sub_nonneg.mpr hsr.le) _
    · exact le_rfl
  refine (show ((r - v) ^ (1 / 2 - H) - if s < r then (r - s) ^ (1 / 2 - H) else 0) ^ 2 ≤
      ((r - v) ^ (1 / 2 - H)) ^ 2 + (if s < r then (r - s) ^ (1 / 2 - H) else 0) ^ 2 by
      nlinarith [mul_nonneg ha hb]).trans_eq ?_
  rw [rpow_half_sub_sq (sub_nonneg.mpr hr.1.le)]; congr 1; split_ifs with hsr
  · have hm : r ∈ Ioc s t := ⟨hsr, hr.2⟩
    rw [Set.indicator_of_mem hm, rpow_half_sub_sq (sub_nonneg.mpr hsr.le)]
  · have hnot : r ∉ Ioc s t := fun h ↦ hsr h.1; rw [Set.indicator_of_notMem hnot]; norm_num

private lemma constShift_energy_eq {H v s t δ : ℝ} (hH1 : H < 1) (hvs : v < s) :
    ((Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ * (δ / (s - v))) ^ 2 *
      ((t - v) ^ (2 - 2 * H) / (2 - 2 * H)) =
      2 * lemKRhoConst H * δ ^ 2 * (s - v) ^ (-2 : ℝ) * (t - v) ^ (2 - 2 * H) := by
  rw [lemKRhoConst_def]; have h1H : 1 - H ≠ 0 := by linarith
  have hsv : s - v ≠ 0 := (sub_pos.mpr hvs).ne'
  rw [show (s - v) ^ (-2 : ℝ) = ((s - v) ^ 2)⁻¹ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (sub_nonneg.mpr hvs.le),
      Real.rpow_natCast]]
  field_simp [h1H, hsv]; ring

/-- Square-integrability of `Set.indicator (Ioc v t) (constShiftDensity H v s δ)` on `ℝ`. -/
theorem memLp_indicator_constShiftDensity {H v s t δ : ℝ}
    (hH1 : H < 1) (hvs : v < s) (hst : s ≤ t) :
    MemLp (Set.indicator (Ioc v t) (constShiftDensity H v s δ)) 2 volume := by
  rw [memLp_indicator_iff_integrableOn_sq
    (measurable_constShiftDensity H v s δ).aestronglyMeasurable]
  let c := ((Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ * (δ / (s - v))) ^ 2
  have hdom2 : IntegrableOn
      ((Ioc s t).indicator (fun r ↦ (r - s) ^ ((2 - 2 * H) - 1))) (Ioc v t) volume :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_rpow_sub_right hst (by linarith))).mono_measure Measure.restrict_le_self
  refine (((integrableOn_rpow_sub_right (hvs.le.trans hst) (by linarith : 0 < 2 - 2 * H)).add
    hdom2).const_mul c).mono' ((measurable_constShiftDensity H v s δ).pow_const 2
      ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with _ hr
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact constShiftDensity_sq_le_sum hr

/-- **Sharp $L^2$ energy bound for constant-shift Volterra inversion when `H ∈ (0, 1 / 2]`**:
`∫ r in v..t, (constShiftDensity H v s δ r)²` is at most
`2 * lemKRhoConst H * δ² * (s - v)⁻² * (t - v)^{2 - 2H}`. -/
theorem integral_sq_constShiftDensity_le_of_le_half {H v s t δ : ℝ}
    (hH1 : H ≤ 1 / 2) (hvs : v < s) (hst : s ≤ t) :
    ∫ r in v..t, (constShiftDensity H v s δ r) ^ 2 ≤
      2 * lemKRhoConst H * δ ^ 2 * (s - v) ^ (-2 : ℝ) * (t - v) ^ (2 - 2 * H) := by
  let c := ((Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ * (δ / (s - v))) ^ 2
  rw [intervalIntegral.integral_of_le (hvs.le.trans hst)]
  have hmono : ∫ r in Ioc v t, (constShiftDensity H v s δ r) ^ 2 ≤
      ∫ r in Ioc v t, c * (r - v) ^ ((2 - 2 * H) - 1) := by
    refine setIntegral_mono_on
      ((memLp_indicator_iff_integrableOn_sq (measurable_constShiftDensity _ _ _ _
        ).aestronglyMeasurable).mp (memLp_indicator_constShiftDensity (by linarith) hvs hst))
      ((integrableOn_rpow_sub_right (hvs.le.trans hst) (by linarith)).const_mul c)
      measurableSet_Ioc fun r hr ↦ ?_
    rw [constShiftDensity_def, mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← rpow_half_sub_sq (sub_nonneg.mpr hr.1.le)]; split_ifs with hsr
    · exact pow_le_pow_left₀
        (sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hsr.le) (by linarith) (by linarith)))
        (sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr hsr.le) _)) 2
    · rw [sub_zero]
  refine hmono.trans ?_
  rw [← intervalIntegral.integral_of_le (hvs.le.trans hst), intervalIntegral.integral_const_mul,
    integral_rpow_sub_right (by linarith)]
  exact le_of_eq (constShift_energy_eq (by linarith) hvs)

/-- **Uniform $L^2$ energy bound for constant-shift Volterra inversion for all `H ∈ (0, 1)`**:
`∫ r in v..t, (constShiftDensity H v s δ r)²` is at most
`4 * lemKRhoConst H * δ² * (s - v)⁻² * (t - v)^{2 - 2H}`. -/
theorem integral_sq_constShiftDensity_le {H v s t δ : ℝ}
    (hH1 : H < 1) (hvs : v < s) (hst : s ≤ t) :
    ∫ r in v..t, (constShiftDensity H v s δ r) ^ 2 ≤
      4 * lemKRhoConst H * δ ^ 2 * (s - v) ^ (-2 : ℝ) * (t - v) ^ (2 - 2 * H) := by
  let c := ((Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ * (δ / (s - v))) ^ 2
  have hdom1 := integrableOn_rpow_sub_right (hvs.le.trans hst) (by linarith : 0 < 2 - 2 * H)
  have hdom2 : IntegrableOn
      ((Ioc s t).indicator (fun r ↦ (r - s) ^ ((2 - 2 * H) - 1))) (Ioc v t) volume :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_rpow_sub_right hst (by linarith))).mono_measure Measure.restrict_le_self
  rw [intervalIntegral.integral_of_le (hvs.le.trans hst)]
  have hmono := setIntegral_mono_on
    ((memLp_indicator_iff_integrableOn_sq (measurable_constShiftDensity _ _ _ _
      ).aestronglyMeasurable).mp (memLp_indicator_constShiftDensity hH1 hvs hst))
    ((hdom1.add hdom2).const_mul c) measurableSet_Ioc fun _ hr ↦ constShiftDensity_sq_le_sum hr
  refine hmono.trans ?_
  rw [integral_const_mul]
  have hadd : ∫ r in Ioc v t, ((r - v) ^ ((2 - 2 * H) - 1) +
      (Ioc s t).indicator (fun x ↦ (x - s) ^ ((2 - 2 * H) - 1)) r) =
      (∫ r in Ioc v t, (r - v) ^ ((2 - 2 * H) - 1)) +
      ∫ r in Ioc v t, (Ioc s t).indicator (fun x ↦ (x - s) ^ ((2 - 2 * H) - 1)) r :=
    integral_add hdom1 hdom2
  rw [show ∫ x in Ioc v t, ((fun u ↦ (u - v) ^ (2 - 2 * H - 1)) +
      (Ioc s t).indicator fun r ↦ (r - s) ^ (2 - 2 * H - 1)) x =
      ∫ r in Ioc v t, ((r - v) ^ ((2 - 2 * H) - 1) +
        (Ioc s t).indicator (fun x ↦ (x - s) ^ ((2 - 2 * H) - 1)) r) from rfl,
    hadd, ← intervalIntegral.integral_of_le (hvs.le.trans hst),
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_left hvs.le),
    ← intervalIntegral.integral_of_le hst,
    integral_rpow_sub_right (by linarith), integral_rpow_sub_right (by linarith)]
  have hts_le : (t - s) ^ (2 - 2 * H) ≤ (t - v) ^ (2 - 2 * H) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hst) (by linarith) (by linarith)
  have hdiv := div_le_div_of_nonneg_right hts_le (by linarith : (0 : ℝ) ≤ 2 - 2 * H)
  have hsum : c * ((t - v) ^ (2 - 2 * H) / (2 - 2 * H) + (t - s) ^ (2 - 2 * H) / (2 - 2 * H)) ≤
      2 * (c * ((t - v) ^ (2 - 2 * H) / (2 - 2 * H))) := by
    nlinarith [sq_nonneg ((Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ * (δ / (s - v)))]
  refine hsum.trans_eq ?_; rw [constShift_energy_eq hH1 hvs]; ring

/-- **Nontrivial witness (linear drift Volterra inversion)**: for `H ∈ (0, 1)` and `s < t`,
`w(r) = r - s` has inverse density `(Γ(H + 1/2) Γ(3/2 - H))⁻¹ (θ - s)^{1/2 - H}`, exact recovery
`r - s` on `[s, t]`, and exact squared $L^2$ energy `2 * lemKRhoConst H * (t - s)^{2 - 2H}`. -/
theorem rlDriftDensity_linear_witness {H s t : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hst : s < t) :
    (∀ θ, rlDriftDensity H s (fun r ↦ r - s) θ =
      (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ * (θ - s) ^ (1 / 2 - H)) ∧
    (∀ r ∈ Icc s t, ∫ θ in s..r, (r - θ) ^ (H - 1 / 2) *
      rlDriftDensity H s (fun u ↦ u - s) θ = r - s) ∧
    ∫ θ in s..t, (rlDriftDensity H s (fun u ↦ u - s) θ) ^ 2 =
      2 * lemKRhoConst H * (t - s) ^ (2 - 2 * H) := by
  have hderiv : deriv (fun r : ℝ ↦ r - s) = fun _ ↦ (1 : ℝ) := by
    ext x; exact ((hasDerivAt_id x).sub_const s).deriv
  have hderiv2 : deriv (deriv (fun r : ℝ ↦ r - s)) = fun _ ↦ (0 : ℝ) := by
    rw [hderiv]; ext x; exact (hasDerivAt_const x (1 : ℝ)).deriv
  have hform : ∀ θ, rlDriftDensity H s (fun r ↦ r - s) θ =
      (Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H))⁻¹ * (θ - s) ^ (1 / 2 - H) := fun θ ↦ by
    rw [rlDriftDensity_def, hderiv2, hderiv]; simp
  refine ⟨hform, fun r hr ↦ integral_volterra_rlDriftDensity hH0 hH1 hr (sub_self s)
    (fun _ _ ↦ differentiableAt_id.sub (differentiableAt_const s))
    (fun _ _ ↦ by rw [hderiv]; exact differentiableAt_const 1)
    (by rw [hderiv2]; exact continuousOn_const), ?_⟩
  simp_rw [hform, mul_pow, intervalIntegral.integral_const_mul]
  have hcongr : ∫ θ in s..t, ((θ - s) ^ (1 / 2 - H)) ^ 2 =
      ∫ θ in s..t, (θ - s) ^ ((2 - 2 * H) - 1) := by
    rw [intervalIntegral.integral_of_le hst.le, intervalIntegral.integral_of_le hst.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    rw [← Real.rpow_two ((θ - s) ^ (1 / 2 - H)), ← Real.rpow_mul (sub_nonneg.mpr hθ.1.le)]
    congr 1; ring
  have hpow : ∫ θ in s..t, (θ - s) ^ ((2 - 2 * H) - 1) = (t - s) ^ (2 - 2 * H) / (2 - 2 * H) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ ((2 - 2 * H) - 1)) s, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow (by linarith : 2 - 2 * H ≠ 0), sub_zero]
  rw [hcongr, hpow, lemKRhoConst_def]
  have h1H : 1 - H ≠ 0 := by linarith
  field_simp [h1H]; norm_num

end ProbabilityTheory
