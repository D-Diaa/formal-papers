module

public import PaperLib.Analysis.Complex.SokhotskiLimit
public import PaperLib.Analysis.Fourier.BernsteinSpace
public import Mathlib.Analysis.Distribution.TemperedDistribution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cauchy Principal Value Distribution and Distributional Sokhotski--Plemelj Limits

This module defines the Cauchy principal value tempered distribution `P.V. (1 / (x - a))` on `ℝ`
paired against complex-valued Schwartz test functions `φ : 𝓢(ℝ, ℂ)` via the symmetric difference
integral `∫ u in Ioi 0, (φ (a + u) - φ (a - u)) / u`, embeds the regularized Sokhotski--Plemelj
kernels into `ℝ →ᵇ ℂ` and `𝓢'(ℝ, ℂ)`, and proves the distributional Sokhotski--Plemelj boundary
formulas as `ε → 0⁺`:
* `ε / ((x - a)^2 + ε^2) → π δ_a`,
* `(x - a) / ((x - a)^2 + ε^2) → P.V. (1 / (x - a))`,
* `((x - a) - i ε)⁻¹ → P.V. (1 / (x - a)) + i π δ_a`.

All declarations in this module hold under standard Lean axioms.

## Main declarations

* `Real.pvIntegral`, `Real.pvIntegral_def`, `Real.integrableOn_pvDiff`: symmetric difference
  principal value integral of a Schwartz function at `a : ℝ` and its integrability on `(0, ∞)`.
* `Real.pvTemperedDistribution`, `Real.pvTemperedDistribution_apply`: the Cauchy principal value
  tempered distribution `P.V. (1 / (x - a))` in `𝓢'(ℝ, ℂ)`.
* `Real.sokhotskiDeltaKernelBCF`, `Real.sokhotskiRealKernelBCF`, `Complex.sokhotskiKernelSubBCF`,
  `Complex.sokhotskiKernelAddBCF`, `Complex.sokhotskiKernelSubBCF_eq_add`: bounded continuous
  function carriers (`ℝ →ᵇ ℂ`) for the translated Sokhotski--Plemelj kernels.
* `Real.tendsto_integral_sokhotskiDeltaKernel`, `Real.tendsto_integral_sokhotskiRealKernel`,
  `Complex.tendsto_integral_sokhotskiKernelSub`: Schwartz-pairing Sokhotski--Plemelj limits as
  `ε → 0⁺`.
* `Real.tendsto_sokhotskiDeltaKernel_temperedDistribution`,
  `Real.tendsto_sokhotskiRealKernel_temperedDistribution`,
  `Complex.tendsto_sokhotskiKernelSub_temperedDistribution`,
  `Complex.tendsto_sokhotskiKernelSub_sub_pv_temperedDistribution`: convergence in `𝓢'(ℝ, ℂ)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Real SchwartzMap

namespace Real

section PrincipalValue

/-- Cauchy principal value integral `P.V. ∫ ℝ (φ(x) / (x - a)) dx` of a complex-valued Schwartz
function `φ : 𝓢(ℝ, ℂ)` at `a : ℝ`, defined via the symmetric difference integral
`∫ u in Ioi 0, (φ (a + u) - φ (a - u)) / u`. -/
def pvIntegral (a : ℝ) (φ : SchwartzMap ℝ ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), (φ (a + u) - φ (a - u)) / (u : ℂ)

/-- Unapplied definitional formula for `Real.pvIntegral`. -/
theorem pvIntegral_def (a : ℝ) (φ : SchwartzMap ℝ ℂ) :
    pvIntegral a φ = ∫ u in Set.Ioi (0 : ℝ), (φ (a + u) - φ (a - u)) / (u : ℂ) := by rfl

private theorem norm_pvDiff_le_seminorm_one (a u : ℝ) (hu : 0 < u) (φ : SchwartzMap ℝ ℂ) :
    ‖(φ (a + u) - φ (a - u)) / (u : ℂ)‖ ≤ 2 * SchwartzMap.seminorm ℝ 0 1 φ := by
  have hlip : ‖φ (a + u) - φ (a - u)‖ ≤ SchwartzMap.seminorm ℝ 0 1 φ * ‖(a + u) - (a - u)‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ φ.differentiableAt) (fun y _ ↦ ?_) convex_univ (mem_univ _) (mem_univ _)
    have h1 := SchwartzMap.le_seminorm ℝ 0 1 φ y
    simpa [norm_iteratedFDeriv_one] using h1
  have hdist : ‖(a + u) - (a - u)‖ = 2 * u := by
    rw [show (a + u) - (a - u) = 2 * u by ring, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, div_le_iff₀ hu]
  rw [hdist] at hlip
  linarith

private theorem norm_schwartz_le_inv_one_add_sq (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    ‖φ x‖ ≤ (1 + x ^ 2)⁻¹ * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ) := by
  have h0 : ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
    simpa using SchwartzMap.le_seminorm ℝ 0 0 φ x
  have h2 : x ^ 2 * ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 2 0 φ := by
    simpa [Real.norm_eq_abs, sq_abs] using SchwartzMap.le_seminorm ℝ 2 0 φ x
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀' hpos]
  linarith

private theorem norm_pvDiff_le_tail (a u : ℝ) (hu : 1 < u) (φ : SchwartzMap ℝ ℂ) :
    ‖(φ (a + u) - φ (a - u)) / (u : ℂ)‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ) *
        ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hinv : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu.le
  have h1 := norm_schwartz_le_inv_one_add_sq φ (a + u)
  have h2 := norm_schwartz_le_inv_one_add_sq φ (a - u)
  calc ‖(φ (a + u) - φ (a - u)) / (u : ℂ)‖
      = ‖φ (a + u) - φ (a - u)‖ * u⁻¹ := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, div_eq_mul_inv]
    _ ≤ (‖φ (a + u)‖ + ‖φ (a - u)‖) * 1 :=
          mul_le_mul (norm_sub_le _ _) hinv (inv_nonneg.mpr hu0.le) (by positivity)
    _ = ‖φ (a + u)‖ + ‖φ (a - u)‖ := mul_one _
    _ ≤ (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ) *
          ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹) := by linarith

private theorem integrableOn_inv_one_add_sq_add (c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (1 + (c + u) ^ 2)⁻¹) (Set.Ioi (1 : ℝ)) :=
  (integrable_inv_one_add_sq.comp_add_left c).integrableOn

private theorem integrableOn_inv_one_add_sq_sub (c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (1 + (c - u) ^ 2)⁻¹) (Set.Ioi (1 : ℝ)) := by
  have h : (fun u : ℝ ↦ (1 + (c - u) ^ 2)⁻¹) = fun u : ℝ ↦ (1 + ((-c) + u) ^ 2)⁻¹ := by
    ext u; congr 2; ring
  rw [h]
  exact integrableOn_inv_one_add_sq_add (-c)

private theorem integrableOn_pvTailWeight (a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹) (Set.Ioi (1 : ℝ)) :=
  (integrableOn_inv_one_add_sq_add a).add (integrableOn_inv_one_add_sq_sub a)

private theorem aestronglyMeasurable_pvDiff (a : ℝ) (φ : SchwartzMap ℝ ℂ) :
    AEStronglyMeasurable (fun u : ℝ ↦ (φ (a + u) - φ (a - u)) / (u : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ((φ.continuous.comp (continuous_const.add continuous_id)).sub
    (φ.continuous.comp (continuous_const.sub continuous_id))).continuousOn.div
    Complex.continuous_ofReal.continuousOn fun u hu ↦ ?_
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hu)

/-- For every `a : ℝ` and Schwartz function `φ : 𝓢(ℝ, ℂ)`, the symmetric difference quotient
`u ↦ (φ (a + u) - φ (a - u)) / u` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_pvDiff (a : ℝ) (φ : SchwartzMap ℝ ℂ) :
    IntegrableOn (fun u : ℝ ↦ (φ (a + u) - φ (a - u)) / (u : ℂ)) (Set.Ioi (0 : ℝ)) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := 2 * SchwartzMap.seminorm ℝ 0 1 φ)).mono'
      ((aestronglyMeasurable_pvDiff a φ).mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact norm_pvDiff_le_seminorm_one a u hu.1 φ
  · refine ((integrableOn_pvTailWeight a).const_mul
      (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ)).mono'
      ((aestronglyMeasurable_pvDiff a φ).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_pvDiff_le_tail a u hu φ

private theorem pvIntegral_add (a : ℝ) (φ ψ : SchwartzMap ℝ ℂ) :
    pvIntegral a (φ + ψ) = pvIntegral a φ + pvIntegral a ψ := by
  rw [pvIntegral_def, pvIntegral_def, pvIntegral_def,
    ← integral_add (integrableOn_pvDiff a φ) (integrableOn_pvDiff a ψ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [add_apply]
  ring

private theorem pvIntegral_smul (a : ℝ) (c : ℂ) (φ : SchwartzMap ℝ ℂ) :
    pvIntegral a (c • φ) = c * pvIntegral a φ := by
  rw [pvIntegral_def, pvIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem norm_pvIntegral_le (a : ℝ) (φ : SchwartzMap ℝ ℂ) :
    ‖pvIntegral a φ‖ ≤
      (2 + 2 * ∫ u in Set.Ioi (1 : ℝ), ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹)) *
        (({(0, 1), (0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
  have hint := integrableOn_pvDiff a φ
  rw [pvIntegral_def, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have h1 : ‖∫ u in Set.Ioc (0 : ℝ) 1, (φ (a + u) - φ (a - u)) / (u : ℂ)‖ ≤
      2 * SchwartzMap.seminorm ℝ 0 1 φ := by
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc (0 : ℝ) 1)
      (C := 2 * SchwartzMap.seminorm ℝ 0 1 φ)
      (measure_Ioc_lt_top (a := (0 : ℝ)) (b := 1)) fun u hu ↦
        norm_pvDiff_le_seminorm_one a u hu.1 φ
    simpa [Real.volume_real_Ioc_of_le zero_le_one] using hbd
  have h2 : ‖∫ u in Set.Ioi (1 : ℝ), (φ (a + u) - φ (a - u)) / (u : ℂ)‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ) *
        ∫ u in Set.Ioi (1 : ℝ), ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹) := by
    calc ‖∫ u in Set.Ioi (1 : ℝ), (φ (a + u) - φ (a - u)) / (u : ℂ)‖
        ≤ ∫ u in Set.Ioi (1 : ℝ), ‖(φ (a + u) - φ (a - u)) / (u : ℂ)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (1 : ℝ),
            (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ) *
              ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹) := by
            refine setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)).norm
              ((integrableOn_pvTailWeight a).const_mul _) measurableSet_Ioi fun u hu ↦ ?_
            exact norm_pvDiff_le_tail a u hu φ
      _ = (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ) *
            ∫ u in Set.Ioi (1 : ℝ), ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹) :=
            integral_const_mul _ _
  let s : Finset (ℕ × ℕ) := {(0, 1), (0, 0), (2, 0)}
  have hle_sup (k n : ℕ) (hmem : (k, n) ∈ s) :
      SchwartzMap.seminorm ℝ k n φ ≤ s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ := by
    have hsup : schwartzSeminormFamily ℂ ℝ ℂ (k, n) φ ≤ s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ :=
      Seminorm.le_def.mp
        (Finset.le_sup (f := fun m : ℕ × ℕ ↦ schwartzSeminormFamily ℂ ℝ ℂ m) hmem) φ
    simpa [schwartzSeminormFamily, SchwartzMap.seminorm_apply] using hsup
  have hs01 := hle_sup 0 1 (by simp [s])
  have hs00 := hle_sup 0 0 (by simp [s])
  have hs20 := hle_sup 2 0 (by simp [s])
  have hw_nonneg : 0 ≤ ∫ u in Set.Ioi (1 : ℝ), ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹) :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦ by positivity
  calc ‖(∫ u in Set.Ioc (0 : ℝ) 1, (φ (a + u) - φ (a - u)) / (u : ℂ)) +
          ∫ u in Set.Ioi (1 : ℝ), (φ (a + u) - φ (a - u)) / (u : ℂ)‖
      ≤ ‖∫ u in Set.Ioc (0 : ℝ) 1, (φ (a + u) - φ (a - u)) / (u : ℂ)‖ +
          ‖∫ u in Set.Ioi (1 : ℝ), (φ (a + u) - φ (a - u)) / (u : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 * SchwartzMap.seminorm ℝ 0 1 φ +
          (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ) *
            ∫ u in Set.Ioi (1 : ℝ), ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹) :=
          add_le_add h1 h2
    _ ≤ 2 * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) +
          (s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ + s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) *
            ∫ u in Set.Ioi (1 : ℝ), ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹) := by
          gcongr
    _ = (2 + 2 * ∫ u in Set.Ioi (1 : ℝ), ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹)) *
          s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ := by ring

/-- The Cauchy principal value tempered distribution `P.V. (1 / (x - a))` in `𝓢'(ℝ, ℂ)`. -/
def pvTemperedDistribution (a : ℝ) : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ
    (SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (𝕜' := ℂ) (D := ℝ) (E := ℂ) (G := ℂ)
      (pvIntegral a)
      (pvIntegral_add a)
      (fun c φ ↦ pvIntegral_smul a c φ)
      ⟨{(0, 1), (0, 0), (2, 0)},
        2 + 2 * ∫ u in Set.Ioi (1 : ℝ), ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹),
        by
          have hw : 0 ≤ ∫ u in Set.Ioi (1 : ℝ), ((1 + (a + u) ^ 2)⁻¹ + (1 + (a - u) ^ 2)⁻¹) :=
            setIntegral_nonneg measurableSet_Ioi fun u _ ↦ by positivity
          positivity,
        norm_pvIntegral_le a⟩)

@[simp]
theorem pvTemperedDistribution_apply (a : ℝ) (φ : SchwartzMap ℝ ℂ) :
    pvTemperedDistribution a φ = pvIntegral a φ := by rfl

end PrincipalValue

section SokhotskiBCF

private theorem norm_sokhotskiKernelSub_le_inv_abs_left {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    ‖Complex.sokhotskiKernelSub ε x‖ ≤ |ε|⁻¹ := by
  rw [Complex.norm_sokhotskiKernelSub_eq, ← Real.sqrt_sq_eq_abs ε]
  exact inv_anti₀ (Real.sqrt_pos.mpr (sq_pos_of_ne_zero hε))
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg x)))

private theorem norm_ofReal_sokhotskiDeltaKernel_le {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    ‖(sokhotskiDeltaKernel ε x : ℂ)‖ ≤ |ε|⁻¹ := by
  have h1 : ‖(sokhotskiDeltaKernel ε x : ℂ)‖ ≤ ‖Complex.sokhotskiKernelSub ε x‖ := by
    rw [← Complex.im_sokhotskiKernelSub ε x, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _
  exact h1.trans (norm_sokhotskiKernelSub_le_inv_abs_left hε x)

private theorem norm_ofReal_sokhotskiRealKernel_le {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    ‖(sokhotskiRealKernel ε x : ℂ)‖ ≤ |ε|⁻¹ := by
  have h1 : ‖(sokhotskiRealKernel ε x : ℂ)‖ ≤ ‖Complex.sokhotskiKernelSub ε x‖ := by
    rw [← Complex.re_sokhotskiKernelSub ε x, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  exact h1.trans (norm_sokhotskiKernelSub_le_inv_abs_left hε x)

/-- The translated Lorentzian kernel `x ↦ (sokhotskiDeltaKernel ε (x - a) : ℂ)` as a bounded
continuous function in `ℝ →ᵇ ℂ` for `ε ≠ 0`. -/
def sokhotskiDeltaKernelBCF (ε a : ℝ) (hε : ε ≠ 0) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ (sokhotskiDeltaKernel ε (x - a) : ℂ))
    (Complex.continuous_ofReal.comp
      ((continuous_sokhotskiDeltaKernel hε).comp (continuous_id.sub continuous_const)))
    (|ε|⁻¹)
    (fun x ↦ norm_ofReal_sokhotskiDeltaKernel_le hε (x - a))

@[simp]
theorem sokhotskiDeltaKernelBCF_apply (ε a : ℝ) (hε : ε ≠ 0) (x : ℝ) :
    sokhotskiDeltaKernelBCF ε a hε x = (sokhotskiDeltaKernel ε (x - a) : ℂ) := by rfl

/-- The translated principal-value kernel `x ↦ (sokhotskiRealKernel ε (x - a) : ℂ)` as a bounded
continuous function in `ℝ →ᵇ ℂ` for `ε ≠ 0`. -/
def sokhotskiRealKernelBCF (ε a : ℝ) (hε : ε ≠ 0) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ (sokhotskiRealKernel ε (x - a) : ℂ))
    (Complex.continuous_ofReal.comp
      ((continuous_sokhotskiRealKernel hε).comp (continuous_id.sub continuous_const)))
    (|ε|⁻¹)
    (fun x ↦ norm_ofReal_sokhotskiRealKernel_le hε (x - a))

@[simp]
theorem sokhotskiRealKernelBCF_apply (ε a : ℝ) (hε : ε ≠ 0) (x : ℝ) :
    sokhotskiRealKernelBCF ε a hε x = (sokhotskiRealKernel ε (x - a) : ℂ) := by rfl

end SokhotskiBCF

end Real

namespace Complex

section SokhotskiBCF

/-- The translated upper-half-plane Sokhotski--Plemelj kernel `x ↦ sokhotskiKernelSub ε (x - a)`
as a bounded continuous function in `ℝ →ᵇ ℂ` for `ε ≠ 0`. -/
def sokhotskiKernelSubBCF (ε a : ℝ) (hε : ε ≠ 0) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ sokhotskiKernelSub ε (x - a))
    ((continuous_sokhotskiKernelSub hε).comp (continuous_id.sub continuous_const))
    (|ε|⁻¹)
    (fun x ↦ by
      rw [norm_sokhotskiKernelSub_eq, ← Real.sqrt_sq_eq_abs ε]
      exact inv_anti₀ (Real.sqrt_pos.mpr (sq_pos_of_ne_zero hε))
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (x - a)))))

@[simp]
theorem sokhotskiKernelSubBCF_apply (ε a : ℝ) (hε : ε ≠ 0) (x : ℝ) :
    sokhotskiKernelSubBCF ε a hε x = sokhotskiKernelSub ε (x - a) := by rfl

/-- The translated lower-half-plane Sokhotski--Plemelj kernel `x ↦ sokhotskiKernelAdd ε (x - a)`
as a bounded continuous function in `ℝ →ᵇ ℂ` for `ε ≠ 0`. -/
def sokhotskiKernelAddBCF (ε a : ℝ) (hε : ε ≠ 0) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ sokhotskiKernelAdd ε (x - a))
    ((continuous_sokhotskiKernelAdd hε).comp (continuous_id.sub continuous_const))
    (|ε|⁻¹)
    (fun x ↦ by
      rw [norm_sokhotskiKernelAdd_eq, ← Real.sqrt_sq_eq_abs ε]
      exact inv_anti₀ (Real.sqrt_pos.mpr (sq_pos_of_ne_zero hε))
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (x - a)))))

@[simp]
theorem sokhotskiKernelAddBCF_apply (ε a : ℝ) (hε : ε ≠ 0) (x : ℝ) :
    sokhotskiKernelAddBCF ε a hε x = sokhotskiKernelAdd ε (x - a) := by rfl

/-- Decomposition of `Complex.sokhotskiKernelSubBCF` into its real and imaginary kernel parts. -/
theorem sokhotskiKernelSubBCF_eq_add (ε a : ℝ) (hε : ε ≠ 0) :
    sokhotskiKernelSubBCF ε a hε =
      Real.sokhotskiRealKernelBCF ε a hε + Complex.I • Real.sokhotskiDeltaKernelBCF ε a hε := by
  ext x
  simp [sokhotskiKernelSub_eq_add]

end SokhotskiBCF

end Complex

namespace Real

section SokhotskiLimits

private theorem integrable_schwartz_mul_bcf (φ : SchwartzMap ℝ ℂ) (f : ℝ →ᵇ ℂ) :
    Integrable (fun x : ℝ ↦ φ x * f x) volume :=
  (φ.integrable.norm.mul_const ‖f‖).mono' (by fun_prop)
    (.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm f x)
        (norm_nonneg _))

private theorem integral_sokhotskiDeltaKernel_full {ε : ℝ} (hε : 0 < ε) :
    ∫ u : ℝ, sokhotskiDeltaKernel ε u = Real.pi := by
  have hint := integrable_sokhotskiDeltaKernel hε.ne'
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hint.integrableOn hint.integrableOn
  have hneg : (∫ u in Set.Iic (0 : ℝ), sokhotskiDeltaKernel ε u) =
      ∫ u in Set.Ioi (0 : ℝ), sokhotskiDeltaKernel ε u := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) (sokhotskiDeltaKernel ε)
    rw [neg_zero] at h1
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ sokhotskiDeltaKernel_neg_right ε u
  rw [hneg, integral_Ioi_sokhotskiDeltaKernel hε] at hsum
  linarith

private theorem integral_sokhotskiDeltaKernel_sub_eq {ε : ℝ} (hε : 0 < ε) (a : ℝ)
    (φ : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, φ x * (sokhotskiDeltaKernel ε (x - a) : ℂ)) - (Real.pi : ℂ) * φ a =
      ∫ y : ℝ, (φ (a + ε * y) - φ a) * (sokhotskiDeltaKernel 1 y : ℂ) := by
  have hint_real : Integrable (fun x : ℝ ↦ sokhotskiDeltaKernel ε (x - a)) volume :=
    (integrable_sokhotskiDeltaKernel hε.ne').comp_sub_right a
  have hcom : (∫ x : ℝ, (sokhotskiDeltaKernel ε (x - a) : ℂ)) =
      ((∫ x : ℝ, sokhotskiDeltaKernel ε (x - a) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_real
  have hmass : (Real.pi : ℂ) * φ a = ∫ x : ℝ, φ a * (sokhotskiDeltaKernel ε (x - a) : ℂ) := by
    rw [integral_const_mul, hcom,
      MeasureTheory.integral_sub_right_eq_self (sokhotskiDeltaKernel ε) a,
      integral_sokhotskiDeltaKernel_full hε, mul_comm]
  have hint1 : Integrable (fun x : ℝ ↦ φ x * (sokhotskiDeltaKernel ε (x - a) : ℂ)) volume :=
    integrable_schwartz_mul_bcf φ (sokhotskiDeltaKernelBCF ε a hε.ne')
  have hint2 : Integrable (fun x : ℝ ↦ φ a * (sokhotskiDeltaKernel ε (x - a) : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp hint_real).const_mul (φ a)
  rw [hmass, ← integral_sub hint1 hint2]
  have hshift :
      (∫ x : ℝ, (φ x * (sokhotskiDeltaKernel ε (x - a) : ℂ) -
        φ a * (sokhotskiDeltaKernel ε (x - a) : ℂ))) =
      ∫ u : ℝ, (φ (a + u) - φ a) * (sokhotskiDeltaKernel ε u : ℂ) := by
    conv_lhs =>
      rw [← MeasureTheory.integral_add_left_eq_self
        (fun x : ℝ ↦ φ x * (sokhotskiDeltaKernel ε (x - a) : ℂ) -
          φ a * (sokhotskiDeltaKernel ε (x - a) : ℂ)) a]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [add_sub_cancel_left]
    ring
  rw [hshift]
  have hscale := congrArg (fun z : ℂ ↦ (ε : ℂ) * z) (Measure.integral_comp_mul_left
    (fun u : ℝ ↦ (φ (a + u) - φ a) * (sokhotskiDeltaKernel ε u : ℂ)) ε)
  rw [abs_inv, abs_of_pos hε, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hε.ne'), one_mul,
    ← integral_const_mul] at hscale
  rw [← hscale]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hker : (ε : ℂ) * (sokhotskiDeltaKernel ε (ε * y) : ℂ) =
      (sokhotskiDeltaKernel 1 y : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [sokhotskiDeltaKernel_def, sokhotskiDeltaKernel_def]
    have hd1 : (ε * y) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hd2 : y ^ 2 + 1 ^ 2 ≠ 0 := by positivity
    field_simp [hε.ne', hd1, hd2]
  calc (ε : ℂ) * ((φ (a + ε * y) - φ a) * (sokhotskiDeltaKernel ε (ε * y) : ℂ))
      = (φ (a + ε * y) - φ a) * ((ε : ℂ) * (sokhotskiDeltaKernel ε (ε * y) : ℂ)) := by ring
    _ = (φ (a + ε * y) - φ a) * (sokhotskiDeltaKernel 1 y : ℂ) := by rw [hker]

/-- Distributional Dirac-delta limit of the Lorentzian kernel paired with a Schwartz function:
`lim_{ε → 0⁺} ∫ ℝ φ(x) (ε / ((x - a)^2 + ε^2)) dx = π φ(a)`. -/
theorem tendsto_integral_sokhotskiDeltaKernel (a : ℝ) (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, φ x * (sokhotskiDeltaKernel ε (x - a) : ℂ))
      (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * φ a)) := by
  have hsub :
      Tendsto (fun ε : ℝ ↦ (∫ x : ℝ, φ x * (sokhotskiDeltaKernel ε (x - a) : ℂ)) -
        (Real.pi : ℂ) * φ a) (𝓝[>] 0) (𝓝 0) := by
    have hdct :
        Tendsto (fun ε : ℝ ↦ ∫ y : ℝ, (φ (a + ε * y) - φ a) * (sokhotskiDeltaKernel 1 y : ℂ))
          (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y : ℝ ↦ (2 * ‖φ.toBoundedContinuousFunction‖) * sokhotskiDeltaKernel 1 y)
        (.of_forall fun ε ↦ by
          refine ((φ.continuous.comp
            (continuous_const.add (continuous_const.mul continuous_id))).sub
            continuous_const).mul (Complex.continuous_ofReal.comp
              (continuous_sokhotskiDeltaKernel one_ne_zero)) |>.aestronglyMeasurable)
        (.of_forall fun ε ↦ .of_forall fun y ↦ ?_)
        ((integrable_sokhotskiDeltaKernel one_ne_zero).const_mul _)
        (.of_forall fun y ↦ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (sokhotskiDeltaKernel_pos zero_lt_one y)]
        refine mul_le_mul_of_nonneg_right ?_ (sokhotskiDeltaKernel_nonneg zero_le_one y)
        calc ‖φ (a + ε * y) - φ a‖ ≤ ‖φ (a + ε * y)‖ + ‖φ a‖ := norm_sub_le _ _
          _ ≤ ‖φ.toBoundedContinuousFunction‖ + ‖φ.toBoundedContinuousFunction‖ :=
              add_le_add
                (BoundedContinuousFunction.norm_coe_le_norm
                  φ.toBoundedContinuousFunction (a + ε * y))
                (BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction a)
          _ = 2 * ‖φ.toBoundedContinuousFunction‖ := by ring
      · have harg : Tendsto (fun ε : ℝ ↦ a + ε * y) (𝓝[>] 0) (𝓝 a) := by
          have hc : Continuous fun ε : ℝ ↦ a + ε * y := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        have hdiff : Tendsto (fun ε : ℝ ↦ φ (a + ε * y) - φ a) (𝓝[>] 0) (𝓝 0) := by
          simpa using (φ.continuous.continuousAt.tendsto.comp harg).sub
            (tendsto_const_nhds (x := φ a))
        simpa using hdiff.mul_const (sokhotskiDeltaKernel 1 y : ℂ)
    rw [integral_zero] at hdct
    refine hdct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integral_sokhotskiDeltaKernel_sub_eq hε a φ).symm
  simpa using hsub.add_const ((Real.pi : ℂ) * φ a)

private theorem integral_sokhotskiRealKernel_eq_Ioi {ε : ℝ} (hε : ε ≠ 0) (a : ℝ)
    (φ : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, φ x * (sokhotskiRealKernel ε (x - a) : ℂ)) =
      ∫ u in Set.Ioi (0 : ℝ), (φ (a + u) - φ (a - u)) * (sokhotskiRealKernel ε u : ℂ) := by
  have hint : Integrable (fun u : ℝ ↦ φ (a + u) * (sokhotskiRealKernel ε u : ℂ)) volume := by
    have h1 := (integrable_schwartz_mul_bcf φ (sokhotskiRealKernelBCF ε a hε)).comp_add_left a
    refine h1.congr (.of_forall fun u ↦ ?_)
    simp
  have hshift :
      (∫ x : ℝ, φ x * (sokhotskiRealKernel ε (x - a) : ℂ)) =
      ∫ u : ℝ, φ (a + u) * (sokhotskiRealKernel ε u : ℂ) := by
    rw [← MeasureTheory.integral_add_left_eq_self
      (fun x : ℝ ↦ φ x * (sokhotskiRealKernel ε (x - a) : ℂ)) a]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    simp
  rw [hshift,
    ← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint.integrableOn hint.integrableOn]
  have hneg :
      (∫ u in Set.Iic (0 : ℝ), φ (a + u) * (sokhotskiRealKernel ε u : ℂ)) =
      ∫ u in Set.Ioi (0 : ℝ), -(φ (a - u) * (sokhotskiRealKernel ε u : ℂ)) := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ)
      (fun u : ℝ ↦ φ (a + u) * (sokhotskiRealKernel ε u : ℂ))
    rw [neg_zero] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [← sub_eq_add_neg, sokhotskiRealKernel_neg_right, Complex.ofReal_neg, mul_neg]
  have hneg_int :
      IntegrableOn (fun u : ℝ ↦ -(φ (a - u) * (sokhotskiRealKernel ε u : ℂ))) (Set.Ioi (0 : ℝ)) :=
    (hint.comp_neg).integrableOn.congr_fun
      (fun u _ ↦ by simp [sub_eq_add_neg, sokhotskiRealKernel_neg_right]) measurableSet_Ioi
  rw [hneg, ← integral_add hneg_int hint.integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  ring

/-- Distributional principal-value limit of the real Sokhotski--Plemelj kernel paired with a
Schwartz function: `lim_{ε → 0⁺} ∫ ℝ φ(x) ((x - a) / ((x - a)^2 + ε^2)) dx = pvIntegral a φ`. -/
theorem tendsto_integral_sokhotskiRealKernel (a : ℝ) (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, φ x * (sokhotskiRealKernel ε (x - a) : ℂ))
      (𝓝[>] 0) (𝓝 (pvIntegral a φ)) := by
  rw [pvIntegral_def]
  have hdct :
      Tendsto (fun ε : ℝ ↦
        ∫ u in Set.Ioi (0 : ℝ), (φ (a + u) - φ (a - u)) * (sokhotskiRealKernel ε u : ℂ))
        (𝓝[>] 0) (𝓝 (∫ u in Set.Ioi (0 : ℝ), (φ (a + u) - φ (a - u)) / (u : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ ‖(φ (a + u) - φ (a - u)) / (u : ℂ)‖)
      (?_)
      (?_)
      (integrableOn_pvDiff a φ).norm
      (?_)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (((φ.continuous.comp (continuous_const.add continuous_id)).sub
        (φ.continuous.comp (continuous_const.sub continuous_id))).mul
        (Complex.continuous_ofReal.comp
          (continuous_sokhotskiRealKernel hε.ne'))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu]
      have hker_nonneg : 0 ≤ sokhotskiRealKernel ε u := by
        rw [sokhotskiRealKernel_def]; positivity
      have hker_le : |sokhotskiRealKernel ε u| ≤ u⁻¹ := by
        rw [abs_of_nonneg hker_nonneg, sokhotskiRealKernel_def]
        calc u / (u ^ 2 + ε ^ 2) ≤ u / u ^ 2 :=
              div_le_div_of_nonneg_left hu.le (sq_pos_of_pos hu)
                (le_add_of_nonneg_right (sq_nonneg ε))
          _ = u⁻¹ := by field_simp [hu.ne']
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hker_le (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hker_lim : Tendsto (fun ε : ℝ ↦ (sokhotskiRealKernel ε u : ℂ))
          (𝓝[>] 0) (𝓝 ((u : ℂ)⁻¹)) := by
        have hreal : Tendsto (fun ε : ℝ ↦ u / (u ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (u⁻¹)) := by
          have hcont : ContinuousAt (fun ε : ℝ ↦ u / (u ^ 2 + ε ^ 2)) 0 :=
            continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
              (by positivity)
          have hval : u / (u ^ 2 + (0 : ℝ) ^ 2) = u⁻¹ := by
            rw [sq (0 : ℝ), mul_zero, add_zero]; field_simp [hu.ne']
          rw [← hval]
          exact hcont.tendsto.mono_left nhdsWithin_le_nhds
        have hcomp := (Complex.continuous_ofReal.tendsto (u⁻¹)).comp hreal
        rw [Complex.ofReal_inv] at hcomp
        exact hcomp.congr fun ε ↦ by simp [sokhotskiRealKernel_def]
      simpa [div_eq_mul_inv] using hker_lim.const_mul (φ (a + u) - φ (a - u))
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_sokhotskiRealKernel_eq_Ioi hε.ne' a φ).symm

/-- Convergence of the regularized Lorentzian kernel to `π δ_a` in `𝓢'(ℝ, ℂ)` as `ε → 0⁺`. -/
theorem tendsto_sokhotskiDeltaKernel_temperedDistribution (a : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ if h : ε = 0 then (0 : 𝓢'(ℝ, ℂ))
        else (sokhotskiDeltaKernelBCF ε a h).toTemperedDistribution)
      (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) • TemperedDistribution.delta a)) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro φ
  refine (tendsto_integral_sokhotskiDeltaKernel a φ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp [hε.ne', BoundedContinuousFunction.toTemperedDistribution_apply]

/-- Convergence of the regularized principal-value kernel to `P.V. (1 / (x - a))` in `𝓢'(ℝ, ℂ)`
as `ε → 0⁺`. -/
theorem tendsto_sokhotskiRealKernel_temperedDistribution (a : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ if h : ε = 0 then (0 : 𝓢'(ℝ, ℂ))
        else (sokhotskiRealKernelBCF ε a h).toTemperedDistribution)
      (𝓝[>] 0) (𝓝 (pvTemperedDistribution a)) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro φ
  refine (tendsto_integral_sokhotskiRealKernel a φ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp [hε.ne', BoundedContinuousFunction.toTemperedDistribution_apply]

end SokhotskiLimits

end Real

namespace Complex

section SokhotskiLimits

private theorem integrable_schwartz_mul_bcf (φ : SchwartzMap ℝ ℂ) (f : ℝ →ᵇ ℂ) :
    Integrable (fun x : ℝ ↦ φ x * f x) volume :=
  (φ.integrable.norm.mul_const ‖f‖).mono' (by fun_prop)
    (.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm f x)
        (norm_nonneg _))

/-- Distributional Sokhotski--Plemelj identity paired with a Schwartz function:
`lim_{ε → 0⁺} ∫ ℝ φ(x) ((x - a) - i ε)⁻¹ dx = pvIntegral a φ + i π φ(a)`. -/
theorem tendsto_integral_sokhotskiKernelSub (a : ℝ) (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, φ x * sokhotskiKernelSub ε (x - a))
      (𝓝[>] 0) (𝓝 (Real.pvIntegral a φ + Complex.I * (Real.pi : ℂ) * φ a)) := by
  have hsum :
      Tendsto (fun ε : ℝ ↦
        (∫ x : ℝ, φ x * (Real.sokhotskiRealKernel ε (x - a) : ℂ)) +
          Complex.I * ∫ x : ℝ, φ x * (Real.sokhotskiDeltaKernel ε (x - a) : ℂ))
        (𝓝[>] 0) (𝓝 (Real.pvIntegral a φ + Complex.I * ((Real.pi : ℂ) * φ a))) :=
    (Real.tendsto_integral_sokhotskiRealKernel a φ).add
      ((Real.tendsto_integral_sokhotskiDeltaKernel a φ).const_mul Complex.I)
  rw [← mul_assoc] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hr : Integrable (fun x : ℝ ↦ φ x * (Real.sokhotskiRealKernel ε (x - a) : ℂ)) volume := by
    simpa using integrable_schwartz_mul_bcf φ (Real.sokhotskiRealKernelBCF ε a hε.ne')
  have hd : Integrable (fun x : ℝ ↦ φ x * (Real.sokhotskiDeltaKernel ε (x - a) : ℂ)) volume := by
    simpa using integrable_schwartz_mul_bcf φ (Real.sokhotskiDeltaKernelBCF ε a hε.ne')
  have hd' : Integrable (fun x : ℝ ↦ Complex.I * (φ x * (Real.sokhotskiDeltaKernel ε (x - a) : ℂ)))
      volume := hd.const_mul Complex.I
  rw [← integral_const_mul, ← integral_add hr hd']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [sokhotskiKernelSub_eq_add]
  ring

/-- Convergence of the upper-half-plane Sokhotski--Plemelj kernel `((x - a) - i ε)⁻¹` to
`P.V. (1 / (x - a)) + i π δ_a` in `𝓢'(ℝ, ℂ)` as `ε → 0⁺`. -/
theorem tendsto_sokhotskiKernelSub_temperedDistribution (a : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ if h : ε = 0 then (0 : 𝓢'(ℝ, ℂ))
        else (sokhotskiKernelSubBCF ε a h).toTemperedDistribution)
      (𝓝[>] 0)
      (𝓝 (Real.pvTemperedDistribution a +
        (Complex.I * Real.pi) • TemperedDistribution.delta a)) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro φ
  refine (tendsto_integral_sokhotskiKernelSub a φ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp [hε.ne', BoundedContinuousFunction.toTemperedDistribution_apply]

/-- Difference form of the distributional Sokhotski--Plemelj formula in `𝓢'(ℝ, ℂ)`:
`((x - a) - i ε)⁻¹ - P.V. (1 / (x - a)) → i π δ_a` as `ε → 0⁺`. -/
theorem tendsto_sokhotskiKernelSub_sub_pv_temperedDistribution (a : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ (if h : ε = 0 then (0 : 𝓢'(ℝ, ℂ))
        else (sokhotskiKernelSubBCF ε a h).toTemperedDistribution) -
        Real.pvTemperedDistribution a)
      (𝓝[>] 0) (𝓝 ((Complex.I * Real.pi) • TemperedDistribution.delta a)) := by
  simpa using (tendsto_sokhotskiKernelSub_temperedDistribution a).sub
    (tendsto_const_nhds (x := Real.pvTemperedDistribution a))

end SokhotskiLimits

end Complex
