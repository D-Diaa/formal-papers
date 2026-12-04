module

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Period-Averaged Vector Fields and First-Order Periodic Averaging

This module develops period-averaged vector fields and proves the First-Order Periodic Averaging
Theorem for `x'(t) = ε • G t (x t) + ε ^ 2 • R t (x t) ε` on open subsets of real Banach spaces
and finite-dimensional Euclidean spaces:

1. **Period-averaged vector fields and Leibniz differentiation**:
   `PaperLib.Dynamics.averagedVectorField`, linearity and time-shift identities, differentiation
   under the integral sign (`PaperLib.Dynamics.hasFDerivAt_averagedVectorField`,
   `PaperLib.Dynamics.fderiv_averagedVectorField`), and `C^n` smoothness on open sets
   (`PaperLib.Dynamics.contDiffOn_averagedVectorField`).
2. **First-Order Periodic Averaging Theorem**: two-stage Banach-space Implicit Function Theorem on
   the rescaled Picard residual in `C(Icc 0 1, E)` and reduced displacement map, followed by
   periodic gluing and local uniqueness
   (`PaperLib.Dynamics.exists_periodic_orbit_firstOrderAveraging`), plus Euclidean
   Jacobian-determinant, global `C²`, and initial-value asymptotic uniqueness
   (`PaperLib.Dynamics.eventually_eq_periodic_of_tendsto_zero`) specializations.
3. **Witnesses and sharpness**: planar forced damped oscillator witness at `a = 0`
   (`PaperLib.Dynamics.exists_periodic_orbit_forcedDampedOscillator`) and nonzero constant-drift
   non-existence (`PaperLib.Dynamics.not_exists_periodic_orbit_constDrift_perturbed`).

## Main declarations

- `PaperLib.Dynamics.averagedVectorField`, `PaperLib.Dynamics.averagedVectorField_def`,
  `PaperLib.Dynamics.averagedVectorField_apply`,
  `PaperLib.Dynamics.averagedVectorField_zero_period`,
  `PaperLib.Dynamics.averagedVectorField_const`, `PaperLib.Dynamics.averagedVectorField_zero`,
  `PaperLib.Dynamics.averagedVectorField_smul`, `PaperLib.Dynamics.averagedVectorField_add`
- `PaperLib.Dynamics.hasFDerivAt_averagedVectorField_of_Icc`,
  `PaperLib.Dynamics.hasFDerivAt_averagedVectorField`,
  `PaperLib.Dynamics.fderiv_averagedVectorField`,
  `PaperLib.Dynamics.fderiv_averagedVectorField_apply`,
  `PaperLib.Dynamics.contDiffOn_averagedVectorField_of_Icc`,
  `PaperLib.Dynamics.contDiffOn_averagedVectorField`
- `PaperLib.Dynamics.exists_periodic_orbit_firstOrderAveraging`,
  `PaperLib.Dynamics.exists_periodic_orbit_firstOrderAveraging_of_contDiff`,
  `PaperLib.Dynamics.isInvertible_iff_toMatrix_basisFun_det_ne_zero`,
  `PaperLib.Dynamics.exists_periodic_orbit_firstOrderAveraging_euclidean`,
  `PaperLib.Dynamics.exists_periodic_orbit_firstOrderAveraging_euclidean_of_contDiff`,
  `PaperLib.Dynamics.eventually_eq_periodic_of_tendsto_zero`
- `PaperLib.Dynamics.averagedVectorField_forcedDampedOscillator`,
  `PaperLib.Dynamics.exists_periodic_orbit_forcedDampedOscillator`,
  `PaperLib.Dynamics.not_exists_periodic_orbit_constDrift_perturbed`
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

namespace PaperLib.Dynamics

/-! ## Period-Averaged Vector Fields and Leibniz Differentiation -/

section AveragedVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **period-averaged vector field** `T⁻¹ • ∫ t in 0..T, G t x` of a time-dependent vector
field `G : ℝ → E → E` over `[0, T]`. When `T = 0`, `0⁻¹ = 0` gives `0`. -/
noncomputable def averagedVectorField (T : ℝ) (G : ℝ → E → E) (x : E) : E :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, G t x

/-- Function-level defining equality for `PaperLib.Dynamics.averagedVectorField`. -/
theorem averagedVectorField_def (T : ℝ) (G : ℝ → E → E) :
    averagedVectorField T G = fun x ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, G t x := by
  funext x
  rw [averagedVectorField]

/-- Pointwise evaluation of `PaperLib.Dynamics.averagedVectorField`. -/
theorem averagedVectorField_apply (T : ℝ) (G : ℝ → E → E) (x : E) :
    averagedVectorField T G x = T⁻¹ • ∫ t in (0 : ℝ)..T, G t x := by
  rw [averagedVectorField]

/-- Over a zero period `T = 0`, the period-averaged vector field vanishes identically. -/
@[simp, grind =]
theorem averagedVectorField_zero_period (G : ℝ → E → E) (x : E) :
    averagedVectorField 0 G x = 0 := by
  simp [averagedVectorField]

/-- On a real Banach space, the period average of a time-independent constant field `fun _ _ ↦ v₀`
over any nonzero period `T ≠ 0` equals `v₀`. -/
@[simp]
theorem averagedVectorField_const [CompleteSpace E] {T : ℝ} (hT : T ≠ 0) (v₀ : E) (x : E) :
    averagedVectorField T (fun _ _ ↦ v₀) x = v₀ := by
  simp [averagedVectorField, smul_smul, hT]

/-- On a real Banach space, the period average of an autonomous vector field `fun _ y ↦ f y` over
any nonzero period `T ≠ 0` equals `f`. -/
theorem averagedVectorField_autonomous [CompleteSpace E] {T : ℝ} (hT : T ≠ 0) (f : E → E) (x : E) :
    averagedVectorField T (fun _ y ↦ f y) x = f x := by
  simp [averagedVectorField, smul_smul, hT]

/-- The period-averaged vector field of the identically zero field is zero. -/
@[simp, grind =]
theorem averagedVectorField_zero (T : ℝ) (x : E) :
    averagedVectorField T (0 : ℝ → E → E) x = 0 := by
  simp [averagedVectorField]

/-- Scalar homogeneity of `PaperLib.Dynamics.averagedVectorField`. -/
theorem averagedVectorField_smul (T c : ℝ) (G : ℝ → E → E) (x : E) :
    averagedVectorField T (fun t y ↦ c • G t y) x = c • averagedVectorField T G x := by
  rw [averagedVectorField_apply, averagedVectorField_apply, intervalIntegral.integral_smul,
    smul_comm]

/-- Pointwise additivity of `PaperLib.Dynamics.averagedVectorField` for interval-integrable
fields. -/
theorem averagedVectorField_add {T : ℝ} {G₁ G₂ : ℝ → E → E} {x : E}
    (h₁ : IntervalIntegrable (fun t ↦ G₁ t x) volume 0 T)
    (h₂ : IntervalIntegrable (fun t ↦ G₂ t x) volume 0 T) :
    averagedVectorField T (fun t y ↦ G₁ t y + G₂ t y) x =
      averagedVectorField T G₁ x + averagedVectorField T G₂ x := by
  rw [averagedVectorField_apply, averagedVectorField_apply, averagedVectorField_apply,
    intervalIntegral.integral_add h₁ h₂, smul_add]

/-- Pointwise subtraction of `PaperLib.Dynamics.averagedVectorField` for interval-integrable
fields. -/
theorem averagedVectorField_sub {T : ℝ} {G₁ G₂ : ℝ → E → E} {x : E}
    (h₁ : IntervalIntegrable (fun t ↦ G₁ t x) volume 0 T)
    (h₂ : IntervalIntegrable (fun t ↦ G₂ t x) volume 0 T) :
    averagedVectorField T (fun t y ↦ G₁ t y - G₂ t y) x =
      averagedVectorField T G₁ x - averagedVectorField T G₂ x := by
  rw [averagedVectorField_apply, averagedVectorField_apply, averagedVectorField_apply,
    intervalIntegral.integral_sub h₁ h₂, smul_sub]

/-- Time-shift invariance of `PaperLib.Dynamics.averagedVectorField` when `G` is `T`-periodic in
time. -/
theorem averagedVectorField_periodic_shift {T : ℝ} {G : ℝ → E → E}
    (hper : ∀ t x, G (t + T) x = G t x) (t₀ : ℝ) (x : E) :
    averagedVectorField T (fun t y ↦ G (t + t₀) y) x = averagedVectorField T G x := by
  rw [averagedVectorField_apply, averagedVectorField_apply,
    intervalIntegral.integral_comp_add_right (fun t ↦ G t x) t₀]
  have hper_x : Function.Periodic (fun t ↦ G t x) T := fun t ↦ hper t x
  have h1 := hper_x.intervalIntegral_add_eq t₀ 0
  rw [zero_add] at h1
  rw [zero_add, add_comm T t₀, h1]

/-- Swapping `(t, x)` to `(x, t)` preserves `C^n` regularity from `Icc 0 T ×ˢ Ω` to
`Ω ×ˢ Icc 0 T`. -/
private lemma contDiffOn_swap_uncurry {n : ℕ∞} {T : ℝ} {Ω : Set E} {G : ℝ → E → E}
    (hG : ContDiffOn ℝ n (Function.uncurry G) (Icc 0 T ×ˢ Ω)) :
    ContDiffOn ℝ n (Function.uncurry fun x t ↦ G t x) (Ω ×ˢ Icc 0 T) := by
  have hswap : ContDiffOn ℝ n (fun p : E × ℝ ↦ (p.2, p.1)) (Ω ×ˢ Icc 0 T) :=
    contDiffOn_snd.prodMk contDiffOn_fst
  exact hG.comp hswap fun p hp ↦ ⟨hp.2, hp.1⟩

/-- **Leibniz Fréchet derivative of the period-averaged vector field** on `Icc 0 T ×ˢ Ω`: if
`0 < T`, `Ω` is open, `a ∈ Ω`, and `Function.uncurry G` is `C¹` on `Icc 0 T ×ˢ Ω`, then
`averagedVectorField T G` has Fréchet derivative `T⁻¹ • ∫ t in 0..T, fderiv ℝ (G t) a` at `a`. -/
theorem hasFDerivAt_averagedVectorField_of_Icc {T : ℝ} (hT : 0 < T) {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) {G : ℝ → E → E}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (Icc 0 T ×ˢ Ω)) :
    HasFDerivAt (averagedVectorField T G)
      (T⁻¹ • ∫ t in (0 : ℝ)..T, fderiv ℝ (G t) a) a := by
  have hswap := contDiffOn_swap_uncurry hG
  have hint := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := fun x t ↦ G t x)
    (hΩ.mem_nhds ha) isCompact_Icc (s := Ioc 0 T) measure_Ioc_lt_top.ne Ioc_subset_Icc_self hswap
  have heq_fn : averagedVectorField T G = fun x ↦ T⁻¹ • ∫ t in Ioc 0 T, G t x := by
    ext x
    rw [averagedVectorField_apply, intervalIntegral.integral_of_le hT.le]
  have heq_fd : (∫ t in (0 : ℝ)..T, fderiv ℝ (G t) a) =
      ∫ t in Ioc 0 T, fderiv ℝ (fun x ↦ G t x) a :=
    intervalIntegral.integral_of_le hT.le
  rw [heq_fn, heq_fd]
  exact hint.const_smul T⁻¹

/-- **Leibniz Fréchet derivative of the period-averaged vector field**: if `0 < T`, `Ω` is open,
`a ∈ Ω`, and `Function.uncurry G` is `C¹` on `univ ×ˢ Ω`, then `averagedVectorField T G` has
Fréchet derivative `T⁻¹ • ∫ t in 0..T, fderiv ℝ (G t) a` at `a`. -/
theorem hasFDerivAt_averagedVectorField {T : ℝ} (hT : 0 < T) {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) {G : ℝ → E → E}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (univ ×ˢ Ω)) :
    HasFDerivAt (averagedVectorField T G)
      (T⁻¹ • ∫ t in (0 : ℝ)..T, fderiv ℝ (G t) a) a :=
  hasFDerivAt_averagedVectorField_of_Icc hT hΩ ha
    (hG.mono (prod_mono (subset_univ _) Subset.rfl))

/-- Formula for `fderiv ℝ (averagedVectorField T G) a` when `Function.uncurry G` is `C¹` on
`Icc 0 T ×ˢ Ω`. -/
theorem fderiv_averagedVectorField_of_Icc {T : ℝ} (hT : 0 < T) {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) {G : ℝ → E → E}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (Icc 0 T ×ˢ Ω)) :
    fderiv ℝ (averagedVectorField T G) a = T⁻¹ • ∫ t in (0 : ℝ)..T, fderiv ℝ (G t) a :=
  (hasFDerivAt_averagedVectorField_of_Icc hT hΩ ha hG).fderiv

/-- Formula for `fderiv ℝ (averagedVectorField T G) a` when `Function.uncurry G` is `C¹` on
`univ ×ˢ Ω`. -/
theorem fderiv_averagedVectorField {T : ℝ} (hT : 0 < T) {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) {G : ℝ → E → E}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (univ ×ˢ Ω)) :
    fderiv ℝ (averagedVectorField T G) a = T⁻¹ • ∫ t in (0 : ℝ)..T, fderiv ℝ (G t) a :=
  (hasFDerivAt_averagedVectorField hT hΩ ha hG).fderiv

/-- Evaluating `fderiv ℝ (averagedVectorField T G) a` on a vector `v : E` pushes application inside
the Bochner integral. -/
theorem fderiv_averagedVectorField_apply {T : ℝ} (hT : 0 < T)
    {Ω : Set E} (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω) {G : ℝ → E → E}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (univ ×ˢ Ω)) (v : E) :
    fderiv ℝ (averagedVectorField T G) a v =
      T⁻¹ • ∫ t in (0 : ℝ)..T, fderiv ℝ (G t) a v := by
  rw [fderiv_averagedVectorField hT hΩ ha hG, smul_apply]
  congr 1
  have hswap := contDiffOn_swap_uncurry
    (hG.mono (prod_mono (subset_univ (Icc 0 T)) Subset.rfl))
  have hcont_fd : ContinuousOn (fun p : E × ℝ ↦ fderiv ℝ (fun y ↦ G p.2 y) p.1)
      (Ω ×ˢ Icc 0 T) :=
    (hswap.fderiv_left hΩ (n := 0)).continuousOn
  have hcont_t : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (G t) a) (Icc 0 T) :=
    hcont_fd.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨ha, ht⟩
  have hint : IntegrableOn (fun t ↦ fderiv ℝ (G t) a) (Ioc 0 T) volume :=
    hcont_t.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  exact ContinuousLinearMap.integral_apply hint v

/-- **`C^n` smoothness of the period-averaged vector field** on `Icc 0 T ×ˢ Ω`: for any `n : ℕ∞`,
if `0 ≤ T`, `Ω` is open, and `Function.uncurry G` is `C^n` on `Icc 0 T ×ˢ Ω`, then
`averagedVectorField T G` is `C^n` on `Ω`. -/
theorem contDiffOn_averagedVectorField_of_Icc {n : ℕ∞} {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set E} (hΩ : IsOpen Ω) {G : ℝ → E → E}
    (hG : ContDiffOn ℝ n (Function.uncurry G) (Icc 0 T ×ˢ Ω)) :
    ContDiffOn ℝ n (averagedVectorField T G) Ω := by
  have hswap := contDiffOn_swap_uncurry hG
  have hparam := hswap.parametric_integral (μ := volume) hΩ isCompact_Icc
    (s₀ := Ioc 0 T) Ioc_subset_Icc_self measure_Ioc_lt_top.ne
  have heq : averagedVectorField T G = fun x ↦ T⁻¹ • ∫ t in Ioc 0 T, G t x := by
    ext x
    rw [averagedVectorField_apply, intervalIntegral.integral_of_le hT]
  rw [heq]
  exact hparam.const_smul T⁻¹

/-- **`C^n` smoothness of the period-averaged vector field**: for any `n : ℕ∞`, if `0 ≤ T`, `Ω` is
open, and `Function.uncurry G` is `C^n` on `univ ×ˢ Ω`, then `averagedVectorField T G` is `C^n` on
`Ω`. -/
theorem contDiffOn_averagedVectorField {n : ℕ∞} {T : ℝ} (hT : 0 ≤ T)
    {Ω : Set E} (hΩ : IsOpen Ω) {G : ℝ → E → E}
    (hG : ContDiffOn ℝ n (Function.uncurry G) (univ ×ˢ Ω)) :
    ContDiffOn ℝ n (averagedVectorField T G) Ω :=
  contDiffOn_averagedVectorField_of_Icc hT hΩ
    (hG.mono (prod_mono (subset_univ _) Subset.rfl))

/-- Global `C^n` smoothness of `PaperLib.Dynamics.averagedVectorField` when `Function.uncurry G`
is globally `C^n`. -/
theorem contDiff_averagedVectorField {n : ℕ∞} {T : ℝ} (hT : 0 ≤ T) {G : ℝ → E → E}
    (hG : ContDiff ℝ n (Function.uncurry G)) :
    ContDiff ℝ n (averagedVectorField T G) :=
  contDiffOn_univ.mp (contDiffOn_averagedVectorField hT isOpen_univ hG.contDiffOn)

end AveragedVectorField

/-! ## First-Order Periodic Averaging Theorem -/

/-- Shifts any `t : ℝ` into `[0, T]` (`0 < T`) by subtracting `⌊t / T⌋ * T`, preserving values of
any `T`-periodic map. -/
private lemma periodic_modPeriod_mem_Icc {F : Type*} {T : ℝ} (hT : 0 < T) (t : ℝ) :
    t - (⌊t / T⌋ : ℝ) * T ∈ Icc 0 T ∧
      ∀ {y : ℝ → F}, Function.Periodic y T → y t = y (t - (⌊t / T⌋ : ℝ) * T) := by
  have hfl : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le _
  have hlt : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hT] at hfl
  rw [div_lt_iff₀ hT] at hlt
  refine ⟨⟨by linarith, by linarith⟩, fun hy ↦ ?_⟩
  simpa only [sub_add_cancel] using hy.int_mul ⌊t / T⌋ (t - (⌊t / T⌋ : ℝ) * T)

section FirstOrderAveraging

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Assembles `(ε, x₀)` and a path `q : C(Icc 0 1, E)` with the scaled time coordinate `T * s` into
a continuous path in `ℝ × E × ℝ`. -/
private noncomputable def averagingInput (T : ℝ)
    (w : (ℝ × E) × C(Icc (0 : ℝ) 1, E)) : C(Icc (0 : ℝ) 1, ℝ × E × ℝ) :=
  ⟨fun s ↦ (T * (s : ℝ), w.2 s, w.1.1), by fun_prop⟩

omit [NormedSpace ℝ E] in
@[simp]
private lemma averagingInput_apply (T : ℝ) (w : (ℝ × E) × C(Icc (0 : ℝ) 1, E))
    (s : Icc (0 : ℝ) 1) :
    averagingInput T w s = (T * (s : ℝ), w.2 s, w.1.1) := rfl

/-- `averagingInput T` is smooth (`C^∞`) because it is the sum of a continuous linear map and a
constant path `(T * s, 0, 0)`. -/
private lemma contDiff_averagingInput (T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (averagingInput (E := E) T) := by
  let L₁ : (ℝ × E) × C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E × ℝ) :=
    (((ContinuousLinearMap.inl ℝ E ℝ).compLeftContinuous ℝ _).comp
      (ContinuousLinearMap.snd ℝ (ℝ × E) C(Icc (0 : ℝ) 1, E))) +
    (((ContinuousLinearMap.inr ℝ E ℝ).compLeftContinuous ℝ _).comp
      ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp
        ((ContinuousLinearMap.fst ℝ ℝ E).comp
          (ContinuousLinearMap.fst ℝ (ℝ × E) C(Icc (0 : ℝ) 1, E)))))
  let L : (ℝ × E) × C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ × E × ℝ) :=
    ((ContinuousLinearMap.inr ℝ ℝ (E × ℝ)).compLeftContinuous ℝ _).comp L₁
  let c₀ : C(Icc (0 : ℝ) 1, ℝ × E × ℝ) := ⟨fun s ↦ (T * (s : ℝ), (0 : E), (0 : ℝ)), by fun_prop⟩
  have heq : averagingInput (E := E) T = fun w ↦ c₀ + L w := by
    ext w s <;> simp [averagingInput, c₀, L, L₁]
  rw [heq]
  exact contDiff_const.add L.contDiff

omit [NormedSpace ℝ E] in
/-- Openness of the parameter-path domain where `ε ∈ Ioo (-ε₀) ε₀` and `q` stays in `Ω`. -/
private lemma isOpen_averagingDomain {ε₀ : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) :
    IsOpen {w : (ℝ × E) × C(Icc (0 : ℝ) 1, E) |
      w.1.1 ∈ Ioo (-ε₀) ε₀ ∧ ∀ s : Icc (0 : ℝ) 1, w.2 s ∈ Ω} := by
  have h1 : IsOpen {w : (ℝ × E) × C(Icc (0 : ℝ) 1, E) | w.1.1 ∈ Ioo (-ε₀) ε₀} :=
    isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)
  have h2 : IsOpen {w : (ℝ × E) × C(Icc (0 : ℝ) 1, E) | ∀ s : Icc (0 : ℝ) 1, w.2 s ∈ Ω} := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hnear := continuous_snd.continuousAt.eventually
      (ContinuousMap.eventually_mapsTo isCompact_univ hΩ (fun s _ ↦ hw s))
    filter_upwards [hnear] with w' hw' s
    exact hw' (mem_univ s)
  exact h1.inter h2

/-- Rescaled integrated drift operator on `C(Icc 0 1, E)`, totalized outside the smoothness domain
via `ContinuousMap.mkD`. -/
private noncomputable def averagingDrift (T : ℝ) (G : ℝ → E → E) (R : ℝ → E → ℝ → E)
    (w : (ℝ × E) × C(Icc (0 : ℝ) 1, E)) : C(Icc (0 : ℝ) 1, E) :=
  ContinuousMap.unitIntervalIntegral
    (ContinuousMap.mkD
      (fun s ↦ (fun p : ℝ × E × ℝ ↦ T • (G p.1 p.2.1 + p.2.2 • R p.1 p.2.1 p.2.2))
        (averagingInput T w s)) 0)

/-- The Picard residual `q - const x₀ - ε • averagingDrift T G R ((ε, x₀), q)`. -/
private noncomputable def averagingResidual (T : ℝ) (G : ℝ → E → E) (R : ℝ → E → ℝ → E)
    (w : (ℝ × E) × C(Icc (0 : ℝ) 1, E)) : C(Icc (0 : ℝ) 1, E) :=
  w.2 - ContinuousMap.const _ w.1.2 - w.1.1 • averagingDrift T G R w

private lemma contDiffOn_averagingDrift {T ε₀ : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    {G : ℝ → E → E}
    (hG : ContDiffOn ℝ 2 (fun p : ℝ × E ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → E → ℝ → E}
    (hR : ContDiffOn ℝ 2 (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2)
      (univ ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀)) :
    ContDiffOn ℝ 2 (averagingDrift T G R)
      {w : (ℝ × E) × C(Icc (0 : ℝ) 1, E) |
        w.1.1 ∈ Ioo (-ε₀) ε₀ ∧ ∀ s : Icc (0 : ℝ) 1, w.2 s ∈ Ω} := by
  let S₀ : Set (ℝ × E × ℝ) := univ ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀
  have hS₀ : IsOpen S₀ := isOpen_univ.prod (hΩ.prod isOpen_Ioo)
  let K : ℝ × E × ℝ → E := fun p ↦ T • (G p.1 p.2.1 + p.2.2 • R p.1 p.2.1 p.2.2)
  have hK : ContDiffOn ℝ 2 K S₀ := by
    have hprojG : ContDiff ℝ 2 (fun p : ℝ × E × ℝ ↦ (p.1, p.2.1)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hG' : ContDiffOn ℝ 2 (fun p : ℝ × E × ℝ ↦ G p.1 p.2.1) S₀ :=
      hG.comp hprojG.contDiffOn fun p hp ↦ ⟨mem_univ _, hp.2.1⟩
    have hε : ContDiffOn ℝ 2 (fun p : ℝ × E × ℝ ↦ p.2.2) S₀ :=
      (contDiff_snd.comp contDiff_snd).contDiffOn
    exact (hG'.add (hε.smul hR)).const_smul T
  intro w hw
  have hmap : ∀ s : Icc (0 : ℝ) 1, averagingInput T w s ∈ S₀ :=
    fun s ↦ ⟨mem_univ _, hw.2 s, hw.1⟩
  have hcomp :=
    (ContinuousMap.contDiffAt_mkD_comp.{u, 0} (E := ℝ × E × ℝ) (F := E) (2 : ℕ∞) hS₀
      (by exact_mod_cast hK) hmap 0).comp w
      ((contDiff_averagingInput (E := E) T).of_le le_top).contDiffAt
  have hI : ContDiff ℝ 2
      (ContinuousMap.unitIntervalIntegral : C(Icc (0 : ℝ) 1, E) → C(Icc (0 : ℝ) 1, E)) :=
    ContinuousLinearMap.contDiff _
  exact (hI.comp_contDiffAt w (by exact_mod_cast hcomp)).contDiffWithinAt

private lemma contDiffOn_averagingResidual {T ε₀ : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    {G : ℝ → E → E}
    (hG : ContDiffOn ℝ 2 (fun p : ℝ × E ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → E → ℝ → E}
    (hR : ContDiffOn ℝ 2 (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2)
      (univ ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀)) :
    ContDiffOn ℝ 2 (averagingResidual T G R)
      {w : (ℝ × E) × C(Icc (0 : ℝ) 1, E) |
        w.1.1 ∈ Ioo (-ε₀) ε₀ ∧ ∀ s : Icc (0 : ℝ) 1, w.2 s ∈ Ω} := by
  let W : Set ((ℝ × E) × C(Icc (0 : ℝ) 1, E)) :=
    {w | w.1.1 ∈ Ioo (-ε₀) ε₀ ∧ ∀ s : Icc (0 : ℝ) 1, w.2 s ∈ Ω}
  have hdrift : ContDiffOn ℝ 2 (averagingDrift T G R) W := contDiffOn_averagingDrift hΩ hG hR
  have hconstL : ContDiff ℝ 2
      (fun w : (ℝ × E) × C(Icc (0 : ℝ) 1, E) ↦ ContinuousMap.const (Icc (0 : ℝ) 1) w.1.2) :=
    ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp
      ((ContinuousLinearMap.snd ℝ ℝ E).comp
        (ContinuousLinearMap.fst ℝ (ℝ × E) C(Icc (0 : ℝ) 1, E)))).contDiff
  have hε : ContDiffOn ℝ 2 (fun w : (ℝ × E) × C(Icc (0 : ℝ) 1, E) ↦ w.1.1) W :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  exact (contDiffOn_snd.sub hconstL.contDiffOn).sub (hε.smul hdrift)

private lemma averagingDrift_apply_of_mem {T ε₀ : ℝ} {Ω : Set E}
    {G : ℝ → E → E} (hG : ContinuousOn (fun p : ℝ × E ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → E → ℝ → E}
    (hR : ContinuousOn (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2) (univ ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀))
    {w : (ℝ × E) × C(Icc (0 : ℝ) 1, E)}
    (hw : w.1.1 ∈ Ioo (-ε₀) ε₀ ∧ ∀ s : Icc (0 : ℝ) 1, w.2 s ∈ Ω)
    (s : Icc (0 : ℝ) 1) :
    averagingDrift T G R w s =
      ∫ r in (0 : ℝ)..s, T • (G (T * (projIcc 0 1 zero_le_one r : ℝ))
        (w.2 (projIcc 0 1 zero_le_one r)) +
        w.1.1 • R (T * (projIcc 0 1 zero_le_one r : ℝ))
          (w.2 (projIcc 0 1 zero_le_one r)) w.1.1) := by
  have hcont : Continuous (fun t : Icc (0 : ℝ) 1 ↦
      T • (G (T * (t : ℝ)) (w.2 t) + w.1.1 • R (T * (t : ℝ)) (w.2 t) w.1.1)) := by
    have hG_c : Continuous (fun t : Icc (0 : ℝ) 1 ↦ G (T * (t : ℝ)) (w.2 t)) :=
      hG.comp_continuous (f := fun t : Icc (0 : ℝ) 1 ↦ (T * (t : ℝ), w.2 t))
        (by fun_prop) fun t ↦ ⟨mem_univ _, hw.2 t⟩
    have hR_c : Continuous (fun t : Icc (0 : ℝ) 1 ↦ R (T * (t : ℝ)) (w.2 t) w.1.1) :=
      hR.comp_continuous (f := fun t : Icc (0 : ℝ) 1 ↦ (T * (t : ℝ), w.2 t, w.1.1))
        (by fun_prop) fun t ↦ ⟨mem_univ _, hw.2 t, hw.1⟩
    exact (hG_c.add (continuous_const.smul hR_c)).const_smul T
  have hmk : ContinuousMap.mkD
      (fun t : Icc (0 : ℝ) 1 ↦
        (fun p : ℝ × E × ℝ ↦ T • (G p.1 p.2.1 + p.2.2 • R p.1 p.2.1 p.2.2))
          (averagingInput T w t)) 0 = ⟨_, hcont⟩ :=
    ContinuousMap.mkD_of_continuous hcont
  rw [averagingDrift, hmk, ContinuousMap.unitIntervalIntegral_apply]
  rfl

/-- Nonzero scalar multiples of invertible continuous linear maps remain invertible. -/
private lemma isInvertible_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) {L : E →L[ℝ] E}
    (hL : L.IsInvertible) : (c • L).IsInvertible := by
  rcases hL with ⟨e, rfl⟩
  let e' : E ≃L[ℝ] E :=
    { toLinearEquiv :=
        { toFun := fun x ↦ c • e x
          map_add' := fun x y ↦ by simp [smul_add]
          map_smul' := fun r x ↦ by simp [smul_comm c r]
          invFun := fun y ↦ e.symm (c⁻¹ • y)
          left_inv := fun x ↦ by simp [smul_smul, hc]
          right_inv := fun y ↦ by simp [smul_smul, hc] }
      continuous_toFun := continuous_const.smul e.continuous
      continuous_invFun := e.symm.continuous.comp (continuous_const.smul continuous_id) }
  exact ⟨e', by ext x; rfl⟩

/-- **First-Order Periodic Averaging Theorem (Banach spaces)**: if `G` and `R` are `C²` and
`T`-periodic in time (`0 < T`), and `a ∈ Ω` is a simple equilibrium of `averagedVectorField T G`
(`averagedVectorField T G a = 0` with invertible Fréchet derivative), then for sufficiently small
`ε ∈ (-ε₁, ε₁)` the perturbed equation `x'(t) = ε • G t (x t) + ε ^ 2 • R t (x t) ε` admits a
family of global `T`-periodic solutions in `Ω` with `C²` initial-condition curve `ε ↦ x 0 ε`
anchored at `a`, uniform `O(|ε|)` proximity `‖x t ε - a‖ ≤ C * |ε|`, and local uniqueness in an
open neighborhood `V ⊆ Ω` of `a` for `ε ≠ 0`. -/
theorem exists_periodic_orbit_firstOrderAveraging [CompleteSpace E]
    {T ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀)
    {Ω : Set E} (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω)
    {G : ℝ → E → E}
    (hG : ContDiffOn ℝ 2 (fun p : ℝ × E ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → E → ℝ → E}
    (hR : ContDiffOn ℝ 2 (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2)
      (univ ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀))
    (hG_per : ∀ t x, G (t + T) x = G t x)
    (hR_per : ∀ t x ε, R (t + T) x ε = R t x ε)
    (havg : averagedVectorField T G a = 0)
    (hinv : (fderiv ℝ (averagedVectorField T G) a).IsInvertible) :
    ∃ ε₁ ∈ Ioo 0 ε₀, ∃ x : ℝ → ℝ → E,
      (∀ ε ∈ Ioo (-ε₁) ε₁, Function.Periodic (fun t ↦ x t ε) T) ∧
      (∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t, x t ε ∈ Ω) ∧
      (∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t,
        HasDerivAt (fun s ↦ x s ε) (ε • G t (x t ε) + ε ^ 2 • R t (x t ε) ε) t) ∧
      (∀ t, x t 0 = a) ∧
      ContDiffOn ℝ 2 (fun ε ↦ x 0 ε) (Ioo (-ε₁) ε₁) ∧
      (∃ C > 0, ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t, ‖x t ε - a‖ ≤ C * |ε|) ∧
      Tendsto (fun ε ↦ x 0 ε) (𝓝 0) (𝓝 a) ∧
      (∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ⊆ Ω ∧
        ∀ ε ∈ Ioo (-ε₁) ε₁, ε ≠ 0 → ∀ y : ℝ → E,
          Function.Periodic y T → (∀ t, y t ∈ V) →
          (∀ t, HasDerivAt y (ε • G t (y t) + ε ^ 2 • R t (y t) ε) t) →
          y = fun t ↦ x t ε) := by
  -- Stage 1: Solve the rescaled Picard residual on `((ℝ × E) × C(Icc 0 1, E))` via `C²` IFT.
  let W : Set ((ℝ × E) × C(Icc (0 : ℝ) 1, E)) :=
    {w | w.1.1 ∈ Ioo (-ε₀) ε₀ ∧ ∀ s : Icc (0 : ℝ) 1, w.2 s ∈ Ω}
  have hW : IsOpen W := isOpen_averagingDomain hΩ
  let u₀ : (ℝ × E) × C(Icc (0 : ℝ) 1, E) := ((0, a), ContinuousMap.const _ a)
  have hu₀ : u₀ ∈ W := ⟨⟨by linarith, hε₀⟩, fun _ ↦ ha⟩
  let P := averagingResidual T G R
  have hP_smooth : ContDiffOn ℝ 2 P W := contDiffOn_averagingResidual hΩ hG hR
  have hP_at : ContDiffAt ℝ 2 P u₀ := hP_smooth.contDiffAt (hW.mem_nhds hu₀)
  have h2ne : (2 : ℕ∞ω) ≠ 0 := by simp
  have hP_zero_slice (x₀ : E) (q : C(Icc (0 : ℝ) 1, E)) :
      P ((0, x₀), q) = q - ContinuousMap.const _ x₀ := by
    simp [P, averagingResidual]
  have hP_base : P u₀ = 0 := by
    simp [u₀, hP_zero_slice]
  have hP_inv : (fderiv ℝ P u₀ ∘L
      ContinuousLinearMap.inr ℝ (ℝ × E) C(Icc (0 : ℝ) 1, E)).IsInvertible := by
    have hpart : HasFDerivAt (fun q : C(Icc (0 : ℝ) 1, E) ↦ P ((0, a), q))
        (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E)) (ContinuousMap.const _ a) := by
      simp_rw [hP_zero_slice]
      exact (hasStrictFDerivAt_sub_const (ContinuousMap.const _ a)).hasFDerivAt
    have heq := ((hP_at.differentiableAt h2ne).hasFDerivAt.comp (ContinuousMap.const _ a)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0, a) (ContinuousMap.const _ a))).unique hpart
    rw [heq]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  let γ : ℝ × E → C(Icc (0 : ℝ) 1, E) := hP_at.implicitFunction h2ne hP_inv
  obtain ⟨U_γ, hU_γ, hp₀U_γ, hγ_smooth⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hP_smooth hW hu₀ h2ne hP_inv
  have hγ_base : γ (0, a) = ContinuousMap.const _ a :=
    hP_at.implicitFunction_apply_self h2ne hP_inv
  obtain ⟨r_P, hr_P_pos, hr_P_ball⟩ :=
    Metric.mem_nhds_iff.mp (hP_at.eventually_apply_eq_iff_implicitFunction h2ne hP_inv)
  have hγ_at : ContDiffAt ℝ 2 γ (0, a) := hγ_smooth.contDiffAt (hU_γ.mem_nhds hp₀U_γ)
  have hγ_eq : ∀ᶠ p in 𝓝 (0, a), P (p, γ p) = 0 := by
    filter_upwards [hP_at.eventually_apply_implicitFunction h2ne hP_inv] with p hp
    rw [hp, hP_base]
  have hγ_mem : ∀ᶠ p in 𝓝 (0, a), (p, γ p) ∈ W :=
    (continuousAt_id.prodMk hγ_at.continuousAt).eventually
      (hW.mem_nhds (by simpa [u₀, hγ_base] using hu₀))
  obtain ⟨V_γ, hV_γ_sub, hV_γ, hp₀V_γ⟩ := _root_.mem_nhds_iff.mp (hγ_eq.and hγ_mem)
  let U₁ : Set (ℝ × E) := U_γ ∩ V_γ
  have hU₁ : IsOpen U₁ := hU_γ.inter hV_γ
  have hp₀U₁ : (0, a) ∈ U₁ := ⟨hp₀U_γ, hp₀V_γ⟩
  have hγ_U₁ : ContDiffOn ℝ 2 γ U₁ := hγ_smooth.mono inter_subset_left
  have hγ_zero (x₀ : E) (hx₀ : (0, x₀) ∈ U₁) : γ (0, x₀) = ContinuousMap.const _ x₀ := by
    have h0 := (hV_γ_sub hx₀.2).1
    rw [hP_zero_slice, sub_eq_zero] at h0
    exact h0
  -- Stage 2: Define the `C²` reduced displacement map `F (ε, x₀)` by evaluating the drift at `1`.
  let oneIcc : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let zeroIcc : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let ev₁ : C(Icc (0 : ℝ) 1, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ oneIcc
  let J := averagingDrift T G R
  let F : ℝ × E → E := fun p ↦ ev₁ (J (p, γ p))
  have hJ_smooth : ContDiffOn ℝ 2 J W := contDiffOn_averagingDrift hΩ hG hR
  have hF_smooth : ContDiffOn ℝ 2 F U₁ :=
    ev₁.contDiff.contDiffOn.comp
      (hJ_smooth.comp (contDiffOn_id.prodMk hγ_U₁) fun p hp ↦ (hV_γ_sub hp.2).2)
      (mapsTo_univ _ _)
  have hF_zero (x₀ : E) (hx₀ : (0, x₀) ∈ U₁) :
      F (0, x₀) = T • averagedVectorField T G x₀ := by
    have hw : ((0, x₀), γ (0, x₀)) ∈ W := (hV_γ_sub hx₀.2).2
    have hγ0 := hγ_zero x₀ hx₀
    change J ((0, x₀), γ (0, x₀)) oneIcc = T • averagedVectorField T G x₀
    rw [averagingDrift_apply_of_mem hG.continuousOn hR.continuousOn hw oneIcc]
    simp only [hγ0, ContinuousMap.const_apply, zero_smul, add_zero, oneIcc,
      intervalIntegral.integral_smul]
    have hcongr : ∫ r in (0 : ℝ)..1, G (T * (projIcc 0 1 zero_le_one r : ℝ)) x₀ =
        ∫ r in (0 : ℝ)..1, G (T * r) x₀ := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le zero_le_one] at hr
      rw [projIcc_of_mem zero_le_one hr]
    rw [hcongr, intervalIntegral.integral_comp_mul_left (fun t ↦ G t x₀) hT.ne', mul_zero,
      mul_one, averagedVectorField_apply]
  have hF_base : F (0, a) = 0 := by
    rw [hF_zero a hp₀U₁, havg, smul_zero]
  have hF_at : ContDiffAt ℝ 2 F (0, a) := hF_smooth.contDiffAt (hU₁.mem_nhds hp₀U₁)
  have hF_inv : (fderiv ℝ F (0, a) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible := by
    have hV₀_nhds : {x₀ : E | (0, x₀) ∈ U₁} ∈ 𝓝 a :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU₁.mem_nhds hp₀U₁)
    have hev : (fun x₀ ↦ F (0, x₀)) =ᶠ[𝓝 a] (fun x₀ ↦ T • averagedVectorField T G x₀) := by
      filter_upwards [hV₀_nhds] with x₀ hx₀
      exact hF_zero x₀ hx₀
    have hG_c1 : ContDiffOn ℝ 1 (Function.uncurry G) (univ ×ˢ Ω) := hG.of_le one_le_two
    have hpart : HasFDerivAt (fun x₀ ↦ F (0, x₀))
        (T • fderiv ℝ (averagedVectorField T G) a) a :=
      ((hasFDerivAt_averagedVectorField hT hΩ ha
        hG_c1).differentiableAt.hasFDerivAt.const_smul T).congr_of_eventuallyEq hev
    have heq := ((hF_at.differentiableAt h2ne).hasFDerivAt.comp a
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) a)).unique hpart
    rw [heq]
    exact isInvertible_smul_of_ne_zero hT.ne' hinv
  let ξ : ℝ → E := hF_at.implicitFunction h2ne hF_inv
  obtain ⟨U_ξ, hU_ξ, h0U_ξ, hξ_smooth⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hF_smooth hU₁ hp₀U₁ h2ne hF_inv
  have hξ_base : ξ 0 = a := hF_at.implicitFunction_apply_self h2ne hF_inv
  have hξ_at : ContDiffAt ℝ 2 ξ 0 := hξ_smooth.contDiffAt (hU_ξ.mem_nhds h0U_ξ)
  have hξ_eq : ∀ᶠ ε in 𝓝 (0 : ℝ), F (ε, ξ ε) = 0 := by
    filter_upwards [hF_at.eventually_apply_implicitFunction h2ne hF_inv] with ε hε
    rw [hε, hF_base]
  have hξ_U₁ : ∀ᶠ ε in 𝓝 (0 : ℝ), (ε, ξ ε) ∈ U₁ :=
    (continuousAt_id.prodMk hξ_at.continuousAt).eventually
      (hU₁.mem_nhds (by simpa [hξ_base] using hp₀U₁))
  obtain ⟨r_F, hr_F_pos, hr_F_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU₁.mem_nhds hp₀U₁)
      (hF_at.eventually_apply_eq_iff_implicitFunction h2ne hF_inv))
  -- Stage 3: Obtain a uniform Lipschitz `O(|ε|)` bound on `Γ ε = γ (ε, ξ ε)` near `ε = 0`.
  let Γ : ℝ → C(Icc (0 : ℝ) 1, E) := fun ε ↦ γ (ε, ξ ε)
  have hΓ_at : ContDiffAt ℝ 1 Γ 0 := by
    have h2 : ContDiffAt ℝ 2 Γ 0 :=
      (hγ_U₁.contDiffAt (hU₁.mem_nhds (by simpa [hξ_base] using hp₀U₁))).comp 0
        (contDiffAt_id.prodMk hξ_at)
    exact h2.of_le one_le_two
  obtain ⟨L_lip, N_lip, hN_lip, hΓ_lip⟩ := hΓ_at.exists_lipschitzOnWith
  have hΓ_base : Γ 0 = ContinuousMap.const _ a := by
    simp [Γ, hξ_base, hγ_base]
  have hcomb : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ε ∈ U_ξ ∧ (ε, ξ ε) ∈ U₁ ∧ F (ε, ξ ε) = 0 ∧ ε ∈ N_lip :=
    Filter.inter_mem (hU_ξ.mem_nhds h0U_ξ) (hξ_U₁.and (hξ_eq.and hN_lip))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hcomb
  obtain ⟨r_Ω, hr_Ω_pos, hr_Ω_sub⟩ := Metric.isOpen_iff.mp hΩ a ha
  let r_V : ℝ := min r_Ω (min (r_F / 2) (r_P / 2))
  have hr_V_pos : 0 < r_V := lt_min hr_Ω_pos (lt_min (half_pos hr_F_pos) (half_pos hr_P_pos))
  let V : Set E := ball a r_V
  let ε₁ : ℝ := min (min (δ / 2) (ε₀ / 2)) (min (r_P / 2) (r_F / 2))
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min (half_pos hδ_pos) (half_pos hε₀))
    (lt_min (half_pos hr_P_pos) (half_pos hr_F_pos))
  have hε₁_lt : ε₁ < ε₀ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε₀)
  have hIoo_ball {ε : ℝ} (hε : ε ∈ Ioo (-ε₁) ε₁) : ε ∈ ball (0 : ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hle : ε₁ < δ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
    exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
  -- Stage 4: Rescale `[0, 1]` to `[0, T]` and glue periodically on `ℝ` for each `ε ∈ (-ε₁, ε₁)`.
  let f_rhs (ε : ℝ) (t : ℝ) (y : E) : E := ε • G t y + ε ^ 2 • R t y ε
  let x_loc (ε : ℝ) (t : ℝ) : E := Γ ε (projIcc 0 1 zero_le_one (t / T))
  have hx_periodic_exists (ε : ℝ) (hε : ε ∈ Ioo (-ε₁) ε₁) :
      ∃ y : ℝ → E, ODE.IsNonautPeriodicODESol T (f_rhs ε) y ∧
        EqOn y (x_loc ε) (Icc 0 T) ∧ ∀ t, y t ∈ Ω := by
    obtain ⟨_, hεU₁, hFε, _⟩ := hδ_ball (hIoo_ball hε)
    have hPε : P ((ε, ξ ε), Γ ε) = 0 := (hV_γ_sub hεU₁.2).1
    have hWε : ((ε, ξ ε), Γ ε) ∈ W := (hV_γ_sub hεU₁.2).2
    have hpicard_path : Γ ε = ContinuousMap.const _ (ξ ε) + ε • J ((ε, ξ ε), Γ ε) := by
      have h1 : Γ ε - ContinuousMap.const _ (ξ ε) - ε • J ((ε, ξ ε), Γ ε) = 0 := hPε
      exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h1)
    let g_int : ℝ → E := fun r ↦
      T • f_rhs ε (T * (projIcc 0 1 zero_le_one r : ℝ)) (Γ ε (projIcc 0 1 zero_le_one r))
    have hg_cont : Continuous g_int := by
      have hG_c : Continuous (fun r : ℝ ↦
          G (T * (projIcc 0 1 zero_le_one r : ℝ)) (Γ ε (projIcc 0 1 zero_le_one r))) :=
        hG.continuousOn.comp_continuous
          (f := fun r : ℝ ↦ (T * (projIcc 0 1 zero_le_one r : ℝ),
            Γ ε (projIcc 0 1 zero_le_one r)))
          (by fun_prop) fun r ↦ ⟨mem_univ _, hWε.2 _⟩
      have hR_c : Continuous (fun r : ℝ ↦
          R (T * (projIcc 0 1 zero_le_one r : ℝ)) (Γ ε (projIcc 0 1 zero_le_one r)) ε) :=
        hR.continuousOn.comp_continuous
          (f := fun r : ℝ ↦ (T * (projIcc 0 1 zero_le_one r : ℝ),
            Γ ε (projIcc 0 1 zero_le_one r), ε))
          (by fun_prop) fun r ↦ ⟨mem_univ _, hWε.2 _, hWε.1⟩
      exact ((continuous_const.smul hG_c).add (continuous_const.smul hR_c)).const_smul T
    have hpicard_eq (s : Icc (0 : ℝ) 1) :
        Γ ε s = ξ ε + ∫ r in (0 : ℝ)..s, g_int r := by
      have heval := congrArg (fun q : C(Icc (0 : ℝ) 1, E) ↦ q s) hpicard_path
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply,
        ContinuousMap.smul_apply] at heval
      rw [heval, averagingDrift_apply_of_mem hG.continuousOn hR.continuousOn hWε s,
        ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp only [g_int, f_rhs, smul_add, smul_comm ε T, smul_smul, sq]
      congr 1
      rw [show ε * (T * ε) = T * (ε * ε) by ring]
    have heqOn_unit : EqOn (fun r : ℝ ↦ Γ ε (projIcc 0 1 zero_le_one r))
        (fun r : ℝ ↦ ξ ε + ∫ v in (0 : ℝ)..r, g_int v) (Icc 0 1) := fun r hr ↦ by
      simp only [projIcc_of_mem zero_le_one hr]
      exact hpicard_eq ⟨r, hr⟩
    have hd_unit {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun r : ℝ ↦ Γ ε (projIcc 0 1 zero_le_one r))
          (g_int s) (Icc 0 1) s :=
      ((hg_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add
        (ξ ε)).hasDerivWithinAt.congr heqOn_unit (heqOn_unit hs)
    have hx_sol : ODE.IsNonautODESolOn (f_rhs ε) (x_loc ε) (Icc 0 (0 + T)) := by
      intro t ht
      rw [zero_add] at ht ⊢
      have hs_mem : t / T ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
      have hd_div : HasDerivWithinAt (fun r : ℝ ↦ r / T) T⁻¹ (Icc 0 T) t := by
        simpa only [one_div] using ((hasDerivAt_id' t).div_const T).hasDerivWithinAt
      have hmaps : MapsTo (fun r : ℝ ↦ r / T) (Icc 0 T) (Icc 0 1) :=
        fun r hr ↦ ⟨div_nonneg hr.1 hT.le, (div_le_one hT).mpr hr.2⟩
      have hcomp := (hd_unit hs_mem).scomp t hd_div hmaps
      have hval : T⁻¹ • g_int (t / T) = f_rhs ε t (x_loc ε t) := by
        dsimp only [g_int, x_loc]
        rw [smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
        rw [projIcc_of_mem zero_le_one hs_mem, mul_div_cancel₀ t hT.ne']
      simpa only [Function.comp_def, hval] using hcomp
    have hx_end : x_loc ε (0 + T) = x_loc ε 0 := by
      rw [zero_add]
      dsimp only [x_loc]
      have h1 : projIcc 0 1 zero_le_one (T / T) = oneIcc := by
        rw [div_self hT.ne']; exact projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
      have h0 : projIcc 0 1 zero_le_one (0 / T) = zeroIcc := by
        rw [zero_div]; exact projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
      rw [h1, h0]
      have he1 := congrArg (fun q : C(Icc (0 : ℝ) 1, E) ↦ q oneIcc) hpicard_path
      have he0 := congrArg (fun q : C(Icc (0 : ℝ) 1, E) ↦ q zeroIcc) hpicard_path
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply,
        ContinuousMap.smul_apply] at he1 he0
      change J ((ε, ξ ε), Γ ε) oneIcc = 0 at hFε
      have hJ0 : J ((ε, ξ ε), Γ ε) zeroIcc = 0 := by
        rw [averagingDrift_apply_of_mem hG.continuousOn hR.continuousOn hWε zeroIcc]
        simp [zeroIcc]
      rw [he1, he0, hFε, hJ0, smul_zero, add_zero]
    have hf_per (t : ℝ) (y : E) : f_rhs ε (t + T) y = f_rhs ε t y := by
      simp only [f_rhs, hG_per, hR_per]
    obtain ⟨y, hy1, hy2, hy3⟩ := ODE.exists_isNonautPeriodicODESol_of_eq_endpoint hT hf_per
      (fun t _ ↦ hWε.2 _) hx_sol hx_end
    rw [zero_add] at hy2
    exact ⟨y, hy1, hy2, hy3⟩
  classical
  let x : ℝ → ℝ → E := fun t ε ↦
    if hε : ε ∈ Ioo (-ε₁) ε₁ then (hx_periodic_exists ε hε).choose t else a
  have hx_eq_choose {ε : ℝ} (hε : ε ∈ Ioo (-ε₁) ε₁) (t : ℝ) :
      x t ε = (hx_periodic_exists ε hε).choose t := by
    dsimp only [x]
    split_ifs
    rfl
  have hx_spec {ε : ℝ} (hε : ε ∈ Ioo (-ε₁) ε₁) :
      ODE.IsNonautPeriodicODESol T (f_rhs ε) (fun t ↦ x t ε) ∧
        EqOn (fun t ↦ x t ε) (x_loc ε) (Icc 0 T) ∧ ∀ t, x t ε ∈ Ω := by
    have hfun : (fun t ↦ x t ε) = (hx_periodic_exists ε hε).choose :=
      funext (hx_eq_choose hε)
    obtain ⟨h1, h2, h3⟩ := (hx_periodic_exists ε hε).choose_spec
    refine ⟨hfun ▸ h1, hfun ▸ h2, fun t ↦ ?_⟩
    rw [hx_eq_choose hε t]
    exact h3 t
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ := ⟨by linarith, hε₁_pos⟩
  have hx0_eq_ξ {ε : ℝ} (hε : ε ∈ Ioo (-ε₁) ε₁) : x 0 ε = ξ ε := by
    have hEq0 : x 0 ε = x_loc ε 0 := (hx_spec hε).2.1 ⟨le_rfl, hT.le⟩
    rw [hEq0]
    dsimp only [x_loc]
    have h0 : projIcc 0 1 zero_le_one (0 / T) = zeroIcc := by
      rw [zero_div]; exact projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
    rw [h0]
    obtain ⟨_, hεU₁, _, _⟩ := hδ_ball (hIoo_ball hε)
    have hPε : P ((ε, ξ ε), Γ ε) = 0 := (hV_γ_sub hεU₁.2).1
    have hWε : ((ε, ξ ε), Γ ε) ∈ W := (hV_γ_sub hεU₁.2).2
    have h1 : Γ ε - ContinuousMap.const _ (ξ ε) - ε • J ((ε, ξ ε), Γ ε) = 0 := hPε
    have he0 := congrArg (fun q : C(Icc (0 : ℝ) 1, E) ↦ q zeroIcc)
      (sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h1))
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply,
      ContinuousMap.smul_apply] at he0
    rw [he0, averagingDrift_apply_of_mem hG.continuousOn hR.continuousOn hWε zeroIcc]
    simp [zeroIcc]
  refine ⟨ε₁, ⟨hε₁_pos, hε₁_lt⟩, x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ε hε ↦ (hx_spec hε).1.1
  · exact fun ε hε t ↦ (hx_spec hε).2.2 t
  · exact fun ε hε t ↦ (hx_spec hε).1.2 t
  · intro t
    obtain ⟨ht₀, heq⟩ := periodic_modPeriod_mem_Icc hT t
    have hEq0 : x (t - (⌊t / T⌋ : ℝ) * T) 0 = x_loc 0 (t - (⌊t / T⌋ : ℝ) * T) :=
      (hx_spec h0_mem).2.1 ht₀
    rw [heq (hx_spec h0_mem).1.1, hEq0]; simp [x_loc, hΓ_base]
  · have hsub : Ioo (-ε₁) ε₁ ⊆ U_ξ := fun ε hε ↦ (hδ_ball (hIoo_ball hε)).1
    exact (hξ_smooth.mono hsub).congr fun ε hε ↦ hx0_eq_ξ hε
  · refine ⟨(L_lip : ℝ) + 1, by positivity, fun ε hε t ↦ ?_⟩
    obtain ⟨ht₀, heq⟩ := periodic_modPeriod_mem_Icc hT t
    let t₀ := t - (⌊t / T⌋ : ℝ) * T
    have hEqε : x t₀ ε = x_loc ε t₀ := (hx_spec hε).2.1 ht₀
    rw [heq (hx_spec hε).1.1, hEqε]; dsimp only [x_loc]
    obtain ⟨_, _, _, hεN⟩ := hδ_ball (hIoo_ball hε)
    have hnorm_path : ‖Γ ε - Γ 0‖ ≤ (L_lip : ℝ) * |ε| := by
      simpa only [Real.norm_eq_abs, sub_zero] using hΓ_lip.norm_sub_le hεN (mem_of_mem_nhds hN_lip)
    have hpt : ‖Γ ε (projIcc 0 1 zero_le_one (t₀ / T)) - a‖ ≤ ‖Γ ε - Γ 0‖ := by
      simpa only [ContinuousMap.sub_apply, hΓ_base, ContinuousMap.const_apply] using
        (Γ ε - Γ 0).norm_coe_le_norm (projIcc 0 1 zero_le_one (t₀ / T))
    exact hpt.trans (hnorm_path.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg ε)))
  · rw [← hξ_base]
    exact hξ_at.continuousAt.tendsto.congr'
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun ε hε ↦ (hx0_eq_ξ hε).symm)
  · refine ⟨V, isOpen_ball, mem_ball_self hr_V_pos,
      (ball_subset_ball (min_le_left _ _)).trans hr_Ω_sub,
      fun ε hε hε_ne y hy_per hy_V hy_deriv ↦ ?_⟩
    have hy_cont : Continuous y :=
      continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt
    let q_y : C(Icc (0 : ℝ) 1, E) :=
      ⟨fun s ↦ y (T * s), hy_cont.comp (continuous_const.mul continuous_subtype_val)⟩
    have hr_V_lt_P : r_V < r_P :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_P_pos)
    have hr_V_lt_F : r_V < r_F :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_F_pos)
    have hε_lt_P : |ε| < r_P := (abs_lt.mpr hε).trans
      (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_P_pos))
    have hε_lt_F : |ε| < r_F := (abs_lt.mpr hε).trans
      (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_F_pos))
    have hqy_norm : ‖q_y - ContinuousMap.const _ a‖ ≤ r_V :=
      (ContinuousMap.norm_le _ hr_V_pos.le).mpr fun s ↦ by
        change ‖y (T * s) - a‖ ≤ r_V; rw [← dist_eq_norm]; exact (mem_ball.mp (hy_V (T * s))).le
    have hy0_norm : ‖y 0 - a‖ < r_V := by simpa only [dist_eq_norm] using mem_ball.mp (hy_V 0)
    have hy_Ω : ∀ t, y t ∈ Ω :=
      fun t ↦ ((ball_subset_ball (min_le_left _ _)).trans hr_Ω_sub) (hy_V t)
    have hε_ε₀ : ε ∈ Ioo (-ε₀) ε₀ := ⟨by linarith [hε.1, hε₁_lt], by linarith [hε.2, hε₁_lt]⟩
    have hw_y : ((ε, y 0), q_y) ∈ W := ⟨hε_ε₀, fun s ↦ hy_Ω (T * s)⟩
    have hd_scale (r : ℝ) :
        HasDerivAt (fun v : ℝ ↦ y (T * v)) (T • f_rhs ε (T * r) (y (T * r))) r :=
      (hy_deriv (T * r)).scomp r (by simpa only [mul_one] using (hasDerivAt_id' r).const_mul T)
    have hcont_scale : Continuous (fun r : ℝ ↦ T • f_rhs ε (T * r) (y (T * r))) := by
      have hG_c : Continuous (fun r : ℝ ↦ G (T * r) (y (T * r))) :=
        hG.continuousOn.comp_continuous
          (f := fun r : ℝ ↦ (T * r, y (T * r))) (by fun_prop) fun r ↦ ⟨mem_univ _, hy_Ω _⟩
      have hR_c : Continuous (fun r : ℝ ↦ R (T * r) (y (T * r)) ε) :=
        hR.continuousOn.comp_continuous (f := fun r : ℝ ↦ (T * r, y (T * r), ε)) (by fun_prop)
          fun r ↦ ⟨mem_univ _, hy_Ω _, hε_ε₀⟩
      exact ((continuous_const.smul hG_c).add (continuous_const.smul hR_c)).const_smul T
    have hP_qy : P ((ε, y 0), q_y) = 0 := by
      ext s
      simp only [P, averagingResidual, ContinuousMap.sub_apply, ContinuousMap.const_apply,
        ContinuousMap.smul_apply, ContinuousMap.zero_apply]
      rw [averagingDrift_apply_of_mem hG.continuousOn hR.continuousOn hw_y s,
        ← intervalIntegral.integral_smul]
      have hint_eq : (∫ r in (0 : ℝ)..s,
          ε • T • (G (T * (projIcc 0 1 zero_le_one r : ℝ)) (q_y (projIcc 0 1 zero_le_one r)) +
            ε • R (T * (projIcc 0 1 zero_le_one r : ℝ))
              (q_y (projIcc 0 1 zero_le_one r)) ε)) =
          ∫ r in (0 : ℝ)..s, T • f_rhs ε (T * r) (y (T * r)) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le s.2.1] at hr
        rw [projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans s.2.2⟩]
        change ε • T • (G (T * r) (y (T * r)) + ε • R (T * r) (y (T * r)) ε) = _
        simp only [f_rhs, smul_add, smul_comm ε T, smul_smul, sq]
        congr 1; rw [show ε * (T * ε) = T * (ε * ε) by ring]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hd_scale r) (hcont_scale.intervalIntegrable 0 s)
      simp only [mul_zero] at hftc
      rw [hint_eq, hftc]; exact sub_self (y (T * s) - y 0)
    have hmem_ball_P : ((ε, y 0), q_y) ∈ ball u₀ r_P := by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
      refine max_lt (max_lt ?_ ?_) ?_
      · simpa only [u₀, Real.dist_eq, sub_zero] using hε_lt_P
      · simpa only [u₀, dist_eq_norm] using hy0_norm.trans hr_V_lt_P
      · simpa only [u₀, dist_eq_norm] using hqy_norm.trans_lt hr_V_lt_P
    have hγ_qy : γ (ε, y 0) = q_y := (hr_P_ball hmem_ball_P).mp (hP_qy.trans hP_base.symm)
    have hF_y0 : F (ε, y 0) = 0 := by
      have heval := congrArg (fun q : C(Icc (0 : ℝ) 1, E) ↦ q oneIcc) hP_qy
      simp only [P, averagingResidual, ContinuousMap.sub_apply, ContinuousMap.const_apply,
        ContinuousMap.smul_apply, ContinuousMap.zero_apply] at heval
      have hq1 : q_y oneIcc = y 0 := by
        change y (T * 1) = y 0; rw [mul_one, ← zero_add T]; exact hy_per 0
      rw [hq1, sub_self, zero_sub, neg_eq_zero, smul_eq_zero] at heval
      simpa only [F, ev₁, ContinuousMap.evalCLM_apply, hγ_qy] using heval.resolve_left hε_ne
    have hmem_ball_F : (ε, y 0) ∈ ball (0, a) r_F := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (by simpa only [Real.dist_eq, sub_zero] using hε_lt_F)
        (by simpa only [dist_eq_norm] using hy0_norm.trans hr_V_lt_F)
    have hξ_y0 : ξ ε = y 0 := (hr_F_ball hmem_ball_F).2.mp (hF_y0.trans hF_base.symm)
    have hΓ_qy : Γ ε = q_y := by simp only [Γ, hξ_y0, hγ_qy]
    have heq_Icc {t : ℝ} (ht : t ∈ Icc 0 T) : y t = x t ε := by
      have hEq : x t ε = x_loc ε t := (hx_spec hε).2.1 ht
      rw [hEq]; dsimp only [x_loc]; rw [hΓ_qy]
      rw [projIcc_of_mem zero_le_one ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩]
      change y t = y (T * (t / T)); rw [mul_div_cancel₀ t hT.ne']
    funext t
    obtain ⟨ht₀, hshift⟩ := periodic_modPeriod_mem_Icc hT t
    rw [hshift hy_per, hshift (hx_spec hε).1.1, heq_Icc ht₀]

/-- **Global `C²` First-Order Periodic Averaging Theorem (Banach spaces)**: convenience corollary
of `PaperLib.Dynamics.exists_periodic_orbit_firstOrderAveraging` when `G` and `R` are globally
`C²`. -/
theorem exists_periodic_orbit_firstOrderAveraging_of_contDiff [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {a : E}
    {G : ℝ → E → E} (hG : ContDiff ℝ 2 (fun p : ℝ × E ↦ G p.1 p.2))
    {R : ℝ → E → ℝ → E} (hR : ContDiff ℝ 2 (fun p : ℝ × E × ℝ ↦ R p.1 p.2.1 p.2.2))
    (hG_per : ∀ t x, G (t + T) x = G t x)
    (hR_per : ∀ t x ε, R (t + T) x ε = R t x ε)
    (havg : averagedVectorField T G a = 0)
    (hinv : (fderiv ℝ (averagedVectorField T G) a).IsInvertible) :
    ∃ ε₁ > 0, ∃ x : ℝ → ℝ → E,
      (∀ ε ∈ Ioo (-ε₁) ε₁, Function.Periodic (fun t ↦ x t ε) T) ∧
      (∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t,
        HasDerivAt (fun s ↦ x s ε) (ε • G t (x t ε) + ε ^ 2 • R t (x t ε) ε) t) ∧
      (∀ t, x t 0 = a) ∧
      ContDiffOn ℝ 2 (fun ε ↦ x 0 ε) (Ioo (-ε₁) ε₁) ∧
      (∃ C > 0, ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t, ‖x t ε - a‖ ≤ C * |ε|) ∧
      Tendsto (fun ε ↦ x 0 ε) (𝓝 0) (𝓝 a) ∧
      (∃ V : Set E, IsOpen V ∧ a ∈ V ∧
        ∀ ε ∈ Ioo (-ε₁) ε₁, ε ≠ 0 → ∀ y : ℝ → E,
          Function.Periodic y T → (∀ t, y t ∈ V) →
          (∀ t, HasDerivAt y (ε • G t (y t) + ε ^ 2 • R t (y t) ε) t) →
          y = fun t ↦ x t ε) := by
  obtain ⟨ε₁, hε₁, x, hper, _, hderiv, hx0, hsmooth, hbound, htend, ⟨V, hV, haV, _, huniq⟩⟩ :=
    exists_periodic_orbit_firstOrderAveraging hT zero_lt_one isOpen_univ (mem_univ a)
      hG.contDiffOn hR.contDiffOn hG_per hR_per havg hinv
  exact ⟨ε₁, hε₁.1, x, hper, hderiv, hx0, hsmooth, hbound, htend, ⟨V, hV, haV, huniq⟩⟩

end FirstOrderAveraging

/-! ## Euclidean Jacobian-Determinant Specializations -/

section EuclideanSpecialization

/-- On `EuclideanSpace ℝ (Fin n)`, a continuous linear operator `L` is invertible if and only if
its matrix in the standard orthonormal basis `EuclideanSpace.basisFun (Fin n) ℝ` has nonzero
determinant. -/
theorem isInvertible_iff_toMatrix_basisFun_det_ne_zero {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    L.IsInvertible ↔
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, LinearMap.isUnit_toMatrix_iff]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨⟨e.toLinearMap, e.symm.toLinearMap, by ext x; simp, by ext x; simp⟩, rfl⟩
  · rintro ⟨u, hu⟩
    let e_lin : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearEquiv.ofLinearMap u.val u.inv u.val_inv u.inv_val
    have hbij : Function.Bijective L := by
      have h1 : Function.Bijective L.toLinearMap := hu ▸ e_lin.bijective
      exact h1
    exact ⟨ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- **First-Order Periodic Averaging Theorem on `EuclideanSpace ℝ (Fin n)`**: open-domain version
with nondegeneracy expressed via the Jacobian determinant in the standard basis. -/
theorem exists_periodic_orbit_firstOrderAveraging_euclidean {n : ℕ}
    {T ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Ω)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hR : ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ R p.1 p.2.1 p.2.2)
      (univ ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀))
    (hG_per : ∀ t x, G (t + T) x = G t x)
    (hR_per : ∀ t x ε, R (t + T) x ε = R t x ε)
    (havg : averagedVectorField T G a = 0)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fderiv ℝ (averagedVectorField T G) a).toLinearMap).det ≠ 0) :
    ∃ ε₁ ∈ Ioo 0 ε₀, ∃ x : ℝ → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ ε ∈ Ioo (-ε₁) ε₁, Function.Periodic (fun t ↦ x t ε) T) ∧
      (∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t, x t ε ∈ Ω) ∧
      (∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t,
        HasDerivAt (fun s ↦ x s ε) (ε • G t (x t ε) + ε ^ 2 • R t (x t ε) ε) t) ∧
      (∀ t, x t 0 = a) ∧
      ContDiffOn ℝ 2 (fun ε ↦ x 0 ε) (Ioo (-ε₁) ε₁) ∧
      (∃ C > 0, ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t, ‖x t ε - a‖ ≤ C * |ε|) ∧
      Tendsto (fun ε ↦ x 0 ε) (𝓝 0) (𝓝 a) ∧
      (∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ a ∈ V ∧ V ⊆ Ω ∧
        ∀ ε ∈ Ioo (-ε₁) ε₁, ε ≠ 0 → ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
          Function.Periodic y T → (∀ t, y t ∈ V) →
          (∀ t, HasDerivAt y (ε • G t (y t) + ε ^ 2 • R t (y t) ε) t) →
          y = fun t ↦ x t ε) :=
  exists_periodic_orbit_firstOrderAveraging hT hε₀ hΩ ha hG hR hG_per hR_per havg
    ((isInvertible_iff_toMatrix_basisFun_det_ne_zero _).mpr hdet)

/-- **Global `C²` First-Order Periodic Averaging Theorem on `EuclideanSpace ℝ (Fin n)`**. -/
theorem exists_periodic_orbit_firstOrderAveraging_euclidean_of_contDiff {n : ℕ}
    {T : ℝ} (hT : 0 < T) {a : EuclideanSpace ℝ (Fin n)}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ G p.1 p.2))
    {R : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hR : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ R p.1 p.2.1 p.2.2))
    (hG_per : ∀ t x, G (t + T) x = G t x)
    (hR_per : ∀ t x ε, R (t + T) x ε = R t x ε)
    (havg : averagedVectorField T G a = 0)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fderiv ℝ (averagedVectorField T G) a).toLinearMap).det ≠ 0) :
    ∃ ε₁ > 0, ∃ x : ℝ → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ ε ∈ Ioo (-ε₁) ε₁, Function.Periodic (fun t ↦ x t ε) T) ∧
      (∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t,
        HasDerivAt (fun s ↦ x s ε) (ε • G t (x t ε) + ε ^ 2 • R t (x t ε) ε) t) ∧
      (∀ t, x t 0 = a) ∧
      ContDiffOn ℝ 2 (fun ε ↦ x 0 ε) (Ioo (-ε₁) ε₁) ∧
      (∃ C > 0, ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t, ‖x t ε - a‖ ≤ C * |ε|) ∧
      Tendsto (fun ε ↦ x 0 ε) (𝓝 0) (𝓝 a) ∧
      (∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ a ∈ V ∧
        ∀ ε ∈ Ioo (-ε₁) ε₁, ε ≠ 0 → ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
          Function.Periodic y T → (∀ t, y t ∈ V) →
          (∀ t, HasDerivAt y (ε • G t (y t) + ε ^ 2 • R t (y t) ε) t) →
          y = fun t ↦ x t ε) :=
  exists_periodic_orbit_firstOrderAveraging_of_contDiff hT hG hR hG_per hR_per havg
    ((isInvertible_iff_toMatrix_basisFun_det_ne_zero _).mpr hdet)

/-- **Initial-value asymptotic uniqueness on `EuclideanSpace ℝ (Fin n)`**: given an open
neighborhood `V ⊆ Ω` of `a` on which `x` is the unique `T`-periodic orbit of
`z'(t) = ε • G t (z t) + ε ^ 2 • R t (z t) ε` for `0 < |ε| < ε₁`, any family
`y : ℝ → ℝ → EuclideanSpace ℝ (Fin n)` of `T`-periodic solutions on a punctured neighborhood of
`0` whose initial values `y 0 ε` converge to `a` along `𝓝[≠] 0` eventually coincides with `x`. -/
theorem eventually_eq_periodic_of_tendsto_zero {n : ℕ}
    {T ε₀ ε₁ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {a : EuclideanSpace ℝ (Fin n)} (haV : a ∈ V) (hVΩ : V ⊆ Ω)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ G p.1 p.2) (univ ×ˢ Ω))
    {R : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hR : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ R p.1 p.2.1 p.2.2)
      (univ ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀))
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (huniq : ∀ ε ∈ Ioo (-ε₁) ε₁, ε ≠ 0 → ∀ z : ℝ → EuclideanSpace ℝ (Fin n),
      Function.Periodic z T → (∀ t, z t ∈ V) →
      (∀ t, HasDerivAt z (ε • G t (z t) + ε ^ 2 • R t (z t) ε) t) →
      z = fun t ↦ x t ε)
    {y : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hy0 : Tendsto (fun ε ↦ y 0 ε) (𝓝[≠] 0) (𝓝 a))
    (hy : ∀ᶠ ε in 𝓝[≠] 0, Function.Periodic (fun t ↦ y t ε) T ∧
      ∀ t, HasDerivAt (fun s ↦ y s ε) (ε • G t (y t ε) + ε ^ 2 • R t (y t ε) ε) t) :
    ∀ᶠ ε in 𝓝[≠] 0, (fun t ↦ y t ε) = (fun t ↦ x t ε) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hV a haV
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hcb_V : closedBall a r ⊆ V := (closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  have hcb_Ω : closedBall a r ⊆ Ω := hcb_V.trans hVΩ
  let δ₀ : ℝ := min (ε₁ / 2) (ε₀ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε₁) (half_pos hε₀)
  have hδ₀_lt_ε₀ : δ₀ < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
  have hδ₀_lt_ε₁ : δ₀ < ε₁ := (min_le_left _ _).trans_lt (half_lt_self hε₁)
  obtain ⟨B_G, hB_G⟩ := (isCompact_Icc.prod (isCompact_closedBall a r)).exists_bound_of_continuousOn
    (hG.mono fun p hp ↦ ⟨mem_univ _, hcb_Ω hp.2⟩)
  have hsub_R : Icc 0 T ×ˢ closedBall a r ×ˢ Icc (-δ₀) δ₀ ⊆ univ ×ˢ Ω ×ˢ Ioo (-ε₀) ε₀ :=
    fun p hp ↦ ⟨mem_univ _, hcb_Ω hp.2.1, by linarith [hp.2.2.1, hδ₀_lt_ε₀],
      by linarith [hp.2.2.2, hδ₀_lt_ε₀]⟩
  obtain ⟨B_R, hB_R⟩ := (isCompact_Icc.prod ((isCompact_closedBall a r).prod
    isCompact_Icc)).exists_bound_of_continuousOn (hR.mono hsub_R)
  let B : ℝ := max 1 (max B_G B_R)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ₁ : ℝ := min 1 (min δ₀ (r / (16 * B * T)))
  have hδ₁_pos : 0 < δ₁ :=
    lt_min zero_lt_one (lt_min hδ₀_pos (div_pos hr_pos (by positivity)))
  have hδ₁_lt_ε₁ : δ₁ < ε₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt hδ₀_lt_ε₁
  have h_eps_mem : Ioo (-δ₁) δ₁ ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ₁_pos) hδ₁_pos)
  have hy0_near : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), y 0 ε ∈ ball a (r / 2) :=
    hy0.eventually (ball_mem_nhds a (half_pos hr_pos))
  filter_upwards [self_mem_nhdsWithin, h_eps_mem, hy0_near, hy] with ε hε_ne hε_δ₁ hy0_ball
    ⟨hy_per, hy_deriv⟩
  have hε_abs : |ε| < δ₁ := abs_lt.mpr hε_δ₁
  have hε_le_one : |ε| ≤ 1 := hε_abs.le.trans (min_le_left _ _)
  have hε_le_δ₀ : |ε| ≤ δ₀ := hε_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_frac : |ε| < r / (16 * B * T) :=
    hε_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hε_Ioo₁ : ε ∈ Ioo (-ε₁) ε₁ :=
    ⟨by linarith [hε_δ₁.1, hδ₁_lt_ε₁], by linarith [hε_δ₁.2, hδ₁_lt_ε₁]⟩
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y t ε - a
  let f' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ ε • G t (y t ε) + ε ^ 2 • R t (y t ε) ε
  let slope_B : ℝ := r / (4 * T)
  let fence : ℝ → ℝ := fun t ↦ r / 2 + slope_B * t
  have hslope_le {t : ℝ} (ht : t ≤ T) : slope_B * t ≤ r / 4 := by
    dsimp only [slope_B]
    calc r / (4 * T) * t ≤ r / (4 * T) * T := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = r / 4 := by field_simp [hT.ne']
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun t ↦ ((hy_deriv t).sub_const a).continuousAt).continuousOn
  have hf_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ici t) t :=
    fun t _ ↦ ((hy_deriv t).sub_const a).hasDerivWithinAt
  have hf0 : ‖f 0‖ ≤ fence 0 := by
    simp only [f, fence, mul_zero, add_zero]
    exact (dist_eq_norm (y 0 ε) a).symm.trans_le (mem_ball.mp hy0_ball).le
  have hfence_deriv : ∀ t, HasDerivAt fence slope_B t := fun t ↦ by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul slope_B).const_add (r / 2)
  have hbound_fence : ∀ t ∈ Ico 0 T, ‖f t‖ = fence t → ‖f' t‖ < slope_B := by
    intro t ht hft
    have ht_Icc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hy_cb : y t ε ∈ closedBall a r := by
      rw [mem_closedBall, dist_eq_norm]; dsimp only [f, fence] at hft; linarith [hslope_le ht.2.le]
    have hG_le : ‖G t (y t ε)‖ ≤ B :=
      (hB_G (t, y t ε) ⟨ht_Icc, hy_cb⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hR_le : ‖R t (y t ε) ε‖ ≤ B :=
      (hB_R (t, y t ε, ε) ⟨ht_Icc, hy_cb, abs_le.mp hε_le_δ₀⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    have hsq : ε ^ 2 ≤ |ε| := by
      rw [← sq_abs ε, sq]; exact mul_le_of_le_one_right (abs_nonneg ε) hε_le_one
    calc ‖f' t‖ ≤ ‖ε • G t (y t ε)‖ + ‖ε ^ 2 • R t (y t ε) ε‖ := norm_add_le _ _
      _ = |ε| * ‖G t (y t ε)‖ + ε ^ 2 * ‖R t (y t ε) ε‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |ε| * B + |ε| * B := add_le_add (mul_le_mul_of_nonneg_left hG_le (abs_nonneg _))
          (mul_le_mul hsq hR_le (norm_nonneg _) (abs_nonneg _))
      _ = (2 * B) * |ε| := by ring
      _ < (2 * B) * (r / (16 * B * T)) := mul_lt_mul_of_pos_left hε_lt_frac (by positivity)
      _ = r / (8 * T) := by field_simp [hB_pos.ne', hT.ne']; norm_num
      _ < slope_B := div_lt_div_of_pos_left hr_pos (by positivity) (by linarith)
  have hle_fence := image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    hf_cont hf_deriv hf0 hfence_deriv hbound_fence
  have hy_Icc_V : ∀ t ∈ Icc 0 T, y t ε ∈ V := fun t ht ↦ by
    apply hcb_V; rw [mem_closedBall, dist_eq_norm]
    have h1 := hle_fence ht; dsimp only [f, fence] at h1; linarith [hslope_le ht.2]
  have hy_all_V : ∀ t, y t ε ∈ V := fun t ↦ by
    obtain ⟨ht₀, heq⟩ := periodic_modPeriod_mem_Icc hT t
    rw [heq hy_per]; exact hy_Icc_V _ ht₀
  exact huniq ε hε_Ioo₁ hε_ne (fun t ↦ y t ε) hy_per hy_all_V hy_deriv

end EuclideanSpecialization

/-! ## Oscillatory Witnesses and Nonzero-Average Sharpness -/

section Witnesses

/-- On any real Banach space `E`, the harmonically forced damped field
`G t x = -x + Real.cos t • v₀` has `2π`-period-averaged vector field `fun x ↦ -x`. -/
theorem averagedVectorField_forcedDampedOscillator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (v₀ : E) :
    averagedVectorField (2 * Real.pi) (fun t x ↦ -x + Real.cos t • v₀) = fun x ↦ -x := by
  ext x
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ -x) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos t • v₀) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.smul continuous_const).intervalIntegrable 0 (2 * Real.pi)
  rw [averagedVectorField_add h1 h2,
    averagedVectorField_autonomous Real.two_pi_pos.ne' (fun y ↦ -y),
    averagedVectorField_apply, intervalIntegral.integral_smul_const, integral_cos, Real.sin_two_pi,
    Real.sin_zero, sub_zero, zero_smul, smul_zero, add_zero]

/-- **Planar forced damped oscillator witness**: for every forcing vector
`v₀ : EuclideanSpace ℝ (Fin 2)`, the `2π`-periodic perturbed system
`x'(t) = ε • (-x(t) + cos t • v₀)` satisfies all hypotheses of
`PaperLib.Dynamics.exists_periodic_orbit_firstOrderAveraging_euclidean_of_contDiff` at `a = 0` with
Jacobian determinant `1 ≠ 0`, yielding a smooth locally unique `2π`-periodic `O(|ε|)` branch. -/
theorem exists_periodic_orbit_forcedDampedOscillator (v₀ : EuclideanSpace ℝ (Fin 2)) :
    let G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t x ↦ -x + Real.cos t • v₀
    averagedVectorField (2 * Real.pi) G 0 = 0 ∧
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (averagedVectorField (2 * Real.pi) G) 0).toLinearMap).det = 1 ∧
    ∃ ε₁ > 0, ∃ x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ ε ∈ Ioo (-ε₁) ε₁, Function.Periodic (fun t ↦ x t ε) (2 * Real.pi)) ∧
      (∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t, HasDerivAt (fun s ↦ x s ε) (ε • G t (x t ε)) t) ∧
      (∀ t, x t 0 = 0) ∧
      ContDiffOn ℝ 2 (fun ε ↦ x 0 ε) (Ioo (-ε₁) ε₁) ∧
      (∃ C > 0, ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ t, ‖x t ε‖ ≤ C * |ε|) ∧
      Tendsto (fun ε ↦ x 0 ε) (𝓝 0) (𝓝 0) ∧
      (∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧ 0 ∈ V ∧
        ∀ ε ∈ Ioo (-ε₁) ε₁, ε ≠ 0 → ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
          Function.Periodic y (2 * Real.pi) → (∀ t, y t ∈ V) →
          (∀ t, HasDerivAt y (ε • G t (y t)) t) →
          y = fun t ↦ x t ε) := by
  intro G
  have havg_eq : averagedVectorField (2 * Real.pi) G = fun x ↦ -x :=
    averagedVectorField_forcedDampedOscillator v₀
  have havg0 : averagedVectorField (2 * Real.pi) G 0 = 0 := by simp [havg_eq]
  have hfderiv : fderiv ℝ (averagedVectorField (2 * Real.pi) G) 0 =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [havg_eq]
    exact (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).neg.fderiv
  have hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (averagedVectorField (2 * Real.pi) G) 0).toLinearMap).det = 1 := by
    rw [hfderiv]
    have hlin : (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap =
        -LinearMap.id := rfl
    rw [hlin, map_neg, LinearMap.toMatrix_id, Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
    norm_num
  have hG_smooth : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ G p.1 p.2) :=
    contDiff_snd.neg.add ((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const)
  let R₀ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ 0
  have hR_smooth : ContDiff ℝ 2
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ R₀ p.1 p.2.1 p.2.2) :=
    contDiff_const
  have hG_per (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : G (t + 2 * Real.pi) x = G t x := by
    simp [G, Real.cos_add_two_pi]
  obtain ⟨ε₁, hε₁, x, hper, hderiv, hx0, hsmooth, ⟨C, hC, hbound⟩, htend,
    ⟨V, hV, h0V, huniq⟩⟩ :=
    exists_periodic_orbit_firstOrderAveraging_euclidean_of_contDiff (R := R₀) Real.two_pi_pos
      hG_smooth hR_smooth hG_per (fun _ _ _ ↦ rfl) havg0 (by rw [hdet]; exact one_ne_zero)
  refine ⟨havg0, hdet, ε₁, hε₁, x, hper, ?_, hx0, hsmooth, ⟨C, hC, ?_⟩, htend,
    ⟨V, hV, h0V, fun ε hε hε0 y hy_per hyV hy_d ↦ huniq ε hε hε0 y hy_per hyV fun t ↦ ?_⟩⟩
  · intro ε hε t
    simpa only [R₀, smul_zero, add_zero] using hderiv ε hε t
  · intro ε hε t
    simpa only [sub_zero] using hbound ε hε t
  · simpa only [R₀, smul_zero, add_zero] using hy_d t

/-- **Sharpness of `averagedVectorField T G a = 0`**: when `G t x = v₀` is a nonzero constant vector
on a real Banach space (`averagedVectorField T G a = v₀ ≠ 0`), for every period `T > 0` and every
nonzero perturbation parameter `ε ≠ 0`, the equation `x'(t) = ε • v₀` admits no `T`-periodic
differentiable solution on `ℝ`. -/
theorem not_exists_periodic_orbit_constDrift_perturbed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T ε : ℝ} (hT : 0 < T) (hε : ε ≠ 0)
    {v₀ : E} (hv₀ : v₀ ≠ 0) (a : E) :
    averagedVectorField T (fun _ _ ↦ v₀) a ≠ 0 ∧
      ¬ ∃ x : ℝ → E, Function.Periodic x T ∧ ∀ t, HasDerivAt x (ε • v₀) t := by
  refine ⟨?_, ?_⟩
  · rw [averagedVectorField_const hT.ne' v₀]
    exact hv₀
  · rintro ⟨x, hper, hderiv⟩
    let g : ℝ → E := x - fun s ↦ s • (ε • v₀)
    have hdiff_zero (t : ℝ) : HasDerivAt g 0 t := by
      simpa only [one_smul, sub_self] using
        (hderiv t).sub ((hasDerivAt_id' t).smul_const (ε • v₀))
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hdiff_zero t).differentiableAt)
      (fun t ↦ (hdiff_zero t).deriv) T 0
    simp only [g, Pi.sub_apply, zero_smul, sub_zero] at hconst
    have hper0 : x T = x 0 := by simpa using hper 0
    rw [hper0, sub_eq_self, smul_smul] at hconst
    exact hv₀ ((smul_eq_zero.mp hconst).resolve_left (mul_ne_zero hT.ne' hε))

end Witnesses

end PaperLib.Dynamics
