/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.ParametrixDuhamel

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Neumann Series for the Volterra Resolvent of the Heat Parametrix

Given the order-`N` heat parametrix remainder `r_N = parametrixRemainder C N` on a closed oriented
Riemannian `4k`-manifold `(M, g, o)`, this file constructs its iterated Volterra convolutions
`iterRemainder C N l` (`r_N^{*(l+1)}`) and proves factorial bounds on both their Hilbert–Schmidt
norms and all spatial frame derivatives of order `≤ m` (`m + 4 ≤ 2 * (N - 2 * k)`).

Summing the alternating series `neumannKernel C N t x y = ∑' l, (-1)^(l+1) • iterRemainder C N l`
yields a `(T, m)`-regular kernel family satisfying the exact Volterra resolvent equation
`Q + r_N ⋆ Q = -r_N`.

## Main declarations

- `TauCeti.iterRemainder`: iterated Volterra convolutions `r_N^{*(l+1)}` of the parametrix
  remainder.
- `TauCeti.neumannKernel`: alternating Neumann series `Q = ∑' l, (-1)^(l+1) • iterRemainder C N l`.
- `TauCeti.isRegularKernelFamily_iterRemainder`: `(T, m)`-regularity of every iterate.
- `TauCeti.exists_factorial_bound_hsNorm_iterRemainder`: global factorial `HS`-norm bound
  `C₀ * t^2 * (D * t)^l / l!`.
- `TauCeti.exists_factorial_bound_iteratedFDeriv_iterRemainder`: compact-set factorial bound on
  all spatial derivatives `iteratedFDeriv ℝ j` (`j ≤ m`).
- `TauCeti.isRegularKernelFamily_neumannKernel`: `(T, m)`-regularity of `neumannKernel C N`.
- `TauCeti.neumannKernel_add_formKernelConv`: exact Volterra resolvent equation
  `Q + r_N ⋆ Q = -r_N`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open PaperLib (IsRegularKernelFamily NormalFramePatch
  aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
  formKernelConv formKernelConv_def formKernelHSNorm_integral_le
  integrable_regular_comp_regular isRegularKernelFamily_parametrixRemainder
  spatialKernelComp spatialKernelComp_def)

/-! ### 1. Iterated remainder kernels and the Neumann series -/

section Defs

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [LindelofSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Iterated Volterra convolution of the order-`N` parametrix remainder:
`iterRemainder C N 0 = r_N` and `iterRemainder C N (l + 1) = r_N ⋆ iterRemainder C N l`. -/
def iterRemainder (C : NormalFrameCover hdim o) (N : ℕ) :
    ℕ → ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y
  | 0 => parametrixRemainder C N
  | l + 1 => formKernelConv (parametrixRemainder C N) (iterRemainder C N l)

@[simp]
theorem iterRemainder_zero (C : NormalFrameCover hdim o) (N : ℕ) :
    iterRemainder C N 0 = parametrixRemainder C N := by rfl

@[simp]
theorem iterRemainder_succ (C : NormalFrameCover hdim o) (N : ℕ) (l : ℕ) :
    iterRemainder C N (l + 1) =
      formKernelConv (parametrixRemainder C N) (iterRemainder C N l) := by rfl

/-- Alternating Neumann series `Q(t, x, y) = ∑' l, (-1)^(l+1) • r_N^{*(l+1)}(t, x, y)` solving
the Volterra resolvent equation `Q + r_N ⋆ Q = -r_N`. -/
def neumannKernel (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ) (x y : M) :
    FormKernelFiber 𝓘(ℝ, E) (2 * k) x y :=
  ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • iterRemainder C N l t x y

theorem neumannKernel_def (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ) (x y : M) :
    neumannKernel C N t x y =
      ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • iterRemainder C N l t x y := by rfl

end Defs

/-! ### 2. Regularity and factorial bounds for `iterRemainder` -/

section NeumannTheory

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

private def frameKernelCoordCLM (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet) :
    FormKernelFiber 𝓘(ℝ, E) (2 * k) x y →L[ℝ]
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := frameKernelCoord Qx Py hx hy
      map_add' := fun _ _ ↦ by ext v S; simp [frameKernelCoord_def]
      map_smul' := fun _ _ ↦ by ext v S; simp [frameKernelCoord_def] }

private theorem setIntegral_Ioo_pow_eq {t : ℝ} (ht : 0 ≤ t) (l : ℕ) :
    ∫ s in Set.Ioo (0 : ℝ) t, s ^ l = t ^ (l + 1) / ((l : ℝ) + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    integral_pow, zero_pow (Nat.succ_ne_zero l), sub_zero]

private theorem summable_mul_pow_div_factorial (c r : ℝ) :
    Summable (fun l : ℕ ↦ c * r ^ l / (l.factorial : ℝ)) := by
  have h : (fun l : ℕ ↦ c * r ^ l / (l.factorial : ℝ)) =
      fun l : ℕ ↦ c * (r ^ l / (l.factorial : ℝ)) := funext fun l ↦ mul_div_assoc c _ _
  rw [h]
  exact (Real.summable_pow_div_factorial r).mul_left c

/-- Every iterated Volterra convolution `iterRemainder C N l` is `(T, m)`-regular whenever
`2 * k ≤ N` and `m + 4 ≤ 2 * (N - 2 * k)`. -/
theorem isRegularKernelFamily_iterRemainder (C : NormalFrameCover hdim o) {N m : ℕ}
    (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k)) {T : ℝ} (hT : 0 < T) (l : ℕ) :
    IsRegularKernelFamily hdim o T m 2 (iterRemainder C N l) := by
  have hR := isRegularKernelFamily_parametrixRemainder C hN hm hT
  induction l with
  | zero => exact hR
  | succ l ih => exact isRegularKernelFamily_formKernelConv_regular C hT hR ih

/-- Global factorial Hilbert–Schmidt norm bound for the iterated Volterra convolutions
`iterRemainder C N l`: there exist `C₀ ≥ 0` and `D ≥ 1` such that
`‖r_N^{*(l+1)}(t, x, y)‖_HS ≤ C₀ * t^2 * (D * t)^l / l!` for all `l`, `t ∈ (0, T]`, `x, y`. -/
theorem exists_factorial_bound_hsNorm_iterRemainder (C : NormalFrameCover hdim o) {N m : ℕ}
    (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k)) {T : ℝ} (hT : 0 < T) :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 1 ≤ D ∧
      ∀ l : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
        formKernelHSNorm (iterRemainder C N l t x y) ≤
          C₀ * t ^ 2 * (D * t) ^ l / (l.factorial : ℝ) := by
  have hR : IsRegularKernelFamily hdim o T m 2 (parametrixRemainder C N) :=
    isRegularKernelFamily_parametrixRemainder C hN hm hT
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hR.exists_bound_hsNorm C
  let V : ℝ := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  let D : ℝ := V * (C₀ * T ^ 2) + 1
  have hD_ge : 1 ≤ D := by
    dsimp only [D]
    linarith [mul_nonneg hV_nn (by positivity : 0 ≤ C₀ * T ^ 2)]
  have hD_pos : 0 < D := by linarith
  have hVC_le : V * (C₀ * T ^ 2) ≤ D := by dsimp only [D]; linarith
  refine ⟨C₀, D, hC₀_nn, hD_ge, fun l ↦ ?_⟩
  induction l with
  | zero =>
    intro t ht x y
    simpa using hC₀ t ht x y
  | succ l ih =>
    intro t ht x y
    have ht_pos : 0 < t := ht.1
    have hL := isRegularKernelFamily_iterRemainder C hN hm hT l
    have hint : IntegrableOn
        (fun s ↦ spatialKernelComp (parametrixRemainder C N (t - s)) (iterRemainder C N l s) x y)
        (Set.Ioo (0 : ℝ) t) volume :=
      integrableOn_spatialKernelComp_regular C hT hR hL ht le_rfl le_rfl x y
    have hmeas_hs : AEStronglyMeasurable
        (fun s ↦ formKernelHSNorm (spatialKernelComp (parametrixRemainder C N (t - s))
          (iterRemainder C N l s) x y))
        (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
      continuous_formKernelHSNorm_fiber.comp_aestronglyMeasurable hint.aestronglyMeasurable
    let coeff : ℝ := D * (C₀ * t ^ 2 * D ^ l / (l.factorial : ℝ))
    have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
    have hpt : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        formKernelHSNorm (spatialKernelComp (parametrixRemainder C N (t - s))
          (iterRemainder C N l s) x y) ≤ coeff * s ^ l := fun s hs ↦ by
      have hs_pos : 0 < s := hs.1
      have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have h1 := formKernelHSNorm_spatialKernelComp_le C hR hL hts hsT
        (by positivity : 0 ≤ C₀ * T ^ 2)
        (by positivity : 0 ≤ C₀ * t ^ 2 * (D * s) ^ l / (l.factorial : ℝ))
        (fun a b ↦ (hC₀ (t - s) hts a b).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hC₀_nn))
        (fun a b ↦ (ih s hsT a b).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le 2) hC₀_nn)
              (by positivity))
            (by positivity)))
        x y
      calc formKernelHSNorm _
          ≤ V * (C₀ * T ^ 2 * (C₀ * t ^ 2 * (D * s) ^ l / (l.factorial : ℝ))) := h1
        _ = (V * (C₀ * T ^ 2)) * (C₀ * t ^ 2 * D ^ l / (l.factorial : ℝ) * s ^ l) := by
            rw [mul_pow]; ring
        _ ≤ D * (C₀ * t ^ 2 * D ^ l / (l.factorial : ℝ) * s ^ l) :=
            mul_le_mul_of_nonneg_right hVC_le (by positivity)
        _ = coeff * s ^ l := by dsimp only [coeff]; ring
    have hint_rhs : IntegrableOn (fun s : ℝ ↦ coeff * s ^ l) (Set.Ioo (0 : ℝ) t) volume :=
      (continuous_const.mul (continuous_pow l)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hint_lhs : IntegrableOn
        (fun s ↦ formKernelHSNorm (spatialKernelComp (parametrixRemainder C N (t - s))
          (iterRemainder C N l s) x y))
        (Set.Ioo (0 : ℝ) t) volume :=
      hint_rhs.mono' hmeas_hs (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (formKernelHSNorm_nonneg _)]
        exact hpt s hs)
    rw [iterRemainder_succ, formKernelConv_def]
    calc formKernelHSNorm (∫ s in Set.Ioo (0 : ℝ) t,
            spatialKernelComp (parametrixRemainder C N (t - s)) (iterRemainder C N l s) x y)
        ≤ ∫ s in Set.Ioo (0 : ℝ) t, formKernelHSNorm (spatialKernelComp
            (parametrixRemainder C N (t - s)) (iterRemainder C N l s) x y) :=
          formKernelHSNorm_integral_le hint
      _ ≤ ∫ s in Set.Ioo (0 : ℝ) t, coeff * s ^ l :=
          integral_mono_ae hint_lhs hint_rhs
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hpt s hs)
      _ = coeff * (∫ s in Set.Ioo (0 : ℝ) t, s ^ l) := integral_const_mul coeff _
      _ = coeff * (t ^ (l + 1) / ((l : ℝ) + 1)) := by
          rw [setIntegral_Ioo_pow_eq ht.1.le l]
      _ = C₀ * t ^ 2 * (D * t) ^ (l + 1) / ((l + 1).factorial : ℝ) := by
          have hfac : ((l + 1).factorial : ℝ) = ((l : ℝ) + 1) * (l.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfac, mul_pow]
          dsimp only [coeff]
          have h1 : (l.factorial : ℝ) ≠ 0 := by positivity
          have h2 : (l : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1, h2]
          ring

/-- Factorial bound on all spatial derivatives (`j ≤ m`) of `iterRemainder C N l` over a compact
set `Kx ⊆ Qx.frameCoord`, uniform in `y ∈ Py.frameSet` and `t ∈ (0, T]`. -/
theorem exists_factorial_bound_iteratedFDeriv_iterRemainder
    (C : NormalFrameCover hdim o) {N m : ℕ}
    (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k)) {T : ℝ} (hT : 0 < T)
    {C₀ D : ℝ} (hC₀_nn : 0 ≤ C₀) (hD_ge : 1 ≤ D)
    (hHS : ∀ l : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
      formKernelHSNorm (iterRemainder C N l t x y) ≤
        C₀ * t ^ 2 * (D * t) ^ l / (l.factorial : ℝ))
    (Qx Py : NormalFramePatch hdim o)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.frameCoord) :
    ∃ BK : ℝ, 0 ≤ BK ∧
      ∀ l : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ y ∈ Py.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py (iterRemainder C N l t) u' y) u‖ ≤
          BK * t ^ 2 * (D * t) ^ l / (l.factorial : ℝ) := by
  have hR := isRegularKernelFamily_parametrixRemainder C hN hm hT
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := hR.exists_bound_kernelInFrame Qx Py hKx hKx_sub
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_bound_iteratedFDeriv_spatialKernelComp_regular (m₂ := m) C hR Qx Py hKx hKx_sub
  let BK : ℝ := max B₀ (CA * T ^ 2 * C₀)
  have hBK_nn : 0 ≤ BK := le_max_of_le_left hB₀_nn
  have hB₀_le : B₀ ≤ BK := le_max_left _ _
  have hCA_le : CA * T ^ 2 * C₀ ≤ BK := le_max_right _ _
  have hD_pos : 0 < D := by linarith
  refine ⟨BK, hBK_nn, fun l t ht y hy u hu j hj ↦ ?_⟩
  cases l with
  | zero =>
    simpa only [iterRemainder_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      using (hB₀ t ht y hy u hu j hj).trans
        (mul_le_mul_of_nonneg_right hB₀_le (by positivity))
  | succ l =>
    have ht_pos : 0 < t := ht.1
    have hL := isRegularKernelFamily_iterRemainder C hN hm hT l
    rw [iterRemainder_succ,
      (contDiffOn_and_iteratedFDeriv_formKernelConv_regular C hT hR hL Qx Py ht hy).2
        u (hKx_sub hu) j hj]
    let g := fun s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ kernelInFrame Qx Py
        (spatialKernelComp (parametrixRemainder C N (t - s)) (iterRemainder C N l s)) u' y) u
    let coeff : ℝ := CA * T ^ 2 * (C₀ * t ^ 2 * D ^ l / (l.factorial : ℝ))
    have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
    have hpt : ∀ s ∈ Set.Ioo (0 : ℝ) t, ‖g s‖ ≤ coeff * s ^ l := fun s hs ↦ by
      have hs_pos : 0 < s := hs.1
      have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have h1 := (hCA hL (t - s) hts s hsT hy).2
        (by positivity : 0 ≤ C₀ * t ^ 2 * (D * s) ^ l / (l.factorial : ℝ))
        (fun z ↦ (hHS l s hsT z y).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le 2) hC₀_nn)
              (by positivity))
            (by positivity)))
        u hu j hj
      calc ‖g s‖
          ≤ CA * (t - s) ^ 2 * (C₀ * t ^ 2 * (D * s) ^ l / (l.factorial : ℝ)) := h1
        _ ≤ CA * T ^ 2 * (C₀ * t ^ 2 * (D * s) ^ l / (l.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hCA_nn)
              (by positivity)
        _ = coeff * s ^ l := by dsimp only [coeff]; rw [mul_pow]; ring
    have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) t)) := by
      refine aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
        Qx.isOpen_frameCoord (fun u' hu' ↦ ?_) ?_ j hj u (hKx_sub hu)
      · have hint_u := integrableOn_spatialKernelComp_regular C hT hR hL ht
          (a := 0) (b := t) le_rfl le_rfl (Qx.chartFromV u') y
        let L := frameKernelCoordCLM Qx Py (Qx.chartFromV_mem_frameSet hu') hy
        have hEq : (fun s ↦ kernelInFrame Qx Py
              (spatialKernelComp (parametrixRemainder C N (t - s)) (iterRemainder C N l s))
              u' y) = fun s ↦ L (spatialKernelComp (parametrixRemainder C N (t - s))
                (iterRemainder C N l s) (Qx.chartFromV u') y) :=
          funext fun s ↦ kernelInFrame_of_mem Qx Py _ hu' hy
        rw [hEq]
        exact L.continuous.comp_aestronglyMeasurable hint_u.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
        have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
        exact (hCA hL (t - s) hts s hsT hy).1
    have hint_rhs : IntegrableOn (fun s : ℝ ↦ coeff * s ^ l) (Set.Ioo (0 : ℝ) t) volume :=
      (continuous_const.mul (continuous_pow l)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hint_lhs : IntegrableOn (fun s ↦ ‖g s‖) (Set.Ioo (0 : ℝ) t) volume :=
      hint_rhs.mono' hmeas.norm (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt s hs)
    have hD_pow : D ^ l ≤ D ^ (l + 1) := pow_le_pow_right₀ hD_ge (Nat.le_succ l)
    calc ‖∫ s in Set.Ioo (0 : ℝ) t, g s‖
        ≤ ∫ s in Set.Ioo (0 : ℝ) t, ‖g s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioo (0 : ℝ) t, coeff * s ^ l :=
          integral_mono_ae hint_lhs hint_rhs
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hpt s hs)
      _ = coeff * (∫ s in Set.Ioo (0 : ℝ) t, s ^ l) := integral_const_mul coeff _
      _ = coeff * (t ^ (l + 1) / ((l : ℝ) + 1)) := by
          rw [setIntegral_Ioo_pow_eq ht.1.le l]
      _ = (CA * T ^ 2 * C₀) * t ^ 2 * (D ^ l * t ^ (l + 1)) / ((l + 1).factorial : ℝ) := by
          have hfac : ((l + 1).factorial : ℝ) = ((l : ℝ) + 1) * (l.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfac]
          dsimp only [coeff]
          have h1 : (l.factorial : ℝ) ≠ 0 := by positivity
          have h2 : (l : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1, h2]
      _ ≤ BK * t ^ 2 * (D ^ (l + 1) * t ^ (l + 1)) / ((l + 1).factorial : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul (mul_le_mul_of_nonneg_right hCA_le (by positivity))
            (mul_le_mul_of_nonneg_right hD_pow (by positivity))
            (by positivity) (by positivity)
      _ = BK * t ^ 2 * (D * t) ^ (l + 1) / ((l + 1).factorial : ℝ) := by
          rw [mul_pow]

/-! ### 3. Summability and `(T, m)`-regularity of `neumannKernel` -/

/-- Absolute summability of the alternating Neumann series at every `(t, x, y)` for `t ∈ (0, T]`. -/
theorem summable_iterRemainder (C : NormalFrameCover hdim o) {N m : ℕ}
    (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k)) {T : ℝ} (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Summable (fun l : ℕ ↦ ((-1 : ℝ) ^ (l + 1)) • iterRemainder C N l t x y) := by
  obtain ⟨C₀, D, hC₀_nn, hD_ge, hHS⟩ :=
    exists_factorial_bound_hsNorm_iterRemainder C hN hm hT
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_formKernelHSNorm C x y
  refine Summable.of_norm_bounded (g := fun l : ℕ ↦
      (c_op * (C₀ * t ^ 2)) * (D * t) ^ l / (l.factorial : ℝ))
    (summable_mul_pow_div_factorial _ _) fun l ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc ‖iterRemainder C N l t x y‖
      ≤ c_op * formKernelHSNorm (iterRemainder C N l t x y) := hc_le _
    _ ≤ c_op * (C₀ * t ^ 2 * (D * t) ^ l / (l.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hHS l t ht x y) hc_nn
    _ = (c_op * (C₀ * t ^ 2)) * (D * t) ^ l / (l.factorial : ℝ) := by ring

/-- Frame-coordinate representation of `neumannKernel C N t` as a convergent `tsum` in
`ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)`. -/
theorem kernelInFrame_neumannKernel_eq_tsum (C : NormalFrameCover hdim o) {N m : ℕ}
    (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k)) {T : ℝ} (hT : 0 < T)
    (Qx Py : NormalFramePatch hdim o) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord)
    {y : M} (hy : y ∈ Py.frameSet) :
    kernelInFrame Qx Py (neumannKernel C N t) u y =
      ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • kernelInFrame Qx Py (iterRemainder C N l t) u y := by
  rw [kernelInFrame_of_mem Qx Py _ hu hy, neumannKernel_def]
  have hsum := summable_iterRemainder C hN hm hT ht (Qx.chartFromV u) y
  let L := frameKernelCoordCLM Qx Py (Qx.chartFromV_mem_frameSet hu) hy
  change L (∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • iterRemainder C N l t (Qx.chartFromV u) y) = _
  rw [L.map_tsum hsum]
  congr 1
  funext l
  rw [map_smul]
  exact congrArg (((-1 : ℝ) ^ (l + 1)) • ·) (kernelInFrame_of_mem Qx Py _ hu hy).symm

/-- The Neumann series `neumannKernel C N` is `(T, m)`-regular whenever `2 * k ≤ N` and
`m + 4 ≤ 2 * (N - 2 * k)`. -/
theorem isRegularKernelFamily_neumannKernel (C : NormalFrameCover hdim o) {N m : ℕ}
    (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k)) {T : ℝ} (hT : 0 < T) :
    IsRegularKernelFamily hdim o T m 2 (neumannKernel C N) := by
  obtain ⟨C₀, D, hC₀_nn, hD_ge, hHS⟩ :=
    exists_factorial_bound_hsNorm_iterRemainder C hN hm hT
  have hD_pos : 0 < D := by linarith
  have hcd_and_der : ∀ (Qx Py : NormalFramePatch hdim o) {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) T →
      ∀ {y : M}, y ∈ Py.frameSet →
        ContDiffOn ℝ (m : WithTop ℕ∞)
          (fun u ↦ kernelInFrame Qx Py (neumannKernel C N t) u y) Qx.frameCoord ∧
        ∀ u ∈ Qx.frameCoord, ∀ j ≤ m,
          iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py (neumannKernel C N t) u' y) u =
            ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) •
              iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py (iterRemainder C N l t) u' y) u := by
    intro Qx Py t ht y hy
    have ht_pos : 0 < t := ht.1
    let F : EuclideanSpace ℝ (Fin (4 * k)) → ℕ →
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      fun u l ↦ ((-1 : ℝ) ^ (l + 1)) • kernelInFrame Qx Py (iterRemainder C N l t) u y
    have hloc : ∀ u₀ ∈ Qx.frameCoord, ∃ r > 0, Metric.closedBall u₀ r ⊆ Qx.frameCoord ∧
        ContDiffOn ℝ (m : WithTop ℕ∞) (fun u ↦ ∫ l, F u l ∂Measure.count) (Metric.ball u₀ r) ∧
        ∀ u ∈ Metric.ball u₀ r, ∀ j ≤ m,
          iteratedFDeriv ℝ j (fun u' ↦ ∫ l, F u' l ∂Measure.count) u =
            ∫ l, iteratedFDeriv ℝ j (F · l) u ∂Measure.count ∧
          Integrable (fun l ↦ iteratedFDeriv ℝ j (F · l) u) Measure.count := fun u₀ hu₀ ↦ by
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.isOpen_frameCoord u₀ hu₀
      have hcb : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.frameCoord := fun u hu ↦
        hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)
      obtain ⟨BK, hBK_nn, hBK⟩ := exists_factorial_bound_iteratedFDeriv_iterRemainder
        C hN hm hT hC₀_nn hD_ge hHS Qx Py (isCompact_closedBall u₀ (ρ / 2)) hcb
      let bound : ℕ → ℕ → ℝ := fun _ l ↦ BK * t ^ 2 * (D * t) ^ l / (l.factorial : ℝ)
      have hbound_nn : ∀ l : ℕ, 0 ≤ bound 0 l := fun l ↦ by dsimp only [bound]; positivity
      have hbound_sum : Summable (bound 0) :=
        summable_mul_pow_div_factorial (BK * t ^ 2) (D * t)
      have hbound_int : ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
          Integrable (bound i) Measure.count := fun i _ ↦
        integrable_count_iff.mpr (by
          simpa only [bound, Real.norm_eq_abs, abs_of_nonneg (hbound_nn _)] using hbound_sum)
      have hF_bd_pt : ∀ l : ℕ, ∀ u ∈ Metric.ball u₀ (ρ / 2),
          ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
            ‖iteratedFDeriv ℝ i (F · l) u‖ ≤ bound i l := fun l u hu i hi ↦ by
        have hi' : i ≤ m := by exact_mod_cast hi
        have hcd_l := ((isRegularKernelFamily_iterRemainder C hN hm hT l).contDiffOn_x_kernelInFrame
          ht Qx Py hy).contDiffAt
          (Qx.isOpen_frameCoord.mem_nhds (hcb (Metric.ball_subset_closedBall hu)))
        have hsm : (fun u' ↦ F u' l) =
            fun u' ↦ ((-1 : ℝ) ^ (l + 1)) • kernelInFrame Qx Py (iterRemainder C N l t) u' y :=
          rfl
        rw [hsm, iteratedFDeriv_const_smul_apply' (hcd_l.of_le (by exact_mod_cast hi')),
          norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hBK l t ht y hy u (Metric.ball_subset_closedBall hu) i hi'
      have hF_bd : ∀ᵐ l ∂Measure.count, ∀ u ∈ Metric.ball u₀ (ρ / 2),
          ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
            ‖iteratedFDeriv ℝ i (F · l) u‖ ≤ bound i l :=
        ae_of_all _ hF_bd_pt
      have hF_int_der : ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
          Integrable (fun l ↦ iteratedFDeriv ℝ i (F · l) u) Measure.count := fun u hu i hi ↦
        integrable_count_iff.mpr (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun l ↦ hF_bd_pt l u hu i hi) hbound_sum)
      have hF_diff : ∀ᵐ l ∂Measure.count,
          ContDiffOn ℝ (m : WithTop ℕ∞) (F · l) (Metric.ball u₀ (ρ / 2)) :=
        ae_of_all _ fun l ↦
          (((isRegularKernelFamily_iterRemainder C hN hm hT l).contDiffOn_x_kernelInFrame
            ht Qx Py hy).mono
            (Metric.ball_subset_closedBall.trans hcb)).const_smul ((-1 : ℝ) ^ (l + 1))
      obtain ⟨hcd, hder⟩ := contDiffOn_integral_and_iteratedFDeriv_eq (n := (m : ℕ∞))
        Metric.isOpen_ball hF_diff
        (fun u hu i hi ↦ (hF_int_der u hu i hi).aestronglyMeasurable) hF_bd hbound_int
      exact ⟨ρ / 2, by linarith, hcb, hcd, fun u hu j hj ↦
        ⟨hder u hu j (by exact_mod_cast hj), hF_int_der u hu j (by exact_mod_cast hj)⟩⟩
    have hEq_int : ∀ u ∈ Qx.frameCoord,
        kernelInFrame Qx Py (neumannKernel C N t) u y = ∫ l, F u l ∂Measure.count := fun u hu ↦ by
      rw [kernelInFrame_neumannKernel_eq_tsum C hN hm hT Qx Py ht hu hy]
      have hsum_F : Integrable (F u) Measure.count := by
        obtain ⟨BK, hBK_nn, hBK⟩ := exists_factorial_bound_iteratedFDeriv_iterRemainder
          C hN hm hT hC₀_nn hD_ge hHS Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu)
        refine integrable_count_iff.mpr (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun l ↦ ?_) (summable_mul_pow_div_factorial (BK * t ^ 2) (D * t)))
        dsimp only [F]
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        simpa only [norm_iteratedFDeriv_zero] using hBK l t ht y hy u rfl 0 (Nat.zero_le m)
      rw [integral_countable hsum_F]
      congr 1; funext l
      simp [F, Measure.real]
    refine ⟨fun u₀ hu₀ ↦ ?_, fun u₀ hu₀ j hj ↦ ?_⟩
    · obtain ⟨r, hr, hcb, hcd, _⟩ := hloc u₀ hu₀
      have hcd' : ContDiffOn ℝ (m : WithTop ℕ∞)
          (fun u ↦ kernelInFrame Qx Py (neumannKernel C N t) u y) (Metric.ball u₀ r) :=
        hcd.congr fun u hu ↦ hEq_int u (hcb (Metric.ball_subset_closedBall hu))
      exact (hcd'.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hr))).contDiffWithinAt
    · obtain ⟨r, hr, _, _, hder⟩ := hloc u₀ hu₀
      have hEv : (fun u' ↦ kernelInFrame Qx Py (neumannKernel C N t) u' y) =ᶠ[𝓝 u₀]
          (fun u' ↦ ∫ l, F u' l ∂Measure.count) := by
        filter_upwards [Qx.isOpen_frameCoord.mem_nhds hu₀] with u' hu'
        exact hEq_int u' hu'
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds,
        (hder u₀ (Metric.mem_ball_self hr) j hj).1,
        integral_countable (hder u₀ (Metric.mem_ball_self hr) j hj).2]
      congr 1; funext l
      have hcd_l := ((isRegularKernelFamily_iterRemainder C hN hm hT l).contDiffOn_x_kernelInFrame
        ht Qx Py hy).contDiffAt (Qx.isOpen_frameCoord.mem_nhds hu₀)
      simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      exact iteratedFDeriv_const_smul_apply' (hcd_l.of_le (by exact_mod_cast hj))
  refine IsRegularKernelFamily.of_kernelInFrame
    (fun s hs Qx Py y hy ↦ (hcd_and_der Qx Py hs hy).1)
    (fun Qx Py ↦ ?_) (fun Qx Py {Kx} hKx hKx_sub ↦ ?_)
  · -- Joint continuity on `Ioc 0 T × Qx.frameCoord × Py.frameCoord`
    intro p₀ hp₀
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.isOpen_frameCoord p₀.2.1 hp₀.2.1
    have hcb : Metric.closedBall p₀.2.1 (ρ / 2) ⊆ Qx.frameCoord := fun u hu ↦
      hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)
    obtain ⟨BK, hBK_nn, hBK⟩ := exists_factorial_bound_iteratedFDeriv_iterRemainder
      C hN hm hT hC₀_nn hD_ge hHS Qx Py (isCompact_closedBall p₀.2.1 (ρ / 2)) hcb
    let S := Set.Ioc (0 : ℝ) T ×ˢ Metric.closedBall p₀.2.1 (ρ / 2) ×ˢ Py.frameCoord
    have hcont_tsum : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
          ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) •
            kernelInFrame Qx Py (iterRemainder C N l p.1) p.2.1 (Py.chartFromV p.2.2)) S := by
      refine continuousOn_tsum
        (fun l ↦ (((isRegularKernelFamily_iterRemainder C hN hm hT
          l).continuousOn_joint_kernelInFrame Qx Py).mono
          (Set.prod_mono Subset.rfl (Set.prod_mono hcb Subset.rfl))).const_smul
          ((-1 : ℝ) ^ (l + 1)))
        (summable_mul_pow_div_factorial (BK * T ^ 2) (D * T)) fun l p hp ↦ ?_
      have hp1_pos : 0 < p.1 := hp.1.1
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h0 := hBK l p.1 hp.1 (Py.chartFromV p.2.2) (Py.chartFromV_mem_frameSet hp.2.2)
        p.2.1 hp.2.1 0 (Nat.zero_le m)
      rw [norm_iteratedFDeriv_zero] at h0
      refine h0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.1.1.le hp.1.2 2) hBK_nn)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp.1.2 hD_pos.le) l)
        (by positivity) (by positivity)
    have hEq_S : Set.EqOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
          kernelInFrame Qx Py (neumannKernel C N p.1) p.2.1 (Py.chartFromV p.2.2))
        (fun p ↦ ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) •
          kernelInFrame Qx Py (iterRemainder C N l p.1) p.2.1 (Py.chartFromV p.2.2)) S :=
      fun p hp ↦ kernelInFrame_neumannKernel_eq_tsum C hN hm hT Qx Py hp.1 (hcb hp.2.1)
        (Py.chartFromV_mem_frameSet hp.2.2)
    have hcont_S := hcont_tsum.congr hEq_S
    have hp₀_S : p₀ ∈ S := ⟨hp₀.1, Metric.mem_closedBall_self (by linarith), hp₀.2.2⟩
    refine (hcont_S p₀ hp₀_S).mono_of_mem_nhdsWithin ?_
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Metric.ball p₀.2.1 (ρ / 2) ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin (4 * k))))) :=
      isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ)
    have hmem_open : p₀ ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball p₀.2.1 (ρ / 2) ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin (4 * k)))) :=
      ⟨trivial, Metric.mem_ball_self (by linarith), trivial⟩
    have hsub : (Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) ∩
        ((Set.univ : Set ℝ) ×ˢ Metric.ball p₀.2.1 (ρ / 2) ×ˢ
          (Set.univ : Set (EuclideanSpace ℝ (Fin (4 * k))))) ⊆ S := fun p ⟨hp1, hp2⟩ ↦
      ⟨hp1.1, Metric.ball_subset_closedBall hp2.2.1, hp1.2.2⟩
    exact Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (hopen.mem_nhds hmem_open))) hsub
  · -- Uniform `O(s²)` bound on all spatial derivatives `j ≤ m` over compact `Kx`
    obtain ⟨BK, hBK_nn, hBK⟩ := exists_factorial_bound_iteratedFDeriv_iterRemainder
      C hN hm hT hC₀_nn hD_ge hHS Qx Py hKx hKx_sub
    let E_sum : ℝ := ∑' l : ℕ, (D * T) ^ l / (l.factorial : ℝ)
    have hE_nn : 0 ≤ E_sum := tsum_nonneg fun l ↦ by positivity
    refine ⟨BK * E_sum, mul_nonneg hBK_nn hE_nn, fun t ht y hy u hu j hj ↦ ?_⟩
    have ht_pos : 0 < t := ht.1
    rw [(hcd_and_der Qx Py ht hy).2 u (hKx_sub hu) j hj]
    have hsum_bd : Summable (fun l : ℕ ↦ BK * t ^ 2 * ((D * T) ^ l / (l.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (D * T)).mul_left (BK * t ^ 2)
    have hnorm_le : ∀ l : ℕ,
        ‖((-1 : ℝ) ^ (l + 1)) • iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx Py (iterRemainder C N l t) u' y) u‖ ≤
          BK * t ^ 2 * ((D * T) ^ l / (l.factorial : ℝ)) := fun l ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc ‖iteratedFDeriv ℝ j _ u‖
          ≤ BK * t ^ 2 * (D * t) ^ l / (l.factorial : ℝ) := hBK l t ht y hy u hu j hj
        _ ≤ BK * t ^ 2 * (D * T) ^ l / (l.factorial : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht.2 hD_pos.le) l)
                (by positivity))
              (by positivity)
        _ = BK * t ^ 2 * ((D * T) ^ l / (l.factorial : ℝ)) := by ring
    have hsum_n : Summable (fun l : ℕ ↦ ‖((-1 : ℝ) ^ (l + 1)) • iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Py (iterRemainder C N l t) u' y) u‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hsum_bd
    calc ‖∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx Py (iterRemainder C N l t) u' y) u‖
        ≤ ∑' l : ℕ, ‖((-1 : ℝ) ^ (l + 1)) • iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx Py (iterRemainder C N l t) u' y) u‖ :=
          norm_tsum_le_tsum_norm hsum_n
      _ ≤ ∑' l : ℕ, BK * t ^ 2 * ((D * T) ^ l / (l.factorial : ℝ)) :=
          hsum_n.tsum_le_tsum hnorm_le hsum_bd
      _ = BK * t ^ 2 * E_sum := tsum_mul_left
      _ = BK * E_sum * t ^ 2 := by ring

/-! ### 4. Exact Volterra resolvent equation `Q + r_N ⋆ Q = -r_N` -/

/-- Termwise spatial composition of `parametrixRemainder C N τ` with `neumannKernel C N s`. -/
theorem spatialKernelComp_parametrixRemainder_neumannKernel
    (C : NormalFrameCover hdim o) {N m : ℕ}
    (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k)) {T : ℝ} (hT : 0 < T)
    {τ s : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) T) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    spatialKernelComp (parametrixRemainder C N τ) (neumannKernel C N s) x y =
      ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) •
        spatialKernelComp (parametrixRemainder C N τ) (iterRemainder C N l s) x y := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hR := isRegularKernelFamily_parametrixRemainder C hN hm hT
  obtain ⟨C₀, D, hC₀_nn, hD_ge, hHS⟩ :=
    exists_factorial_bound_hsNorm_iterRemainder C hN hm hT
  obtain ⟨BR, hBR_nn, hBR⟩ := hR.exists_bound_hsNorm C
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_formKernelHSNorm C x y
  let F : ℕ → M → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y := fun l z ↦
    ((-1 : ℝ) ^ (l + 1)) • (parametrixRemainder C N τ x z).comp (iterRemainder C N l s z y)
  have hpt_eq : ∀ z : M, (parametrixRemainder C N τ x z).comp (neumannKernel C N s z y) =
      ∑' l : ℕ, F l z := fun z ↦ by
    let L := ContinuousLinearMap.compL ℝ (TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ)
      (TangentSpace 𝓘(ℝ, E) z [⋀^Fin (2 * k)]→L[ℝ] ℝ)
      (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) (parametrixRemainder C N τ x z)
    have hsum := summable_iterRemainder C hN hm hT hs z y
    rw [neumannKernel_def]
    change L (∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • iterRemainder C N l s z y) = _
    rw [L.map_tsum hsum]
    congr 1; funext l
    exact map_smul L _ _
  have hF_int : ∀ l : ℕ, Integrable (F l) (riemannianVolume 𝓘(ℝ, E) M) := fun l ↦
    (integrable_regular_comp_regular C hR (isRegularKernelFamily_iterRemainder C hN hm hT l)
      hτ hs x y).smul ((-1 : ℝ) ^ (l + 1))
  have hF_norm_le : ∀ l : ℕ, ∀ z : M, ‖F l z‖ ≤
      (c_op * (BR * T ^ 2 * (C₀ * T ^ 2))) * (D * T) ^ l / (l.factorial : ℝ) := fun l z ↦ by
    have hs_pos : 0 < s := hs.1
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hD_pos : 0 < D := by linarith
    calc ‖(parametrixRemainder C N τ x z).comp (iterRemainder C N l s z y)‖
        ≤ c_op * formKernelHSNorm
            ((parametrixRemainder C N τ x z).comp (iterRemainder C N l s z y)) := hc_le _
      _ ≤ c_op * (formKernelHSNorm (parametrixRemainder C N τ x z) *
            formKernelHSNorm (iterRemainder C N l s z y)) :=
          mul_le_mul_of_nonneg_left (formKernelHSNorm_comp_le _ _) hc_nn
      _ ≤ c_op * ((BR * T ^ 2) * (C₀ * T ^ 2 * (D * T) ^ l / (l.factorial : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (formKernelHSNorm_nonneg _)
            (by positivity)) hc_nn
          · exact (hBR τ hτ x z).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.1.le hτ.2 2) hBR_nn)
          · exact (hHS l s hs z y).trans (div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2 2) hC₀_nn)
                (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs.2 hD_pos.le) l)
                (by positivity) (by positivity))
              (by positivity))
      _ = (c_op * (BR * T ^ 2 * (C₀ * T ^ 2))) * (D * T) ^ l / (l.factorial : ℝ) := by ring
  let V : ℝ := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  have hsum_int : Summable (fun l : ℕ ↦ ∫ z, ‖F l z‖ ∂riemannianVolume 𝓘(ℝ, E) M) := by
    refine Summable.of_nonneg_of_le (fun l ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      (summable_mul_pow_div_factorial (V * (c_op * (BR * T ^ 2 * (C₀ * T ^ 2)))) (D * T))
    calc ∫ z, ‖F l z‖ ∂riemannianVolume 𝓘(ℝ, E) M
        ≤ ∫ _ : M, ((c_op * (BR * T ^ 2 * (C₀ * T ^ 2))) * (D * T) ^ l / (l.factorial : ℝ))
            ∂riemannianVolume 𝓘(ℝ, E) M :=
          integral_mono (hF_int l).norm (integrable_const _) (hF_norm_le l)
      _ = V * ((c_op * (BR * T ^ 2 * (C₀ * T ^ 2))) * (D * T) ^ l / (l.factorial : ℝ)) := by
          rw [integral_const, smul_eq_mul]
      _ = (V * (c_op * (BR * T ^ 2 * (C₀ * T ^ 2)))) * (D * T) ^ l / (l.factorial : ℝ) := by ring
  have htsum := (hasSum_integral_of_summable_integral_norm hF_int hsum_int).tsum_eq
  rw [spatialKernelComp_def]
  simp_rw [hpt_eq, ← htsum]
  congr 1; funext l
  rw [spatialKernelComp_def, integral_smul]

/-- **Exact Volterra resolvent equation**:
`neumannKernel C N + formKernelConv (parametrixRemainder C N) (neumannKernel C N)` equals
`-parametrixRemainder C N` pointwise for all `t ∈ (0, T]` and `x, y : M`. -/
theorem neumannKernel_add_formKernelConv
    (C : NormalFrameCover hdim o) {N m : ℕ}
    (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k)) {T : ℝ} (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    neumannKernel C N t x y +
        formKernelConv (parametrixRemainder C N) (neumannKernel C N) t x y =
      -parametrixRemainder C N t x y := by
  have hR := isRegularKernelFamily_parametrixRemainder C hN hm hT
  obtain ⟨C₀, D, hC₀_nn, hD_ge, hHS⟩ :=
    exists_factorial_bound_hsNorm_iterRemainder C hN hm hT
  obtain ⟨BR, hBR_nn, hBR⟩ := hR.exists_bound_hsNorm C
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_formKernelHSNorm C x y
  let V : ℝ := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hD_pos : 0 < D := by linarith
  let G : ℕ → ℝ → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y := fun l s ↦
    ((-1 : ℝ) ^ (l + 1)) •
      spatialKernelComp (parametrixRemainder C N (t - s)) (iterRemainder C N l s) x y
  have hG_int : ∀ l : ℕ, IntegrableOn (G l) (Set.Ioo (0 : ℝ) t) volume := fun l ↦
    (integrableOn_spatialKernelComp_regular C hT hR
      (isRegularKernelFamily_iterRemainder C hN hm hT l) ht
      (a := 0) (b := t) le_rfl le_rfl x y).smul ((-1 : ℝ) ^ (l + 1))
  have hG_norm : ∀ l : ℕ, ∀ s ∈ Set.Ioo (0 : ℝ) t,
      ‖G l s‖ ≤ (c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2)))) * (D * T) ^ l / (l.factorial : ℝ) :=
    fun l s hs ↦ by
      have hs_pos : 0 < s := hs.1
      have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
      dsimp only [G]
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc ‖spatialKernelComp (parametrixRemainder C N (t - s)) (iterRemainder C N l s) x y‖
          ≤ c_op * formKernelHSNorm _ := hc_le _
        _ ≤ c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2 * (D * T) ^ l / (l.factorial : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ hc_nn
            exact formKernelHSNorm_spatialKernelComp_le C hR
              (isRegularKernelFamily_iterRemainder C hN hm hT l) hts hsT
              (by positivity) (by positivity)
              (fun a b ↦ (hBR (t - s) hts a b).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hBR_nn))
              (fun a b ↦ (hHS l s hsT a b).trans (div_le_div_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hC₀_nn)
                  (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsT.2 hD_pos.le) l)
                  (by positivity) (by positivity))
                (by positivity))) x y
        _ = (c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2)))) * (D * T) ^ l / (l.factorial : ℝ) := by ring
  have hsum_G : Summable (fun l : ℕ ↦ ∫ s in Set.Ioo (0 : ℝ) t, ‖G l s‖) := by
    refine Summable.of_nonneg_of_le (fun l ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      (summable_mul_pow_div_factorial (T * (c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2))))) (D * T))
    let cM : ℝ := (c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2)))) * (D * T) ^ l / (l.factorial : ℝ)
    have hcM_nn : 0 ≤ cM := by dsimp only [cM]; positivity
    calc ∫ s in Set.Ioo (0 : ℝ) t, ‖G l s‖
        ≤ ∫ _ in Set.Ioo (0 : ℝ) t, cM :=
          integral_mono_ae (hG_int l).norm (integrableOn_const (by simp [Real.volume_Ioo]))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hG_norm l s hs)
      _ = t * cM := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.1.le, sub_zero]
      _ ≤ T * cM := mul_le_mul_of_nonneg_right ht.2 hcM_nn
      _ = (T * (c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2))))) * (D * T) ^ l / (l.factorial : ℝ) := by
          dsimp only [cM]; ring
  have hconv_eq : formKernelConv (parametrixRemainder C N) (neumannKernel C N) t x y =
      ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • iterRemainder C N (l + 1) t x y := by
    rw [formKernelConv_def]
    have hcongr : (∫ s in Set.Ioo (0 : ℝ) t,
          spatialKernelComp (parametrixRemainder C N (t - s)) (neumannKernel C N s) x y) =
        ∫ s in Set.Ioo (0 : ℝ) t, ∑' l : ℕ, G l s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
      exact spatialKernelComp_parametrixRemainder_neumannKernel C hN hm hT hts hsT x y
    rw [hcongr, ← (hasSum_integral_of_summable_integral_norm hG_int hsum_G).tsum_eq]
    congr 1; funext l
    rw [iterRemainder_succ, formKernelConv_def]
    exact integral_smul _ _
  have hsum := summable_iterRemainder C hN hm hT ht x y
  have hQ_split : neumannKernel C N t x y =
      -parametrixRemainder C N t x y -
        ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • iterRemainder C N (l + 1) t x y := by
    rw [neumannKernel_def, hsum.tsum_eq_zero_add]
    have h0 : ((-1 : ℝ) ^ (0 + 1)) • iterRemainder C N 0 t x y =
        -parametrixRemainder C N t x y := by
      simp [iterRemainder_zero]
    have htail : (fun l : ℕ ↦ ((-1 : ℝ) ^ (l + 1 + 1)) • iterRemainder C N (l + 1) t x y) =
        fun l : ℕ ↦ -(((-1 : ℝ) ^ (l + 1)) • iterRemainder C N (l + 1) t x y) := funext fun l ↦ by
      rw [pow_succ, mul_neg, mul_one, neg_smul]
    rw [h0, htail, tsum_neg, sub_eq_add_neg]
  rw [hQ_split, hconv_eq, sub_add_cancel]

end NeumannTheory

end TauCeti

end
