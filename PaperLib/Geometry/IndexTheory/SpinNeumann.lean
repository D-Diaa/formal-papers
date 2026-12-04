/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinDuhamel

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Neumann Series for the Volterra Resolvent of the Spin Heat Parametrix

Given the order-`N` spin heat parametrix remainder `r_N = spinParametrixRemainder C N` on a
closed oriented Riemannian `4(k + 1)`-manifold, this module constructs its iterated Volterra
convolutions `spinIterRemainder C N l` (`r_N^{*(l+1)}`) and proves factorial bounds on both their
Hilbert–Schmidt norms and all spatial frame derivatives of order `≤ m`
(`m + 4 ≤ 2 * (N - 2 * (k + 1))`).

Summing `spinNeumannKernel C N t x y = ∑' l, (-1)^(l+1) • spinIterRemainder C N l`
yields a `(T, m)`-regular spin kernel family solving `Q + r_N ⋆ Q = -r_N`.
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

open TauCeti
open PaperLib (aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable)

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace)

/-! ### 1. Iterated spin remainder kernels and the Neumann series -/

section SpinNeumannDefs

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- Iterated Volterra convolution of the order-`N` spin parametrix remainder:
`spinIterRemainder C N 0 = r_N` and
`spinIterRemainder C N (l + 1) = r_N ⋆ spinIterRemainder C N l`. -/
def spinIterRemainder {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) :
    ℕ → ℝ → ∀ x y : M, SpinKernelFiber P x y
  | 0 => spinParametrixRemainder C N
  | l + 1 => spinKernelConv (spinParametrixRemainder C N) (spinIterRemainder C N l)

@[simp]
theorem spinIterRemainder_zero {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) :
    spinIterRemainder C N 0 = spinParametrixRemainder C N := rfl

@[simp]
theorem spinIterRemainder_succ {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N l : ℕ) :
    spinIterRemainder C N (l + 1) =
      spinKernelConv (spinParametrixRemainder C N) (spinIterRemainder C N l) := rfl

/-- Alternating Neumann series `Q(t, x, y) = ∑' l, (-1)^(l+1) • r_N^{*(l+1)}(t, x, y)` solving
the Volterra resolvent equation `Q + r_N ⋆ Q = -r_N`. -/
def spinNeumannKernel {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ) (x y : M) :
    SpinKernelFiber P x y :=
  ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • spinIterRemainder C N l t x y

theorem spinNeumannKernel_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ) (x y : M) :
    spinNeumannKernel C N t x y =
      ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • spinIterRemainder C N l t x y := rfl

end SpinNeumannDefs

/-! ### 2. Regularity and factorial bounds for `spinIterRemainder` -/

section SpinNeumannTheory

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

private theorem spinCoordCLM_apply' {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) (A : SpinKernelFiber P x y) :
    spinCoordCLM Qx Py hx hy A = spinFrameKernelCoord Qx Py hx hy A := rfl

private theorem setIntegral_Ioo_pow_eq_spin {t : ℝ} (ht : 0 ≤ t) (l : ℕ) :
    ∫ s in Set.Ioo (0 : ℝ) t, s ^ l = t ^ (l + 1) / ((l : ℝ) + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    integral_pow, zero_pow (Nat.succ_ne_zero l), sub_zero]

private theorem summable_mul_pow_div_factorial_spin (c r : ℝ) :
    Summable (fun l : ℕ ↦ c * r ^ l / (l.factorial : ℝ)) := by
  have h : (fun l : ℕ ↦ c * r ^ l / (l.factorial : ℝ)) =
      fun l : ℕ ↦ c * (r ^ l / (l.factorial : ℝ)) := funext fun l ↦ mul_div_assoc c _ _
  rw [h]
  exact (Real.summable_pow_div_factorial r).mul_left c

/-- Every iterated Volterra convolution `spinIterRemainder C N l` is `(T, m)`-regular whenever
`2 * (k + 1) ≤ N` and `m + 4 ≤ 2 * (N - 2 * (k + 1))`. -/
theorem isRegularSpinKernelFamily_spinIterRemainder
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {T : ℝ} (hT : 0 < T)
    (l : ℕ) :
    IsRegularSpinKernelFamily hdim o S T m (spinIterRemainder C N l) := by
  have hR := isRegularSpinKernelFamily_spinParametrixRemainder C hN hm hT
  induction l with
  | zero => exact hR
  | succ l ih => exact isRegularSpinKernelFamily_spinKernelConv_regular C hT hR ih

/-- Global factorial Hilbert–Schmidt norm bound for the iterated Volterra convolutions
`spinIterRemainder C N l`: there exist `C₀ ≥ 0` and `D ≥ 1` such that
`spinKernelHSNorm P (spinIterRemainder C N l t x y) ≤ C₀ * t^2 * (D * t)^l / l!`. -/
theorem exists_factorial_bound_hsNorm_spinIterRemainder
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {T : ℝ} (hT : 0 < T) :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 1 ≤ D ∧
      ∀ l : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
        spinKernelHSNorm P (spinIterRemainder C N l t x y) ≤
          C₀ * t ^ 2 * (D * t) ^ l / (l.factorial : ℝ) := by
  have hR : IsRegularSpinKernelFamily hdim o S T m (spinParametrixRemainder C N) :=
    isRegularSpinKernelFamily_spinParametrixRemainder C hN hm hT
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
    have hL := isRegularSpinKernelFamily_spinIterRemainder C hN hm hT l
    have hint : IntegrableOn
        (fun s ↦ spinSpatialKernelComp
          (spinParametrixRemainder C N (t - s)) (spinIterRemainder C N l s) x y)
        (Set.Ioo (0 : ℝ) t) volume :=
      integrableOn_spinSpatialKernelComp_regular C hT hR hL ht le_rfl le_rfl x y
    have hmeas_hs : AEStronglyMeasurable
        (fun s ↦ spinKernelHSNorm P (spinSpatialKernelComp
          (spinParametrixRemainder C N (t - s)) (spinIterRemainder C N l s) x y))
        (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
      (continuous_spinKernelHSNorm_fiber P x y).comp_aestronglyMeasurable hint.aestronglyMeasurable
    let coeff : ℝ := D * (C₀ * t ^ 2 * D ^ l / (l.factorial : ℝ))
    have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
    have hpt : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        spinKernelHSNorm P (spinSpatialKernelComp
          (spinParametrixRemainder C N (t - s)) (spinIterRemainder C N l s) x y) ≤
          coeff * s ^ l := fun s hs ↦ by
      have hs_pos : 0 < s := hs.1
      have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have h1 := spinKernelHSNorm_spatialKernelComp_le C hR hL hts hsT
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
      calc spinKernelHSNorm P _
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
        (fun s ↦ spinKernelHSNorm P (spinSpatialKernelComp
          (spinParametrixRemainder C N (t - s)) (spinIterRemainder C N l s) x y))
        (Set.Ioo (0 : ℝ) t) volume :=
      hint_rhs.mono' hmeas_hs (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (spinKernelHSNorm_nonneg P _)]
        exact hpt s hs)
    rw [spinIterRemainder_succ, spinKernelConv_def]
    calc spinKernelHSNorm P (∫ s in Set.Ioo (0 : ℝ) t,
            spinSpatialKernelComp (spinParametrixRemainder C N (t - s))
              (spinIterRemainder C N l s) x y)
        ≤ ∫ s in Set.Ioo (0 : ℝ) t, spinKernelHSNorm P (spinSpatialKernelComp
            (spinParametrixRemainder C N (t - s)) (spinIterRemainder C N l s) x y) :=
          spinKernelHSNorm_integral_le P hint
      _ ≤ ∫ s in Set.Ioo (0 : ℝ) t, coeff * s ^ l :=
          integral_mono_ae hint_lhs hint_rhs
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hpt s hs)
      _ = coeff * (∫ s in Set.Ioo (0 : ℝ) t, s ^ l) := integral_const_mul coeff _
      _ = coeff * (t ^ (l + 1) / ((l : ℝ) + 1)) := by
          rw [setIntegral_Ioo_pow_eq_spin ht.1.le l]
      _ = C₀ * t ^ 2 * (D * t) ^ (l + 1) / ((l + 1).factorial : ℝ) := by
          have hfac : ((l + 1).factorial : ℝ) = ((l : ℝ) + 1) * (l.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfac, mul_pow]
          dsimp only [coeff]
          have h1 : (l.factorial : ℝ) ≠ 0 := by positivity
          have h2 : (l : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1, h2]
          ring

/-- Factorial bound on all spatial derivatives (`j ≤ m`) of `spinIterRemainder C N l` over a
compact set `Kx ⊆ Qx.norm.frameCoord`, uniform in `y ∈ Py.norm.frameSet` and `t ∈ (0, T]`. -/
theorem exists_factorial_bound_iteratedFDeriv_spinIterRemainder
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {T : ℝ} (hT : 0 < T)
    {C₀ D : ℝ} (hC₀_nn : 0 ≤ C₀) (hD_ge : 1 ≤ D)
    (hHS : ∀ l : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
      spinKernelHSNorm P (spinIterRemainder C N l t x y) ≤
        C₀ * t ^ 2 * (D * t) ^ l / (l.factorial : ℝ))
    (Qx Py : SpinFramePatch hdim o P S)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.norm.frameCoord) :
    ∃ BK : ℝ, 0 ≤ BK ∧
      ∀ l : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ y ∈ Py.norm.frameSet,
        ∀ u ∈ Kx, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py
            (spinIterRemainder C N l t) u' y) u‖ ≤
          BK * t ^ 2 * (D * t) ^ l / (l.factorial : ℝ) := by
  have hR := isRegularSpinKernelFamily_spinParametrixRemainder C hN hm hT
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := hR.exists_bound Qx Py hKx hKx_sub
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_bound_iteratedFDeriv_spinSpatialKernelComp_regular (m₂ := m) C hR Qx Py hKx hKx_sub
  let BK : ℝ := max B₀ (CA * T ^ 2 * C₀)
  have hBK_nn : 0 ≤ BK := le_max_of_le_left hB₀_nn
  have hB₀_le : B₀ ≤ BK := le_max_left _ _
  have hCA_le : CA * T ^ 2 * C₀ ≤ BK := le_max_right _ _
  have hD_pos : 0 < D := by linarith
  refine ⟨BK, hBK_nn, fun l t ht y hy u hu j hj ↦ ?_⟩
  cases l with
  | zero =>
    simpa only [spinIterRemainder_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one] using (hB₀ t ht y hy u hu j hj).trans
        (mul_le_mul_of_nonneg_right hB₀_le (by positivity))
  | succ l =>
    have ht_pos : 0 < t := ht.1
    have hL := isRegularSpinKernelFamily_spinIterRemainder C hN hm hT l
    rw [spinIterRemainder_succ,
      (contDiffOn_and_iteratedFDeriv_spinKernelConv_regular C hT hR hL Qx Py ht hy).2
        u (hKx_sub hu) j hj]
    let g := fun s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrixRemainder C N (t - s))
          (spinIterRemainder C N l s)) u' y) u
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
        Qx.norm.isOpen_frameCoord (fun u' hu' ↦ ?_) ?_ j hj u (hKx_sub hu)
      · have hint_u := integrableOn_spinSpatialKernelComp_regular C hT hR hL ht
          (a := 0) (b := t) le_rfl le_rfl (Qx.norm.chartFromV u') y
        let L := spinCoordCLM Qx Py (Qx.norm.chartFromV_mem_frameSet hu') hy
        have hEq : (fun s ↦ spinKernelInFrame Qx Py
              (spinSpatialKernelComp (spinParametrixRemainder C N (t - s))
                (spinIterRemainder C N l s)) u' y) = fun s ↦ L (spinSpatialKernelComp
                  (spinParametrixRemainder C N (t - s)) (spinIterRemainder C N l s)
                  (Qx.norm.chartFromV u') y) :=
          funext fun s ↦ by
            rw [spinKernelInFrame_of_mem Qx Py _ hu' hy, spinCoordCLM_apply']
        rw [hEq]
        exact (L.integrableOn_comp hint_u).aestronglyMeasurable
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
          rw [setIntegral_Ioo_pow_eq_spin ht.1.le l]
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

/-! ### 3. Summability and `(T, m)`-regularity of `spinNeumannKernel` -/

private lemma spinKernelFiber_finiteReal (P : SpinHermitianPair hD) (x y : M) :
    FiniteDimensional ℝ (SpinKernelFiber P x y) :=
  let _ : FiniteDimensional ℂ (SpinSpace P x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x
  let _ : FiniteDimensional ℂ (SpinSpace P y) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) y
  Module.Finite.trans ℂ _

private lemma spinKernelFiber_complete (P : SpinHermitianPair hD) (x y : M) :
    CompleteSpace (SpinKernelFiber P x y) :=
  let _ : FiniteDimensional ℝ (SpinKernelFiber P x y) := spinKernelFiber_finiteReal P x y
  FiniteDimensional.completeSpace ℝ _

/-- Absolute summability of the alternating spin Neumann series at every `(t, x, y)` for
`t ∈ (0, T]`. -/
theorem summable_spinIterRemainder
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {T : ℝ} (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Summable (fun l : ℕ ↦ ((-1 : ℝ) ^ (l + 1)) • spinIterRemainder C N l t x y) := by
  obtain ⟨C₀, D, hC₀_nn, hD_ge, hHS⟩ :=
    exists_factorial_bound_hsNorm_spinIterRemainder C hN hm hT
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_spinKernelHSNorm C x y
  let _ : FiniteDimensional ℝ (SpinKernelFiber P x y) := spinKernelFiber_finiteReal P x y
  let _ : CompleteSpace (SpinKernelFiber P x y) := spinKernelFiber_complete P x y
  refine Summable.of_norm_bounded (g := fun l : ℕ ↦
      (c_op * (C₀ * t ^ 2)) * (D * t) ^ l / (l.factorial : ℝ))
    (summable_mul_pow_div_factorial_spin _ _) fun l ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc ‖spinIterRemainder C N l t x y‖
      ≤ c_op * spinKernelHSNorm P (spinIterRemainder C N l t x y) := hc_le _
    _ ≤ c_op * (C₀ * t ^ 2 * (D * t) ^ l / (l.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hHS l t ht x y) hc_nn
    _ = (c_op * (C₀ * t ^ 2)) * (D * t) ^ l / (l.factorial : ℝ) := by ring

/-- Frame-coordinate representation of `spinNeumannKernel C N t` as a convergent `tsum` in
`SpinEndCoord Fpos Fneg`. -/
theorem spinKernelInFrame_spinNeumannKernel_eq_tsum
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {T : ℝ} (hT : 0 < T)
    (Qx Py : SpinFramePatch hdim o P S) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {y : M} (hy : y ∈ Py.norm.frameSet) :
    spinKernelInFrame Qx Py (spinNeumannKernel C N t) u y =
      ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) •
        spinKernelInFrame Qx Py (spinIterRemainder C N l t) u y := by
  rw [spinKernelInFrame_of_mem Qx Py _ hu hy, spinNeumannKernel_def]
  have hsum := summable_spinIterRemainder C hN hm hT ht (Qx.norm.chartFromV u) y
  let L := spinCoordCLM Qx Py (Qx.norm.chartFromV_mem_frameSet hu) hy
  have hL : ∀ A, spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu) hy A = L A :=
    fun _ ↦ rfl
  rw [hL, L.map_tsum hsum]
  congr 1; funext l
  rw [map_smul, ← hL]
  exact congrArg (((-1 : ℝ) ^ (l + 1)) • ·) (spinKernelInFrame_of_mem Qx Py _ hu hy).symm

/-- The spin Neumann series `spinNeumannKernel C N` is `(T, m)`-regular whenever
`2 * (k + 1) ≤ N` and `m + 4 ≤ 2 * (N - 2 * (k + 1))`. -/
theorem isRegularSpinKernelFamily_spinNeumannKernel
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {T : ℝ} (hT : 0 < T) :
    IsRegularSpinKernelFamily hdim o S T m (spinNeumannKernel C N) := by
  obtain ⟨C₀, D, hC₀_nn, hD_ge, hHS⟩ :=
    exists_factorial_bound_hsNorm_spinIterRemainder C hN hm hT
  have hD_pos : 0 < D := by linarith
  have hcd_and_der : ∀ (Qx Py : SpinFramePatch hdim o P S) {t : ℝ},
      t ∈ Set.Ioc (0 : ℝ) T → ∀ {y : M}, y ∈ Py.norm.frameSet →
        ContDiffOn ℝ (m : WithTop ℕ∞)
          (fun u ↦ spinKernelInFrame Qx Py (spinNeumannKernel C N t) u y) Qx.norm.frameCoord ∧
        ∀ u ∈ Qx.norm.frameCoord, ∀ j ≤ m,
          iteratedFDeriv ℝ j
              (fun u' ↦ spinKernelInFrame Qx Py (spinNeumannKernel C N t) u' y) u =
            ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) •
              iteratedFDeriv ℝ j
                (fun u' ↦ spinKernelInFrame Qx Py (spinIterRemainder C N l t) u' y) u := by
    intro Qx Py t ht y hy
    have ht_pos : 0 < t := ht.1
    let F : EuclideanSpace ℝ (Fin (4 * (k + 1))) → ℕ → SpinEndCoord Fpos Fneg :=
      fun u l ↦ ((-1 : ℝ) ^ (l + 1)) •
        spinKernelInFrame Qx Py (spinIterRemainder C N l t) u y
    have hloc : ∀ u₀ ∈ Qx.norm.frameCoord, ∃ r > 0,
        Metric.closedBall u₀ r ⊆ Qx.norm.frameCoord ∧
        ContDiffOn ℝ (m : WithTop ℕ∞)
          (fun u ↦ ∫ l, F u l ∂Measure.count) (Metric.ball u₀ r) ∧
        ∀ u ∈ Metric.ball u₀ r, ∀ j ≤ m,
          iteratedFDeriv ℝ j (fun u' ↦ ∫ l, F u' l ∂Measure.count) u =
            ∫ l, iteratedFDeriv ℝ j (F · l) u ∂Measure.count ∧
          Integrable (fun l ↦ iteratedFDeriv ℝ j (F · l) u) Measure.count :=
      fun u₀ hu₀ ↦ by
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.norm.isOpen_frameCoord u₀ hu₀
      have hcb : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.norm.frameCoord := fun u hu ↦
        hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)
      obtain ⟨BK, hBK_nn, hBK⟩ := exists_factorial_bound_iteratedFDeriv_spinIterRemainder
        C hN hm hT hC₀_nn hD_ge hHS Qx Py (isCompact_closedBall u₀ (ρ / 2)) hcb
      let bound : ℕ → ℕ → ℝ := fun _ l ↦ BK * t ^ 2 * (D * t) ^ l / (l.factorial : ℝ)
      have hbound_nn : ∀ l : ℕ, 0 ≤ bound 0 l := fun l ↦ by dsimp only [bound]; positivity
      have hbound_sum : Summable (bound 0) :=
        summable_mul_pow_div_factorial_spin (BK * t ^ 2) (D * t)
      have hbound_int : ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
          Integrable (bound i) Measure.count := fun i _ ↦
        integrable_count_iff.mpr (by
          simpa only [bound, Real.norm_eq_abs, abs_of_nonneg (hbound_nn _)] using hbound_sum)
      have hF_bd_pt : ∀ l : ℕ, ∀ u ∈ Metric.ball u₀ (ρ / 2),
          ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
            ‖iteratedFDeriv ℝ i (F · l) u‖ ≤ bound i l := fun l u hu i hi ↦ by
        have hi' : i ≤ m := by exact_mod_cast hi
        have hcd_l := ((isRegularSpinKernelFamily_spinIterRemainder C hN hm hT l).contDiffOn_x
          t ht Qx Py y hy).contDiffAt
          (Qx.norm.isOpen_frameCoord.mem_nhds (hcb (Metric.ball_subset_closedBall hu)))
        have hsm : (fun u' ↦ F u' l) = fun u' ↦
            ((-1 : ℝ) ^ (l + 1)) • spinKernelInFrame Qx Py (spinIterRemainder C N l t) u' y :=
          rfl
        rw [hsm, iteratedFDeriv_const_smul_apply' (hcd_l.of_le (by exact_mod_cast hi')),
          norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hBK l t ht y hy u (Metric.ball_subset_closedBall hu) i hi'
      have hF_bd : ∀ᵐ l ∂Measure.count, ∀ u ∈ Metric.ball u₀ (ρ / 2),
          ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
            ‖iteratedFDeriv ℝ i (F · l) u‖ ≤ bound i l :=
        ae_of_all _ hF_bd_pt
      have hF_int_der : ∀ u ∈ Metric.ball u₀ (ρ / 2),
          ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
            Integrable (fun l ↦ iteratedFDeriv ℝ i (F · l) u) Measure.count :=
        fun u hu i hi ↦
        integrable_count_iff.mpr (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun l ↦ hF_bd_pt l u hu i hi) hbound_sum)
      have hF_diff : ∀ᵐ l ∂Measure.count,
          ContDiffOn ℝ (m : WithTop ℕ∞) (F · l) (Metric.ball u₀ (ρ / 2)) :=
        ae_of_all _ fun l ↦
          (((isRegularSpinKernelFamily_spinIterRemainder C hN hm hT l).contDiffOn_x
            t ht Qx Py y hy).mono (Metric.ball_subset_closedBall.trans hcb)).const_smul
            ((-1 : ℝ) ^ (l + 1))
      obtain ⟨hcd, hder⟩ := contDiffOn_integral_and_iteratedFDeriv_eq (n := (m : ℕ∞))
        Metric.isOpen_ball hF_diff
        (fun u hu i hi ↦ (hF_int_der u hu i hi).aestronglyMeasurable) hF_bd hbound_int
      exact ⟨ρ / 2, by linarith, hcb, hcd, fun u hu j hj ↦
        ⟨hder u hu j (by exact_mod_cast hj), hF_int_der u hu j (by exact_mod_cast hj)⟩⟩
    have hEq_int : ∀ u ∈ Qx.norm.frameCoord,
        spinKernelInFrame Qx Py (spinNeumannKernel C N t) u y =
          ∫ l, F u l ∂Measure.count := fun u hu ↦ by
      rw [spinKernelInFrame_spinNeumannKernel_eq_tsum C hN hm hT Qx Py ht hu hy]
      have hsum_F : Integrable (F u) Measure.count := by
        obtain ⟨BK, hBK_nn, hBK⟩ := exists_factorial_bound_iteratedFDeriv_spinIterRemainder
          C hN hm hT hC₀_nn hD_ge hHS Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu)
        refine integrable_count_iff.mpr (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun l ↦ ?_) (summable_mul_pow_div_factorial_spin (BK * t ^ 2) (D * t)))
        dsimp only [F]
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        simpa only [norm_iteratedFDeriv_zero] using hBK l t ht y hy u rfl 0 (Nat.zero_le m)
      rw [integral_countable hsum_F]
      congr 1; funext l
      simp [F, Measure.real]
    refine ⟨fun u₀ hu₀ ↦ ?_, fun u₀ hu₀ j hj ↦ ?_⟩
    · obtain ⟨r, hr, hcb, hcd, _⟩ := hloc u₀ hu₀
      have hcd' : ContDiffOn ℝ (m : WithTop ℕ∞)
          (fun u ↦ spinKernelInFrame Qx Py (spinNeumannKernel C N t) u y)
          (Metric.ball u₀ r) :=
        hcd.congr fun u hu ↦ hEq_int u (hcb (Metric.ball_subset_closedBall hu))
      exact (hcd'.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hr))).contDiffWithinAt
    · obtain ⟨r, hr, _, _, hder⟩ := hloc u₀ hu₀
      have hEv : (fun u' ↦ spinKernelInFrame Qx Py (spinNeumannKernel C N t) u' y) =ᶠ[𝓝 u₀]
          (fun u' ↦ ∫ l, F u' l ∂Measure.count) := by
        filter_upwards [Qx.norm.isOpen_frameCoord.mem_nhds hu₀] with u' hu'
        exact hEq_int u' hu'
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds,
        (hder u₀ (Metric.mem_ball_self hr) j hj).1,
        integral_countable (hder u₀ (Metric.mem_ball_self hr) j hj).2]
      congr 1; funext l
      have hcd_l := ((isRegularSpinKernelFamily_spinIterRemainder C hN hm hT l).contDiffOn_x
        t ht Qx Py y hy).contDiffAt (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)
      simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      exact iteratedFDeriv_const_smul_apply' (hcd_l.of_le (by exact_mod_cast hj))
  refine ⟨fun s hs Qx Py y hy ↦ (hcd_and_der Qx Py hs hy).1,
    fun Qx Py ↦ ?_, fun Qx Py {Kx} hKx hKx_sub ↦ ?_⟩
  · intro p₀ hp₀
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
      Metric.isOpen_iff.mp Qx.norm.isOpen_frameCoord p₀.2.1 hp₀.2.1
    have hcb : Metric.closedBall p₀.2.1 (ρ / 2) ⊆ Qx.norm.frameCoord := fun u hu ↦
      hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)
    obtain ⟨BK, hBK_nn, hBK⟩ := exists_factorial_bound_iteratedFDeriv_spinIterRemainder
      C hN hm hT hC₀_nn hD_ge hHS Qx Py (isCompact_closedBall p₀.2.1 (ρ / 2)) hcb
    let S := Set.Ioc (0 : ℝ) T ×ˢ Metric.closedBall p₀.2.1 (ρ / 2) ×ˢ Py.norm.frameCoord
    have hcont_tsum : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
            EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) •
            spinKernelInFrame Qx Py (spinIterRemainder C N l p.1) p.2.1
              (Py.norm.chartFromV p.2.2)) S := by
      refine continuousOn_tsum
        (fun l ↦ (((isRegularSpinKernelFamily_spinIterRemainder C hN hm hT l).continuousOn_joint
          Qx Py).mono (Set.prod_mono Subset.rfl (Set.prod_mono hcb Subset.rfl))).const_smul
          ((-1 : ℝ) ^ (l + 1)))
        (summable_mul_pow_div_factorial_spin (BK * T ^ 2) (D * T)) fun l p hp ↦ ?_
      have hp1_pos : 0 < p.1 := hp.1.1
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h0 := hBK l p.1 hp.1 (Py.norm.chartFromV p.2.2) (Py.norm.chartFromV_mem_frameSet hp.2.2)
        p.2.1 hp.2.1 0 (Nat.zero_le m)
      rw [norm_iteratedFDeriv_zero] at h0
      refine h0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.1.1.le hp.1.2 2) hBK_nn)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp.1.2 hD_pos.le) l)
        (by positivity) (by positivity)
    have hEq_S : Set.EqOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
            EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          spinKernelInFrame Qx Py (spinNeumannKernel C N p.1) p.2.1 (Py.norm.chartFromV p.2.2))
        (fun p ↦ ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) •
          spinKernelInFrame Qx Py (spinIterRemainder C N l p.1) p.2.1
            (Py.norm.chartFromV p.2.2)) S :=
      fun p hp ↦ spinKernelInFrame_spinNeumannKernel_eq_tsum C hN hm hT Qx Py hp.1 (hcb hp.2.1)
        (Py.norm.chartFromV_mem_frameSet hp.2.2)
    have hcont_S := hcont_tsum.congr hEq_S
    have hp₀_S : p₀ ∈ S := ⟨hp₀.1, Metric.mem_closedBall_self (by linarith), hp₀.2.2⟩
    refine (hcont_S p₀ hp₀_S).mono_of_mem_nhdsWithin ?_
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Metric.ball p₀.2.1 (ρ / 2) ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin (4 * (k + 1)))))) :=
      isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ)
    have hmem_open : p₀ ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball p₀.2.1 (ρ / 2) ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))) :=
      ⟨trivial, Metric.mem_ball_self (by linarith), trivial⟩
    have hsub : (Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) ∩
        ((Set.univ : Set ℝ) ×ˢ Metric.ball p₀.2.1 (ρ / 2) ×ˢ
          (Set.univ : Set (EuclideanSpace ℝ (Fin (4 * (k + 1)))))) ⊆ S :=
      fun p ⟨hp1, hp2⟩ ↦ ⟨hp1.1, Metric.ball_subset_closedBall hp2.2.1, hp1.2.2⟩
    exact Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (hopen.mem_nhds hmem_open))) hsub
  · obtain ⟨BK, hBK_nn, hBK⟩ := exists_factorial_bound_iteratedFDeriv_spinIterRemainder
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
            (fun u' ↦ spinKernelInFrame Qx Py (spinIterRemainder C N l t) u' y) u‖ ≤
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
          (fun u' ↦ spinKernelInFrame Qx Py (spinIterRemainder C N l t) u' y) u‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hsum_bd
    calc ‖∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py (spinIterRemainder C N l t) u' y) u‖
        ≤ ∑' l : ℕ, ‖((-1 : ℝ) ^ (l + 1)) • iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py (spinIterRemainder C N l t) u' y) u‖ :=
          norm_tsum_le_tsum_norm hsum_n
      _ ≤ ∑' l : ℕ, BK * t ^ 2 * ((D * T) ^ l / (l.factorial : ℝ)) :=
          hsum_n.tsum_le_tsum hnorm_le hsum_bd
      _ = BK * t ^ 2 * E_sum := tsum_mul_left
      _ = BK * E_sum * t ^ 2 := by ring

/-! ### 4. Exact Volterra resolvent equation `Q + r_N ⋆ Q = -r_N` -/

/-- Termwise spatial composition of `spinParametrixRemainder C N τ` with
`spinNeumannKernel C N s`. -/
theorem spinSpatialKernelComp_spinParametrixRemainder_spinNeumannKernel
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {T : ℝ} (hT : 0 < T)
    {τ s : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) T) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    spinSpatialKernelComp (spinParametrixRemainder C N τ) (spinNeumannKernel C N s) x y =
      ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) •
        spinSpatialKernelComp (spinParametrixRemainder C N τ) (spinIterRemainder C N l s) x y := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let _ : FiniteDimensional ℝ (SpinKernelFiber P x y) := spinKernelFiber_finiteReal P x y
  let _ : CompleteSpace (SpinKernelFiber P x y) := spinKernelFiber_complete P x y
  have hR := isRegularSpinKernelFamily_spinParametrixRemainder C hN hm hT
  obtain ⟨C₀, D, hC₀_nn, hD_ge, hHS⟩ :=
    exists_factorial_bound_hsNorm_spinIterRemainder C hN hm hT
  obtain ⟨BR, hBR_nn, hBR⟩ := hR.exists_bound_hsNorm C
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_spinKernelHSNorm C x y
  let F : ℕ → M → SpinKernelFiber P x y := fun l z ↦
    ((-1 : ℝ) ^ (l + 1)) •
      (spinParametrixRemainder C N τ x z).comp (spinIterRemainder C N l s z y)
  have hpt_eq : ∀ z : M,
      (spinParametrixRemainder C N τ x z).comp (spinNeumannKernel C N s z y) =
        ∑' l : ℕ, F l z := fun z ↦ by
    let _ : FiniteDimensional ℂ (SpinSpace P x) :=
      VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x
    let _ : FiniteDimensional ℂ (SpinSpace P y) :=
      VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) y
    let _ : FiniteDimensional ℂ (SpinSpace P z) :=
      VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) z
    let L : SpinKernelFiber P z y →L[ℝ] SpinKernelFiber P x y :=
      (ContinuousLinearMap.compL ℂ (SpinSpace P y) (SpinSpace P z) (SpinSpace P x)
        (spinParametrixRemainder C N τ x z)).restrictScalars ℝ
    have hsum := summable_spinIterRemainder C hN hm hT hs z y
    rw [spinNeumannKernel_def]
    change L (∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • spinIterRemainder C N l s z y) = _
    rw [L.map_tsum hsum]
    congr 1; funext l
    exact map_smul L _ _
  have hF_int : ∀ l : ℕ, Integrable (F l) (riemannianVolume 𝓘(ℝ, E) M) := fun l ↦
    (integrable_spinRegular_comp_regular C hR (isRegularSpinKernelFamily_spinIterRemainder
      C hN hm hT l) hτ hs x y).smul ((-1 : ℝ) ^ (l + 1))
  have hF_norm_le : ∀ l : ℕ, ∀ z : M, ‖F l z‖ ≤
      (c_op * (BR * T ^ 2 * (C₀ * T ^ 2))) * (D * T) ^ l / (l.factorial : ℝ) := fun l z ↦ by
    have hs_pos : 0 < s := hs.1
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hD_pos : 0 < D := by linarith
    calc ‖(spinParametrixRemainder C N τ x z).comp (spinIterRemainder C N l s z y)‖
        ≤ c_op * spinKernelHSNorm P
            ((spinParametrixRemainder C N τ x z).comp (spinIterRemainder C N l s z y)) := hc_le _
      _ ≤ c_op * (spinKernelHSNorm P (spinParametrixRemainder C N τ x z) *
            spinKernelHSNorm P (spinIterRemainder C N l s z y)) :=
          mul_le_mul_of_nonneg_left (spinKernelHSNorm_comp_le P _ _) hc_nn
      _ ≤ c_op * ((BR * T ^ 2) * (C₀ * T ^ 2 * (D * T) ^ l / (l.factorial : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (spinKernelHSNorm_nonneg P _)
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
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun l ↦ ?_)
      (summable_mul_pow_div_factorial_spin
        (V * (c_op * (BR * T ^ 2 * (C₀ * T ^ 2)))) (D * T))
    calc ∫ z, ‖F l z‖ ∂riemannianVolume 𝓘(ℝ, E) M
        ≤ ∫ _ : M, ((c_op * (BR * T ^ 2 * (C₀ * T ^ 2))) * (D * T) ^ l / (l.factorial : ℝ))
            ∂riemannianVolume 𝓘(ℝ, E) M :=
          integral_mono (hF_int l).norm (integrable_const _) (hF_norm_le l)
      _ = V * ((c_op * (BR * T ^ 2 * (C₀ * T ^ 2))) * (D * T) ^ l / (l.factorial : ℝ)) := by
          rw [integral_const, smul_eq_mul]
      _ = (V * (c_op * (BR * T ^ 2 * (C₀ * T ^ 2)))) * (D * T) ^ l / (l.factorial : ℝ) := by
          ring
  have htsum := (hasSum_integral_of_summable_integral_norm hF_int hsum_int).tsum_eq
  rw [spinSpatialKernelComp_def]
  simp_rw [hpt_eq, ← htsum]
  congr 1; funext l
  rw [spinSpatialKernelComp_def, integral_smul]

/-- **Exact Volterra resolvent equation**:
`spinNeumannKernel C N + spinKernelConv (spinParametrixRemainder C N) (spinNeumannKernel C N)`
equals `-spinParametrixRemainder C N` pointwise for all `t ∈ (0, T]` and `x, y : M`. -/
theorem spinNeumannKernel_add_spinKernelConv
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {T : ℝ} (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    spinNeumannKernel C N t x y +
        spinKernelConv (spinParametrixRemainder C N) (spinNeumannKernel C N) t x y =
      -spinParametrixRemainder C N t x y := by
  let _ : FiniteDimensional ℝ (SpinKernelFiber P x y) := spinKernelFiber_finiteReal P x y
  let _ : CompleteSpace (SpinKernelFiber P x y) := spinKernelFiber_complete P x y
  have hR := isRegularSpinKernelFamily_spinParametrixRemainder C hN hm hT
  obtain ⟨C₀, D, hC₀_nn, hD_ge, hHS⟩ :=
    exists_factorial_bound_hsNorm_spinIterRemainder C hN hm hT
  obtain ⟨BR, hBR_nn, hBR⟩ := hR.exists_bound_hsNorm C
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_spinKernelHSNorm C x y
  let V : ℝ := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hD_pos : 0 < D := by linarith
  let G : ℕ → ℝ → SpinKernelFiber P x y := fun l s ↦
    ((-1 : ℝ) ^ (l + 1)) •
      spinSpatialKernelComp (spinParametrixRemainder C N (t - s))
        (spinIterRemainder C N l s) x y
  have hG_int : ∀ l : ℕ, IntegrableOn (G l) (Set.Ioo (0 : ℝ) t) volume := fun l ↦
    (integrableOn_spinSpatialKernelComp_regular C hT hR
      (isRegularSpinKernelFamily_spinIterRemainder C hN hm hT l) ht
      (a := 0) (b := t) le_rfl le_rfl x y).smul ((-1 : ℝ) ^ (l + 1))
  have hG_norm : ∀ l : ℕ, ∀ s ∈ Set.Ioo (0 : ℝ) t,
      ‖G l s‖ ≤
        (c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2)))) * (D * T) ^ l / (l.factorial : ℝ) :=
    fun l s hs ↦ by
      have hs_pos : 0 < s := hs.1
      have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
      dsimp only [G]
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc ‖spinSpatialKernelComp (spinParametrixRemainder C N (t - s))
              (spinIterRemainder C N l s) x y‖
          ≤ c_op * spinKernelHSNorm P _ := hc_le _
        _ ≤ c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2 * (D * T) ^ l / (l.factorial : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ hc_nn
            exact spinKernelHSNorm_spatialKernelComp_le C hR
              (isRegularSpinKernelFamily_spinIterRemainder C hN hm hT l) hts hsT
              (by positivity) (by positivity)
              (fun a b ↦ (hBR (t - s) hts a b).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hBR_nn))
              (fun a b ↦ (hHS l s hsT a b).trans (div_le_div_of_nonneg_right
                (mul_le_mul
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hC₀_nn)
                  (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsT.2 hD_pos.le) l)
                  (by positivity) (by positivity))
                (by positivity))) x y
        _ = (c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2)))) *
              (D * T) ^ l / (l.factorial : ℝ) := by ring
  have hsum_G : Summable (fun l : ℕ ↦ ∫ s in Set.Ioo (0 : ℝ) t, ‖G l s‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun l ↦ ?_)
      (summable_mul_pow_div_factorial_spin (T * (c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2)))))
        (D * T))
    let cM : ℝ := (c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2)))) * (D * T) ^ l / (l.factorial : ℝ)
    have hcM_nn : 0 ≤ cM := by dsimp only [cM]; positivity
    calc ∫ s in Set.Ioo (0 : ℝ) t, ‖G l s‖
        ≤ ∫ _ in Set.Ioo (0 : ℝ) t, cM :=
          integral_mono_ae (hG_int l).norm (integrableOn_const (by simp [Real.volume_Ioo]))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hG_norm l s hs)
      _ = t * cM := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.1.le, sub_zero]
      _ ≤ T * cM := mul_le_mul_of_nonneg_right ht.2 hcM_nn
      _ = (T * (c_op * (V * (BR * T ^ 2 * (C₀ * T ^ 2))))) *
            (D * T) ^ l / (l.factorial : ℝ) := by
          dsimp only [cM]; ring
  have hconv_eq : spinKernelConv (spinParametrixRemainder C N) (spinNeumannKernel C N) t x y =
      ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • spinIterRemainder C N (l + 1) t x y := by
    rw [spinKernelConv_def]
    have hcongr : (∫ s in Set.Ioo (0 : ℝ) t,
          spinSpatialKernelComp (spinParametrixRemainder C N (t - s))
            (spinNeumannKernel C N s) x y) =
        ∫ s in Set.Ioo (0 : ℝ) t, ∑' l : ℕ, G l s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
      exact spinSpatialKernelComp_spinParametrixRemainder_spinNeumannKernel C hN hm hT hts hsT x y
    rw [hcongr, ← (hasSum_integral_of_summable_integral_norm hG_int hsum_G).tsum_eq]
    congr 1; funext l
    rw [spinIterRemainder_succ, spinKernelConv_def]
    exact integral_smul _ _
  have hsum := summable_spinIterRemainder C hN hm hT ht x y
  have hQ_split : spinNeumannKernel C N t x y =
      -spinParametrixRemainder C N t x y -
        ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1)) • spinIterRemainder C N (l + 1) t x y := by
    rw [spinNeumannKernel_def, hsum.tsum_eq_zero_add]
    have h0 : ((-1 : ℝ) ^ (0 + 1)) • spinIterRemainder C N 0 t x y =
        -spinParametrixRemainder C N t x y := by
      simp [spinIterRemainder_zero]
    have htail : (fun l : ℕ ↦ ((-1 : ℝ) ^ (l + 1 + 1)) •
          spinIterRemainder C N (l + 1) t x y) =
        fun l : ℕ ↦ -(((-1 : ℝ) ^ (l + 1)) • spinIterRemainder C N (l + 1) t x y) :=
      funext fun l ↦ by rw [pow_succ, mul_neg, mul_one, neg_smul]
    rw [h0, htail, tsum_neg, sub_eq_add_neg]
  rw [hQ_split, hconv_eq, sub_add_cancel]

end SpinNeumannTheory

end IndexTheory

end
