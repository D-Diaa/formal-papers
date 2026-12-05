/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Smooth Cutoffs, Exponential Interpolation, and Twisted Difference Operators on `𝓢(ℝ, ℂ)`

This module develops one-dimensional Schwartz-space machinery on `ℝ` for solving and splitting
twisted shift-difference equations `(I - ζ · τ_T) g = f` (`T > 0`, `ζ ∈ Circle`) with uniform
seminorm control in `ζ` and compatible exponential-weight lifts:

1. **Smooth cutoffs and global derivative bounds**: `cutoffPos`, `cutoffNeg`, and `cutoffDiff T`
   built from `Real.smoothTransition`, with compact support for `cutoffDiff T`, global bounds on all
   iterated derivatives of exponentially weighted cutoffs, and `Function.HasTemperateGrowth`.
2. **Translations and decay-weighted cutoff-translate seminorm bounds**: `translateSchwartz` on
   `𝓢(ℝ, ℂ)` together with sharp `(1 + n * T)^2`-weighted seminorm estimates for same-sign
   exponentially weighted cutoffs applied to translates.
3. **Exponential-weight convexity interpolation**: `schwartzExpInterp`, recovering an intermediate
   exponentially weighted Schwartz function `e^{β u} f(u)` (`a ≤ β ≤ b`) continuously from its
   endpoint weights `e^{a u} f` and `e^{b u} f`.
4. **Twisted difference operator, left inverse, projector, periodization, and weighted lifts**:
   `twistedDiffOp`, `twistedLeftInv`, `twistedProjOp`, and `twistedPeriodize`, satisfying the exact
   splitting identities `L ∘ D = I`, `D ∘ L + P = I`, `P ∘ D = 0`, and `P ∘ P = P`, together with
   exponentially weighted lifts `weightedTwistedProjOp`, `weightedTwistedLeftInv`, and
   `weightedTwistedDiffOp` obeying uniform-in-`ζ` Schwartz seminorm bounds.

## Main declarations

- Cutoffs & temperate growth: `ModulatedBruhat.cutoffPos`, `cutoffNeg`, `cutoffDiff`,
  `cutoffPos_add_cutoffNeg`, `tsupport_cutoffDiff_subset`, `hasCompactSupport_cutoffDiff`,
  `exists_bound_iteratedFDeriv_exp_mul_cutoffPos`, `exists_bound_iteratedFDeriv_exp_mul_cutoffNeg`,
  `hasTemperateGrowth_exp_mul_cutoffPos`, `hasTemperateGrowth_exp_mul_cutoffNeg`,
  `hasTemperateGrowth_cutoffPos`, `hasTemperateGrowth_cutoffNeg`,
  `hasTemperateGrowth_exp_mul_cutoffDiff`, `hasTemperateGrowth_cutoffDiff`.
- Translations & interpolation: `ModulatedBruhat.translateSchwartz`,
  `seminorm_translateSchwartz_le`, `exists_seminorm_exp_cutoffPos_translate_le`,
  `exists_seminorm_exp_cutoffNeg_translate_le`, `exists_seminorm_exp_cutoffDiff_translate_le`,
  `schwartzExpInterp`, `schwartzExpInterp_apply_eq`, `exists_seminorm_schwartzExpInterp_le`.
- Twisted splitting operators & weighted lifts: `ModulatedBruhat.twistedDiffOp`,
  `exists_seminorm_twistedDiffOp_le`, `twistedLeftInv`, `exists_seminorm_twistedLeftInv_le`,
  `twistedProjOp`, `exists_seminorm_twistedProjOp_le`, `summable_twistedPeriodize`,
  `twistedPeriodize`, `twistedProjOp_apply_eq_cutoffDiff_mul_periodize`,
  `twistedPeriodize_twistedDiffOp`, `twistedLeftInv_comp_twistedDiffOp`,
  `twistedDiffOp_comp_twistedLeftInv_add_proj`, `twistedProjOp_comp_twistedDiffOp`,
  `twistedProjOp_idempotent`, `weightedTwistedProjOp`, `weightedTwistedProjOp_apply_eq`,
  `exists_seminorm_weightedTwistedProjOp_le`, `weightedTwistedLeftInv`,
  `weightedTwistedLeftInv_apply_eq`, `exists_seminorm_weightedTwistedLeftInv_le`,
  `weightedTwistedDiffOp`, `weightedTwistedDiffOp_apply_eq`,
  `exists_seminorm_weightedTwistedDiffOp_le`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ContDiff SchwartzMap

namespace ModulatedBruhat

/-! ### Smooth cutoffs and global derivative bounds -/

section Cutoffs

/-- Smooth cutoff equal to `0` on `(-∞, 0]` and `1` on `[1, ∞)`. -/
def cutoffPos (u : ℝ) : ℝ := Real.smoothTransition u

/-- Smooth cutoff equal to `1` on `(-∞, 0]` and `0` on `[1, ∞)`. -/
def cutoffNeg (u : ℝ) : ℝ := 1 - Real.smoothTransition u

/-- Compactly supported smooth bump `u ↦ smoothTransition (u + T) - smoothTransition u`. -/
def cutoffDiff (T u : ℝ) : ℝ := Real.smoothTransition (u + T) - Real.smoothTransition u

/-- Definitional unfolding of `cutoffPos`. -/
theorem cutoffPos_def (u : ℝ) : cutoffPos u = Real.smoothTransition u := by rfl

/-- Definitional unfolding of `cutoffNeg`. -/
theorem cutoffNeg_def (u : ℝ) : cutoffNeg u = 1 - Real.smoothTransition u := by rfl

/-- Definitional unfolding of `cutoffDiff`. -/
theorem cutoffDiff_def (T u : ℝ) :
    cutoffDiff T u = Real.smoothTransition (u + T) - Real.smoothTransition u := by rfl

/-- The positive and negative smooth cutoffs form a partition of unity on `ℝ`. -/
@[simp] theorem cutoffPos_add_cutoffNeg (u : ℝ) : cutoffPos u + cutoffNeg u = 1 := by
  simp [cutoffPos, cutoffNeg]

/-- `cutoffPos` vanishes on `(-∞, 0]`. -/
theorem cutoffPos_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : cutoffPos u = 0 :=
  Real.smoothTransition.zero_of_nonpos hu

/-- `cutoffPos` equals `1` on `[1, ∞)`. -/
theorem cutoffPos_eq_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : cutoffPos u = 1 :=
  Real.smoothTransition.one_of_one_le hu

/-- `cutoffNeg` equals `1` on `(-∞, 0]`. -/
theorem cutoffNeg_eq_one_of_nonpos {u : ℝ} (hu : u ≤ 0) : cutoffNeg u = 1 := by
  simp [cutoffNeg, Real.smoothTransition.zero_of_nonpos hu]

/-- `cutoffNeg` vanishes on `[1, ∞)`. -/
theorem cutoffNeg_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : cutoffNeg u = 0 := by
  simp [cutoffNeg, Real.smoothTransition.one_of_one_le hu]

/-- For `T > 0`, `cutoffDiff T` vanishes on `(-∞, -T]`. -/
theorem cutoffDiff_eq_zero_of_le_neg {T u : ℝ} (hT : 0 < T) (hu : u ≤ -T) :
    cutoffDiff T u = 0 := by
  rw [cutoffDiff, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

/-- For `T > 0`, `cutoffDiff T` vanishes on `[1, ∞)`. -/
theorem cutoffDiff_eq_zero_of_one_le {T u : ℝ} (hT : 0 < T) (hu : 1 ≤ u) :
    cutoffDiff T u = 0 := by
  rw [cutoffDiff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le hu, sub_self]

/-- For `T > 0`, the topological support of `cutoffDiff T` lies inside `[-T, 1]`. -/
theorem tsupport_cutoffDiff_subset {T : ℝ} (hT : 0 < T) :
    tsupport (cutoffDiff T) ⊆ Set.Icc (-T) 1 := by
  refine closure_minimal (fun u hu ↦ ?_) isClosed_Icc
  by_contra hmem
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
  rcases hmem with hlt | hgt
  · exact hu (cutoffDiff_eq_zero_of_le_neg hT hlt.le)
  · exact hu (cutoffDiff_eq_zero_of_one_le hT hgt.le)

/-- For `T > 0`, `cutoffDiff T` has compact support. -/
theorem hasCompactSupport_cutoffDiff {T : ℝ} (hT : 0 < T) : HasCompactSupport (cutoffDiff T) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport (cutoffDiff T))
    (tsupport_cutoffDiff_subset hT)

private lemma contDiff_cutoffPos : ContDiff ℝ ∞ cutoffPos := Real.smoothTransition.contDiff

private lemma contDiff_cutoffNeg : ContDiff ℝ ∞ cutoffNeg :=
  contDiff_const.sub Real.smoothTransition.contDiff

private lemma contDiff_cutoffDiff (T : ℝ) : ContDiff ℝ ∞ (cutoffDiff T) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

private lemma iteratedFDeriv_zero_apply_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (u : ℝ) : iteratedFDeriv ℝ m (fun _ : ℝ ↦ (0 : F)) u = 0 := by
  cases m <;> simp

private lemma norm_iteratedFDeriv_exp_const_mul (β : ℝ) (m : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ m (fun x ↦ Real.exp (β * x)) u‖ = |β| ^ m * Real.exp (β * u) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul,
    Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

private lemma exists_bound_iteratedFDeriv_of_outside_Icc {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (m : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hL : ∀ u < 0, ‖iteratedFDeriv ℝ m g u‖ ≤ M)
    (hR : ∀ u, 1 < u → ‖iteratedFDeriv ℝ m g u‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖iteratedFDeriv ℝ m g u‖ ≤ C := by
  have hcont : Continuous (fun u ↦ ‖iteratedFDeriv ℝ m g u‖) :=
    (hg.continuous_iteratedFDeriv (mod_cast le_top)).norm
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max (max C₀ 0) M, le_trans hM (le_max_right _ _), fun u ↦ ?_⟩
  rcases lt_or_ge u 0 with hu0 | hu0
  · exact (hL u hu0).trans (le_max_right _ _)
  · rcases le_or_gt u 1 with hu1 | hu1
    · have hle := hC₀ u ⟨hu0, hu1⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
      exact hle.trans ((le_max_left C₀ 0).trans (le_max_left _ _))
    · exact (hR u hu1).trans (le_max_right _ _)

/-- For `β ≤ 0`, every iterated derivative of `x ↦ exp (β * x) * cutoffPos x` is globally
bounded on `ℝ`. -/
theorem exists_bound_iteratedFDeriv_exp_mul_cutoffPos {β : ℝ} (hβ : β ≤ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖iteratedFDeriv ℝ m (fun x ↦ Real.exp (β * x) * cutoffPos x) u‖ ≤ C := by
  have hcd : ContDiff ℝ ∞ (fun x ↦ Real.exp (β * x) * cutoffPos x) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul contDiff_cutoffPos
  refine exists_bound_iteratedFDeriv_of_outside_Icc hcd
    m (pow_nonneg (abs_nonneg β) m) (fun u hu0 ↦ ?_) (fun u hu1 ↦ ?_)
  · have hev : (fun x ↦ Real.exp (β * x) * cutoffPos x) =ᶠ[𝓝 u] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu0) fun x hx ↦ by
        simp [cutoffPos_eq_zero_of_nonpos hx.le]
    rw [hev.iteratedFDeriv ℝ m |>.eq_of_nhds, iteratedFDeriv_zero_apply_eq, norm_zero]
    positivity
  · have hev : (fun x ↦ Real.exp (β * x) * cutoffPos x) =ᶠ[𝓝 u] (fun x ↦ Real.exp (β * x)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun x hx ↦ by
        simp [cutoffPos_eq_one_of_one_le hx.le]
    rw [hev.iteratedFDeriv ℝ m |>.eq_of_nhds, norm_iteratedFDeriv_exp_const_mul]
    have hexp : Real.exp (β * u) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hβ (by linarith))
    nlinarith [pow_nonneg (abs_nonneg β) m]

/-- For `0 ≤ β`, every iterated derivative of `x ↦ exp (β * x) * cutoffNeg x` is globally
bounded on `ℝ`. -/
theorem exists_bound_iteratedFDeriv_exp_mul_cutoffNeg {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖iteratedFDeriv ℝ m (fun x ↦ Real.exp (β * x) * cutoffNeg x) u‖ ≤ C := by
  have hcd : ContDiff ℝ ∞ (fun x ↦ Real.exp (β * x) * cutoffNeg x) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul contDiff_cutoffNeg
  refine exists_bound_iteratedFDeriv_of_outside_Icc hcd
    m (pow_nonneg (abs_nonneg β) m) (fun u hu0 ↦ ?_) (fun u hu1 ↦ ?_)
  · have hev : (fun x ↦ Real.exp (β * x) * cutoffNeg x) =ᶠ[𝓝 u] (fun x ↦ Real.exp (β * x)) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu0) fun x hx ↦ by
        simp [cutoffNeg_eq_one_of_nonpos hx.le]
    rw [hev.iteratedFDeriv ℝ m |>.eq_of_nhds, norm_iteratedFDeriv_exp_const_mul]
    have hexp : Real.exp (β * u) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hβ hu0.le)
    nlinarith [pow_nonneg (abs_nonneg β) m]
  · have hev : (fun x ↦ Real.exp (β * x) * cutoffNeg x) =ᶠ[𝓝 u] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun x hx ↦ by
        simp [cutoffNeg_eq_zero_of_one_le hx.le]
    rw [hev.iteratedFDeriv ℝ m |>.eq_of_nhds, iteratedFDeriv_zero_apply_eq, norm_zero]
    positivity

/-- For `β ≤ 0`, `x ↦ exp (β * x) * cutoffPos x` has temperate growth. -/
theorem hasTemperateGrowth_exp_mul_cutoffPos {β : ℝ} (hβ : β ≤ 0) :
    Function.HasTemperateGrowth (fun x ↦ Real.exp (β * x) * cutoffPos x) :=
  ⟨(Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul contDiff_cutoffPos, fun m ↦ by
    obtain ⟨C, _, hC⟩ := exists_bound_iteratedFDeriv_exp_mul_cutoffPos hβ m
    exact ⟨0, C, fun x ↦ by simpa using hC x⟩⟩

/-- For `0 ≤ β`, `x ↦ exp (β * x) * cutoffNeg x` has temperate growth. -/
theorem hasTemperateGrowth_exp_mul_cutoffNeg {β : ℝ} (hβ : 0 ≤ β) :
    Function.HasTemperateGrowth (fun x ↦ Real.exp (β * x) * cutoffNeg x) :=
  ⟨(Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul contDiff_cutoffNeg, fun m ↦ by
    obtain ⟨C, _, hC⟩ := exists_bound_iteratedFDeriv_exp_mul_cutoffNeg hβ m
    exact ⟨0, C, fun x ↦ by simpa using hC x⟩⟩

/-- `cutoffPos` has temperate growth. -/
theorem hasTemperateGrowth_cutoffPos : Function.HasTemperateGrowth cutoffPos := by
  simpa using hasTemperateGrowth_exp_mul_cutoffPos (le_refl (0 : ℝ))

/-- `cutoffNeg` has temperate growth. -/
theorem hasTemperateGrowth_cutoffNeg : Function.HasTemperateGrowth cutoffNeg := by
  simpa using hasTemperateGrowth_exp_mul_cutoffNeg (le_refl (0 : ℝ))

/-- For any `β : ℝ` and `T > 0`, `x ↦ exp (β * x) * cutoffDiff T x` has temperate growth. -/
theorem hasTemperateGrowth_exp_mul_cutoffDiff (β : ℝ) {T : ℝ} (hT : 0 < T) :
    Function.HasTemperateGrowth (fun x ↦ Real.exp (β * x) * cutoffDiff T x) :=
  ((hasCompactSupport_cutoffDiff hT).mul_left).hasTemperateGrowth
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul (contDiff_cutoffDiff T))

/-- For `T > 0`, `cutoffDiff T` has temperate growth. -/
theorem hasTemperateGrowth_cutoffDiff {T : ℝ} (hT : 0 < T) :
    Function.HasTemperateGrowth (cutoffDiff T) :=
  (hasCompactSupport_cutoffDiff hT).hasTemperateGrowth (contDiff_cutoffDiff T)

private lemma exists_bound_iteratedFDeriv_exp_mul_cutoffDiff (β : ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖iteratedFDeriv ℝ m (fun x ↦ Real.exp (β * x) * cutoffDiff T x) u‖ ≤ C := by
  set g : ℝ → ℝ := fun x ↦ Real.exp (β * x) * cutoffDiff T x
  have hg : ContDiff ℝ ∞ g :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul (contDiff_cutoffDiff T)
  have hcs : HasCompactSupport (fun u ↦ ‖iteratedFDeriv ℝ m g u‖) :=
    (((hasCompactSupport_cutoffDiff hT).mul_left).iteratedFDeriv m).norm
  obtain ⟨u₀, hu₀⟩ :=
    (hg.continuous_iteratedFDeriv (mod_cast le_top)).norm.exists_forall_ge_of_hasCompactSupport hcs
  exact ⟨‖iteratedFDeriv ℝ m g u₀‖, norm_nonneg _, hu₀⟩

end Cutoffs

/-! ### Translation on `𝓢(ℝ, ℂ)` and cutoff-translate seminorm bounds -/

section Translation

/-- Translation `f ↦ (u ↦ f (u + a))` as a continuous `ℂ`-linear map on `𝓢(ℝ, ℂ)`. -/
def translateSchwartz (a : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ (-a)

/-- Definitional unfolding of `translateSchwartz`. -/
theorem translateSchwartz_def (a : ℝ) :
    translateSchwartz a = SchwartzMap.compSubConstCLM ℂ (-a) := by rfl

/-- Pointwise evaluation of `translateSchwartz`. -/
@[simp] theorem translateSchwartz_apply (a : ℝ) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    translateSchwartz a f u = f (u + a) := by simp [translateSchwartz, sub_neg_eq_add]

/-- Translating by `0` is the identity operator on `𝓢(ℝ, ℂ)`. -/
@[simp]
theorem translateSchwartz_zero : translateSchwartz 0 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f u; simp

/-- Translations form an additive action on `𝓢(ℝ, ℂ)`. -/
theorem translateSchwartz_add (a b : ℝ) :
    translateSchwartz (a + b) = (translateSchwartz a).comp (translateSchwartz b) := by
  ext f u; simp [add_assoc]

private lemma iteratedFDeriv_translateSchwartz (a : ℝ) (f : 𝓢(ℝ, ℂ)) (m : ℕ) (u : ℝ) :
    iteratedFDeriv ℝ m (translateSchwartz a f) u = iteratedFDeriv ℝ m f (u + a) := by
  rw [show (translateSchwartz a f : ℝ → ℂ) = fun x ↦ f (x + a) from
    funext (translateSchwartz_apply a f)]
  exact iteratedFDeriv_comp_add_right m a u

/-- Binomial seminorm bound for translation on `𝓢(ℝ, ℂ)`. -/
theorem seminorm_translateSchwartz_le (a : ℝ) (k m : ℕ) (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k m (translateSchwartz a f) ≤
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * |a| ^ (k - j) * SchwartzMap.seminorm ℂ j m f := by
  refine SchwartzMap.seminorm_le_bound ℂ k m (translateSchwartz a f)
    (Finset.sum_nonneg fun j _ ↦ by positivity) fun u ↦ ?_
  rw [iteratedFDeriv_translateSchwartz, Real.norm_eq_abs]
  have habs : |u| ≤ |u + a| + |a| := by
    calc |u| = |(u + a) - a| := by ring_nf
      _ ≤ |u + a| + |a| := abs_sub _ _
  calc |u| ^ k * ‖iteratedFDeriv ℝ m f (u + a)‖
      ≤ (|u + a| + |a|) ^ k * ‖iteratedFDeriv ℝ m f (u + a)‖ := by gcongr
    _ = ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * |a| ^ (k - j) * (|u + a| ^ j * ‖iteratedFDeriv ℝ m f (u + a)‖) := by
        rw [add_pow, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * |a| ^ (k - j) * SchwartzMap.seminorm ℂ j m f :=
        Finset.sum_le_sum fun j _ ↦ by
          gcongr; simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℂ j m f (u + a)

private lemma weight_mul_seminorm_smulLeftCLM_translate_le {g : ℝ → ℝ}
    (hg : Function.HasTemperateGrowth g) {B : ℕ → ℝ} (hB0 : ∀ i, 0 ≤ B i)
    (hB : ∀ i u, ‖iteratedFDeriv ℝ i g u‖ ≤ B i) {a w K : ℝ} (hw : 0 < w) (hK : 0 ≤ K)
    (k m : ℕ) (f : 𝓢(ℝ, ℂ)) {S : ℕ → ℝ} (hS0 : ∀ i, 0 ≤ S i)
    (hpt : ∀ u : ℝ, (g =ᶠ[𝓝 u] (fun _ ↦ (0 : ℝ))) ∨
      ∀ i ∈ Finset.range (m + 1),
        w * |u| ^ k * ‖iteratedFDeriv ℝ (m - i) f (u + a)‖ ≤ K * S i) :
    w * SchwartzMap.seminorm ℂ k m (SchwartzMap.smulLeftCLM ℂ g (translateSchwartz a f)) ≤
      (K * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i) *
        ∑ i ∈ Finset.range (m + 1), S i := by
  set C : ℝ := K * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i
  have hC0 : 0 ≤ C := mul_nonneg hK
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 i))
  have hSsum0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), S i := Finset.sum_nonneg fun i _ ↦ hS0 i
  rw [mul_comm w, ← le_div_iff₀ hw]
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (div_nonneg (mul_nonneg hC0 hSsum0) hw.le)
    fun u ↦ ?_
  rw [le_div_iff₀ hw, mul_comm _ w]
  rcases hpt u with hzero | hbound
  · have hev : (SchwartzMap.smulLeftCLM ℂ g (translateSchwartz a f) : ℝ → ℂ) =ᶠ[𝓝 u]
        (fun _ ↦ (0 : ℂ)) := by
      filter_upwards [hzero] with x hx
      rw [SchwartzMap.smulLeftCLM_apply_apply hg, hx, zero_smul]
    rw [hev.iteratedFDeriv ℝ m |>.eq_of_nhds, iteratedFDeriv_zero_apply_eq, norm_zero, mul_zero,
      mul_zero]
    exact mul_nonneg hC0 hSsum0
  · have hfun : (SchwartzMap.smulLeftCLM ℂ g (translateSchwartz a f) : ℝ → ℂ) =
        fun x ↦ g x • translateSchwartz a f x :=
      funext (SchwartzMap.smulLeftCLM_apply_apply hg (translateSchwartz a f))
    have hle : ‖iteratedFDeriv ℝ m (SchwartzMap.smulLeftCLM ℂ g (translateSchwartz a f)) u‖ ≤
        ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * B i * ‖iteratedFDeriv ℝ (m - i) f (u + a)‖ := by
      rw [hfun]
      refine (norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℝ) (N := ∞)
        hg.1 ((translateSchwartz a f).smooth ⊤) u (mod_cast le_top) (n := m)).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [iteratedFDeriv_translateSchwartz]
      have hBi := hB i u
      gcongr
    calc w * (‖u‖ ^ k *
            ‖iteratedFDeriv ℝ m (SchwartzMap.smulLeftCLM ℂ g (translateSchwartz a f)) u‖)
        ≤ w * (|u| ^ k * ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * B i * ‖iteratedFDeriv ℝ (m - i) f (u + a)‖) := by
          rw [Real.norm_eq_abs]; gcongr
      _ = ∑ i ∈ Finset.range (m + 1),
            ((m.choose i : ℝ) * B i) * (w * |u| ^ k * ‖iteratedFDeriv ℝ (m - i) f (u + a)‖) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range (m + 1), (K * ((m.choose i : ℝ) * B i)) * S i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hc : 0 ≤ (m.choose i : ℝ) * B i := mul_nonneg (Nat.cast_nonneg _) (hB0 i)
          calc ((m.choose i : ℝ) * B i) * (w * |u| ^ k * ‖iteratedFDeriv ℝ (m - i) f (u + a)‖)
              ≤ ((m.choose i : ℝ) * B i) * (K * S i) := mul_le_mul_of_nonneg_left (hbound i hi) hc
            _ = (K * ((m.choose i : ℝ) * B i)) * S i := by ring
      _ ≤ C * ∑ i ∈ Finset.range (m + 1), S i := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hsingle := Finset.single_le_sum (f := fun r ↦ (m.choose r : ℝ) * B r)
            (fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 r)) hi
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsingle hK) (hS0 i)

/-- Sharp decay-in-`n` seminorm bound for `x ↦ exp (β * x) * cutoffPos x` (`β ≤ 0`) multiplying
a rightward translate `f (· + n * T)` (`T > 0`). -/
theorem exists_seminorm_exp_cutoffPos_translate_le {β : ℝ} (hβ : β ≤ 0) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 0 < T → ∀ (n : ℕ) (f : 𝓢(ℝ, ℂ)),
      (1 + (n : ℝ) * T) ^ 2 *
        SchwartzMap.seminorm ℂ k m
          (SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (β * x) * cutoffPos x)
            (translateSchwartz ((n : ℝ) * T) f)) ≤
      C * ∑ i ∈ Finset.range (m + 1),
        (SchwartzMap.seminorm ℂ k (m - i) f + SchwartzMap.seminorm ℂ (k + 2) (m - i) f) := by
  choose B hB0 hB using exists_bound_iteratedFDeriv_exp_mul_cutoffPos hβ
  refine ⟨2 * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i,
    mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 i)),
    fun {T} hT n f ↦ weight_mul_seminorm_smulLeftCLM_translate_le
      (hasTemperateGrowth_exp_mul_cutoffPos hβ) hB0 hB (by positivity) zero_le_two k m f
      (fun i ↦ add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) fun u ↦ ?_⟩
  rcases lt_or_ge u 0 with hu0 | hu0
  · exact Or.inl <| Filter.eventually_of_mem (Iio_mem_nhds hu0) fun x hx ↦ by
      simp [cutoffPos_eq_zero_of_nonpos hx.le]
  · refine Or.inr fun i _ ↦ ?_
    set y : ℝ := u + (n : ℝ) * T
    have hyn : 0 ≤ (n : ℝ) * T := by positivity
    have hy0 : 0 ≤ y := add_nonneg hu0 hyn
    have hu_le : |u| ≤ |y| := by rw [abs_of_nonneg hu0, abs_of_nonneg hy0]; linarith
    have hw_le : (1 + (n : ℝ) * T) ^ 2 ≤ 2 * (1 + |y| ^ 2) := by
      have hnt : (n : ℝ) * T ≤ |y| := by rw [abs_of_nonneg hy0]; linarith
      have hsq : (1 + (n : ℝ) * T) ^ 2 ≤ (1 + |y|) ^ 2 := by gcongr
      nlinarith [sq_nonneg (1 - |y|)]
    have h1 : |y| ^ k * ‖iteratedFDeriv ℝ (m - i) f y‖ ≤ SchwartzMap.seminorm ℂ k (m - i) f := by
      simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℂ k (m - i) f y
    have h2 : |y| ^ (k + 2) * ‖iteratedFDeriv ℝ (m - i) f y‖ ≤
        SchwartzMap.seminorm ℂ (k + 2) (m - i) f := by
      simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℂ (k + 2) (m - i) f y
    calc (1 + (n : ℝ) * T) ^ 2 * |u| ^ k * ‖iteratedFDeriv ℝ (m - i) f y‖
        ≤ 2 * (1 + |y| ^ 2) * |y| ^ k * ‖iteratedFDeriv ℝ (m - i) f y‖ := by gcongr
      _ = 2 * (|y| ^ k * ‖iteratedFDeriv ℝ (m - i) f y‖ +
            |y| ^ (k + 2) * ‖iteratedFDeriv ℝ (m - i) f y‖) := by rw [pow_add]; ring
      _ ≤ 2 * (SchwartzMap.seminorm ℂ k (m - i) f + SchwartzMap.seminorm ℂ (k + 2) (m - i) f) := by
          gcongr

/-- Sharp decay-in-`n` seminorm bound for `x ↦ exp (β * x) * cutoffNeg x` (`0 ≤ β`) multiplying
a leftward translate `f (· - n * T)` (`T > 0`). -/
theorem exists_seminorm_exp_cutoffNeg_translate_le {β : ℝ} (hβ : 0 ≤ β) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 0 < T → ∀ (n : ℕ) (f : 𝓢(ℝ, ℂ)),
      (1 + (n : ℝ) * T) ^ 2 *
        SchwartzMap.seminorm ℂ k m
          (SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (β * x) * cutoffNeg x)
            (translateSchwartz (-((n : ℝ) * T)) f)) ≤
      C * ∑ j ∈ Finset.range (k + 3), ∑ i ∈ Finset.range (m + 1),
        SchwartzMap.seminorm ℂ j (m - i) f := by
  choose B hB0 hB using exists_bound_iteratedFDeriv_exp_mul_cutoffNeg hβ
  refine ⟨4 * (2 : ℝ) ^ (k + 2) * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 i)),
    fun {T} hT n f ↦ ?_⟩
  rw [Finset.sum_comm]
  refine weight_mul_seminorm_smulLeftCLM_translate_le
    (hasTemperateGrowth_exp_mul_cutoffNeg hβ) hB0 hB (by positivity) (by positivity) k m f
    (fun i ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) fun u ↦ ?_
  rcases lt_or_ge 1 u with hu1 | hu1
  · exact Or.inl <| Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun x hx ↦ by
      simp [cutoffNeg_eq_zero_of_one_le hx.le]
  · refine Or.inr fun i _ ↦ ?_
    set y : ℝ := u + -((n : ℝ) * T)
    have hyn : 0 ≤ (n : ℝ) * T := by positivity
    have hu_le : |u| ≤ |y| + 1 := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]; linarith [abs_nonneg y]
      · have hyneg : y ≤ u := by linarith
        rw [abs_of_neg hu0, abs_of_neg (hyneg.trans_lt hu0)]; linarith
    have hnt_le : 1 + (n : ℝ) * T ≤ 2 * (|y| + 1) := by
      have h1 : (n : ℝ) * T = u - y := by ring
      linarith [neg_le_abs y, abs_nonneg y]
    have hpow : (1 + (n : ℝ) * T) ^ 2 * |u| ^ k ≤
        4 * (2 : ℝ) ^ (k + 2) * ∑ j ∈ Finset.range (k + 3), |y| ^ j := by
      have h1 : (1 + (n : ℝ) * T) ^ 2 * |u| ^ k ≤ 4 * (|y| + 1) ^ (k + 2) := by
        calc (1 + (n : ℝ) * T) ^ 2 * |u| ^ k ≤ (2 * (|y| + 1)) ^ 2 * (|y| + 1) ^ k := by gcongr
          _ = 4 * (|y| + 1) ^ (k + 2) := by rw [mul_pow, pow_add]; ring
      refine h1.trans ?_
      rw [add_pow, show (4 : ℝ) * (2 : ℝ) ^ (k + 2) * ∑ j ∈ Finset.range (k + 3), |y| ^ j =
        4 * ∑ j ∈ Finset.range (k + 3), |y| ^ j * (2 : ℝ) ^ (k + 2) by
        rw [← Finset.sum_mul]; ring]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by norm_num)
      simp only [one_pow, mul_one]
      have hch : ((k + 2).choose j : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
        have hnat : (k + 2).choose j ≤ ∑ r ∈ Finset.range (k + 3), (k + 2).choose r :=
          Finset.single_le_sum (f := fun r ↦ (k + 2).choose r) (fun _ _ ↦ Nat.zero_le _) hj
        exact_mod_cast hnat.trans_eq (Nat.sum_range_choose (k + 2))
      exact mul_le_mul_of_nonneg_left hch (pow_nonneg (abs_nonneg y) j)
    calc (1 + (n : ℝ) * T) ^ 2 * |u| ^ k * ‖iteratedFDeriv ℝ (m - i) f y‖
        ≤ (4 * (2 : ℝ) ^ (k + 2) * ∑ j ∈ Finset.range (k + 3), |y| ^ j) *
            ‖iteratedFDeriv ℝ (m - i) f y‖ := by gcongr
      _ = 4 * (2 : ℝ) ^ (k + 2) *
            ∑ j ∈ Finset.range (k + 3), |y| ^ j * ‖iteratedFDeriv ℝ (m - i) f y‖ := by
          rw [mul_assoc, Finset.sum_mul]
      _ ≤ 4 * (2 : ℝ) ^ (k + 2) *
            ∑ j ∈ Finset.range (k + 3), SchwartzMap.seminorm ℂ j (m - i) f := by
          gcongr with j
          simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℂ j (m - i) f y

/-- Sharp decay-in-`n` seminorm bound for `x ↦ exp (β * x) * cutoffDiff T x` multiplying any
integer translate `f (· + n * T)` (`T > 0`). -/
theorem exists_seminorm_exp_cutoffDiff_translate_le (β : ℝ) {T : ℝ} (hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (f : 𝓢(ℝ, ℂ)),
      (1 + |(n : ℝ)| * T) ^ 2 *
        SchwartzMap.seminorm ℂ k m
          (SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (β * x) * cutoffDiff T x)
            (translateSchwartz ((n : ℝ) * T) f)) ≤
      C * ∑ i ∈ Finset.range (m + 1),
        (SchwartzMap.seminorm ℂ 0 (m - i) f + SchwartzMap.seminorm ℂ 2 (m - i) f) := by
  choose B hB0 hB using exists_bound_iteratedFDeriv_exp_mul_cutoffDiff β hT
  set K : ℝ := 2 * (T + 2) ^ 2 * (T + 1) ^ k
  refine ⟨K * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 i)),
    fun n f ↦ weight_mul_seminorm_smulLeftCLM_translate_le
      (hasTemperateGrowth_exp_mul_cutoffDiff β hT) hB0 hB (by positivity) (by positivity) k m f
      (fun i ↦ add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) fun u ↦ ?_⟩
  rcases lt_or_ge u (-T) with huL | huL
  · exact Or.inl <| Filter.eventually_of_mem (Iio_mem_nhds huL) fun x hx ↦ by
      simp [cutoffDiff_eq_zero_of_le_neg hT hx.le]
  · rcases lt_or_ge 1 u with huR | huR
    · exact Or.inl <| Filter.eventually_of_mem (Ioi_mem_nhds huR) fun x hx ↦ by
        simp [cutoffDiff_eq_zero_of_one_le hT hx.le]
    · refine Or.inr fun i _ ↦ ?_
      set y : ℝ := u + (n : ℝ) * T
      have hu_abs : |u| ≤ T + 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have hnt_le : |(n : ℝ)| * T ≤ |y| + (T + 1) := by
        rw [show |(n : ℝ)| * T = |y - u| by
          rw [show y - u = (n : ℝ) * T by ring, abs_mul, abs_of_pos hT]]
        exact (abs_sub y u).trans (by linarith)
      have hw_le : (1 + |(n : ℝ)| * T) ^ 2 * |u| ^ k ≤ K * (1 + |y| ^ 2) := by
        have h1 : 1 + |(n : ℝ)| * T ≤ (T + 2) * (1 + |y|) := by nlinarith [abs_nonneg y]
        have h2 : (1 + |(n : ℝ)| * T) ^ 2 ≤ (T + 2) ^ 2 * (1 + |y|) ^ 2 := by
          calc (1 + |(n : ℝ)| * T) ^ 2 ≤ ((T + 2) * (1 + |y|)) ^ 2 := by gcongr
            _ = (T + 2) ^ 2 * (1 + |y|) ^ 2 := mul_pow _ _ _
        have h3 : (1 + |y|) ^ 2 ≤ 2 * (1 + |y| ^ 2) := by nlinarith [sq_nonneg (1 - |y|)]
        have h4 : |u| ^ k ≤ (T + 1) ^ k := by gcongr
        calc (1 + |(n : ℝ)| * T) ^ 2 * |u| ^ k
            ≤ ((T + 2) ^ 2 * (2 * (1 + |y| ^ 2))) * (T + 1) ^ k := by
              gcongr
              exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ = K * (1 + |y| ^ 2) := by dsimp only [K]; ring
      have h0 : ‖iteratedFDeriv ℝ (m - i) f y‖ ≤ SchwartzMap.seminorm ℂ 0 (m - i) f := by
        simpa using SchwartzMap.le_seminorm ℂ 0 (m - i) f y
      have h2 : |y| ^ 2 * ‖iteratedFDeriv ℝ (m - i) f y‖ ≤
          SchwartzMap.seminorm ℂ 2 (m - i) f := by
        simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℂ 2 (m - i) f y
      calc (1 + |(n : ℝ)| * T) ^ 2 * |u| ^ k * ‖iteratedFDeriv ℝ (m - i) f y‖
          ≤ K * (1 + |y| ^ 2) * ‖iteratedFDeriv ℝ (m - i) f y‖ := by gcongr
        _ = K * (‖iteratedFDeriv ℝ (m - i) f y‖ + |y| ^ 2 * ‖iteratedFDeriv ℝ (m - i) f y‖) := by
            ring
        _ ≤ K * (SchwartzMap.seminorm ℂ 0 (m - i) f + SchwartzMap.seminorm ℂ 2 (m - i) f) := by
            gcongr

end Translation

/-! ### Helper builders for real multipliers and unconditionally convergent series -/

section SeriesHelpers

private def smulLeftRealCLM (g : ℝ → ℝ) (hg : Function.HasTemperateGrowth g) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) where
  toFun := SchwartzMap.smulLeftCLM ℂ g
  map_add' f₁ f₂ := map_add (SchwartzMap.smulLeftCLM ℂ g) f₁ f₂
  map_smul' c f := by
    ext u
    simp only [RingHom.id_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
      Complex.real_smul, smul_eq_mul]
    ring
  cont := (SchwartzMap.smulLeftCLM ℂ g).continuous

private lemma smulLeftRealCLM_apply (g : ℝ → ℝ) (hg : Function.HasTemperateGrowth g)
    (f : 𝓢(ℝ, ℂ)) : smulLeftRealCLM g hg f = SchwartzMap.smulLeftCLM ℂ g f := rfl

private lemma seminorm_le_finset_sup_Iic {k m K M : ℕ} (hk : k ≤ K) (hm : m ≤ M)
    (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k m f ≤
      (Finset.Iic (K, M)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f :=
  Seminorm.le_def.1 (Finset.le_sup (f := fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ p.1 p.2)
    (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨hk, hm⟩))) f

private lemma sum_pair_seminorm_le_sup (k₁ k₂ m : ℕ) (f : 𝓢(ℝ, ℂ)) :
    ∑ i ∈ Finset.range (m + 1),
      (SchwartzMap.seminorm ℂ k₁ (m - i) f + SchwartzMap.seminorm ℂ k₂ (m - i) f) ≤
      2 * ((m : ℝ) + 1) *
        (Finset.Iic (max k₁ k₂, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  have hsum : ∑ i ∈ Finset.range (m + 1),
      (SchwartzMap.seminorm ℂ k₁ (m - i) f + SchwartzMap.seminorm ℂ k₂ (m - i) f) ≤
      ∑ _i ∈ Finset.range (m + 1),
        2 * (Finset.Iic (max k₁ k₂, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f :=
    Finset.sum_le_sum fun i _ ↦ by
      have ha := seminorm_le_finset_sup_Iic (le_max_left k₁ k₂) (Nat.sub_le m i) f
      have hb := seminorm_le_finset_sup_Iic (le_max_right k₁ k₂) (Nat.sub_le m i) f
      linarith
  refine hsum.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma sum_double_seminorm_le_sup (k m : ℕ) (f : 𝓢(ℝ, ℂ)) :
    ∑ j ∈ Finset.range (k + 3), ∑ i ∈ Finset.range (m + 1),
      SchwartzMap.seminorm ℂ j (m - i) f ≤
      ((k : ℝ) + 3) * ((m : ℝ) + 1) *
        (Finset.Iic (k + 2, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  have hsum : ∑ j ∈ Finset.range (k + 3), ∑ i ∈ Finset.range (m + 1),
      SchwartzMap.seminorm ℂ j (m - i) f ≤
      ∑ _j ∈ Finset.range (k + 3), ∑ _i ∈ Finset.range (m + 1),
        (Finset.Iic (k + 2, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f :=
    Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i _ ↦
      seminorm_le_finset_sup_Iic (by rw [Finset.mem_range] at hj; omega) (Nat.sub_le m i) f
  refine hsum.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one]
  ring

private lemma seminorm_translateSchwartz_le_sup (a : ℝ) (k m : ℕ) (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k m (translateSchwartz a f) ≤
      (1 + |a|) ^ k * (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  refine (seminorm_translateSchwartz_le a k m f).trans ?_
  calc ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * |a| ^ (k - j) * SchwartzMap.seminorm ℂ j m f
      ≤ ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * |a| ^ (k - j) *
            (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f :=
        Finset.sum_le_sum fun j hj ↦ by
          gcongr; exact seminorm_le_finset_sup_Iic (by rw [Finset.mem_range] at hj; omega) le_rfl f
    _ = (1 + |a|) ^ k * (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
        rw [← Finset.sum_mul, add_pow]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [one_pow, one_mul]; ring

private lemma summable_inv_one_add_nat_mul_sq {T : ℝ} (hT : 0 < T) :
    Summable fun n : ℕ ↦ ((1 + (n : ℝ) * T) ^ 2)⁻¹ := by
  have hbase : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ :=
    ((Real.summable_nat_pow_inv.2 one_lt_two).comp_injective Nat.succ_injective).congr fun n ↦ by
      simp [Nat.cast_add, Nat.cast_one]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hbase.mul_left ((min 1 T)⁻¹ ^ 2))
  have hmpos : 0 < min 1 T := lt_min zero_lt_one hT
  have hle : min 1 T * ((n : ℝ) + 1) ≤ 1 + (n : ℝ) * T := by
    nlinarith [min_le_left (1 : ℝ) T, min_le_right (1 : ℝ) T, Nat.cast_nonneg (α := ℝ) n]
  calc ((1 + (n : ℝ) * T) ^ 2)⁻¹
      ≤ ((min 1 T * ((n : ℝ) + 1)) ^ 2)⁻¹ := by gcongr
    _ = (min 1 T)⁻¹ ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ := by rw [mul_pow, mul_inv, inv_pow]

private lemma summable_inv_one_add_int_mul_sq {T : ℝ} (hT : 0 < T) :
    Summable fun n : ℤ ↦ ((1 + |(n : ℝ)| * T) ^ 2)⁻¹ := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h := summable_inv_one_add_nat_mul_sq hT
  refine ⟨h.congr fun n ↦ ?_, h.congr fun n ↦ ?_⟩
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private def evalAtCLM (u : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ u).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)

private lemma summable_of_series_bound {ι : Type*} (L : ι → 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))
    (hbound : ∀ k m, ∃ (w : ι → ℝ) (C : ℝ) (s : Finset (ℕ × ℕ)),
      Summable w ∧ (∀ n, 0 ≤ w n) ∧ 0 ≤ C ∧
      ∀ n f, SchwartzMap.seminorm ℂ k m (L n f) ≤
        w n * (C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f))
    (f : 𝓢(ℝ, ℂ)) : Summable fun n ↦ L n f := by
  refine WithSeminorms.summable_of_summable_seminorm (schwartz_withSeminorms ℂ ℝ ℂ) fun p ↦ ?_
  obtain ⟨w, C, s, hw, _, _, hle⟩ := hbound p.1 p.2
  exact Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (fun n ↦ hle n f) (hw.mul_right _)

private lemma seminorm_tsum_le_of_series_bound {ι : Type*} {L : ι → 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)}
    {k m : ℕ} {w : ι → ℝ} {C : ℝ} {s : Finset (ℕ × ℕ)} (hw : Summable w)
    (_hsum : ∀ f : 𝓢(ℝ, ℂ), Summable fun n ↦ L n f)
    (hle : ∀ n f, SchwartzMap.seminorm ℂ k m (L n f) ≤
      w n * (C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f))
    (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k m (∑' n, L n f) ≤
      (∑' n, w n) * C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  have hsq : Summable fun n ↦ SchwartzMap.seminorm ℂ k m (L n f) :=
    Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (fun n ↦ hle n f) (hw.mul_right _)
  have hq : Continuous (SchwartzMap.seminorm ℂ k m : 𝓢(ℝ, ℂ) → ℝ) :=
    (schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, m)
  calc SchwartzMap.seminorm ℂ k m (∑' n, L n f)
      ≤ ∑' n, SchwartzMap.seminorm ℂ k m (L n f) := Seminorm.map_tsum_le hq hsq
    _ ≤ ∑' n, w n * (C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f) :=
        hsq.tsum_le_tsum (fun n ↦ hle n f) (hw.mul_right _)
    _ = (∑' n, w n) * C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
        rw [tsum_mul_right, mul_assoc]

private def seriesCLM {ι : Type*} (L : ι → 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))
    (hbound : ∀ k m, ∃ (w : ι → ℝ) (C : ℝ) (s : Finset (ℕ × ℕ)),
      Summable w ∧ (∀ n, 0 ≤ w n) ∧ 0 ≤ C ∧
      ∀ n f, SchwartzMap.seminorm ℂ k m (L n f) ≤
        w n * (C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f)) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  let φ : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { toFun := fun f ↦ ∑' n, L n f
      map_add' := fun f g ↦ by
        simp_rw [map_add]
        exact (summable_of_series_bound L hbound f).tsum_add
          (summable_of_series_bound L hbound g)
      map_smul' := fun c f ↦ by
        simp_rw [map_smul, RingHom.id_apply]
        exact ((c • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)).map_tsum
          (summable_of_series_bound L hbound f)).symm }
  { toLinearMap := φ
    cont := by
      refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ ℝ ℂ)
        (schwartz_withSeminorms ℂ ℝ ℂ) φ (Seminorm.IsBounded.of_real fun p ↦ ?_)
      obtain ⟨w, C, s, hw, _, _, hle⟩ := hbound p.1 p.2
      exact ⟨s, (∑' n, w n) * C, fun f ↦
        seminorm_tsum_le_of_series_bound hw (summable_of_series_bound L hbound) hle f⟩ }

private lemma seriesCLM_apply_apply {ι : Type*} (L : ι → 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))
    (hbound : ∀ k m, ∃ (w : ι → ℝ) (C : ℝ) (s : Finset (ℕ × ℕ)),
      Summable w ∧ (∀ n, 0 ≤ w n) ∧ 0 ≤ C ∧
      ∀ n f, SchwartzMap.seminorm ℂ k m (L n f) ≤
        w n * (C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f))
    (f : 𝓢(ℝ, ℂ)) (u : ℝ) : seriesCLM L hbound f u = ∑' n, L n f u :=
  (evalAtCLM u).map_tsum (summable_of_series_bound L hbound f)

private lemma exists_posSeries_bound {β : ℝ} (hβ : β ≤ 0) {T : ℝ} (hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℕ → ℂ), (∀ n, ‖c n‖ ≤ 1) → ∀ (n : ℕ) (f : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m
        (c n • smulLeftRealCLM (fun x ↦ Real.exp (β * x) * cutoffPos x)
          (hasTemperateGrowth_exp_mul_cutoffPos hβ) (translateSchwartz ((n : ℝ) * T) f)) ≤
      ((1 + (n : ℝ) * T) ^ 2)⁻¹ *
        (C * (Finset.Iic (k + 2, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f) := by
  obtain ⟨C₀, hC₀, hle⟩ := exists_seminorm_exp_cutoffPos_translate_le hβ k m
  refine ⟨C₀ * (2 * ((m : ℝ) + 1)), by positivity, fun c hc n f ↦ ?_⟩
  rw [map_smul_eq_mul, smulLeftRealCLM_apply]
  have hwpos : 0 < (1 + (n : ℝ) * T) ^ 2 := by positivity
  have h1 := (le_div_iff₀' hwpos).2 (hle hT n f)
  rw [← inv_mul_eq_div] at h1
  have h2 := sum_pair_seminorm_le_sup k (k + 2) m f
  rw [Nat.max_eq_right (Nat.le_add_right k 2)] at h2
  calc ‖c n‖ * SchwartzMap.seminorm ℂ k m _
      ≤ 1 * SchwartzMap.seminorm ℂ k m _ := mul_le_mul_of_nonneg_right (hc n) (apply_nonneg _ _)
    _ = SchwartzMap.seminorm ℂ k m _ := one_mul _
    _ ≤ ((1 + (n : ℝ) * T) ^ 2)⁻¹ * (C₀ * (2 * ((m : ℝ) + 1) * _)) := h1.trans (by gcongr)
    _ = _ := by ring

private lemma exists_negSeries_bound {β : ℝ} (hβ : 0 ≤ β) {T : ℝ} (hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℕ → ℂ), (∀ n, ‖c n‖ ≤ 1) → ∀ (n : ℕ) (f : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m
        (c n • smulLeftRealCLM (fun x ↦ Real.exp (β * x) * cutoffNeg x)
          (hasTemperateGrowth_exp_mul_cutoffNeg hβ)
          (translateSchwartz (-(((n + 1 : ℕ) : ℝ) * T)) f)) ≤
      ((1 + (n : ℝ) * T) ^ 2)⁻¹ *
        (C * (Finset.Iic (k + 2, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f) := by
  obtain ⟨C₀, hC₀, hle⟩ := exists_seminorm_exp_cutoffNeg_translate_le hβ k m
  refine ⟨C₀ * (((k : ℝ) + 3) * ((m : ℝ) + 1)), by positivity, fun c hc n f ↦ ?_⟩
  rw [map_smul_eq_mul, smulLeftRealCLM_apply]
  have hwpos : 0 < (1 + ((n + 1 : ℕ) : ℝ) * T) ^ 2 := by positivity
  have hwn : ((1 + ((n + 1 : ℕ) : ℝ) * T) ^ 2)⁻¹ ≤ ((1 + (n : ℝ) * T) ^ 2)⁻¹ := by
    gcongr; exact_mod_cast Nat.le_succ n
  have h1 := (le_div_iff₀' hwpos).2 (hle hT (n + 1) f)
  rw [← inv_mul_eq_div] at h1
  have h2 := sum_double_seminorm_le_sup k m f
  calc ‖c n‖ * SchwartzMap.seminorm ℂ k m _
      ≤ 1 * SchwartzMap.seminorm ℂ k m _ := mul_le_mul_of_nonneg_right (hc n) (apply_nonneg _ _)
    _ = SchwartzMap.seminorm ℂ k m _ := one_mul _
    _ ≤ ((1 + (n : ℝ) * T) ^ 2)⁻¹ * (C₀ * (((k : ℝ) + 3) * ((m : ℝ) + 1) * _)) :=
        h1.trans (by gcongr)
    _ = _ := by ring

private lemma exists_diffSeries_bound (β : ℝ) {T : ℝ} (hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℤ → ℂ), (∀ n, ‖c n‖ ≤ 1) → ∀ (n : ℤ) (f : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m
        (c n • smulLeftRealCLM (fun x ↦ Real.exp (β * x) * cutoffDiff T x)
          (hasTemperateGrowth_exp_mul_cutoffDiff β hT) (translateSchwartz ((n : ℝ) * T) f)) ≤
      ((1 + |(n : ℝ)| * T) ^ 2)⁻¹ *
        (C * (Finset.Iic (2, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f) := by
  obtain ⟨C₀, hC₀, hle⟩ := exists_seminorm_exp_cutoffDiff_translate_le β hT k m
  refine ⟨C₀ * (2 * ((m : ℝ) + 1)), by positivity, fun c hc n f ↦ ?_⟩
  rw [map_smul_eq_mul, smulLeftRealCLM_apply]
  have hwpos : 0 < (1 + |(n : ℝ)| * T) ^ 2 := by positivity
  have h1 := (le_div_iff₀' hwpos).2 (hle n f)
  rw [← inv_mul_eq_div] at h1
  have h2 := sum_pair_seminorm_le_sup 0 2 m f
  rw [Nat.max_eq_right (Nat.zero_le 2)] at h2
  calc ‖c n‖ * SchwartzMap.seminorm ℂ k m _
      ≤ 1 * SchwartzMap.seminorm ℂ k m _ := mul_le_mul_of_nonneg_right (hc n) (apply_nonneg _ _)
    _ = SchwartzMap.seminorm ℂ k m _ := one_mul _
    _ ≤ ((1 + |(n : ℝ)| * T) ^ 2)⁻¹ * (C₀ * (2 * ((m : ℝ) + 1) * _)) := h1.trans (by gcongr)
    _ = _ := by ring

private def posSeriesCLM {β : ℝ} (hβ : β ≤ 0) {T : ℝ} (hT : 0 < T) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  seriesCLM
    (fun n ↦ c n •
      (smulLeftRealCLM (fun x ↦ Real.exp (β * x) * cutoffPos x)
        (hasTemperateGrowth_exp_mul_cutoffPos hβ)).comp (translateSchwartz ((n : ℝ) * T)))
    (fun k m ↦ by
      obtain ⟨C, hC, hle⟩ := exists_posSeries_bound hβ hT k m
      exact ⟨fun n ↦ ((1 + (n : ℝ) * T) ^ 2)⁻¹, C, Finset.Iic (k + 2, m),
        summable_inv_one_add_nat_mul_sq hT, fun _ ↦ by positivity, hC, hle c hc⟩)

private def negSeriesCLM {β : ℝ} (hβ : 0 ≤ β) {T : ℝ} (hT : 0 < T) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  seriesCLM
    (fun n ↦ c n •
      (smulLeftRealCLM (fun x ↦ Real.exp (β * x) * cutoffNeg x)
        (hasTemperateGrowth_exp_mul_cutoffNeg hβ)).comp
        (translateSchwartz (-(((n + 1 : ℕ) : ℝ) * T))))
    (fun k m ↦ by
      obtain ⟨C, hC, hle⟩ := exists_negSeries_bound hβ hT k m
      exact ⟨fun n ↦ ((1 + (n : ℝ) * T) ^ 2)⁻¹, C, Finset.Iic (k + 2, m),
        summable_inv_one_add_nat_mul_sq hT, fun _ ↦ by positivity, hC, hle c hc⟩)

private def diffSeriesCLM (β : ℝ) {T : ℝ} (hT : 0 < T) (c : ℤ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  seriesCLM
    (fun n ↦ c n •
      (smulLeftRealCLM (fun x ↦ Real.exp (β * x) * cutoffDiff T x)
        (hasTemperateGrowth_exp_mul_cutoffDiff β hT)).comp (translateSchwartz ((n : ℝ) * T)))
    (fun k m ↦ by
      obtain ⟨C, hC, hle⟩ := exists_diffSeries_bound β hT k m
      exact ⟨fun n ↦ ((1 + |(n : ℝ)| * T) ^ 2)⁻¹, C, Finset.Iic (2, m),
        summable_inv_one_add_int_mul_sq hT, fun _ ↦ by positivity, hC, hle c hc⟩)

private lemma exists_seminorm_posSeriesCLM_le {β : ℝ} (hβ : β ≤ 0) {T : ℝ} (hT : 0 < T)
    (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (f : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m (posSeriesCLM hβ hT c hc f) ≤
        C * (Finset.Iic (k + 2, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  obtain ⟨C₀, hC₀, hle⟩ := exists_posSeries_bound hβ hT k m
  have hw := summable_inv_one_add_nat_mul_sq hT
  exact ⟨(∑' n : ℕ, ((1 + (n : ℝ) * T) ^ 2)⁻¹) * C₀,
    mul_nonneg (tsum_nonneg fun _ ↦ by positivity) hC₀, fun c hc f ↦
    seminorm_tsum_le_of_series_bound hw
      (summable_of_series_bound _ (fun k' m' ↦ by
        obtain ⟨C', hC', hle'⟩ := exists_posSeries_bound hβ hT k' m'
        exact ⟨_, C', _, hw, fun _ ↦ by positivity, hC', hle' c hc⟩)) (hle c hc) f⟩

private lemma exists_seminorm_negSeriesCLM_le {β : ℝ} (hβ : 0 ≤ β) {T : ℝ} (hT : 0 < T)
    (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (f : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m (negSeriesCLM hβ hT c hc f) ≤
        C * (Finset.Iic (k + 2, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  obtain ⟨C₀, hC₀, hle⟩ := exists_negSeries_bound hβ hT k m
  have hw := summable_inv_one_add_nat_mul_sq hT
  exact ⟨(∑' n : ℕ, ((1 + (n : ℝ) * T) ^ 2)⁻¹) * C₀,
    mul_nonneg (tsum_nonneg fun _ ↦ by positivity) hC₀, fun c hc f ↦
    seminorm_tsum_le_of_series_bound hw
      (summable_of_series_bound _ (fun k' m' ↦ by
        obtain ⟨C', hC', hle'⟩ := exists_negSeries_bound hβ hT k' m'
        exact ⟨_, C', _, hw, fun _ ↦ by positivity, hC', hle' c hc⟩)) (hle c hc) f⟩

private lemma exists_seminorm_diffSeriesCLM_le (β : ℝ) {T : ℝ} (hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (f : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m (diffSeriesCLM β hT c hc f) ≤
        C * (Finset.Iic (2, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  obtain ⟨C₀, hC₀, hle⟩ := exists_diffSeries_bound β hT k m
  have hw := summable_inv_one_add_int_mul_sq hT
  exact ⟨(∑' n : ℤ, ((1 + |(n : ℝ)| * T) ^ 2)⁻¹) * C₀,
    mul_nonneg (tsum_nonneg fun _ ↦ by positivity) hC₀, fun c hc f ↦
    seminorm_tsum_le_of_series_bound hw
      (summable_of_series_bound _ (fun k' m' ↦ by
        obtain ⟨C', hC', hle'⟩ := exists_diffSeries_bound β hT k' m'
        exact ⟨_, C', _, hw, fun _ ↦ by positivity, hC', hle' c hc⟩)) (hle c hc) f⟩

private lemma seminorm_combine_le_max {k m : ℕ} {s : Finset (ℕ × ℕ)} {C₁ C₂ : ℝ}
    {x y f₁ f₂ : 𝓢(ℝ, ℂ)}
    (hx : SchwartzMap.seminorm ℂ k m x ≤ C₁ * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f₁)
    (hy : SchwartzMap.seminorm ℂ k m y ≤ C₂ * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f₂) :
    SchwartzMap.seminorm ℂ k m x + SchwartzMap.seminorm ℂ k m y ≤
      max C₁ C₂ * (s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f₁ +
        s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f₂) := by
  have h1 := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
    (apply_nonneg (s.sup fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f₁)
  have h2 := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
    (apply_nonneg (s.sup fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f₂)
  linarith

end SeriesHelpers

/-! ### Exponential-weight convexity interpolation on `𝓢(ℝ, ℂ)` -/

section ExpInterpolation

/-- Continuous `ℂ`-linear interpolation operator sending `(fa, fb)` to
`e^{(β - b) u} cutoffPos(u) fb(u) + e^{(β - a) u} cutoffNeg(u) fa(u)` for `a ≤ β ≤ b`. -/
def schwartzExpInterp {a β b : ℝ} (ha : a ≤ β) (hb : β ≤ b) :
    𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (smulLeftRealCLM (fun u ↦ Real.exp ((β - b) * u) * cutoffPos u)
    (hasTemperateGrowth_exp_mul_cutoffPos (sub_nonpos.2 hb))).comp
    (ContinuousLinearMap.snd ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ)) +
  (smulLeftRealCLM (fun u ↦ Real.exp ((β - a) * u) * cutoffNeg u)
    (hasTemperateGrowth_exp_mul_cutoffNeg (sub_nonneg.2 ha))).comp
    (ContinuousLinearMap.fst ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ))

/-- Definitional unfolding of `schwartzExpInterp`. -/
theorem schwartzExpInterp_def {a β b : ℝ} (ha : a ≤ β) (hb : β ≤ b) (fa fb : 𝓢(ℝ, ℂ)) :
    schwartzExpInterp ha hb (fa, fb) =
      SchwartzMap.smulLeftCLM ℂ (fun u ↦ Real.exp ((β - b) * u) * cutoffPos u) fb +
      SchwartzMap.smulLeftCLM ℂ (fun u ↦ Real.exp ((β - a) * u) * cutoffNeg u) fa := by rfl

/-- Pointwise evaluation of `schwartzExpInterp`. -/
@[simp]
theorem schwartzExpInterp_apply {a β b : ℝ} (ha : a ≤ β) (hb : β ≤ b)
    (fa fb : 𝓢(ℝ, ℂ)) (u : ℝ) :
    schwartzExpInterp ha hb (fa, fb) u =
      ((Real.exp ((β - b) * u) * cutoffPos u : ℝ) : ℂ) * fb u +
      ((Real.exp ((β - a) * u) * cutoffNeg u : ℝ) : ℂ) * fa u := by
  rw [schwartzExpInterp_def, add_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_mul_cutoffPos (sub_nonpos.2 hb)),
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_mul_cutoffNeg (sub_nonneg.2 ha)),
    Complex.real_smul, Complex.real_smul]

/-- When `fa = e^{a ·} f` and `fb = e^{b ·} f`, `schwartzExpInterp` reproduces `e^{β ·} f`. -/
theorem schwartzExpInterp_apply_eq {a β b : ℝ} (ha : a ≤ β) (hb : β ≤ b)
    {f fa fb : 𝓢(ℝ, ℂ)} (hfa : ∀ u, fa u = (Real.exp (a * u) : ℂ) * f u)
    (hfb : ∀ u, fb u = (Real.exp (b * u) : ℂ) * f u) (u : ℝ) :
    schwartzExpInterp ha hb (fa, fb) u = (Real.exp (β * u) : ℂ) * f u := by
  rw [schwartzExpInterp_apply, hfa u, hfb u]
  have h1 : Real.exp ((β - b) * u) * Real.exp (b * u) = Real.exp (β * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp ((β - a) * u) * Real.exp (a * u) = Real.exp (β * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ((Real.exp ((β - b) * u) * cutoffPos u : ℝ) : ℂ) * ((Real.exp (b * u) : ℂ) * f u) +
        ((Real.exp ((β - a) * u) * cutoffNeg u : ℝ) : ℂ) * ((Real.exp (a * u) : ℂ) * f u)
      = ((Real.exp ((β - b) * u) * Real.exp (b * u) * cutoffPos u +
          Real.exp ((β - a) * u) * Real.exp (a * u) * cutoffNeg u : ℝ) : ℂ) * f u := by
        push_cast; ring
    _ = ((Real.exp (β * u) * (cutoffPos u + cutoffNeg u) : ℝ) : ℂ) * f u := by
        rw [h1, h2]; congr 2; ring
    _ = (Real.exp (β * u) : ℂ) * f u := by rw [cutoffPos_add_cutoffNeg, mul_one]

/-- Explicit Schwartz seminorm bound for `schwartzExpInterp`. -/
theorem exists_seminorm_schwartzExpInterp_le {a β b : ℝ} (ha : a ≤ β) (hb : β ≤ b) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ fa fb : 𝓢(ℝ, ℂ),
      SchwartzMap.seminorm ℂ k m (schwartzExpInterp ha hb (fa, fb)) ≤
        C * (s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) fa +
          s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) fb) := by
  obtain ⟨C₁, hC₁, hle₁⟩ := exists_posSeries_bound (sub_nonpos.2 hb) zero_lt_one k m
  obtain ⟨C₂, hC₂, hle₂⟩ := exists_seminorm_exp_cutoffNeg_translate_le (sub_nonneg.2 ha) k m
  set C₂' : ℝ := C₂ * (((k : ℝ) + 3) * ((m : ℝ) + 1))
  refine ⟨max C₂' C₁, le_trans hC₁ (le_max_right _ _), Finset.Iic (k + 2, m), fun fa fb ↦ ?_⟩
  rw [schwartzExpInterp_def]
  have hp : SchwartzMap.seminorm ℂ k m
      (SchwartzMap.smulLeftCLM ℂ (fun u ↦ Real.exp ((β - b) * u) * cutoffPos u) fb) ≤
      C₁ * (Finset.Iic (k + 2, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) fb := by
    simpa [smulLeftRealCLM_apply] using hle₁ (fun _ ↦ 1) (fun _ ↦ by simp) 0 fb
  have hn : SchwartzMap.seminorm ℂ k m
      (SchwartzMap.smulLeftCLM ℂ (fun u ↦ Real.exp ((β - a) * u) * cutoffNeg u) fa) ≤
      C₂' * (Finset.Iic (k + 2, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) fa := by
    have h0 := hle₂ zero_lt_one 0 fa
    simp only [Nat.cast_zero, zero_mul, add_zero, one_pow, one_mul, neg_zero,
      translateSchwartz_zero, ContinuousLinearMap.id_apply] at h0
    refine h0.trans ?_
    have hsum := sum_double_seminorm_le_sup k m fa
    dsimp only [C₂']; rw [mul_assoc]; gcongr
  rw [add_comm]
  exact (map_add_le_add _ _ _).trans (seminorm_combine_le_max hn hp)

end ExpInterpolation

/-! ### Twisted difference operator, left inverse, projector, periodization, and weighted lifts -/

section TwistedOperators

/-- Twisted shift-difference operator `f ↦ (u ↦ f u - ζ * f (u + T))` on `𝓢(ℝ, ℂ)`. -/
def twistedDiffOp (T : ℝ) (ζ : Circle) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearMap.id ℂ _ - (ζ : ℂ) • translateSchwartz T

/-- Definitional unfolding of `twistedDiffOp`. -/
theorem twistedDiffOp_def (T : ℝ) (ζ : Circle) :
    twistedDiffOp T ζ = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) - (ζ : ℂ) • translateSchwartz T := by
  rfl

/-- Pointwise evaluation of `twistedDiffOp`. -/
@[simp]
theorem twistedDiffOp_apply (T : ℝ) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    twistedDiffOp T ζ f u = f u - (ζ : ℂ) * f (u + T) := by
  simp [twistedDiffOp]

/-- Uniform-in-`ζ` Schwartz seminorm bound for `twistedDiffOp`. -/
theorem exists_seminorm_twistedDiffOp_le (T : ℝ) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ (ζ : Circle) (f : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m (twistedDiffOp T ζ f) ≤
        C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  refine ⟨1 + (1 + |T|) ^ k, by positivity, Finset.Iic (k, m), fun ζ f ↦ ?_⟩
  have htr := seminorm_translateSchwartz_le_sup T k m f
  have hf := seminorm_le_finset_sup_Iic (k := k) (m := m) le_rfl le_rfl f
  calc SchwartzMap.seminorm ℂ k m (twistedDiffOp T ζ f)
      ≤ SchwartzMap.seminorm ℂ k m f +
          SchwartzMap.seminorm ℂ k m ((ζ : ℂ) • translateSchwartz T f) :=
        map_sub_le_add _ _ _
    _ = SchwartzMap.seminorm ℂ k m f + SchwartzMap.seminorm ℂ k m (translateSchwartz T f) := by
        rw [map_smul_eq_mul, Circle.norm_coe, one_mul]
    _ ≤ (1 + (1 + |T|) ^ k) *
          (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by linarith

/-- Continuous left inverse of `twistedDiffOp T ζ` on `𝓢(ℝ, ℂ)` for `T > 0`, constructed as the
difference of the positive and negative cutoff-translate series in the complete space `𝓢(ℝ, ℂ)`. -/
def twistedLeftInv {T : ℝ} (hT : 0 < T) (ζ : Circle) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  posSeriesCLM (le_refl (0 : ℝ)) hT (fun n ↦ (ζ : ℂ) ^ n) (fun n ↦ by simp) -
  negSeriesCLM (le_refl (0 : ℝ)) hT (fun n ↦ (ζ : ℂ)⁻¹ ^ (n + 1)) (fun n ↦ by simp)

/-- Series representation of `twistedLeftInv`. -/
theorem twistedLeftInv_def {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) :
    twistedLeftInv hT ζ f =
      (∑' n : ℕ, (ζ : ℂ) ^ n •
        SchwartzMap.smulLeftCLM ℂ cutoffPos (translateSchwartz ((n : ℝ) * T) f)) -
      (∑' n : ℕ, (ζ : ℂ)⁻¹ ^ (n + 1) •
        SchwartzMap.smulLeftCLM ℂ cutoffNeg
          (translateSchwartz (-(((n + 1 : ℕ) : ℝ) * T)) f)) := by
  have hpos : (fun x ↦ Real.exp (0 * x) * cutoffPos x) = cutoffPos := by funext x; simp
  have hneg : (fun x ↦ Real.exp (0 * x) * cutoffNeg x) = cutoffNeg := by funext x; simp
  change (∑' n : ℕ, (ζ : ℂ) ^ n •
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (0 * x) * cutoffPos x)
        (translateSchwartz ((n : ℝ) * T) f)) -
    (∑' n : ℕ, (ζ : ℂ)⁻¹ ^ (n + 1) •
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (0 * x) * cutoffNeg x)
        (translateSchwartz (-(((n + 1 : ℕ) : ℝ) * T)) f)) = _
  rw [hpos, hneg]

/-- Pointwise series formula for `twistedLeftInv`. -/
theorem twistedLeftInv_apply {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    twistedLeftInv hT ζ f u =
      (∑' n : ℕ, (ζ : ℂ) ^ n * (cutoffPos u : ℂ) * f (u + (n : ℝ) * T)) -
      (∑' n : ℕ, (ζ : ℂ)⁻¹ ^ (n + 1) * (cutoffNeg u : ℂ) * f (u - ((n + 1 : ℕ) : ℝ) * T)) := by
  change posSeriesCLM (le_refl (0 : ℝ)) hT (fun n ↦ (ζ : ℂ) ^ n) (fun n ↦ by simp) f u -
    negSeriesCLM (le_refl (0 : ℝ)) hT (fun n ↦ (ζ : ℂ)⁻¹ ^ (n + 1)) (fun n ↦ by simp) f u = _
  rw [posSeriesCLM, seriesCLM_apply_apply, negSeriesCLM, seriesCLM_apply_apply]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    simp [smulLeftRealCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_cutoffPos,
      Complex.real_smul, mul_assoc]
  · refine tsum_congr fun n ↦ ?_
    simp [smulLeftRealCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_cutoffNeg,
      Complex.real_smul, mul_assoc, sub_eq_add_neg]

/-- Uniform-in-`ζ` Schwartz seminorm bound for `twistedLeftInv`. -/
theorem exists_seminorm_twistedLeftInv_le {T : ℝ} (hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ (ζ : Circle) (f : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m (twistedLeftInv hT ζ f) ≤
        C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  obtain ⟨C₁, hC₁, hle₁⟩ := exists_seminorm_posSeriesCLM_le (le_refl (0 : ℝ)) hT k m
  obtain ⟨C₂, hC₂, hle₂⟩ := exists_seminorm_negSeriesCLM_le (le_refl (0 : ℝ)) hT k m
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, Finset.Iic (k + 2, m), fun ζ f ↦ ?_⟩
  have hsub : SchwartzMap.seminorm ℂ k m (twistedLeftInv hT ζ f) ≤
      SchwartzMap.seminorm ℂ k m
        (posSeriesCLM (le_refl (0 : ℝ)) hT (fun n ↦ (ζ : ℂ) ^ n) (fun n ↦ by simp) f) +
      SchwartzMap.seminorm ℂ k m
        (negSeriesCLM (le_refl (0 : ℝ)) hT (fun n ↦ (ζ : ℂ)⁻¹ ^ (n + 1)) (fun n ↦ by simp) f) :=
    map_sub_le_add (SchwartzMap.seminorm ℂ k m) _ _
  linarith [hle₁ (fun n ↦ (ζ : ℂ) ^ n) (fun n ↦ by simp) f,
    hle₂ (fun n ↦ (ζ : ℂ)⁻¹ ^ (n + 1)) (fun n ↦ by simp) f]

/-- Complementary projection onto the `cutoffDiff T`-weighted twisted periodization space. -/
def twistedProjOp {T : ℝ} (hT : 0 < T) (ζ : Circle) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  diffSeriesCLM 0 hT (fun n ↦ (ζ : ℂ) ^ n) (fun n ↦ by simp)

/-- Series representation of `twistedProjOp`. -/
theorem twistedProjOp_def {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) :
    twistedProjOp hT ζ f =
      ∑' n : ℤ, (ζ : ℂ) ^ n •
        SchwartzMap.smulLeftCLM ℂ (cutoffDiff T) (translateSchwartz ((n : ℝ) * T) f) := by
  have hdiff : (fun x ↦ Real.exp (0 * x) * cutoffDiff T x) = cutoffDiff T := by funext x; simp
  change ∑' n : ℤ, (ζ : ℂ) ^ n •
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (0 * x) * cutoffDiff T x)
        (translateSchwartz ((n : ℝ) * T) f) = _
  rw [hdiff]

/-- Pointwise series formula for `twistedProjOp`. -/
theorem twistedProjOp_apply {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    twistedProjOp hT ζ f u =
      ∑' n : ℤ, (ζ : ℂ) ^ n * (cutoffDiff T u : ℂ) * f (u + (n : ℝ) * T) := by
  rw [twistedProjOp, diffSeriesCLM, seriesCLM_apply_apply]
  refine tsum_congr fun n ↦ ?_
  simp [smulLeftRealCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutoffDiff hT),
    Complex.real_smul, mul_assoc]

/-- Uniform-in-`ζ` Schwartz seminorm bound for `twistedProjOp`. -/
theorem exists_seminorm_twistedProjOp_le {T : ℝ} (hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ (ζ : Circle) (f : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m (twistedProjOp hT ζ f) ≤
        C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  obtain ⟨C, hC, hle⟩ := exists_seminorm_diffSeriesCLM_le 0 hT k m
  exact ⟨C, hC, Finset.Iic (2, m), fun ζ f ↦ hle _ _ f⟩

/-- Pointwise summability of the twisted periodization series for `T > 0`. -/
theorem summable_twistedPeriodize {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    Summable fun n : ℤ ↦ (ζ : ℂ) ^ n * f (u + (n : ℝ) * T) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_inv_one_add_int_mul_sq hT).mul_right
      (2 * (1 + |u|) ^ 2 * (SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ 2 0 f))))
  set y : ℝ := u + (n : ℝ) * T
  have hwpos : 0 < (1 + |(n : ℝ)| * T) ^ 2 := by positivity
  rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul, inv_mul_eq_div, le_div_iff₀' hwpos]
  have hnt : |(n : ℝ)| * T ≤ |y| + |u| := by
    rw [show |(n : ℝ)| * T = |y - u| by
      rw [show y - u = (n : ℝ) * T by ring, abs_mul, abs_of_pos hT]]
    exact abs_sub y u
  have h1 : (1 + |(n : ℝ)| * T) ^ 2 ≤ 2 * (1 + |u|) ^ 2 * (1 + |y| ^ 2) := by
    have ha : 1 + |(n : ℝ)| * T ≤ (1 + |u|) * (1 + |y|) := by nlinarith [abs_nonneg u, abs_nonneg y]
    have hb : (1 + |y|) ^ 2 ≤ 2 * (1 + |y| ^ 2) := by nlinarith [sq_nonneg (1 - |y|)]
    calc (1 + |(n : ℝ)| * T) ^ 2 ≤ ((1 + |u|) * (1 + |y|)) ^ 2 := by gcongr
      _ = (1 + |u|) ^ 2 * (1 + |y|) ^ 2 := mul_pow _ _ _
      _ ≤ (1 + |u|) ^ 2 * (2 * (1 + |y| ^ 2)) := by gcongr
      _ = 2 * (1 + |u|) ^ 2 * (1 + |y| ^ 2) := by ring
  have h0 : ‖f y‖ ≤ SchwartzMap.seminorm ℂ 0 0 f := by
    simpa using SchwartzMap.le_seminorm ℂ 0 0 f y
  have h2 : |y| ^ 2 * ‖f y‖ ≤ SchwartzMap.seminorm ℂ 2 0 f := by
    simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℂ 2 0 f y
  calc (1 + |(n : ℝ)| * T) ^ 2 * ‖f y‖
      ≤ 2 * (1 + |u|) ^ 2 * (1 + |y| ^ 2) * ‖f y‖ := by gcongr
    _ = 2 * (1 + |u|) ^ 2 * (‖f y‖ + |y| ^ 2 * ‖f y‖) := by ring
    _ ≤ 2 * (1 + |u|) ^ 2 * (SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ 2 0 f) := by
        gcongr

/-- Twisted `T`-periodization `u ↦ ∑' n : ℤ, ζ ^ n * f (u + n * T)` of a Schwartz function. -/
def twistedPeriodize {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) (u : ℝ) : ℂ :=
  (summable_twistedPeriodize hT ζ f u).choose

/-- Series representation of `twistedPeriodize`. -/
theorem twistedPeriodize_def {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    twistedPeriodize hT ζ f u = ∑' n : ℤ, (ζ : ℂ) ^ n * f (u + (n : ℝ) * T) :=
  (summable_twistedPeriodize hT ζ f u).choose_spec.tsum_eq.symm

/-- `twistedProjOp` multiplies the twisted periodization by `cutoffDiff T`. -/
theorem twistedProjOp_apply_eq_cutoffDiff_mul_periodize {T : ℝ} (hT : 0 < T) (ζ : Circle)
    (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    twistedProjOp hT ζ f u = (cutoffDiff T u : ℂ) * twistedPeriodize hT ζ f u := by
  rw [twistedProjOp_apply, twistedPeriodize_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

/-- The twisted periodization annihilates the range of `twistedDiffOp T ζ`. -/
theorem twistedPeriodize_twistedDiffOp {T : ℝ} (hT : 0 < T) (ζ : Circle)
    (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    twistedPeriodize hT ζ (twistedDiffOp T ζ f) u = 0 := by
  rw [twistedPeriodize_def]
  set a : ℤ → ℂ := fun n ↦ (ζ : ℂ) ^ n * f (u + (n : ℝ) * T)
  have ha : Summable a := summable_twistedPeriodize hT ζ f u
  have ha1 : Summable fun n : ℤ ↦ a (n + 1) := ha.comp_injective (add_left_injective 1)
  have hterm : ∀ n : ℤ,
      (ζ : ℂ) ^ n * twistedDiffOp T ζ f (u + (n : ℝ) * T) = a n - a (n + 1) := fun n ↦ by
    simp only [twistedDiffOp_apply, a, mul_sub]
    congr 1; rw [zpow_add_one₀ (Circle.coe_ne_zero ζ)]; push_cast; ring_nf
  have hshift : ∑' n : ℤ, a (n + 1) = ∑' n : ℤ, a n := (Equiv.addRight (1 : ℤ)).tsum_eq a
  simp_rw [hterm]
  rw [ha.tsum_sub ha1, hshift, sub_self]

private lemma summable_pos_branch {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    Summable fun n : ℕ ↦ (ζ : ℂ) ^ n * f (u + (n : ℝ) * T) :=
  ((summable_twistedPeriodize hT ζ f u).comp_injective Nat.cast_injective).congr fun n ↦ by
    simp [zpow_natCast]

private lemma summable_neg_branch {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    Summable fun n : ℕ ↦ (ζ : ℂ)⁻¹ ^ n * f (u - (n : ℝ) * T) := by
  have hinj : Function.Injective fun n : ℕ ↦ -(n : ℤ) := fun a b (h : -(a : ℤ) = -(b : ℤ)) ↦ by
    omega
  refine ((summable_twistedPeriodize hT ζ f u).comp_injective hinj).congr fun n ↦ ?_
  simp only [Function.comp_apply, zpow_neg, zpow_natCast, inv_pow, Int.cast_neg, Int.cast_natCast,
    neg_mul, sub_eq_add_neg]

/-- `twistedLeftInv hT ζ` is an exact left inverse of `twistedDiffOp T ζ`. -/
theorem twistedLeftInv_comp_twistedDiffOp {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    (twistedLeftInv hT ζ).comp (twistedDiffOp T ζ) = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, twistedLeftInv_apply]
  set a : ℕ → ℂ := fun n ↦ (ζ : ℂ) ^ n * f (u + (n : ℝ) * T)
  set b : ℕ → ℂ := fun n ↦ (ζ : ℂ)⁻¹ ^ n * f (u - (n : ℝ) * T)
  have ha : Summable a := summable_pos_branch hT ζ f u
  have hb : Summable b := summable_neg_branch hT ζ f u
  have ha1 : Summable fun n : ℕ ↦ a (n + 1) := ha.comp_injective Nat.succ_injective
  have hb1 : Summable fun n : ℕ ↦ b (n + 1) := hb.comp_injective Nat.succ_injective
  have hpos_sum : ∑' n : ℕ, (ζ : ℂ) ^ n * (cutoffPos u : ℂ) *
      twistedDiffOp T ζ f (u + (n : ℝ) * T) = (cutoffPos u : ℂ) * f u := by
    have hterm : ∀ n : ℕ, (ζ : ℂ) ^ n * (cutoffPos u : ℂ) *
        twistedDiffOp T ζ f (u + (n : ℝ) * T) = (cutoffPos u : ℂ) * (a n - a (n + 1)) := fun n ↦ by
      simp only [twistedDiffOp_apply, a, pow_succ, Nat.cast_add, Nat.cast_one]; ring_nf
    simp_rw [hterm]
    rw [tsum_mul_left, ha.tsum_sub ha1, ha.tsum_eq_zero_add, add_sub_cancel_right]
    simp [a]
  have hneg_sum : ∑' n : ℕ, (ζ : ℂ)⁻¹ ^ (n + 1) * (cutoffNeg u : ℂ) *
      twistedDiffOp T ζ f (u - ((n + 1 : ℕ) : ℝ) * T) = -((cutoffNeg u : ℂ) * f u) := by
    have hterm : ∀ n : ℕ, (ζ : ℂ)⁻¹ ^ (n + 1) * (cutoffNeg u : ℂ) *
        twistedDiffOp T ζ f (u - ((n + 1 : ℕ) : ℝ) * T) =
        (cutoffNeg u : ℂ) * (b (n + 1) - b n) := fun n ↦ by
      have harg : u - ((n + 1 : ℕ) : ℝ) * T + T = u - (n : ℝ) * T := by push_cast; ring
      have hpow : (ζ : ℂ)⁻¹ ^ (n + 1) * (ζ : ℂ) = (ζ : ℂ)⁻¹ ^ n := by
        rw [pow_succ, mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero ζ), mul_one]
      rw [twistedDiffOp_apply, harg]; dsimp only [b]
      linear_combination -((cutoffNeg u : ℂ) * f (u - (n : ℝ) * T)) * hpow
    simp_rw [hterm]
    rw [tsum_mul_left, hb1.tsum_sub hb, hb.tsum_eq_zero_add]
    simp only [b, pow_zero, Nat.cast_zero, zero_mul, sub_zero, one_mul, sub_add_cancel_right,
      mul_neg]
  rw [hpos_sum, hneg_sum, sub_neg_eq_add, ← add_mul, ← Complex.ofReal_add,
    cutoffPos_add_cutoffNeg, Complex.ofReal_one, one_mul]

/-- Exact operator splitting `twistedDiffOp T ζ ∘ twistedLeftInv hT ζ + twistedProjOp hT ζ = I`. -/
theorem twistedDiffOp_comp_twistedLeftInv_add_proj {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    (twistedDiffOp T ζ).comp (twistedLeftInv hT ζ) + twistedProjOp hT ζ =
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f u
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    twistedDiffOp_apply, twistedLeftInv_apply, twistedProjOp_apply_eq_cutoffDiff_mul_periodize,
    twistedPeriodize_def]
  set a : ℕ → ℂ := fun n ↦ (ζ : ℂ) ^ n * f (u + (n : ℝ) * T)
  set b : ℕ → ℂ := fun n ↦ (ζ : ℂ)⁻¹ ^ n * f (u - (n : ℝ) * T)
  have ha : Summable a := summable_pos_branch hT ζ f u
  have hb : Summable b := summable_neg_branch hT ζ f u
  have h1 : ∑' n : ℕ, (ζ : ℂ) ^ n * (cutoffPos u : ℂ) * f (u + (n : ℝ) * T) =
      (cutoffPos u : ℂ) * ∑' n : ℕ, a n := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by dsimp only [a]; ring
  have h2 : ∑' n : ℕ, (ζ : ℂ)⁻¹ ^ (n + 1) * (cutoffNeg u : ℂ) *
      f (u - ((n + 1 : ℕ) : ℝ) * T) = (cutoffNeg u : ℂ) * ∑' n : ℕ, b (n + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by dsimp only [b]; ring
  have h3 : (ζ : ℂ) * ∑' n : ℕ, (ζ : ℂ) ^ n * (cutoffPos (u + T) : ℂ) *
      f (u + T + (n : ℝ) * T) = (cutoffPos (u + T) : ℂ) * ((∑' n : ℕ, a n) - f u) := by
    rw [← tsum_mul_left, ha.tsum_eq_zero_add]
    simp only [a, pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul, add_sub_cancel_left]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show u + T + (n : ℝ) * T = u + ((n + 1 : ℕ) : ℝ) * T by push_cast; ring, pow_succ]; ring
  have h4 : (ζ : ℂ) * ∑' n : ℕ, (ζ : ℂ)⁻¹ ^ (n + 1) * (cutoffNeg (u + T) : ℂ) *
      f (u + T - ((n + 1 : ℕ) : ℝ) * T) =
      (cutoffNeg (u + T) : ℂ) * (f u + ∑' n : ℕ, b (n + 1)) := by
    have h0 : b 0 = f u := by simp [b]
    rw [← h0, ← hb.tsum_eq_zero_add, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have harg : u + T - ((n + 1 : ℕ) : ℝ) * T = u - (n : ℝ) * T := by push_cast; ring
    have hpow : (ζ : ℂ) * (ζ : ℂ)⁻¹ ^ (n + 1) = (ζ : ℂ)⁻¹ ^ n := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero ζ), one_mul]
    rw [harg]; dsimp only [b]
    linear_combination ((cutoffNeg (u + T) : ℂ) * f (u - (n : ℝ) * T)) * hpow
  have hneg_eq : ∀ n : ℕ,
      (ζ : ℂ) ^ (-((n : ℤ) + 1)) * f (u + ((-((n : ℤ) + 1) : ℤ) : ℝ) * T) = b (n + 1) := fun n ↦ by
    have hpow : (ζ : ℂ) ^ (-((n : ℤ) + 1)) = (ζ : ℂ)⁻¹ ^ (n + 1) := by
      rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
    have harg : u + ((-((n : ℤ) + 1) : ℤ) : ℝ) * T = u - ((n + 1 : ℕ) : ℝ) * T := by
      push_cast; ring
    rw [hpow, harg]
  have hz : ∑' n : ℤ, (ζ : ℂ) ^ n * f (u + (n : ℝ) * T) =
      (∑' n : ℕ, a n) + ∑' n : ℕ, b (n + 1) := by
    have hnat : Summable fun n : ℕ ↦ (ζ : ℂ) ^ (n : ℤ) * f (u + ((n : ℤ) : ℝ) * T) :=
      ha.congr fun n ↦ by simp [a, zpow_natCast]
    have hneg : Summable fun n : ℕ ↦
        (ζ : ℂ) ^ (-((n : ℤ) + 1)) * f (u + ((-((n : ℤ) + 1) : ℤ) : ℝ) * T) :=
      (hb.comp_injective Nat.succ_injective).congr fun n ↦ (hneg_eq n).symm
    rw [tsum_of_nat_of_neg_add_one hnat hneg]
    exact congrArg₂ (· + ·) (tsum_congr fun n ↦ by simp [a, zpow_natCast]) (tsum_congr hneg_eq)
  rw [mul_sub, h1, h2, h3, h4, hz]
  have hd1 : (cutoffPos u : ℂ) - (cutoffPos (u + T) : ℂ) = -(cutoffDiff T u : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_neg]; congr 1; simp [cutoffPos, cutoffDiff]
  have hd2 : (cutoffNeg (u + T) : ℂ) - (cutoffNeg u : ℂ) = -(cutoffDiff T u : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_neg]; congr 1; simp [cutoffNeg, cutoffDiff]
  have huT : (cutoffPos (u + T) : ℂ) + (cutoffNeg (u + T) : ℂ) = 1 := by
    rw [← Complex.ofReal_add, cutoffPos_add_cutoffNeg, Complex.ofReal_one]
  linear_combination (∑' n, a n) * hd1 + (∑' n, b (n + 1)) * hd2 + f u * huT

/-- `twistedProjOp hT ζ` annihilates the range of `twistedDiffOp T ζ`. -/
theorem twistedProjOp_comp_twistedDiffOp {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    (twistedProjOp hT ζ).comp (twistedDiffOp T ζ) = 0 := by
  ext f u
  simp [twistedProjOp_apply_eq_cutoffDiff_mul_periodize, twistedPeriodize_twistedDiffOp]

/-- `twistedProjOp hT ζ` is an idempotent projection on `𝓢(ℝ, ℂ)`. -/
theorem twistedProjOp_idempotent {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    (twistedProjOp hT ζ).comp (twistedProjOp hT ζ) = twistedProjOp hT ζ := by
  have h := congrArg (fun L ↦ (twistedProjOp hT ζ).comp L)
    (twistedDiffOp_comp_twistedLeftInv_add_proj hT ζ)
  simpa [ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc,
    twistedProjOp_comp_twistedDiffOp] using h

/-- Exponentially weighted lift of `twistedProjOp hT ζ` on `𝓢(ℝ, ℂ)`. -/
def weightedTwistedProjOp (β : ℝ) {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := diffSeriesCLM β hT (fun n ↦ (ζ : ℂ) ^ n) (fun n ↦ by simp)

/-- Series representation of `weightedTwistedProjOp`. -/
theorem weightedTwistedProjOp_def (β : ℝ) {T : ℝ} (hT : 0 < T) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) :
    weightedTwistedProjOp β hT ζ f =
      ∑' n : ℤ, (ζ : ℂ) ^ n •
        SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (β * x) * cutoffDiff T x)
          (translateSchwartz ((n : ℝ) * T) f) := by rfl

/-- Pointwise intertwining: `weightedTwistedProjOp β hT ζ f u = e^{β u} twistedProjOp hT ζ f u`. -/
theorem weightedTwistedProjOp_apply_eq (β : ℝ) {T : ℝ} (hT : 0 < T) (ζ : Circle)
    (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    weightedTwistedProjOp β hT ζ f u = (Real.exp (β * u) : ℂ) * twistedProjOp hT ζ f u := by
  rw [weightedTwistedProjOp, diffSeriesCLM, seriesCLM_apply_apply, twistedProjOp_apply,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smulLeftRealCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_mul_cutoffDiff β hT),
    translateSchwartz_apply, Complex.real_smul, Complex.ofReal_mul, smul_eq_mul]; ring

/-- Uniform-in-`ζ` Schwartz seminorm bound for `weightedTwistedProjOp`. -/
theorem exists_seminorm_weightedTwistedProjOp_le (β : ℝ) {T : ℝ} (hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ (ζ : Circle) (f : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m (weightedTwistedProjOp β hT ζ f) ≤
        C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  obtain ⟨C, hC, hle⟩ := exists_seminorm_diffSeriesCLM_le β hT k m
  exact ⟨C, hC, Finset.Iic (2, m), fun ζ f ↦ hle _ _ f⟩

private lemma norm_exp_neg_mul_zpow_le_one {β T : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (ζ : Circle)
    (n : ℕ) : ‖(Real.exp (-β * (n : ℝ) * T) : ℂ) * (ζ : ℂ) ^ n‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow,
    Circle.norm_coe, one_pow, mul_one, Real.exp_le_one_iff]
  linarith [mul_nonneg (mul_nonneg hβ (Nat.cast_nonneg n)) hT.le]

private lemma norm_exp_mul_inv_pow_le_one {β T : ℝ} (hβ : β < 0) (hT : 0 < T) (ζ : Circle)
    (n : ℕ) : ‖(Real.exp (β * ((n + 1 : ℕ) : ℝ) * T) : ℂ) * (ζ : ℂ)⁻¹ ^ (n + 1)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_inv,
    Circle.norm_coe, inv_one, one_pow, mul_one, Real.exp_le_one_iff]
  linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ -β) (Nat.cast_nonneg (n + 1))) hT.le]

/-- Exponentially weighted lift of `twistedLeftInv hT ζ` taking the pair `(f, fβ)` where
`fβ = e^{β ·} f` and returning `e^{β ·} (twistedLeftInv hT ζ f)`. -/
def weightedTwistedLeftInv (β : ℝ) {T : ℝ} (hT : 0 < T) (ζ : Circle) :
    𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  if hβ : 0 ≤ β then
    (posSeriesCLM (le_refl (0 : ℝ)) hT
      (fun n ↦ (Real.exp (-β * (n : ℝ) * T) : ℂ) * (ζ : ℂ) ^ n)
      (norm_exp_neg_mul_zpow_le_one hβ hT ζ)).comp (ContinuousLinearMap.snd ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ)) -
    (negSeriesCLM hβ hT (fun n ↦ (ζ : ℂ)⁻¹ ^ (n + 1)) (fun n ↦ by simp)).comp
      (ContinuousLinearMap.fst ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ))
  else
    (posSeriesCLM (le_of_not_ge hβ) hT (fun n ↦ (ζ : ℂ) ^ n) (fun n ↦ by simp)).comp
      (ContinuousLinearMap.fst ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ)) -
    (negSeriesCLM (le_refl (0 : ℝ)) hT
      (fun n ↦ (Real.exp (β * ((n + 1 : ℕ) : ℝ) * T) : ℂ) * (ζ : ℂ)⁻¹ ^ (n + 1))
      (norm_exp_mul_inv_pow_le_one (lt_of_not_ge hβ) hT ζ)).comp
      (ContinuousLinearMap.snd ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ))

/-- Series representation of `weightedTwistedLeftInv` for `0 ≤ β`. -/
theorem weightedTwistedLeftInv_def_of_nonneg {β : ℝ} (hβ : 0 ≤ β) {T : ℝ} (hT : 0 < T)
    (ζ : Circle) (f fβ : 𝓢(ℝ, ℂ)) :
    weightedTwistedLeftInv β hT ζ (f, fβ) =
      (∑' n : ℕ, ((Real.exp (-β * (n : ℝ) * T) : ℂ) * (ζ : ℂ) ^ n) •
        SchwartzMap.smulLeftCLM ℂ cutoffPos (translateSchwartz ((n : ℝ) * T) fβ)) -
      (∑' n : ℕ, (ζ : ℂ)⁻¹ ^ (n + 1) •
        SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (β * x) * cutoffNeg x)
          (translateSchwartz (-(((n + 1 : ℕ) : ℝ) * T)) f)) := by
  have hpos : (fun x ↦ Real.exp (0 * x) * cutoffPos x) = cutoffPos := by funext x; simp
  rw [weightedTwistedLeftInv, dite_eq_left hβ]
  change (∑' n : ℕ, ((Real.exp (-β * (n : ℝ) * T) : ℂ) * (ζ : ℂ) ^ n) •
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (0 * x) * cutoffPos x)
        (translateSchwartz ((n : ℝ) * T) fβ)) -
    (∑' n : ℕ, (ζ : ℂ)⁻¹ ^ (n + 1) •
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (β * x) * cutoffNeg x)
        (translateSchwartz (-(((n + 1 : ℕ) : ℝ) * T)) f)) = _
  rw [hpos]

/-- Series representation of `weightedTwistedLeftInv` for `β < 0`. -/
theorem weightedTwistedLeftInv_def_of_neg {β : ℝ} (hβ : β < 0) {T : ℝ} (hT : 0 < T)
    (ζ : Circle) (f fβ : 𝓢(ℝ, ℂ)) :
    weightedTwistedLeftInv β hT ζ (f, fβ) =
      (∑' n : ℕ, (ζ : ℂ) ^ n •
        SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (β * x) * cutoffPos x)
          (translateSchwartz ((n : ℝ) * T) f)) -
      (∑' n : ℕ, ((Real.exp (β * ((n + 1 : ℕ) : ℝ) * T) : ℂ) * (ζ : ℂ)⁻¹ ^ (n + 1)) •
        SchwartzMap.smulLeftCLM ℂ cutoffNeg
          (translateSchwartz (-(((n + 1 : ℕ) : ℝ) * T)) fβ)) := by
  have hneg : (fun x ↦ Real.exp (0 * x) * cutoffNeg x) = cutoffNeg := by funext x; simp
  rw [weightedTwistedLeftInv, dite_eq_right (not_le.2 hβ)]
  change (∑' n : ℕ, (ζ : ℂ) ^ n •
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (β * x) * cutoffPos x)
        (translateSchwartz ((n : ℝ) * T) f)) -
    (∑' n : ℕ, ((Real.exp (β * ((n + 1 : ℕ) : ℝ) * T) : ℂ) * (ζ : ℂ)⁻¹ ^ (n + 1)) •
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ Real.exp (0 * x) * cutoffNeg x)
        (translateSchwartz (-(((n + 1 : ℕ) : ℝ) * T)) fβ)) = _
  rw [hneg]

/-- Pointwise intertwining identity: when `fβ = e^{β ·} f`, `weightedTwistedLeftInv β hT ζ (f, fβ)`
equals `e^{β ·} (twistedLeftInv hT ζ f)`. -/
theorem weightedTwistedLeftInv_apply_eq (β : ℝ) {T : ℝ} (hT : 0 < T) (ζ : Circle)
    {f fβ : 𝓢(ℝ, ℂ)} (hfβ : ∀ u, fβ u = (Real.exp (β * u) : ℂ) * f u) (u : ℝ) :
    weightedTwistedLeftInv β hT ζ (f, fβ) u =
      (Real.exp (β * u) : ℂ) * twistedLeftInv hT ζ f u := by
  rw [twistedLeftInv_apply, mul_sub, ← tsum_mul_left, ← tsum_mul_left]
  by_cases hβ : 0 ≤ β
  · rw [weightedTwistedLeftInv, dite_eq_left hβ]
    change posSeriesCLM (le_refl (0 : ℝ)) hT _ (norm_exp_neg_mul_zpow_le_one hβ hT ζ) fβ u -
      negSeriesCLM hβ hT (fun n ↦ (ζ : ℂ)⁻¹ ^ (n + 1)) (fun n ↦ by simp) f u = _
    rw [posSeriesCLM, seriesCLM_apply_apply, negSeriesCLM, seriesCLM_apply_apply]
    refine congrArg₂ (· - ·) (tsum_congr fun n ↦ ?_) (tsum_congr fun n ↦ ?_)
    · have hexp : Real.exp (-β * (n : ℝ) * T) * Real.exp (β * (u + (n : ℝ) * T)) =
          Real.exp (β * u) := by rw [← Real.exp_add]; congr 1; ring
      simp only [smul_apply, ContinuousLinearMap.comp_apply, smulLeftRealCLM_apply, zero_mul,
        Real.exp_zero, one_mul, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_cutoffPos,
        translateSchwartz_apply, hfβ, Complex.real_smul, smul_eq_mul]
      calc ((Real.exp (-β * (n : ℝ) * T) : ℂ) * (ζ : ℂ) ^ n) *
            ((cutoffPos u : ℂ) * ((Real.exp (β * (u + (n : ℝ) * T)) : ℂ) * f (u + (n : ℝ) * T)))
          = ((Real.exp (-β * (n : ℝ) * T) * Real.exp (β * (u + (n : ℝ) * T)) : ℝ) : ℂ) *
              ((ζ : ℂ) ^ n * (cutoffPos u : ℂ) * f (u + (n : ℝ) * T)) := by push_cast; ring
        _ = (Real.exp (β * u) : ℂ) * ((ζ : ℂ) ^ n * (cutoffPos u : ℂ) * f (u + (n : ℝ) * T)) := by
            rw [hexp]
    · simp only [smul_apply, ContinuousLinearMap.comp_apply, smulLeftRealCLM_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_mul_cutoffNeg hβ),
        translateSchwartz_apply, Complex.real_smul, Complex.ofReal_mul, smul_eq_mul,
        sub_eq_add_neg]; ring
  · rw [weightedTwistedLeftInv, dite_eq_right hβ]
    change posSeriesCLM (le_of_not_ge hβ) hT (fun n ↦ (ζ : ℂ) ^ n) (fun n ↦ by simp) f u -
      negSeriesCLM (le_refl (0 : ℝ)) hT _
        (norm_exp_mul_inv_pow_le_one (lt_of_not_ge hβ) hT ζ) fβ u = _
    rw [posSeriesCLM, seriesCLM_apply_apply, negSeriesCLM, seriesCLM_apply_apply]
    refine congrArg₂ (· - ·) (tsum_congr fun n ↦ ?_) (tsum_congr fun n ↦ ?_)
    · simp only [smul_apply, ContinuousLinearMap.comp_apply, smulLeftRealCLM_apply,
        SchwartzMap.smulLeftCLM_apply_apply
          (hasTemperateGrowth_exp_mul_cutoffPos (le_of_not_ge hβ)),
        translateSchwartz_apply, Complex.real_smul, Complex.ofReal_mul, smul_eq_mul]; ring
    · have hexp : Real.exp (β * ((n + 1 : ℕ) : ℝ) * T) *
          Real.exp (β * (u + -(((n + 1 : ℕ) : ℝ) * T))) = Real.exp (β * u) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [smul_apply, ContinuousLinearMap.comp_apply, smulLeftRealCLM_apply, zero_mul,
        Real.exp_zero, one_mul, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_cutoffNeg,
        translateSchwartz_apply, hfβ, Complex.real_smul, smul_eq_mul, sub_eq_add_neg]
      calc ((Real.exp (β * ((n + 1 : ℕ) : ℝ) * T) : ℂ) * (ζ : ℂ)⁻¹ ^ (n + 1)) *
            ((cutoffNeg u : ℂ) * ((Real.exp (β * (u + -(((n + 1 : ℕ) : ℝ) * T))) : ℂ) *
              f (u + -(((n + 1 : ℕ) : ℝ) * T))))
          = ((Real.exp (β * ((n + 1 : ℕ) : ℝ) * T) *
              Real.exp (β * (u + -(((n + 1 : ℕ) : ℝ) * T))) : ℝ) : ℂ) *
              ((ζ : ℂ)⁻¹ ^ (n + 1) * (cutoffNeg u : ℂ) * f (u + -(((n + 1 : ℕ) : ℝ) * T))) := by
            push_cast; ring
        _ = (Real.exp (β * u) : ℂ) *
              ((ζ : ℂ)⁻¹ ^ (n + 1) * (cutoffNeg u : ℂ) * f (u + -(((n + 1 : ℕ) : ℝ) * T))) := by
            rw [hexp]

/-- Uniform-in-`ζ` Schwartz seminorm bound for `weightedTwistedLeftInv`. -/
theorem exists_seminorm_weightedTwistedLeftInv_le (β : ℝ) {T : ℝ} (hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ (ζ : Circle) (f fβ : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m (weightedTwistedLeftInv β hT ζ (f, fβ)) ≤
        C * (s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f +
          s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) fβ) := by
  by_cases hβ : 0 ≤ β
  · obtain ⟨C₁, hC₁, hle₁⟩ := exists_seminorm_posSeriesCLM_le (le_refl (0 : ℝ)) hT k m
    obtain ⟨C₂, hC₂, hle₂⟩ := exists_seminorm_negSeriesCLM_le hβ hT k m
    refine ⟨max C₂ C₁, le_trans hC₁ (le_max_right _ _), Finset.Iic (k + 2, m), fun ζ f fβ ↦ ?_⟩
    rw [weightedTwistedLeftInv, dite_eq_left hβ]
    have hsub := map_sub_le_add (SchwartzMap.seminorm ℂ k m)
      (posSeriesCLM (le_refl (0 : ℝ)) hT _ (norm_exp_neg_mul_zpow_le_one hβ hT ζ) fβ)
      (negSeriesCLM hβ hT (fun n ↦ (ζ : ℂ)⁻¹ ^ (n + 1)) (fun n ↦ by simp) f)
    rw [add_comm] at hsub
    exact hsub.trans (seminorm_combine_le_max (hle₂ _ _ f) (hle₁ _ _ fβ))
  · obtain ⟨C₁, hC₁, hle₁⟩ := exists_seminorm_posSeriesCLM_le (le_of_not_ge hβ) hT k m
    obtain ⟨C₂, hC₂, hle₂⟩ := exists_seminorm_negSeriesCLM_le (le_refl (0 : ℝ)) hT k m
    refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), Finset.Iic (k + 2, m), fun ζ f fβ ↦ ?_⟩
    rw [weightedTwistedLeftInv, dite_eq_right hβ]
    have hsub := map_sub_le_add (SchwartzMap.seminorm ℂ k m)
      (posSeriesCLM (le_of_not_ge hβ) hT (fun n ↦ (ζ : ℂ) ^ n) (fun n ↦ by simp) f)
      (negSeriesCLM (le_refl (0 : ℝ)) hT _
        (norm_exp_mul_inv_pow_le_one (lt_of_not_ge hβ) hT ζ) fβ)
    exact hsub.trans (seminorm_combine_le_max (hle₁ _ _ f) (hle₂ _ _ fβ))

/-- Exponentially weighted lift `f ↦ (u ↦ f u - e^{-β T} ζ f (u + T))` of `twistedDiffOp`. -/
def weightedTwistedDiffOp (β T : ℝ) (ζ : Circle) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearMap.id ℂ _ - ((Real.exp (-β * T) : ℂ) * (ζ : ℂ)) • translateSchwartz T

/-- Definitional unfolding of `weightedTwistedDiffOp`. -/
theorem weightedTwistedDiffOp_def (β T : ℝ) (ζ : Circle) :
    weightedTwistedDiffOp β T ζ =
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) -
        ((Real.exp (-β * T) : ℂ) * (ζ : ℂ)) • translateSchwartz T := by rfl

/-- Pointwise evaluation of `weightedTwistedDiffOp`. -/
@[simp]
theorem weightedTwistedDiffOp_apply (β T : ℝ) (ζ : Circle) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    weightedTwistedDiffOp β T ζ f u = f u - (Real.exp (-β * T) : ℂ) * (ζ : ℂ) * f (u + T) := by
  simp [weightedTwistedDiffOp, mul_assoc]

/-- Pointwise intertwining of `weightedTwistedDiffOp β T ζ` with `twistedDiffOp T ζ`. -/
theorem weightedTwistedDiffOp_apply_eq (β T : ℝ) (ζ : Circle) {f fβ : 𝓢(ℝ, ℂ)}
    (hfβ : ∀ u, fβ u = (Real.exp (β * u) : ℂ) * f u) (u : ℝ) :
    weightedTwistedDiffOp β T ζ fβ u = (Real.exp (β * u) : ℂ) * twistedDiffOp T ζ f u := by
  rw [weightedTwistedDiffOp_apply, twistedDiffOp_apply, hfβ u, hfβ (u + T)]
  have hexp : Real.exp (-β * T) * Real.exp (β * (u + T)) = Real.exp (β * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (β * u) : ℂ) * f u -
        (Real.exp (-β * T) : ℂ) * (ζ : ℂ) * ((Real.exp (β * (u + T)) : ℂ) * f (u + T))
      = (Real.exp (β * u) : ℂ) * f u -
        ((Real.exp (-β * T) * Real.exp (β * (u + T)) : ℝ) : ℂ) * ((ζ : ℂ) * f (u + T)) := by
        push_cast; ring
    _ = (Real.exp (β * u) : ℂ) * (f u - (ζ : ℂ) * f (u + T)) := by rw [hexp]; ring

/-- Uniform-in-`ζ` Schwartz seminorm bound for `weightedTwistedDiffOp`. -/
theorem exists_seminorm_weightedTwistedDiffOp_le (β T : ℝ) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ (ζ : Circle) (f : 𝓢(ℝ, ℂ)),
      SchwartzMap.seminorm ℂ k m (weightedTwistedDiffOp β T ζ f) ≤
        C * s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
  refine ⟨1 + Real.exp (-β * T) * (1 + |T|) ^ k, by positivity, Finset.Iic (k, m), fun ζ f ↦ ?_⟩
  have htr := seminorm_translateSchwartz_le_sup T k m f
  have hf := seminorm_le_finset_sup_Iic (k := k) (m := m) le_rfl le_rfl f
  calc SchwartzMap.seminorm ℂ k m (weightedTwistedDiffOp β T ζ f)
      ≤ SchwartzMap.seminorm ℂ k m f + SchwartzMap.seminorm ℂ k m
          (((Real.exp (-β * T) : ℂ) * (ζ : ℂ)) • translateSchwartz T f) := map_sub_le_add _ _ _
    _ = SchwartzMap.seminorm ℂ k m f +
          Real.exp (-β * T) * SchwartzMap.seminorm ℂ k m (translateSchwartz T f) := by
        rw [map_smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]
    _ ≤ (1 + Real.exp (-β * T) * (1 + |T|) ^ k) *
          (Finset.Iic (k, m)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f := by
        nlinarith [Real.exp_pos (-β * T)]

end TwistedOperators

end ModulatedBruhat
