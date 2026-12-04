module

public import PaperLib.Analysis.CompressibleNavierStokes.HolderSlab

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Embeddings, Exponent Lowering, Spatial Shifts, and Difference Quotients

This module complements `HolderSlab` with the remaining analytic tools needed for the local
well-posedness and all-order spatial regularity bootstrap on parabolic Hölder slabs:

1. **Smooth bounded embeddings**: `holderSpaceOfBoundedC1` and `ckHolder2OfBoundedC3` lift
   bounded `C¹` and `C³` real functions to `HolderSpace α E1 ℝ` and `CkHolderSpace 2 α E1 ℝ`.
2. **Unbounded exponent lowering**: `holderLowerL` and `parabolicLowerL` lower the Hölder
   exponent `β ≤ α` on unbounded spaces with operator norm at most `3`.
3. **Spatial translations and difference quotients**: `slabSpatialShift`, `holderShiftL`,
   `parabolicShiftL`, and convergence theorems `tendsto_holderLowerL_shift_sub`,
   `tendsto_holderLowerL_diffQuot`, and `tendsto_ckHolder2_diffQuot`.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

/-! ### Unbounded Hölder Interpolation Helper -/

section HolderExponentHelper

variable {α β : ℝ≥0} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A function satisfying both a `0`-Hölder (oscillation) bound `C₀` and an `α`-Hölder bound `C₁`
is `β`-Hölder for every `β ≤ α` with constant `max C₀ C₁`, without boundedness of `X`. -/
theorem holderWith_of_zero_and_le {C₀ C₁ : ℝ≥0} {f : X → Y}
    (h0 : HolderWith C₀ 0 f) (hα : HolderWith C₁ α f) (hβα : β ≤ α) :
    HolderWith (max C₀ C₁) β f := by
  rcases eq_or_ne β 0 with rfl | hβ0
  · exact h0.mono (le_max_left C₀ C₁)
  · have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hβ0
    intro x y
    rcases le_total (edist x y) 1 with hd | hd
    · have hpow : edist x y ^ (α : ℝ) ≤ edist x y ^ (β : ℝ) := by
        rcases eq_or_ne (edist x y) 0 with h0d | hnd
        · have hαpos : (0 : ℝ) < (α : ℝ) := hβpos.trans_le (NNReal.coe_le_coe.2 hβα)
          rw [h0d, ENNReal.zero_rpow_of_pos hαpos, ENNReal.zero_rpow_of_pos hβpos]
        · exact ENNReal.rpow_le_rpow_of_exponent_ge hd (NNReal.coe_le_coe.2 hβα)
      exact (hα x y).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right C₀ C₁)) hpow)
    · have hpow : (1 : ℝ≥0∞) ≤ edist x y ^ (β : ℝ) := ENNReal.one_le_rpow hd hβpos
      have h0' : edist (f x) (f y) ≤ (C₀ : ℝ≥0∞) * 1 := by
        simpa [NNReal.coe_zero, ENNReal.rpow_zero] using h0 x y
      exact h0'.trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left C₀ C₁)) hpow)

end HolderExponentHelper

/-! ### Embeddings of Smooth Bounded Real Functions into `HolderSpace` and `CkHolderSpace` -/

section SmoothBoundedEmbeddings

variable {α : ℝ≥0}

/-- A bounded `C¹` real function lifts to `HolderSpace α E1 ℝ` for any `α ≤ 1`. -/
def holderSpaceOfBoundedC1 (hα : α ≤ 1) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {M0 M1 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (hb0 : ∀ x, |f x| ≤ M0) (hb1 : ∀ x, |deriv f x| ≤ M1) :
    HolderSpace α E1 ℝ :=
  let M0nn : ℝ≥0 := ⟨M0, hM0⟩
  let M1nn : ℝ≥0 := ⟨M1, hM1⟩
  let u : E1 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ f (coord1 x))
    (hf.continuous.comp coord1.continuous) M0
    fun x ↦ by rw [Real.norm_eq_abs]; exact hb0 (coord1 x)
  have hlip : LipschitzWith M1nn (u : E1 → ℝ) := by
    have hfl : LipschitzWith M1nn f :=
      lipschitzWith_of_nnNorm_deriv_le (hf.differentiable one_ne_zero) fun x ↦ by
        exact_mod_cast hb1 x
    simpa [Function.comp_def, u, mul_one] using hfl.comp lipschitzWith_coord1
  have h0 : HolderWith (2 * M0nn) 0 (u : E1 → ℝ) :=
    holderWith_zero_of_nnnorm_le fun x ↦ by
      change (‖f (coord1 x)‖₊ : ℝ≥0) ≤ M0nn
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact hb0 (coord1 x)
  have hH : HolderWith (max (2 * M0nn) M1nn) α (u : E1 → ℝ) :=
    holderWith_of_zero_and_le h0 hlip.holderWith hα
  HolderSpace.ofBoundedContinuousFunction u hH.memHolder

@[simp]
theorem holderSpaceOfBoundedC1_apply (hα : α ≤ 1) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {M0 M1 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (hb0 : ∀ x, |f x| ≤ M0) (hb1 : ∀ x, |deriv f x| ≤ M1) (x : E1) :
    holderSpaceOfBoundedC1 hα f hf hM0 hM1 hb0 hb1 x = f (coord1 x) := by
  simp [holderSpaceOfBoundedC1]

theorem norm_holderSpaceOfBoundedC1_le (hα : α ≤ 1) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {M0 M1 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (hb0 : ∀ x, |f x| ≤ M0) (hb1 : ∀ x, |deriv f x| ≤ M1) :
    ‖holderSpaceOfBoundedC1 hα f hf hM0 hM1 hb0 hb1‖ ≤ M0 + max (2 * M0) M1 := by
  rw [HolderSpace.norm_def]
  let M0nn : ℝ≥0 := ⟨M0, hM0⟩
  let M1nn : ℝ≥0 := ⟨M1, hM1⟩
  have hsup :
      ‖(holderSpaceOfBoundedC1 hα f hf hM0 hM1 hb0 hb1).toBoundedContinuousFunction‖ ≤ M0 :=
    (BoundedContinuousFunction.norm_le hM0).2 fun x ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply, holderSpaceOfBoundedC1_apply,
        Real.norm_eq_abs]
      exact hb0 (coord1 x)
  have hcoe :
      ((holderSpaceOfBoundedC1 hα f hf hM0 hM1 hb0 hb1).toBoundedContinuousFunction : E1 → ℝ) =
        fun x ↦ f (coord1 x) := by
    ext x
    rw [HolderSpace.toBoundedContinuousFunction_apply, holderSpaceOfBoundedC1_apply]
  have hlip : LipschitzWith M1nn (fun x : E1 ↦ f (coord1 x)) := by
    have hfl : LipschitzWith M1nn f :=
      lipschitzWith_of_nnNorm_deriv_le (hf.differentiable one_ne_zero) fun x ↦ by
        exact_mod_cast hb1 x
    simpa [Function.comp_def, mul_one] using hfl.comp lipschitzWith_coord1
  have h0 : HolderWith (2 * M0nn) 0 (fun x : E1 ↦ f (coord1 x)) :=
    holderWith_zero_of_nnnorm_le fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact hb0 (coord1 x)
  have hH : HolderWith (max (2 * M0nn) M1nn) α (fun x : E1 ↦ f (coord1 x)) :=
    holderWith_of_zero_and_le h0 hlip.holderWith hα
  have hsemi : (nnHolderNorm α
      ((holderSpaceOfBoundedC1 hα f hf hM0 hM1 hb0 hb1).toBoundedContinuousFunction :
        E1 → ℝ) : ℝ) ≤ max (2 * M0) M1 := by
    rw [hcoe]
    have hle : (nnHolderNorm α (fun x : E1 ↦ f (coord1 x)) : ℝ) ≤
        ((max (2 * M0nn) M1nn : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.2 hH.nnholderNorm_le
    rw [NNReal.coe_max, NNReal.coe_mul] at hle
    exact hle
  linarith

private lemma iteratedFDeriv_comp_coord1 (f : ℝ → ℝ) (i : ℕ) (x : E1) :
    ‖_root_.iteratedFDeriv ℝ i (f ∘ coord1) x‖ = |iteratedDeriv i f (coord1 x)| := by
  have h1 : ‖_root_.iteratedFDeriv ℝ i (f ∘ coord1LI) x‖ =
      ‖_root_.iteratedFDeriv ℝ i f (coord1LI x)‖ :=
    coord1LI.norm_iteratedFDeriv_comp_right f x i
  have hfun : (f ∘ coord1LI : E1 → ℝ) = f ∘ coord1 := funext fun y ↦ by simp
  rw [hfun] at h1
  rw [h1, coord1LI_apply, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]

private lemma dist_iteratedFDeriv_two_comp_coord1 (f : ℝ → ℝ) (x y : E1) :
    dist (_root_.iteratedFDeriv ℝ 2 (f ∘ coord1) x) (_root_.iteratedFDeriv ℝ 2 (f ∘ coord1) y) =
      |iteratedDeriv 2 f (coord1 x) - iteratedDeriv 2 f (coord1 y)| := by
  have hfun : (f ∘ coord1LI : E1 → ℝ) = f ∘ coord1 := funext fun z ↦ by simp
  have hcomp : ∀ z : E1, _root_.iteratedFDeriv ℝ 2 (f ∘ coord1) z =
      (_root_.iteratedFDeriv ℝ 2 f (coord1 z)).compContinuousLinearMap
        fun _ ↦ (coord1LI : E1 →L[ℝ] ℝ) := fun z ↦ by
    have h := coord1LI.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f
      uniqueDiffOn_univ (mem_univ (coord1LI z)) 2
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    rw [← hfun]
    simpa [coord1LI_apply] using h
  rw [dist_eq_norm, hcomp x, hcomp y]
  have hsub :
      (_root_.iteratedFDeriv ℝ 2 f (coord1 x)).compContinuousLinearMap
          (fun _ ↦ (coord1LI : E1 →L[ℝ] ℝ)) -
        (_root_.iteratedFDeriv ℝ 2 f (coord1 y)).compContinuousLinearMap
          (fun _ ↦ (coord1LI : E1 →L[ℝ] ℝ)) =
      (_root_.iteratedFDeriv ℝ 2 f (coord1 x) -
        _root_.iteratedFDeriv ℝ 2 f (coord1 y)).compContinuousLinearMap
          (fun _ ↦ (coord1LI : E1 →L[ℝ] ℝ)) := by
    ext m; rfl
  rw [hsub, ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]
  have h1 : ∀ z : ℝ, _root_.iteratedFDeriv ℝ 2 f z =
      (continuousMultilinearCurryFin2 ℝ ℝ ℝ).symm
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (iteratedDeriv 2 f z))) := by
    intro z
    refine ContinuousMultilinearMap.ext fun m ↦ ?_
    simp only [continuousMultilinearCurryFin2_symm_apply, ContinuousLinearMap.smulRight_apply,
      _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      iteratedDeriv_eq_iteratedFDeriv]
    have hsm : m = fun j : Fin 2 ↦ (m j) • (1 : ℝ) := by ext j; simp
    conv_lhs => rw [hsm]
    rw [ContinuousMultilinearMap.map_smul_univ, Fin.prod_univ_two]
    ring
  rw [h1, h1, ← map_sub, LinearIsometryEquiv.norm_map]
  set A := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (iteratedDeriv 2 f (coord1 x)))
  set B := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (iteratedDeriv 2 f (coord1 y)))
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun a ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
    change |a * (b * iteratedDeriv 2 f (coord1 x)) - a * (b * iteratedDeriv 2 f (coord1 y))| ≤
      |iteratedDeriv 2 f (coord1 x) - iteratedDeriv 2 f (coord1 y)| * |a| * |b|
    have hfac : a * (b * iteratedDeriv 2 f (coord1 x)) - a * (b * iteratedDeriv 2 f (coord1 y)) =
        (iteratedDeriv 2 f (coord1 x) - iteratedDeriv 2 f (coord1 y)) * a * b := by ring
    rw [hfac, abs_mul, abs_mul]
  · have hle := (A - B).le_opNorm₂ 1 1
    simpa [A, B, Real.norm_eq_abs] using hle

private lemma lipschitzWith_iteratedFDeriv_two_comp_coord1 (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ≤ 3, ∀ x, |iteratedDeriv i f x| ≤ M) :
    LipschitzWith ⟨M, hM⟩ (_root_.iteratedFDeriv ℝ 2 (f ∘ coord1)) := by
  have hf2 : ContDiff ℝ 1 (iteratedDeriv 2 f) := by
    rw [iteratedDeriv_eq_iterate]
    exact hf.iterate_deriv' 1 2
  have hfl : LipschitzWith ⟨M, hM⟩ (iteratedDeriv 2 f) :=
    lipschitzWith_of_nnNorm_deriv_le (hf2.differentiable one_ne_zero) fun x ↦ by
      have h3 := hb 3 le_rfl x
      rw [iteratedDeriv_succ] at h3
      exact_mod_cast h3
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_iteratedFDeriv_two_comp_coord1, ← dist_coord1]
  simpa [Real.dist_eq] using hfl.dist_le_mul (coord1 x) (coord1 y)

private lemma holderWith_iteratedFDeriv_two_comp_coord1 (hα : α ≤ 1) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 3 f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ≤ 3, ∀ x, |iteratedDeriv i f x| ≤ M) :
    HolderWith (2 * NNReal.mk M hM) α (_root_.iteratedFDeriv ℝ 2 (f ∘ coord1)) := by
  let Mnn : ℝ≥0 := NNReal.mk M hM
  have hlip : LipschitzWith Mnn (_root_.iteratedFDeriv ℝ 2 (f ∘ coord1)) :=
    lipschitzWith_iteratedFDeriv_two_comp_coord1 f hf hM hb
  have h0 : HolderWith (2 * Mnn) 0 (_root_.iteratedFDeriv ℝ 2 (f ∘ coord1)) :=
    holderWith_zero_of_nnnorm_le fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, iteratedFDeriv_comp_coord1]
      exact hb 2 (by norm_num) (coord1 x)
  have hH : HolderWith (max (2 * Mnn) Mnn) α (_root_.iteratedFDeriv ℝ 2 (f ∘ coord1)) :=
    holderWith_of_zero_and_le h0 hlip.holderWith hα
  have hmax : max (2 * Mnn) Mnn = 2 * Mnn :=
    max_eq_left (by exact_mod_cast (by linarith : M ≤ 2 * M))
  rwa [hmax] at hH

/-- A `C³` real function with bounded derivatives through order 3 lifts to
`CkHolderSpace 2 α E1 ℝ` for any `α ≤ 1`. -/
def ckHolder2OfBoundedC3 (hα : α ≤ 1) (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ≤ 3, ∀ x, |iteratedDeriv i f x| ≤ M) :
    CkHolderSpace 2 α E1 ℝ :=
  have hcd : ContDiff ℝ (2 : ℕ) (f ∘ coord1) :=
    (hf.of_le (by norm_num)).comp coord1.contDiff
  have hbdd : ∀ i ≤ 2, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i (f ∘ coord1) x‖ ≤ C := fun i hi ↦
    ⟨M, fun x ↦ by rw [iteratedFDeriv_comp_coord1]; exact hb i (hi.trans (by norm_num)) _⟩
  CkHolderSpace.ofContDiff (f ∘ coord1) hcd hbdd
    (holderWith_iteratedFDeriv_two_comp_coord1 hα f hf hM hb).memHolder

@[simp]
theorem ckHolder2OfBoundedC3_apply (hα : α ≤ 1) (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ≤ 3, ∀ x, |iteratedDeriv i f x| ≤ M) (x : E1) :
    ckHolder2OfBoundedC3 hα f hf hM hb x = f (coord1 x) := by
  rw [ckHolder2OfBoundedC3, CkHolderSpace.coe_ofContDiff]
  rfl

theorem norm_ckHolder2OfBoundedC3_le (hα : α ≤ 1) (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ≤ 3, ∀ x, |iteratedDeriv i f x| ≤ M) :
    ‖ckHolder2OfBoundedC3 hα f hf hM hb‖ ≤ 5 * M := by
  rw [CkHolderSpace.norm_eq]
  have hcoe : ⇑(ckHolder2OfBoundedC3 hα f hf hM hb) = f ∘ coord1 := by
    ext y; simp
  have hsum : ∑ i : Fin 3, ‖(ckHolder2OfBoundedC3 hα f hf hM hb).iteratedFDeriv i‖ ≤ 3 * M := by
    calc ∑ i : Fin 3, ‖(ckHolder2OfBoundedC3 hα f hf hM hb).iteratedFDeriv i‖
        ≤ ∑ _i : Fin 3, M := Finset.sum_le_sum fun i _ ↦
          (BoundedContinuousFunction.norm_le hM).2 fun x ↦ by
            rw [← CkHolderSpace.iteratedFDeriv_eq, hcoe, iteratedFDeriv_comp_coord1]
            exact hb i (by omega) _
      _ = 3 * M := by simp
  have hH := holderWith_iteratedFDeriv_two_comp_coord1 hα f hf hM hb
  have hsemi : (nnHolderNorm α
      (_root_.iteratedFDeriv ℝ 2 (ckHolder2OfBoundedC3 hα f hf hM hb)) : ℝ) ≤ 2 * M := by
    rw [hcoe]
    have hle : (nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 (f ∘ coord1)) : ℝ) ≤
        ((2 * NNReal.mk M hM : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.2 hH.nnholderNorm_le
    rw [NNReal.coe_mul] at hle
    exact hle
  linarith

end SmoothBoundedEmbeddings

/-! ### Exponent Lowering on Unbounded Spaces, Spatial Shifts, and Difference Quotients -/

section ExponentLoweringAndShifts

variable {α β : ℝ≥0} {X Y : Type*} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma holderWith_lower_of_holderSpace (hβα : β ≤ α) (f : HolderSpace α X Y) :
    HolderWith (max (2 * ‖f.toBoundedContinuousFunction‖₊) (nnHolderNorm α (f : X → Y))) β
      (f : X → Y) := by
  have h0 : HolderWith (2 * ‖f.toBoundedContinuousFunction‖₊) 0 (f : X → Y) :=
    holderWith_zero_of_nnnorm_le fun x ↦ by
      simpa [HolderSpace.toBoundedContinuousFunction_apply] using
        f.toBoundedContinuousFunction.nnNorm_coe_le_nnNorm x
  exact holderWith_of_zero_and_le h0 f.holderWith hβα

/-- Continuous inclusion `HolderSpace α X Y →L[ℝ] HolderSpace β X Y` for `β ≤ α` on any
(possibly unbounded) metric space `X`, with operator norm at most `3`. -/
def holderLowerL (hβα : β ≤ α) : HolderSpace α X Y →L[ℝ] HolderSpace β X Y :=
  LinearMap.mkContinuous
    { toFun f := HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction
        (by simpa [HolderSpace.coe_toBoundedContinuousFunction] using
          (holderWith_lower_of_holderSpace hβα f).memHolder)
      map_add' f g := HolderSpace.ext fun x ↦ by
        simp [HolderSpace.ofBoundedContinuousFunction_apply]
      map_smul' c f := HolderSpace.ext fun x ↦ by
        simp [HolderSpace.ofBoundedContinuousFunction_apply] }
    3 fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, HolderSpace.norm_def,
        HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
        HolderSpace.coe_toBoundedContinuousFunction, HolderSpace.norm_def,
        HolderSpace.coe_toBoundedContinuousFunction]
      have hsemi : (nnHolderNorm β (f : X → Y) : ℝ) ≤
          max (2 * ‖f.toBoundedContinuousFunction‖) (nnHolderNorm α (f : X → Y) : ℝ) := by
        have hle := NNReal.coe_le_coe.2 (holderWith_lower_of_holderSpace hβα f).nnholderNorm_le
        rw [NNReal.coe_max, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm] at hle
        exact hle
      have hmax : max (2 * ‖f.toBoundedContinuousFunction‖) (nnHolderNorm α (f : X → Y) : ℝ) ≤
          2 * ‖f.toBoundedContinuousFunction‖ + (nnHolderNorm α (f : X → Y) : ℝ) :=
        max_le (le_add_of_nonneg_right (NNReal.coe_nonneg _))
          (le_add_of_nonneg_left (by positivity))
      linarith [NNReal.coe_nonneg (nnHolderNorm α (f : X → Y)),
        norm_nonneg f.toBoundedContinuousFunction]

@[simp]
theorem holderLowerL_apply (hβα : β ≤ α) (f : HolderSpace α X Y) (x : X) :
    holderLowerL hβα f x = f x := by
  simp [holderLowerL, HolderSpace.ofBoundedContinuousFunction_apply,
    HolderSpace.toBoundedContinuousFunction_apply]

theorem norm_holderLowerL_le (hβα : β ≤ α) :
    ‖holderLowerL (X := X) (Y := Y) hβα‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Lowering the Hölder exponent in `ParabolicC2HolderSpace` for `β ≤ α`. -/
def parabolicLowerL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hβα : β ≤ α) :
    ParabolicC2HolderSpace α E F ht →L[ℝ] ParabolicC2HolderSpace β E F ht :=
  LinearMap.mkContinuous
    { toFun u := ParabolicC2HolderSpace.mk (valueL u) (spatialFDerivL u)
        (holderLowerL hβα (spatialSecondFDerivL u)) (holderLowerL hβα (timeDerivL u))
        (u.hasSpatialFDerivAt)
        (fun t x ↦ by simpa only [holderLowerL_apply] using u.hasSpatialSecondFDerivAt t x)
        (fun x t ↦ by simpa only [holderLowerL_apply] using u.hasTimeDerivWithinAt x t)
      map_add' u v := ParabolicC2HolderSpace.ext fun p ↦ by simp
      map_smul' c u := ParabolicC2HolderSpace.ext fun p ↦ by simp }
    3 fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ParabolicC2HolderSpace.norm_eq,
        ParabolicC2HolderSpace.norm_eq u, valueL_mk, spatialFDerivL_mk,
        spatialSecondFDerivL_mk, timeDerivL_mk]
      have h1 := (holderLowerL hβα).le_of_opNorm_le (norm_holderLowerL_le hβα)
        (spatialSecondFDerivL u)
      have h2 := (holderLowerL hβα).le_of_opNorm_le (norm_holderLowerL_le hβα) (timeDerivL u)
      linarith [norm_nonneg (valueL u), norm_nonneg (spatialFDerivL u)]

@[simp]
theorem parabolicLowerL_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hβα : β ≤ α) (u : ParabolicC2HolderSpace α E F ht) (p : slab (E := E) t₀ t₁) :
    parabolicLowerL hβα u p = u p := by
  simp [parabolicLowerL]

@[simp]
theorem spatialFDerivL_parabolicLowerL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hβα : β ≤ α) (u : ParabolicC2HolderSpace α E F ht) :
    spatialFDerivL (parabolicLowerL hβα u) = spatialFDerivL u := by
  simp [parabolicLowerL, spatialFDerivL_mk]

@[simp]
theorem spatialSecondFDerivL_parabolicLowerL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hβα : β ≤ α) (u : ParabolicC2HolderSpace α E F ht) :
    spatialSecondFDerivL (parabolicLowerL hβα u) = holderLowerL hβα (spatialSecondFDerivL u) := by
  simp [parabolicLowerL, spatialSecondFDerivL_mk]

@[simp]
theorem timeDerivL_parabolicLowerL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hβα : β ≤ α) (u : ParabolicC2HolderSpace α E F ht) :
    timeDerivL (parabolicLowerL hβα u) = holderLowerL hβα (timeDerivL u) := by
  simp [parabolicLowerL, timeDerivL_mk]

/-- Spatial translation map `(x, t) ↦ (x + h, t)` on a closed slab. -/
def slabSpatialShift {E : Type*} [AddCommGroup E] {t₀ t₁ : ℝ} (h : E)
    (p : slab (E := E) t₀ t₁) : slab (E := E) t₀ t₁ :=
  slabMk ((p : ParabolicSpaceTime E).space + h) (slabTime p)

@[simp]
theorem slabSpatialShift_slabMk {E : Type*} [AddCommGroup E] {t₀ t₁ : ℝ} (h x : E)
    (t : Icc t₀ t₁) :
    slabSpatialShift h (slabMk x t) = slabMk (x + h) t := by
  simp [slabSpatialShift]

theorem lipschitzWith_slabSpatialShift {E : Type*} [NormedAddCommGroup E] {t₀ t₁ : ℝ} (h : E) :
    LipschitzWith 1 (slabSpatialShift (t₀ := t₀) (t₁ := t₁) h) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, dist_eq, dist_eq]
  simp [slabSpatialShift]

/-- Spatial translation operator on `HolderSpace α (slab E1 t₀ t₁) F`, with norm at most 1. -/
def holderShiftL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} (h : E1) :
    HolderSpace α (slab (E := E1) t₀ t₁) F →L[ℝ] HolderSpace α (slab (E := E1) t₀ t₁) F :=
  HolderSpace.compLipschitzL (slabSpatialShift h) (lipschitzWith_slabSpatialShift h)

@[simp]
theorem holderShiftL_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ}
    (h : E1) (f : HolderSpace α (slab (E := E1) t₀ t₁) F) (p : slab (E := E1) t₀ t₁) :
    holderShiftL h f p = f (slabSpatialShift h p) := by
  simp [holderShiftL, HolderSpace.compLipschitzL_apply]

theorem norm_holderShiftL_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ}
    (h : E1) : ‖holderShiftL (α := α) (F := F) (t₀ := t₀) (t₁ := t₁) h‖ ≤ 1 :=
  HolderSpace.norm_compLipschitzL_le_one (lipschitzWith_slabSpatialShift h)

theorem holderShiftL_timeIntL {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : α ≤ 1) (h : E1)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) :
    holderShiftL h (timeIntL ht hα f) = timeIntL ht hα (holderShiftL h f) := by
  ext p
  simp only [holderShiftL_apply, timeIntL_apply, slabSpatialShift, space_slabMk, slabTime_slabMk]
  congr 1; ext s
  simp [timeExtension_def, slabSpatialShift]

private def slabSpatialShiftC {t₀ t₁ : ℝ} (h : E1) :
    C(slab (E := E1) t₀ t₁, slab (E := E1) t₀ t₁) :=
  ⟨slabSpatialShift h, (lipschitzWith_slabSpatialShift h).continuous⟩

private lemma parabolicShift_hasSpatialFDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁} (h : E1)
    (u : ParabolicC2HolderSpace α E1 F ht) (t : Icc t₀ t₁) (x : E1) :
    HasFDerivAt (fun y ↦ ((valueL u).compContinuous (slabSpatialShiftC h)) (slabMk y t))
      (((spatialFDerivL u).compContinuous (slabSpatialShiftC h)) (slabMk x t)) x := by
  have h1 := (u.hasSpatialFDerivAt t (x + h)).comp x ((hasFDerivAt_id x).add_const h)
  simpa [slabSpatialShiftC, Function.comp_def, slabSpatialShift_slabMk] using h1

private lemma parabolicShift_hasSpatialSecondFDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁} (h : E1)
    (u : ParabolicC2HolderSpace α E1 F ht) (t : Icc t₀ t₁) (x : E1) :
    HasFDerivAt (fun y ↦ ((spatialFDerivL u).compContinuous (slabSpatialShiftC h)) (slabMk y t))
      (holderShiftL h (spatialSecondFDerivL u) (slabMk x t)) x := by
  have h1 := (u.hasSpatialSecondFDerivAt t (x + h)).comp x ((hasFDerivAt_id x).add_const h)
  simpa [slabSpatialShiftC, Function.comp_def, slabSpatialShift_slabMk, holderShiftL_apply] using h1

private lemma parabolicShift_hasTimeDerivWithinAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁} (h : E1)
    (u : ParabolicC2HolderSpace α E1 F ht) (x : E1) (t : Icc t₀ t₁) :
    HasDerivWithinAt
      (timeExtension ht.le ((valueL u).compContinuous (slabSpatialShiftC h)) x)
      (holderShiftL h (timeDerivL u) (slabMk x t)) (Icc t₀ t₁) t := by
  have h1 := u.hasTimeDerivWithinAt (x + h) t
  have hfun : timeExtension ht.le ((valueL u).compContinuous (slabSpatialShiftC h)) x =
      timeExtension ht.le (valueL u) (x + h) := by
    ext s
    simp [timeExtension_def, slabSpatialShiftC, slabSpatialShift_slabMk]
  rw [hfun, holderShiftL_apply, slabSpatialShift_slabMk]
  exact h1

/-- Spatial translation operator on `ParabolicC2HolderSpace α E1 F ht`. -/
def parabolicShiftL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} (h : E1) :
    ParabolicC2HolderSpace α E1 F ht →L[ℝ] ParabolicC2HolderSpace α E1 F ht :=
  LinearMap.mkContinuous
    { toFun u := ParabolicC2HolderSpace.mk
        ((valueL u).compContinuous (slabSpatialShiftC h))
        ((spatialFDerivL u).compContinuous (slabSpatialShiftC h))
        (holderShiftL h (spatialSecondFDerivL u))
        (holderShiftL h (timeDerivL u))
        (parabolicShift_hasSpatialFDerivAt h u)
        (parabolicShift_hasSpatialSecondFDerivAt h u)
        (parabolicShift_hasTimeDerivWithinAt h u)
      map_add' u v := ParabolicC2HolderSpace.ext fun p ↦ by simp
      map_smul' c u := ParabolicC2HolderSpace.ext fun p ↦ by simp }
    1 fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul, ParabolicC2HolderSpace.norm_eq,
        ParabolicC2HolderSpace.norm_eq u, valueL_mk, spatialFDerivL_mk,
        spatialSecondFDerivL_mk, timeDerivL_mk]
      have h1 : ‖(valueL u).compContinuous (slabSpatialShiftC h)‖ ≤ ‖valueL u‖ :=
        BoundedContinuousFunction.norm_compContinuous_le (valueL u) (slabSpatialShiftC h)
      have h2 : ‖(spatialFDerivL u).compContinuous (slabSpatialShiftC h)‖ ≤ ‖spatialFDerivL u‖ :=
        BoundedContinuousFunction.norm_compContinuous_le (spatialFDerivL u) (slabSpatialShiftC h)
      have h3 : ‖holderShiftL h (spatialSecondFDerivL u)‖ ≤ ‖spatialSecondFDerivL u‖ := by
        simpa using (holderShiftL h).le_of_opNorm_le (norm_holderShiftL_le h)
          (spatialSecondFDerivL u)
      have h4 : ‖holderShiftL h (timeDerivL u)‖ ≤ ‖timeDerivL u‖ := by
        simpa using (holderShiftL h).le_of_opNorm_le (norm_holderShiftL_le h) (timeDerivL u)
      linarith

@[simp]
theorem parabolicShiftL_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} (h : E1)
    (u : ParabolicC2HolderSpace α E1 F ht) (p : slab (E := E1) t₀ t₁) :
    parabolicShiftL h u p = u (slabSpatialShift h p) := by
  simp [parabolicShiftL, slabSpatialShiftC]

@[simp]
theorem dx1L_parabolicShiftL {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hα : α ≤ 1) (h : E1)
    (u : ParabolicC2HolderSpace α E1 ℝ ht) :
    dx1L hα (parabolicShiftL h u) = holderShiftL h (dx1L hα u) := by
  ext p
  simp [dx1L_apply, holderShiftL_apply, parabolicShiftL, spatialFDerivL_mk, slabSpatialShiftC]

@[simp]
theorem dx2L_parabolicShiftL {t₀ t₁ : ℝ} {ht : t₀ < t₁} (h : E1)
    (u : ParabolicC2HolderSpace α E1 ℝ ht) :
    dx2L (parabolicShiftL h u) = holderShiftL h (dx2L u) := by
  ext p
  simp [dx2L_apply, holderShiftL_apply, parabolicShiftL, spatialSecondFDerivL_mk]

@[simp]
theorem timeDerivL_parabolicShiftL {t₀ t₁ : ℝ} {ht : t₀ < t₁} (h : E1)
    (u : ParabolicC2HolderSpace α E1 ℝ ht) :
    timeDerivL (parabolicShiftL h u) = holderShiftL h (timeDerivL u) := by
  ext p
  simp [holderShiftL_apply, parabolicShiftL, timeDerivL_mk]

/-- Interpolation bound: lowering the exponent from `α` to `β < α` controls the `C^β` norm by the
supremum norm and the `C^α` seminorm. -/
theorem norm_holderLowerL_le_interpolate (hβα : β < α) (f : HolderSpace α X Y) :
    ‖holderLowerL hβα.le f‖ ≤ ‖f.toBoundedContinuousFunction‖ +
      (nnHolderNorm α (f : X → Y) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
        (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
  have hα0 : α ≠ 0 := (pos_of_gt hβα).ne'
  rw [HolderSpace.norm_def]
  have hsup :
      (holderLowerL hβα.le f).toBoundedContinuousFunction = f.toBoundedContinuousFunction := by
    ext x
    simp [HolderSpace.toBoundedContinuousFunction_apply]
  rw [hsup, HolderSpace.coe_toBoundedContinuousFunction]
  have h := HolderSpace.nnHolderNorm_le_interpolate hβα.le hα0 f
  have hR : (nnHolderNorm β (f : X → Y) : ℝ) ≤
      (nnHolderNorm α (f : X → Y) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
        (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
    have := NNReal.coe_le_coe.2 h
    simpa only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat, coe_nnNorm] using this
  linarith

private lemma tendsto_interp_bound {α β : ℝ≥0} (hβα : β < α) (C : ℝ) :
    Tendsto (fun h : ℝ ↦ C * |h| ^ (α : ℝ) +
      (2 * C) ^ ((β / α : ℝ≥0) : ℝ) *
        (2 * (C * |h| ^ (α : ℝ))) ^ ((1 - β / α : ℝ≥0) : ℝ)) (𝓝 0) (𝓝 0) := by
  have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast pos_of_gt hβα
  have hθ : (0 : ℝ) < ((1 - β / α : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_pos, tsub_pos_iff_lt, div_lt_one (pos_of_gt hβα)]
    exact hβα
  have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 0) (𝓝 0) := by
    simpa [abs_zero] using (continuous_abs (G := ℝ)).tendsto (0 : ℝ)
  have hlim1 : Tendsto (fun h : ℝ ↦ C * |h| ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
    have hr := ((Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr hαpos.le)).tendsto).comp habs0
    simpa [Real.zero_rpow hαpos.ne'] using (tendsto_const_nhds (x := C)).mul hr
  have hlim2 : Tendsto (fun h : ℝ ↦ (2 * C) ^ ((β / α : ℝ≥0) : ℝ) *
      (2 * (C * |h| ^ (α : ℝ))) ^ ((1 - β / α : ℝ≥0) : ℝ)) (𝓝 0) (𝓝 0) := by
    have hinner : Tendsto (fun h : ℝ ↦ 2 * (C * |h| ^ (α : ℝ))) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hlim1
    have hr := ((Real.continuousAt_rpow_const 0 ((1 - β / α : ℝ≥0) : ℝ)
      (Or.inr hθ.le)).tendsto).comp hinner
    simpa [Real.zero_rpow hθ.ne'] using
      (tendsto_const_nhds (x := (2 * C) ^ ((β / α : ℝ≥0) : ℝ))).mul hr
  simpa using hlim1.add hlim2

/-- Spatial translation is norm-continuous when lowering the Hölder exponent `β < α`. -/
theorem tendsto_holderLowerL_shift_sub {t₀ t₁ : ℝ} (hβα : β < α)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) :
    Tendsto (fun h : ℝ ↦ holderLowerL hβα.le (holderShiftL (h • e0) f - f)) (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) (tendsto_interp_bound hβα ‖f‖)
  refine (norm_holderLowerL_le_interpolate hβα (holderShiftL (h • e0) f - f)).trans ?_
  have hsup : ‖(holderShiftL (h • e0) f - f).toBoundedContinuousFunction‖ ≤
      ‖f‖ * |h| ^ (α : ℝ) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    have hd := f.holderWith.dist_le (slabSpatialShift (h • e0) p) p
    have hdist : dist (slabSpatialShift (h • e0) p) p = |h| := by
      rw [Subtype.dist_eq, dist_eq]
      simp [slabSpatialShift, dist_eq_norm, norm_smul, norm_e0]
    rw [hdist] at hd
    have hfn : (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ) ≤ ‖f‖ := by
      rw [← HolderSpace.coe_toBoundedContinuousFunction]; exact f.nnHolderNorm_le
    calc ‖(holderShiftL (h • e0) f - f).toBoundedContinuousFunction p‖
        = dist (f (slabSpatialShift (h • e0) p)) (f p) := by
          simp [HolderSpace.toBoundedContinuousFunction_apply, Real.dist_eq, Real.norm_eq_abs]
      _ ≤ (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ) * |h| ^ (α : ℝ) := hd
      _ ≤ ‖f‖ * |h| ^ (α : ℝ) := by gcongr
  have hsemi : (nnHolderNorm α
      ((holderShiftL (h • e0) f - f : HolderSpace α _ ℝ) : _ → ℝ) : ℝ) ≤ 2 * ‖f‖ := by
    have h1 : (nnHolderNorm α
        ((holderShiftL (h • e0) f - f : HolderSpace α _ ℝ) : _ → ℝ) : ℝ) ≤
        ‖holderShiftL (h • e0) f - f‖ := by
      rw [← HolderSpace.coe_toBoundedContinuousFunction]
      exact (holderShiftL (h • e0) f - f).nnHolderNorm_le
    have h2 : ‖holderShiftL (h • e0) f - f‖ ≤ ‖holderShiftL (h • e0) f‖ + ‖f‖ :=
      norm_sub_le _ _
    have h3 : ‖holderShiftL (h • e0) f‖ ≤ ‖f‖ := by
      simpa using (holderShiftL (h • e0)).le_of_opNorm_le (norm_holderShiftL_le (h • e0)) f
    linarith
  have hA : (nnHolderNorm α ((holderShiftL (h • e0) f - f : HolderSpace α _ ℝ) : _ → ℝ) : ℝ) ^
      ((β / α : ℝ≥0) : ℝ) ≤ (2 * ‖f‖) ^ ((β / α : ℝ≥0) : ℝ) :=
    Real.rpow_le_rpow (NNReal.coe_nonneg _) hsemi (NNReal.coe_nonneg _)
  have hB : (2 * ‖(holderShiftL (h • e0) f - f).toBoundedContinuousFunction‖) ^
      ((1 - β / α : ℝ≥0) : ℝ) ≤ (2 * (‖f‖ * |h| ^ (α : ℝ))) ^ ((1 - β / α : ℝ≥0) : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (NNReal.coe_nonneg _)
  exact add_le_add hsup (mul_le_mul hA hB (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (by positivity) _))

/-- Spatial difference-quotient convergence in lower-exponent Hölder space: if `f` has spatial
derivative `f'` in `HolderSpace α`, then `h⁻¹ • (shift_{h e0} f - f) → f'` in `HolderSpace β`
for every `β < α`. -/
theorem tendsto_holderLowerL_diffQuot {t₀ t₁ : ℝ} (hβα : β < α)
    (f f' : HolderSpace α (slab (E := E1) t₀ t₁) ℝ)
    (hf : ∀ (t : Icc t₀ t₁) (x : ℝ),
      HasDerivAt (fun y ↦ f (slabMk (coord1.symm y) t)) (f' (slabMk (coord1.symm x) t)) x) :
    Tendsto (fun h : ℝ ↦ holderLowerL hβα.le (h⁻¹ • (holderShiftL (h • e0) f - f) - f'))
      (𝓝[≠] 0) (𝓝 0) := by
  have hftc : ∀ (h : ℝ), h ≠ 0 → ∀ (p : slab (E := E1) t₀ t₁),
      h⁻¹ * (f (slabSpatialShift (h • e0) p) - f p) - f' p =
        ∫ θ in (0 : ℝ)..1, (f' (slabSpatialShift ((θ * h) • e0) p) - f' p) := by
    intro h hh p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    set r := coord1 x
    have hxr : coord1.symm r = x := coord1.symm_apply_apply x
    let φ : ℝ → ℝ := fun θ ↦ f (slabMk (coord1.symm (r + θ * h)) t)
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt φ (h * f' (slabSpatialShift ((θ * h) • e0) (slabMk x t))) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ r + s * h) h θ := by
        have h1 := (hasDerivAt_const θ r).add ((hasDerivAt_id θ).mul_const h)
        have h0 : 0 + 1 * h = h := by ring
        rw [h0] at h1
        exact h1
      have h1 := (hf t (r + θ * h)).comp θ hlin
      have hpt : coord1.symm (r + θ * h) = x + (θ * h) • e0 := by
        rw [map_add, hxr, coord1_symm_apply]
      have hmul : f' (slabMk (coord1.symm (r + θ * h)) t) * h =
          h * f' (slabSpatialShift ((θ * h) • e0) (slabMk x t)) := by
        rw [slabSpatialShift_slabMk, ← hpt, mul_comm]
      rw [hmul] at h1
      exact h1
    have hcont_d : Continuous (fun θ : ℝ ↦ f' (slabSpatialShift ((θ * h) • e0) (slabMk x t))) := by
      have hsm : Continuous (fun θ : ℝ ↦ slabMk (x + (θ * h) • e0) t) :=
        continuous_slabMk.comp ((continuous_const.add ((continuous_id.mul continuous_const).smul
          continuous_const)).prodMk continuous_const)
      have hfn : (fun θ : ℝ ↦ f' (slabSpatialShift ((θ * h) • e0) (slabMk x t))) =
          (f' : slab (E := E1) t₀ t₁ → ℝ) ∘ fun θ ↦ slabMk (x + (θ * h) • e0) t := by
        ext θ; simp [slabSpatialShift_slabMk]
      rw [hfn]
      exact f'.continuous.comp hsm
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul hcont_d).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hI
    have hφ1 : φ 1 = f (slabSpatialShift (h • e0) (slabMk x t)) := by
      dsimp [φ]
      rw [one_mul, map_add, hxr, coord1_symm_apply, slabSpatialShift_slabMk]
    have hφ0 : φ 0 = f (slabMk x t) := by
      dsimp [φ]
      rw [zero_mul, add_zero, hxr]
    rw [hφ1, hφ0] at hI
    rw [intervalIntegral.integral_sub (hcont_d.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    have hdiv : h⁻¹ * (f (slabSpatialShift (h • e0) (slabMk x t)) - f (slabMk x t)) =
        ∫ θ in (0 : ℝ)..1, f' (slabSpatialShift ((θ * h) • e0) (slabMk x t)) := by
      rw [← hI, inv_mul_cancel_left₀ hh]
    rw [hdiv]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
    ((tendsto_interp_bound hβα ‖f'‖).mono_left nhdsWithin_le_nhds)
  let g := h⁻¹ • (holderShiftL (h • e0) f - f) - f'
  refine (norm_holderLowerL_le_interpolate hβα g).trans ?_
  have hsup : ‖g.toBoundedContinuousFunction‖ ≤ ‖f'‖ * |h| ^ (α : ℝ) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    have hgp : g.toBoundedContinuousFunction p =
        ∫ θ in (0 : ℝ)..1, (f' (slabSpatialShift ((θ * h) • e0) p) - f' p) := by
      simpa [g, HolderSpace.toBoundedContinuousFunction_apply] using hftc h hh p
    rw [hgp]
    have hbd : ∀ θ ∈ uIoc (0 : ℝ) 1,
        ‖f' (slabSpatialShift ((θ * h) • e0) p) - f' p‖ ≤ ‖f'‖ * |h| ^ (α : ℝ) := fun θ hθ ↦ by
      rw [uIoc_of_le zero_le_one] at hθ
      have hd := f'.holderWith.dist_le (slabSpatialShift ((θ * h) • e0) p) p
      have hdist : dist (slabSpatialShift ((θ * h) • e0) p) p = |θ * h| := by
        rw [Subtype.dist_eq, dist_eq]
        simp [slabSpatialShift, dist_eq_norm, norm_smul, norm_e0]
      rw [hdist] at hd
      have hfn : (nnHolderNorm α (f' : slab (E := E1) t₀ t₁ → ℝ) : ℝ) ≤ ‖f'‖ := by
        rw [← HolderSpace.coe_toBoundedContinuousFunction]; exact f'.nnHolderNorm_le
      have hθh : |θ * h| ≤ |h| := by
        rw [abs_mul, abs_of_nonneg hθ.1.le]
        exact mul_le_of_le_one_left (abs_nonneg h) hθ.2
      calc ‖f' (slabSpatialShift ((θ * h) • e0) p) - f' p‖
          = dist (f' (slabSpatialShift ((θ * h) • e0) p)) (f' p) := by
            simp [Real.dist_eq, Real.norm_eq_abs]
        _ ≤ (nnHolderNorm α (f' : slab (E := E1) t₀ t₁ → ℝ) : ℝ) * |θ * h| ^ (α : ℝ) := hd
        _ ≤ ‖f'‖ * |h| ^ (α : ℝ) := by gcongr
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hsemi : (nnHolderNorm α (g : slab (E := E1) t₀ t₁ → ℝ) : ℝ) ≤ 2 * ‖f'‖ := by
    have hq_int : ∀ p, IntervalIntegrable
        (fun θ : ℝ ↦ f' (slabSpatialShift ((θ * h) • e0) p) - f' p) volume 0 1 := fun p ↦ by
      obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
      have hsm : Continuous (fun θ : ℝ ↦ slabMk (x + (θ * h) • e0) t) :=
        continuous_slabMk.comp ((continuous_const.add ((continuous_id.mul continuous_const).smul
          continuous_const)).prodMk continuous_const)
      have hc : Continuous (fun θ : ℝ ↦ f' (slabSpatialShift ((θ * h) • e0) (slabMk x t)) -
          f' (slabMk x t)) := by
        have hfn : (fun θ : ℝ ↦ f' (slabSpatialShift ((θ * h) • e0) (slabMk x t)) -
            f' (slabMk x t)) = fun θ ↦ f' (slabMk (x + (θ * h) • e0) t) - f' (slabMk x t) := by
          ext θ; simp [slabSpatialShift_slabMk]
        rw [hfn]
        exact (f'.continuous.comp hsm).sub continuous_const
      exact hc.intervalIntegrable 0 1
    have hq_hold : ∀ θ ∈ uIoc (0 : ℝ) 1,
        HolderWith (2 * nnHolderNorm α (f' : slab (E := E1) t₀ t₁ → ℝ)) α
          (fun p ↦ f' (slabSpatialShift ((θ * h) • e0) p) - f' p) := fun θ _ p q ↦ by
      rw [edist_dist, edist_dist]
      have h1 := f'.holderWith.dist_le
        (slabSpatialShift ((θ * h) • e0) p) (slabSpatialShift ((θ * h) • e0) q)
      have hd_sh : dist (slabSpatialShift ((θ * h) • e0) p) (slabSpatialShift ((θ * h) • e0) q) ≤
          dist p q := by
        simpa using (lipschitzWith_slabSpatialShift ((θ * h) • e0)).dist_le_mul p q
      have h1' : dist (f' (slabSpatialShift ((θ * h) • e0) p))
          (f' (slabSpatialShift ((θ * h) • e0) q)) ≤
          (nnHolderNorm α (f' : slab (E := E1) t₀ t₁ → ℝ) : ℝ) * dist p q ^ (α : ℝ) :=
        h1.trans (by gcongr)
      have h2 := f'.holderWith.dist_le p q
      have htri : dist (f' (slabSpatialShift ((θ * h) • e0) p) - f' p)
          (f' (slabSpatialShift ((θ * h) • e0) q) - f' q) ≤
          ((2 * nnHolderNorm α (f' : slab (E := E1) t₀ t₁ → ℝ) : ℝ≥0) : ℝ) *
            dist p q ^ (α : ℝ) := by
        have hle := dist_sub_sub_le (f' (slabSpatialShift ((θ * h) • e0) p)) (f' p)
          (f' (slabSpatialShift ((θ * h) • e0) q)) (f' q)
        rw [NNReal.coe_mul, NNReal.coe_ofNat]
        linarith
      rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      exact ENNReal.ofReal_le_ofReal htri
    have hH := holderWith_intervalIntegral
      (fun θ p ↦ f' (slabSpatialShift ((θ * h) • e0) p) - f' p)
      (2 * nnHolderNorm α (f' : slab (E := E1) t₀ t₁ → ℝ)) α hq_int hq_hold
    have h1 : ‖(1 : ℝ) - 0‖₊ = 1 := by simp
    rw [h1, one_mul] at hH
    have hgeq : (g : slab (E := E1) t₀ t₁ → ℝ) =
        fun p ↦ ∫ θ in (0 : ℝ)..1, (f' (slabSpatialShift ((θ * h) • e0) p) - f' p) := by
      ext p; simpa [g] using hftc h hh p
    rw [hgeq]
    have hfn : (nnHolderNorm α (f' : slab (E := E1) t₀ t₁ → ℝ) : ℝ) ≤ ‖f'‖ := by
      rw [← HolderSpace.coe_toBoundedContinuousFunction]; exact f'.nnHolderNorm_le
    have hle : (nnHolderNorm α (fun p ↦ ∫ θ in (0 : ℝ)..1,
        (f' (slabSpatialShift ((θ * h) • e0) p) - f' p)) : ℝ) ≤
        ((2 * nnHolderNorm α (f' : slab (E := E1) t₀ t₁ → ℝ) : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.2 hH.nnholderNorm_le
    rw [NNReal.coe_mul, NNReal.coe_ofNat] at hle
    linarith
  have hA : (nnHolderNorm α (g : slab (E := E1) t₀ t₁ → ℝ) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) ≤
      (2 * ‖f'‖) ^ ((β / α : ℝ≥0) : ℝ) :=
    Real.rpow_le_rpow (NNReal.coe_nonneg _) hsemi (NNReal.coe_nonneg _)
  have hB : (2 * ‖g.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) ≤
      (2 * (‖f'‖ * |h| ^ (α : ℝ))) ^ ((1 - β / α : ℝ≥0) : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (NNReal.coe_nonneg _)
  exact add_le_add hsup (mul_le_mul hA hB (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (by positivity) _))

private lemma iteratedDeriv_sub_of_contDiff {f g : ℝ → ℝ} {i : ℕ}
    (hf : ContDiff ℝ i f) (hg : ContDiff ℝ i g) (x : ℝ) :
    iteratedDeriv i (fun y ↦ f y - g y) x = iteratedDeriv i f x - iteratedDeriv i g x := by
  have h := iteratedDerivWithin_sub (s := univ) (x := x) (n := i) (f := f) (g := g)
    (mem_univ x) uniqueDiffOn_univ (hf.contDiffOn.contDiffWithinAt (mem_univ x))
    (hg.contDiffOn.contDiffWithinAt (mem_univ x))
  simpa [iteratedDerivWithin_univ, Pi.sub_def] using h

private lemma iteratedDeriv_comp_add_const_real (i : ℕ) (g : ℝ → ℝ) (h x : ℝ) :
    iteratedDeriv i (fun y ↦ g (y + h)) x = iteratedDeriv i g (x + h) := by
  have h1 := congr_fun (iteratedDerivWithin_comp_add_const (s := univ) (n := i) (f := g) h) x
  simpa [iteratedDerivWithin_univ] using h1

/-- Convergence of spatial difference quotients in `CkHolderSpace 2 β E1 ℝ` for a `C⁵` real
function with bounded derivatives through order 5. -/
theorem tendsto_ckHolder2_diffQuot (hβ : β ≤ 1) (g : ℝ → ℝ) (hg : ContDiff ℝ 5 g)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ≤ 5, ∀ x, |iteratedDeriv i g x| ≤ M)
    (g_ck : CkHolderSpace 2 β E1 ℝ) (hg_ck : ∀ x, g_ck x = g (coord1 x))
    (g'_ck : CkHolderSpace 2 β E1 ℝ) (hg'_ck : ∀ x, g'_ck x = deriv g (coord1 x))
    (shift_ck : ℝ → CkHolderSpace 2 β E1 ℝ)
    (hshift_ck : ∀ h x, shift_ck h x = g (coord1 x + h)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (shift_ck h - g_ck) - g'_ck) (𝓝[≠] 0) (𝓝 0) := by
  have hdiff_bd : ∀ h : ℝ, h ≠ 0 →
      ‖h⁻¹ • (shift_ck h - g_ck) - g'_ck‖ ≤ 5 * (M * |h|) := by
    intro h hh
    let d : ℝ → ℝ := fun x ↦ h⁻¹ * (g (x + h) - g x) - deriv g x
    have hg' : ContDiff ℝ 3 (deriv g) := (hg.of_le (by norm_num)).deriv'
    have hd_cd : ContDiff ℝ 3 d := by
      have h1 : ContDiff ℝ 3 (fun x ↦ g (x + h)) :=
        (hg.of_le (by norm_num)).comp (contDiff_id.add contDiff_const)
      exact ((contDiff_const (c := h⁻¹)).mul (h1.sub (hg.of_le (by norm_num)))).sub hg'
    have hd_iter : ∀ i ≤ 3, ∀ x, |iteratedDeriv i d x| ≤ M * |h| := by
      intro i hi x
      have hid : iteratedDeriv i d x =
          h⁻¹ * (iteratedDeriv i g (x + h) - iteratedDeriv i g x) -
            iteratedDeriv (i + 1) g x := by
        have hgi : ContDiff ℝ i g := hg.of_le (by exact_mod_cast (by omega : i ≤ 5))
        have hgi' : ContDiff ℝ i (deriv g) := hg'.of_le (by exact_mod_cast hi)
        have hshift_cd : ContDiff ℝ i (fun y ↦ g (y + h)) :=
          hgi.comp (contDiff_id.add contDiff_const)
        have hsub : iteratedDeriv i (fun y ↦ g (y + h) - g y) x =
            iteratedDeriv i g (x + h) - iteratedDeriv i g x := by
          rw [iteratedDeriv_sub_of_contDiff hshift_cd hgi x,
            iteratedDeriv_comp_add_const_real]
        have hmul : iteratedDeriv i (fun y ↦ h⁻¹ * (g (y + h) - g y)) x =
            h⁻¹ * (iteratedDeriv i g (x + h) - iteratedDeriv i g x) := by
          rw [iteratedDeriv_const_mul_field, hsub]
        have htop := iteratedDeriv_sub_of_contDiff
          ((contDiff_const (c := h⁻¹)).mul (hshift_cd.sub hgi)) hgi' x
        rw [hmul, ← iteratedDeriv_succ'] at htop
        exact htop
      rw [hid]
      have hgi1 : ContDiff ℝ 2 (iteratedDeriv i g) := by
        rw [iteratedDeriv_eq_iterate]
        have hle : ((2 + i : ℕ) : ℕ∞ω) ≤ 5 := by exact_mod_cast (by omega : 2 + i ≤ 5)
        exact (hg.of_le hle).iterate_deriv' 2 i
      have hd1 : ContDiff ℝ 1 (deriv (iteratedDeriv i g)) := hgi1.deriv'
      have hlip : ∀ s ∈ uIcc x (x + h),
          |deriv (iteratedDeriv i g) s - deriv (iteratedDeriv i g) x| ≤ M * |h| := fun s hs ↦ by
        have hfl : LipschitzWith ⟨M, hM⟩ (deriv (iteratedDeriv i g)) :=
          lipschitzWith_of_nnNorm_deriv_le (hd1.differentiable one_ne_zero) fun z ↦ by
            have hbound := hb (i + 2) (by omega) z
            rw [iteratedDeriv_succ, iteratedDeriv_succ] at hbound
            exact_mod_cast hbound
        have hsx : |s - x| ≤ |h| := by
          rcases le_or_gt 0 h with hh0 | hh0
          · rw [uIcc_of_le (by linarith)] at hs
            rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg hh0]; linarith [hs.2]
          · rw [uIcc_of_ge (by linarith)] at hs
            rw [abs_of_nonpos (by linarith [hs.2]), abs_of_neg hh0]; linarith [hs.1]
        have h1 := hfl.dist_le_mul s x
        rw [Real.dist_eq, Real.dist_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hsx hM)
      have hftc : iteratedDeriv i g (x + h) - iteratedDeriv i g x =
          ∫ s in x..(x + h), deriv (iteratedDeriv i g) s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ (hgi1.differentiable (by norm_num) s).hasDerivAt)
          (hd1.continuous.intervalIntegrable _ _)).symm
      rw [hftc]
      have hconst : iteratedDeriv (i + 1) g x =
          h⁻¹ * ∫ _s in x..(x + h), deriv (iteratedDeriv i g) x := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
          inv_mul_cancel_left₀ hh, iteratedDeriv_succ]
      rw [hconst, ← mul_sub, ← intervalIntegral.integral_sub
        (hd1.continuous.intervalIntegrable _ _) intervalIntegrable_const, abs_mul, abs_inv]
      have hbd : ∀ s ∈ uIoc x (x + h),
          ‖deriv (iteratedDeriv i g) s - deriv (iteratedDeriv i g) x‖ ≤ M * |h| := fun s hs ↦ by
        simpa [Real.norm_eq_abs] using hlip s (uIoc_subset_uIcc hs)
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, add_sub_cancel_left] at hint
      calc |h|⁻¹ * |∫ s in x..(x + h), (deriv (iteratedDeriv i g) s - deriv (iteratedDeriv i g) x)|
          ≤ |h|⁻¹ * (M * |h| * |h|) := by gcongr
        _ = M * |h| := by field_simp [abs_ne_zero.2 hh]
    have heq : h⁻¹ • (shift_ck h - g_ck) - g'_ck =
        ckHolder2OfBoundedC3 hβ d hd_cd (mul_nonneg hM (abs_nonneg h)) hd_iter := by
      ext x
      have hcoe : ∀ (a b : CkHolderSpace 2 β E1 ℝ), (a - b) x = a x - b x := fun a b ↦ by
        rw [sub_eq_add_neg, ← neg_one_smul ℝ b, CkHolderSpace.coe_add, Pi.add_apply,
          CkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hcoe, CkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul, hcoe,
        ckHolder2OfBoundedC3_apply, hg_ck, hg'_ck, hshift_ck]
    rw [heq]
    exact norm_ckHolder2OfBoundedC3_le hβ d hd_cd (mul_nonneg hM (abs_nonneg h)) hd_iter
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall hdiff_bd) ?_
  have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 0) (𝓝 0) := by
    simpa [abs_zero] using (continuous_abs (G := ℝ)).tendsto (0 : ℝ)
  have hlim : Tendsto (fun h : ℝ ↦ 5 * (M * |h|)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (5 : ℝ))).mul
      ((tendsto_const_nhds (x := M)).mul habs0)
  exact hlim.mono_left nhdsWithin_le_nhds

end ExponentLoweringAndShifts

end CompressibleNavierStokes

end
