/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SmoothHodgeInvert
public import PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth `K`-Bi-Invariant Kernel and Three-Fold Cocycle Smoothing

This module builds on `SmoothHodgeInvert` and `BochnerCocycleSmooth` (under standard Lean axioms)
to construct:
1. A smooth, compactly supported, `K`-bi-invariant probability kernel `symBump μ` on `SL(N, 𝕜)`
   (`𝕜 = ℝ` or `ℂ`) built from `symFrob A = ‖Aᴴ * A - 1‖_F²`, satisfying
   `leftDiff K (symBump μ) = 0` for `K ∈ 𝔨` and
   `leftDiff X (leftDiff Y (symBump μ)) = leftDiff Y (leftDiff X (symBump μ))` for `X, Y ∈ 𝔭`.
2. Compactly supported parametric Bochner integral continuity (`compact_int_cont`) and
   differentiation (`compact_int_deriv`).
3. Three-fold `K`-bi-invariant smoothing `smoothCocycle μ ρ γ` of any continuous normalized unitary
   `2`-cocycle `γ`, with explicit continuous `G`-equivariant homotopy `smoothHomotopy μ ρ γ`,
   left-translation shift formula, right-`K`-invariance in all three slots, `G`-equivariance,
   homogeneous `2`-cocycle identity, and diagonal vanishing.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SmoothKernelCocycle

/-! ### 1. Smooth `K`-Bi-Invariant Probability Kernel `symBump` -/

private theorem cont_sl_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ g.1) :=
  continuous_subtype_val

private theorem unit_mul_star {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {k : Matrix.SpecialLinearGroup (Fin N) 𝕜} (hk : k.1ᴴ * k.1 = 1) :
    k.1 * k.1ᴴ = 1 ∧ k⁻¹.1 = k.1ᴴ := by
  have hmul : k.1 * k⁻¹.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hinv : k⁻¹.1 = k.1ᴴ := by
    calc k⁻¹.1 = (k.1ᴴ * k.1) * k⁻¹.1 := by rw [hk, Matrix.one_mul]
      _ = k.1ᴴ * (k.1 * k⁻¹.1) := Matrix.mul_assoc _ _ _
      _ = k.1ᴴ := by rw [hmul, Matrix.mul_one]
  exact ⟨hinv ▸ hmul, hinv⟩

/-- `K`-bi-invariant Frobenius distance `‖Aᴴ * A - 1‖_F²` (`\label{def:gs-skc-bump}`). -/
@[expose]
def symFrob {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (A : Matrix (Fin N) (Fin N) 𝕜) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖(Aᴴ * A - 1) i j‖ ^ 2

/-- Evaluation of `symFrob` at the identity matrix (`\label{def:gs-skc-bump}`). -/
@[scoped simp]
theorem symFrob_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    symFrob (1 : Matrix (Fin N) (Fin N) 𝕜) = 0 := by
  unfold symFrob
  simp

private theorem contDiff_entry {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (i j : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A i j) := by
  let L : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] 𝕜 :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcont : Continuous L := (continuous_apply j).comp (continuous_apply i)
  exact (ContinuousLinearMap.mk L hcont).contDiff

/-- Smoothness (`C^∞`) of `symFrob` on `Matrix (Fin N) (Fin N) 𝕜`
(`\label{def:gs-skc-bump}`). -/
theorem contDiff_symFrob {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (symFrob (𝕜 := 𝕜) (N := N)) := by
  have hnorm_sq : ContDiff ℝ (⊤ : ℕ∞) (fun z : 𝕜 ↦ ‖z‖ ^ 2) := by
    have hfun : (fun z : 𝕜 ↦ ‖z‖ ^ 2) = fun z ↦ RCLike.re z ^ 2 + RCLike.im z ^ 2 :=
      funext fun z ↦ by
        rw [← RCLike.normSq_eq_def', RCLike.normSq_apply]
        ring
    rw [hfun]
    exact ((RCLike.reCLM (K := 𝕜)).contDiff.pow 2).add ((RCLike.imCLM (K := 𝕜)).contDiff.pow 2)
  have hgram : ∀ i j : Fin N,
      ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ (Aᴴ * A - 1) i j) := fun i j ↦ by
    have hfun : (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ (Aᴴ * A - 1) i j) =
        fun A ↦ (∑ m : Fin N, RCLike.conjCLE (K := 𝕜) (A m i) * A m j) -
          (1 : Matrix (Fin N) (Fin N) 𝕜) i j := funext fun A ↦ by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    rw [hfun]
    refine (ContDiff.sum fun m _ ↦ ?_).sub contDiff_const
    exact ((RCLike.conjCLE (K := 𝕜)).contDiff.comp (contDiff_entry m i)).mul (contDiff_entry m j)
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ hnorm_sq.comp (hgram i j)

/-- Left `K`-invariance of `symFrob` (`\label{def:gs-skc-bump}`). -/
theorem symFrob_left_unit {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {k : Matrix.SpecialLinearGroup (Fin N) 𝕜} (hk : k.1ᴴ * k.1 = 1)
    (A : Matrix (Fin N) (Fin N) 𝕜) :
    symFrob (k.1 * A) = symFrob A := by
  unfold symFrob
  have h : (k.1 * A)ᴴ * (k.1 * A) = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k.1ᴴ k.1 A, hk,
      Matrix.one_mul]
  rw [h]

/-- Right `K`-invariance of `symFrob` (`\label{def:gs-skc-bump}`). -/
theorem symFrob_right_unit {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {k : Matrix.SpecialLinearGroup (Fin N) 𝕜} (hk : k.1ᴴ * k.1 = 1)
    (A : Matrix (Fin N) (Fin N) 𝕜) :
    symFrob (A * k.1) = symFrob A := by
  have hk_mul : k.1 * k.1ᴴ = 1 := (unit_mul_star hk).1
  have hdiff : (A * k.1)ᴴ * (A * k.1) - 1 = k.1ᴴ * (Aᴴ * A - 1) * k.1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc k.1ᴴ Aᴴ (A * k.1), hk]
    simp only [Matrix.mul_assoc]
  have hsum : ∀ M : Matrix (Fin N) (Fin N) 𝕜,
      (∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2) = RCLike.re (Mᴴ * M).trace := fun M ↦
    (re_trace_star M).symm
  unfold symFrob
  rw [hdiff, hsum, hsum]
  have htr : ((k.1ᴴ * (Aᴴ * A - 1) * k.1)ᴴ * (k.1ᴴ * (Aᴴ * A - 1) * k.1)).trace =
      ((Aᴴ * A - 1)ᴴ * (Aᴴ * A - 1)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hmul : k.1ᴴ * ((Aᴴ * A - 1)ᴴ * k.1) * (k.1ᴴ * (Aᴴ * A - 1) * k.1) =
        k.1ᴴ * ((Aᴴ * A - 1)ᴴ * (Aᴴ * A - 1)) * k.1 := by
      calc k.1ᴴ * ((Aᴴ * A - 1)ᴴ * k.1) * (k.1ᴴ * (Aᴴ * A - 1) * k.1)
          = k.1ᴴ * (Aᴴ * A - 1)ᴴ * (k.1 * k.1ᴴ) * (Aᴴ * A - 1) * k.1 := by
              simp only [Matrix.mul_assoc]
        _ = k.1ᴴ * ((Aᴴ * A - 1)ᴴ * (Aᴴ * A - 1)) * k.1 := by
              rw [hk_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hk_mul, Matrix.one_mul]
  rw [htr]

private theorem compact_symFrob_le {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (R : ℝ) :
    IsCompact { g : Matrix.SpecialLinearGroup (Fin N) 𝕜 | symFrob g.1 ≤ R } := by
  have hclosed_sl : IsClosed { A : Matrix (Fin N) (Fin N) 𝕜 | A.det = 1 } :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hemb : Topology.IsClosedEmbedding
      (Subtype.val : Matrix.SpecialLinearGroup (Fin N) 𝕜 → Matrix (Fin N) (Fin N) 𝕜) :=
    hclosed_sl.isClosedEmbedding_subtypeVal
  have hclosed_set : IsClosed { A : Matrix (Fin N) (Fin N) 𝕜 | symFrob A ≤ R } :=
    isClosed_le contDiff_symFrob.continuous continuous_const
  let M : ℝ := Real.sqrt (1 + Real.sqrt (max R 0))
  let B : Set (Matrix (Fin N) (Fin N) 𝕜) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : 𝕜) M
  have hB_comp : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 _
  have hsub : { A : Matrix (Fin N) (Fin N) 𝕜 | symFrob A ≤ R } ⊆ B := fun A hA i _ j _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hterm : ‖(Aᴴ * A - 1) j j‖ ^ 2 ≤ symFrob A := by
      have h1 : ‖(Aᴴ * A - 1) j j‖ ^ 2 ≤ ∑ b : Fin N, ‖(Aᴴ * A - 1) j b‖ ^ 2 :=
        Finset.single_le_sum (f := fun b : Fin N ↦ ‖(Aᴴ * A - 1) j b‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ b : Fin N, ‖(Aᴴ * A - 1) j b‖ ^ 2) ≤
          ∑ a : Fin N, ∑ b : Fin N, ‖(Aᴴ * A - 1) a b‖ ^ 2 :=
        Finset.single_le_sum (f := fun a : Fin N ↦ ∑ b : Fin N, ‖(Aᴴ * A - 1) a b‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact h1.trans h2
    have hdiag_norm : ‖(Aᴴ * A - 1) j j‖ ≤ Real.sqrt (max R 0) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hterm.trans (hA.trans (le_max_left R 0)))
    have hdiag_eq : (Aᴴ * A - 1) j j = (((∑ m : Fin N, ‖A m j‖ ^ 2) - 1 : ℝ) : 𝕜) := by
      rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]
    have habs : |(∑ m : Fin N, ‖A m j‖ ^ 2) - 1| ≤ Real.sqrt (max R 0) := by
      rw [hdiag_eq, RCLike.norm_ofReal] at hdiag_norm
      exact hdiag_norm
    have hsum_le : ∑ m : Fin N, ‖A m j‖ ^ 2 ≤ 1 + Real.sqrt (max R 0) := by
      linarith [(abs_le.mp habs).2]
    have hsq_le : ‖A i j‖ ^ 2 ≤ 1 + Real.sqrt (max R 0) :=
      (Finset.single_le_sum (f := fun m : Fin N ↦ ‖A m j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum_le
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_le
  exact hemb.isCompact_preimage (hB_comp.of_isClosed_subset hclosed_set hsub)

private theorem rawSym_integral_pos {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure] :
    0 < ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      Real.smoothTransition (2 - 2 * symFrob g.1) ∂μ := by
  have hcont : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      Real.smoothTransition (2 - 2 * symFrob g.1)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp
      (continuous_const.sub (continuous_const.mul (contDiff_symFrob.continuous.comp cont_sl_val)))
  have hsupp : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      Real.smoothTransition (2 - 2 * symFrob g.1)) := by
    refine HasCompactSupport.of_support_subset_isCompact (compact_symFrob_le 1) fun g hg ↦ ?_
    by_contra hgt
    change ¬ symFrob g.1 ≤ 1 at hgt
    have hle : 2 - 2 * symFrob g.1 ≤ 0 := by linarith [lt_of_not_ge hgt]
    exact hg (Real.smoothTransition.zero_of_nonpos hle)
  have hnn : 0 ≤ fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      Real.smoothTransition (2 - 2 * symFrob g.1) := fun _ ↦ Real.smoothTransition.nonneg _
  have hne :
      Real.smoothTransition (2 - 2 * symFrob (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜).1) ≠ 0 := by
    change Real.smoothTransition (2 - 2 * symFrob (1 : Matrix (Fin N) (Fin N) 𝕜)) ≠ 0
    rw [symFrob_one, mul_zero, sub_zero, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp hnn hne

/-- Normalized smooth compactly supported `K`-bi-invariant probability kernel on `SL(N, 𝕜)`
(`\label{def:gs-skc-bump}`). -/
@[expose]
def symBump {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (A : Matrix (Fin N) (Fin N) 𝕜) : ℝ :=
  (∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      Real.smoothTransition (2 - 2 * symFrob g.1) ∂μ)⁻¹ *
    Real.smoothTransition (2 - 2 * symFrob A)

/-- Smoothness (`C^∞`) of `symBump μ` (`\label{def:gs-skc-bump}`). -/
theorem contDiff_symBump {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) :
    ContDiff ℝ (⊤ : ℕ∞) (symBump μ) := by
  unfold symBump
  exact contDiff_const.mul ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_symFrob)))

/-- Compact support of `symBump μ` on `SL(N, 𝕜)` (`\label{def:gs-skc-bump}`). -/
theorem compact_symBump {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) :
    HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ g.1) := by
  refine HasCompactSupport.of_support_subset_isCompact (compact_symFrob_le 1) fun g hg ↦ ?_
  by_contra hgt
  change ¬ symFrob g.1 ≤ 1 at hgt
  have hle : 2 - 2 * symFrob g.1 ≤ 0 := by linarith [lt_of_not_ge hgt]
  exact hg (by
    change symBump μ g.1 = 0
    unfold symBump
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero])

/-- Unit Haar integral of `symBump μ` (`\label{def:gs-skc-bump}`). -/
theorem integral_symBump {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure] :
    ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, symBump μ g.1 ∂μ = 1 := by
  unfold symBump
  rw [integral_const_mul, inv_mul_cancel₀ (rawSym_integral_pos μ).ne']

/-- Left `K`-invariance of `symBump μ` (`\label{def:gs-skc-bump}`). -/
theorem symBump_left_unit {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    {k : Matrix.SpecialLinearGroup (Fin N) 𝕜} (hk : k.1ᴴ * k.1 = 1)
    (A : Matrix (Fin N) (Fin N) 𝕜) :
    symBump μ (k.1 * A) = symBump μ A := by
  unfold symBump
  rw [symFrob_left_unit hk A]

/-- Right `K`-invariance of `symBump μ` (`\label{def:gs-skc-bump}`). -/
theorem symBump_right_unit {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    {k : Matrix.SpecialLinearGroup (Fin N) 𝕜} (hk : k.1ᴴ * k.1 = 1)
    (A : Matrix (Fin N) (Fin N) 𝕜) :
    symBump μ (A * k.1) = symBump μ A := by
  unfold symBump
  rw [symFrob_right_unit hk A]

/-- Every `K ∈ 𝔨` annihilates `symBump μ` under `leftDiff` (`\label{prop:gs-skc-diff}`). -/
theorem leftDiff_skew_bump {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (K : SkewLie 𝕜 N) (A : Matrix (Fin N) (Fin N) 𝕜) :
    leftDiff K.val (symBump μ) A = 0 := by
  have hconst : (fun s : ℝ ↦ symBump μ (NormedSpace.exp (s • (-K.val)) * A)) =
      fun _ ↦ symBump μ A := funext fun s ↦ by
    have hk := unitary_slExp ((-s) • K)
    have hval : ((-s) • K).val = s • (-K.val) := by
      rw [SkewLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), neg_smul, smul_neg]
    have h1 : symBump μ ((slExp ((-s) • K).val ((-s) • K).tr).1 * A) = symBump μ A :=
      symBump_left_unit μ hk A
    simpa only [slExp_val, hval] using h1
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-K.val)) * A)
      ((-K.val) * A) 0 := by
    have h0 := (hasDerivAt_exp_smul_const (-K.val) (0 : ℝ)).mul_const A
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at h0
    exact h0
  have hA0 : NormedSpace.exp ((0 : ℝ) • (-K.val)) * A = A := by
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
  have hdf : HasFDerivAt (symBump μ)
      (fderiv ℝ (symBump μ) (NormedSpace.exp ((0 : ℝ) • (-K.val)) * A))
      (NormedSpace.exp ((0 : ℝ) • (-K.val)) * A) :=
    ((contDiff_symBump μ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hdf.comp_hasDerivAt (0 : ℝ) hexp
  rw [hA0] at hcomp
  have hzero : HasDerivAt (fun s : ℝ ↦ symBump μ (NormedSpace.exp (s • (-K.val)) * A)) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const 0 (symBump μ A)
  have heq := hcomp.unique hzero
  rw [Matrix.neg_mul] at heq
  change -fderiv ℝ (symBump μ) A (K.val * A) = 0
  have hneg : fderiv ℝ (symBump μ) A (-(K.val * A)) = -fderiv ℝ (symBump μ) A (K.val * A) :=
    map_neg (fderiv ℝ (symBump μ) A) (K.val * A)
  rw [← hneg]
  exact heq

/-- Commutativity of second `𝔭`-derivatives on `symBump μ` (`\label{prop:gs-skc-diff}`). -/
theorem leftDiff_sym_comm {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (X Y : SymLie 𝕜 N) (A : Matrix (Fin N) (Fin N) 𝕜) :
    leftDiff X.val (leftDiff Y.val (symBump μ)) A =
      leftDiff Y.val (leftDiff X.val (symBump μ)) A := by
  have hbr := leftDiff_bracket X.val Y.val (contDiff_symBump μ) A
  have h0 : leftDiff (X.val * Y.val - Y.val * X.val) (symBump μ) A = 0 :=
    leftDiff_skew_bump μ (bracketPP X Y) A
  linarith

/-- Conjugation law for `leftDiff` on `symBump μ` under unitary `k ∈ K`
(`\label{prop:gs-skc-diff}`). -/
theorem leftDiff_conj_bump {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    {k : Matrix.SpecialLinearGroup (Fin N) 𝕜} (hk : k.1ᴴ * k.1 = 1)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) (v : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    leftDiff Y (symBump μ) (k⁻¹ * v).1 =
      leftDiff (k.1 * Y * k.1ᴴ) (symBump μ) v.1 := by
  have hk_inv : k⁻¹.1 = k.1ᴴ := (unit_mul_star hk).2
  have htr : (k.1 * Y * k.1ᴴ).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hk, Matrix.one_mul, hY]
  have hfun : (fun s : ℝ ↦
      symBump μ (slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * (k⁻¹ * v)).1) =
      fun s ↦ symBump μ (slExp ((-s) • (k.1 * Y * k.1ᴴ))
        (by rw [Matrix.trace_smul, htr, smul_zero]) * v).1 := funext fun s ↦ by
    have h1 := symBump_left_unit μ hk
      ((slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * (k⁻¹ * v)).1)
    rw [← h1]
    congr 1
    have hconj := congrArg Subtype.val
      (slExp_conj k ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]))
    have hmat : k.1 * (slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * (k⁻¹ * v)).1 =
        (k * slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * k⁻¹).1 * v.1 := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rw [hmat, hconj, slExp_val, Matrix.SpecialLinearGroup.coe_mul, slExp_val]
    congr 2
    rw [hk_inv, Matrix.mul_smul, Matrix.smul_mul]
  have hd1 := hasDerivAt_leftDiff Y hY (contDiff_symBump μ) (k⁻¹ * v) 0
  have hd2 := hasDerivAt_leftDiff (k.1 * Y * k.1ᴴ) htr (contDiff_symBump μ) v 0
  have h01 : slExp ((-(0 : ℝ)) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * (k⁻¹ * v) =
      k⁻¹ * v := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, neg_zero, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mul]
  have h02 : slExp ((-(0 : ℝ)) • (k.1 * Y * k.1ᴴ))
      (by rw [Matrix.trace_smul, htr, smul_zero]) * v = v := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, neg_zero, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mul]
  rw [h01] at hd1
  rw [h02] at hd2
  rw [hfun] at hd1
  exact hd1.unique hd2

/-! ### 2. Compactly Supported Parametric Bochner Integrals -/

/-- Product of locally finite measures is locally finite (`\label{prop:gs-skc-int}`). -/
scoped instance prod_finite_compacts {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] :
    IsFiniteMeasureOnCompacts (μ.prod ν) := by
  refine ⟨fun K hK ↦ ?_⟩
  have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) := fun p hp ↦
    ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  have h1 : (μ.prod ν) K ≤ (μ.prod ν) ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) := measure_mono hsub
  rw [Measure.prod_prod] at h1
  exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top (hK.image continuous_fst).measure_lt_top
    (hK.image continuous_snd).measure_lt_top)

/-- Continuity of a compactly supported parametric Bochner integral
(`\label{prop:gs-skc-int}`). -/
theorem compact_int_cont {X Y W : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : X → Y → W} (hF : Continuous (Function.uncurry F))
    (hsupp : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ∃ K : Set Y, IsCompact K ∧
      ∀ x ∈ U, ∀ y ∉ K, F x y = 0) :
    Continuous (fun x ↦ ∫ y, F x y ∂ν) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨U, hU, K, hK, hzero⟩ := hsupp x₀
  have hbd : ∀ y : Y, ∃ V ∈ 𝓝 x₀, ∃ O ∈ 𝓝 y, ∃ M : ℝ, ∀ x ∈ V, ∀ z ∈ O, ‖F x z‖ ≤ M :=
    fun y ↦ by
      have hmem : { p : X × Y | ‖Function.uncurry F p‖ < ‖F x₀ y‖ + 1 } ∈ 𝓝 (x₀, y) :=
        (isOpen_lt hF.norm continuous_const).mem_nhds
          (show ‖F x₀ y‖ < ‖F x₀ y‖ + 1 by linarith)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨V, hV, O, hO, hVO⟩ := hmem
      exact ⟨V, hV, O, hO, ‖F x₀ y‖ + 1,
        fun x hx z hz ↦ (show ‖F x z‖ < ‖F x₀ y‖ + 1 from hVO (Set.mk_mem_prod hx hz)).le⟩
  choose V hV O hO M hM using hbd
  have hcov : K ⊆ ⋃ y : Y, interior (O y) := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hO y)⟩
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun y : Y ↦ interior (O y))
    (fun _ ↦ isOpen_interior) hcov
  let W₀ : Set X := U ∩ ⋂ y ∈ t, V y
  have hW₀ : W₀ ∈ 𝓝 x₀ := Filter.inter_mem hU
    ((Filter.biInter_finset_mem t).mpr fun y _ ↦ hV y)
  let B : ℝ := ∑ y ∈ t, max 0 (M y)
  have hbound : ∀ x ∈ W₀, ∀ y : Y, ‖F x y‖ ≤ K.indicator (fun _ ↦ B) y := fun x hx y ↦ by
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
      have hy_u := ht_cov hy
      simp only [Set.mem_iUnion] at hy_u
      obtain ⟨y₀, hy₀t, hy₀O⟩ := hy_u
      have hxV : x ∈ V y₀ := by
        have h := hx.2
        simp only [Set.mem_iInter] at h
        exact h y₀ hy₀t
      have hle : ‖F x y‖ ≤ max 0 (M y₀) :=
        (hM y₀ x hxV y (interior_subset hy₀O)).trans (le_max_right _ _)
      exact hle.trans (Finset.single_le_sum (f := fun z : Y ↦ max 0 (M z))
        (fun _ _ ↦ le_max_left _ _) hy₀t)
    · rw [Set.indicator_of_notMem hy, hzero x hx.1 y hy, norm_zero]
  have hint_B : Integrable (K.indicator (fun _ ↦ B)) ν :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine continuousAt_of_dominated (bound := K.indicator (fun _ ↦ B)) ?_ ?_ hint_B ?_
  · filter_upwards with x
    exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hW₀] with x hx
    exact .of_forall fun y ↦ hbound x hx y
  · exact .of_forall fun y ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Differentiation under a compactly supported parametric Bochner integral
(`\label{prop:gs-skc-int}`). -/
theorem compact_int_deriv {Y W : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F F' : ℝ → Y → W} {t₀ : ℝ}
    (hF_cont : Continuous (Function.uncurry F)) (hF'_cont : Continuous (Function.uncurry F'))
    (hderiv : ∀ t y, HasDerivAt (fun s ↦ F s y) (F' t y) t)
    (hsupp : ∃ ε > 0, ∃ K : Set Y, IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ ε, ∀ y ∉ K, F t y = 0 ∧ F' t y = 0) :
    HasDerivAt (fun s ↦ ∫ y, F s y ∂ν) (∫ y, F' t₀ y ∂ν) t₀ := by
  obtain ⟨ε, hε, K, hK, hzero⟩ := hsupp
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hsub : Metric.closedBall t₀ δ ⊆ Metric.ball t₀ ε := fun t ht ↦ by
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at ht
    dsimp only [δ] at ht
    linarith
  have hcomp : IsCompact (Metric.closedBall t₀ δ ×ˢ K) := (isCompact_closedBall t₀ δ).prod hK
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  let M' : ℝ := max 0 M
  have hint_B : Integrable (K.indicator (fun _ ↦ M')) ν :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) ν :=
    .of_forall fun t ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (F t₀) ν := by
    have hcomp0 : IsCompact (({t₀} : Set ℝ) ×ˢ K) := isCompact_singleton.prod hK
    obtain ⟨M₀, hM₀⟩ := hcomp0.exists_bound_of_continuousOn hF_cont.continuousOn
    refine ((integrableOn_const (C := max 0 M₀) hK.measure_lt_top.ne).integrable_indicator
      hK.measurableSet).mono'
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
      exact (hM₀ (t₀, y) ⟨Set.mem_singleton t₀, hy⟩).trans (le_max_right _ _)
    · rw [Set.indicator_of_notMem hy, (hzero t₀ (Metric.mem_ball_self hε) y hy).1, norm_zero]
  have hF'_meas : AEStronglyMeasurable (F' t₀) ν :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbd : ∀ᵐ y ∂ν, ∀ t ∈ Metric.ball t₀ δ, ‖F' t y‖ ≤ K.indicator (fun _ ↦ M') y :=
    .of_forall fun y t ht ↦ by
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
        exact (hM (t, y) ⟨Metric.ball_subset_closedBall ht, hy⟩).trans (le_max_right _ _)
      · rw [Set.indicator_of_notMem hy,
          (hzero t (hsub (Metric.ball_subset_closedBall ht)) y hy).2, norm_zero]
  have hdiff : ∀ᵐ y ∂ν, ∀ t ∈ Metric.ball t₀ δ, HasDerivAt (fun s ↦ F s y) (F' t y) t :=
    .of_forall fun y t _ ↦ hderiv t y
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hδ)
    hF_meas hF_int hF'_meas hbd hint_B hdiff).2

/-- Integrability of a continuous compactly supported function (`\label{prop:gs-skc-int}`). -/
theorem integrable_compact_cont {Y W : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    [NormedAddCommGroup W]
    {f : Y → W} (hf : Continuous f) {K : Set Y} (hK : IsCompact K)
    (hzero : ∀ y ∉ K, f y = 0) : Integrable f ν := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ((integrableOn_const (C := max 0 M) hK.measure_lt_top.ne).integrable_indicator
    hK.measurableSet).mono' hf.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ K
  · rw [Set.indicator_of_mem hy]
    exact (hM y hy).trans (le_max_right _ _)
  · rw [Set.indicator_of_notMem hy, hzero y hy, norm_zero]

/-- Haar integral of `leftDiff Y (symBump μ)` vanishes for every trace-zero `Y`
(`\label{prop:gs-skc-diff}`). -/
theorem integral_leftDiff_bump {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) :
    ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, leftDiff Y (symBump μ) g.1 ∂μ = 0 := by
  let e : ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
    fun s ↦ slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero])
  have he_cont : Continuous e := (cont_slExp Y hY).comp continuous_neg
  have hconst : (fun s : ℝ ↦ ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      symBump μ (e s * g).1 ∂μ) = fun _ ↦ (1 : ℝ) := funext fun s ↦ by
    rw [integral_mul_left_eq_self (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ g.1)
      (e s), integral_symBump μ]
  have hd : HasDerivAt (fun s : ℝ ↦ ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      symBump μ (e s * g).1 ∂μ)
      (∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, leftDiff Y (symBump μ) (e 0 * g).1 ∂μ) 0 := by
    refine compact_int_deriv μ
      (F := fun s g ↦ symBump μ (e s * g).1)
      (F' := fun s g ↦ leftDiff Y (symBump μ) (e s * g).1)
      ((contDiff_symBump μ).continuous.comp (cont_sl_val.comp
        ((he_cont.comp continuous_fst).mul continuous_snd)))
      ((contDiff_leftDiff Y (contDiff_symBump μ)).continuous.comp (cont_sl_val.comp
        ((he_cont.comp continuous_fst).mul continuous_snd)))
      (fun t g ↦ hasDerivAt_leftDiff Y hY (contDiff_symBump μ) g t) ?_
    let S := tsupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ g.1)
    let K : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜) :=
      (fun p : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ (e p.1)⁻¹ * p.2) ''
        (Metric.closedBall (0 : ℝ) 1 ×ˢ S)
    have hK : IsCompact K := ((isCompact_closedBall (0 : ℝ) 1).prod (compact_symBump μ)).image
      ((he_cont.inv.comp continuous_fst).mul continuous_snd)
    refine ⟨1, one_pos, K, hK, fun t ht g hg ↦ ?_⟩
    have hnot : e t * g ∉ S := fun hmem ↦ hg ⟨(t, e t * g),
      ⟨Metric.ball_subset_closedBall ht, hmem⟩, by simp⟩
    refine ⟨image_eq_zero_of_notMem_tsupport
      (f := fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1) hnot, ?_⟩
    have hsub : tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        leftDiff Y (symBump μ) x.1) ⊆ S := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
      by_contra hxn
      have hopen : IsOpen Sᶜ := (isClosed_tsupport _).isOpen_compl
      have h0 : e 0 * x = x := by
        dsimp only [e]
        ext i j
        rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, neg_zero, zero_smul,
          NormedSpace.exp_zero, Matrix.one_mul]
      have hnhds : (fun s ↦ e s * x) ⁻¹' Sᶜ ∈ 𝓝 (0 : ℝ) :=
        (he_cont.mul continuous_const).continuousAt (hopen.mem_nhds (by
          change e 0 * x ∉ S
          rwa [h0]))
      have hev : (fun s ↦ symBump μ (e s * x).1) =ᶠ[𝓝 0] 0 := by
        filter_upwards [hnhds] with s hs
        exact image_eq_zero_of_notMem_tsupport
          (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) hs
      have hdx := hasDerivAt_leftDiff Y hY (contDiff_symBump μ) x 0
      have h0' : slExp ((-(0 : ℝ)) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * x = x := h0
      rw [h0'] at hdx
      exact hx (hdx.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hev))
    exact image_eq_zero_of_notMem_tsupport
      (f := fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) x.1)
      (fun hm ↦ hnot (hsub hm))
  have hzero : HasDerivAt (fun s : ℝ ↦ ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      symBump μ (e s * g).1 ∂μ) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const 0 (1 : ℝ)
  have heq := hd.unique hzero
  have he0 : e 0 = 1 := by
    ext i j
    rw [slExp_val, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.SpecialLinearGroup.coe_one]
  simpa only [he0, one_mul] using heq

/-! ### 3. Homogeneous `2`-Cocycle, Three-Fold Smoothing, and Homotopy -/

/-- Homogeneous `2`-coboundary of a `1`-cochain `F : G × G → W`
(`\label{def:gs-skc-hom}`). -/
@[expose]
def homCobdry {G W : Type} [AddCommGroup W] (F : G × G → W) (x y z : G) : W :=
  F (y, z) - F (x, z) + F (x, y)

/-- Pointwise evaluation of `homCobdry` (`\label{def:gs-skc-hom}`). -/
@[scoped simp]
theorem homCobdry_apply {G W : Type} [AddCommGroup W] (F : G × G → W) (x y z : G) :
    homCobdry F x y z = F (y, z) - F (x, z) + F (x, y) :=
  rfl

section HomCocycle

variable {G W : Type} [Group G] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Homogeneous `2`-cocycle associated to an inhomogeneous `2`-cocycle `γ`
(`\label{def:gs-skc-hom}`). -/
@[expose]
def homCocycle (ρ : ContRepresentation ℝ G W) (γ : G × G → W) (x y z : G) : W :=
  ρ x (γ (x⁻¹ * y, y⁻¹ * z))

/-- Pointwise evaluation of `homCocycle` (`\label{def:gs-skc-hom}`). -/
@[scoped simp]
theorem homCocycle_apply (ρ : ContRepresentation ℝ G W) (γ : G × G → W) (x y z : G) :
    homCocycle ρ γ x y z = ρ x (γ (x⁻¹ * y, y⁻¹ * z)) :=
  rfl

/-- `G`-equivariance of `homCocycle` (`\label{def:gs-skc-hom}`). -/
theorem homCocycle_equiv (ρ : ContRepresentation ℝ G W) (γ : G × G → W) (g x y z : G) :
    homCocycle ρ γ (g * x) (g * y) (g * z) = ρ g (homCocycle ρ γ x y z) := by
  simp only [homCocycle_apply, rep_mul_apply, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Homogeneous `2`-cocycle identity for `homCocycle` (`\label{def:gs-skc-hom}`). -/
theorem homCocycle_eq {ρ : ContRepresentation ℝ G W} {γ : G × G → W}
    (hγ : IsRepCocycle ρ γ) (x y z w : G) :
    homCocycle ρ γ y z w - homCocycle ρ γ x z w + homCocycle ρ γ x y w -
      homCocycle ρ γ x y z = 0 := by
  have h := congrArg (ρ x) (hγ (x⁻¹ * y) (y⁻¹ * z) (z⁻¹ * w))
  simp only [map_sub, map_add, map_zero, ← rep_mul_apply, mul_inv_cancel_left, mul_assoc] at h
  simpa only [homCocycle_apply, mul_assoc, inv_mul_cancel_left] using h

/-- Diagonal vanishing of `homCocycle` when `γ (1, 1) = 0` (`\label{def:gs-skc-hom}`). -/
theorem homCocycle_diag {ρ : ContRepresentation ℝ G W} {γ : G × G → W}
    (hγ : IsRepCocycle ρ γ) (h11 : γ (1, 1) = 0) (x y : G) :
    homCocycle ρ γ x x y = 0 ∧ homCocycle ρ γ x y y = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [homCocycle_apply, inv_mul_cancel, (repCocycle_unit hγ h11 _).1, map_zero]
  · simp only [homCocycle_apply, inv_mul_cancel, (repCocycle_unit hγ h11 _).2, map_zero]

/-- Joint continuity of `homCocycle` (`\label{def:gs-skc-hom}`). -/
theorem homCocycle_cont [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : ContRepresentation ℝ G W} (hsc : ρ.IsJointlyContinuous)
    {γ : G × G → W} (hγ : Continuous γ) :
    Continuous (fun p : G × G × G ↦ homCocycle ρ γ p.1 p.2.1 p.2.2) :=
  hsc.continuous_comp continuous_fst
    (hγ.comp (((continuous_fst.inv.mul (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_fst.comp continuous_snd).inv.mul (continuous_snd.comp continuous_snd))))

end HomCocycle

private theorem symBump_notMem_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    {g : Matrix.SpecialLinearGroup (Fin N) 𝕜}
    (hg : g ∉ tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1)) :
    symBump μ g.1 = 0 :=
  image_eq_zero_of_notMem_tsupport
    (f := fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1) hg

private theorem pair_bump_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    {p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜}
    (hp : p ∉ tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1) ×ˢ
      tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1)) (v : W) :
    (symBump μ p.1.1 * symBump μ p.2.1) • v = 0 := by
  by_cases h1 : p.1 ∈ tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1)
  · rw [symBump_notMem_zero μ (fun h2 ↦ hp ⟨h1, h2⟩), mul_zero, zero_smul]
  · rw [symBump_notMem_zero μ h1, zero_mul, zero_smul]

private theorem triple_bump_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    {u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜}
    (hu : u ∉ tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1) ×ˢ
      (tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1) ×ˢ
        tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1))) (v : W) :
    (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) • v = 0 := by
  by_cases h1 : u.1 ∈ tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1)
  · by_cases h2 : u.2.1 ∈ tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1)
    · rw [symBump_notMem_zero μ (fun h3 ↦ hu ⟨h1, h2, h3⟩), mul_zero, zero_smul]
    · rw [symBump_notMem_zero μ h2, mul_zero, zero_mul, zero_smul]
  · rw [symBump_notMem_zero μ h1, zero_mul, zero_mul, zero_smul]

private theorem integrable_triple_bump {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {F : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 → W} (hF : Continuous F) :
    Integrable (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) • F u) (μ.prod (μ.prod μ)) :=
  integrable_compact_cont (μ.prod (μ.prod μ))
    (f := fun u ↦ (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) • F u)
    (((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp continuous_fst)).mul
      ((contDiff_symBump μ).continuous.comp
        (cont_sl_val.comp (continuous_fst.comp continuous_snd)))).mul
      ((contDiff_symBump μ).continuous.comp
        (cont_sl_val.comp (continuous_snd.comp continuous_snd)))).smul hF)
    ((compact_symBump μ).prod ((compact_symBump μ).prod (compact_symBump μ)))
    (fun _ hu ↦ triple_bump_zero μ hu _)

private theorem integrable_pair_bump {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {F : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hF : Continuous F) :
    Integrable (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (symBump μ p.1.1 * symBump μ p.2.1) • F p) (μ.prod μ) :=
  integrable_compact_cont (μ.prod μ)
    (f := fun p ↦ (symBump μ p.1.1 * symBump μ p.2.1) • F p)
    ((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp continuous_fst)).mul
      ((contDiff_symBump μ).continuous.comp (cont_sl_val.comp continuous_snd))).smul hF)
    ((compact_symBump μ).prod (compact_symBump μ)) (fun _ hp ↦ pair_bump_zero μ hp _)

section SmoothCocycle

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Three-fold `K`-bi-invariant smoothed raw cocycle (`\label{def:gs-skc-smooth}`). -/
@[expose]
def smoothRaw (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) : W :=
  ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜,
    (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
      homCocycle ρ γ (x * u.1) (y * u.2.1) (z * u.2.2) ∂(μ.prod (μ.prod μ))

/-- Normalized three-fold smoothed cocycle `smoothRaw x y z - smoothRaw y y y`
(`\label{def:gs-skc-smooth}`). -/
@[expose]
def smoothCocycle (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) : W :=
  smoothRaw μ ρ γ x y z - smoothRaw μ ρ γ y y y

/-- Explicit continuous `G`-equivariant homotopy witnessing `smoothCocycle - homCocycle = dH`
(`\label{def:gs-skc-smooth}`). -/
@[expose]
def smoothHomotopy (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜) : W :=
  (∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      symBump μ u.1 • homCocycle ρ γ p.1 (p.1 * u) p.2 ∂μ) -
  (∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (symBump μ u.1.1 * symBump μ u.2.1) • homCocycle ρ γ (p.1 * u.1) p.2 (p.2 * u.2)
        ∂(μ.prod μ)) -
  smoothRaw μ ρ γ p.1 p.1 p.1

private theorem pair_bump_const_int (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    [μ.IsHaarMeasure] (u1 : Matrix.SpecialLinearGroup (Fin N) 𝕜) (v : W) :
    ∫ p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (symBump μ u1.1 * symBump μ p.1.1 * symBump μ p.2.1) • v ∂(μ.prod μ) =
      symBump μ u1.1 • v := by
  have hrew : (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (symBump μ u1.1 * symBump μ p.1.1 * symBump μ p.2.1) • v) =
      fun p ↦ (symBump μ p.1.1 * symBump μ p.2.1) • (symBump μ u1.1 • v) := funext fun p ↦ by
    rw [smul_smul]
    congr 1
    ring
  rw [hrew, MeasureTheory.integral_prod _ (integrable_pair_bump μ continuous_const)]
  simp_rw [mul_smul, integral_smul, integral_smul_const, integral_symBump μ, one_smul]

private theorem symBump_prod_int {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    [μ.IsHaarMeasure] (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {f : Y → W} (hf : Continuous f) {K : Set Y} (hK : IsCompact K) (hzero : ∀ y ∉ K, f y = 0) :
    ∫ p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Y, symBump μ p.1.1 • f p.2 ∂(μ.prod ν) =
      ∫ y : Y, f y ∂ν := by
  have hint : Integrable (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Y ↦
      symBump μ p.1.1 • f p.2) (μ.prod ν) := by
    refine integrable_compact_cont (μ.prod ν)
      (f := fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Y ↦ symBump μ p.1.1 • f p.2)
      (((contDiff_symBump μ).continuous.comp (cont_sl_val.comp continuous_fst)).smul
        (hf.comp continuous_snd))
      ((compact_symBump μ).prod hK) fun p hp ↦ ?_
    by_cases h1 : p.1 ∈ tsupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ g.1)
    · have h2 : p.2 ∉ K := fun hm ↦ hp ⟨h1, hm⟩
      rw [hzero p.2 h2, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport
        (f := fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ g.1) h1, zero_smul]
  rw [MeasureTheory.integral_prod _ hint]
  simp_rw [integral_smul, integral_smul_const, integral_symBump μ, one_smul]

private theorem hom_cocycle_prism {G M : Type} [AddCommGroup M] {c : G → G → G → M}
    (hc : ∀ a b d e, c b d e - c a d e + c a b e - c a b d = 0)
    (x y z x' y' z' : G) :
    c x' y' z' - c x y z =
      (c y y' z - c x x' z + c x x' y) - (c y' z z' - c x' z z' + c x' y y') := by
  have h1 := hc x x' y z
  have h2 := hc x' y y' z
  have h3 := hc x' y' z z'
  have hsum : (c x' y z - c x y z + c x x' z - c x x' y) -
      (c y y' z - c x' y' z + c x' y z - c x' y y') +
      (c y' z z' - c x' z z' + c x' y' z' - c x' y' z) = 0 := by
    rw [h1, h2, h3]
    abel
  calc c x' y' z' - c x y z
      = ((c x' y z - c x y z + c x x' z - c x x' y) -
          (c y y' z - c x' y' z + c x' y z - c x' y y') +
          (c y' z z' - c x' z z' + c x' y' z' - c x' y' z)) +
        ((c y y' z - c x x' z + c x x' y) - (c y' z z' - c x' z z' + c x' y y')) := by abel
    _ = _ := by rw [hsum, zero_add]

/-- **Cohomology identity** `smoothCocycle - homCocycle = homCobdry smoothHomotopy`
(`\label{thm:gs-skc-cohom}`). -/
theorem smooth_cohom (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    smoothCocycle μ ρ γ x y z - homCocycle ρ γ x y z =
      homCobdry (smoothHomotopy μ ρ γ) x y z := by
  have hc0 : Continuous (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      homCocycle ρ γ p.1 p.2.1 p.2.2) := homCocycle_cont hsc hγ_cont
  have hconst_int : ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) • homCocycle ρ γ x y z
        ∂(μ.prod (μ.prod μ)) = homCocycle ρ γ x y z := by
    rw [MeasureTheory.integral_prod _ (integrable_triple_bump μ (F := fun _ ↦ homCocycle ρ γ x y z)
      continuous_const)]
    simp_rw [pair_bump_const_int μ, integral_smul_const, integral_symBump μ, one_smul]
  have h1_u1 : ∀ (a b : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
          homCocycle ρ γ a (a * u.1) b ∂(μ.prod (μ.prod μ)) =
      ∫ u1 : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        symBump μ u1.1 • homCocycle ρ γ a (a * u1) b ∂μ := fun a b ↦ by
    have hcont : Continuous (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        homCocycle ρ γ a (a * u.1) b) :=
      hc0.comp (continuous_const.prodMk ((continuous_const.mul continuous_fst).prodMk
        continuous_const))
    rw [MeasureTheory.integral_prod _ (integrable_triple_bump μ hcont)]
    simp_rw [pair_bump_const_int μ]
  have h1_u2 : ∀ (a b : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
          homCocycle ρ γ a (a * u.2.1) b ∂(μ.prod (μ.prod μ)) =
      ∫ u2 : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        symBump μ u2.1 • homCocycle ρ γ a (a * u2) b ∂μ := fun a b ↦ by
    have hcont : Continuous (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        homCocycle ρ γ a (a * u.2.1) b) :=
      hc0.comp (continuous_const.prodMk
        ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk continuous_const))
    rw [MeasureTheory.integral_prod _ (integrable_triple_bump μ hcont)]
    have hinner : ∀ u1 : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        ∫ p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
          (symBump μ u1.1 * symBump μ p.1.1 * symBump μ p.2.1) •
            homCocycle ρ γ a (a * p.1) b ∂(μ.prod μ) =
        symBump μ u1.1 • ∫ u2 : Matrix.SpecialLinearGroup (Fin N) 𝕜,
          symBump μ u2.1 • homCocycle ρ γ a (a * u2) b ∂μ := fun u1 ↦ by
      have hrew : (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          (symBump μ u1.1 * symBump μ p.1.1 * symBump μ p.2.1) • homCocycle ρ γ a (a * p.1) b) =
          fun p ↦ (symBump μ p.1.1 * symBump μ p.2.1) •
            (symBump μ u1.1 • homCocycle ρ γ a (a * p.1) b) := funext fun p ↦ by
        rw [smul_smul]
        congr 1
        ring
      have hcp : Continuous (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          symBump μ u1.1 • homCocycle ρ γ a (a * p.1) b) :=
        continuous_const.smul (hc0.comp (continuous_const.prodMk
          ((continuous_const.mul continuous_fst).prodMk continuous_const)))
      rw [hrew, MeasureTheory.integral_prod _ (integrable_pair_bump μ hcp)]
      simp_rw [mul_smul, integral_smul, integral_smul_const, integral_symBump μ, one_smul]
      rw [← integral_smul]
      exact integral_congr_ae (.of_forall fun u2 ↦ smul_comm _ _ _)
    simp_rw [hinner, integral_smul_const, integral_symBump μ, one_smul]
  have h2_u23 : ∀ (a b : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
          homCocycle ρ γ (a * u.2.1) b (b * u.2.2) ∂(μ.prod (μ.prod μ)) =
      ∫ p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ p.1.1 * symBump μ p.2.1) • homCocycle ρ γ (a * p.1) b (b * p.2)
          ∂(μ.prod μ) := fun a b ↦ by
    have hfn : (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
          homCocycle ρ γ (a * u.2.1) b (b * u.2.2)) =
        fun u ↦ symBump μ u.1.1 • ((symBump μ u.2.1.1 * symBump μ u.2.2.1) •
          homCocycle ρ γ (a * u.2.1) b (b * u.2.2)) := funext fun u ↦ by rw [mul_assoc, mul_smul]
    rw [hfn]
    refine symBump_prod_int μ (μ.prod μ)
      (f := fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ p.1.1 * symBump μ p.2.1) • homCocycle ρ γ (a * p.1) b (b * p.2))
      ?_ ((compact_symBump μ).prod (compact_symBump μ)) (fun _ hp ↦ pair_bump_zero μ hp _)
    exact (((contDiff_symBump μ).continuous.comp (cont_sl_val.comp continuous_fst)).mul
      ((contDiff_symBump μ).continuous.comp (cont_sl_val.comp continuous_snd))).smul
      (hc0.comp ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.prodMk (continuous_const.mul continuous_snd))))
  have h2_u13 : ∀ (a b : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
          homCocycle ρ γ (a * u.1) b (b * u.2.2) ∂(μ.prod (μ.prod μ)) =
      ∫ p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ p.1.1 * symBump μ p.2.1) • homCocycle ρ γ (a * p.1) b (b * p.2)
          ∂(μ.prod μ) := fun a b ↦ by
    have hcont : Continuous (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        homCocycle ρ γ (a * u.1) b (b * u.2.2)) :=
      hc0.comp ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.prodMk (continuous_const.mul (continuous_snd.comp continuous_snd))))
    rw [MeasureTheory.integral_prod _ (integrable_triple_bump μ hcont)]
    have hi2 := integrable_pair_bump μ
      (F := fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        homCocycle ρ γ (a * p.1) b (b * p.2))
      (hc0.comp ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.prodMk (continuous_const.mul continuous_snd))))
    rw [MeasureTheory.integral_prod _ hi2]
    refine integral_congr_ae (.of_forall fun u1 ↦ ?_)
    dsimp only
    have hinner : (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ u1.1 * symBump μ p.1.1 * symBump μ p.2.1) •
          homCocycle ρ γ (a * u1) b (b * p.2)) =
        fun p ↦ symBump μ p.1.1 • ((symBump μ u1.1 * symBump μ p.2.1) •
          homCocycle ρ γ (a * u1) b (b * p.2)) := funext fun p ↦ by
      rw [← mul_smul]
      congr 1
      ring
    rw [hinner]
    refine symBump_prod_int μ μ
      (f := fun u3 : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ u1.1 * symBump μ u3.1) • homCocycle ρ γ (a * u1) b (b * u3))
      ?_ (compact_symBump μ) fun u3 hu3 ↦ ?_
    · exact (continuous_const.mul ((contDiff_symBump μ).continuous.comp cont_sl_val)).smul
        (hc0.comp (continuous_const.prodMk
          (continuous_const.prodMk (continuous_const.mul continuous_id))))
    · rw [image_eq_zero_of_notMem_tsupport
        (f := fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ g.1) hu3,
        mul_zero, zero_smul]
  have h2_u12 : ∀ (a b : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
          homCocycle ρ γ (a * u.1) b (b * u.2.1) ∂(μ.prod (μ.prod μ)) =
      ∫ p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ p.1.1 * symBump μ p.2.1) • homCocycle ρ γ (a * p.1) b (b * p.2)
          ∂(μ.prod μ) := fun a b ↦ by
    have hcont : Continuous (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        homCocycle ρ γ (a * u.1) b (b * u.2.1)) :=
      hc0.comp ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.prodMk (continuous_const.mul (continuous_fst.comp continuous_snd))))
    rw [MeasureTheory.integral_prod _ (integrable_triple_bump μ hcont)]
    have hi2 := integrable_pair_bump μ
      (F := fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        homCocycle ρ γ (a * p.1) b (b * p.2))
      (hc0.comp ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.prodMk (continuous_const.mul continuous_snd))))
    rw [MeasureTheory.integral_prod _ hi2]
    refine integral_congr_ae (.of_forall fun u1 ↦ ?_)
    dsimp only
    have hrew : (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ u1.1 * symBump μ p.1.1 * symBump μ p.2.1) •
          homCocycle ρ γ (a * u1) b (b * p.1)) =
        fun p ↦ (symBump μ p.1.1 * symBump μ p.2.1) •
          (symBump μ u1.1 • homCocycle ρ γ (a * u1) b (b * p.1)) := funext fun p ↦ by
      rw [smul_smul]
      congr 1
      ring
    have hcp : Continuous (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        symBump μ u1.1 • homCocycle ρ γ (a * u1) b (b * p.1)) :=
      continuous_const.smul (hc0.comp (continuous_const.prodMk
        (continuous_const.prodMk (continuous_const.mul continuous_fst))))
    rw [hrew, MeasureTheory.integral_prod _ (integrable_pair_bump μ hcp)]
    refine integral_congr_ae (.of_forall fun u2 ↦ ?_)
    dsimp only
    simp_rw [mul_smul, integral_smul, integral_smul_const, integral_symBump μ, one_smul]
    exact smul_comm _ _ _
  have hraw : smoothRaw μ ρ γ x y z - homCocycle ρ γ x y z =
      ((∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜,
          symBump μ u.1 • homCocycle ρ γ y (y * u) z ∂μ) -
        (∫ p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
          (symBump μ p.1.1 * symBump μ p.2.1) • homCocycle ρ γ (y * p.1) z (z * p.2)
            ∂(μ.prod μ))) -
      ((∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜,
          symBump μ u.1 • homCocycle ρ γ x (x * u) z ∂μ) -
        (∫ p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
          (symBump μ p.1.1 * symBump μ p.2.1) • homCocycle ρ γ (x * p.1) z (z * p.2)
            ∂(μ.prod μ))) +
      ((∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜,
          symBump μ u.1 • homCocycle ρ γ x (x * u) y ∂μ) -
        (∫ p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
          (symBump μ p.1.1 * symBump μ p.2.1) • homCocycle ρ γ (x * p.1) y (y * p.2)
            ∂(μ.prod μ))) := by
    have hI : ∀ {f1 f2 f3 : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 →
        Matrix.SpecialLinearGroup (Fin N) 𝕜},
        Continuous f1 → Continuous f2 → Continuous f3 →
        Integrable (fun u ↦ (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
          homCocycle ρ γ (f1 u) (f2 u) (f3 u)) (μ.prod (μ.prod μ)) := fun h1 h2 h3 ↦
      integrable_triple_bump μ (hc0.comp (h1.prodMk (h2.prodMk h3)))
    have hI_raw := hI (f1 := fun u ↦ x * u.1) (f2 := fun u ↦ y * u.2.1) (f3 := fun u ↦ z * u.2.2)
      (continuous_const.mul continuous_fst)
      (continuous_const.mul (continuous_fst.comp continuous_snd))
      (continuous_const.mul (continuous_snd.comp continuous_snd))
    have hI_c := hI (f1 := fun _ ↦ x) (f2 := fun _ ↦ y) (f3 := fun _ ↦ z)
      continuous_const continuous_const continuous_const
    have hI_a1 := hI (f1 := fun _ ↦ y) (f2 := fun u ↦ y * u.2.1) (f3 := fun _ ↦ z)
      continuous_const (continuous_const.mul (continuous_fst.comp continuous_snd)) continuous_const
    have hI_a2 := hI (f1 := fun _ ↦ x) (f2 := fun u ↦ x * u.1) (f3 := fun _ ↦ z)
      continuous_const (continuous_const.mul continuous_fst) continuous_const
    have hI_a3 := hI (f1 := fun _ ↦ x) (f2 := fun u ↦ x * u.1) (f3 := fun _ ↦ y)
      continuous_const (continuous_const.mul continuous_fst) continuous_const
    have hI_c1 := hI (f1 := fun u ↦ y * u.2.1) (f2 := fun _ ↦ z) (f3 := fun u ↦ z * u.2.2)
      (continuous_const.mul (continuous_fst.comp continuous_snd)) continuous_const
      (continuous_const.mul (continuous_snd.comp continuous_snd))
    have hI_c2 := hI (f1 := fun u ↦ x * u.1) (f2 := fun _ ↦ z) (f3 := fun u ↦ z * u.2.2)
      (continuous_const.mul continuous_fst) continuous_const
      (continuous_const.mul (continuous_snd.comp continuous_snd))
    have hI_c3 := hI (f1 := fun u ↦ x * u.1) (f2 := fun _ ↦ y) (f3 := fun u ↦ y * u.2.1)
      (continuous_const.mul continuous_fst) continuous_const
      (continuous_const.mul (continuous_fst.comp continuous_snd))
    have hdiff : smoothRaw μ ρ γ x y z - homCocycle ρ γ x y z =
        ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
            Matrix.SpecialLinearGroup (Fin N) 𝕜,
          (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
            (homCocycle ρ γ (x * u.1) (y * u.2.1) (z * u.2.2) - homCocycle ρ γ x y z)
          ∂(μ.prod (μ.prod μ)) := by
      conv_lhs => rw [← hconst_int]
      unfold smoothRaw
      rw [← integral_sub hI_raw hI_c]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [smul_sub]
    rw [hdiff]
    have hI_sub : ∀ {f g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W},
        Integrable f (μ.prod (μ.prod μ)) → Integrable g (μ.prod (μ.prod μ)) →
        Integrable (fun u ↦ f u - g u) (μ.prod (μ.prod μ)) := fun hf hg ↦ hf.sub hg
    have hI_add : ∀ {f g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W},
        Integrable f (μ.prod (μ.prod μ)) → Integrable g (μ.prod (μ.prod μ)) →
        Integrable (fun u ↦ f u + g u) (μ.prod (μ.prod μ)) := fun hf hg ↦ hf.add hg
    have hrew : (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
          (homCocycle ρ γ (x * u.1) (y * u.2.1) (z * u.2.2) - homCocycle ρ γ x y z)) =
        fun u ↦
          (((symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
              homCocycle ρ γ y (y * u.2.1) z -
            (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
              homCocycle ρ γ x (x * u.1) z) +
            (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
              homCocycle ρ γ x (x * u.1) y) -
          (((symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
              homCocycle ρ γ (y * u.2.1) z (z * u.2.2) -
            (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
              homCocycle ρ γ (x * u.1) z (z * u.2.2)) +
            (symBump μ u.1.1 * symBump μ u.2.1.1 * symBump μ u.2.2.1) •
              homCocycle ρ γ (x * u.1) y (y * u.2.1)) := funext fun u ↦ by
      rw [hom_cocycle_prism (homCocycle_eq hγ_coc) x y z (x * u.1) (y * u.2.1) (z * u.2.2)]
      simp only [smul_sub, smul_add]
    rw [hrew, integral_sub (hI_add (hI_sub hI_a1 hI_a2) hI_a3) (hI_add (hI_sub hI_c1 hI_c2) hI_c3),
      integral_add (hI_sub hI_a1 hI_a2) hI_a3, integral_sub hI_a1 hI_a2,
      integral_add (hI_sub hI_c1 hI_c2) hI_c3, integral_sub hI_c1 hI_c2,
      h1_u2 y z, h1_u1 x z, h1_u1 x y, h2_u23 y z, h2_u13 x z, h2_u12 x y]
    abel
  unfold smoothCocycle homCobdry smoothHomotopy
  calc smoothRaw μ ρ γ x y z - smoothRaw μ ρ γ y y y - homCocycle ρ γ x y z
      = (smoothRaw μ ρ γ x y z - homCocycle ρ γ x y z) - smoothRaw μ ρ γ y y y := by abel
    _ = _ := by
      rw [hraw]
      abel

omit [CompleteSpace W] in
/-- Joint continuity of `smoothHomotopy` (`\label{thm:gs-skc-cohom}`). -/
theorem smoothHomotopy_cont (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) :
    Continuous (smoothHomotopy μ ρ γ) := by
  have hc0 := homCocycle_cont hsc hγ_cont
  have hb : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ g.1) :=
    (contDiff_symBump μ).continuous.comp cont_sl_val
  have h1 : Continuous (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        symBump μ u.1 • homCocycle ρ γ p.1 (p.1 * u) p.2 ∂μ) := by
    refine compact_int_cont μ ?_ fun _ ↦
      ⟨Set.univ, Filter.univ_mem, _, compact_symBump μ,
        fun _ _ _ hu ↦ by rw [symBump_notMem_zero μ hu, zero_smul]⟩
    exact (hb.comp continuous_snd).smul
      (hc0.comp ((continuous_fst.comp continuous_fst).prodMk
        (((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
          (continuous_snd.comp continuous_fst))))
  have h2 : Continuous (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ u.1.1 * symBump μ u.2.1) •
          homCocycle ρ γ (p.1 * u.1) p.2 (p.2 * u.2) ∂(μ.prod μ)) := by
    refine compact_int_cont (μ.prod μ) ?_ fun _ ↦
      ⟨Set.univ, Filter.univ_mem, _, (compact_symBump μ).prod (compact_symBump μ),
        fun _ _ _ hu ↦ pair_bump_zero μ hu _⟩
    exact ((hb.comp (continuous_fst.comp continuous_snd)).mul
      (hb.comp (continuous_snd.comp continuous_snd))).smul
      (hc0.comp (((continuous_fst.comp continuous_fst).mul
          (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))))
  have h3 : Continuous (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ smoothRaw μ ρ γ p.1 p.1 p.1) := by
    refine compact_int_cont (μ.prod (μ.prod μ)) ?_ fun _ ↦
      ⟨Set.univ, Filter.univ_mem, _,
        (compact_symBump μ).prod ((compact_symBump μ).prod (compact_symBump μ)),
        fun _ _ _ hu ↦ triple_bump_zero μ hu _⟩
    exact (((hb.comp (continuous_fst.comp continuous_snd)).mul
      (hb.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
      (hb.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).smul
      (hc0.comp (((continuous_fst.comp continuous_fst).mul
          (continuous_fst.comp continuous_snd)).prodMk
        (((continuous_fst.comp continuous_fst).mul
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          ((continuous_fst.comp continuous_fst).mul
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  exact (h1.sub h2).sub h3

/-- `G`-equivariance of `smoothHomotopy` (`\label{thm:gs-skc-cohom}`). -/
theorem smoothHomotopy_equiv (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ)
    (g a b : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    smoothHomotopy μ ρ γ (g * a, g * b) = ρ g (smoothHomotopy μ ρ γ (a, b)) := by
  have hc0 := homCocycle_cont hsc hγ_cont
  have h1 : (∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        symBump μ u.1 • homCocycle ρ γ (g * a) (g * a * u) (g * b) ∂μ) =
      ρ g (∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        symBump μ u.1 • homCocycle ρ γ a (a * u) b ∂μ) := by
    have hi := integrable_compact_cont μ
      (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        symBump μ u.1 • homCocycle ρ γ a (a * u) b)
      (((contDiff_symBump μ).continuous.comp cont_sl_val).smul
        (hc0.comp (continuous_const.prodMk ((continuous_const.mul continuous_id).prodMk
          continuous_const))))
      (compact_symBump μ) fun u hu ↦ by
        rw [image_eq_zero_of_notMem_tsupport
          (f := fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ x.1) hu, zero_smul]
    rw [← (ρ g).integral_comp_comm hi]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [map_smul, mul_assoc, homCocycle_equiv]
  have h2 : (∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ u.1.1 * symBump μ u.2.1) •
          homCocycle ρ γ (g * a * u.1) (g * b) (g * b * u.2) ∂(μ.prod μ)) =
      ρ g (∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ u.1.1 * symBump μ u.2.1) •
          homCocycle ρ γ (a * u.1) b (b * u.2) ∂(μ.prod μ)) := by
    have hi := integrable_pair_bump μ
      (F := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        homCocycle ρ γ (a * u.1) b (b * u.2))
      (hc0.comp ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.prodMk (continuous_const.mul continuous_snd))))
    rw [← (ρ g).integral_comp_comm hi]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [map_smul, mul_assoc, mul_assoc, homCocycle_equiv]
  have h3 : smoothRaw μ ρ γ (g * a) (g * a) (g * a) = ρ g (smoothRaw μ ρ γ a a a) := by
    have hi := integrable_triple_bump μ
      (F := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ homCocycle ρ γ (a * u.1) (a * u.2.1) (a * u.2.2))
      (hc0.comp ((continuous_const.mul continuous_fst).prodMk
        ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk
          (continuous_const.mul (continuous_snd.comp continuous_snd)))))
    unfold smoothRaw
    rw [← (ρ g).integral_comp_comm hi]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [map_smul, mul_assoc g a u.1, mul_assoc g a u.2.1, mul_assoc g a u.2.2, homCocycle_equiv]
  unfold smoothHomotopy
  rw [map_sub, map_sub, h1, h2, h3]

end SmoothCocycle

section SmoothShift

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Left-translation variable change for `smoothRaw` (`\label{prop:gs-skc-props}`). -/
theorem smoothRaw_shift (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ)
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    smoothRaw μ ρ γ x y z =
      ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (x⁻¹ * v.1).1 * symBump μ (y⁻¹ * v.2.1).1 * symBump μ (z⁻¹ * v.2.2).1) •
          homCocycle ρ γ v.1 v.2.1 v.2.2 ∂(μ.prod (μ.prod μ)) := by
  have hc0 := homCocycle_cont hsc hγ_cont
  have hb : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ g.1) :=
    (contDiff_symBump μ).continuous.comp cont_sl_val
  have hL := integrable_triple_bump μ
    (F := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      homCocycle ρ γ (x * u.1) (y * u.2.1) (z * u.2.2))
    (hc0.comp ((continuous_const.mul continuous_fst).prodMk
      ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_const.mul (continuous_snd.comp continuous_snd)))))
  have hR : Integrable (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (symBump μ (x⁻¹ * v.1).1 * symBump μ (y⁻¹ * v.2.1).1 * symBump μ (z⁻¹ * v.2.2).1) •
        homCocycle ρ γ v.1 v.2.1 v.2.2) (μ.prod (μ.prod μ)) :=
    integrable_compact_cont (μ.prod (μ.prod μ))
      (f := fun v ↦ (symBump μ (x⁻¹ * v.1).1 * symBump μ (y⁻¹ * v.2.1).1 *
        symBump μ (z⁻¹ * v.2.2).1) • homCocycle ρ γ v.1 v.2.1 v.2.2)
      ((((hb.comp (continuous_const.mul continuous_fst)).mul
        (hb.comp (continuous_const.mul (continuous_fst.comp continuous_snd)))).mul
        (hb.comp (continuous_const.mul (continuous_snd.comp continuous_snd)))).smul hc0)
      (((compact_symBump μ).image (continuous_const_mul x)).prod
        (((compact_symBump μ).image (continuous_const_mul y)).prod
          ((compact_symBump μ).image (continuous_const_mul z)))) fun v hv ↦
        triple_bump_zero μ (u := (x⁻¹ * v.1, y⁻¹ * v.2.1, z⁻¹ * v.2.2))
          (fun h ↦ hv ⟨⟨x⁻¹ * v.1, h.1, mul_inv_cancel_left x v.1⟩,
            ⟨y⁻¹ * v.2.1, h.2.1, mul_inv_cancel_left y v.2.1⟩,
            ⟨z⁻¹ * v.2.2, h.2.2, mul_inv_cancel_left z v.2.2⟩⟩) _
  unfold smoothRaw
  rw [MeasureTheory.integral_prod _ hL, MeasureTheory.integral_prod _ hR]
  conv_rhs => rw [← integral_mul_left_eq_self _ x]
  refine integral_congr_ae (.of_forall fun u1 ↦ ?_)
  dsimp only
  have hL2 : Integrable (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (symBump μ u1.1 * symBump μ p.1.1 * symBump μ p.2.1) •
        homCocycle ρ γ (x * u1) (y * p.1) (z * p.2)) (μ.prod μ) := by
    have hrew : (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ u1.1 * symBump μ p.1.1 * symBump μ p.2.1) •
          homCocycle ρ γ (x * u1) (y * p.1) (z * p.2)) =
        fun p ↦ (symBump μ p.1.1 * symBump μ p.2.1) •
          (symBump μ u1.1 • homCocycle ρ γ (x * u1) (y * p.1) (z * p.2)) := funext fun p ↦ by
      rw [smul_smul]
      congr 1
      ring
    rw [hrew]
    exact integrable_pair_bump μ (continuous_const.smul
      (hc0.comp (continuous_const.prodMk ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.mul continuous_snd)))))
  have hR2 : Integrable (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (symBump μ (x⁻¹ * (x * u1)).1 * symBump μ (y⁻¹ * p.1).1 * symBump μ (z⁻¹ * p.2).1) •
        homCocycle ρ γ (x * u1) p.1 p.2) (μ.prod μ) :=
    integrable_compact_cont (μ.prod μ)
      (f := fun p ↦ (symBump μ (x⁻¹ * (x * u1)).1 * symBump μ (y⁻¹ * p.1).1 *
        symBump μ (z⁻¹ * p.2).1) • homCocycle ρ γ (x * u1) p.1 p.2)
      (((continuous_const.mul (hb.comp (continuous_const.mul continuous_fst))).mul
        (hb.comp (continuous_const.mul continuous_snd))).smul
        (hc0.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))))
      (((compact_symBump μ).image (continuous_const_mul y)).prod
        ((compact_symBump μ).image (continuous_const_mul z))) fun p hp ↦ by
        rw [mul_assoc, mul_smul]
        rw [pair_bump_zero μ (p := (y⁻¹ * p.1, z⁻¹ * p.2))
          (fun h ↦ hp ⟨⟨y⁻¹ * p.1, h.1, mul_inv_cancel_left y p.1⟩,
            ⟨z⁻¹ * p.2, h.2, mul_inv_cancel_left z p.2⟩⟩), smul_zero]
  rw [MeasureTheory.integral_prod _ hL2, MeasureTheory.integral_prod _ hR2]
  conv_rhs => rw [← integral_mul_left_eq_self _ y]
  refine integral_congr_ae (.of_forall fun u2 ↦ ?_)
  dsimp only
  conv_rhs => rw [← integral_mul_left_eq_self _ z]
  refine integral_congr_ae (.of_forall fun u3 ↦ ?_)
  simp only [inv_mul_cancel_left]

/-- Right `K`-invariance of `smoothCocycle` in all three arguments
(`\label{prop:gs-skc-props}`). -/
theorem smoothCocycle_unit (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ)
    {k1 k2 k3 : Matrix.SpecialLinearGroup (Fin N) 𝕜}
    (hk1 : k1.1ᴴ * k1.1 = 1) (hk2 : k2.1ᴴ * k2.1 = 1) (hk3 : k3.1ᴴ * k3.1 = 1)
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    smoothCocycle μ ρ γ (x * k1) (y * k2) (z * k3) = smoothCocycle μ ρ γ x y z := by
  have hk_inv : ∀ {k : Matrix.SpecialLinearGroup (Fin N) 𝕜}, k.1ᴴ * k.1 = 1 →
      k⁻¹.1ᴴ * k⁻¹.1 = 1 := fun {k} hk ↦ by
    obtain ⟨hmul, hinv⟩ := unit_mul_star hk
    rw [hinv, Matrix.conjTranspose_conjTranspose, hmul]
  have hshift : ∀ (a b c : Matrix.SpecialLinearGroup (Fin N) 𝕜)
      {u1 u2 u3 : Matrix.SpecialLinearGroup (Fin N) 𝕜},
      u1.1ᴴ * u1.1 = 1 → u2.1ᴴ * u2.1 = 1 → u3.1ᴴ * u3.1 = 1 →
      smoothRaw μ ρ γ (a * u1) (b * u2) (c * u3) = smoothRaw μ ρ γ a b c :=
    fun a b c {u1 u2 u3} hu1 hu2 hu3 ↦ by
      rw [smoothRaw_shift μ hsc hγ_cont, smoothRaw_shift μ hsc hγ_cont]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      dsimp only
      have hs : ∀ (g u w : Matrix.SpecialLinearGroup (Fin N) 𝕜), u.1ᴴ * u.1 = 1 →
          symBump μ ((g * u)⁻¹ * w).1 = symBump μ (g⁻¹ * w).1 := fun g u w hu ↦ by
        rw [mul_inv_rev, mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
        exact symBump_left_unit μ (hk_inv hu) (g⁻¹ * w).1
      rw [hs a u1 v.1 hu1, hs b u2 v.2.1 hu2, hs c u3 v.2.2 hu3]
  unfold smoothCocycle
  rw [hshift x y z hk1 hk2 hk3, hshift y y y hk2 hk2 hk2]

end SmoothShift

section SmoothProps

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- `G`-equivariance of `smoothCocycle` (`\label{prop:gs-skc-props}`). -/
theorem smoothCocycle_equiv (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (g x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    smoothCocycle μ ρ γ (g * x) (g * y) (g * z) = ρ g (smoothCocycle μ ρ γ x y z) := by
  have h1 := smooth_cohom μ hsc hγ_cont hγ_coc (g * x) (g * y) (g * z)
  have h2 := smooth_cohom μ hsc hγ_cont hγ_coc x y z
  have h3 : homCobdry (smoothHomotopy μ ρ γ) (g * x) (g * y) (g * z) =
      ρ g (homCobdry (smoothHomotopy μ ρ γ) x y z) := by
    simp only [homCobdry_apply, map_add, map_sub, smoothHomotopy_equiv μ hsc hγ_cont]
  rw [h3, ← h2, map_sub, homCocycle_equiv] at h1
  exact sub_left_inj.mp h1

/-- Homogeneous `2`-cocycle identity for `smoothCocycle` (`\label{prop:gs-skc-props}`). -/
theorem smoothCocycle_eq (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (x y z w : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    smoothCocycle μ ρ γ y z w - smoothCocycle μ ρ γ x z w +
      smoothCocycle μ ρ γ x y w - smoothCocycle μ ρ γ x y z = 0 := by
  have h0 := homCocycle_eq hγ_coc x y z w
  have heq : ∀ a b c, smoothCocycle μ ρ γ a b c =
      homCocycle ρ γ a b c + homCobdry (smoothHomotopy μ ρ γ) a b c := fun a b c ↦
    eq_add_of_sub_eq' (smooth_cohom μ hsc hγ_cont hγ_coc a b c)
  rw [heq y z w, heq x z w, heq x y w, heq x y z]
  simp only [homCobdry_apply]
  let H := smoothHomotopy μ ρ γ
  let c := homCocycle ρ γ
  have hcancel : (c y z w + (H (z, w) - H (y, w) + H (y, z))) -
      (c x z w + (H (z, w) - H (x, w) + H (x, z))) +
      (c x y w + (H (y, w) - H (x, w) + H (x, y))) -
      (c x y z + (H (y, z) - H (x, z) + H (x, y))) =
      c y z w - c x z w + c x y w - c x y z := by abel
  exact hcancel.trans h0

/-- Diagonal vanishing of `smoothCocycle` (`\label{prop:gs-skc-props}`). -/
theorem smoothCocycle_diag (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (x y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    smoothCocycle μ ρ γ x x y = 0 ∧ smoothCocycle μ ρ γ x y y = 0 := by
  have h1 := smoothCocycle_eq μ hsc hγ_cont hγ_coc x x x y
  have h2 := smoothCocycle_eq μ hsc hγ_cont hγ_coc x y y y
  have hxxx : smoothCocycle μ ρ γ x x x = 0 := sub_self _
  have hyyy : smoothCocycle μ ρ γ y y y = 0 := sub_self _
  refine ⟨?_, ?_⟩
  · rw [hxxx, sub_zero] at h1
    have hsimp : smoothCocycle μ ρ γ x x y - smoothCocycle μ ρ γ x x y +
        smoothCocycle μ ρ γ x x y = smoothCocycle μ ρ γ x x y := by abel
    rwa [hsimp] at h1
  · rw [hyyy] at h2
    have hsimp : (0 : W) - smoothCocycle μ ρ γ x y y + smoothCocycle μ ρ γ x y y -
        smoothCocycle μ ρ γ x y y = -smoothCocycle μ ρ γ x y y := by abel
    rw [hsimp, neg_eq_zero] at h2
    exact h2

end SmoothProps

/-- Ground realization exercising `symFrob_one`, `homCocycle_apply`, and `homCobdry_apply` at
`N = 3` (`\label{prop:gs-skc-ground}`). -/
theorem ground_smooth_kernel (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ) :
    symFrob (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 ∧
    homCocycle ρ (fun _ ↦ (0 : ℝ)) 1 1 1 = 0 ∧
    homCobdry (fun _ ↦ (0 : ℝ)) (1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) 1 1 = 0 := by
  refine ⟨symFrob_one, ?_, ?_⟩
  · simp [homCocycle_apply]
  · simp [homCobdry_apply]

end PaperLib.Algebra.KTheory.GarlandSiegel.SmoothKernelCocycle
