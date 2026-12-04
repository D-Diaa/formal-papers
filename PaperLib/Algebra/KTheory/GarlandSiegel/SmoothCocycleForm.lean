/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SmoothKernelCocycle

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed Smooth Cartan `2`-Form Associated to a Continuous `2`-Cocycle

This module builds on `SmoothKernelCocycle` (under standard Lean axioms) to construct the
associated `K`-equivariant `2`-form `cocycleForm μ ρ γ ∈ formTwoSub ρ` of any continuous unitary
`2`-cocycle `γ`, proving translation invariance `cocyclePair_shift`, `K`-equivariance
`cocycleForm_mem`, entrywise `C^1` smoothness `cocycleForm_diff`, and closedness
`cocycleForm_closed` (`extTwo ρ (cocycleForm μ ρ γ) = 0`).
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothKernelCocycle
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothKernelCocycle

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SmoothCocycleForm

private theorem cont_sl_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ g.1) :=
  continuous_subtype_val

private theorem integrable_sum {α W ι : Type} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup W]
    (s : Finset ι) (F : ι → α → W) (hF : ∀ i ∈ s, Integrable (F i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero _ _ _
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hF i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private theorem integral_sum {α W ι : Type} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (s : Finset ι) (F : ι → α → W) (hF : ∀ i ∈ s, Integrable (F i) ν) :
    (∫ x, ∑ i ∈ s, F i x ∂ν) = ∑ i ∈ s, ∫ x, F i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hF i (Finset.mem_insert_self i s))
        (integrable_sum s F fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

private theorem leftDiff_sum {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {ι : Type}
    (s : Finset ι) (c : ι → ℝ) (B : ι → Matrix (Fin N) (Fin N) 𝕜)
    (f : Matrix (Fin N) (Fin N) 𝕜 → ℝ) (A : Matrix (Fin N) (Fin N) 𝕜) :
    leftDiff (∑ i ∈ s, c i • B i) f A = ∑ i ∈ s, c i * leftDiff (B i) f A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact leftDiff_zero _ _
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, leftDiff_add, leftDiff_smul, ih]

private theorem triple_prod_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f1 f2 f3 : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ}
    {a b c : Matrix.SpecialLinearGroup (Fin N) 𝕜}
    {v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜}
    (hv : v ∉ ((tsupport f1).image (fun u ↦ a * u)) ×ˢ
      (((tsupport f2).image (fun u ↦ b * u)) ×ˢ ((tsupport f3).image (fun u ↦ c * u))))
    (w : W) :
    (f1 (a⁻¹ * v.1) * f2 (b⁻¹ * v.2.1) * f3 (c⁻¹ * v.2.2)) • w = 0 := by
  by_cases h1 : a⁻¹ * v.1 ∈ tsupport f1
  · by_cases h2 : b⁻¹ * v.2.1 ∈ tsupport f2
    · have h3 : c⁻¹ * v.2.2 ∉ tsupport f3 := fun hm ↦ hv
        ⟨⟨a⁻¹ * v.1, h1, mul_inv_cancel_left a v.1⟩,
         ⟨b⁻¹ * v.2.1, h2, mul_inv_cancel_left b v.2.1⟩,
         ⟨c⁻¹ * v.2.2, hm, mul_inv_cancel_left c v.2.2⟩⟩
      rw [image_eq_zero_of_notMem_tsupport h3, mul_zero, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero, zero_mul, zero_smul]
  · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul, zero_mul, zero_smul]

/-! ### 1. Associated Smooth Closed `K`-Equivariant `2`-Form `cocycleForm` -/

/-- Bilinear infinitesimal pairing `B(X, Y)` associated to `smoothCocycle`
(`\label{def:gs-scf-form}`). -/
@[expose]
def cocyclePair {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (X Y : Matrix (Fin N) (Fin N) 𝕜) : W :=
  ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜,
    (symBump μ v.1.1 * leftDiff X (symBump μ) v.2.1.1 * leftDiff Y (symBump μ) v.2.2.1) •
      homCocycle ρ γ v.1 v.2.1 v.2.2 ∂(μ.prod (μ.prod μ))

/-- Associated `K`-equivariant `2`-form `cocycleForm μ ρ γ` on `SymLie 𝕜 N`
(`\label{def:gs-scf-form}`). -/
@[expose]
def cocycleForm {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W) :
    PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W :=
  WithLp.toLp 2 fun p ↦
    cocyclePair μ ρ γ (symBasis 𝕜 N p.1).val (symBasis 𝕜 N p.2).val -
    cocyclePair μ ρ γ (symBasis 𝕜 N p.2).val (symBasis 𝕜 N p.1).val

/-- Entrywise evaluation of `cocycleForm` (`\label{def:gs-scf-form}`). -/
@[scoped simp]
theorem cocycleForm_apply {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    (cocycleForm μ ρ γ) (a, b) =
      cocyclePair μ ρ γ (symBasis 𝕜 N a).val (symBasis 𝕜 N b).val -
      cocyclePair μ ρ γ (symBasis 𝕜 N b).val (symBasis 𝕜 N a).val :=
  rfl

section SmoothForm

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Translation invariance of `cocyclePair` in the first slot (`\label{thm:gs-scf-closed}`). -/
theorem cocyclePair_shift (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (a g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {X Y : Matrix (Fin N) (Fin N) 𝕜} (hX : X.trace = 0) (hY : Y.trace = 0) :
    ρ g (cocyclePair μ ρ γ X Y) =
      ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (a⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
          leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) •
          homCocycle ρ γ v.1 v.2.1 v.2.2 ∂(μ.prod (μ.prod μ)) := by
  have hS : IsCompact (tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1)) :=
    compact_symBump μ
  have hSX : IsCompact
      (tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) u.1)) :=
    compact_leftDiff X hX (contDiff_symBump μ) (compact_symBump μ)
  have hSY : IsCompact
      (tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) u.1)) :=
    compact_leftDiff Y hY (contDiff_symBump μ) (compact_symBump μ)
  have hc0 := homCocycle_cont hsc hγ_cont
  have hcontX := (contDiff_leftDiff X (contDiff_symBump μ)).continuous
  have hcontY := (contDiff_leftDiff Y (contDiff_symBump μ)).continuous
  have hI_sub : ∀ {f1 f2 : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W},
      Integrable f1 (μ.prod (μ.prod μ)) → Integrable f2 (μ.prod (μ.prod μ)) →
      Integrable (fun v ↦ f1 v - f2 v) (μ.prod (μ.prod μ)) :=
    fun hf1 hf2 ↦ hf1.sub hf2
  have hzero_int : ∀ (b : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (b⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
          leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) • homCocycle ρ γ v.1 v.2.1 v.2.2
          ∂(μ.prod (μ.prod μ)) =
      ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (leftDiff X (symBump μ) (g⁻¹ * v.1).1 * leftDiff Y (symBump μ) (g⁻¹ * v.2).1) •
          homCocycle ρ γ 1 v.1 v.2 ∂(μ.prod μ) := fun b ↦ by
    have hKb := hS.image (continuous_const_mul b)
    have hKX := hSX.image (continuous_const_mul g)
    have hKY := hSY.image (continuous_const_mul g)
    have hintF : ∀ F : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 → W, Continuous F →
        Integrable (fun v ↦ (symBump μ (b⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
          leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) • F v) (μ.prod (μ.prod μ)) := fun F hF ↦
      integrable_compact_cont (μ.prod (μ.prod μ))
        (((((contDiff_symBump μ).continuous.comp
            (cont_sl_val.comp (continuous_const.mul continuous_fst))).mul
          (hcontX.comp (cont_sl_val.comp
            (continuous_const.mul (continuous_fst.comp continuous_snd))))).mul
          (hcontY.comp (cont_sl_val.comp
            (continuous_const.mul (continuous_snd.comp continuous_snd))))).smul hF)
        (hKb.prod (hKX.prod hKY)) (fun _ hv ↦ triple_prod_zero hv _)
    have hsplit : ∀ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
        homCocycle ρ γ v.1 v.2.1 v.2.2 =
          homCocycle ρ γ 1 v.2.1 v.2.2 - homCocycle ρ γ 1 v.1 v.2.2 +
            homCocycle ρ γ 1 v.1 v.2.1 := fun v ↦ by
      have h := homCocycle_eq hγ_coc 1 v.1 v.2.1 v.2.2
      calc homCocycle ρ γ v.1 v.2.1 v.2.2
          = (homCocycle ρ γ v.1 v.2.1 v.2.2 - homCocycle ρ γ 1 v.2.1 v.2.2 +
              homCocycle ρ γ 1 v.1 v.2.2 - homCocycle ρ γ 1 v.1 v.2.1) +
            (homCocycle ρ γ 1 v.2.1 v.2.2 - homCocycle ρ γ 1 v.1 v.2.2 +
              homCocycle ρ γ 1 v.1 v.2.1) := by abel
        _ = _ := by rw [h, zero_add]
    have hI1 := hintF (fun v ↦ homCocycle ρ γ 1 v.2.1 v.2.2)
      (hc0.comp (continuous_const.prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))))
    have hI2 := hintF (fun v ↦ homCocycle ρ γ 1 v.1 v.2.2)
      (hc0.comp (continuous_const.prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    have hI3 := hintF (fun v ↦ homCocycle ρ γ 1 v.1 v.2.1)
      (hc0.comp (continuous_const.prodMk
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
    have hrew : (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ (b⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
          leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) • homCocycle ρ γ v.1 v.2.1 v.2.2) =
        fun v ↦ ((symBump μ (b⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
            leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) • homCocycle ρ γ 1 v.2.1 v.2.2 -
          (symBump μ (b⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
            leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) • homCocycle ρ γ 1 v.1 v.2.2) +
          (symBump μ (b⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
            leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) • homCocycle ρ γ 1 v.1 v.2.1 :=
      funext fun v ↦ by rw [hsplit v, smul_add, smul_sub]
    rw [hrew, integral_add (hI_sub hI1 hI2) hI3, integral_sub hI1 hI2]
    have ht1 : ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (b⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
          leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) • homCocycle ρ γ 1 v.2.1 v.2.2
          ∂(μ.prod (μ.prod μ)) =
        ∫ p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
          (leftDiff X (symBump μ) (g⁻¹ * p.1).1 * leftDiff Y (symBump μ) (g⁻¹ * p.2).1) •
            homCocycle ρ γ 1 p.1 p.2 ∂(μ.prod μ) := by
      rw [MeasureTheory.integral_prod _ hI1]
      simp_rw [mul_assoc, mul_smul, integral_smul, integral_smul_const,
        integral_mul_left_eq_self (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) b⁻¹,
        integral_symBump μ, one_smul]
    have ht2 : ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (b⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
          leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) • homCocycle ρ γ 1 v.1 v.2.2
          ∂(μ.prod (μ.prod μ)) = 0 := by
      rw [MeasureTheory.integral_prod _ hI2]
      refine integral_eq_zero_of_ae (.of_forall fun v1 ↦ ?_)
      dsimp only
      have hi2 : Integrable (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          (symBump μ (b⁻¹ * v1).1 * leftDiff X (symBump μ) (g⁻¹ * p.1).1 *
            leftDiff Y (symBump μ) (g⁻¹ * p.2).1) • homCocycle ρ γ 1 v1 p.2) (μ.prod μ) :=
        integrable_compact_cont (μ.prod μ)
          (((continuous_const.mul (hcontX.comp (cont_sl_val.comp
            (continuous_const.mul continuous_fst)))).mul (hcontY.comp (cont_sl_val.comp
            (continuous_const.mul continuous_snd)))).smul
            (hc0.comp (continuous_const.prodMk (continuous_const.prodMk continuous_snd))))
          (hKX.prod hKY) fun p hp ↦ by
            by_cases h1 : g⁻¹ * p.1 ∈
                tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) u.1)
            · have h2 : g⁻¹ * p.2 ∉
                  tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
                    leftDiff Y (symBump μ) u.1) :=
                fun hm ↦ hp ⟨⟨g⁻¹ * p.1, h1, mul_inv_cancel_left g p.1⟩,
                  ⟨g⁻¹ * p.2, hm, mul_inv_cancel_left g p.2⟩⟩
              rw [image_eq_zero_of_notMem_tsupport
                (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) u.1) h2,
                mul_zero, zero_smul]
            · rw [image_eq_zero_of_notMem_tsupport
                (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) u.1) h1,
                mul_zero, zero_mul, zero_smul]
      rw [MeasureTheory.integral_prod _ hi2]
      have hfac : ∀ v2 : Matrix.SpecialLinearGroup (Fin N) 𝕜,
          ∫ v3 : Matrix.SpecialLinearGroup (Fin N) 𝕜,
            (symBump μ (b⁻¹ * v1).1 * leftDiff X (symBump μ) (g⁻¹ * v2).1 *
              leftDiff Y (symBump μ) (g⁻¹ * v3).1) • homCocycle ρ γ 1 v1 v3 ∂μ =
          leftDiff X (symBump μ) (g⁻¹ * v2).1 • ∫ v3 : Matrix.SpecialLinearGroup (Fin N) 𝕜,
            (symBump μ (b⁻¹ * v1).1 * leftDiff Y (symBump μ) (g⁻¹ * v3).1) •
              homCocycle ρ γ 1 v1 v3 ∂μ := fun v2 ↦ by
        rw [← integral_smul]
        refine integral_congr_ae (.of_forall fun v3 ↦ ?_)
        dsimp only
        rw [smul_smul]
        congr 1
        ring
      simp_rw [hfac, integral_smul_const,
        integral_mul_left_eq_self
          (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) u.1) g⁻¹,
        integral_leftDiff_bump μ X hX, zero_smul]
      rfl
    have ht3 : ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (b⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
          leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) • homCocycle ρ γ 1 v.1 v.2.1
          ∂(μ.prod (μ.prod μ)) = 0 := by
      rw [MeasureTheory.integral_prod _ hI3]
      refine integral_eq_zero_of_ae (.of_forall fun v1 ↦ ?_)
      dsimp only
      have hi2 : Integrable (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          (symBump μ (b⁻¹ * v1).1 * leftDiff X (symBump μ) (g⁻¹ * p.1).1 *
            leftDiff Y (symBump μ) (g⁻¹ * p.2).1) • homCocycle ρ γ 1 v1 p.1) (μ.prod μ) :=
        integrable_compact_cont (μ.prod μ)
          (((continuous_const.mul (hcontX.comp (cont_sl_val.comp
            (continuous_const.mul continuous_fst)))).mul (hcontY.comp (cont_sl_val.comp
            (continuous_const.mul continuous_snd)))).smul
            (hc0.comp (continuous_const.prodMk (continuous_const.prodMk continuous_fst))))
          (hKX.prod hKY) fun p hp ↦ by
            by_cases h1 : g⁻¹ * p.1 ∈
                tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) u.1)
            · have h2 : g⁻¹ * p.2 ∉
                  tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
                    leftDiff Y (symBump μ) u.1) :=
                fun hm ↦ hp ⟨⟨g⁻¹ * p.1, h1, mul_inv_cancel_left g p.1⟩,
                  ⟨g⁻¹ * p.2, hm, mul_inv_cancel_left g p.2⟩⟩
              rw [image_eq_zero_of_notMem_tsupport
                (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) u.1) h2,
                mul_zero, zero_smul]
            · rw [image_eq_zero_of_notMem_tsupport
                (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) u.1) h1,
                mul_zero, zero_mul, zero_smul]
      rw [MeasureTheory.integral_prod _ hi2]
      refine integral_eq_zero_of_ae (.of_forall fun v2 ↦ ?_)
      dsimp only
      have hfac : ∀ v3 : Matrix.SpecialLinearGroup (Fin N) 𝕜,
          (symBump μ (b⁻¹ * v1).1 * leftDiff X (symBump μ) (g⁻¹ * v2).1 *
            leftDiff Y (symBump μ) (g⁻¹ * v3).1) • homCocycle ρ γ 1 v1 v2 =
          leftDiff Y (symBump μ) (g⁻¹ * v3).1 • ((symBump μ (b⁻¹ * v1).1 *
            leftDiff X (symBump μ) (g⁻¹ * v2).1) • homCocycle ρ γ 1 v1 v2) := fun v3 ↦ by
        rw [smul_smul]
        congr 1
        ring
      simp_rw [hfac, integral_smul_const,
        integral_mul_left_eq_self
          (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) u.1) g⁻¹,
        integral_leftDiff_bump μ Y hY, zero_smul]
      rfl
    rw [ht1, ht2, ht3, sub_zero, add_zero]
  have hrho : ρ g (cocyclePair μ ρ γ X Y) =
      ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (g⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
          leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) • homCocycle ρ γ v.1 v.2.1 v.2.2
          ∂(μ.prod (μ.prod μ)) := by
    have hI0 : Integrable (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ u.1.1 * leftDiff X (symBump μ) u.2.1.1 * leftDiff Y (symBump μ) u.2.2.1) •
          homCocycle ρ γ u.1 u.2.1 u.2.2) (μ.prod (μ.prod μ)) :=
      integrable_compact_cont (μ.prod (μ.prod μ))
        (((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp continuous_fst)).mul
          (hcontX.comp (cont_sl_val.comp (continuous_fst.comp continuous_snd)))).mul
          (hcontY.comp (cont_sl_val.comp (continuous_snd.comp continuous_snd)))).smul hc0)
        (hS.prod (hSX.prod hSY)) fun u hu ↦ by
          have h1 : (symBump μ (1⁻¹ * u.1).1 * leftDiff X (symBump μ) (1⁻¹ * u.2.1).1 *
              leftDiff Y (symBump μ) (1⁻¹ * u.2.2).1) • homCocycle ρ γ u.1 u.2.1 u.2.2 = 0 :=
            triple_prod_zero (a := 1) (b := 1) (c := 1)
              (fun hm ↦ hu (by simpa only [one_mul, Set.image_id'] using hm)) _
          simpa only [inv_one, one_mul] using h1
    have hIg : Integrable (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ (g⁻¹ * v.1).1 * leftDiff X (symBump μ) (g⁻¹ * v.2.1).1 *
          leftDiff Y (symBump μ) (g⁻¹ * v.2.2).1) • homCocycle ρ γ v.1 v.2.1 v.2.2)
        (μ.prod (μ.prod μ)) :=
      integrable_compact_cont (μ.prod (μ.prod μ))
        (((((contDiff_symBump μ).continuous.comp
            (cont_sl_val.comp (continuous_const.mul continuous_fst))).mul
          (hcontX.comp (cont_sl_val.comp
            (continuous_const.mul (continuous_fst.comp continuous_snd))))).mul
          (hcontY.comp (cont_sl_val.comp
            (continuous_const.mul (continuous_snd.comp continuous_snd))))).smul hc0)
        ((hS.image (continuous_const_mul g)).prod
          ((hSX.image (continuous_const_mul g)).prod (hSY.image (continuous_const_mul g))))
        (fun _ hv ↦ triple_prod_zero hv _)
    unfold cocyclePair
    rw [← (ρ g).integral_comp_comm hI0]
    have hpush : ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
          ρ g ((symBump μ u.1.1 * leftDiff X (symBump μ) u.2.1.1 *
            leftDiff Y (symBump μ) u.2.2.1) • homCocycle ρ γ u.1 u.2.1 u.2.2)
          ∂(μ.prod (μ.prod μ)) =
        ∫ u : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
          (symBump μ u.1.1 * leftDiff X (symBump μ) u.2.1.1 * leftDiff Y (symBump μ) u.2.2.1) •
            homCocycle ρ γ (g * u.1) (g * u.2.1) (g * u.2.2) ∂(μ.prod (μ.prod μ)) := by
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [map_smul, homCocycle_equiv]
    rw [hpush]
    have hIpush : Integrable (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ u.1.1 * leftDiff X (symBump μ) u.2.1.1 * leftDiff Y (symBump μ) u.2.2.1) •
          homCocycle ρ γ (g * u.1) (g * u.2.1) (g * u.2.2)) (μ.prod (μ.prod μ)) := by
      have heq : (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          (ρ g) ((symBump μ u.1.1 * leftDiff X (symBump μ) u.2.1.1 *
            leftDiff Y (symBump μ) u.2.2.1) • homCocycle ρ γ u.1 u.2.1 u.2.2)) =
          fun u ↦ (symBump μ u.1.1 * leftDiff X (symBump μ) u.2.1.1 *
            leftDiff Y (symBump μ) u.2.2.1) •
            homCocycle ρ γ (g * u.1) (g * u.2.1) (g * u.2.2) :=
        funext fun u ↦ by rw [map_smul, homCocycle_equiv]
      exact heq ▸ (ρ g).integrable_comp hI0
    rw [MeasureTheory.integral_prod _ hIpush, MeasureTheory.integral_prod _ hIg]
    conv_rhs => rw [← integral_mul_left_eq_self _ g]
    refine integral_congr_ae (.of_forall fun u1 ↦ ?_)
    dsimp only
    have hL2 : Integrable (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ u1.1 * leftDiff X (symBump μ) p.1.1 * leftDiff Y (symBump μ) p.2.1) •
          homCocycle ρ γ (g * u1) (g * p.1) (g * p.2)) (μ.prod μ) :=
      integrable_compact_cont (μ.prod μ)
        (((continuous_const.mul (hcontX.comp (cont_sl_val.comp continuous_fst))).mul
          (hcontY.comp (cont_sl_val.comp continuous_snd))).smul
          (hc0.comp (continuous_const.prodMk ((continuous_const.mul continuous_fst).prodMk
            (continuous_const.mul continuous_snd)))))
        (hSX.prod hSY) fun p hp ↦ by
          by_cases h1 : p.1 ∈
              tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) x.1)
          · have h2 : p.2 ∉
                tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
                  leftDiff Y (symBump μ) x.1) := fun hm ↦ hp ⟨h1, hm⟩
            rw [image_eq_zero_of_notMem_tsupport
              (f := fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) x.1) h2,
              mul_zero, zero_smul]
          · rw [image_eq_zero_of_notMem_tsupport
              (f := fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) x.1) h1,
              mul_zero, zero_mul, zero_smul]
    have hR2 : Integrable (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ (g⁻¹ * (g * u1)).1 * leftDiff X (symBump μ) (g⁻¹ * p.1).1 *
          leftDiff Y (symBump μ) (g⁻¹ * p.2).1) • homCocycle ρ γ (g * u1) p.1 p.2) (μ.prod μ) :=
      integrable_compact_cont (μ.prod μ)
        (((continuous_const.mul (hcontX.comp (cont_sl_val.comp
          (continuous_const.mul continuous_fst)))).mul (hcontY.comp (cont_sl_val.comp
          (continuous_const.mul continuous_snd)))).smul
          (hc0.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))))
        ((hSX.image (continuous_const_mul g)).prod (hSY.image (continuous_const_mul g)))
        fun p hp ↦ by
          by_cases h1 : g⁻¹ * p.1 ∈
              tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) x.1)
          · have h2 : g⁻¹ * p.2 ∉
                tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
                  leftDiff Y (symBump μ) x.1) :=
              fun hm ↦ hp ⟨⟨g⁻¹ * p.1, h1, mul_inv_cancel_left g p.1⟩,
                ⟨g⁻¹ * p.2, hm, mul_inv_cancel_left g p.2⟩⟩
            rw [image_eq_zero_of_notMem_tsupport
              (f := fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) x.1) h2,
              mul_zero, zero_smul]
          · rw [image_eq_zero_of_notMem_tsupport
              (f := fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) x.1) h1,
              mul_zero, zero_mul, zero_smul]
    rw [MeasureTheory.integral_prod _ hL2, MeasureTheory.integral_prod _ hR2]
    conv_rhs => rw [← integral_mul_left_eq_self _ g]
    refine integral_congr_ae (.of_forall fun u2 ↦ ?_)
    dsimp only
    conv_rhs => rw [← integral_mul_left_eq_self _ g]
    refine integral_congr_ae (.of_forall fun u3 ↦ ?_)
    simp only [inv_mul_cancel_left]
  rw [hrho, hzero_int g, ← hzero_int a]

/-- `cocycleForm μ ρ γ` belongs to `formTwoSub ρ` (`\label{thm:gs-scf-closed}`). -/
theorem cocycleForm_mem (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ) :
    cocycleForm μ ρ γ ∈ formTwoSub ρ := by
  have hc0 := homCocycle_cont hsc hγ_cont
  have hpair_k : ∀ (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
      (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
      ρ k (cocyclePair μ ρ γ (symBasis 𝕜 N a).val (symBasis 𝕜 N b).val) =
      ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) •
        cocyclePair μ ρ γ (symBasis 𝕜 N p).val (symBasis 𝕜 N q).val := fun k hk a b ↦ by
    rw [cocyclePair_shift μ hsc hγ_cont hγ_coc 1 k (symBasis 𝕜 N a).tr (symBasis 𝕜 N b).tr]
    have hconj_ld : ∀ (x : Fin (Module.finrank ℝ (SymLie 𝕜 N)))
        (v : Matrix.SpecialLinearGroup (Fin N) 𝕜),
        leftDiff (symBasis 𝕜 N x).val (symBump μ) (k⁻¹ * v).1 =
        ∑ p, conjMat k hk x p * leftDiff (symBasis 𝕜 N p).val (symBump μ) v.1 := fun x v ↦ by
      rw [leftDiff_conj_bump μ hk _ (symBasis 𝕜 N x).tr v]
      have hexp : k.1 * (symBasis 𝕜 N x).val * k.1ᴴ =
          ∑ p, conjMat k hk x p • (symBasis 𝕜 N p).val := by
        have hs := congrArg SymLie.toMat
          ((symBasis 𝕜 N).sum_repr' (conjSym k hk (symBasis 𝕜 N x)))
        rw [map_sum] at hs
        change _ = (conjSym k hk (symBasis 𝕜 N x)).val at hs
        rw [← conjSym_val k hk (symBasis 𝕜 N x), ← hs]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_smul, real_inner_comm]
        rfl
      rw [hexp]
      exact leftDiff_sum Finset.univ (fun p ↦ conjMat k hk x p)
        (fun p ↦ (symBasis 𝕜 N p).val) (symBump μ) v.1
    have hint_pq : ∀ p q : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        Integrable (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          (symBump μ v.1.1 * leftDiff (symBasis 𝕜 N p).val (symBump μ) v.2.1.1 *
            leftDiff (symBasis 𝕜 N q).val (symBump μ) v.2.2.1) •
            homCocycle ρ γ v.1 v.2.1 v.2.2) (μ.prod (μ.prod μ)) := fun p q ↦ by
      have hSp := compact_leftDiff _ (symBasis 𝕜 N p).tr (contDiff_symBump μ) (compact_symBump μ)
      have hSq := compact_leftDiff _ (symBasis 𝕜 N q).tr (contDiff_symBump μ) (compact_symBump μ)
      refine integrable_compact_cont (μ.prod (μ.prod μ))
        (((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp continuous_fst)).mul
          ((contDiff_leftDiff _ (contDiff_symBump μ)).continuous.comp
            (cont_sl_val.comp (continuous_fst.comp continuous_snd)))).mul
          ((contDiff_leftDiff _ (contDiff_symBump μ)).continuous.comp
            (cont_sl_val.comp (continuous_snd.comp continuous_snd)))).smul hc0)
        ((compact_symBump μ).prod (hSp.prod hSq)) fun v hv ↦ by
          have h1 := triple_prod_zero (a := 1) (b := 1) (c := 1)
            (f1 := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1)
            (f2 := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
              leftDiff (symBasis 𝕜 N p).val (symBump μ) u.1)
            (f3 := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
              leftDiff (symBasis 𝕜 N q).val (symBump μ) u.1)
            (v := v) (fun hm ↦ hv (by simpa only [one_mul, Set.image_id'] using hm))
            (homCocycle ρ γ v.1 v.2.1 v.2.2)
          simpa only [inv_one, one_mul] using h1
    have hpt : (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ (1⁻¹ * v.1).1 * leftDiff (symBasis 𝕜 N a).val (symBump μ) (k⁻¹ * v.2.1).1 *
          leftDiff (symBasis 𝕜 N b).val (symBump μ) (k⁻¹ * v.2.2).1) •
          homCocycle ρ γ v.1 v.2.1 v.2.2) =
        fun v ↦ ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) •
          ((symBump μ v.1.1 * leftDiff (symBasis 𝕜 N p).val (symBump μ) v.2.1.1 *
            leftDiff (symBasis 𝕜 N q).val (symBump μ) v.2.2.1) •
            homCocycle ρ γ v.1 v.2.1 v.2.2) := funext fun v ↦ by
      rw [inv_one, one_mul, hconj_ld a v.2.1, hconj_ld b v.2.2]
      have hsc : symBump μ v.1.1 *
          (∑ p, conjMat k hk a p * leftDiff (symBasis 𝕜 N p).val (symBump μ) v.2.1.1) *
          (∑ q, conjMat k hk b q * leftDiff (symBasis 𝕜 N q).val (symBump μ) v.2.2.1) =
          ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) *
            (symBump μ v.1.1 * leftDiff (symBasis 𝕜 N p).val (symBump μ) v.2.1.1 *
              leftDiff (symBasis 𝕜 N q).val (symBump μ) v.2.2.1) := by
        have h1 : symBump μ v.1.1 *
            (∑ p, conjMat k hk a p * leftDiff (symBasis 𝕜 N p).val (symBump μ) v.2.1.1) =
            ∑ p, symBump μ v.1.1 *
              (conjMat k hk a p * leftDiff (symBasis 𝕜 N p).val (symBump μ) v.2.1.1) :=
          Finset.mul_sum _ _ _
        rw [h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsc, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun q _ ↦ mul_smul _ _ _
    have hint_pq_smul : ∀ p q, Integrable (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (conjMat k hk a p * conjMat k hk b q) •
          ((symBump μ v.1.1 * leftDiff (symBasis 𝕜 N p).val (symBump μ) v.2.1.1 *
            leftDiff (symBasis 𝕜 N q).val (symBump μ) v.2.2.1) •
            homCocycle ρ γ v.1 v.2.1 v.2.2)) (μ.prod (μ.prod μ)) :=
      fun p q ↦ (hint_pq p q).smul _
    rw [hpt, integral_sum Finset.univ _ fun p _ ↦
      integrable_sum Finset.univ _ fun q _ ↦ hint_pq_smul p q]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_sum Finset.univ _ fun q _ ↦ hint_pq_smul p q]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_smul]
    rfl
  refine ⟨fun a b ↦ by
      simp only [cocycleForm_apply]
      abel,
    fun k hk a b ↦ ?_⟩
  simp only [cocycleForm_apply, map_sub, hpair_k k hk a b, hpair_k k hk b a]
  have hsw : ∑ p, ∑ q, (conjMat k hk b p * conjMat k hk a q) •
      cocyclePair μ ρ γ (symBasis 𝕜 N p).val (symBasis 𝕜 N q).val =
      ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) •
      cocyclePair μ ρ γ (symBasis 𝕜 N q).val (symBasis 𝕜 N p).val := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm]
  rw [hsw, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ (smul_sub _ _ _).symm

private theorem cocyclePair_hasDeriv (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    {X Y Z : Matrix (Fin N) (Fin N) 𝕜} (hX : X.trace = 0) (hY : Y.trace = 0) (hZ : Z.trace = 0) :
    HasLieDeriv ρ Z hZ (cocyclePair μ ρ γ X Y)
      (∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ v.1.1 *
          (leftDiff Z (leftDiff X (symBump μ)) v.2.1.1 * leftDiff Y (symBump μ) v.2.2.1 +
           leftDiff X (symBump μ) v.2.1.1 * leftDiff Z (leftDiff Y (symBump μ)) v.2.2.1)) •
          homCocycle ρ γ v.1 v.2.1 v.2.2 ∂(μ.prod (μ.prod μ))) := by
  have hS := compact_symBump μ
  have hSX := compact_leftDiff X hX (contDiff_symBump μ) (compact_symBump μ)
  have hSY := compact_leftDiff Y hY (contDiff_symBump μ) (compact_symBump μ)
  have hSZX := compact_leftDiff Z hZ (contDiff_leftDiff X (contDiff_symBump μ)) hSX
  have hSZY := compact_leftDiff Z hZ (contDiff_leftDiff Y (contDiff_symBump μ)) hSY
  have hc0 := homCocycle_cont hsc hγ_cont
  let e : ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
    fun t ↦ slExp (t • Z) (by rw [Matrix.trace_smul, hZ, smul_zero])
  let em : ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
    fun t ↦ slExp ((-t) • Z) (by rw [Matrix.trace_smul, hZ, smul_zero])
  have hem_eq : ∀ t, (e t)⁻¹ = em t := fun t ↦ by
    dsimp only [e, em]
    rw [slExp_neg]
    congr 1
    rw [neg_smul]
  have hem_cont : Continuous em := (cont_slExp Z hZ).comp continuous_neg
  have hcurve : (fun t : ℝ ↦ ρ (e t) (cocyclePair μ ρ γ X Y)) =
      fun t ↦ ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ v.1.1 * leftDiff X (symBump μ) (em t * v.2.1).1 *
          leftDiff Y (symBump μ) (em t * v.2.2).1) •
          homCocycle ρ γ v.1 v.2.1 v.2.2 ∂(μ.prod (μ.prod μ)) := funext fun t ↦ by
    rw [cocyclePair_shift μ hsc hγ_cont hγ_coc 1 (e t) hX hY]
    simp only [inv_one, one_mul, hem_eq t]
  change HasDerivAt (fun t : ℝ ↦ ρ (e t) (cocyclePair μ ρ γ X Y)) _ 0
  rw [hcurve]
  have hd := compact_int_deriv (μ.prod (μ.prod μ))
    (F := fun t (v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜) ↦
      (symBump μ v.1.1 * leftDiff X (symBump μ) (em t * v.2.1).1 *
        leftDiff Y (symBump μ) (em t * v.2.2).1) • homCocycle ρ γ v.1 v.2.1 v.2.2)
    (F' := fun t (v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜) ↦
      (symBump μ v.1.1 *
        (leftDiff Z (leftDiff X (symBump μ)) (em t * v.2.1).1 *
          leftDiff Y (symBump μ) (em t * v.2.2).1 +
         leftDiff X (symBump μ) (em t * v.2.1).1 *
          leftDiff Z (leftDiff Y (symBump μ)) (em t * v.2.2).1)) •
        homCocycle ρ γ v.1 v.2.1 v.2.2)
    (t₀ := 0)
    (((((contDiff_symBump μ).continuous.comp
        (cont_sl_val.comp (continuous_fst.comp continuous_snd))).mul
      ((contDiff_leftDiff X (contDiff_symBump μ)).continuous.comp
        (cont_sl_val.comp ((hem_cont.comp continuous_fst).mul
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))))).mul
      ((contDiff_leftDiff Y (contDiff_symBump μ)).continuous.comp
        (cont_sl_val.comp ((hem_cont.comp continuous_fst).mul
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).smul
      (hc0.comp continuous_snd))
    ((((contDiff_symBump μ).continuous.comp
        (cont_sl_val.comp (continuous_fst.comp continuous_snd))).mul
      ((((contDiff_leftDiff Z (contDiff_leftDiff X (contDiff_symBump μ))).continuous.comp
          (cont_sl_val.comp ((hem_cont.comp continuous_fst).mul
            (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
        ((contDiff_leftDiff Y (contDiff_symBump μ)).continuous.comp
          (cont_sl_val.comp ((hem_cont.comp continuous_fst).mul
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).add
      (((contDiff_leftDiff X (contDiff_symBump μ)).continuous.comp
          (cont_sl_val.comp ((hem_cont.comp continuous_fst).mul
            (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
        ((contDiff_leftDiff Z (contDiff_leftDiff Y (contDiff_symBump μ))).continuous.comp
          (cont_sl_val.comp ((hem_cont.comp continuous_fst).mul
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))).smul
      (hc0.comp continuous_snd))
    (fun t v ↦ by
      have hdX := hasDerivAt_leftDiff Z hZ (contDiff_leftDiff X (contDiff_symBump μ)) v.2.1 t
      have hdY := hasDerivAt_leftDiff Z hZ (contDiff_leftDiff Y (contDiff_symBump μ)) v.2.2 t
      have hmul := (hdX.mul hdY).const_mul (symBump μ v.1.1)
      have hsm := hmul.smul_const (homCocycle ρ γ v.1 v.2.1 v.2.2)
      refine hsm.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
      dsimp only [Pi.mul_apply, em]
      rw [mul_assoc])
    (by
      let T1 := tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) u.1)
        ∪ tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          leftDiff Z (leftDiff X (symBump μ)) u.1)
      let T2 := tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) u.1)
        ∪ tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          leftDiff Z (leftDiff Y (symBump μ)) u.1)
      have hT1 : IsCompact T1 := hSX.union hSZX
      have hT2 : IsCompact T2 := hSY.union hSZY
      let K1 := (fun p : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ (em p.1)⁻¹ * p.2) ''
        (Metric.closedBall (0 : ℝ) 1 ×ˢ T1)
      let K2 := (fun p : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ (em p.1)⁻¹ * p.2) ''
        (Metric.closedBall (0 : ℝ) 1 ×ˢ T2)
      have hK1 : IsCompact K1 := ((isCompact_closedBall (0 : ℝ) 1).prod hT1).image
        ((hem_cont.inv.comp continuous_fst).mul continuous_snd)
      have hK2 : IsCompact K2 := ((isCompact_closedBall (0 : ℝ) 1).prod hT2).image
        ((hem_cont.inv.comp continuous_fst).mul continuous_snd)
      refine ⟨1, one_pos,
        tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) ×ˢ (K1 ×ˢ K2),
        hS.prod (hK1.prod hK2), fun t ht v hv ↦ ?_⟩
      by_cases h1 : v.1 ∈ tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1)
      · by_cases h2 : em t * v.2.1 ∈ T1
        · have h3 : em t * v.2.2 ∉ T2 := fun hm ↦ hv ⟨h1,
            ⟨(t, em t * v.2.1), ⟨Metric.ball_subset_closedBall ht, h2⟩, by simp⟩,
            ⟨(t, em t * v.2.2), ⟨Metric.ball_subset_closedBall ht, hm⟩, by simp⟩⟩
          rw [image_eq_zero_of_notMem_tsupport
              (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) u.1)
              (fun hm ↦ h3 (Or.inl hm)),
            image_eq_zero_of_notMem_tsupport
              (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
                leftDiff Z (leftDiff Y (symBump μ)) u.1) (fun hm ↦ h3 (Or.inr hm))]
          simp
        · rw [image_eq_zero_of_notMem_tsupport
              (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) u.1)
              (fun hm ↦ h2 (Or.inl hm)),
            image_eq_zero_of_notMem_tsupport
              (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
                leftDiff Z (leftDiff X (symBump μ)) u.1) (fun hm ↦ h2 (Or.inr hm))]
          simp
      · rw [image_eq_zero_of_notMem_tsupport
            (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) h1]
        simp)
  have hem0 : em 0 = 1 := by
    ext i j
    rw [slExp_val, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.SpecialLinearGroup.coe_one]
  simpa only [hem0, one_mul] using hd

/-- `cocycleForm μ ρ γ` is entrywise `C^1` (`IsDiffTwo`) (`\label{thm:gs-scf-closed}`). -/
theorem cocycleForm_diff (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ) :
    IsDiffTwo ρ (cocycleForm μ ρ γ) := by
  have hc0 := homCocycle_cont hsc hγ_cont
  have hdiff_pair : ∀ {X Y : Matrix (Fin N) (Fin N) 𝕜}, X.trace = 0 → Y.trace = 0 →
      IsDiffVec ρ (cocyclePair μ ρ γ X Y) := fun {X Y} hX hY ↦ by
    have hSX := compact_leftDiff X hX (contDiff_symBump μ) (compact_symBump μ)
    have hSY := compact_leftDiff Y hY (contDiff_symBump μ) (compact_symBump μ)
    let D : Matrix (Fin N) (Fin N) 𝕜 → W := fun Z ↦
      ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ v.1.1 *
          (leftDiff Z (leftDiff X (symBump μ)) v.2.1.1 * leftDiff Y (symBump μ) v.2.2.1 +
           leftDiff X (symBump μ) v.2.1.1 * leftDiff Z (leftDiff Y (symBump μ)) v.2.2.1)) •
          homCocycle ρ γ v.1 v.2.1 v.2.2 ∂(μ.prod (μ.prod μ))
    have hI : ∀ (Z : Matrix (Fin N) (Fin N) 𝕜), Z.trace = 0 →
        Integrable (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          (symBump μ v.1.1 *
            (leftDiff Z (leftDiff X (symBump μ)) v.2.1.1 * leftDiff Y (symBump μ) v.2.2.1 +
             leftDiff X (symBump μ) v.2.1.1 * leftDiff Z (leftDiff Y (symBump μ)) v.2.2.1)) •
            homCocycle ρ γ v.1 v.2.1 v.2.2) (μ.prod (μ.prod μ)) := fun Z hZ ↦ by
      have hSZX := compact_leftDiff Z hZ (contDiff_leftDiff X (contDiff_symBump μ)) hSX
      have hSZY := compact_leftDiff Z hZ (contDiff_leftDiff Y (contDiff_symBump μ)) hSY
      let T1 := tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) u.1)
        ∪ tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          leftDiff Z (leftDiff X (symBump μ)) u.1)
      let T2 := tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) u.1)
        ∪ tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          leftDiff Z (leftDiff Y (symBump μ)) u.1)
      refine integrable_compact_cont (μ.prod (μ.prod μ))
        ((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp continuous_fst)).mul
          ((((contDiff_leftDiff Z (contDiff_leftDiff X (contDiff_symBump μ))).continuous.comp
            (cont_sl_val.comp (continuous_fst.comp continuous_snd))).mul
            ((contDiff_leftDiff Y (contDiff_symBump μ)).continuous.comp
              (cont_sl_val.comp (continuous_snd.comp continuous_snd)))).add
          (((contDiff_leftDiff X (contDiff_symBump μ)).continuous.comp
            (cont_sl_val.comp (continuous_fst.comp continuous_snd))).mul
            ((contDiff_leftDiff Z (contDiff_leftDiff Y (contDiff_symBump μ))).continuous.comp
              (cont_sl_val.comp (continuous_snd.comp continuous_snd)))))).smul hc0)
        ((compact_symBump μ).prod ((hSX.union hSZX).prod (hSY.union hSZY))) fun v hv ↦ by
          by_cases h1 : v.1 ∈ tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1)
          · by_cases h2 : v.2.1 ∈ T1
            · have h3 : v.2.2 ∉ T2 := fun hm ↦ hv ⟨h1, h2, hm⟩
              rw [image_eq_zero_of_notMem_tsupport
                  (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) u.1)
                  (fun hm ↦ h3 (Or.inl hm)),
                image_eq_zero_of_notMem_tsupport
                  (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
                    leftDiff Z (leftDiff Y (symBump μ)) u.1) (fun hm ↦ h3 (Or.inr hm))]
              simp
            · rw [image_eq_zero_of_notMem_tsupport
                  (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff X (symBump μ) u.1)
                  (fun hm ↦ h2 (Or.inl hm)),
                image_eq_zero_of_notMem_tsupport
                  (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
                    leftDiff Z (leftDiff X (symBump μ)) u.1) (fun hm ↦ h2 (Or.inr hm))]
              simp
          · rw [image_eq_zero_of_notMem_tsupport
                (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) h1]
            simp
    let projSym : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] ℝ :=
      fun a ↦
        { toFun := fun Z ↦ RCLike.re (Z * (symBasis 𝕜 N a).val).trace
          map_add' := fun Z1 Z2 ↦ by rw [Matrix.add_mul, Matrix.trace_add, map_add]
          map_smul' := fun r Z ↦ by
            rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜),
              smul_eq_mul, RCLike.re_ofReal_mul]
            rfl }
    let projSkew : Fin (Module.finrank ℝ (SkewLie 𝕜 N)) → Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] ℝ :=
      fun r ↦
        { toFun := fun Z ↦ -RCLike.re (Z * (skewBasis 𝕜 N r).val).trace
          map_add' := fun Z1 Z2 ↦ by
            rw [Matrix.add_mul, Matrix.trace_add, map_add]
            ring
          map_smul' := fun c Z ↦ by
            rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜),
              smul_eq_mul, RCLike.re_ofReal_mul]
            change -(c * _) = c * -_
            ring }
    let L : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] W :=
      (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)), (projSym a).smulRight (D (symBasis 𝕜 N a).val)) +
      (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        (projSkew r).smulRight (D (skewBasis 𝕜 N r).val))
    refine ⟨L, fun Z hZ ↦ ?_⟩
    have hLZ : D Z = L Z := by
      have hcd := cartan_decomp Z hZ
      have hpt : (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          (symBump μ v.1.1 *
            (leftDiff Z (leftDiff X (symBump μ)) v.2.1.1 * leftDiff Y (symBump μ) v.2.2.1 +
             leftDiff X (symBump μ) v.2.1.1 * leftDiff Z (leftDiff Y (symBump μ)) v.2.2.1)) •
            homCocycle ρ γ v.1 v.2.1 v.2.2) =
          fun v ↦
            (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)), (projSym a Z) •
              ((symBump μ v.1.1 *
                (leftDiff (symBasis 𝕜 N a).val (leftDiff X (symBump μ)) v.2.1.1 *
                  leftDiff Y (symBump μ) v.2.2.1 +
                 leftDiff X (symBump μ) v.2.1.1 *
                  leftDiff (symBasis 𝕜 N a).val (leftDiff Y (symBump μ)) v.2.2.1)) •
                homCocycle ρ γ v.1 v.2.1 v.2.2)) +
            (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)), (projSkew r Z) •
              ((symBump μ v.1.1 *
                (leftDiff (skewBasis 𝕜 N r).val (leftDiff X (symBump μ)) v.2.1.1 *
                  leftDiff Y (symBump μ) v.2.2.1 +
                 leftDiff X (symBump μ) v.2.1.1 *
                  leftDiff (skewBasis 𝕜 N r).val (leftDiff Y (symBump μ)) v.2.2.1)) •
                homCocycle ρ γ v.1 v.2.1 v.2.2)) := funext fun v ↦ by
        conv_lhs => rw [hcd]
        rw [leftDiff_add, leftDiff_add, leftDiff_sum, leftDiff_sum, leftDiff_sum, leftDiff_sum]
        have hadd_p : (∑ a, projSym a Z * leftDiff (symBasis 𝕜 N a).val (leftDiff X (symBump μ))
            v.2.1.1) * leftDiff Y (symBump μ) v.2.2.1 +
            leftDiff X (symBump μ) v.2.1.1 *
              (∑ a, projSym a Z * leftDiff (symBasis 𝕜 N a).val (leftDiff Y (symBump μ)) v.2.2.1) =
            ∑ a, projSym a Z *
              (leftDiff (symBasis 𝕜 N a).val (leftDiff X (symBump μ)) v.2.1.1 *
                leftDiff Y (symBump μ) v.2.2.1 +
               leftDiff X (symBump μ) v.2.1.1 *
                leftDiff (symBasis 𝕜 N a).val (leftDiff Y (symBump μ)) v.2.2.1) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        have hadd_k : (∑ r, projSkew r Z * leftDiff (skewBasis 𝕜 N r).val (leftDiff X (symBump μ))
            v.2.1.1) * leftDiff Y (symBump μ) v.2.2.1 +
            leftDiff X (symBump μ) v.2.1.1 *
              (∑ r, projSkew r Z * leftDiff (skewBasis 𝕜 N r).val (leftDiff Y (symBump μ))
                v.2.2.1) =
            ∑ r, projSkew r Z *
              (leftDiff (skewBasis 𝕜 N r).val (leftDiff X (symBump μ)) v.2.1.1 *
                leftDiff Y (symBump μ) v.2.2.1 +
               leftDiff X (symBump μ) v.2.1.1 *
                leftDiff (skewBasis 𝕜 N r).val (leftDiff Y (symBump μ)) v.2.2.1) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        have hcomb : symBump μ v.1.1 *
            (((∑ a, projSym a Z * leftDiff (symBasis 𝕜 N a).val (leftDiff X (symBump μ)) v.2.1.1) +
              (∑ r, projSkew r Z * leftDiff (skewBasis 𝕜 N r).val (leftDiff X (symBump μ))
                v.2.1.1)) * leftDiff Y (symBump μ) v.2.2.1 +
             leftDiff X (symBump μ) v.2.1.1 *
              ((∑ a, projSym a Z * leftDiff (symBasis 𝕜 N a).val (leftDiff Y (symBump μ)) v.2.2.1) +
               (∑ r, projSkew r Z * leftDiff (skewBasis 𝕜 N r).val (leftDiff Y (symBump μ))
                 v.2.2.1))) =
            (∑ a, projSym a Z * (symBump μ v.1.1 *
              (leftDiff (symBasis 𝕜 N a).val (leftDiff X (symBump μ)) v.2.1.1 *
                leftDiff Y (symBump μ) v.2.2.1 +
               leftDiff X (symBump μ) v.2.1.1 *
                leftDiff (symBasis 𝕜 N a).val (leftDiff Y (symBump μ)) v.2.2.1))) +
            (∑ r, projSkew r Z * (symBump μ v.1.1 *
              (leftDiff (skewBasis 𝕜 N r).val (leftDiff X (symBump μ)) v.2.1.1 *
                leftDiff Y (symBump μ) v.2.2.1 +
               leftDiff X (symBump μ) v.2.1.1 *
                leftDiff (skewBasis 𝕜 N r).val (leftDiff Y (symBump μ)) v.2.2.1))) := by
          have hr1 : ((∑ a, projSym a Z * leftDiff (symBasis 𝕜 N a).val (leftDiff X (symBump μ))
              v.2.1.1) + (∑ r, projSkew r Z * leftDiff (skewBasis 𝕜 N r).val
                (leftDiff X (symBump μ)) v.2.1.1)) * leftDiff Y (symBump μ) v.2.2.1 +
              leftDiff X (symBump μ) v.2.1.1 *
                ((∑ a, projSym a Z * leftDiff (symBasis 𝕜 N a).val (leftDiff Y (symBump μ))
                  v.2.2.1) + (∑ r, projSkew r Z * leftDiff (skewBasis 𝕜 N r).val
                    (leftDiff Y (symBump μ)) v.2.2.1)) =
              ((∑ a, projSym a Z * leftDiff (symBasis 𝕜 N a).val (leftDiff X (symBump μ)) v.2.1.1) *
                  leftDiff Y (symBump μ) v.2.2.1 +
                leftDiff X (symBump μ) v.2.1.1 *
                  (∑ a, projSym a Z * leftDiff (symBasis 𝕜 N a).val (leftDiff Y (symBump μ))
                    v.2.2.1)) +
              ((∑ r, projSkew r Z * leftDiff (skewBasis 𝕜 N r).val (leftDiff X (symBump μ))
                  v.2.1.1) * leftDiff Y (symBump μ) v.2.2.1 +
                leftDiff X (symBump μ) v.2.1.1 *
                  (∑ r, projSkew r Z * leftDiff (skewBasis 𝕜 N r).val (leftDiff Y (symBump μ))
                    v.2.2.1)) := by ring
          rw [hr1, hadd_p, hadd_k, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun a _ ↦ by ring
          · refine Finset.sum_congr rfl fun r _ ↦ by ring
        refine (congrArg (· • homCocycle ρ γ v.1 v.2.1 v.2.2) hcomb).trans ?_
        rw [add_smul, Finset.sum_smul, Finset.sum_smul]
        congr 1
        · refine Finset.sum_congr rfl fun a _ ↦ mul_smul _ _ _
        · refine Finset.sum_congr rfl fun r _ ↦ mul_smul _ _ _
      have hI_sym : ∀ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          Integrable (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
            Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            (projSym a Z) • ((symBump μ v.1.1 *
              (leftDiff (symBasis 𝕜 N a).val (leftDiff X (symBump μ)) v.2.1.1 *
                leftDiff Y (symBump μ) v.2.2.1 +
               leftDiff X (symBump μ) v.2.1.1 *
                leftDiff (symBasis 𝕜 N a).val (leftDiff Y (symBump μ)) v.2.2.1)) •
              homCocycle ρ γ v.1 v.2.1 v.2.2)) (μ.prod (μ.prod μ)) :=
        fun a ↦ (hI _ (symBasis 𝕜 N a).tr).smul _
      have hI_sk : ∀ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          Integrable (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
            Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            (projSkew r Z) • ((symBump μ v.1.1 *
              (leftDiff (skewBasis 𝕜 N r).val (leftDiff X (symBump μ)) v.2.1.1 *
                leftDiff Y (symBump μ) v.2.2.1 +
               leftDiff X (symBump μ) v.2.1.1 *
                leftDiff (skewBasis 𝕜 N r).val (leftDiff Y (symBump μ)) v.2.2.1)) •
              homCocycle ρ γ v.1 v.2.1 v.2.2)) (μ.prod (μ.prod μ)) :=
        fun r ↦ (hI _ (skewBasis 𝕜 N r).tr).smul _
      dsimp only [D]
      rw [hpt, integral_add
        (integrable_sum Finset.univ _ fun a _ ↦ hI_sym a)
        (integrable_sum Finset.univ _ fun r _ ↦ hI_sk r),
        integral_sum Finset.univ _ fun a _ ↦ hI_sym a,
        integral_sum Finset.univ _ fun r _ ↦ hI_sk r]
      simp_rw [integral_smul]
      simp only [L, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
      rfl
    rw [← hLZ]
    exact cocyclePair_hasDeriv μ hsc hγ_cont hγ_coc hX hY hZ
  intro a b
  obtain ⟨L1, hL1⟩ := hdiff_pair (symBasis 𝕜 N a).tr (symBasis 𝕜 N b).tr
  obtain ⟨L2, hL2⟩ := hdiff_pair (symBasis 𝕜 N b).tr (symBasis 𝕜 N a).tr
  refine ⟨L1 - L2, fun Z hZ ↦ ?_⟩
  rw [cocycleForm_apply]
  have h1 := hL1 Z hZ
  have h2 := hasLieDeriv_smul (-1) (hL2 Z hZ)
  simpa only [LinearMap.sub_apply, neg_one_smul, ← sub_eq_add_neg] using hasLieDeriv_add h1 h2

/-- Closedness `extTwo ρ (cocycleForm μ ρ γ) = 0` (`\label{thm:gs-scf-closed}`). -/
theorem cocycleForm_closed (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ) :
    extTwo ρ (cocycleForm μ ρ γ) = 0 := by
  have hc0 := homCocycle_cont hsc hγ_cont
  let X := fun i : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ symBasis 𝕜 N i
  let T : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → Fin (Module.finrank ℝ (SymLie 𝕜 N)) →
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) → W := fun i j k ↦
    ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (symBump μ v.1.1 * leftDiff (X i).val (leftDiff (X j).val (symBump μ)) v.2.1.1 *
        leftDiff (X k).val (symBump μ) v.2.2.1) • homCocycle ρ γ v.1 v.2.1 v.2.2
      ∂(μ.prod (μ.prod μ))
  let U : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → Fin (Module.finrank ℝ (SymLie 𝕜 N)) →
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) → W := fun i j k ↦
    ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (symBump μ v.1.1 * leftDiff (X j).val (symBump μ) v.2.1.1 *
        leftDiff (X i).val (leftDiff (X k).val (symBump μ)) v.2.2.1) •
        homCocycle ρ γ v.1 v.2.1 v.2.2 ∂(μ.prod (μ.prod μ))
  have hT_sym : ∀ i j k, T i j k = T j i k := fun i j k ↦
    integral_congr_ae (.of_forall fun v ↦ by
      dsimp only
      rw [leftDiff_sym_comm μ (X i) (X j) v.2.1.1])
  have hU_sym : ∀ i j k, U i j k = U k j i := fun i j k ↦
    integral_congr_ae (.of_forall fun v ↦ by
      dsimp only
      rw [leftDiff_sym_comm μ (X i) (X k) v.2.2.1])
  have hIT : ∀ i j k, Integrable (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (symBump μ v.1.1 * leftDiff (X i).val (leftDiff (X j).val (symBump μ)) v.2.1.1 *
        leftDiff (X k).val (symBump μ) v.2.2.1) • homCocycle ρ γ v.1 v.2.1 v.2.2)
      (μ.prod (μ.prod μ)) := fun i j k ↦ by
    have hSj := compact_leftDiff _ (X j).tr (contDiff_symBump μ) (compact_symBump μ)
    have hSij := compact_leftDiff _ (X i).tr (contDiff_leftDiff _ (contDiff_symBump μ)) hSj
    have hSk := compact_leftDiff _ (X k).tr (contDiff_symBump μ) (compact_symBump μ)
    refine integrable_compact_cont (μ.prod (μ.prod μ))
      (((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp continuous_fst)).mul
        ((contDiff_leftDiff _ (contDiff_leftDiff _ (contDiff_symBump μ))).continuous.comp
          (cont_sl_val.comp (continuous_fst.comp continuous_snd)))).mul
        ((contDiff_leftDiff _ (contDiff_symBump μ)).continuous.comp
          (cont_sl_val.comp (continuous_snd.comp continuous_snd)))).smul hc0)
      ((compact_symBump μ).prod (hSij.prod hSk)) fun v hv ↦ by
        have h1 := triple_prod_zero (a := 1) (b := 1) (c := 1)
          (f1 := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1)
          (f2 := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            leftDiff (X i).val (leftDiff (X j).val (symBump μ)) u.1)
          (f3 := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            leftDiff (X k).val (symBump μ) u.1)
          (v := v) (fun hm ↦ hv (by simpa only [one_mul, Set.image_id'] using hm))
          (homCocycle ρ γ v.1 v.2.1 v.2.2)
        simpa only [inv_one, one_mul] using h1
  have hIU : ∀ i j k, Integrable (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (symBump μ v.1.1 * leftDiff (X j).val (symBump μ) v.2.1.1 *
        leftDiff (X i).val (leftDiff (X k).val (symBump μ)) v.2.2.1) •
        homCocycle ρ γ v.1 v.2.1 v.2.2) (μ.prod (μ.prod μ)) := fun i j k ↦ by
    have hSj := compact_leftDiff _ (X j).tr (contDiff_symBump μ) (compact_symBump μ)
    have hSk := compact_leftDiff _ (X k).tr (contDiff_symBump μ) (compact_symBump μ)
    have hSik := compact_leftDiff _ (X i).tr (contDiff_leftDiff _ (contDiff_symBump μ)) hSk
    refine integrable_compact_cont (μ.prod (μ.prod μ))
      (((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp continuous_fst)).mul
        ((contDiff_leftDiff _ (contDiff_symBump μ)).continuous.comp
          (cont_sl_val.comp (continuous_fst.comp continuous_snd)))).mul
        ((contDiff_leftDiff _ (contDiff_leftDiff _ (contDiff_symBump μ))).continuous.comp
          (cont_sl_val.comp (continuous_snd.comp continuous_snd)))).smul hc0)
      ((compact_symBump μ).prod (hSj.prod hSik)) fun v hv ↦ by
        have h1 := triple_prod_zero (a := 1) (b := 1) (c := 1)
          (f1 := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1)
          (f2 := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            leftDiff (X j).val (symBump μ) u.1)
          (f3 := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            leftDiff (X i).val (leftDiff (X k).val (symBump μ)) u.1)
          (v := v) (fun hm ↦ hv (by simpa only [one_mul, Set.image_id'] using hm))
          (homCocycle ρ γ v.1 v.2.1 v.2.2)
        simpa only [inv_one, one_mul] using h1
  have hder : ∀ i j k, lieDeriv ρ (X i).val (X i).tr ((cocycleForm μ ρ γ) (j, k)) =
      (T i j k + U i j k) - (T i k j + U i k j) := fun i j k ↦ by
    have h1 := cocyclePair_hasDeriv μ hsc hγ_cont hγ_coc (X j).tr (X k).tr (X i).tr
    have h2 := cocyclePair_hasDeriv μ hsc hγ_cont hγ_coc (X k).tr (X j).tr (X i).tr
    have hsplit : ∀ a b, (∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ v.1.1 *
          (leftDiff (X i).val (leftDiff (X a).val (symBump μ)) v.2.1.1 *
            leftDiff (X b).val (symBump μ) v.2.2.1 +
           leftDiff (X a).val (symBump μ) v.2.1.1 *
            leftDiff (X i).val (leftDiff (X b).val (symBump μ)) v.2.2.1)) •
          homCocycle ρ γ v.1 v.2.1 v.2.2 ∂(μ.prod (μ.prod μ))) = T i a b + U i a b := fun a b ↦ by
      rw [← integral_add (hIT i a b) (hIU i a b)]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      dsimp only
      rw [← add_smul]
      congr 1
      ring
    rw [hsplit j k] at h1
    rw [hsplit k j] at h2
    have hcomb := hasLieDeriv_add h1 (hasLieDeriv_smul (-1) h2)
    have heq := hcomb.eq_lieDeriv
    simpa only [cocycleForm_apply, neg_one_smul, ← sub_eq_add_neg] using heq
  ext ⟨a, b, c⟩
  rw [ext_two_apply]
  change lieDeriv ρ (X a).val (X a).tr ((cocycleForm μ ρ γ) (b, c)) +
    lieDeriv ρ (X b).val (X b).tr ((cocycleForm μ ρ γ) (c, a)) +
    lieDeriv ρ (X c).val (X c).tr ((cocycleForm μ ρ γ) (a, b)) = 0
  rw [hder a b c, hder b c a, hder c a b, hT_sym b a c, hT_sym c b a, hT_sym a c b,
    hU_sym c b a, hU_sym a c b, hU_sym b a c]
  abel

end SmoothForm

/-- Ground realization exercising `cocycleForm_apply` at `N = 3`
(`\label{prop:gs-scf-ground}`). -/
theorem ground_smooth_cocycle
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ)
    (a b : Fin (Module.finrank ℝ (SymLie ℝ 3))) :
    let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 3) ℝ) := borel _
    (cocycleForm (0 : Measure (Matrix.SpecialLinearGroup (Fin 3) ℝ)) ρ
      (fun _ ↦ (0 : ℝ))) (a, b) = 0 := by
  intro _
  rw [cocycleForm_apply]
  unfold cocyclePair
  simp [homCocycle_apply]

end PaperLib.Algebra.KTheory.GarlandSiegel.SmoothCocycleForm
