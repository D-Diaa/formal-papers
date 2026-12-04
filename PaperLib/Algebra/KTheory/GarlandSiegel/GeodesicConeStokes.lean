/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeIntegral

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Forward Geodesic Cone Stokes Theorem for Smooth Cocycles

Building on `GeodesicConeIntegral` (under standard Lean axioms), this module proves the forward
Van Est geodesic-cone Stokes identity:
`smoothCocycle μ ρ γ x y z + homCobdry (coneEdge μ ρ γ) x y z =
  coneFormInt ρ (cocycleForm μ ρ γ) x y z`,
together with a concrete ground witness `ground_geodesic_stokes` at `N = 3`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothKernelCocycle
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothCocycleForm
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeGeometry
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeIntegral
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothKernelCocycle
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothCocycleForm
open PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeGeometry
open PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeIntegral

namespace PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeStokes

private theorem cont_sl_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ g.1) :=
  continuous_subtype_val

private theorem integrable_sum {α ι W : Type} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup W] (s : Finset ι) (F : ι → α → W) (hF : ∀ i ∈ s, Integrable (F i) ν) :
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

private theorem integral_sum {α ι W : Type} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (s : Finset ι) (F : ι → α → W)
    (hF : ∀ i ∈ s, Integrable (F i) ν) :
    (∫ x, ∑ i ∈ s, F i x ∂ν) = ∑ i ∈ s, ∫ x, F i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hF i (Finset.mem_insert_self i s))
        (integrable_sum s F fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

private theorem leftDiff_sum {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {ι : Type} (s : Finset ι) (c : ι → ℝ)
    (B : ι → Matrix (Fin N) (Fin N) 𝕜) (f : Matrix (Fin N) (Fin N) 𝕜 → ℝ)
    (A : Matrix (Fin N) (Fin N) 𝕜) :
    leftDiff (∑ i ∈ s, c i • B i) f A = ∑ i ∈ s, c i * leftDiff (B i) f A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact leftDiff_zero _ _
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, leftDiff_add, leftDiff_smul, ih]

section ForwardStokes

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in
private theorem geo_raw_deriv (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (a y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) (v : ℝ) :
    HasDerivAt (fun s ↦ smoothCocycle μ ρ γ a (geoMap y z v) (geoMap y z s))
      (∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (a⁻¹ * w.1).1 * symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
          leftDiff (geoLog (y⁻¹ * z)).val (symBump μ) ((geoMap y z v)⁻¹ * w.2.2).1) •
          homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))) v := by
  have hc0 := homCocycle_cont hsc hγ_cont
  let S := tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1)
  have hS : IsCompact S := compact_symBump μ
  let Y := (geoLog (y⁻¹ * z)).val
  have hY : Y.trace = 0 := (geoLog (y⁻¹ * z)).tr
  have hinv_geo : ∀ s : ℝ, HasDerivAt (fun t ↦ (geoMap y z t)⁻¹.1)
      (-(Y * (geoMap y z s)⁻¹.1)) s := fun s ↦ by
    have hd := cone_inv_u y z z s 0
    have hfn : (fun t : ℝ ↦ (coneMap y z z t 0)⁻¹.1) = fun t ↦ (geoMap y z t)⁻¹.1 :=
      funext fun t ↦ by rw [(cone_v_zero y z z t).1]
    rw [hfn, (cone_v_zero y z z s).1, (cone_v_zero y z z s).2] at hd
    exact hd
  have hfun : (fun s ↦ smoothRaw μ ρ γ a (geoMap y z v) (geoMap y z s)) =
      fun s ↦ ∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (a⁻¹ * w.1).1 * symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
          symBump μ ((geoMap y z s)⁻¹ * w.2.2).1) •
          homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ)) :=
    funext fun s ↦ smoothRaw_shift μ hsc hγ_cont a (geoMap y z v) (geoMap y z s)
  have hraw_d : HasDerivAt (fun s ↦ smoothRaw μ ρ γ a (geoMap y z v) (geoMap y z s))
      (∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (a⁻¹ * w.1).1 * symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
          leftDiff Y (symBump μ) ((geoMap y z v)⁻¹ * w.2.2).1) •
          homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))) v := by
    rw [hfun]
    refine compact_int_deriv (μ.prod (μ.prod μ)) (t₀ := v)
      (F := fun s w ↦ (symBump μ (a⁻¹ * w.1).1 * symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
        symBump μ ((geoMap y z s)⁻¹ * w.2.2).1) • homCocycle ρ γ w.1 w.2.1 w.2.2)
      (F' := fun s w ↦ (symBump μ (a⁻¹ * w.1).1 * symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
        leftDiff Y (symBump μ) ((geoMap y z s)⁻¹ * w.2.2).1) •
        homCocycle ρ γ w.1 w.2.1 w.2.2)
      ((((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
          (continuous_fst.comp continuous_snd)))).mul
        ((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))))).mul
        ((contDiff_symBump μ).continuous.comp (cont_sl_val.comp
          (((geo_map_cont.comp
            ((continuous_const (y := (y, z))).prodMk continuous_fst)).inv).mul
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).smul
        (hc0.comp continuous_snd)))
      ((((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
          (continuous_fst.comp continuous_snd)))).mul
        ((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))))).mul
        ((contDiff_leftDiff Y (contDiff_symBump μ)).continuous.comp (cont_sl_val.comp
          (((geo_map_cont.comp
            ((continuous_const (y := (y, z))).prodMk continuous_fst)).inv).mul
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).smul
        (hc0.comp continuous_snd)))
      (fun t w ↦ (((curve_comp_deriv (contDiff_symBump μ) (hinv_geo t) w.2.2).const_mul
        (symBump μ (a⁻¹ * w.1).1 * symBump μ ((geoMap y z v)⁻¹ * w.2.1).1)).smul_const _))
      (by
        let K1 := (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ a * u) '' S
        let K2 := (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ geoMap y z v * u) '' S
        let K3 := (fun r : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            geoMap y z r.1 * r.2) '' (Metric.closedBall v 1 ×ˢ S)
        have hK1 : IsCompact K1 := hS.image (continuous_const_mul a)
        have hK2 : IsCompact K2 := hS.image (continuous_const_mul (geoMap y z v))
        have hK3 : IsCompact K3 := ((isCompact_closedBall v 1).prod hS).image
          ((geo_map_cont.comp ((continuous_const (y := (y, z))).prodMk continuous_fst)).mul
            continuous_snd)
        refine ⟨1, one_pos, K1 ×ˢ (K2 ×ˢ K3), hK1.prod (hK2.prod hK3), fun t ht w hw ↦ ?_⟩
        by_cases h1 : a⁻¹ * w.1 ∈ S
        · by_cases h2 : (geoMap y z v)⁻¹ * w.2.1 ∈ S
          · have h3 : (geoMap y z t)⁻¹ * w.2.2 ∉ S := fun hm ↦ hw
              ⟨⟨a⁻¹ * w.1, h1, mul_inv_cancel_left _ _⟩,
               ⟨(geoMap y z v)⁻¹ * w.2.1, h2, mul_inv_cancel_left _ _⟩,
               ⟨(t, (geoMap y z t)⁻¹ * w.2.2), ⟨Metric.ball_subset_closedBall ht, hm⟩,
                 mul_inv_cancel_left _ _⟩⟩
            exact ⟨by rw [image_eq_zero_of_notMem_tsupport
                (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) h3,
                mul_zero, zero_smul],
              by rw [left_diff_outside (contDiff_symBump μ) hY h3, mul_zero, zero_smul]⟩
          · have hz := image_eq_zero_of_notMem_tsupport
              (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) h2
            exact ⟨by rw [hz, mul_zero, zero_mul, zero_smul],
              by rw [hz, mul_zero, zero_mul, zero_smul]⟩
        · have hz := image_eq_zero_of_notMem_tsupport
            (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) h1
          exact ⟨by rw [hz, zero_mul, zero_mul, zero_smul],
            by rw [hz, zero_mul, zero_mul, zero_smul]⟩)
  have hsub := hraw_d.fun_sub (hasDerivAt_const v (smoothRaw μ ρ γ (geoMap y z v)
    (geoMap y z v) (geoMap y z v)))
  rw [sub_zero] at hsub
  exact hsub.congr_deriv (integral_congr_ae (.of_forall fun _ ↦ rfl))

private theorem cone_right_edge (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    (∫ v in (0 : ℝ)..1,
      ∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (x⁻¹ * w.1).1 * symBump μ ((coneMap x y z 1 v)⁻¹ * w.2.1).1 *
          leftDiff (conePullV x y z 1 v) (symBump μ) ((coneMap x y z 1 v)⁻¹ * w.2.2).1) •
          homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))) =
      coneEdge μ ρ γ (y, z) + smoothCocycle μ ρ γ x y z := by
  have hc0 := homCocycle_cont hsc hγ_cont
  let S := tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1)
  have hS : IsCompact S := compact_symBump μ
  let Av1 : ℝ → W := fun v ↦
    ∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (symBump μ (x⁻¹ * w.1).1 * symBump μ ((coneMap x y z 1 v)⁻¹ * w.2.1).1 *
        leftDiff (conePullV x y z 1 v) (symBump μ) ((coneMap x y z 1 v)⁻¹ * w.2.2).1) •
        homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))
  let Y := (geoLog (y⁻¹ * z)).val
  have hY : Y.trace = 0 := (geoLog (y⁻¹ * z)).tr
  have hinv_geo : ∀ s : ℝ, HasDerivAt (fun t ↦ (geoMap y z t)⁻¹.1)
      (-(Y * (geoMap y z s)⁻¹.1)) s := fun s ↦ by
    have hd := cone_inv_u y z z s 0
    have hfn : (fun t : ℝ ↦ (coneMap y z z t 0)⁻¹.1) = fun t ↦ (geoMap y z t)⁻¹.1 :=
      funext fun t ↦ by rw [(cone_v_zero y z z t).1]
    rw [hfn, (cone_v_zero y z z s).1, (cone_v_zero y z z s).2] at hd
    exact hd
  have hEq1 : ∀ s w, symBump μ ((coneMap x y z 1 s)⁻¹ * w).1 =
      symBump μ ((geoMap y z s)⁻¹ * w).1 := fun s w ↦ by
    obtain ⟨hk, hcone⟩ := cone_u_one x y z s
    have hkinv : (coneUnit x y z s)⁻¹.1ᴴ * (coneUnit x y z s)⁻¹.1 = 1 := by
      have hm : (coneUnit x y z s).1 * (coneUnit x y z s)⁻¹.1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one]
      have hi : (coneUnit x y z s)⁻¹.1 = (coneUnit x y z s).1ᴴ := by
        calc (coneUnit x y z s)⁻¹.1 = ((coneUnit x y z s).1ᴴ * (coneUnit x y z s).1) *
              (coneUnit x y z s)⁻¹.1 := by rw [hk, Matrix.one_mul]
          _ = (coneUnit x y z s).1ᴴ * ((coneUnit x y z s).1 * (coneUnit x y z s)⁻¹.1) :=
              Matrix.mul_assoc _ _ _
          _ = (coneUnit x y z s).1ᴴ := by rw [hm, Matrix.mul_one]
      rw [hi, Matrix.conjTranspose_conjTranspose, ← hi]
      exact hm
    rw [hcone, mul_inv_rev, mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
    exact symBump_left_unit μ hkinv ((geoMap y z s)⁻¹ * w).1
  have hd_eq : ∀ v w, leftDiff (conePullV x y z 1 v) (symBump μ) ((coneMap x y z 1 v)⁻¹ * w).1 =
      leftDiff Y (symBump μ) ((geoMap y z v)⁻¹ * w).1 := fun v w ↦ by
    have h1 := curve_comp_deriv (contDiff_symBump μ) (cone_inv_v x y z 1 v) w
    have h2 := curve_comp_deriv (contDiff_symBump μ) (hinv_geo v) w
    have hfn : (fun s ↦ symBump μ ((coneMap x y z 1 s)⁻¹ * w).1) =
        fun s ↦ symBump μ ((geoMap y z s)⁻¹ * w).1 := funext fun s ↦ hEq1 s w
    rw [hfn] at h1
    exact h1.unique h2
  have hAv1_rew : ∀ v : ℝ, Av1 v =
      ∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (x⁻¹ * w.1).1 * symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
          leftDiff Y (symBump μ) ((geoMap y z v)⁻¹ * w.2.2).1) •
          homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ)) := fun v ↦
    integral_congr_ae (.of_forall fun w ↦ by
      dsimp only
      rw [hEq1 v w.2.1, hd_eq v w.2.2])
  have hAv1_eq : ∀ v : ℝ,
      HasDerivAt (fun s ↦ smoothCocycle μ ρ γ x (geoMap y z v) (geoMap y z s))
        (Av1 v) v := fun v ↦
    (geo_raw_deriv μ hsc hγ_cont x y z v).congr_deriv (hAv1_rew v).symm
  have hEdge_d : ∀ v : ℝ, HasDerivAt
      (fun s ↦ smoothCocycle μ ρ γ y (geoMap y z v) (geoMap y z s))
      (∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (y⁻¹ * w.1).1 * symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
          leftDiff Y (symBump μ) ((geoMap y z v)⁻¹ * w.2.2).1) •
          homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))) v := fun v ↦
    geo_raw_deriv μ hsc hγ_cont y y z v
  have hdiff_d : ∀ v : ℝ, HasDerivAt (fun s ↦ smoothCocycle μ ρ γ x y (geoMap y z s))
      (Av1 v - ∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (y⁻¹ * w.1).1 * symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
          leftDiff Y (symBump μ) ((geoMap y z v)⁻¹ * w.2.2).1) •
          homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))) v := fun v ↦ by
    have hrel : (fun s ↦ smoothCocycle μ ρ γ x y (geoMap y z s)) =
        fun s ↦ (smoothCocycle μ ρ γ x (geoMap y z v) (geoMap y z s) -
          smoothCocycle μ ρ γ y (geoMap y z v) (geoMap y z s)) +
          smoothCocycle μ ρ γ x y (geoMap y z v) := funext fun s ↦ by
      have hcoc := smoothCocycle_eq μ hsc hγ_cont hγ_coc x y (geoMap y z v) (geoMap y z s)
      calc smoothCocycle μ ρ γ x y (geoMap y z s)
          = (smoothCocycle μ ρ γ y (geoMap y z v) (geoMap y z s) -
              smoothCocycle μ ρ γ x (geoMap y z v) (geoMap y z s) +
              smoothCocycle μ ρ γ x y (geoMap y z s) -
              smoothCocycle μ ρ γ x y (geoMap y z v)) +
            ((smoothCocycle μ ρ γ x (geoMap y z v) (geoMap y z s) -
              smoothCocycle μ ρ γ y (geoMap y z v) (geoMap y z s)) +
              smoothCocycle μ ρ γ x y (geoMap y z v)) := by abel
        _ = _ := by rw [hcoc, zero_add]
    rw [hrel]
    simpa only [add_zero] using ((hAv1_eq v).fun_sub (hEdge_d v)).fun_add
      (hasDerivAt_const v (smoothCocycle μ ρ γ x y (geoMap y z v)))
  have hcont_geo : ∀ a : Matrix.SpecialLinearGroup (Fin N) 𝕜, Continuous (fun v ↦
      ∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (a⁻¹ * w.1).1 * symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
          leftDiff Y (symBump μ) ((geoMap y z v)⁻¹ * w.2.2).1) •
          homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))) := fun a ↦ by
    refine compact_int_cont (μ.prod (μ.prod μ))
      (F := fun v w ↦ (symBump μ (a⁻¹ * w.1).1 * symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
        leftDiff Y (symBump μ) ((geoMap y z v)⁻¹ * w.2.2).1) •
        homCocycle ρ γ w.1 w.2.1 w.2.2) ?_ fun v₀ ↦ ?_
    · have hg_c : Continuous (fun r : ℝ × (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜) ↦
          geoMap y z r.1) :=
        geo_map_cont.comp ((continuous_const (y := (y, z))).prodMk continuous_fst)
      exact (((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
            (continuous_fst.comp continuous_snd)))).mul
          ((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (hg_c.inv.mul
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))))).mul
          ((contDiff_leftDiff Y (contDiff_symBump μ)).continuous.comp (cont_sl_val.comp
            (hg_c.inv.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).smul
        (hc0.comp continuous_snd))
    · let K1 := (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ a * u) '' S
      let K2 := (fun r : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ geoMap y z r.1 * r.2) ''
        (Metric.closedBall v₀ 1 ×ˢ S)
      have hK1 : IsCompact K1 := hS.image (continuous_const_mul a)
      have hK2 : IsCompact K2 := ((isCompact_closedBall v₀ 1).prod hS).image
        ((geo_map_cont.comp ((continuous_const (y := (y, z))).prodMk continuous_fst)).mul
          continuous_snd)
      refine ⟨Metric.closedBall v₀ 1, Metric.closedBall_mem_nhds v₀ one_pos,
        K1 ×ˢ (K2 ×ˢ K2), hK1.prod (hK2.prod hK2), fun v hv w hw ↦ ?_⟩
      by_cases h1 : a⁻¹ * w.1 ∈ S
      · by_cases h2 : (geoMap y z v)⁻¹ * w.2.1 ∈ S
        · have h3 : (geoMap y z v)⁻¹ * w.2.2 ∉ S := fun hm ↦ hw
            ⟨⟨a⁻¹ * w.1, h1, mul_inv_cancel_left _ _⟩,
             ⟨(v, (geoMap y z v)⁻¹ * w.2.1), ⟨hv, h2⟩, mul_inv_cancel_left _ _⟩,
             ⟨(v, (geoMap y z v)⁻¹ * w.2.2), ⟨hv, hm⟩, mul_inv_cancel_left _ _⟩⟩
          rw [left_diff_outside (contDiff_symBump μ) hY h3, mul_zero, zero_smul]
        · rw [image_eq_zero_of_notMem_tsupport
            (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) h2,
            mul_zero, zero_mul, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport
          (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) h1,
          zero_mul, zero_mul, zero_smul]
  have hcont_Av1 : Continuous Av1 := (funext hAv1_rew).symm ▸ hcont_geo x
  have hcont_ed := hcont_geo y
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hdiff_d v)
    ((hcont_Av1.sub hcont_ed).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hcont_Av1.intervalIntegrable 0 1)
    (hcont_ed.intervalIntegrable 0 1)] at hftc
  obtain ⟨k1, hk1, hgeo1⟩ := geo_map_one y z
  have h1_unit : (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜).1ᴴ *
      (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜).1 = 1 := by simp
  have hsc1 : smoothCocycle μ ρ γ x y (geoMap y z 1) = smoothCocycle μ ρ γ x y z := by
    rw [hgeo1]
    simpa only [mul_one] using
      smoothCocycle_unit μ hsc hγ_cont h1_unit h1_unit hk1 x y z
  have hsc0 : smoothCocycle μ ρ γ x y (geoMap y z 0) = 0 := by
    rw [geo_map_zero]
    exact (smoothCocycle_diag μ hsc hγ_cont hγ_coc x y).2
  rw [hsc1, hsc0, sub_zero] at hftc
  change (∫ v in (0 : ℝ)..1, Av1 v) = (∫ v in (0 : ℝ)..1, _) + _
  calc ∫ v in (0 : ℝ)..1, Av1 v
      = (∫ v in (0 : ℝ)..1, ∫ w, (symBump μ (y⁻¹ * w.1).1 *
          symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
          leftDiff Y (symBump μ) ((geoMap y z v)⁻¹ * w.2.2).1) •
          homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))) +
        ((∫ v in (0 : ℝ)..1, Av1 v) -
          ∫ v in (0 : ℝ)..1, ∫ w, (symBump μ (y⁻¹ * w.1).1 *
            symBump μ ((geoMap y z v)⁻¹ * w.2.1).1 *
            leftDiff Y (symBump μ) ((geoMap y z v)⁻¹ * w.2.2).1) •
            homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))) := by abel
    _ = _ := by rw [hftc]

/-- **Forward Van Est Stokes Identity**: integrates `cocycleForm μ ρ γ` over `coneMap x y z` to
recover `smoothCocycle μ ρ γ x y z + homCobdry (coneEdge μ ρ γ) x y z`
(`\label{thm:gs-gcs-stokes}`). -/
theorem forward_cone_stokes (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    smoothCocycle μ ρ γ x y z + homCobdry (coneEdge μ ρ γ) x y z =
      coneFormInt ρ (cocycleForm μ ρ γ) x y z := by
  have hc0 := homCocycle_cont hsc hγ_cont
  have hQi_sm := cone_inv_smooth x y z
  have hpull_sm := cone_pull_smooth x y z
  have hQ_cont : Continuous (fun p : ℝ × ℝ ↦ coneMap x y z p.1 p.2) :=
    geo_map_cont.comp (((continuous_const (y := x)).prodMk
      (geo_map_cont.comp ((continuous_const (y := (y, z))).prodMk continuous_snd))).prodMk
      continuous_fst)
  have hQi_cont : Continuous (fun p : ℝ × ℝ ↦ (coneMap x y z p.1 p.2)⁻¹) := hQ_cont.inv
  let S := tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1)
  have hS : IsCompact S := compact_symBump μ
  let H : Matrix (Fin N) (Fin N) 𝕜 × Matrix (Fin N) (Fin N) 𝕜 → ℝ :=
    fun p ↦ -fderiv ℝ (symBump μ) p.2 (p.1 * p.2)
  have hH_sm : ContDiff ℝ (⊤ : ℕ∞) H :=
    (((contDiff_symBump μ).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp contDiff_snd).clm_apply
      (contDiff_fst.mul contDiff_snd) |>.neg
  let Lu : ℝ → ℝ → Matrix (Fin N) (Fin N) 𝕜 := fun u v ↦ conePullU x y z u v
  let Lv : ℝ → ℝ → Matrix (Fin N) (Fin N) 𝕜 := fun u v ↦ conePullV x y z u v
  let g2 : ℝ → ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ :=
    fun u v w ↦ symBump μ ((coneMap x y z u v)⁻¹ * w).1
  let d2u : ℝ → ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ :=
    fun u v w ↦ H (Lu u v, ((coneMap x y z u v)⁻¹ * w).1)
  let d2v : ℝ → ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ :=
    fun u v w ↦ H (Lv u v, ((coneMap x y z u v)⁻¹ * w).1)
  let d2uv : ℝ → ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ := fun u v w ↦
    fderiv ℝ H (Lv u v, ((coneMap x y z u v)⁻¹ * w).1)
      (deriv (fun s ↦ Lv s v) u, -(Lu u v * (coneMap x y z u v)⁻¹.1) * w.1)
  let d2vu : ℝ → ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ := fun u v w ↦
    fderiv ℝ H (Lu u v, ((coneMap x y z u v)⁻¹ * w).1)
      (deriv (fun s ↦ Lu u s) v, -(Lv u v * (coneMap x y z u v)⁻¹.1) * w.1)
  have hd_g2_u : ∀ u v w, HasDerivAt (fun s ↦ g2 s v w) (d2u u v w) u := fun u v w ↦
    curve_comp_deriv (contDiff_symBump μ) (cone_inv_u x y z u v) w
  have hd_g2_v : ∀ u v w, HasDerivAt (fun s ↦ g2 u s w) (d2v u v w) v := fun u v w ↦
    curve_comp_deriv (contDiff_symBump μ) (cone_inv_v x y z u v) w
  have hd_d2v_u : ∀ u v w, HasDerivAt (fun s ↦ d2v s v w) (d2uv u v w) u := fun u v w ↦ by
    have hL : HasDerivAt (fun s ↦ Lv s v) (deriv (fun s ↦ Lv s v) u) u :=
      (((hpull_sm.2.comp (contDiff_id.prodMk (contDiff_const (c := v)))).differentiable
        (by simp)).differentiableAt).hasDerivAt
    have hA : HasDerivAt (fun s ↦ ((coneMap x y z s v)⁻¹ * w).1)
        (-(Lu u v * (coneMap x y z u v)⁻¹.1) * w.1) u := by
      have hfun : (fun s ↦ ((coneMap x y z s v)⁻¹ * w).1) =
          fun s ↦ (coneMap x y z s v)⁻¹.1 * w.1 :=
        funext fun s ↦ Matrix.SpecialLinearGroup.coe_mul _ _
      rw [hfun]
      exact (cone_inv_u x y z u v).mul_const w.1
    have hp : HasDerivAt (fun s ↦ (Lv s v, ((coneMap x y z s v)⁻¹ * w).1))
        (deriv (fun s ↦ Lv s v) u, -(Lu u v * (coneMap x y z u v)⁻¹.1) * w.1) u :=
      hL.prodMk hA
    exact ((hH_sm.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt u hp
  have hd_d2u_v : ∀ u v w, HasDerivAt (fun s ↦ d2u u s w) (d2vu u v w) v := fun u v w ↦ by
    have hL : HasDerivAt (fun s ↦ Lu u s) (deriv (fun s ↦ Lu u s) v) v :=
      (((hpull_sm.1.comp ((contDiff_const (c := u)).prodMk contDiff_id)).differentiable
        (by simp)).differentiableAt).hasDerivAt
    have hA : HasDerivAt (fun s ↦ ((coneMap x y z u s)⁻¹ * w).1)
        (-(Lv u v * (coneMap x y z u v)⁻¹.1) * w.1) v := by
      have hfun : (fun s ↦ ((coneMap x y z u s)⁻¹ * w).1) =
          fun s ↦ (coneMap x y z u s)⁻¹.1 * w.1 :=
        funext fun s ↦ Matrix.SpecialLinearGroup.coe_mul _ _
      rw [hfun]
      exact (cone_inv_v x y z u v).mul_const w.1
    have hp : HasDerivAt (fun s ↦ (Lu u s, ((coneMap x y z u s)⁻¹ * w).1))
        (deriv (fun s ↦ Lu u s) v, -(Lv u v * (coneMap x y z u v)⁻¹.1) * w.1) v :=
      hL.prodMk hA
    exact ((hH_sm.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt v hp
  have hclairaut : ∀ u v w, d2uv u v w = d2vu u v w := fun u v w ↦ by
    let G : ℝ × ℝ → ℝ := fun p ↦ g2 p.1 p.2 w
    have hG : ContDiff ℝ (⊤ : ℕ∞) G :=
      (contDiff_symBump μ).comp (hQi_sm.mul (contDiff_const (c := w.1)))
    have hGv : ∀ s, d2v s v w = fderiv ℝ G (s, v) (0, 1) := fun s ↦ by
      have hf := ((hG.differentiable (by simp)).differentiableAt (x := (s, v))).hasFDerivAt
      have hc : HasDerivAt (fun t ↦ (s, t)) ((0 : ℝ), (1 : ℝ)) v :=
        (hasDerivAt_const v s).prodMk (hasDerivAt_id v)
      have hcomp := hf.comp_hasDerivAt v hc
      exact (hd_g2_v s v w).unique hcomp
    have hGu : ∀ s, d2u u s w = fderiv ℝ G (u, s) (1, 0) := fun s ↦ by
      have hf := ((hG.differentiable (by simp)).differentiableAt (x := (u, s))).hasFDerivAt
      have hc : HasDerivAt (fun t ↦ (t, s)) ((1 : ℝ), (0 : ℝ)) u :=
        (hasDerivAt_id u).prodMk (hasDerivAt_const u s)
      have hcomp := hf.comp_hasDerivAt u hc
      exact (hd_g2_u u s w).unique hcomp
    have hd1 : HasDerivAt (fun s ↦ d2v s v w)
        (fderiv ℝ (fderiv ℝ G) (u, v) (1, 0) (0, 1)) u := by
      simp_rw [hGv]
      have hdf := (((hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
        (by simp)).differentiableAt (x := (u, v))).hasFDerivAt
      have hc : HasDerivAt (fun s ↦ (s, v)) ((1 : ℝ), (0 : ℝ)) u :=
        (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt u
        (hdf.comp_hasDerivAt u hc)
    have hd2 : HasDerivAt (fun s ↦ d2u u s w)
        (fderiv ℝ (fderiv ℝ G) (u, v) (0, 1) (1, 0)) v := by
      simp_rw [hGu]
      have hdf := (((hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
        (by simp)).differentiableAt (x := (u, v))).hasFDerivAt
      have hc : HasDerivAt (fun s ↦ (u, s)) ((0 : ℝ), (1 : ℝ)) v :=
        (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt v
        (hdf.comp_hasDerivAt v hc)
    rw [(hd_d2v_u u v w).unique hd1, (hd_d2u_v u v w).unique hd2]
    exact (hG.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  have hzero_all : ∀ u v w, (coneMap x y z u v)⁻¹ * w ∉ S →
      g2 u v w = 0 ∧ d2u u v w = 0 ∧ d2v u v w = 0 ∧ d2uv u v w = 0 ∧ d2vu u v w = 0 :=
    fun u v w hnot ↦ by
      have hopen : IsOpen Sᶜ := (isClosed_tsupport _).isOpen_compl
      have hcont_c : Continuous (fun p : ℝ × ℝ ↦ (coneMap x y z p.1 p.2)⁻¹ * w) :=
        hQi_cont.mul continuous_const
      have hnhds : (fun p : ℝ × ℝ ↦ (coneMap x y z p.1 p.2)⁻¹ * w) ⁻¹' Sᶜ ∈ 𝓝 (u, v) :=
        hcont_c.continuousAt (hopen.mem_nhds hnot)
      have hnhds_u : (fun s : ℝ ↦ (coneMap x y z s v)⁻¹ * w) ⁻¹' Sᶜ ∈ 𝓝 u :=
        (continuous_id.prodMk (continuous_const (y := v))).continuousAt hnhds
      have hnhds_v : (fun s : ℝ ↦ (coneMap x y z u s)⁻¹ * w) ⁻¹' Sᶜ ∈ 𝓝 v :=
        ((continuous_const (y := u)).prodMk continuous_id).continuousAt hnhds
      have hg0 : g2 u v w = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun a : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ a.1) hnot
      have hdu0 : d2u u v w = 0 :=
        left_diff_outside (contDiff_symBump μ) (cone_pull_trace x y z u v).1 hnot
      have hdv0 : d2v u v w = 0 :=
        left_diff_outside (contDiff_symBump μ) (cone_pull_trace x y z u v).2 hnot
      have hdv_ev : (fun s ↦ d2v s v w) =ᶠ[𝓝 u] 0 := Filter.mem_of_superset hnhds_u fun s hs ↦
        left_diff_outside (contDiff_symBump μ) (cone_pull_trace x y z s v).2 hs
      have hdu_ev : (fun s ↦ d2u u s w) =ᶠ[𝓝 v] 0 := Filter.mem_of_superset hnhds_v fun s hs ↦
        left_diff_outside (contDiff_symBump μ) (cone_pull_trace x y z u s).1 hs
      have hduv0 : d2uv u v w = 0 :=
        (hd_d2v_u u v w).unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hdv_ev)
      have hdvu0 : d2vu u v w = 0 :=
        (hd_d2u_v u v w).unique ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hdu_ev)
      exact ⟨hg0, hdu0, hdv0, hduv0, hdvu0⟩
  let Au : ℝ → ℝ → W := fun u v ↦
    ∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (symBump μ (x⁻¹ * w.1).1 * g2 u v w.2.1 * d2u u v w.2.2) •
        homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))
  let Av : ℝ → ℝ → W := fun u v ↦
    ∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (symBump μ (x⁻¹ * w.1).1 * g2 u v w.2.1 * d2v u v w.2.2) •
        homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))
  let Dv : ℝ → ℝ → W := fun u v ↦
    ∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (symBump μ (x⁻¹ * w.1).1 *
        (d2u u v w.2.1 * d2v u v w.2.2 + g2 u v w.2.1 * d2uv u v w.2.2)) •
        homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))
  let Du : ℝ → ℝ → W := fun u v ↦
    ∫ w : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (symBump μ (x⁻¹ * w.1).1 *
        (d2v u v w.2.1 * d2u u v w.2.2 + g2 u v w.2.1 * d2vu u v w.2.2)) •
        homCocycle ρ γ w.1 w.2.1 w.2.2 ∂(μ.prod (μ.prod μ))
  have hcont_g2 : Continuous (fun q : (ℝ × ℝ) × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      g2 q.1.1 q.1.2 q.2) :=
    (contDiff_symBump μ).continuous.comp
      ((hQi_sm.continuous.comp continuous_fst).mul (cont_sl_val.comp continuous_snd))
  have hcont_d2u : Continuous (fun q : (ℝ × ℝ) × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      d2u q.1.1 q.1.2 q.2) :=
    hH_sm.continuous.comp ((hpull_sm.1.continuous.comp continuous_fst).prodMk
      ((hQi_sm.continuous.comp continuous_fst).mul (cont_sl_val.comp continuous_snd)))
  have hcont_d2v : Continuous (fun q : (ℝ × ℝ) × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      d2v q.1.1 q.1.2 q.2) :=
    hH_sm.continuous.comp ((hpull_sm.2.continuous.comp continuous_fst).prodMk
      ((hQi_sm.continuous.comp continuous_fst).mul (cont_sl_val.comp continuous_snd)))
  have hcont_dLv_u : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ Lv s p.2) p.1) := by
    have hrew : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ Lv s p.2) p.1) =
        fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ Lv q.1 q.2) p (1, 0) := funext fun p ↦ by
      have hf := ((hpull_sm.2.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
      have hc : HasDerivAt (fun s ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact (hf.comp_hasDerivAt p.1 hc).deriv
    rw [hrew]
    exact (hpull_sm.2.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont_dLu_v : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ Lu p.1 s) p.2) := by
    have hrew : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ Lu p.1 s) p.2) =
        fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ Lu q.1 q.2) p (0, 1) := funext fun p ↦ by
      have hf := ((hpull_sm.1.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
      have hc : HasDerivAt (fun s ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (hf.comp_hasDerivAt p.2 hc).deriv
    rw [hrew]
    exact (hpull_sm.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont_d2uv : Continuous (fun q : (ℝ × ℝ) × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      d2uv q.1.1 q.1.2 q.2) :=
    ((hH_sm.continuous_fderiv (by simp)).comp
      ((hpull_sm.2.continuous.comp continuous_fst).prodMk
        ((hQi_sm.continuous.comp continuous_fst).mul (cont_sl_val.comp continuous_snd)))).clm_apply
      ((hcont_dLv_u.comp continuous_fst).prodMk
        ((((hpull_sm.1.continuous.comp continuous_fst).mul
          (hQi_sm.continuous.comp continuous_fst)).neg).mul (cont_sl_val.comp continuous_snd)))
  have hcont_d2vu : Continuous (fun q : (ℝ × ℝ) × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      d2vu q.1.1 q.1.2 q.2) :=
    ((hH_sm.continuous_fderiv (by simp)).comp
      ((hpull_sm.1.continuous.comp continuous_fst).prodMk
        ((hQi_sm.continuous.comp continuous_fst).mul (cont_sl_val.comp continuous_snd)))).clm_apply
      ((hcont_dLu_v.comp continuous_fst).prodMk
        ((((hpull_sm.2.continuous.comp continuous_fst).mul
          (hQi_sm.continuous.comp continuous_fst)).neg).mul (cont_sl_val.comp continuous_snd)))
  have hsupp_box : ∀ (p₀ : ℝ × ℝ), ∃ K : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜), IsCompact K ∧
      ∀ p ∈ Metric.closedBall p₀ 1, ∀ w ∉ K,
        symBump μ (x⁻¹ * w.1).1 = 0 ∨
        (coneMap x y z p.1 p.2)⁻¹ * w.2.1 ∉ S ∨ (coneMap x y z p.1 p.2)⁻¹ * w.2.2 ∉ S := by
    intro p₀
    let K1 := (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ x * u) '' S
    let K2 := (fun r : (ℝ × ℝ) × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        coneMap x y z r.1.1 r.1.2 * r.2) '' (Metric.closedBall p₀ 1 ×ˢ S)
    have hK1 : IsCompact K1 := hS.image (continuous_const_mul x)
    have hK2 : IsCompact K2 := ((isCompact_closedBall p₀ 1).prod hS).image
      ((hQ_cont.comp continuous_fst).mul continuous_snd)
    refine ⟨K1 ×ˢ (K2 ×ˢ K2), hK1.prod (hK2.prod hK2), fun p hp w hw ↦ ?_⟩
    by_cases h1 : x⁻¹ * w.1 ∈ S
    · by_cases h2 : (coneMap x y z p.1 p.2)⁻¹ * w.2.1 ∈ S
      · refine Or.inr (Or.inr fun h3 ↦ hw
          ⟨⟨x⁻¹ * w.1, h1, mul_inv_cancel_left _ _⟩,
           ⟨(p, (coneMap x y z p.1 p.2)⁻¹ * w.2.1), ⟨hp, h2⟩, mul_inv_cancel_left _ _⟩,
           ⟨(p, (coneMap x y z p.1 p.2)⁻¹ * w.2.2), ⟨hp, h3⟩, mul_inv_cancel_left _ _⟩⟩)
      · exact Or.inr (Or.inl h2)
    · exact Or.inl (image_eq_zero_of_notMem_tsupport
        (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) h1)
  have hDv_cont : Continuous (Function.uncurry Dv) := by
    refine compact_int_cont (μ.prod (μ.prod μ)) ?_ fun p₀ ↦ ?_
    · exact (((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
        (continuous_fst.comp continuous_snd)))).mul
        (((hcont_d2u.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp
            continuous_snd)))).mul
          (hcont_d2v.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp
            continuous_snd))))).add
        ((hcont_g2.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp
            continuous_snd)))).mul
          (hcont_d2uv.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp
            continuous_snd))))))).smul (hc0.comp continuous_snd)
    · obtain ⟨K, hK, hbox⟩ := hsupp_box p₀
      refine ⟨Metric.closedBall p₀ 1, Metric.closedBall_mem_nhds p₀ one_pos, K, hK,
        fun p hp w hw ↦ ?_⟩
      rcases hbox p hp w hw with h1 | h2 | h3
      · rw [h1, zero_mul, zero_smul]
      · have hz := hzero_all p.1 p.2 w.2.1 h2
        rw [hz.1, hz.2.1, zero_mul, zero_mul, add_zero, mul_zero, zero_smul]
      · have hz := hzero_all p.1 p.2 w.2.2 h3
        rw [hz.2.2.1, hz.2.2.2.1, mul_zero, mul_zero, add_zero, mul_zero, zero_smul]
  have hDu_cont : Continuous (Function.uncurry Du) := by
    refine compact_int_cont (μ.prod (μ.prod μ)) ?_ fun p₀ ↦ ?_
    · exact (((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
        (continuous_fst.comp continuous_snd)))).mul
        (((hcont_d2v.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp
            continuous_snd)))).mul
          (hcont_d2u.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp
            continuous_snd))))).add
        ((hcont_g2.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp
            continuous_snd)))).mul
          (hcont_d2vu.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp
            continuous_snd))))))).smul (hc0.comp continuous_snd)
    · obtain ⟨K, hK, hbox⟩ := hsupp_box p₀
      refine ⟨Metric.closedBall p₀ 1, Metric.closedBall_mem_nhds p₀ one_pos, K, hK,
        fun p hp w hw ↦ ?_⟩
      rcases hbox p hp w hw with h1 | h2 | h3
      · rw [h1, zero_mul, zero_smul]
      · have hz := hzero_all p.1 p.2 w.2.1 h2
        rw [hz.1, hz.2.2.1, zero_mul, zero_mul, add_zero, mul_zero, zero_smul]
      · have hz := hzero_all p.1 p.2 w.2.2 h3
        rw [hz.2.1, hz.2.2.2.2, mul_zero, mul_zero, add_zero, mul_zero, zero_smul]
  have hder_v : ∀ u v, HasDerivAt (fun s ↦ Av s v) (Dv u v) u := fun u v ↦ by
    dsimp only [Av, Dv]
    refine compact_int_deriv (μ.prod (μ.prod μ)) (t₀ := u)
      (F := fun s w ↦ (symBump μ (x⁻¹ * w.1).1 * g2 s v w.2.1 * d2v s v w.2.2) •
        homCocycle ρ γ w.1 w.2.1 w.2.2)
      (F' := fun s w ↦ (symBump μ (x⁻¹ * w.1).1 *
        (d2u s v w.2.1 * d2v s v w.2.2 + g2 s v w.2.1 * d2uv s v w.2.2)) •
        homCocycle ρ γ w.1 w.2.1 w.2.2) ?_ ?_ (fun t w ↦ ?_) ?_
    · exact ((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
        (continuous_fst.comp continuous_snd)))).mul
        (hcont_g2.comp ((continuous_fst.prodMk (continuous_const (y := v))).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
        (hcont_d2v.comp ((continuous_fst.prodMk (continuous_const (y := v))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))).smul
        (hc0.comp continuous_snd)
    · exact (((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
        (continuous_fst.comp continuous_snd)))).mul
        (((hcont_d2u.comp ((continuous_fst.prodMk (continuous_const (y := v))).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
          (hcont_d2v.comp ((continuous_fst.prodMk (continuous_const (y := v))).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))).add
        ((hcont_g2.comp ((continuous_fst.prodMk (continuous_const (y := v))).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
          (hcont_d2uv.comp ((continuous_fst.prodMk (continuous_const (y := v))).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))).smul
        (hc0.comp continuous_snd)
    · have hm := ((hd_g2_u t v w.2.1).mul (hd_d2v_u t v w.2.2)).const_mul
        (symBump μ (x⁻¹ * w.1).1)
      refine (hm.smul_const (homCocycle ρ γ w.1 w.2.1 w.2.2)).congr_of_eventuallyEq
        (.of_forall fun s ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [mul_assoc]
    · obtain ⟨K, hK, hbox⟩ := hsupp_box (u, v)
      refine ⟨1, one_pos, K, hK, fun t ht w hw ↦ ?_⟩
      have hball : (t, v) ∈ Metric.closedBall (u, v) 1 := by
        rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact (Metric.mem_ball.mp ht).le
      rcases hbox (t, v) hball w hw with h1 | h2 | h3
      · exact ⟨by rw [h1, zero_mul, zero_mul, zero_smul], by rw [h1, zero_mul, zero_smul]⟩
      · have hz := hzero_all t v w.2.1 h2
        exact ⟨by rw [hz.1, mul_zero, zero_mul, zero_smul],
          by rw [hz.1, hz.2.1, zero_mul, zero_mul, add_zero, mul_zero, zero_smul]⟩
      · have hz := hzero_all t v w.2.2 h3
        exact ⟨by rw [hz.2.2.1, mul_zero, zero_smul],
          by rw [hz.2.2.1, hz.2.2.2.1, mul_zero, mul_zero, add_zero, mul_zero, zero_smul]⟩
  have hder_u : ∀ u v, HasDerivAt (fun s ↦ Au u s) (Du u v) v := fun u v ↦ by
    dsimp only [Au, Du]
    refine compact_int_deriv (μ.prod (μ.prod μ)) (t₀ := v)
      (F := fun s w ↦ (symBump μ (x⁻¹ * w.1).1 * g2 u s w.2.1 * d2u u s w.2.2) •
        homCocycle ρ γ w.1 w.2.1 w.2.2)
      (F' := fun s w ↦ (symBump μ (x⁻¹ * w.1).1 *
        (d2v u s w.2.1 * d2u u s w.2.2 + g2 u s w.2.1 * d2vu u s w.2.2)) •
        homCocycle ρ γ w.1 w.2.1 w.2.2) ?_ ?_ (fun t w ↦ ?_) ?_
    · exact ((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
        (continuous_fst.comp continuous_snd)))).mul
        (hcont_g2.comp (((continuous_const (y := u)).prodMk continuous_fst).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
        (hcont_d2u.comp (((continuous_const (y := u)).prodMk continuous_fst).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))).smul
        (hc0.comp continuous_snd)
    · exact (((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
        (continuous_fst.comp continuous_snd)))).mul
        (((hcont_d2v.comp (((continuous_const (y := u)).prodMk continuous_fst).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
          (hcont_d2u.comp (((continuous_const (y := u)).prodMk continuous_fst).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))).add
        ((hcont_g2.comp (((continuous_const (y := u)).prodMk continuous_fst).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
          (hcont_d2vu.comp (((continuous_const (y := u)).prodMk continuous_fst).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))).smul
        (hc0.comp continuous_snd)
    · have hm := ((hd_g2_v u t w.2.1).mul (hd_d2u_v u t w.2.2)).const_mul
        (symBump μ (x⁻¹ * w.1).1)
      refine (hm.smul_const (homCocycle ρ γ w.1 w.2.1 w.2.2)).congr_of_eventuallyEq
        (.of_forall fun s ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [mul_assoc]
    · obtain ⟨K, hK, hbox⟩ := hsupp_box (u, v)
      refine ⟨1, one_pos, K, hK, fun t ht w hw ↦ ?_⟩
      have hball : (u, t) ∈ Metric.closedBall (u, v) 1 := by
        rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact (Metric.mem_ball.mp ht).le
      rcases hbox (u, t) hball w hw with h1 | h2 | h3
      · exact ⟨by rw [h1, zero_mul, zero_mul, zero_smul], by rw [h1, zero_mul, zero_smul]⟩
      · have hz := hzero_all u t w.2.1 h2
        exact ⟨by rw [hz.1, mul_zero, zero_mul, zero_smul],
          by rw [hz.1, hz.2.2.1, zero_mul, zero_mul, add_zero, mul_zero, zero_smul]⟩
      · have hz := hzero_all u t w.2.2 h3
        exact ⟨by rw [hz.2.1, mul_zero, zero_smul],
          by rw [hz.2.1, hz.2.2.2.2, mul_zero, mul_zero, add_zero, mul_zero, zero_smul]⟩
  have hdiff : ∀ u v, Dv u v - Du u v =
      ρ (coneMap x y z u v) (∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) •
        (cocycleForm μ ρ γ) (a, b)) := fun u v ↦ by
    obtain ⟨K, hK, hbox⟩ := hsupp_box (u, v)
    have hmem : (u, v) ∈ Metric.closedBall (u, v) 1 := Metric.mem_closedBall_self zero_le_one
    have hIv : Integrable (fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ (x⁻¹ * w.1).1 *
          (d2u u v w.2.1 * d2v u v w.2.2 + g2 u v w.2.1 * d2uv u v w.2.2)) •
          homCocycle ρ γ w.1 w.2.1 w.2.2) (μ.prod (μ.prod μ)) :=
      integrable_compact_cont (μ.prod (μ.prod μ))
        ((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
          continuous_fst))).mul
          (((hcont_d2u.comp ((continuous_const (y := (u, v))).prodMk
              (continuous_fst.comp continuous_snd))).mul
            (hcont_d2v.comp ((continuous_const (y := (u, v))).prodMk
              (continuous_snd.comp continuous_snd)))).add
          ((hcont_g2.comp ((continuous_const (y := (u, v))).prodMk
              (continuous_fst.comp continuous_snd))).mul
            (hcont_d2uv.comp
              ((continuous_const (y := (u, v))).prodMk
                (continuous_snd.comp continuous_snd)))))).smul hc0)
        hK fun w hw ↦ by
          rcases hbox (u, v) hmem w hw with h1 | h2 | h3
          · rw [h1, zero_mul, zero_smul]
          · have hz := hzero_all u v w.2.1 h2
            rw [hz.1, hz.2.1, zero_mul, zero_mul, add_zero, mul_zero, zero_smul]
          · have hz := hzero_all u v w.2.2 h3
            rw [hz.2.2.1, hz.2.2.2.1, mul_zero, mul_zero, add_zero, mul_zero, zero_smul]
    have hIu : Integrable (fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ (x⁻¹ * w.1).1 *
          (d2v u v w.2.1 * d2u u v w.2.2 + g2 u v w.2.1 * d2vu u v w.2.2)) •
          homCocycle ρ γ w.1 w.2.1 w.2.2) (μ.prod (μ.prod μ)) :=
      integrable_compact_cont (μ.prod (μ.prod μ))
        ((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
          continuous_fst))).mul
          (((hcont_d2v.comp ((continuous_const (y := (u, v))).prodMk
              (continuous_fst.comp continuous_snd))).mul
            (hcont_d2u.comp ((continuous_const (y := (u, v))).prodMk
              (continuous_snd.comp continuous_snd)))).add
          ((hcont_g2.comp ((continuous_const (y := (u, v))).prodMk
              (continuous_fst.comp continuous_snd))).mul
            (hcont_d2vu.comp
              ((continuous_const (y := (u, v))).prodMk
                (continuous_snd.comp continuous_snd)))))).smul hc0)
        hK fun w hw ↦ by
          rcases hbox (u, v) hmem w hw with h1 | h2 | h3
          · rw [h1, zero_mul, zero_smul]
          · have hz := hzero_all u v w.2.1 h2
            rw [hz.1, hz.2.2.1, zero_mul, zero_mul, add_zero, mul_zero, zero_smul]
          · have hz := hzero_all u v w.2.2 h3
            rw [hz.2.1, hz.2.2.2.2, mul_zero, mul_zero, add_zero, mul_zero, zero_smul]
    have hLu_exp : ∀ w : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        d2u u v w = ∑ a, coneSymU x y z u v a *
          leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w).1 := fun w ↦ by
      have hcd : Lu u v = ∑ a, coneSymU x y z u v a • (symBasis 𝕜 N a).val := by
        have hs := congrArg SymLie.toMat ((symBasis 𝕜 N).sum_repr' (geoLog (x⁻¹ * geoMap y z v)))
        rw [map_sum] at hs
        change _ = Lu u v at hs
        rw [← hs]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, real_inner_comm]
        rfl
      change leftDiff (Lu u v) (symBump μ) _ = _
      rw [hcd]
      exact leftDiff_sum Finset.univ _ _ (symBump μ) _
    have hLv_exp : ∀ w : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        d2v u v w = ∑ b, coneSymV x y z u v b *
          leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w).1 := fun w ↦ by
      have hcd := cartan_decomp (Lv u v) (cone_pull_trace x y z u v).2
      change leftDiff (Lv u v) (symBump μ) _ = _
      conv_lhs => rw [hcd]
      rw [leftDiff_add, leftDiff_sum, leftDiff_sum]
      have hsk : ∑ r, (-RCLike.re (Lv u v * (skewBasis 𝕜 N r).val).trace) *
          leftDiff (skewBasis 𝕜 N r).val (symBump μ) ((coneMap x y z u v)⁻¹ * w).1 = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [leftDiff_skew_bump μ (skewBasis 𝕜 N r), mul_zero]
      rw [hsk, add_zero]
      rfl
    have hI_ab : ∀ a b : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        Integrable (fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          (symBump μ (x⁻¹ * w.1).1 *
            leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.1).1 *
            leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.2).1) •
            homCocycle ρ γ w.1 w.2.1 w.2.2) (μ.prod (μ.prod μ)) := fun a b ↦
      integrable_compact_cont (μ.prod (μ.prod μ))
        (((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
            continuous_fst))).mul
          ((contDiff_leftDiff _ (contDiff_symBump μ)).continuous.comp (cont_sl_val.comp
            (continuous_const.mul (continuous_fst.comp continuous_snd))))).mul
          ((contDiff_leftDiff _ (contDiff_symBump μ)).continuous.comp (cont_sl_val.comp
            (continuous_const.mul (continuous_snd.comp continuous_snd))))).smul hc0)
        hK fun w hw ↦ by
          rcases hbox (u, v) hmem w hw with h1 | h2 | h3
          · rw [h1, zero_mul, zero_mul, zero_smul]
          · rw [left_diff_outside (contDiff_symBump μ) (symBasis 𝕜 N a).tr h2,
              mul_zero, zero_mul, zero_smul]
          · rw [left_diff_outside (contDiff_symBump μ) (symBasis 𝕜 N b).tr h3,
              mul_zero, zero_smul]
    have hI_pair : ∀ a b : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        Integrable (fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          (coneSymU x y z u v a * coneSymV x y z u v b) •
            ((symBump μ (x⁻¹ * w.1).1 *
              leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.1).1 *
              leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.2).1) •
              homCocycle ρ γ w.1 w.2.1 w.2.2 -
            (symBump μ (x⁻¹ * w.1).1 *
              leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.1).1 *
              leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.2).1) •
              homCocycle ρ γ w.1 w.2.1 w.2.2)) (μ.prod (μ.prod μ)) := fun a b ↦
      ((hI_ab a b).sub (hI_ab b a)).smul _
    dsimp only [Dv, Du]
    rw [← integral_sub hIv hIu]
    have hpt : (fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (symBump μ (x⁻¹ * w.1).1 *
          (d2u u v w.2.1 * d2v u v w.2.2 + g2 u v w.2.1 * d2uv u v w.2.2)) •
          homCocycle ρ γ w.1 w.2.1 w.2.2 -
        (symBump μ (x⁻¹ * w.1).1 *
          (d2v u v w.2.1 * d2u u v w.2.2 + g2 u v w.2.1 * d2vu u v w.2.2)) •
          homCocycle ρ γ w.1 w.2.1 w.2.2) =
        fun w ↦ ∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) •
          ((symBump μ (x⁻¹ * w.1).1 *
            leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.1).1 *
            leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.2).1) •
            homCocycle ρ γ w.1 w.2.1 w.2.2 -
          (symBump μ (x⁻¹ * w.1).1 *
            leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.1).1 *
            leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.2).1) •
            homCocycle ρ γ w.1 w.2.1 w.2.2) := funext fun w ↦ by
      rw [← sub_smul, hclairaut u v w.2.2]
      have hsc : symBump μ (x⁻¹ * w.1).1 * (d2u u v w.2.1 * d2v u v w.2.2 +
            g2 u v w.2.1 * d2vu u v w.2.2) -
          symBump μ (x⁻¹ * w.1).1 * (d2v u v w.2.1 * d2u u v w.2.2 +
            g2 u v w.2.1 * d2vu u v w.2.2) =
          ∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) *
            (symBump μ (x⁻¹ * w.1).1 *
              leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.1).1 *
              leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.2).1 -
            symBump μ (x⁻¹ * w.1).1 *
              leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.1).1 *
              leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.2).1) := by
        have hcan : symBump μ (x⁻¹ * w.1).1 * (d2u u v w.2.1 * d2v u v w.2.2 +
              g2 u v w.2.1 * d2vu u v w.2.2) -
            symBump μ (x⁻¹ * w.1).1 * (d2v u v w.2.1 * d2u u v w.2.2 +
              g2 u v w.2.1 * d2vu u v w.2.2) =
            symBump μ (x⁻¹ * w.1).1 * (d2u u v w.2.1 * d2v u v w.2.2 -
              d2v u v w.2.1 * d2u u v w.2.2) := by ring
        have h1 : (∑ a, coneSymU x y z u v a *
              leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.1).1) *
            (∑ b, coneSymV x y z u v b *
              leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.2).1) =
            ∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) *
              (leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.1).1 *
               leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.2).1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        have h2 : (∑ b, coneSymV x y z u v b *
              leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.1).1) *
            (∑ a, coneSymU x y z u v a *
              leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.2).1) =
            ∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) *
              (leftDiff (symBasis 𝕜 N b).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.1).1 *
               leftDiff (symBasis 𝕜 N a).val (symBump μ) ((coneMap x y z u v)⁻¹ * w.2.2).1) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hcan, hLu_exp w.2.1, hLv_exp w.2.2, hLv_exp w.2.1, hLu_exp w.2.2, h1, h2,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hsc, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mul_smul, sub_smul]
    rw [hpt, integral_sum Finset.univ _ fun a _ ↦
      integrable_sum Finset.univ _ fun b _ ↦ hI_pair a b]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_sum Finset.univ _ fun b _ ↦ hI_pair a b, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_smul, integral_sub (hI_ab a b) (hI_ab b a), map_smul, cocycleForm_apply, map_sub,
      cocyclePair_shift μ hsc hγ_cont hγ_coc x (coneMap x y z u v) (symBasis 𝕜 N a).tr
        (symBasis 𝕜 N b).tr,
      cocyclePair_shift μ hsc hγ_cont hγ_coc x (coneMap x y z u v) (symBasis 𝕜 N b).tr
        (symBasis 𝕜 N a).tr]
  have hstokes := rect_stokes hDu_cont hDv_cont hder_v hder_u hdiff
  have hAv0 : ∀ v : ℝ, Av 0 v = 0 := fun v ↦ by
    dsimp only [Av, d2v, H, Lv]
    refine integral_eq_zero_of_ae (.of_forall fun w ↦ ?_)
    dsimp only
    have h0 := (cone_u_zero x y z v).2.1
    rw [h0, Matrix.zero_mul, map_zero, neg_zero, mul_zero, zero_smul]
    rfl
  have hAu0 : (∫ u in (0 : ℝ)..1, Au u 0) = coneEdge μ ρ γ (x, y) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [Au, g2, d2u, H, Lu]
    rw [(cone_v_zero x y z u).1, (cone_v_zero x y z u).2]
    rfl
  have hAu1 : (∫ u in (0 : ℝ)..1, Au u 1) = coneEdge μ ρ γ (x, z) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [Au, g2, d2u, H, Lu]
    rw [(cone_v_one x y z u).1, (cone_v_one x y z u).2]
    rfl
  have hAv1 : (∫ v in (0 : ℝ)..1, Av 1 v) =
      coneEdge μ ρ γ (y, z) + smoothCocycle μ ρ γ x y z :=
    cone_right_edge μ hsc hγ_cont hγ_coc x y z
  have hAv_sub : (∫ v in (0 : ℝ)..1, (Av 1 v - Av 0 v)) =
      coneEdge μ ρ γ (y, z) + smoothCocycle μ ρ γ x y z := by
    simp_rw [hAv0, sub_zero]
    exact hAv1
  have hAu_sub : (∫ u in (0 : ℝ)..1, (Au u 1 - Au u 0)) =
      coneEdge μ ρ γ (x, z) - coneEdge μ ρ γ (x, y) := by
    have hcont_Au : ∀ v, Continuous (fun u ↦ Au u v) := fun v ↦ by
      refine compact_int_cont (μ.prod (μ.prod μ)) ?_ fun u₀ ↦ ?_
      · exact ((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
          (continuous_fst.comp continuous_snd)))).mul
          (hcont_g2.comp ((continuous_fst.prodMk (continuous_const (y := v))).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
          (hcont_d2u.comp ((continuous_fst.prodMk (continuous_const (y := v))).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))).smul
          (hc0.comp continuous_snd)
      · obtain ⟨K, hK, hbox⟩ := hsupp_box (u₀, v)
        refine ⟨Metric.closedBall u₀ 1, Metric.closedBall_mem_nhds u₀ one_pos, K, hK,
          fun u hu w hw ↦ ?_⟩
        have hball : (u, v) ∈ Metric.closedBall (u₀, v) 1 := by
          rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact Metric.mem_closedBall.mp hu
        rcases hbox (u, v) hball w hw with h1 | h2 | h3
        · rw [h1, zero_mul, zero_mul, zero_smul]
        · rw [(hzero_all u v w.2.1 h2).1, mul_zero, zero_mul, zero_smul]
        · rw [(hzero_all u v w.2.2 h3).2.1, mul_zero, zero_smul]
    rw [intervalIntegral.integral_sub ((hcont_Au 1).intervalIntegrable 0 1)
      ((hcont_Au 0).intervalIntegrable 0 1), hAu1, hAu0]
  have hstokes' : coneFormInt ρ (cocycleForm μ ρ γ) x y z =
      (∫ v in (0 : ℝ)..1, (Av 1 v - Av 0 v)) - (∫ u in (0 : ℝ)..1, (Au u 1 - Au u 0)) := hstokes
  rw [hstokes', hAv_sub, hAu_sub, homCobdry_apply]
  abel

end ForwardStokes

/-- Ground realization exercising `forward_cone_stokes` at `N = 3`
(`\label{prop:gs-gcs-ground}`). -/
theorem ground_geodesic_stokes :
    let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 3) ℝ) := borel _
    let _ : BorelSpace (Matrix.SpecialLinearGroup (Fin 3) ℝ) := ⟨rfl⟩
    smoothCocycle Measure.haar
      (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ) 0 1 1 1 +
    homCobdry (coneEdge Measure.haar
      (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ) 0) 1 1 1 =
    coneFormInt (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ)
      (cocycleForm Measure.haar
        (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ) 0) 1 1 1 := by
  intro _ _
  have htriv := ContRepresentation.isJointlyContinuous_trivial
    (R := ℝ) (G := Matrix.SpecialLinearGroup (Fin 3) ℝ) (E := ℝ)
  have hcoc : IsRepCocycle (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ)
      (0 : Matrix.SpecialLinearGroup (Fin 3) ℝ × Matrix.SpecialLinearGroup (Fin 3) ℝ → ℝ) :=
    fun _ _ _ ↦ by simp
  exact forward_cone_stokes Measure.haar htriv continuous_const hcoc 1 1 1

end PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeStokes
