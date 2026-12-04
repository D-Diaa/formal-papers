/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeGeometry

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Geodesic Cone Integrals and Edge Cochains

Building on `GeodesicConeGeometry` (under standard Lean axioms), this module constructs:
1. Parametric continuity `cont_unit_int` for `[0, 1]`-interval Bochner integrals, the rectangular
   Green–Stokes identity `rect_stokes` on `[0, 1] × [0, 1]`, curve chain-rule differentiation
   `curve_comp_deriv`, and support vanishing `left_diff_outside` of `leftDiff`.
2. The geodesic cone surface integral `coneFormInt ρ ω`, the geodesic line integral
   `geoLineInt ρ η`, and the smoothed geodesic edge cochain `coneEdge μ ρ γ`, together with
   joint continuity, `G`-equivariance, and `L^2` limit convergence.
3. A concrete ground witness `ground_cone_integral` at `N = 3`.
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
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothKernelCocycle
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothCocycleForm
open PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeGeometry

namespace PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeIntegral

/-! ### 1. Rectangular Stokes Formula and Parametric Interval Integral Continuity -/

private theorem cont_sl_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ g.1) :=
  continuous_subtype_val

private theorem cont_sum {X M ι : Type} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (F : ι → X → M)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hF i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Parametric continuity of `[0, 1]`-interval Bochner integrals (`\label{def:gs-gci-rect}`). -/
theorem cont_unit_int {X W : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : X → ℝ → W} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x : X ↦ ∫ t in (0 : ℝ)..1, F x t) := by
  have hrew : (fun x : X ↦ ∫ t in (0 : ℝ)..1, F x t) =
      fun x ↦ ∫ t, F x t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := funext fun x ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one]
  rw [hrew, continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
  obtain ⟨M, hM⟩ :=
    (hK_comp.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      hF.continuousOn
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ]
    simp⟩
  have hint : Integrable (fun _ : ℝ ↦ max 0 M) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_const (max 0 M)
  refine continuousAt_of_dominated (bound := fun _ : ℝ ↦ max 0 M) ?_ ?_ hint ?_
  · filter_upwards with x
    exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hK_nhds] with x hx
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ ?_)
    exact (hM (x, t) ⟨hx, Set.Ioc_subset_Icc_self ht⟩).trans (le_max_right _ _)
  · exact .of_forall fun t ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Rectangular Green–Stokes identity on `[0, 1] × [0, 1]` (`\label{def:gs-gci-rect}`). -/
theorem rect_stokes {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {Au Av Du Dv D : ℝ → ℝ → W}
    (hDu_cont : Continuous (Function.uncurry Du)) (hDv_cont : Continuous (Function.uncurry Dv))
    (hder_v : ∀ u v, HasDerivAt (fun s ↦ Av s v) (Dv u v) u)
    (hder_u : ∀ u v, HasDerivAt (fun s ↦ Au u s) (Du u v) v)
    (hdiff : ∀ u v, Dv u v - Du u v = D u v) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, D u v) =
      (∫ v in (0 : ℝ)..1, (Av 1 v - Av 0 v)) - (∫ u in (0 : ℝ)..1, (Au u 1 - Au u 0)) := by
  have hint_v : ∀ u, IntervalIntegrable (fun v ↦ Dv u v) volume 0 1 := fun u ↦
    (hDv_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hint_u : ∀ u, IntervalIntegrable (fun v ↦ Du u v) volume 0 1 := fun u ↦
    (hDu_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have h1 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, D u v) =
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, Dv u v) -
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, Du u v) := by
    have hpt : (fun u ↦ ∫ v in (0 : ℝ)..1, D u v) =
        fun u ↦ (∫ v in (0 : ℝ)..1, Dv u v) - (∫ v in (0 : ℝ)..1, Du u v) := funext fun u ↦ by
      simp_rw [← hdiff u]
      exact intervalIntegral.integral_sub (hint_v u) (hint_u u)
    rw [hpt]
    exact intervalIntegral.integral_sub
      ((cont_unit_int hDv_cont).intervalIntegrable 0 1)
      ((cont_unit_int hDu_cont).intervalIntegrable 0 1)
  have hswap : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, Dv u v) =
      ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, Dv u v := by
    let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have _ : IsFiniteMeasure ν := ⟨by
      rw [Measure.restrict_apply_univ]
      simp⟩
    have hDv_int : Integrable (Function.uncurry Dv) (ν.prod ν) := by
      obtain ⟨M, hM⟩ :=
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
          hDv_cont.continuousOn
      have hconst : Integrable (fun _ : ℝ × ℝ ↦ max 0 M) (ν.prod ν) := integrable_const _
      refine hconst.mono' hDv_cont.aestronglyMeasurable ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 := by
        have hnull : ν (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
          simp [ν, Measure.restrict_apply measurableSet_Ioc.compl]
        have hp1 : (ν.prod ν) ((Set.Ioc (0 : ℝ) 1)ᶜ ×ˢ Set.univ) = 0 := by
          rw [Measure.prod_prod, hnull, zero_mul]
        have hp2 : (ν.prod ν) (Set.univ ×ˢ (Set.Ioc (0 : ℝ) 1)ᶜ) = 0 := by
          rw [Measure.prod_prod, hnull, mul_zero]
        rw [ae_iff]
        refine measure_mono_null
          (t := ((Set.Ioc (0 : ℝ) 1)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.Ioc (0 : ℝ) 1)ᶜ))
          (fun p hp ↦ ?_) (measure_union_null hp1 hp2)
        simp only [Set.mem_ofPred_eq, Set.mem_prod, not_and_or] at hp
        rcases hp with h1 | h2
        · exact Or.inl ⟨h1, trivial⟩
        · exact Or.inr ⟨trivial, h2⟩
      exact hae.mono fun p hp ↦ (hM p ⟨Set.Ioc_subset_Icc_self hp.1,
        Set.Ioc_subset_Icc_self hp.2⟩).trans (le_max_right _ _)
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_integral_swap hDv_int
  have hftc_v : (∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, Dv u v) =
      ∫ v in (0 : ℝ)..1, (Av 1 v - Av 0 v) := by
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hder_v u v)
      ((hDv_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
  have hftc_u : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, Du u v) =
      ∫ u in (0 : ℝ)..1, (Au u 1 - Au u 0) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hder_u u v)
      (hint_u u)
  rw [h1, hswap, hftc_v, hftc_u]

/-- Chain-rule differentiation of `s ↦ f ((q s)⁻¹ * w)` along a smooth curve
(`\label{def:gs-gci-rect}`). -/
theorem curve_comp_deriv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {q : ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜}
    {L : Matrix (Fin N) (Fin N) 𝕜} {t₀ : ℝ}
    (hq_inv : HasDerivAt (fun s : ℝ ↦ (q s)⁻¹.1) (-(L * (q t₀)⁻¹.1)) t₀)
    (w : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    HasDerivAt (fun s : ℝ ↦ f ((q s)⁻¹ * w).1)
      (leftDiff L f ((q t₀)⁻¹ * w).1) t₀ := by
  have hfun : (fun s : ℝ ↦ f ((q s)⁻¹ * w).1) = fun s ↦ f ((q s)⁻¹.1 * w.1) :=
    funext fun s ↦ by rw [Matrix.SpecialLinearGroup.coe_mul]
  rw [hfun]
  have hm := hq_inv.mul_const w.1
  have hdf : HasFDerivAt f (fderiv ℝ f ((q t₀)⁻¹.1 * w.1)) ((q t₀)⁻¹.1 * w.1) :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hc := hdf.comp_hasDerivAt t₀ hm
  refine hc.congr_deriv ?_
  change fderiv ℝ f ((q t₀)⁻¹.1 * w.1) (-(L * (q t₀)⁻¹.1) * w.1) =
    -fderiv ℝ f ((q t₀)⁻¹ * w).1 (L * ((q t₀)⁻¹ * w).1)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.neg_mul, Matrix.mul_assoc]
  exact map_neg (fderiv ℝ f ((q t₀)⁻¹.1 * w.1)) _

/-- Vanishing of `leftDiff Y f` outside the topological support of `f`
(`\label{def:gs-gci-rect}`). -/
theorem left_diff_outside {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {Y : Matrix (Fin N) (Fin N) 𝕜} (hY : Y.trace = 0)
    {g : Matrix.SpecialLinearGroup (Fin N) 𝕜}
    (hg : g ∉ tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f u.1)) :
    leftDiff Y f g.1 = 0 := by
  have hopen : IsOpen (tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f u.1))ᶜ :=
    (isClosed_tsupport _).isOpen_compl
  have hcont : Continuous (fun s : ℝ ↦
      slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g) :=
    ((cont_slExp Y hY).comp continuous_neg).mul continuous_const
  have h0 : slExp ((-(0 : ℝ)) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g = g := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, neg_zero, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mul]
  have hnhds : (fun s : ℝ ↦ slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g) ⁻¹'
      (tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f u.1))ᶜ ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt (hopen.mem_nhds (by rwa [h0]))
  have hev : (fun s : ℝ ↦
      f (slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hnhds] with s hs
    exact image_eq_zero_of_notMem_tsupport
      (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f u.1) hs
  have hd := hasDerivAt_leftDiff Y hY hf g 0
  rw [h0] at hd
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

/-! ### 2. Geodesic Edge Cochains and Cone Surface Integrals -/

section EdgeAndForm

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Geodesic cone surface integral of a `2`-form `ω` (`\label{def:gs-gci-edge}`). -/
@[expose]
def coneFormInt (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) : W :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    ρ (coneMap x y z u v)
      (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ∑ b : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          (coneSymU x y z u v a * coneSymV x y z u v b) • ω (a, b))

/-- Evaluation of `coneFormInt` on the zero `2`-form (`\label{def:gs-gci-edge}`). -/
@[scoped simp]
theorem cone_form_zero (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneFormInt ρ 0 x y z = 0 := by
  unfold coneFormInt
  simp

/-- Geodesic line integral of a `1`-form `η` (`\label{def:gs-gci-edge}`). -/
@[expose]
def geoLineInt (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
    (p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜) : W :=
  ∫ u in (0 : ℝ)..1,
    ρ (geoMap p.1 p.2 u)
      (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (geoLog (p.1⁻¹ * p.2)) (symBasis 𝕜 N a) • η a)

/-- Evaluation of `geoLineInt` on the zero `1`-form (`\label{def:gs-gci-edge}`). -/
@[scoped simp]
theorem geo_line_zero (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    geoLineInt ρ 0 p = 0 := by
  unfold geoLineInt
  simp

/-- Geodesic edge cochain associated to a continuous `2`-cocycle `γ`
(`\label{def:gs-gci-edge}`). -/
@[expose]
def coneEdge [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜) : W :=
  ∫ u in (0 : ℝ)..1,
    ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (symBump μ (p.1⁻¹ * v.1).1 * symBump μ ((geoMap p.1 p.2 u)⁻¹ * v.2.1).1 *
        leftDiff (geoLog (p.1⁻¹ * p.2)).val (symBump μ) ((geoMap p.1 p.2 u)⁻¹ * v.2.2).1) •
        homCocycle ρ γ v.1 v.2.1 v.2.2 ∂(μ.prod (μ.prod μ))

end EdgeAndForm

section FormIntegralProps

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem cont_symU_symV_skewV (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    (∀ a, Continuous (fun p : ℝ × ℝ ↦ coneSymU x y z p.1 p.2 a)) ∧
    (∀ a, Continuous (fun p : ℝ × ℝ ↦ coneSymV x y z p.1 p.2 a)) ∧
    (∀ r, Continuous (fun p : ℝ × ℝ ↦ coneSkewV x y z p.1 p.2 r)) := by
  have hp := cone_pull_smooth x y z
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun r ↦ ?_⟩
  · exact (RCLike.reCLM (K := 𝕜)).continuous.comp
      ((hp.1.continuous.mul continuous_const).matrix_trace)
  · exact (RCLike.reCLM (K := 𝕜)).continuous.comp
      ((hp.2.continuous.mul continuous_const).matrix_trace)
  · exact ((RCLike.reCLM (K := 𝕜)).continuous.comp
      ((hp.2.continuous.mul continuous_const).matrix_trace)).neg

/-- Joint continuity of `geoLineInt ρ η` (`\label{def:gs-gci-edge}`). -/
theorem geo_line_cont
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) :
    Continuous (geoLineInt ρ η) := by
  refine cont_unit_int ?_
  refine hsc.continuous_comp geo_map_cont ?_
  refine cont_sum Finset.univ _ fun a _ ↦ ?_
  have hinn : Continuous (fun p : (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ ↦
      inner ℝ (geoLog (p.1.1⁻¹ * p.1.2)) (symBasis 𝕜 N a)) := by
    have hrew : (fun p : (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ ↦
        inner ℝ (geoLog (p.1.1⁻¹ * p.1.2)) (symBasis 𝕜 N a)) =
        fun p ↦ RCLike.re ((geoLog (p.1.1⁻¹ * p.1.2)).val * (symBasis 𝕜 N a).val).trace :=
      funext fun _ ↦ rfl
    rw [hrew]
    exact (RCLike.reCLM (K := 𝕜)).continuous.comp
      (((geo_log_cont.comp ((continuous_fst.comp continuous_fst).inv.mul
        (continuous_snd.comp continuous_fst))).mul continuous_const).matrix_trace)
  exact hinn.smul continuous_const

/-- `G`-equivariance of `geoLineInt ρ η` (`\label{def:gs-gci-edge}`). -/
theorem geo_line_equiv [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
    (g a b : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    geoLineInt ρ η (g * a, g * b) = ρ g (geoLineInt ρ η (a, b)) := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ ρ (geoMap a b u)
      (∑ i, inner ℝ (geoLog (a⁻¹ * b)) (symBasis 𝕜 N i) • η i)) volume 0 1 :=
    (hsc.continuous_comp (geo_map_cont.comp ((continuous_const (y := (a, b))).prodMk continuous_id))
      continuous_const).intervalIntegrable 0 1
  unfold geoLineInt
  rw [← (ρ g).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hinv : (g * a)⁻¹ * (g * b) = a⁻¹ * b := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g b, inv_mul_cancel, one_mul]
  rw [geo_map_mul, rep_mul_apply, hinv]

/-- `L^2` continuity of `geoLineInt` in the `1`-form argument (`\label{def:gs-gci-edge}`). -/
theorem geo_line_tendsto {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ηs : ℕ → PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    {η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hη : Tendsto ηs atTop (𝓝 η))
    (p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    Tendsto (fun n ↦ geoLineInt ρ (ηs n) p) atTop (𝓝 (geoLineInt ρ η p)) := by
  let C : ℝ := ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
    |inner ℝ (geoLog (p.1⁻¹ * p.2)) (symBasis 𝕜 N a)|
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hC1 : 0 < C + 1 := by
    have hnn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  filter_upwards [(Metric.tendsto_nhds.mp hη) (ε / (C + 1)) (div_pos hε hC1)] with n hn
  rw [dist_eq_norm] at hn ⊢
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ ρ (geoMap p.1 p.2 u)
      (∑ a, inner ℝ (geoLog (p.1⁻¹ * p.2)) (symBasis 𝕜 N a) • ηs n a)) volume 0 1 :=
    (hsc.continuous_comp (geo_map_cont.comp ((continuous_const (y := p)).prodMk continuous_id))
      continuous_const).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ ρ (geoMap p.1 p.2 u)
      (∑ a, inner ℝ (geoLog (p.1⁻¹ * p.2)) (symBasis 𝕜 N a) • η a)) volume 0 1 :=
    (hsc.continuous_comp (geo_map_cont.comp ((continuous_const (y := p)).prodMk continuous_id))
      continuous_const).intervalIntegrable 0 1
  have hsub : geoLineInt ρ (ηs n) p - geoLineInt ρ η p =
      ∫ u in (0 : ℝ)..1, ρ (geoMap p.1 p.2 u)
        (∑ a, inner ℝ (geoLog (p.1⁻¹ * p.2)) (symBasis 𝕜 N a) • (ηs n a - η a)) := by
    unfold geoLineInt
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← map_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ (smul_sub _ _ _).symm
  rw [hsub]
  have hbd : ‖∫ u in (0 : ℝ)..1, ρ (geoMap p.1 p.2 u)
      (∑ a, inner ℝ (geoLog (p.1⁻¹ * p.2)) (symBasis 𝕜 N a) • (ηs n a - η a))‖ ≤
      (C * ‖ηs n - η‖) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
    rw [hunit.norm_map]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a, ‖inner ℝ (geoLog (p.1⁻¹ * p.2)) (symBasis 𝕜 N a) • (ηs n a - η a)‖
        = ∑ a, |inner ℝ (geoLog (p.1⁻¹ * p.2)) (symBasis 𝕜 N a)| * ‖(ηs n - η) a‖ := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            rfl
      _ ≤ ∑ a, |inner ℝ (geoLog (p.1⁻¹ * p.2)) (symBasis 𝕜 N a)| * ‖ηs n - η‖ := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (PiLp.norm_apply_le (ηs n - η) a) (abs_nonneg _)
      _ = C * ‖ηs n - η‖ := (Finset.sum_mul _ _ _).symm
  rw [sub_zero, abs_one, mul_one] at hbd
  have hlt : C * ‖ηs n - η‖ < ε := by
    have hnn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : C * ‖ηs n - η‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hn.le hnn
    have h2 : C * (ε / (C + 1)) < (C + 1) * (ε / (C + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one C) (div_pos hε hC1)
    rw [mul_div_cancel₀ _ hC1.ne'] at h2
    exact h1.trans_lt h2
  exact hbd.trans_lt hlt

/-- `L^2` continuity of `coneFormInt` in the `2`-form argument (`\label{def:gs-gci-edge}`). -/
theorem cone_form_tendsto
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ωs : ℕ → PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hω : Tendsto ωs atTop (𝓝 ω))
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    Tendsto (fun n ↦ coneFormInt ρ (ωs n) x y z) atTop (𝓝 (coneFormInt ρ ω x y z)) := by
  have hcs := cont_symU_symV_skewV x y z
  have hcont_c : Continuous (fun p : ℝ × ℝ ↦
      ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ∑ b : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          |coneSymU x y z p.1 p.2 a * coneSymV x y z p.1 p.2 b|) :=
    cont_sum _ _ fun a _ ↦ cont_sum _ _ fun b _ ↦ ((hcs.1 a).mul (hcs.2.1 b)).abs
  obtain ⟨M, hM⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hcont_c.continuousOn
  let C : ℝ := max 0 M
  have hC1 : 0 < C + 1 := by
    have hnn : 0 ≤ C := le_max_left 0 M
    linarith
  have hcont_int : ∀ (τ : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W),
      Continuous (fun p : ℝ × ℝ ↦ ρ (coneMap x y z p.1 p.2)
        (∑ a, ∑ b, (coneSymU x y z p.1 p.2 a * coneSymV x y z p.1 p.2 b) • τ (a, b))) :=
    fun τ ↦ hsc.continuous_comp
      (continuous_induced_rng.mpr (cone_map_smooth x y z).continuous)
      (cont_sum _ _ fun a _ ↦ cont_sum _ _ fun b _ ↦
        ((hcs.1 a).mul (hcs.2.1 b)).smul continuous_const)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [(Metric.tendsto_nhds.mp hω) (ε / (C + 1)) (div_pos hε hC1)] with n hn
  rw [dist_eq_norm] at hn ⊢
  have hsub : coneFormInt ρ (ωs n) x y z - coneFormInt ρ ω x y z =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ρ (coneMap x y z u v)
        (∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) •
          (ωs n (a, b) - ω (a, b))) := by
    unfold coneFormInt
    rw [← intervalIntegral.integral_sub
      ((cont_unit_int (hcont_int (ωs n))).intervalIntegrable 0 1)
      ((cont_unit_int (hcont_int ω)).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hi1 : IntervalIntegrable (fun v : ℝ ↦ ρ (coneMap x y z u v)
        (∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) • ωs n (a, b))) volume 0 1 :=
      ((hcont_int (ωs n)).comp
        ((continuous_const (y := u)).prodMk continuous_id)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun v : ℝ ↦ ρ (coneMap x y z u v)
        (∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) • ω (a, b))) volume 0 1 :=
      ((hcont_int ω).comp ((continuous_const (y := u)).prodMk continuous_id)).intervalIntegrable
        0 1
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [← map_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ (smul_sub _ _ _).symm
  rw [hsub]
  have hbd : ‖∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ρ (coneMap x y z u v)
      (∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) •
        (ωs n (a, b) - ω (a, b)))‖ ≤
      (C * ‖ωs n - ω‖) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hu
      exact Set.Ioc_subset_Icc_self hu
    have hinner : ‖∫ v in (0 : ℝ)..1, ρ (coneMap x y z u v)
        (∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) •
          (ωs n (a, b) - ω (a, b)))‖ ≤
        (C * ‖ωs n - ω‖) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ ?_
      have hv' : v ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at hv
        exact Set.Ioc_subset_Icc_self hv
      rw [hunit.norm_map]
      have h1 : ‖∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) •
          (ωs n (a, b) - ω (a, b))‖ ≤
          (∑ a, ∑ b, |coneSymU x y z u v a * coneSymV x y z u v b|) * ‖ωs n - ω‖ := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ a, ‖∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) •
              (ωs n (a, b) - ω (a, b))‖
            ≤ ∑ a, ∑ b, ‖(coneSymU x y z u v a * coneSymV x y z u v b) •
                (ωs n (a, b) - ω (a, b))‖ :=
              Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _
          _ ≤ ∑ a, ∑ b, |coneSymU x y z u v a * coneSymV x y z u v b| * ‖ωs n - ω‖ := by
              refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left
                (PiLp.norm_apply_le (ωs n - ω) (a, b)) (abs_nonneg _)
          _ = (∑ a, ∑ b, |coneSymU x y z u v a * coneSymV x y z u v b|) * ‖ωs n - ω‖ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
      have hM_uv : (∑ a, ∑ b, |coneSymU x y z u v a * coneSymV x y z u v b|) ≤ C := by
        have hnn : 0 ≤ ∑ a, ∑ b, |coneSymU x y z u v a * coneSymV x y z u v b| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hm := hM (u, v) ⟨hu', hv'⟩
        rw [Real.norm_of_nonneg hnn] at hm
        exact hm.trans (le_max_right 0 M)
      exact h1.trans (mul_le_mul_of_nonneg_right hM_uv (norm_nonneg _))
    simpa only [sub_zero, abs_one, mul_one] using hinner
  rw [sub_zero, abs_one, mul_one] at hbd
  have hlt : C * ‖ωs n - ω‖ < ε := by
    have hnn : 0 ≤ C := le_max_left 0 M
    have h1 : C * ‖ωs n - ω‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hn.le hnn
    have h2 : C * (ε / (C + 1)) < (C + 1) * (ε / (C + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one C) (div_pos hε hC1)
    rw [mul_div_cancel₀ _ hC1.ne'] at h2
    exact h1.trans_lt h2
  exact hbd.trans_lt hlt

end FormIntegralProps

section EdgeProps

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Joint continuity of `coneEdge μ ρ γ` (`\label{def:gs-gci-edge}`). -/
theorem cone_edge_cont
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) :
    Continuous (coneEdge μ ρ γ) := by
  have hc0 := homCocycle_cont hsc hγ_cont
  have hld_cont : Continuous (fun q : Matrix (Fin N) (Fin N) 𝕜 × Matrix (Fin N) (Fin N) 𝕜 ↦
      leftDiff q.1 (symBump μ) q.2) := by
    have hrew : (fun q : Matrix (Fin N) (Fin N) 𝕜 × Matrix (Fin N) (Fin N) 𝕜 ↦
        leftDiff q.1 (symBump μ) q.2) =
        fun q ↦ -fderiv ℝ (symBump μ) q.2 (q.1 * q.2) := funext fun _ ↦ rfl
    rw [hrew]
    exact (((contDiff_symBump μ).continuous_fderiv (by simp)).comp continuous_snd).clm_apply
      (continuous_fst.mul continuous_snd) |>.neg
  have hinner : Continuous (fun q : (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ ↦
      ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (q.1.1⁻¹ * v.1).1 * symBump μ ((geoMap q.1.1 q.1.2 q.2)⁻¹ * v.2.1).1 *
          leftDiff (geoLog (q.1.1⁻¹ * q.1.2)).val (symBump μ)
            ((geoMap q.1.1 q.1.2 q.2)⁻¹ * v.2.2).1) •
          homCocycle ρ γ v.1 v.2.1 v.2.2 ∂(μ.prod (μ.prod μ))) := by
    refine compact_int_cont (μ.prod (μ.prod μ)) ?_ fun q₀ ↦ ?_
    · have hb1 : Continuous (fun x : ((Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ) × (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜) ↦
          symBump μ (x.1.1.1⁻¹ * x.2.1).1) :=
        (contDiff_symBump μ).continuous.comp (cont_sl_val.comp
          (((continuous_fst.comp (continuous_fst.comp continuous_fst)).inv).mul
            (continuous_fst.comp continuous_snd)))
      have hgeo : Continuous (fun x : ((Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ) × (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜) ↦
          geoMap x.1.1.1 x.1.1.2 x.1.2) := geo_map_cont.comp continuous_fst
      have hb2 : Continuous (fun x : ((Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ) × (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜) ↦
          symBump μ ((geoMap x.1.1.1 x.1.1.2 x.1.2)⁻¹ * x.2.2.1).1) :=
        (contDiff_symBump μ).continuous.comp (cont_sl_val.comp
          (hgeo.inv.mul (continuous_fst.comp (continuous_snd.comp continuous_snd))))
      have hb3 : Continuous (fun x : ((Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ) × (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜) ↦
          leftDiff (geoLog (x.1.1.1⁻¹ * x.1.1.2)).val (symBump μ)
            ((geoMap x.1.1.1 x.1.1.2 x.1.2)⁻¹ * x.2.2.2).1) :=
        hld_cont.comp ((geo_log_cont.comp
          (((continuous_fst.comp (continuous_fst.comp continuous_fst)).inv).mul
            (continuous_snd.comp (continuous_fst.comp continuous_fst)))).prodMk
          (cont_sl_val.comp
            (hgeo.inv.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      exact ((hb1.mul hb2).mul hb3).smul (hc0.comp continuous_snd)
    · obtain ⟨U, hU_comp, hU_nhds⟩ := exists_compact_mem_nhds q₀
      let S := tsupport (fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1)
      let K1 := (fun r : ((Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ) × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          r.1.1.1 * r.2) '' (U ×ˢ S)
      let K2 := (fun r : ((Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜) × ℝ) × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          geoMap r.1.1.1 r.1.1.2 r.1.2 * r.2) '' (U ×ˢ S)
      have hK1 : IsCompact K1 := (hU_comp.prod (compact_symBump μ)).image
        ((continuous_fst.comp (continuous_fst.comp continuous_fst)).mul continuous_snd)
      have hK2 : IsCompact K2 := (hU_comp.prod (compact_symBump μ)).image
        ((geo_map_cont.comp continuous_fst).mul continuous_snd)
      refine ⟨U, hU_nhds, K1 ×ˢ (K2 ×ˢ K2), hK1.prod (hK2.prod hK2), fun q hq v hv ↦ ?_⟩
      by_cases h1 : q.1.1⁻¹ * v.1 ∈ S
      · by_cases h2 : (geoMap q.1.1 q.1.2 q.2)⁻¹ * v.2.1 ∈ S
        · have h3 : (geoMap q.1.1 q.1.2 q.2)⁻¹ * v.2.2 ∉ S := fun hm ↦ hv
            ⟨⟨(q, q.1.1⁻¹ * v.1), ⟨hq, h1⟩, mul_inv_cancel_left _ _⟩,
             ⟨(q, (geoMap q.1.1 q.1.2 q.2)⁻¹ * v.2.1), ⟨hq, h2⟩, mul_inv_cancel_left _ _⟩,
             ⟨(q, (geoMap q.1.1 q.1.2 q.2)⁻¹ * v.2.2), ⟨hq, hm⟩, mul_inv_cancel_left _ _⟩⟩
          rw [left_diff_outside (contDiff_symBump μ) (geoLog (q.1.1⁻¹ * q.1.2)).tr h3,
            mul_zero, zero_smul]
        · rw [image_eq_zero_of_notMem_tsupport
            (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) h2,
            mul_zero, zero_mul, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport
          (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ u.1) h1,
          zero_mul, zero_mul, zero_smul]
  exact cont_unit_int hinner

private theorem integrable_edge_triple (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    [μ.IsHaarMeasure] {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) {Y : Matrix (Fin N) (Fin N) 𝕜} (hY : Y.trace = 0)
    (a b : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    Integrable (fun v : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (symBump μ (a⁻¹ * v.1).1 * symBump μ (b⁻¹ * v.2.1).1 *
        leftDiff Y (symBump μ) (b⁻¹ * v.2.2).1) •
        homCocycle ρ γ v.1 v.2.1 v.2.2) (μ.prod (μ.prod μ)) := by
  have hc0 := homCocycle_cont hsc hγ_cont
  let S := tsupport (fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ w.1)
  have hS : IsCompact S := compact_symBump μ
  let SY := tsupport (fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) w.1)
  have hSY : IsCompact SY := compact_leftDiff Y hY (contDiff_symBump μ) (compact_symBump μ)
  refine integrable_compact_cont (μ.prod (μ.prod μ))
    (((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
        continuous_fst))).mul
      ((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
        (continuous_fst.comp continuous_snd))))).mul
      ((contDiff_leftDiff Y (contDiff_symBump μ)).continuous.comp (cont_sl_val.comp
        (continuous_const.mul (continuous_snd.comp continuous_snd))))).smul hc0)
    ((hS.image (continuous_const_mul a)).prod
      ((hS.image (continuous_const_mul b)).prod (hSY.image (continuous_const_mul b))))
    fun v hv ↦ ?_
  by_cases h1 : a⁻¹ * v.1 ∈ S
  · by_cases h2 : b⁻¹ * v.2.1 ∈ S
    · have h3 : b⁻¹ * v.2.2 ∉ SY := fun hm ↦ hv
        ⟨⟨a⁻¹ * v.1, h1, mul_inv_cancel_left _ _⟩,
         ⟨b⁻¹ * v.2.1, h2, mul_inv_cancel_left _ _⟩,
         ⟨b⁻¹ * v.2.2, hm, mul_inv_cancel_left _ _⟩⟩
      rw [image_eq_zero_of_notMem_tsupport
        (f := fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) w.1) h3,
        mul_zero, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport
        (f := fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ w.1) h2,
        mul_zero, zero_mul, zero_smul]
  · rw [image_eq_zero_of_notMem_tsupport
      (f := fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ w.1) h1,
      zero_mul, zero_mul, zero_smul]

private theorem integrable_edge_pair (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    [μ.IsHaarMeasure] {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) {Y : Matrix (Fin N) (Fin N) 𝕜} (hY : Y.trace = 0)
    (c : ℝ) (v1 b : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    Integrable (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (c * symBump μ (b⁻¹ * p.1).1 * leftDiff Y (symBump μ) (b⁻¹ * p.2).1) •
        homCocycle ρ γ v1 p.1 p.2) (μ.prod μ) := by
  have hc0 := homCocycle_cont hsc hγ_cont
  let S := tsupport (fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ w.1)
  have hS : IsCompact S := compact_symBump μ
  let SY := tsupport (fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) w.1)
  have hSY : IsCompact SY := compact_leftDiff Y hY (contDiff_symBump μ) (compact_symBump μ)
  refine integrable_compact_cont (μ.prod μ)
    (((continuous_const.mul ((contDiff_symBump μ).continuous.comp (cont_sl_val.comp
      (continuous_const.mul continuous_fst)))).mul
      ((contDiff_leftDiff Y (contDiff_symBump μ)).continuous.comp (cont_sl_val.comp
        (continuous_const.mul continuous_snd)))).smul
      (hc0.comp ((continuous_const (y := v1)).prodMk (continuous_fst.prodMk continuous_snd))))
    ((hS.image (continuous_const_mul b)).prod (hSY.image (continuous_const_mul b))) fun p hp ↦ ?_
  by_cases h1 : b⁻¹ * p.1 ∈ S
  · have h2 : b⁻¹ * p.2 ∉ SY := fun hm ↦ hp
      ⟨⟨b⁻¹ * p.1, h1, mul_inv_cancel_left _ _⟩, ⟨b⁻¹ * p.2, hm, mul_inv_cancel_left _ _⟩⟩
    rw [image_eq_zero_of_notMem_tsupport
      (f := fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y (symBump μ) w.1) h2,
      mul_zero, zero_smul]
  · rw [image_eq_zero_of_notMem_tsupport
      (f := fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ w.1) h1,
      mul_zero, zero_mul, zero_smul]

/-- `G`-equivariance of `coneEdge μ ρ γ` (`\label{def:gs-gci-edge}`). -/
theorem cone_edge_equiv [CompleteSpace W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ)
    (g a b : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneEdge μ ρ γ (g * a, g * b) = ρ g (coneEdge μ ρ γ (a, b)) := by
  have hc0 := homCocycle_cont hsc hγ_cont
  let Y := (geoLog (a⁻¹ * b)).val
  have hY : Y.trace = 0 := (geoLog (a⁻¹ * b)).tr
  let S := tsupport (fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ w.1)
  have hS : IsCompact S := compact_symBump μ
  have hinv_ab : (g * a)⁻¹ * (g * b) = a⁻¹ * b := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g b, inv_mul_cancel, one_mul]
  have hcont_u : Continuous (fun u : ℝ ↦
      ∫ v : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜,
        (symBump μ (a⁻¹ * v.1).1 * symBump μ ((geoMap a b u)⁻¹ * v.2.1).1 *
          leftDiff Y (symBump μ) ((geoMap a b u)⁻¹ * v.2.2).1) •
          homCocycle ρ γ v.1 v.2.1 v.2.2 ∂(μ.prod (μ.prod μ))) := by
    refine compact_int_cont (μ.prod (μ.prod μ)) ?_ fun u₀ ↦ ?_
    · have hg_c : Continuous (fun x : ℝ × (Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜) ↦
          geoMap a b x.1) :=
        geo_map_cont.comp ((continuous_const (y := (a, b))).prodMk continuous_fst)
      exact (((((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (continuous_const.mul
            (continuous_fst.comp continuous_snd)))).mul
          ((contDiff_symBump μ).continuous.comp (cont_sl_val.comp (hg_c.inv.mul
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))))).mul
          ((contDiff_leftDiff Y (contDiff_symBump μ)).continuous.comp (cont_sl_val.comp
            (hg_c.inv.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).smul
        (hc0.comp continuous_snd))
    · let K1 := (fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ a * w) '' S
      let K2 := (fun r : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ geoMap a b r.1 * r.2) ''
        (Metric.closedBall u₀ 1 ×ˢ S)
      have hK1 : IsCompact K1 := hS.image (continuous_const_mul a)
      have hK2 : IsCompact K2 := ((isCompact_closedBall u₀ 1).prod hS).image
        ((geo_map_cont.comp ((continuous_const (y := (a, b))).prodMk continuous_fst)).mul
          continuous_snd)
      refine ⟨Metric.closedBall u₀ 1, Metric.closedBall_mem_nhds u₀ one_pos,
        K1 ×ˢ (K2 ×ˢ K2), hK1.prod (hK2.prod hK2), fun u hu v hv ↦ ?_⟩
      by_cases h1 : a⁻¹ * v.1 ∈ S
      · by_cases h2 : (geoMap a b u)⁻¹ * v.2.1 ∈ S
        · have h3 : (geoMap a b u)⁻¹ * v.2.2 ∉ S :=
            fun hm ↦ hv ⟨⟨a⁻¹ * v.1, h1, mul_inv_cancel_left _ _⟩,
              ⟨(u, (geoMap a b u)⁻¹ * v.2.1), ⟨hu, h2⟩, mul_inv_cancel_left _ _⟩,
              ⟨(u, (geoMap a b u)⁻¹ * v.2.2), ⟨hu, hm⟩, mul_inv_cancel_left _ _⟩⟩
          rw [left_diff_outside (contDiff_symBump μ) hY h3, mul_zero, zero_smul]
        · rw [image_eq_zero_of_notMem_tsupport
            (f := fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ w.1) h2,
            mul_zero, zero_mul, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport
          (f := fun w : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ symBump μ w.1) h1,
          zero_mul, zero_mul, zero_smul]
  unfold coneEdge
  rw [← (ρ g).intervalIntegral_comp_comm (hcont_u.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hI_u := integrable_edge_triple μ hsc hγ_cont hY a (geoMap a b u)
  have hI_l := integrable_edge_triple μ hsc hγ_cont hY (g * a) (geoMap (g * a) (g * b) u)
  rw [← (ρ g).integral_comp_comm hI_u, hinv_ab]
  rw [MeasureTheory.integral_prod _ hI_l,
    MeasureTheory.integral_prod _ ((ρ g).integrable_comp hI_u)]
  conv_lhs => rw [← integral_mul_left_eq_self _ g]
  refine integral_congr_ae (.of_forall fun v1 ↦ ?_)
  dsimp only
  have hI_l2 := integrable_edge_pair μ hsc hγ_cont hY (symBump μ ((g * a)⁻¹ * (g * v1)).1)
    (g * v1) (geoMap (g * a) (g * b) u)
  have hI_r2 := (ρ g).integrable_comp
    (integrable_edge_pair μ hsc hγ_cont hY (symBump μ (a⁻¹ * v1).1) v1 (geoMap a b u))
  rw [MeasureTheory.integral_prod _ hI_l2, MeasureTheory.integral_prod _ hI_r2]
  conv_lhs => rw [← integral_mul_left_eq_self _ g]
  refine integral_congr_ae (.of_forall fun v2 ↦ ?_)
  dsimp only
  conv_lhs => rw [← integral_mul_left_eq_self _ g]
  refine integral_congr_ae (.of_forall fun v3 ↦ ?_)
  dsimp only
  rw [geo_map_mul, map_smul, homCocycle_equiv]
  have hc1 : (g * a)⁻¹ * (g * v1) = a⁻¹ * v1 := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g v1, inv_mul_cancel, one_mul]
  have hc2 : (g * geoMap a b u)⁻¹ * (g * v2) = (geoMap a b u)⁻¹ * v2 := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g v2, inv_mul_cancel, one_mul]
  have hc3 : (g * geoMap a b u)⁻¹ * (g * v3) = (geoMap a b u)⁻¹ * v3 := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g v3, inv_mul_cancel, one_mul]
  rw [hc1, hc2, hc3]

end EdgeProps

/-- Ground realization exercising `cone_form_zero`, `geo_line_zero`, and `coneEdge` at `N = 3`
(`\label{prop:gs-gci-ground}`). -/
theorem ground_cone_integral :
    coneFormInt (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ)
      0 1 1 1 = 0 ∧
    geoLineInt (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ)
      0 (1, 1) = 0 ∧
    ∀ [MeasurableSpace (Matrix.SpecialLinearGroup (Fin 3) ℝ)]
      (μ : Measure (Matrix.SpecialLinearGroup (Fin 3) ℝ)),
      coneEdge μ (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ)
        0 (1, 1) = 0 := by
  refine ⟨cone_form_zero _ 1 1 1, geo_line_zero _ (1, 1), fun μ ↦ ?_⟩
  unfold coneEdge
  simp [homCocycle_apply]

end PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeIntegral
