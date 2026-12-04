/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeStokes

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reverse Geodesic Cone Stokes Theorem for Gårding One-Forms

Building on `GeodesicConeStokes` (under standard Lean axioms), this module proves the reverse
Van Est geodesic-cone Stokes identity: for any Gårding-smooth `K`-equivariant `1`-form `η`,
`coneFormInt ρ (extOne ρ η) x y z = homCobdry (geoLineInt ρ η) x y z`,
together with a concrete ground witness `ground_reverse_stokes` at `N = 3`.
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
open PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeStokes

namespace PaperLib.Algebra.KTheory.GarlandSiegel.ReverseConeStokes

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

private theorem lieDeriv_mat_sum {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type}
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    {v : W} (hv : IsDiffVec ρ v) (s : Finset ι) (c : ι → ℝ)
    (B : ι → Matrix (Fin N) (Fin N) 𝕜) (hB : ∀ i, (B i).trace = 0) :
    lieDeriv ρ (∑ i ∈ s, c i • B i)
      (by
        rw [Matrix.trace_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Matrix.trace_smul, hB i, smul_zero]) v =
      ∑ i ∈ s, c i • lieDeriv ρ (B i) (hB i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      obtain ⟨L, hL⟩ := hv
      rw [(hL 0 (Matrix.trace_zero (Fin N) 𝕜)).eq_lieDeriv, map_zero]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have htr_i : (c i • B i).trace = 0 := by rw [Matrix.trace_smul, hB i, smul_zero]
      have htr_s : (∑ j ∈ s, c j • B j).trace = 0 := by
        rw [Matrix.trace_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Matrix.trace_smul, hB j, smul_zero]
      rw [lieDeriv_mat_add hv htr_i htr_s, lieDeriv_mat_smul hv (c i) (hB i), ih]

section ReverseStokes

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

private theorem garding_curve_deriv (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {q : ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜} (hq_cont : Continuous q)
    {L : ℝ → Matrix (Fin N) (Fin N) 𝕜} (hL_cont : Continuous L)
    (hL_tr : ∀ t : ℝ, (L t).trace = 0)
    (hq_inv_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (q s)⁻¹.1) (-(L t * (q t)⁻¹.1)) t)
    (t₀ : ℝ) {v₀ : W} (hv₀ : v₀ ∈ gardingSub μ ρ) :
    HasDerivAt (fun s : ℝ ↦ ρ (q s) v₀) (ρ (q t₀) (lieDeriv ρ (L t₀) (hL_tr t₀) v₀)) t₀ := by
  let P : W → Prop := fun w ↦ w ∈ gardingSub μ ρ →
    HasDerivAt (fun s : ℝ ↦ ρ (q s) w) (ρ (q t₀) (lieDeriv ρ (L t₀) (hL_tr t₀) w)) t₀
  have hP : ∀ w ∈ gardingSub μ ρ, P w := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨f, v, hf, hfc, rfl⟩ _
      have hconv : ∀ s : ℝ, ρ (q s) (convOp μ ρ f v) =
          ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, f ((q s)⁻¹ * g).1 • ρ g v ∂μ := fun s ↦ by
        have hint : Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            f g.1 • ρ g v) μ :=
          integrable_conv μ hsc (hf.continuous.comp cont_sl_val) hfc v
        change ρ (q s) (∫ g, f g.1 • ρ g v ∂μ) = _
        rw [← (ρ (q s)).integral_comp_comm hint]
        have hpush : ∫ g, ρ (q s) (f g.1 • ρ g v) ∂μ = ∫ g, f g.1 • ρ (q s * g) v ∂μ :=
          integral_congr_ae (.of_forall fun g ↦ by
            dsimp only
            rw [map_smul, rep_mul_apply])
        rw [hpush]
        have hsh := integral_mul_left_eq_self
          (f := fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f ((q s)⁻¹ * g).1 • ρ g v)
          (μ := μ) (q s)
        simpa only [inv_mul_cancel_left] using hsh
      have hfun : (fun s ↦ ρ (q s) (convOp μ ρ f v)) =
          fun s ↦ ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, f ((q s)⁻¹ * g).1 • ρ g v ∂μ :=
        funext hconv
      have hqt_cont : Continuous (fun s ↦ (q s)⁻¹) := hq_cont.inv
      have hcont_F : Continuous (fun p : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          f ((q p.1)⁻¹ * p.2).1 • ρ p.2 v) :=
        (hf.continuous.comp (cont_sl_val.comp
          ((hqt_cont.comp continuous_fst).mul continuous_snd))).smul
          (hsc.continuous_comp continuous_snd continuous_const)
      have hcont_F' : Continuous (fun p : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          leftDiff (L p.1) f ((q p.1)⁻¹ * p.2).1 • ρ p.2 v) := by
        have hld : Continuous (fun p : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            leftDiff (L p.1) f ((q p.1)⁻¹ * p.2).1) := by
          have hrew : (fun p : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
              leftDiff (L p.1) f ((q p.1)⁻¹ * p.2).1) =
              fun p ↦ -fderiv ℝ f ((q p.1)⁻¹ * p.2).1 (L p.1 * ((q p.1)⁻¹ * p.2).1) :=
            funext fun _ ↦ rfl
          rw [hrew]
          have hA : Continuous (fun p : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
              ((q p.1)⁻¹ * p.2).1) :=
            cont_sl_val.comp ((hqt_cont.comp continuous_fst).mul continuous_snd)
          exact (((hf.continuous_fderiv (by simp)).comp hA).clm_apply
            ((hL_cont.comp continuous_fst).mul hA)).neg
        exact hld.smul (hsc.continuous_comp continuous_snd continuous_const)
      have hd : HasDerivAt (fun s ↦ ∫ g, f ((q s)⁻¹ * g).1 • ρ g v ∂μ)
          (∫ g, leftDiff (L t₀) f ((q t₀)⁻¹ * g).1 • ρ g v ∂μ) t₀ := by
        refine compact_int_deriv μ (t₀ := t₀)
          (F := fun s g ↦ f ((q s)⁻¹ * g).1 • ρ g v)
          (F' := fun s g ↦ leftDiff (L s) f ((q s)⁻¹ * g).1 • ρ g v) hcont_F hcont_F'
          (fun t g ↦ (curve_comp_deriv hf (hq_inv_d t) g).smul_const (ρ g v)) ?_
        let S := tsupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1)
        let K := (fun r : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ q r.1 * r.2) ''
          (Metric.closedBall t₀ 1 ×ˢ S)
        have hK : IsCompact K := ((isCompact_closedBall t₀ 1).prod hfc).image
          ((hq_cont.comp continuous_fst).mul continuous_snd)
        refine ⟨1, one_pos, K, hK, fun t ht g hg ↦ ?_⟩
        have hnot : (q t)⁻¹ * g ∉ S := fun hm ↦
          hg ⟨(t, (q t)⁻¹ * g), ⟨Metric.ball_subset_closedBall ht, hm⟩, mul_inv_cancel_left _ _⟩
        refine ⟨by rw [image_eq_zero_of_notMem_tsupport
            (f := fun u : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f u.1) hnot, zero_smul],
          by rw [left_diff_outside hf (hL_tr t) hnot, zero_smul]⟩
      have heq_rhs : (∫ g, leftDiff (L t₀) f ((q t₀)⁻¹ * g).1 • ρ g v ∂μ) =
          ρ (q t₀) (lieDeriv ρ (L t₀) (hL_tr t₀) (convOp μ ρ f v)) := by
        rw [(convOp_deriv μ hunit hsc (L t₀) (hL_tr t₀) hf hfc v).eq_lieDeriv]
        have hfc' : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            leftDiff (L t₀) f g.1) := compact_leftDiff (L t₀) (hL_tr t₀) hf hfc
        have hint' : Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            leftDiff (L t₀) f g.1 • ρ g v) μ :=
          integrable_conv μ hsc ((contDiff_leftDiff (L t₀) hf).continuous.comp cont_sl_val) hfc' v
        change _ = ρ (q t₀) (∫ g, leftDiff (L t₀) f g.1 • ρ g v ∂μ)
        rw [← (ρ (q t₀)).integral_comp_comm hint']
        have hpush : ∫ g, ρ (q t₀) (leftDiff (L t₀) f g.1 • ρ g v) ∂μ =
            ∫ g, leftDiff (L t₀) f g.1 • ρ (q t₀ * g) v ∂μ :=
          integral_congr_ae (.of_forall fun g ↦ by
            dsimp only
            rw [map_smul, rep_mul_apply])
        rw [hpush]
        have hsh := integral_mul_left_eq_self
          (f := fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            leftDiff (L t₀) f ((q t₀)⁻¹ * g).1 • ρ g v) (μ := μ) (q t₀)
        simpa only [inv_mul_cancel_left] using hsh.symm
      rw [hfun, ← heq_rhs]
      exact hd
    · intro _
      have h0 : lieDeriv ρ (L t₀) (hL_tr t₀) (0 : W) = 0 :=
        (hasLieDeriv_zero ρ (L t₀) (hL_tr t₀)).eq_lieDeriv
      simpa only [map_zero, h0] using hasDerivAt_const t₀ (0 : W)
    · intro w₁ w₂ hw₁ hw₂ ih₁ ih₂ _
      have hd1 := ih₁ hw₁
      have hd2 := ih₂ hw₂
      have hadd : lieDeriv ρ (L t₀) (hL_tr t₀) (w₁ + w₂) =
          lieDeriv ρ (L t₀) (hL_tr t₀) w₁ + lieDeriv ρ (L t₀) (hL_tr t₀) w₂ :=
        (hasLieDeriv_add (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hw₁) (L t₀) (hL_tr t₀))
          (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hw₂) (L t₀) (hL_tr t₀))).eq_lieDeriv
      simpa only [map_add, hadd] using hd1.fun_add hd2
    · intro c w₁ hw₁ ih₁ _
      have hd1 := ih₁ hw₁
      have hsm : lieDeriv ρ (L t₀) (hL_tr t₀) (c • w₁) =
          c • lieDeriv ρ (L t₀) (hL_tr t₀) w₁ :=
        (hasLieDeriv_smul c
          (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hw₁) (L t₀) (hL_tr t₀))).eq_lieDeriv
      have hfun : (fun s ↦ ρ (q s) (c • w₁)) = c • fun s ↦ ρ (q s) w₁ :=
        funext fun s ↦ map_smul (ρ (q s)) c w₁
      rw [hfun, hsm, map_smul]
      exact hd1.const_smul c
  exact hP v₀ hv₀ hv₀

/-- **Reverse Van Est Stokes Identity**: for any Gårding-smooth `K`-equivariant `1`-form `η`,
integrating `extOne ρ η` over `coneMap x y z` equals `homCobdry (geoLineInt ρ η) x y z`
(`\label{thm:gs-rcs-stokes}`). -/
theorem reverse_cone_stokes (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hη_mem : η ∈ formOneSub ρ) (hη_g : IsGardingOne μ ρ η)
    (x y z : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneFormInt ρ (extOne ρ η) x y z = homCobdry (geoLineInt ρ η) x y z := by
  have hdiff_η : ∀ a, IsDiffVec ρ (η a) := fun a ↦ garding_isDiffVec μ hunit hsc (hη_g a)
  have hpull_sm := cone_pull_smooth x y z
  have hQ_cont : Continuous (fun p : ℝ × ℝ ↦ coneMap x y z p.1 p.2) :=
    geo_map_cont.comp (((continuous_const (y := x)).prodMk
      (geo_map_cont.comp ((continuous_const (y := (y, z))).prodMk continuous_snd))).prodMk
      continuous_fst)
  have hsymU_sm : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ coneSymU x y z p.1 p.2 a) := fun a ↦ by
    let proj : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ RCLike.re (M * (symBasis 𝕜 N a).val).trace
          map_add' := fun M1 M2 ↦ by rw [Matrix.add_mul, Matrix.trace_add, map_add]
          map_smul' := fun r M ↦ by
            rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜),
              smul_eq_mul, RCLike.re_ofReal_mul]
            rfl }
        ((N : ℝ) * ‖(symBasis 𝕜 N a).val‖) fun M ↦ by
          change ‖RCLike.re (M * (symBasis 𝕜 N a).val).trace‖ ≤ _
          have h1 : ‖RCLike.re (M * (symBasis 𝕜 N a).val).trace‖ ≤
              ‖(M * (symBasis 𝕜 N a).val).trace‖ := RCLike.norm_re_le_norm _
          have h2 : ‖(M * (symBasis 𝕜 N a).val).trace‖ ≤
              (N : ℝ) * ‖M * (symBasis 𝕜 N a).val‖ := by
            calc ‖∑ i : Fin N, (M * (symBasis 𝕜 N a).val) i i‖
                ≤ ∑ i : Fin N, ‖(M * (symBasis 𝕜 N a).val) i i‖ := norm_sum_le _ _
              _ ≤ ∑ _i : Fin N, ‖M * (symBasis 𝕜 N a).val‖ :=
                  Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_linfty_opNorm _ i i
              _ = (N : ℝ) * ‖M * (symBasis 𝕜 N a).val‖ := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h3 := mul_le_mul_of_nonneg_left (norm_mul_le M (symBasis 𝕜 N a).val)
            (Nat.cast_nonneg N)
          calc ‖RCLike.re (M * (symBasis 𝕜 N a).val).trace‖
              ≤ (N : ℝ) * (‖M‖ * ‖(symBasis 𝕜 N a).val‖) := h1.trans (h2.trans h3)
            _ = (N : ℝ) * ‖(symBasis 𝕜 N a).val‖ * ‖M‖ := by ring
    exact proj.contDiff.comp hpull_sm.1
  have hsymV_sm : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ coneSymV x y z p.1 p.2 a) := fun a ↦ by
    let proj : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ RCLike.re (M * (symBasis 𝕜 N a).val).trace
          map_add' := fun M1 M2 ↦ by rw [Matrix.add_mul, Matrix.trace_add, map_add]
          map_smul' := fun r M ↦ by
            rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜),
              smul_eq_mul, RCLike.re_ofReal_mul]
            rfl }
        ((N : ℝ) * ‖(symBasis 𝕜 N a).val‖) fun M ↦ by
          change ‖RCLike.re (M * (symBasis 𝕜 N a).val).trace‖ ≤ _
          have h1 : ‖RCLike.re (M * (symBasis 𝕜 N a).val).trace‖ ≤
              ‖(M * (symBasis 𝕜 N a).val).trace‖ := RCLike.norm_re_le_norm _
          have h2 : ‖(M * (symBasis 𝕜 N a).val).trace‖ ≤
              (N : ℝ) * ‖M * (symBasis 𝕜 N a).val‖ := by
            calc ‖∑ i : Fin N, (M * (symBasis 𝕜 N a).val) i i‖
                ≤ ∑ i : Fin N, ‖(M * (symBasis 𝕜 N a).val) i i‖ := norm_sum_le _ _
              _ ≤ ∑ _i : Fin N, ‖M * (symBasis 𝕜 N a).val‖ :=
                  Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_linfty_opNorm _ i i
              _ = (N : ℝ) * ‖M * (symBasis 𝕜 N a).val‖ := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h3 := mul_le_mul_of_nonneg_left (norm_mul_le M (symBasis 𝕜 N a).val)
            (Nat.cast_nonneg N)
          calc ‖RCLike.re (M * (symBasis 𝕜 N a).val).trace‖
              ≤ (N : ℝ) * (‖M‖ * ‖(symBasis 𝕜 N a).val‖) := h1.trans (h2.trans h3)
            _ = (N : ℝ) * ‖(symBasis 𝕜 N a).val‖ * ‖M‖ := by ring
    exact proj.contDiff.comp hpull_sm.2
  have hskewV_cont : ∀ r, Continuous (fun p : ℝ × ℝ ↦ coneSkewV x y z p.1 p.2 r) := fun r ↦
    ((RCLike.reCLM (K := 𝕜)).continuous.comp
      ((hpull_sm.2.continuous.mul continuous_const).matrix_trace)).neg
  let Eu : ℝ → ℝ → W := fun u v ↦
    ∑ a, coneSymU x y z u v a • ρ (coneMap x y z u v) (η a)
  let Ev : ℝ → ℝ → W := fun u v ↦
    ∑ b, coneSymV x y z u v b • ρ (coneMap x y z u v) (η b)
  let Dv : ℝ → ℝ → W := fun u v ↦
    ∑ b, (deriv (fun s ↦ coneSymV x y z s v b) u • ρ (coneMap x y z u v) (η b) +
      coneSymV x y z u v b • ρ (coneMap x y z u v)
        (lieDeriv ρ (conePullU x y z u v) (cone_pull_trace x y z u v).1 (η b)))
  let Du : ℝ → ℝ → W := fun u v ↦
    ∑ a, (deriv (fun s ↦ coneSymU x y z u s a) v • ρ (coneMap x y z u v) (η a) +
      coneSymU x y z u v a • ρ (coneMap x y z u v)
        (lieDeriv ρ (conePullV x y z u v) (cone_pull_trace x y z u v).2 (η a)))
  have hlieU_eq : ∀ u v b,
      lieDeriv ρ (conePullU x y z u v) (cone_pull_trace x y z u v).1 (η b) =
      ∑ a, coneSymU x y z u v a •
        lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η b) := fun u v b ↦ by
    have hcd : conePullU x y z u v =
        ∑ a, coneSymU x y z u v a • (symBasis 𝕜 N a).val := by
      have hs := congrArg SymLie.toMat ((symBasis 𝕜 N).sum_repr' (geoLog (x⁻¹ * geoMap y z v)))
      rw [map_sum] at hs
      change _ = conePullU x y z u v at hs
      rw [← hs]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, real_inner_comm]
      rfl
    have htr_u : (∑ a, coneSymU x y z u v a • (symBasis 𝕜 N a).val).trace = 0 := by
      rw [Matrix.trace_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [Matrix.trace_smul, (symBasis 𝕜 N a).tr, smul_zero]
    have hsum := lieDeriv_mat_sum (hdiff_η b) Finset.univ (fun a ↦ coneSymU x y z u v a)
      (fun a ↦ (symBasis 𝕜 N a).val) (fun a ↦ (symBasis 𝕜 N a).tr)
    have hstep : lieDeriv ρ (conePullU x y z u v) (cone_pull_trace x y z u v).1 (η b) =
        lieDeriv ρ (∑ a, coneSymU x y z u v a • (symBasis 𝕜 N a).val) htr_u (η b) := by
      congr 1
    rw [hstep, hsum]
  have hlieV_eq : ∀ u v a,
      lieDeriv ρ (conePullV x y z u v) (cone_pull_trace x y z u v).2 (η a) =
      (∑ b, coneSymV x y z u v b •
        lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (η a)) +
      (∑ r, coneSkewV x y z u v r •
        ∑ c, structConst 𝕜 N r a c • η c) := fun u v a ↦ by
    have hcd := cartan_decomp (conePullV x y z u v) (cone_pull_trace x y z u v).2
    have htr1 : (∑ b, coneSymV x y z u v b • (symBasis 𝕜 N b).val).trace = 0 := by
      rw [Matrix.trace_sum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Matrix.trace_smul, (symBasis 𝕜 N b).tr, smul_zero]
    have htr2 : (∑ r, coneSkewV x y z u v r • (skewBasis 𝕜 N r).val).trace = 0 := by
      rw [Matrix.trace_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero]
    have hadd := lieDeriv_mat_add (hdiff_η a) htr1 htr2
    have hs1 := lieDeriv_mat_sum (hdiff_η a) Finset.univ (fun b ↦ coneSymV x y z u v b)
      (fun b ↦ (symBasis 𝕜 N b).val) (fun b ↦ (symBasis 𝕜 N b).tr)
    have hs2 := lieDeriv_mat_sum (hdiff_η a) Finset.univ (fun r ↦ coneSkewV x y z u v r)
      (fun r ↦ (skewBasis 𝕜 N r).val) (fun r ↦ (skewBasis 𝕜 N r).tr)
    have hcd' : conePullV x y z u v =
        (∑ b, coneSymV x y z u v b • (symBasis 𝕜 N b).val) +
        (∑ r, coneSkewV x y z u v r • (skewBasis 𝕜 N r).val) := hcd
    have hstep : lieDeriv ρ (conePullV x y z u v) (cone_pull_trace x y z u v).2 (η a) =
        lieDeriv ρ ((∑ b, coneSymV x y z u v b • (symBasis 𝕜 N b).val) +
          (∑ r, coneSkewV x y z u v r • (skewBasis 𝕜 N r).val))
          (by rw [Matrix.trace_add, htr1, htr2, add_zero]) (η a) := by
      congr 1
    rw [hstep, hadd, hs1, hs2]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [form_one_skew hη_mem hdiff_η r a]
  have hDv_cont : Continuous (Function.uncurry Dv) := by
    have hrew : Function.uncurry Dv = fun p : ℝ × ℝ ↦
        ∑ b, (fderiv ℝ (fun q : ℝ × ℝ ↦ coneSymV x y z q.1 q.2 b) p (1, 0) •
          ρ (coneMap x y z p.1 p.2) (η b) +
          coneSymV x y z p.1 p.2 b • ρ (coneMap x y z p.1 p.2)
            (∑ a, coneSymU x y z p.1 p.2 a •
              lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η b))) := funext fun p ↦ by
      dsimp only [Function.uncurry, Dv]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hlieU_eq p.1 p.2 b]
      have hf := ((hsymV_sm b).differentiable (by simp)).differentiableAt (x := p) |>.hasFDerivAt
      have hc : HasDerivAt (fun s ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hcomp0 := hf.comp_hasDerivAt p.1 hc
      have hcomp : HasDerivAt (fun s ↦ coneSymV x y z s p.2 b)
          (fderiv ℝ (fun q : ℝ × ℝ ↦ coneSymV x y z q.1 q.2 b) p (1, 0)) p.1 := hcomp0
      rw [hcomp.deriv]
    rw [hrew]
    refine cont_sum Finset.univ _ fun b _ ↦ ?_
    refine (((((hsymV_sm b).continuous_fderiv (by simp)).clm_apply continuous_const).smul
      (hsc.continuous_comp hQ_cont continuous_const)).add ?_)
    exact (hsymV_sm b).continuous.smul (hsc.continuous_comp hQ_cont
      (cont_sum Finset.univ _ fun a _ ↦
        (hsymU_sm a).continuous.smul continuous_const))
  have hDu_cont : Continuous (Function.uncurry Du) := by
    have hrew : Function.uncurry Du = fun p : ℝ × ℝ ↦
        ∑ a, (fderiv ℝ (fun q : ℝ × ℝ ↦ coneSymU x y z q.1 q.2 a) p (0, 1) •
          ρ (coneMap x y z p.1 p.2) (η a) +
          coneSymU x y z p.1 p.2 a • ρ (coneMap x y z p.1 p.2)
            ((∑ b, coneSymV x y z p.1 p.2 b •
              lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (η a)) +
            (∑ r, coneSkewV x y z p.1 p.2 r • ∑ c, structConst 𝕜 N r a c • η c))) :=
      funext fun p ↦ by
        dsimp only [Function.uncurry, Du]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hlieV_eq p.1 p.2 a]
        have hf := ((hsymU_sm a).differentiable (by simp)).differentiableAt (x := p) |>.hasFDerivAt
        have hc : HasDerivAt (fun s ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        have hcomp0 := hf.comp_hasDerivAt p.2 hc
        have hcomp : HasDerivAt (fun s ↦ coneSymU x y z p.1 s a)
            (fderiv ℝ (fun q : ℝ × ℝ ↦ coneSymU x y z q.1 q.2 a) p (0, 1)) p.2 := hcomp0
        rw [hcomp.deriv]
    rw [hrew]
    refine cont_sum Finset.univ _ fun a _ ↦ ?_
    refine (((((hsymU_sm a).continuous_fderiv (by simp)).clm_apply continuous_const).smul
      (hsc.continuous_comp hQ_cont continuous_const)).add ?_)
    exact (hsymU_sm a).continuous.smul (hsc.continuous_comp hQ_cont
      ((cont_sum Finset.univ _ fun b _ ↦
        (hsymV_sm b).continuous.smul continuous_const).add
      (cont_sum Finset.univ _ fun r _ ↦
        (hskewV_cont r).smul continuous_const)))
  have hder_v : ∀ u v, HasDerivAt (fun s ↦ Ev s v) (Dv u v) u := fun u v ↦ by
    refine HasDerivAt.fun_sum fun b _ ↦ ?_
    have hc_d : HasDerivAt (fun s ↦ coneSymV x y z s v b)
        (deriv (fun s ↦ coneSymV x y z s v b) u) u :=
      (((hsymV_sm b).comp (contDiff_id.prodMk (contDiff_const (c := v)))).differentiable
        (by simp)).differentiableAt.hasDerivAt
    have hv_d : HasDerivAt (fun s ↦ ρ (coneMap x y z s v) (η b))
        (ρ (coneMap x y z u v)
          (lieDeriv ρ (conePullU x y z u v) (cone_pull_trace x y z u v).1 (η b))) u :=
      garding_curve_deriv μ hunit hsc
        (hQ_cont.comp (continuous_id.prodMk (continuous_const (y := v))))
        (hpull_sm.1.continuous.comp (continuous_id.prodMk (continuous_const (y := v))))
        (fun s ↦ (cone_pull_trace x y z s v).1)
        (fun s ↦ cone_inv_u x y z s v) u (hη_g b)
    exact ((hc_d.smul hv_d).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
      (add_comm _ _)
  have hder_u : ∀ u v, HasDerivAt (fun s ↦ Eu u s) (Du u v) v := fun u v ↦ by
    refine HasDerivAt.fun_sum fun a _ ↦ ?_
    have hc_d : HasDerivAt (fun s ↦ coneSymU x y z u s a)
        (deriv (fun s ↦ coneSymU x y z u s a) v) v :=
      (((hsymU_sm a).comp ((contDiff_const (c := u)).prodMk contDiff_id)).differentiable
        (by simp)).differentiableAt.hasDerivAt
    have hv_d : HasDerivAt (fun s ↦ ρ (coneMap x y z u s) (η a))
        (ρ (coneMap x y z u v)
          (lieDeriv ρ (conePullV x y z u v) (cone_pull_trace x y z u v).2 (η a))) v :=
      garding_curve_deriv μ hunit hsc
        (hQ_cont.comp ((continuous_const (y := u)).prodMk continuous_id))
        (hpull_sm.2.continuous.comp ((continuous_const (y := u)).prodMk continuous_id))
        (fun s ↦ (cone_pull_trace x y z u s).2)
        (fun s ↦ cone_inv_v x y z u s) v (hη_g a)
    exact ((hc_d.smul hv_d).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
      (add_comm _ _)
  have hdiff : ∀ u v, Dv u v - Du u v =
      ρ (coneMap x y z u v)
        (∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) • (extOne ρ η) (a, b)) :=
    fun u v ↦ by
      dsimp only [Dv, Du]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hrearr : ∀ A1 A2 B1 B2 : W, (A1 + A2) - (B1 + B2) = (A1 - B1) + (A2 - B2) :=
        fun _ _ _ _ ↦ by abel
      rw [hrearr]
      have hmc : (∑ c, deriv (fun s ↦ coneSymV x y z s v c) u • ρ (coneMap x y z u v) (η c)) -
          (∑ c, deriv (fun s ↦ coneSymU x y z u s c) v • ρ (coneMap x y z u v) (η c)) =
          ∑ a, coneSymU x y z u v a • ρ (coneMap x y z u v)
            (∑ r, coneSkewV x y z u v r • ∑ c, structConst 𝕜 N r a c • η c) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : ∑ c, (deriv (fun s ↦ coneSymV x y z s v c) u • ρ (coneMap x y z u v) (η c) -
            deriv (fun s ↦ coneSymU x y z u s c) v • ρ (coneMap x y z u v) (η c)) =
            ∑ c, ∑ r, ∑ a, (coneSkewV x y z u v r * coneSymU x y z u v a *
              structConst 𝕜 N r a c) • ρ (coneMap x y z u v) (η c) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← sub_smul, cone_maurer_cartan x y z u v c, Finset.sum_smul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_smul]
        rw [h1]
        have h2 : ∑ a, coneSymU x y z u v a • ρ (coneMap x y z u v)
            (∑ r, coneSkewV x y z u v r • ∑ c, structConst 𝕜 N r a c • η c) =
            ∑ a, ∑ r, ∑ c, (coneSkewV x y z u v r * coneSymU x y z u v a *
              structConst 𝕜 N r a c) • ρ (coneMap x y z u v) (η c) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul, map_sum, Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [map_smul, smul_smul, smul_smul, mul_comm (coneSymU x y z u v a), mul_assoc]
        rw [h2, Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hterm1 : ∑ b, coneSymV x y z u v b • ρ (coneMap x y z u v)
          (lieDeriv ρ (conePullU x y z u v) (cone_pull_trace x y z u v).1 (η b)) =
          ∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) • ρ (coneMap x y z u v)
            (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η b)) := by
        simp_rw [hlieU_eq u v, map_sum, map_smul, Finset.smul_sum, smul_smul,
          mul_comm (coneSymV x y z u v _)]
        exact Finset.sum_comm
      have hterm2 : ∑ a, coneSymU x y z u v a • ρ (coneMap x y z u v)
          (lieDeriv ρ (conePullV x y z u v) (cone_pull_trace x y z u v).2 (η a)) =
          (∑ a, ∑ b, (coneSymU x y z u v a * coneSymV x y z u v b) • ρ (coneMap x y z u v)
            (lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (η a))) +
          (∑ a, coneSymU x y z u v a • ρ (coneMap x y z u v)
            (∑ r, coneSkewV x y z u v r • ∑ c, structConst 𝕜 N r a c • η c)) := by
        simp_rw [hlieV_eq u v, map_add, smul_add, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_smul, smul_smul]
      rw [hmc, hterm1, hterm2]
      have hcancel : ∀ X Y Z : W, Z + (X - (Y + Z)) = X - Y := fun _ _ _ ↦ by abel
      rw [hcancel, ← Finset.sum_sub_distrib, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, ext_one_apply, map_sub, smul_sub]
  have hstokes := rect_stokes hDu_cont hDv_cont hder_v hder_u hdiff
  have hEv0 : ∀ v : ℝ, Ev 0 v = 0 := fun v ↦
    Finset.sum_eq_zero fun b _ ↦ by rw [(cone_u_zero x y z v).2.2 b, zero_smul]
  have hEu0 : (∫ u in (0 : ℝ)..1, Eu u 0) = geoLineInt ρ η (x, y) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [Eu]
    rw [map_sum, (cone_v_zero x y z u).1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul]
    congr 1
    change RCLike.re (conePullU x y z u 0 * (symBasis 𝕜 N a).val).trace =
      RCLike.re ((geoLog (x⁻¹ * y)).val * (symBasis 𝕜 N a).val).trace
    rw [(cone_v_zero x y z u).2]
  have hEu1 : (∫ u in (0 : ℝ)..1, Eu u 1) = geoLineInt ρ η (x, z) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [Eu]
    rw [map_sum, (cone_v_one x y z u).1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul]
    congr 1
    change RCLike.re (conePullU x y z u 1 * (symBasis 𝕜 N a).val).trace =
      RCLike.re ((geoLog (x⁻¹ * z)).val * (symBasis 𝕜 N a).val).trace
    rw [(cone_v_one x y z u).2]
  have hEv1 : (∫ v in (0 : ℝ)..1, Ev 1 v) = geoLineInt ρ η (y, z) := by
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    dsimp only [Ev]
    obtain ⟨hk, hcone⟩ := cone_u_one x y z v
    let k := coneUnit x y z v
    have hstep : ∑ b, coneSymV x y z 1 v b • ρ (coneMap x y z 1 v) (η b) =
        ρ (geoMap y z v) (∑ b, coneSymV x y z 1 v b • ρ k (η b)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, hcone, rep_mul_apply]
    rw [hstep]
    congr 1
    have hinner : ∑ b, coneSymV x y z 1 v b • ρ k (η b) =
        ∑ a, ∑ c, (inner ℝ (geoLog (y⁻¹ * z)) (symBasis 𝕜 N a) *
          ∑ b, conjMat k hk b a * conjMat k hk b c) • η c := by
      have h1 : ∑ b, coneSymV x y z 1 v b • ρ k (η b) =
          ∑ b, ∑ a, ∑ c, (inner ℝ (geoLog (y⁻¹ * z)) (symBasis 𝕜 N a) *
            (conjMat k hk b a * conjMat k hk b c)) • η c := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [cone_sym_one x y z v b, hη_mem k hk b, Finset.sum_smul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [smul_smul, mul_assoc]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_smul]
    rw [hinner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp only [conj_mat_orth k hk a a, ↓reduceIte, mul_one]
    · intro c _ hca
      simp only [conj_mat_orth k hk a c, Ne.symm hca, ↓reduceIte, mul_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hEv_sub : (∫ v in (0 : ℝ)..1, (Ev 1 v - Ev 0 v)) = geoLineInt ρ η (y, z) := by
    simp_rw [hEv0, sub_zero]
    exact hEv1
  have hEu_sub : (∫ u in (0 : ℝ)..1, (Eu u 1 - Eu u 0)) =
      geoLineInt ρ η (x, z) - geoLineInt ρ η (x, y) := by
    have hcont_Eu : ∀ v, Continuous (fun u ↦ Eu u v) := fun v ↦
      cont_sum Finset.univ _ fun a _ ↦
        ((hsymU_sm a).continuous.comp (continuous_id.prodMk (continuous_const (y := v)))).smul
          (hsc.continuous_comp (hQ_cont.comp (continuous_id.prodMk (continuous_const (y := v))))
            continuous_const)
    rw [intervalIntegral.integral_sub ((hcont_Eu 1).intervalIntegrable 0 1)
      ((hcont_Eu 0).intervalIntegrable 0 1), hEu1, hEu0]
  have hstokes' : coneFormInt ρ (extOne ρ η) x y z =
      (∫ v in (0 : ℝ)..1, (Ev 1 v - Ev 0 v)) - (∫ u in (0 : ℝ)..1, (Eu u 1 - Eu u 0)) := hstokes
  rw [hstokes', hEv_sub, hEu_sub, homCobdry_apply]
  abel

end ReverseStokes

/-- Ground realization exercising `reverse_cone_stokes` at `N = 3`
(`\label{prop:gs-rcs-ground}`). -/
theorem ground_reverse_stokes :
    coneFormInt (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ)
      (extOne (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ) 0) 1 1 1 =
    homCobdry (geoLineInt (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ) 0)
      1 1 1 := by
  let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 3) ℝ) := borel _
  have _ : BorelSpace (Matrix.SpecialLinearGroup (Fin 3) ℝ) := ⟨rfl⟩
  have hunit : (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ).IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun _ _ ↦ rfl
  have hsc := ContRepresentation.isJointlyContinuous_trivial
    (R := ℝ) (G := Matrix.SpecialLinearGroup (Fin 3) ℝ) (E := ℝ)
  exact reverse_cone_stokes Measure.haar hunit hsc (Submodule.zero_mem _)
    (fun _ ↦ Submodule.zero_mem _) 1 1 1

end PaperLib.Algebra.KTheory.GarlandSiegel.ReverseConeStokes
