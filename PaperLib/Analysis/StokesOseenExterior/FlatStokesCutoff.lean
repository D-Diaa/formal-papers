/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.StokesFlattened
public import TauCeti.Analysis.Sobolev.W1p.Multiplication

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cutoff Localization of Flattened Weak Stokes Solutions to the Upper Half-Space

This module localizes a weak flattened Stokes solution `(u, p)` on a flat box `flatBoxOpen r₀`
vanishing on the flat bottom boundary `{y₂ = 0}` to a global weak flattened Stokes solution
`(uH, pH)` on `upperHalfSpace3` with `uH j ∈ W^{1,2}_0(upperHalfSpace3)` and compact support in
`ball 0 (3 * r₀ / 4)`:

1. **Flattened cutoff derivatives & IBP**: `flatCutoffDeriv`, `setIntegral_value_mul_cutoff_eq_neg`,
   and the localized weak momentum and divergence identities on `Q ≤ H` for any smooth compactly
   supported cutoff `η` with `tsupport η ∩ H ⊆ Q`.
2. **Half-space localization with pressure-free estimates**:
   `exists_flattened_stokes_cutoff_halfSpace` combines
   `IsWeakFlattenedStokesOn.exists_sub_avg_pressure_bound_flatBox` with a smooth cutoff equal to
   `1` on `closedBall 0 (r₀ / 2)` and supported in `ball 0 (3 * r₀ / 4)`, giving quantitative
   bounds on `(fH, hH, uH, pH)` completely independent of `‖p‖`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior
open Filter Function _root_.MeasureTheory Metric Set Real TopologicalSpace Matrix
open scoped ContDiff Distributions ENNReal NNReal Gradient InnerProductSpace Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Section 1: Flattened Cutoff Derivative and Integration by Parts -/

section CutoffHelpers

/-- The flattened directional derivative `B_j η = ∂_j η - flatSlope3 ψ j · ∂₂ η` of a scalar
function `η : Euclid3 → ℝ`. -/
def flatCutoffDeriv (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (η : Euclid3 → ℝ) (j : Fin 3)
    (y : Euclid3) : ℝ :=
  ⟪∇ η y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ -
    flatSlope3 ψ j y * ⟪∇ η y, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ

theorem flatCutoffDeriv_eq_zero_of_notMem_tsupport {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {η : Euclid3 → ℝ} {j : Fin 3} {y : Euclid3} (hy : y ∉ tsupport η) :
    flatCutoffDeriv ψ η j y = 0 := by
  simp [flatCutoffDeriv, gradient_of_notMem_tsupport hy]

theorem continuous_flatCutoffDeriv {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η) (j : Fin 3) :
    Continuous (flatCutoffDeriv ψ η j) := by
  have hgη : Continuous (∇ η) := ContDiff.continuous_gradient hη (by simp)
  exact (hgη.inner continuous_const).sub
    ((contDiff_flatSlope3 hψ j).continuous.mul (hgη.inner continuous_const))

theorem abs_flatCutoffDeriv_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {η : Euclid3 → ℝ} {N : ℝ}
    (hgN : ∀ x, ‖∇ η x‖ ≤ N) (j : Fin 3) (y : Euclid3) :
    |flatCutoffDeriv ψ η j y| ≤ (1 + M) * N := by
  have h1 : |⟪∇ η y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ| ≤ N := by
    have := abs_real_inner_le_norm (∇ η y) (EuclideanSpace.single j (1 : ℝ))
    rw [PiLp.norm_single, norm_one, mul_one] at this
    exact this.trans (hgN y)
  have h2 : |⟪∇ η y, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ| ≤ N := by
    have := abs_real_inner_le_norm (∇ η y) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    rw [PiLp.norm_single, norm_one, mul_one] at this
    exact this.trans (hgN y)
  have h3 : |flatSlope3 ψ j y| ≤ M := abs_flatSlope3_le hψ j y
  have hmul :
      |flatSlope3 ψ j y * ⟪∇ η y, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ| ≤ M * N := by
    rw [abs_mul]; exact mul_le_mul h3 h2 (abs_nonneg _) hψ.pos.le
  calc |flatCutoffDeriv ψ η j y|
      ≤ |⟪∇ η y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ| +
          |flatSlope3 ψ j y * ⟪∇ η y, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ| :=
        abs_sub _ _
    _ ≤ N + M * N := add_le_add h1 hmul
    _ = (1 + M) * N := by ring

private lemma exists_lipschitzWith_mul_matrixBilinearForm_gradient
    {Q H : Opens Euclid3} {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K fun x ↦ matrixBilinearForm (a x))
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hts : tsupport η ∩ (H : Set Euclid3) ⊆ (Q : Set Euclid3)) (φ : 𝓓(H, ℝ)) (v : Euclid3) :
    ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ φ y * matrixBilinearForm (a y) v (∇ η y)) ∧
      HasCompactSupport (fun y ↦ φ y * matrixBilinearForm (a y) v (∇ η y)) ∧
      tsupport (fun y ↦ φ y * matrixBilinearForm (a y) v (∇ η y)) ⊆ (Q : Set Euclid3) := by
  obtain ⟨Lh, hLh⟩ := exists_lipschitzWith_matrixBilinearForm_gradient hK hη hηc v
  have hhc : HasCompactSupport fun y ↦ matrixBilinearForm (a y) v (∇ η y) :=
    hηc.mono' ((subset_tsupport _).trans (tsupport_matrixBilinearForm_gradient_subset η v))
  obtain ⟨Ch, hCh⟩ := hLh.continuous.bounded_above_of_compact_support hhc
  obtain ⟨Lφ, hLφ⟩ := φ.contDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hsupp : Function.support (fun y ↦ φ y * matrixBilinearForm (a y) v (∇ η y)) ⊆
      tsupport η ∩ tsupport (φ : Euclid3 → ℝ) := fun x hx ↦
    ⟨tsupport_matrixBilinearForm_gradient_subset (a := a) η v
      (subset_tsupport _ fun h0 ↦ hx (by simp only [h0, mul_zero])),
      subset_tsupport _ fun h0 ↦ hx (by simp only [h0, zero_mul])⟩
  refine ⟨_, holderWith_one.1 ((ContinuousLinearMap.mul ℝ ℝ).holderWith_comp₂
      (holderWith_one.2 hLφ) (holderWith_one.2 hLh) (Mf := Cφ.toNNReal) (Mg := Ch.toNNReal)
      (fun x ↦ (hCφ x).trans (Real.le_coe_toNNReal _))
      (fun x ↦ (hCh x).trans (Real.le_coe_toNNReal _))), hηc.mono' (hsupp.trans inter_subset_left),
    (closure_minimal hsupp ((isClosed_tsupport η).inter (isClosed_tsupport _))).trans
      fun x hx ↦ hts ⟨hx.1, φ.tsupport_subset hx.2⟩⟩

private lemma setIntegral_value_mul_cutoff_eq_neg
    {Q H : Opens Euclid3} {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K fun x ↦ matrixBilinearForm (a x)) (u : W1p volume Q 2)
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hts : tsupport η ∩ (H : Set Euclid3) ⊆ (Q : Set Euclid3)) (φ : 𝓓(H, ℝ)) :
    ∫ x in (Q : Set Euclid3), W1p.value u x *
        (matrixBilinearForm (a x) (∇ (φ : Euclid3 → ℝ) x) (∇ η x) +
          (φ : Euclid3 → ℝ) x * divMatrixGradient a η x) =
      -∫ x in (Q : Set Euclid3),
        (φ : Euclid3 → ℝ) x * matrixBilinearForm (a x) (W1p.gradient u x) (∇ η x) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let h : Fin 3 → Euclid3 → ℝ := fun i y ↦ matrixBilinearForm (a y) (b i) (∇ η y)
  choose Lh hLh using fun i ↦ exists_lipschitzWith_matrixBilinearForm_gradient hK hη hηc (b i)
  choose L hLg hgc hgs using fun i ↦
    exists_lipschitzWith_mul_matrixBilinearForm_gradient hK hη hηc hts φ (b i)
  let g : Fin 3 → Euclid3 → ℝ := fun i y ↦ (φ : Euclid3 → ℝ) y * h i y
  have key : ∀ i, ∫ x in (Q : Set Euclid3), lineDeriv ℝ (g i) x (b i) * W1p.value u x =
      -∫ x in (Q : Set Euclid3), g i x * ⟪W1p.gradient u x, b i⟫_ℝ := fun i ↦
    W1p.setIntegral_lineDeriv_mul_value_eq_neg (by norm_num) u (hLg i) (hgc i) (hgs i) (b i)
  have hderiv : ∀ᵐ x ∂volume, ∀ i, lineDeriv ℝ (g i) x (b i) =
      ⟪∇ (φ : Euclid3 → ℝ) x, b i⟫_ℝ * h i x +
        (φ : Euclid3 → ℝ) x * lineDeriv ℝ (h i) x (b i) := by
    refine ae_all_iff.2 fun i ↦ (hLh i).ae_differentiableAt.mono fun x hhx ↦ ?_
    have hφx : DifferentiableAt ℝ (φ : Euclid3 → ℝ) x := (φ.contDiff.differentiable (by simp)) x
    have hmul : DifferentiableAt ℝ (fun y ↦ (φ : Euclid3 → ℝ) y * h i y) x := hφx.mul hhx
    rw [hmul.lineDeriv_eq_fderiv, hhx.lineDeriv_eq_fderiv, fderiv_fun_mul hφx hhx,
      inner_gradient_left]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hint1 := fun i ↦ W1p.integrable_lineDeriv_mul_value u (hLg i) (hgc i) (b i)
  have hint2 := fun i ↦ W1p.integrable_mul_inner_gradient u (hLg i).continuous (hgc i) (b i)
  calc ∫ x in (Q : Set Euclid3), W1p.value u x *
          (matrixBilinearForm (a x) (∇ (φ : Euclid3 → ℝ) x) (∇ η x) +
            (φ : Euclid3 → ℝ) x * divMatrixGradient a η x)
      = ∫ x in (Q : Set Euclid3), ∑ i, lineDeriv ℝ (g i) x (b i) * W1p.value u x := by
        refine integral_congr_ae ((ae_restrict_of_ae hderiv).mono fun x hx ↦ ?_)
        simp only [hx, divMatrixGradient_def]
        rw [← sum_inner_mul_matrixBilinearForm (A := a x)]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_add, add_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [h]; ring
    _ = ∑ i, ∫ x in (Q : Set Euclid3), lineDeriv ℝ (g i) x (b i) * W1p.value u x :=
        integral_finsetSum _ fun i _ ↦ hint1 i
    _ = ∑ i, -∫ x in (Q : Set Euclid3), g i x * ⟪W1p.gradient u x, b i⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ key i
    _ = -∫ x in (Q : Set Euclid3), ∑ i, g i x * ⟪W1p.gradient u x, b i⟫_ℝ := by
        rw [integral_finsetSum _ fun i _ ↦ hint2 i, Finset.sum_neg_distrib]
    _ = -∫ x in (Q : Set Euclid3),
          (φ : Euclid3 → ℝ) x * matrixBilinearForm (a x) (W1p.gradient u x) (∇ η x) := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← sum_inner_mul_matrixBilinearForm (A := a x), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [g, h]; ring

private lemma hasCompactSupport_of_cutoff {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    {η : Euclid3 → ℝ} (hηc : HasCompactSupport η) (W : Euclid3 → ℝ)
    (hW : ∀ x, η x = 0 → ∇ η x = 0 → divMatrixGradient a η x = 0 → W x = 0) :
    HasCompactSupport W :=
  hηc.mono' fun x hx ↦ by_contra fun hxη ↦ hx (hW x (image_eq_zero_of_notMem_tsupport hxη)
    (gradient_of_notMem_tsupport hxη) (divMatrixGradient_eq_zero_of_notMem_tsupport hxη))

private lemma integrable_of_norm_le_mul_memLp {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F W g : X → ℝ} (hF : MemLp F 2 ν) (hW : MemLp W 2 ν) (hg : AEStronglyMeasurable g ν)
    (hle : ∀ x, ‖g x‖ ≤ W x * F x) : Integrable g ν :=
  (hW.integrable_mul hF).mono' hg (Eventually.of_forall hle)

private lemma setIntegral_stokes_cutoff_test {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {Q H : Opens Euclid3} (hQH : Q ≤ H)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (Q : Set Euclid3))}
    {h : W1p volume Q 2} {u : Fin 3 → W1p volume Q 2}
    {p : Lp ℝ 2 (volume.restrict (Q : Set Euclid3))}
    (hs : IsWeakFlattenedStokesOn hψ Q f h u p)
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hts : tsupport η ∩ (H : Set Euclid3) ⊆ (Q : Set Euclid3))
    {N : ℝ} (hN : 0 ≤ N) (hηN : ∀ x, |η x| ≤ N) (hgN : ∀ x, ‖∇ η x‖ ≤ N)
    (j : Fin 3) (φ : 𝓓(H, ℝ)) :
    (∫ x in (Q : Set Euclid3),
        matrixBilinearForm (flatPrincipal ψ x)
          (η x • ∇ (φ : Euclid3 → ℝ) x + (φ : Euclid3 → ℝ) x • ∇ η x) (W1p.gradient (u j) x)) -
      (∫ x in (Q : Set Euclid3),
        (η x * (p : Euclid3 → ℝ) x) * flatCutoffDeriv ψ (φ : Euclid3 → ℝ) j x) =
      (∫ x in (Q : Set Euclid3), η x * (f j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x) +
      ∫ x in (Q : Set Euclid3),
        flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x := by
  have hQsub : (Q : Set Euclid3) ⊆ H := SetLike.coe_subset_coe.mpr hQH
  have hη' := hη.continuous
  have hφ' := φ.continuous
  have hcs := hasCompactSupport_of_cutoff (a := flatPrincipal ψ) hηc
  let φQ := W1p.restrictL hQH (W1p.ofTestFunctionₗ volume H 2 φ)
  have hφv : ∀ᵐ x ∂volume.restrict (Q : Set Euclid3),
      W1p.value φQ x = (φ : Euclid3 → ℝ) x := by
    filter_upwards [W1p.value_restrictL_ae hQH (W1p.ofTestFunctionₗ volume H 2 φ),
      ae_restrict_of_ae_restrict_of_subset hQsub (testFunctionLp_apply_ae (mu := volume) 2 φ)]
      with x h1 h2
    rw [h1, W1p.value_ofTestFunctionₗ, h2]
  have hφg : ∀ᵐ x ∂volume.restrict (Q : Set Euclid3),
      W1p.gradient φQ x = ∇ (φ : Euclid3 → ℝ) x := by
    filter_upwards [W1p.gradient_restrictL_ae hQH (W1p.ofTestFunctionₗ volume H 2 φ),
      ae_restrict_of_ae_restrict_of_subset hQsub
        (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)] with x h1 h2
    rw [h1, W1p.gradient_ofTestFunctionₗ, h2]
  let v := W1p.contDiffSMul η hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) φQ
  have hv_mem : v ∈ w1p0Submodule volume Q 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num)
      (φ.hasCompactSupport.inter_right (isClosed_tsupport η))
      (fun x hx ↦ hts ⟨hx.2, φ.tsupport_subset hx.1⟩) ?_
    filter_upwards [W1p.value_contDiffSMul_ae hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) φQ,
      hφv] with x h1 h2 hxK
    rw [h1, h2, smul_eq_mul]
    by_cases hxφ : x ∈ tsupport (φ : Euclid3 → ℝ)
    · rw [image_eq_zero_of_notMem_tsupport fun hxη ↦ hxK ⟨hxφ, hxη⟩, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hxφ, mul_zero]
  have hv_eq := ((isWeakFlattenedStokesOn_iff hψ).1 hs).2 j ⟨v, hv_mem⟩
  rw [energyFormH1_zero_zero_eq_setIntegral, inner_lp_eq_setIntegral_real,
    inner_lp_eq_setIntegral_real] at hv_eq
  have hE1_lhs : ∫ x in (Q : Set Euclid3),
        matrixBilinearForm (flatPrincipal ψ x) (W1p.gradient v x) (W1p.gradient (u j) x) =
      ∫ x in (Q : Set Euclid3),
        matrixBilinearForm (flatPrincipal ψ x)
          (η x • ∇ (φ : Euclid3 → ℝ) x + (φ : Euclid3 → ℝ) x • ∇ η x) (W1p.gradient (u j) x) := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_contDiffSMul_ae hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) φQ,
      hφv, hφg] with x h1 h2 h3
    rw [h1, h2, h3]
  have hE1_f : ∫ x in (Q : Set Euclid3), (f j : Euclid3 → ℝ) x * W1p.value v x =
      ∫ x in (Q : Set Euclid3), η x * (f j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_contDiffSMul_ae hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) φQ,
      hφv] with x h1 h2
    rw [h1, h2, smul_eq_mul]; ring
  have hE1_p : ∫ x in (Q : Set Euclid3),
        (p : Euclid3 → ℝ) x * (flatDerivL hψ Q j v : Euclid3 → ℝ) x =
      ∫ x in (Q : Set Euclid3),
        ((η x * (p : Euclid3 → ℝ) x) * flatCutoffDeriv ψ (φ : Euclid3 → ℝ) j x +
          flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x) := by
    refine integral_congr_ae ?_
    filter_upwards [flatDerivL_apply_ae hψ j v,
      W1p.gradient_contDiffSMul_ae hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) φQ,
      hφv, hφg] with x hB h1 h2 h3
    rw [hB, h1, h2, h3, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    dsimp only [flatCutoffDeriv]; ring
  have hP1 : Integrable (fun x ↦ (η x * (p : Euclid3 → ℝ) x) *
      flatCutoffDeriv ψ (φ : Euclid3 → ℝ) j x) (volume.restrict (Q : Set Euclid3)) := by
    have hfc : Continuous (flatCutoffDeriv ψ (φ : Euclid3 → ℝ) j) :=
      continuous_flatCutoffDeriv hψ φ.contDiff j
    exact integrable_of_norm_le_mul_memLp (Lp.memLp p).norm
      ((Continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
        (f := fun x ↦ ‖η x * flatCutoffDeriv ψ (φ : Euclid3 → ℝ) j x‖) (by fun_prop)
        (hcs _ fun x h1 _ _ ↦ by simp [h1])).restrict _)
      (((hη'.aestronglyMeasurable).mul (Lp.aestronglyMeasurable p)).mul hfc.aestronglyMeasurable)
      (fun x ↦ by simp only [norm_mul]; exact le_of_eq (by ring))
  have hP2 : Integrable (fun x ↦ flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x *
      (φ : Euclid3 → ℝ) x) (volume.restrict (Q : Set Euclid3)) := by
    have hfc : Continuous (flatCutoffDeriv ψ η j) := continuous_flatCutoffDeriv hψ hη j
    exact integrable_of_norm_le_mul_memLp (Lp.memLp p).norm
      ((Continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
        (f := fun x ↦ ‖flatCutoffDeriv ψ η j x * (φ : Euclid3 → ℝ) x‖) (by fun_prop)
        (hcs _ fun x _ h2 _ ↦ by simp [flatCutoffDeriv, h2])).restrict _)
      ((hfc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable p)).mul hφ'.aestronglyMeasurable)
      (fun x ↦ by simp only [norm_mul]; exact le_of_eq (by ring))
  have hv_eq' : (∫ x in (Q : Set Euclid3),
        matrixBilinearForm (flatPrincipal ψ x)
          (η x • ∇ (φ : Euclid3 → ℝ) x + (φ : Euclid3 → ℝ) x • ∇ η x) (W1p.gradient (u j) x)) -
      ((∫ x in (Q : Set Euclid3),
          (η x * (p : Euclid3 → ℝ) x) * flatCutoffDeriv ψ (φ : Euclid3 → ℝ) j x) +
        ∫ x in (Q : Set Euclid3),
          flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x) =
      ∫ x in (Q : Set Euclid3), η x * (f j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x := by
    calc _ = (∫ x in (Q : Set Euclid3),
            matrixBilinearForm (flatPrincipal ψ x) (W1p.gradient v x) (W1p.gradient (u j) x)) -
          ∫ x in (Q : Set Euclid3),
            (p : Euclid3 → ℝ) x * (flatDerivL hψ Q j v : Euclid3 → ℝ) x := by
            rw [hE1_lhs, hE1_p, integral_add hP1 hP2]
      _ = ∫ x in (Q : Set Euclid3), (f j : Euclid3 → ℝ) x * W1p.value v x := hv_eq
      _ = _ := hE1_f
  linarith only [hv_eq']

private lemma setIntegral_stokes_cutoff_eq {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {Q H : Opens Euclid3} (hQH : Q ≤ H)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (Q : Set Euclid3))}
    {h : W1p volume Q 2} {u : Fin 3 → W1p volume Q 2}
    {p : Lp ℝ 2 (volume.restrict (Q : Set Euclid3))}
    (hs : IsWeakFlattenedStokesOn hψ Q f h u p)
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hts : tsupport η ∩ (H : Set Euclid3) ⊆ (Q : Set Euclid3))
    {N : ℝ} (hN : 0 ≤ N) (hηN : ∀ x, |η x| ≤ N) (hgN : ∀ x, ‖∇ η x‖ ≤ N)
    (j : Fin 3) (φ : 𝓓(H, ℝ)) :
    (∫ x in (Q : Set Euclid3),
        matrixBilinearForm (flatPrincipal ψ x) (∇ (φ : Euclid3 → ℝ) x)
          (η x • W1p.gradient (u j) x + W1p.value (u j) x • ∇ η x)) -
      (∫ x in (Q : Set Euclid3),
        (η x * (p : Euclid3 → ℝ) x) * flatCutoffDeriv ψ (φ : Euclid3 → ℝ) j x) =
      ∫ x in (Q : Set Euclid3),
        (localizedForcing (flatPrincipal ψ) η (f j) (u j) x +
          flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x) * (φ : Euclid3 → ℝ) x := by
  have hBc := (hψ.lipschitzWith_matrixBilinearForm_flatPrincipal (by norm_num)).continuous
  have hE1 := setIntegral_stokes_cutoff_test hψ hQH hs hη hηc hts hN hηN hgN j φ
  have hE2 := setIntegral_value_mul_cutoff_eq_neg
    (hψ.lipschitzWith_matrixBilinearForm_flatPrincipal (by norm_num)) (u j) hη hηc hts φ
  have hη' := hη.continuous
  have hφ' := φ.continuous
  have hgη := ContDiff.continuous_gradient hη (by simp)
  have hgφ := ContDiff.continuous_gradient φ.contDiff (by simp)
  have hBn : Continuous fun x ↦ ‖matrixBilinearForm (flatPrincipal ψ x)‖ :=
    Continuous.norm (E := Euclid3 →L[ℝ] Euclid3 →L[ℝ] ℝ) hBc
  have hcs := hasCompactSupport_of_cutoff (a := flatPrincipal ψ) hηc
  have hgu_m := Lp.aestronglyMeasurable (W1p.gradient (u j))
  have hu_m := Lp.aestronglyMeasurable (W1p.value (u j))
  have hT1 : Integrable (fun x ↦ matrixBilinearForm (flatPrincipal ψ x)
      (η x • ∇ (φ : Euclid3 → ℝ) x + (φ : Euclid3 → ℝ) x • ∇ η x)
      (W1p.gradient (u j) x)) (volume.restrict (Q : Set Euclid3)) :=
    integrable_of_norm_le_mul_memLp (Lp.memLp (W1p.gradient (u j))).norm
      ((Continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
        (f := fun x ↦ ‖matrixBilinearForm (flatPrincipal ψ x)‖ *
          ‖η x • ∇ (φ : Euclid3 → ℝ) x + (φ : Euclid3 → ℝ) x • ∇ η x‖)
        (by fun_prop) (hcs _ fun x h1 h2 _ ↦ by simp [h1, h2])).restrict _)
      (aestronglyMeasurable_matrixBilinearForm_apply hBc.aestronglyMeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)) hgu_m)
      (fun x ↦ (matrixBilinearForm (flatPrincipal ψ x)).le_opNorm₂ _ _)
  have hW : MemLp (fun x ↦ ‖(φ : Euclid3 → ℝ) x‖ *
      (‖matrixBilinearForm (flatPrincipal ψ x)‖ * ‖∇ η x‖)) 2 (volume.restrict (Q : Set Euclid3)) :=
    (Continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) (by fun_prop)
      (hcs _ fun x _ h2 _ ↦ by simp [h2])).restrict _
  have hT2 : Integrable (fun x ↦ (φ : Euclid3 → ℝ) x *
      matrixBilinearForm (flatPrincipal ψ x) (∇ η x) (W1p.gradient (u j) x))
      (volume.restrict (Q : Set Euclid3)) :=
    integrable_of_norm_le_mul_memLp (Lp.memLp (W1p.gradient (u j))).norm hW
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (aestronglyMeasurable_matrixBilinearForm_apply hBc.aestronglyMeasurable
          (Continuous.aestronglyMeasurable (by fun_prop)) hgu_m))
      (fun x ↦ by
        rw [norm_mul, mul_assoc]; gcongr
        exact (matrixBilinearForm (flatPrincipal ψ x)).le_opNorm₂ _ _)
  have hQint : Integrable (fun x ↦ (φ : Euclid3 → ℝ) x *
      matrixBilinearForm (flatPrincipal ψ x) (W1p.gradient (u j) x) (∇ η x))
      (volume.restrict (Q : Set Euclid3)) :=
    integrable_of_norm_le_mul_memLp (Lp.memLp (W1p.gradient (u j))).norm hW
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (aestronglyMeasurable_matrixBilinearForm_apply hBc.aestronglyMeasurable hgu_m
          (Continuous.aestronglyMeasurable (by fun_prop))))
      (fun x ↦ by
        rw [norm_mul, mul_assoc]; gcongr
        exact ((matrixBilinearForm (flatPrincipal ψ x)).le_opNorm₂ _ _).trans_eq (by ring))
  obtain ⟨Cdiv, hCdiv⟩ := exists_norm_divMatrixGradient_le
    (hψ.lipschitzWith_matrixBilinearForm_flatPrincipal (by norm_num)) hη hηc
  obtain ⟨Cφ, hCφ⟩ := hφ'.bounded_above_of_compact_support φ.hasCompactSupport
  have hφD : MemLp (fun x ↦ (φ : Euclid3 → ℝ) x * divMatrixGradient (flatPrincipal ψ) η x) 2
      (volume.restrict (Q : Set Euclid3)) :=
    ((hcs _ fun x _ _ h3 ↦ by simp [h3]).memLp_of_bound
      (hφ'.measurable.mul (measurable_divMatrixGradient hBc hη)).aestronglyMeasurable (Cφ * Cdiv)
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hCφ x) (hCdiv x) (norm_nonneg _)
          ((norm_nonneg _).trans (hCφ x)))).restrict _
  have hT4 : Integrable (fun x ↦ W1p.value (u j) x *
      ((φ : Euclid3 → ℝ) x * divMatrixGradient (flatPrincipal ψ) η x))
      (volume.restrict (Q : Set Euclid3)) :=
    (Lp.memLp (W1p.value (u j))).integrable_mul hφD
  have hT3 : Integrable (fun x ↦ W1p.value (u j) x *
      (matrixBilinearForm (flatPrincipal ψ x) (∇ (φ : Euclid3 → ℝ) x) (∇ η x) +
        (φ : Euclid3 → ℝ) x * divMatrixGradient (flatPrincipal ψ) η x))
      (volume.restrict (Q : Set Euclid3)) := by
    have hT3' : Integrable (fun x ↦ W1p.value (u j) x *
        matrixBilinearForm (flatPrincipal ψ x) (∇ (φ : Euclid3 → ℝ) x) (∇ η x))
        (volume.restrict (Q : Set Euclid3)) :=
      integrable_of_norm_le_mul_memLp (Lp.memLp (W1p.value (u j))).norm
        ((Continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
          (f := fun x ↦ ‖matrixBilinearForm (flatPrincipal ψ x) (∇ (φ : Euclid3 → ℝ) x) (∇ η x)‖)
          (by fun_prop) (hcs _ fun x _ h2 _ ↦ by simp [h2])).restrict _)
        (hu_m.mul (Continuous.aestronglyMeasurable (by fun_prop)))
        (fun x ↦ by rw [norm_mul, mul_comm])
    exact (hT3'.add hT4).congr (.of_forall fun x ↦ by simp only [Pi.add_apply, mul_add])
  have hP : Integrable (fun x ↦ η x * (f j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x)
      (volume.restrict (Q : Set Euclid3)) :=
    integrable_of_norm_le_mul_memLp (Lp.memLp (f j)).norm
      ((Continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
        (f := fun x ↦ ‖η x * (φ : Euclid3 → ℝ) x‖) (by fun_prop)
        (hcs _ fun x h1 _ _ ↦ by simp [h1])).restrict _)
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable (f j))).mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
      (fun x ↦ by simp only [norm_mul]; exact le_of_eq (by ring))
  have hP2 : Integrable (fun x ↦ flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x *
      (φ : Euclid3 → ℝ) x) (volume.restrict (Q : Set Euclid3)) := by
    have hfc : Continuous (flatCutoffDeriv ψ η j) := continuous_flatCutoffDeriv hψ hη j
    exact integrable_of_norm_le_mul_memLp (Lp.memLp p).norm
      ((Continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
        (f := fun x ↦ ‖flatCutoffDeriv ψ η j x * (φ : Euclid3 → ℝ) x‖) (by fun_prop)
        (hcs _ fun x _ h2 _ ↦ by simp [flatCutoffDeriv, h2])).restrict _)
      ((hfc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable p)).mul hφ'.aestronglyMeasurable)
      (fun x ↦ by simp only [norm_mul]; exact le_of_eq (by ring))
  have hsplit : ∫ x in (Q : Set Euclid3),
        matrixBilinearForm (flatPrincipal ψ x) (∇ (φ : Euclid3 → ℝ) x)
          (η x • W1p.gradient (u j) x + W1p.value (u j) x • ∇ η x) =
      (∫ x in (Q : Set Euclid3),
        matrixBilinearForm (flatPrincipal ψ x)
          (η x • ∇ (φ : Euclid3 → ℝ) x + (φ : Euclid3 → ℝ) x • ∇ η x) (W1p.gradient (u j) x)) -
      (∫ x in (Q : Set Euclid3), (φ : Euclid3 → ℝ) x *
        matrixBilinearForm (flatPrincipal ψ x) (∇ η x) (W1p.gradient (u j) x)) +
      (∫ x in (Q : Set Euclid3), W1p.value (u j) x *
        (matrixBilinearForm (flatPrincipal ψ x) (∇ (φ : Euclid3 → ℝ) x) (∇ η x) +
          (φ : Euclid3 → ℝ) x * divMatrixGradient (flatPrincipal ψ) η x)) -
      ∫ x in (Q : Set Euclid3), W1p.value (u j) x *
        ((φ : Euclid3 → ℝ) x * divMatrixGradient (flatPrincipal ψ) η x) := by
    have h12 : Integrable (fun x ↦
        matrixBilinearForm (flatPrincipal ψ x)
          (η x • ∇ (φ : Euclid3 → ℝ) x + (φ : Euclid3 → ℝ) x • ∇ η x) (W1p.gradient (u j) x) -
        (φ : Euclid3 → ℝ) x *
          matrixBilinearForm (flatPrincipal ψ x) (∇ η x) (W1p.gradient (u j) x))
        (volume.restrict (Q : Set Euclid3)) := hT1.sub hT2
    have h123 : Integrable (fun x ↦
        (matrixBilinearForm (flatPrincipal ψ x)
          (η x • ∇ (φ : Euclid3 → ℝ) x + (φ : Euclid3 → ℝ) x • ∇ η x) (W1p.gradient (u j) x) -
        (φ : Euclid3 → ℝ) x *
          matrixBilinearForm (flatPrincipal ψ x) (∇ η x) (W1p.gradient (u j) x)) +
        W1p.value (u j) x *
          (matrixBilinearForm (flatPrincipal ψ x) (∇ (φ : Euclid3 → ℝ) x) (∇ η x) +
            (φ : Euclid3 → ℝ) x * divMatrixGradient (flatPrincipal ψ) η x))
        (volume.restrict (Q : Set Euclid3)) := h12.add hT3
    rw [← integral_sub hT1 hT2, ← integral_add h12 hT3, ← integral_sub h123 hT4]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have hrhs : ∫ x in (Q : Set Euclid3),
        (localizedForcing (flatPrincipal ψ) η (f j) (u j) x +
          flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x) * (φ : Euclid3 → ℝ) x =
      (∫ x in (Q : Set Euclid3), η x * (f j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x) -
      (∫ x in (Q : Set Euclid3), (φ : Euclid3 → ℝ) x *
        matrixBilinearForm (flatPrincipal ψ x) (W1p.gradient (u j) x) (∇ η x)) -
      (∫ x in (Q : Set Euclid3), (φ : Euclid3 → ℝ) x *
        matrixBilinearForm (flatPrincipal ψ x) (∇ η x) (W1p.gradient (u j) x)) -
      (∫ x in (Q : Set Euclid3), W1p.value (u j) x *
        ((φ : Euclid3 → ℝ) x * divMatrixGradient (flatPrincipal ψ) η x)) +
      ∫ x in (Q : Set Euclid3),
        flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x := by
    have hpq : Integrable (fun x ↦ η x * (f j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x -
        (φ : Euclid3 → ℝ) x *
          matrixBilinearForm (flatPrincipal ψ x) (W1p.gradient (u j) x) (∇ η x))
        (volume.restrict (Q : Set Euclid3)) := hP.sub hQint
    have hpq2 : Integrable (fun x ↦ (η x * (f j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x -
        (φ : Euclid3 → ℝ) x *
          matrixBilinearForm (flatPrincipal ψ x) (W1p.gradient (u j) x) (∇ η x)) -
        (φ : Euclid3 → ℝ) x *
          matrixBilinearForm (flatPrincipal ψ x) (∇ η x) (W1p.gradient (u j) x))
        (volume.restrict (Q : Set Euclid3)) := hpq.sub hT2
    have hpq24 : Integrable (fun x ↦ ((η x * (f j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x -
        (φ : Euclid3 → ℝ) x *
          matrixBilinearForm (flatPrincipal ψ x) (W1p.gradient (u j) x) (∇ η x)) -
        (φ : Euclid3 → ℝ) x *
          matrixBilinearForm (flatPrincipal ψ x) (∇ η x) (W1p.gradient (u j) x)) -
        W1p.value (u j) x *
          ((φ : Euclid3 → ℝ) x * divMatrixGradient (flatPrincipal ψ) η x))
        (volume.restrict (Q : Set Euclid3)) := hpq2.sub hT4
    rw [← integral_sub hP hQint, ← integral_sub hpq hT2, ← integral_sub hpq2 hT4,
      ← integral_add hpq24 hP2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [localizedForcing_def]; ring
  linarith only [hsplit, hrhs, hE1, hE2]

end CutoffHelpers

/-! ### Section 2: General Cutoff Localization on `Q ≤ H` -/

section GeneralCutoff

private lemma norm_lp_le_mul_of_ae_le {G : Type*} [NormedAddCommGroup G]
    {μ : Measure Euclid3} {g : Lp ℝ 2 μ} {w : Lp G 2 μ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂μ, ‖(g : Euclid3 → ℝ) x‖ ≤ c * ‖(w : Euclid3 → G) x‖) :
    ‖g‖ ≤ c * ‖w‖ := by
  have h1 : ‖g‖ ≤ ‖c • (Lp.memLp w).norm.toLp (fun x ↦ ‖w x‖)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, Lp.coeFn_smul c ((Lp.memLp w).norm.toLp (fun x ↦ ‖w x‖)),
      (Lp.memLp w).norm.coeFn_toLp] with x hx hs hn
    rw [hs, Pi.smul_apply, smul_eq_mul, hn, Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _))]
    exact hx
  refine h1.trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
  exact Lp.aestronglyMeasurable w

private lemma norm_localizedForcing_add_pressure_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {Q : Opens Euclid3}
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {N Cdiv : ℝ} (hN : 0 ≤ N) (hηN : ∀ x, |η x| ≤ N) (hgN : ∀ x, ‖∇ η x‖ ≤ N)
    (hCdiv_nn : 0 ≤ Cdiv)
    (hCdiv : ∀ x, ‖divMatrixGradient (flatPrincipal ψ) η x‖ ≤ Cdiv)
    (j : Fin 3) (f : Lp ℝ 2 (volume.restrict (Q : Set Euclid3))) (u : W1p volume Q 2)
    (p : Lp ℝ 2 (volume.restrict (Q : Set Euclid3))) :
    let g := fun x ↦ localizedForcing (flatPrincipal ψ) η f u x +
      flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x
    ∃ (hg : MemLp g 2 (volume.restrict (Q : Set Euclid3))),
      ‖hg.toLp g‖ ≤ N * ‖f‖ + (2 * (1 + M) ^ 5 * N + Cdiv) * ‖u‖ + (1 + M) * N * ‖p‖ := by
  have hMpos : 0 < M := hψ.pos
  have hM := hψ.norm_matrixBilinearForm_flatPrincipal_le (by norm_num)
  have hK := hψ.lipschitzWith_matrixBilinearForm_flatPrincipal (by norm_num)
  have hloc : MemLp (localizedForcing (flatPrincipal ψ) η f u) 2
      (volume.restrict (Q : Set Euclid3)) := memLp_localizedForcing hK hη hηc f u
  have hpres : MemLp (fun x ↦ flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x) 2
      (volume.restrict (Q : Set Euclid3)) := by
    refine (Lp.memLp p).of_le_mul (c := (1 + M) * N)
      ((continuous_flatCutoffDeriv hψ hη j).aestronglyMeasurable.mul (Lp.aestronglyMeasurable p))
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_flatCutoffDeriv_le hψ hgN j x) (norm_nonneg _)
  have hg : MemLp (fun x ↦ localizedForcing (flatPrincipal ψ) η f u x +
      flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x) 2 (volume.restrict (Q : Set Euclid3)) :=
    hloc.add hpres
  refine ⟨hg, ?_⟩
  let g1 : Lp ℝ 2 (volume.restrict (Q : Set Euclid3)) :=
    mulBoundedLpL (Ω := Q) η hη.continuous hN (fun x _ ↦ hηN x) f
  have hB2_pt : ∀ x, ‖matrixBilinearForm (flatPrincipal ψ x) (W1p.gradient u x) (∇ η x)‖ ≤
      (1 + M) ^ 5 * N * ‖W1p.gradient u x‖ := fun x ↦
    ((matrixBilinearForm (flatPrincipal ψ x)).le_opNorm₂ _ _).trans (by
      have h1 := hM x; have h2 := hgN x; have hnn : 0 ≤ (1 + M) ^ 5 := by positivity
      calc ‖matrixBilinearForm (flatPrincipal ψ x)‖ * ‖W1p.gradient u x‖ * ‖∇ η x‖
          ≤ (1 + M) ^ 5 * ‖W1p.gradient u x‖ * N := by gcongr
        _ = (1 + M) ^ 5 * N * ‖W1p.gradient u x‖ := by ring)
  have hB3_pt : ∀ x, ‖matrixBilinearForm (flatPrincipal ψ x) (∇ η x) (W1p.gradient u x)‖ ≤
      (1 + M) ^ 5 * N * ‖W1p.gradient u x‖ := fun x ↦
    ((matrixBilinearForm (flatPrincipal ψ x)).le_opNorm₂ _ _).trans (by
      have h1 := hM x; have h2 := hgN x; have hnn : 0 ≤ (1 + M) ^ 5 := by positivity
      calc ‖matrixBilinearForm (flatPrincipal ψ x)‖ * ‖∇ η x‖ * ‖W1p.gradient u x‖
          ≤ (1 + M) ^ 5 * N * ‖W1p.gradient u x‖ := by gcongr)
  have hB4_pt : ∀ x, ‖W1p.value u x * divMatrixGradient (flatPrincipal ψ) η x‖ ≤
      Cdiv * ‖W1p.value u x‖ := fun x ↦ by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hCdiv x) (norm_nonneg _)
  let hm2 := (Lp.memLp (W1p.gradient u)).of_le_mul (c := (1 + M) ^ 5 * N)
    (aestronglyMeasurable_matrixBilinearForm_apply hK.continuous.aestronglyMeasurable
      (Lp.aestronglyMeasurable _)
      (ContDiff.continuous_gradient hη (by simp)).aestronglyMeasurable)
    (Eventually.of_forall hB2_pt)
  let hm3 := (Lp.memLp (W1p.gradient u)).of_le_mul (c := (1 + M) ^ 5 * N)
    (aestronglyMeasurable_matrixBilinearForm_apply hK.continuous.aestronglyMeasurable
      (ContDiff.continuous_gradient hη (by simp)).aestronglyMeasurable
      (Lp.aestronglyMeasurable _))
    (Eventually.of_forall hB3_pt)
  let hm4 := (Lp.memLp (W1p.value u)).of_le_mul
    (f := fun x ↦ W1p.value u x * divMatrixGradient (flatPrincipal ψ) η x) (c := Cdiv)
    ((Lp.aestronglyMeasurable (W1p.value u)).mul
      (measurable_divMatrixGradient hK.continuous hη).aestronglyMeasurable)
    (Eventually.of_forall hB4_pt)
  let g2 : Lp ℝ 2 (volume.restrict (Q : Set Euclid3)) := hm2.toLp _
  let g3 : Lp ℝ 2 (volume.restrict (Q : Set Euclid3)) := hm3.toLp _
  let g4 : Lp ℝ 2 (volume.restrict (Q : Set Euclid3)) := hm4.toLp _
  let g5 : Lp ℝ 2 (volume.restrict (Q : Set Euclid3)) :=
    mulBoundedLpL (Ω := Q) (flatCutoffDeriv ψ η j) (continuous_flatCutoffDeriv hψ hη j)
      (by positivity) (fun x _ ↦ abs_flatCutoffDeriv_le hψ hgN j x) p
  have heq : hg.toLp _ = g1 - g2 - g3 - g4 + g5 := by
    apply Lp.ext
    filter_upwards [hg.coeFn_toLp, Lp.coeFn_add (g1 - g2 - g3 - g4) g5,
      Lp.coeFn_sub (g1 - g2 - g3) g4, Lp.coeFn_sub (g1 - g2) g3, Lp.coeFn_sub g1 g2,
      mulBoundedLpL_apply_ae (Ω := Q) hη.continuous hN (fun x _ ↦ hηN x) f,
      hm2.coeFn_toLp, hm3.coeFn_toLp, hm4.coeFn_toLp,
      mulBoundedLpL_apply_ae (Ω := Q) (continuous_flatCutoffDeriv hψ hη j)
        (by positivity) (fun x _ ↦ abs_flatCutoffDeriv_le hψ hgN j x) p]
      with x h0 ha hs4 hs3 hs2 h1 h2 h3 h4 h5
    rw [h0, ha, Pi.add_apply, hs4, Pi.sub_apply, hs3, Pi.sub_apply, hs2, Pi.sub_apply,
      h1, h2, h3, h4, h5, localizedForcing_def]
  have hn1 : ‖g1‖ ≤ N * ‖f‖ := norm_mulBoundedLpL_apply_le _ _ _ _
  have hn2 : ‖g2‖ ≤ (1 + M) ^ 5 * N * ‖u‖ :=
    (norm_lp_le_mul_of_ae_le (by positivity)
      (hm2.coeFn_toLp.mono fun x hx ↦ by rw [hx]; exact hB2_pt x)).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (by positivity))
  have hn3 : ‖g3‖ ≤ (1 + M) ^ 5 * N * ‖u‖ :=
    (norm_lp_le_mul_of_ae_le (by positivity)
      (hm3.coeFn_toLp.mono fun x hx ↦ by rw [hx]; exact hB3_pt x)).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (by positivity))
  have hn4 : ‖g4‖ ≤ Cdiv * ‖u‖ :=
    (norm_lp_le_mul_of_ae_le hCdiv_nn
      (hm4.coeFn_toLp.mono fun x hx ↦ by rw [hx]; exact hB4_pt x)).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_value_le u) hCdiv_nn)
  have hn5 : ‖g5‖ ≤ (1 + M) * N * ‖p‖ := norm_mulBoundedLpL_apply_le _ _ _ _
  rw [heq]
  calc ‖g1 - g2 - g3 - g4 + g5‖
      ≤ ‖g1‖ + ‖g2‖ + ‖g3‖ + ‖g4‖ + ‖g5‖ := by
        have := norm_add_le (g1 - g2 - g3 - g4) g5
        have := norm_sub_le (g1 - g2 - g3) g4
        have := norm_sub_le (g1 - g2) g3
        have := norm_sub_le g1 g2
        linarith
    _ ≤ N * ‖f‖ + (2 * (1 + M) ^ 5 * N + Cdiv) * ‖u‖ + (1 + M) * N * ‖p‖ := by linarith

private lemma flatDerivL_sum_cutoff_eq {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {Q H : Opens Euclid3}
    {h : W1p volume Q 2} {u : Fin 3 → W1p volume Q 2}
    (hdivQ_eq : ∑ j : Fin 3, flatDerivL hψ Q j (u j) = W1p.value h)
    {η : Euclid3 → ℝ}
    {uH : Fin 3 → W1p volume H 2} {hH : W1p volume H 2}
    (huH_grad : ∀ j : Fin 3,
      W1p.gradient (uH j) =ᵐ[volume.restrict (H : Set Euclid3)]
        (Q : Set Euclid3).indicator
          (fun x ↦ η x • W1p.gradient (u j) x + W1p.value (u j) x • ∇ η x))
    (hhH_val : W1p.value hH =ᵐ[volume.restrict (H : Set Euclid3)]
      (Q : Set Euclid3).indicator (fun x ↦ η x * W1p.value h x +
        ∑ j : Fin 3, (⟪∇ η x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ -
          flatSlope3 ψ j x * ⟪∇ η x, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ) *
          W1p.value (u j) x)) :
    ∑ j : Fin 3, flatDerivL hψ H j (uH j) = W1p.value hH := by
  have hQmeas : MeasurableSet (Q : Set Euclid3) := Q.isOpen.measurableSet
  have hdivQ : ∀ᵐ x ∂volume.restrict (Q : Set Euclid3),
      (∑ j : Fin 3, (flatDerivL hψ Q j (u j) : Euclid3 → ℝ) x) = W1p.value h x := by
    have hsum_ae := Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ flatDerivL hψ Q j (u j))
    have hEq : ((∑ j : Fin 3, flatDerivL hψ Q j (u j) :
        Lp ℝ 2 (volume.restrict (Q : Set Euclid3))) : Euclid3 → ℝ)
        =ᵐ[volume.restrict (Q : Set Euclid3)] W1p.value h := by rw [hdivQ_eq]
    filter_upwards [hsum_ae, hEq] with x h1 h2
    rw [← h1, h2]
  have hdivQ_H := ae_restrict_of_ae (s := (H : Set Euclid3)) ((ae_restrict_iff' hQmeas).1 hdivQ)
  have hBQ_H : ∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (H : Set Euclid3), x ∈ (Q : Set Euclid3) →
      (flatDerivL hψ Q j (u j) : Euclid3 → ℝ) x =
        ⟪W1p.gradient (u j) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ -
        flatSlope3 ψ j x * ⟪W1p.gradient (u j) x, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ :=
    fun j ↦ ae_restrict_of_ae ((ae_restrict_iff' hQmeas).1 (flatDerivL_apply_ae hψ j (u j)))
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ flatDerivL hψ H j (uH j)),
    hhH_val, ae_all_iff.2 fun j ↦ flatDerivL_apply_ae hψ j (uH j),
    ae_all_iff.2 huH_grad, hdivQ_H, ae_all_iff.2 hBQ_H] with x hL hR hBH hguH hdivQx hBQx
  rw [hL, hR]
  by_cases hxQ : x ∈ (Q : Set Euclid3)
  · rw [indicator_of_mem hxQ, ← hdivQx hxQ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hBH j, hguH j, indicator_of_mem hxQ, hBQx j hxQ,
      inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left]
    ring
  · rw [indicator_of_notMem hxQ]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hBH j, hguH j, indicator_of_notMem hxQ]; simp

private lemma isWeakFlattenedStokesOn_cutoff {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {Q H : Opens Euclid3} (hQH : Q ≤ H)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (Q : Set Euclid3))}
    {h : W1p volume Q 2} {u : Fin 3 → W1p volume Q 2}
    {p : Lp ℝ 2 (volume.restrict (Q : Set Euclid3))}
    (hs : IsWeakFlattenedStokesOn hψ Q f h u p)
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hts : tsupport η ∩ (H : Set Euclid3) ⊆ (Q : Set Euclid3))
    {N : ℝ} (hN : 0 ≤ N) (hηN : ∀ x, |η x| ≤ N) (hgN : ∀ x, ‖∇ η x‖ ≤ N)
    {fH : Fin 3 → Lp ℝ 2 (volume.restrict (H : Set Euclid3))}
    {hH : W1p volume H 2} {uH : Fin 3 → W1p volume H 2}
    {pH : Lp ℝ 2 (volume.restrict (H : Set Euclid3))}
    (hdiv_H : ∑ j : Fin 3, flatDerivL hψ H j (uH j) = W1p.value hH)
    (huH_grad : ∀ j : Fin 3,
      W1p.gradient (uH j) =ᵐ[volume.restrict (H : Set Euclid3)]
        (Q : Set Euclid3).indicator
          (fun x ↦ η x • W1p.gradient (u j) x + W1p.value (u j) x • ∇ η x))
    (hpH_ae : (pH : Euclid3 → ℝ) =ᵐ[volume.restrict (H : Set Euclid3)]
      (Q : Set Euclid3).indicator (fun x ↦ η x * (p : Euclid3 → ℝ) x))
    (hfH_ae : ∀ j : Fin 3, (fH j : Euclid3 → ℝ) =ᵐ[volume.restrict (H : Set Euclid3)]
      (Q : Set Euclid3).indicator (fun x ↦ localizedForcing (flatPrincipal ψ) η (f j) (u j) x +
        flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x)) :
    IsWeakFlattenedStokesOn hψ H fH hH uH pH := by
  have hQsub : (Q : Set Euclid3) ⊆ H := SetLike.coe_subset_coe.mpr hQH
  have hQmeas : MeasurableSet (Q : Set Euclid3) := Q.isOpen.measurableSet
  have hHQ : ((H : Set Euclid3) ∩ (Q : Set Euclid3)) =ᵐ[volume] (Q : Set Euclid3) := by
    rw [inter_eq_right.2 hQsub]
  refine isWeakFlattenedStokesOn_of_testFunction hψ hdiv_H fun j φ ↦ ?_
  rw [energyFormH1_zero_zero_eq_setIntegral, inner_lp_eq_setIntegral_real,
    inner_lp_eq_setIntegral_real]
  have hE_eq : ∫ x in (H : Set Euclid3),
        matrixBilinearForm (flatPrincipal ψ x)
          (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x) (W1p.gradient (uH j) x) =
      ∫ x in (Q : Set Euclid3),
        matrixBilinearForm (flatPrincipal ψ x) (∇ (φ : Euclid3 → ℝ) x)
          (η x • W1p.gradient (u j) x + W1p.value (u j) x • ∇ η x) := by
    refine Eq.trans ?_ (setIntegral_congr_set hHQ)
    rw [← setIntegral_indicator hQmeas]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, huH_grad j] with x h1 h2
    rw [W1p.gradient_ofTestFunctionₗ, h1, h2]
    by_cases hxQ : x ∈ (Q : Set Euclid3)
    · rw [indicator_of_mem hxQ, indicator_of_mem hxQ]
    · rw [indicator_of_notMem hxQ, indicator_of_notMem hxQ, map_zero]
  have hP_eq : ∫ x in (H : Set Euclid3),
        (pH : Euclid3 → ℝ) x *
          (flatDerivL hψ H j (W1p.ofTestFunctionₗ volume H 2 φ) : Euclid3 → ℝ) x =
      ∫ x in (Q : Set Euclid3),
        (η x * (p : Euclid3 → ℝ) x) * flatCutoffDeriv ψ (φ : Euclid3 → ℝ) j x := by
    refine Eq.trans ?_ (setIntegral_congr_set hHQ)
    rw [← setIntegral_indicator hQmeas]
    refine integral_congr_ae ?_
    filter_upwards [hpH_ae, flatDerivL_apply_ae hψ j (W1p.ofTestFunctionₗ volume H 2 φ),
      gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2 h3
    rw [h1, h2, W1p.gradient_ofTestFunctionₗ, h3]
    by_cases hxQ : x ∈ (Q : Set Euclid3)
    · rw [indicator_of_mem hxQ, indicator_of_mem hxQ]; rfl
    · rw [indicator_of_notMem hxQ, indicator_of_notMem hxQ, zero_mul]
  have hF_eq : ∫ x in (H : Set Euclid3),
        (fH j : Euclid3 → ℝ) x * W1p.value (W1p.ofTestFunctionₗ volume H 2 φ) x =
      ∫ x in (Q : Set Euclid3),
        (localizedForcing (flatPrincipal ψ) η (f j) (u j) x +
          flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x) * (φ : Euclid3 → ℝ) x := by
    refine Eq.trans ?_ (setIntegral_congr_set hHQ)
    rw [← setIntegral_indicator hQmeas]
    refine integral_congr_ae ?_
    filter_upwards [hfH_ae j, testFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2
    rw [h1, W1p.value_ofTestFunctionₗ, h2]
    by_cases hxQ : x ∈ (Q : Set Euclid3)
    · rw [indicator_of_mem hxQ, indicator_of_mem hxQ]
    · rw [indicator_of_notMem hxQ, indicator_of_notMem hxQ, zero_mul]
  rw [hE_eq, hP_eq, hF_eq]
  exact setIntegral_stokes_cutoff_eq hψ hQH hs hη hηc hts hN hηN hgN j φ

private lemma flatCutoff_build_hH {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {Q H : Opens Euclid3} (hQH : Q ≤ H)
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hts' : (H : Set Euclid3) ∩ tsupport η ⊆ (Q : Set Euclid3))
    {N Nd : ℝ} (hN : 0 ≤ N) (hηN : ∀ x, |η x| ≤ N) (hgN : ∀ x, ‖∇ η x‖ ≤ N)
    (hNd : 0 ≤ Nd)
    (hdη_val : ∀ j : Fin 3, ∀ x, |⟪∇ η x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ| ≤ Nd)
    (hdη_grad : ∀ j : Fin 3, ∀ x,
      ‖∇ (fun y ↦ ⟪∇ η y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) x‖ ≤ Nd)
    (h : W1p volume Q 2) (u : Fin 3 → W1p volume Q 2) :
    ∃ hH : W1p volume H 2,
      (W1p.value hH =ᵐ[volume.restrict (H : Set Euclid3)]
        (Q : Set Euclid3).indicator (fun x ↦ η x * W1p.value h x +
          ∑ j : Fin 3, (⟪∇ η x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ -
            flatSlope3 ψ j x * ⟪∇ η x, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ) *
            W1p.value (u j) x)) ∧
      ‖hH‖ ≤ 2 * N * ‖h‖ + (2 * Nd * (1 + 2 * M)) * ∑ j : Fin 3, ‖u j‖ := by
  let dη : Fin 3 → Euclid3 → ℝ := fun j x ↦ ⟪∇ η x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ
  have hdη : ∀ j : Fin 3, ContDiff ℝ ∞ (dη j) := fun j ↦
    ContDiff.inner (𝕜 := ℝ) (hη.gradient_right (m := ∞) (by simp)) contDiff_const
  have hdη_ts_η : ∀ j : Fin 3, tsupport (dη j) ⊆ tsupport η := fun j ↦
    closure_minimal (fun x hx ↦ by_contra fun hxη ↦ hx (by
      show dη j x = 0; dsimp only [dη]; rw [gradient_of_notMem_tsupport hxη, inner_zero_left]))
      (isClosed_tsupport η)
  have hdη_ts : ∀ j : Fin 3, (H : Set Euclid3) ∩ tsupport (dη j) ⊆ (Q : Set Euclid3) :=
    fun j x hx ↦ hts' ⟨hx.1, hdη_ts_η j hx.2⟩
  let loc_h : W1p volume H 2 :=
    W1p.localizeL hQH η hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) hts' h
  let loc_du : Fin 3 → W1p volume H 2 := fun j ↦
    W1p.localizeL hQH (dη j) (hdη j) hNd (fun x _ ↦ hdη_val j x) (fun x _ ↦ hdη_grad j x)
      (hdη_ts j) (u j)
  let loc_d2u : Fin 3 → W1p volume H 2 := fun j ↦
    w1pC1SMul (flatSlope3 ψ j) ((contDiff_flatSlope3 hψ j).of_le (by norm_num))
      hψ.pos.le hψ.pos.le (fun x _ ↦ abs_flatSlope3_le hψ j x)
      (fun x _ ↦ norm_gradient_flatSlope3_le hψ j x)
      (W1p.localizeL hQH (dη 2) (hdη 2) hNd (fun x _ ↦ hdη_val 2 x) (fun x _ ↦ hdη_grad 2 x)
        (hdη_ts 2) (u j))
  let hH : W1p volume H 2 := loc_h + ∑ j : Fin 3, (loc_du j - loc_d2u j)
  have hval_eq : W1p.value hH =
      W1p.value loc_h + ∑ j : Fin 3, (W1p.value (loc_du j) - W1p.value (loc_d2u j)) := by
    rw [← W1p.valueL_apply, show hH = loc_h + ∑ j : Fin 3, (loc_du j - loc_d2u j) from rfl,
      map_add, map_sum, W1p.valueL_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sub, W1p.valueL_apply, W1p.valueL_apply]
  have hd2_ae : ∀ j : Fin 3, (W1p.value (loc_d2u j) : Euclid3 → ℝ)
      =ᵐ[volume.restrict (H : Set Euclid3)]
      (Q : Set Euclid3).indicator (fun x ↦ flatSlope3 ψ j x * (dη 2 x * W1p.value (u j) x)) :=
    fun j ↦ by
      filter_upwards [value_w1pC1SMul_ae (p := (2 : ℝ≥0∞))
          ((contDiff_flatSlope3 hψ j).of_le (by norm_num)) hψ.pos.le hψ.pos.le
          (fun x _ ↦ abs_flatSlope3_le hψ j x)
          (fun x _ ↦ norm_gradient_flatSlope3_le hψ j x) _,
        W1p.value_localizeL_ae hQH (hdη 2) hNd (fun x _ ↦ hdη_val 2 x) (fun x _ ↦ hdη_grad 2 x)
          (hdη_ts 2) (u j)] with x h1 h2
      rw [h1, h2, smul_eq_mul]
      by_cases hxQ : x ∈ (Q : Set Euclid3)
      · rw [indicator_of_mem hxQ, indicator_of_mem hxQ, smul_eq_mul]
      · rw [indicator_of_notMem hxQ, indicator_of_notMem hxQ, mul_zero]
  refine ⟨hH, ?_, ?_⟩
  · rw [hval_eq]
    filter_upwards [Lp.coeFn_add (W1p.value loc_h)
        (∑ j : Fin 3, (W1p.value (loc_du j) - W1p.value (loc_d2u j))),
      Lp.coeFn_fun_finsetSum Finset.univ
        (fun j : Fin 3 ↦ W1p.value (loc_du j) - W1p.value (loc_d2u j)),
      ae_all_iff.2 fun j ↦ Lp.coeFn_sub (W1p.value (loc_du j)) (W1p.value (loc_d2u j)),
      W1p.value_localizeL_ae hQH hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) hts' h,
      ae_all_iff.2 fun j ↦ W1p.value_localizeL_ae hQH (hdη j) hNd (fun x _ ↦ hdη_val j x)
        (fun x _ ↦ hdη_grad j x) (hdη_ts j) (u j),
      ae_all_iff.2 hd2_ae] with x hadd hsum hsub hlh hldu hld2u
    rw [hadd, Pi.add_apply, hsum, hlh]
    by_cases hxQ : x ∈ (Q : Set Euclid3)
    · rw [indicator_of_mem hxQ, indicator_of_mem hxQ, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsub j, Pi.sub_apply, hldu j, hld2u j, indicator_of_mem hxQ, indicator_of_mem hxQ,
        smul_eq_mul]
      dsimp only [dη]; ring
    · rw [indicator_of_notMem hxQ, indicator_of_notMem hxQ, zero_add]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hsub j, Pi.sub_apply, hldu j, hld2u j, indicator_of_notMem hxQ, indicator_of_notMem hxQ,
        sub_zero]
  · have h1 : ‖loc_h‖ ≤ 2 * N * ‖h‖ :=
      W1p.norm_localizeL_le hQH hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) hts' h
    have h2 : ‖∑ j : Fin 3, (loc_du j - loc_d2u j)‖ ≤
        (2 * Nd * (1 + 2 * M)) * ∑ j : Fin 3, ‖u j‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have ha : ‖loc_du j‖ ≤ 2 * Nd * ‖u j‖ :=
        W1p.norm_localizeL_le hQH (hdη j) hNd (fun x _ ↦ hdη_val j x)
          (fun x _ ↦ hdη_grad j x) (hdη_ts j) (u j)
      have hb1 : ‖W1p.localizeL hQH (dη 2) (hdη 2) hNd (fun x _ ↦ hdη_val 2 x)
          (fun x _ ↦ hdη_grad 2 x) (hdη_ts 2) (u j)‖ ≤ 2 * Nd * ‖u j‖ :=
        W1p.norm_localizeL_le hQH (hdη 2) hNd (fun x _ ↦ hdη_val 2 x)
          (fun x _ ↦ hdη_grad 2 x) (hdη_ts 2) (u j)
      have hMpos : 0 < M := hψ.pos
      have hb : ‖loc_d2u j‖ ≤ 2 * M * (2 * Nd * ‖u j‖) :=
        (norm_w1pC1SMul_le ((contDiff_flatSlope3 hψ j).of_le (by norm_num)) hψ.pos.le
          hψ.pos.le (fun x _ ↦ abs_flatSlope3_le hψ j x)
          (fun x _ ↦ norm_gradient_flatSlope3_le hψ j x) _).trans
          ((mul_le_mul_of_nonneg_left hb1 (by positivity)).trans_eq (by ring))
      calc ‖loc_du j - loc_d2u j‖ ≤ ‖loc_du j‖ + ‖loc_d2u j‖ := norm_sub_le _ _
        _ ≤ 2 * Nd * ‖u j‖ + 2 * M * (2 * Nd * ‖u j‖) := add_le_add ha hb
        _ = 2 * Nd * (1 + 2 * M) * ‖u j‖ := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma flatCutoff_norm_arith {M N Cdiv Nd sf sh su sp nf nh nu np : ℝ}
    (hM : 0 < M) (hN : 0 ≤ N) (hCdiv : 0 ≤ Cdiv) (hNd : 0 ≤ Nd)
    (hsf : 0 ≤ sf) (hsh : 0 ≤ sh) (hsu : 0 ≤ su) (hsp : 0 ≤ sp)
    (hf : nf ≤ N * sf + (2 * (1 + M) ^ 5 * N + Cdiv) * su + 3 * (1 + M) * N * sp)
    (hh : nh ≤ 2 * N * sh + (2 * Nd * (1 + 2 * M)) * su)
    (hu : nu ≤ 2 * N * su) (hp : np ≤ N * sp) :
    nf + nh + nu + np ≤
      (2 * N + (2 * (1 + M) ^ 5 * N + Cdiv) + 2 * Nd * (1 + 2 * M) +
        3 * (1 + M) * N + N) * (sf + sh + su + sp) := by
  let C : ℝ := 2 * N + (2 * (1 + M) ^ 5 * N + Cdiv) + 2 * Nd * (1 + 2 * M) +
    3 * (1 + M) * N + N
  have h1 : N ≤ C := by
    dsimp only [C]; linarith only [show 0 ≤ 2 * N + (2 * (1 + M) ^ 5 * N + Cdiv) +
      2 * Nd * (1 + 2 * M) + 3 * (1 + M) * N by positivity]
  have h2 : 2 * N ≤ C := by
    dsimp only [C]; linarith only [show 0 ≤ (2 * (1 + M) ^ 5 * N + Cdiv) +
      2 * Nd * (1 + 2 * M) + 3 * (1 + M) * N + N by positivity]
  have h3 : (2 * (1 + M) ^ 5 * N + Cdiv) + 2 * Nd * (1 + 2 * M) + 2 * N ≤ C := by
    dsimp only [C]; linarith only [show 0 ≤ 3 * (1 + M) * N + N by positivity]
  have h4 : 3 * (1 + M) * N + N ≤ C := by
    dsimp only [C]; linarith only [show 0 ≤ 2 * N + (2 * (1 + M) ^ 5 * N + Cdiv) +
      2 * Nd * (1 + 2 * M) by positivity]
  calc nf + nh + nu + np
      ≤ N * sf + 2 * N * sh +
          ((2 * (1 + M) ^ 5 * N + Cdiv) + 2 * Nd * (1 + 2 * M) + 2 * N) * su +
          (3 * (1 + M) * N + N) * sp := by linarith only [hf, hh, hu, hp]
    _ ≤ C * sf + C * sh + C * su + C * sp := by gcongr
    _ = C * (sf + sh + su + sp) := by ring

private lemma exists_flattened_stokes_cutoff_of_bounds {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {Q H : Opens Euclid3} (hQH : Q ≤ H)
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hts : tsupport η ∩ (H : Set Euclid3) ⊆ (Q : Set Euclid3))
    {N Cdiv Nd : ℝ} (hN : 0 ≤ N) (hηN : ∀ x, |η x| ≤ N) (hgN : ∀ x, ‖∇ η x‖ ≤ N)
    (hCdiv_nn : 0 ≤ Cdiv) (hCdiv : ∀ x, ‖divMatrixGradient (flatPrincipal ψ) η x‖ ≤ Cdiv)
    (hNd : 0 ≤ Nd)
    (hdη_val : ∀ j : Fin 3, ∀ x, |⟪∇ η x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ| ≤ Nd)
    (hdη_grad : ∀ j : Fin 3, ∀ x,
      ‖∇ (fun y ↦ ⟪∇ η y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) x‖ ≤ Nd)
    (f : Fin 3 → Lp ℝ 2 (volume.restrict (Q : Set Euclid3)))
    (h : W1p volume Q 2) (u : Fin 3 → W1p volume Q 2)
    (p : Lp ℝ 2 (volume.restrict (Q : Set Euclid3)))
    (hs : IsWeakFlattenedStokesOn hψ Q f h u p)
    (hmem : ∀ j : Fin 3, W1p.contDiffSMul η hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) (u j) ∈
      w1p0Submodule volume Q 2) :
    ∃ (fH : Fin 3 → Lp ℝ 2 (volume.restrict (H : Set Euclid3)))
      (hH : W1p volume H 2) (uH : Fin 3 → W1p0 volume H 2)
      (pH : Lp ℝ 2 (volume.restrict (H : Set Euclid3))),
      IsWeakFlattenedStokesOn hψ H fH hH (fun j ↦ (uH j : W1p volume H 2)) pH ∧
      (∀ j : Fin 3, W1p.value (uH j : W1p volume H 2) =ᵐ[volume.restrict (H : Set Euclid3)]
        (Q : Set Euclid3).indicator (fun x ↦ η x * W1p.value (u j) x)) ∧
      (∀ j : Fin 3, W1p.gradient (uH j : W1p volume H 2) =ᵐ[volume.restrict (H : Set Euclid3)]
        (Q : Set Euclid3).indicator
          (fun x ↦ η x • W1p.gradient (u j) x + W1p.value (u j) x • ∇ η x)) ∧
      ((pH : Euclid3 → ℝ) =ᵐ[volume.restrict (H : Set Euclid3)]
        (Q : Set Euclid3).indicator (fun x ↦ η x * (p : Euclid3 → ℝ) x)) ∧
      (∑ j : Fin 3, ‖fH j‖ + ‖hH‖ + ∑ j : Fin 3, ‖(uH j : W1p volume H 2)‖ + ‖pH‖ ≤
        (2 * N + (2 * (1 + M) ^ 5 * N + Cdiv) + 2 * Nd * (1 + 2 * M) +
          3 * (1 + M) * N + N) * (∑ j : Fin 3, ‖f j‖ + ‖h‖ + ∑ j : Fin 3, ‖u j‖ + ‖p‖)) := by
  have hQsub : (Q : Set Euclid3) ⊆ H := SetLike.coe_subset_coe.mpr hQH
  have hQmeas : MeasurableSet (Q : Set Euclid3) := Q.isOpen.measurableSet
  have hts' : (H : Set Euclid3) ∩ tsupport η ⊆ (Q : Set Euclid3) := by
    simpa only [inter_comm] using hts
  let uH : Fin 3 → W1p0 volume H 2 := fun j ↦
    W1p0.extendByZeroL hQH ⟨W1p.contDiffSMul η hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) (u j),
      hmem j⟩
  let pH : Lp ℝ 2 (volume.restrict (H : Set Euclid3)) :=
    extendByZeroLpₗᵢ ℝ volume hQmeas.nullMeasurableSet hQsub
      (mulBoundedLpL (Ω := Q) η hη.continuous hN (fun x _ ↦ hηN x) p)
  choose hg_mem hg_norm using fun j ↦
    norm_localizedForcing_add_pressure_le hψ hη hηc hN hηN hgN hCdiv_nn hCdiv j (f j) (u j) p
  let fH : Fin 3 → Lp ℝ 2 (volume.restrict (H : Set Euclid3)) := fun j ↦
    extendByZeroLpₗᵢ ℝ volume hQmeas.nullMeasurableSet hQsub ((hg_mem j).toLp _)
  have huH_val : ∀ j : Fin 3,
      W1p.value (uH j : W1p volume H 2) =ᵐ[volume.restrict (H : Set Euclid3)]
        (Q : Set Euclid3).indicator (fun x ↦ η x * W1p.value (u j) x) :=
    fun j ↦ W1p.value_extendByZeroL_contDiffSMul_ae hQH hη hN (fun x _ ↦ hηN x)
      (fun x _ ↦ hgN x) (u j) (hmem j)
  have huH_grad : ∀ j : Fin 3,
      W1p.gradient (uH j : W1p volume H 2) =ᵐ[volume.restrict (H : Set Euclid3)]
        (Q : Set Euclid3).indicator
          (fun x ↦ η x • W1p.gradient (u j) x + W1p.value (u j) x • ∇ η x) :=
    fun j ↦ W1p.gradient_extendByZeroL_contDiffSMul_ae hQH hη hN (fun x _ ↦ hηN x)
      (fun x _ ↦ hgN x) (u j) (hmem j)
  have hpH_ae : (pH : Euclid3 → ℝ) =ᵐ[volume.restrict (H : Set Euclid3)]
      (Q : Set Euclid3).indicator (fun x ↦ η x * (p : Euclid3 → ℝ) x) := by
    have hmul := (ae_restrict_iff' hQmeas).1
      (mulBoundedLpL_apply_ae (Ω := Q) hη.continuous hN (fun x _ ↦ hηN x) p)
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) hQmeas.nullMeasurableSet hQsub
        (mulBoundedLpL (Ω := Q) η hη.continuous hN (fun x _ ↦ hηN x) p),
      ae_restrict_of_ae hmul] with x h1 h2
    rw [h1]
    by_cases hxQ : x ∈ (Q : Set Euclid3)
    · rw [indicator_of_mem hxQ, indicator_of_mem hxQ, h2 hxQ]
    · rw [indicator_of_notMem hxQ, indicator_of_notMem hxQ]
  have hfH_ae : ∀ j : Fin 3, (fH j : Euclid3 → ℝ) =ᵐ[volume.restrict (H : Set Euclid3)]
      (Q : Set Euclid3).indicator (fun x ↦ localizedForcing (flatPrincipal ψ) η (f j) (u j) x +
        flatCutoffDeriv ψ η j x * (p : Euclid3 → ℝ) x) := fun j ↦ by
    have h3 := (ae_restrict_iff' hQmeas).1 (hg_mem j).coeFn_toLp
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) hQmeas.nullMeasurableSet hQsub
        ((hg_mem j).toLp _),
      ae_restrict_of_ae h3] with x h1 h2
    rw [h1]
    by_cases hxQ : x ∈ (Q : Set Euclid3)
    · rw [indicator_of_mem hxQ, indicator_of_mem hxQ, h2 hxQ]
    · rw [indicator_of_notMem hxQ, indicator_of_notMem hxQ]
  rcases flatCutoff_build_hH hψ hQH hη hts' hN hηN hgN hNd hdη_val hdη_grad h u with
    ⟨hH, hhH_val, hnorm_hH⟩
  have hdiv_H := flatDerivL_sum_cutoff_eq hψ ((isWeakFlattenedStokesOn_iff hψ).1 hs).1
    huH_grad hhH_val
  have hsH := isWeakFlattenedStokesOn_cutoff hψ hQH hs hη hηc hts hN hηN hgN hdiv_H
    huH_grad hpH_ae hfH_ae
  have hnorm_uH : ∑ j : Fin 3, ‖(uH j : W1p volume H 2)‖ ≤ 2 * N * ∑ j : Fin 3, ‖u j‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : ‖(uH j : W1p volume H 2)‖ =
        ‖W1p.contDiffSMul η hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) (u j)‖ :=
      W1p0.norm_extendByZeroL hQH _
    rw [h1]
    exact W1p.norm_contDiffSMul_le hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) (u j)
  have hnorm_pH : ‖pH‖ ≤ N * ‖p‖ := by
    have h1 : ‖pH‖ = ‖mulBoundedLpL (Ω := Q) η hη.continuous hN (fun x _ ↦ hηN x) p‖ :=
      LinearIsometry.norm_map _ _
    rw [h1]; exact norm_mulBoundedLpL_apply_le _ _ _ _
  have hnorm_fH : ∑ j : Fin 3, ‖fH j‖ ≤ N * (∑ j : Fin 3, ‖f j‖) +
      (2 * (1 + M) ^ 5 * N + Cdiv) * (∑ j : Fin 3, ‖u j‖) + 3 * (1 + M) * N * ‖p‖ := by
    have hsum : ∑ j : Fin 3, ‖fH j‖ ≤
        ∑ j : Fin 3, (N * ‖f j‖ + (2 * (1 + M) ^ 5 * N + Cdiv) * ‖u j‖ + (1 + M) * N * ‖p‖) :=
      Finset.sum_le_sum fun j _ ↦ by
        have h1 : ‖fH j‖ = ‖(hg_mem j).toLp _‖ := LinearIsometry.norm_map _ _
        rw [h1]; exact hg_norm j
    refine hsum.trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  exact ⟨fH, hH, uH, pH, hsH, huH_val, huH_grad, hpH_ae,
    flatCutoff_norm_arith hψ.pos hN hCdiv_nn hNd
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg h)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg p)
      hnorm_fH hnorm_hH hnorm_uH hnorm_pH⟩

private lemma exists_cutoff_deriv_bounds {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) :
    ∃ (Cdiv Nd : ℝ), 0 ≤ Cdiv ∧ 0 ≤ Nd ∧
      (∀ x, ‖divMatrixGradient (flatPrincipal ψ) η x‖ ≤ Cdiv) ∧
      (∀ j : Fin 3, ∀ x, |⟪∇ η x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ| ≤ Nd) ∧
      (∀ j : Fin 3, ∀ x,
        ‖∇ (fun y ↦ ⟪∇ η y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) x‖ ≤ Nd) := by
  obtain ⟨Cdiv0, hCdiv0⟩ := exists_norm_divMatrixGradient_le
    (hψ.lipschitzWith_matrixBilinearForm_flatPrincipal (by norm_num)) hη hηc
  let dη : Fin 3 → Euclid3 → ℝ := fun j x ↦ ⟪∇ η x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ
  have hdη : ∀ j : Fin 3, ContDiff ℝ ∞ (dη j) := fun j ↦
    ContDiff.inner (𝕜 := ℝ) (hη.gradient_right (m := ∞) (by simp)) contDiff_const
  have hdη_c : ∀ j : Fin 3, HasCompactSupport (dη j) := fun j ↦ hηc.of_isClosed_subset
    (isClosed_tsupport (dη j)) (closure_minimal (fun x hx ↦ by_contra fun hxη ↦ hx (by
      show dη j x = 0; dsimp only [dη]; rw [gradient_of_notMem_tsupport hxη, inner_zero_left]))
      (isClosed_tsupport η))
  choose Nd0 hNd0_nn hNd0_val hNd0_grad using fun j ↦
    ((hdη j).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hdη_c j)
  let Nd : ℝ := max (Nd0 0) (max (Nd0 1) (Nd0 2))
  have hNd_le : ∀ j : Fin 3, Nd0 j ≤ Nd := fun j ↦ by
    fin_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨max 0 Cdiv0, Nd, le_max_left _ _, (hNd0_nn 0).trans (le_max_left _ _),
    fun x ↦ (hCdiv0 x).trans (le_max_right _ _),
    fun j x ↦ (hNd0_val j x).trans (hNd_le j),
    fun j x ↦ (hNd0_grad j x).trans (hNd_le j)⟩

/-- **General cutoff localization for flattened Stokes**: multiplying a weak flattened Stokes
solution `(u, p)` on `Q ≤ H` by a smooth compactly supported cutoff `η` (`tsupport η ∩ H ⊆ Q`)
with `η u_j ∈ H¹₀(Q)` and extending by zero yields a weak flattened Stokes solution `(uH, pH)` on
`H` with `uH j ∈ H¹₀(H)` and explicit linear norm control in `(f, h, u, p)`. -/
theorem exists_flattened_stokes_cutoff {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {Q H : Opens Euclid3} (hQH : Q ≤ H)
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hts : tsupport η ∩ (H : Set Euclid3) ⊆ (Q : Set Euclid3))
    {N : ℝ} (hN : 0 ≤ N) (hηN : ∀ x, |η x| ≤ N) (hgN : ∀ x, ‖∇ η x‖ ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Fin 3 → Lp ℝ 2 (volume.restrict (Q : Set Euclid3)))
        (h : W1p volume Q 2) (u : Fin 3 → W1p volume Q 2)
        (p : Lp ℝ 2 (volume.restrict (Q : Set Euclid3))),
        IsWeakFlattenedStokesOn hψ Q f h u p →
        (∀ j : Fin 3, W1p.contDiffSMul η hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) (u j) ∈
          w1p0Submodule volume Q 2) →
        ∃ (fH : Fin 3 → Lp ℝ 2 (volume.restrict (H : Set Euclid3)))
          (hH : W1p volume H 2) (uH : Fin 3 → W1p0 volume H 2)
          (pH : Lp ℝ 2 (volume.restrict (H : Set Euclid3))),
          IsWeakFlattenedStokesOn hψ H fH hH (fun j ↦ (uH j : W1p volume H 2)) pH ∧
          (∀ j : Fin 3, W1p.value (uH j : W1p volume H 2) =ᵐ[volume.restrict (H : Set Euclid3)]
            (Q : Set Euclid3).indicator (fun x ↦ η x * W1p.value (u j) x)) ∧
          (∀ j : Fin 3, W1p.gradient (uH j : W1p volume H 2) =ᵐ[volume.restrict (H : Set Euclid3)]
            (Q : Set Euclid3).indicator
              (fun x ↦ η x • W1p.gradient (u j) x + W1p.value (u j) x • ∇ η x)) ∧
          ((pH : Euclid3 → ℝ) =ᵐ[volume.restrict (H : Set Euclid3)]
            (Q : Set Euclid3).indicator (fun x ↦ η x * (p : Euclid3 → ℝ) x)) ∧
          (∑ j : Fin 3, ‖fH j‖ + ‖hH‖ + ∑ j : Fin 3, ‖(uH j : W1p volume H 2)‖ + ‖pH‖ ≤
            C * (∑ j : Fin 3, ‖f j‖ + ‖h‖ + ∑ j : Fin 3, ‖u j‖ + ‖p‖)) := by
  have hMpos : 0 < M := hψ.pos
  rcases exists_cutoff_deriv_bounds hψ hη hηc with
    ⟨Cdiv, Nd, hCdiv_nn, hNd, hCdiv, hdη_val, hdη_grad⟩
  exact ⟨2 * N + (2 * (1 + M) ^ 5 * N + Cdiv) + 2 * Nd * (1 + 2 * M) + 3 * (1 + M) * N + N,
    by positivity, fun f h u p hs hmem ↦
      exists_flattened_stokes_cutoff_of_bounds hψ hQH hη hηc hts hN hηN hgN hCdiv_nn hCdiv hNd
        hdη_val hdη_grad f h u p hs hmem⟩

end GeneralCutoff

/-! ### Section 3: Half-Space Localization from a Flat Box with Pressure-Free Bounds -/

section HalfSpaceCutoff

private lemma flatBox_quarter_subset_closedBall {r₀ : ℝ} (hr₀ : 0 < r₀) :
    flatBox (r₀ / 4) ⊆ closedBall (0 : Euclid3) (r₀ / 2) := by
  intro y hy
  rw [mem_closedBall_zero_iff]
  have ht : ‖tangentialCoord y‖ < r₀ / 4 := hy.1
  have hy2 : 0 < y 2 := hy.2.1
  have hy2u : y 2 < r₀ / 4 := hy.2.2
  have hsq : ‖y‖ ^ 2 = ‖tangentialCoord y‖ ^ 2 + (y 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [tangentialCoord_apply]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [norm_nonneg (tangentialCoord y),
    sq_lt_sq' (by linarith [norm_nonneg (tangentialCoord y)]) ht,
    sq_lt_sq' (by linarith) hy2u]

private lemma ball_three_quarters_inter_upperHalfSpace3_subset_flatBox {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ball (0 : Euclid3) (3 * r₀ / 4) ∩ (upperHalfSpace3 : Set Euclid3) ⊆ flatBox r₀ := by
  intro y ⟨hball, hpos⟩
  rw [mem_ball_zero_iff] at hball
  rw [SetLike.mem_coe, mem_upperHalfSpace3] at hpos
  refine ⟨?_, hpos, ?_⟩
  · calc ‖tangentialCoord y‖ = ‖tangentialCoordCLM y‖ := by rw [tangentialCoordCLM_apply]
      _ ≤ ‖tangentialCoordCLM‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right norm_tangentialCoordCLM_le (norm_nonneg _)
      _ < r₀ := by linarith
  · have hy2 : |y 2| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (2 : Fin 3)
    linarith [(le_abs_self (y 2)).trans hy2]

private lemma restrictL_quarter_eq_of_indicator_mul {r₀ : ℝ} (hr₀ : 0 < r₀)
    {η : Euclid3 → ℝ} (hη1 : ∀ x ∈ flatBox (r₀ / 4), η x = 1)
    {u : W1p volume (flatBoxOpen r₀) 2} {uH : W1p volume upperHalfSpace3 2}
    (hval : W1p.value uH =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
      ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3).indicator (fun x ↦ η x * W1p.value u x)) :
    W1p.restrictL (flatBoxOpen_le_upperHalfSpace3 (r₀ / 4)) uH =
      W1p.restrictL (flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])) u := by
  have hsub_q : flatBox (r₀ / 4) ⊆ (flatBoxOpen r₀ : Set Euclid3) := flatBox_mono (by linarith)
  have hsub_H : flatBox (r₀ / 4) ⊆ (upperHalfSpace3 : Set Euclid3) :=
    flatBox_subset_upperHalfSpace3 (r₀ / 4)
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [W1p.value_restrictL_ae (flatBoxOpen_le_upperHalfSpace3 (r₀ / 4)) uH,
    W1p.value_restrictL_ae (flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])) u,
    ae_restrict_of_ae_restrict_of_subset hsub_H hval,
    ae_restrict_mem (isOpen_flatBox (r₀ / 4)).measurableSet] with x h1 h2 h3 hx
  rw [h1, h2, h3, indicator_of_mem (hsub_q hx), hη1 x hx, one_mul]

private lemma halfSpace_cutoff_arith {C_cut C_nec lhs sf sh su sg sp : ℝ}
    (hC_cut : 0 ≤ C_cut) (hC_nec : 0 ≤ C_nec) (hh : 0 ≤ sh) (hg : sg ≤ su)
    (hp : sp ≤ C_nec * (sg + sf)) (hb : lhs ≤ C_cut * (sf + sh + su + sp)) :
    lhs ≤ C_cut * (1 + C_nec) * (sf + sh + su) := by
  have hp1 : sp ≤ C_nec * (sf + sh + su) :=
    hp.trans (mul_le_mul_of_nonneg_left (by linarith only [hh, hg]) hC_nec)
  have hsum : sf + sh + su + sp ≤ (1 + C_nec) * (sf + sh + su) := by linarith only [hp1]
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum hC_cut).trans_eq (by ring))

private lemma contDiffSMul_mem_w1p0_of_exists_value_ae {Q : Opens Euclid3}
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η) {N : ℝ} (hN : 0 ≤ N)
    (hηN : ∀ x ∈ Q, |η x| ≤ N) (hgN : ∀ x ∈ Q, ‖∇ η x‖ ≤ N) (u : W1p volume Q 2)
    (hv : ∃ v : W1p0 volume Q 2,
      W1p.value (v : W1p volume Q 2) =ᵐ[volume.restrict (Q : Set Euclid3)]
        fun x ↦ η x * W1p.value u x) :
    W1p.contDiffSMul η hη hN hηN hgN u ∈ w1p0Submodule volume Q 2 := by
  rcases hv with ⟨v, hv_ae⟩
  have heq : W1p.contDiffSMul η hη hN hηN hgN u = (v : W1p volume Q 2) := by
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [W1p.value_contDiffSMul_ae hη hN hηN hgN u, hv_ae] with x h1 h2
    rw [h1, h2, smul_eq_mul]
  rw [heq]; exact v.2

private lemma halfSpace_cutoff_support_vel {r₀ : ℝ} {η : Euclid3 → ℝ}
    (hηs : tsupport η ⊆ ball (0 : Euclid3) (3 * r₀ / 4))
    {u : W1p volume (flatBoxOpen r₀) 2} {uH : W1p volume upperHalfSpace3 2}
    (hval : W1p.value uH =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
      ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3).indicator (fun x ↦ η x * W1p.value u x))
    (hgrad : W1p.gradient uH =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
      ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3).indicator
        (fun x ↦ η x • W1p.gradient u x + W1p.value u x • ∇ η x)) :
    ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → W1p.value uH x = 0 ∧ W1p.gradient uH x = 0 := by
  filter_upwards [hval, hgrad] with x hv hg hnot
  have hnot_ts : x ∉ tsupport η := fun htx ↦ hnot (hηs htx)
  rw [hv, hg]
  by_cases hxQ : x ∈ ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3)
  · rw [indicator_of_mem hxQ, indicator_of_mem hxQ, image_eq_zero_of_notMem_tsupport hnot_ts,
      gradient_of_notMem_tsupport hnot_ts]
    simp
  · rw [indicator_of_notMem hxQ, indicator_of_notMem hxQ]
    exact ⟨rfl, rfl⟩

private lemma halfSpace_cutoff_support_pres {r₀ : ℝ} {η : Euclid3 → ℝ}
    (hηs : tsupport η ⊆ ball (0 : Euclid3) (3 * r₀ / 4))
    {p₀ : Lp ℝ 2 (volume.restrict ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3))}
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hpH : (pH : Euclid3 → ℝ) =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
      ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3).indicator
        (fun x ↦ η x * (p₀ : Euclid3 → ℝ) x)) :
    ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → (pH : Euclid3 → ℝ) x = 0 := by
  filter_upwards [hpH] with x hp hnot
  have hnot_ts : x ∉ tsupport η := fun htx ↦ hnot (hηs htx)
  rw [hp]
  by_cases hxQ : x ∈ ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3)
  · rw [indicator_of_mem hxQ, image_eq_zero_of_notMem_tsupport hnot_ts, zero_mul]
  · rw [indicator_of_notMem hxQ]

private lemma halfSpace_cutoff_pres_quarter {r₀ : ℝ} (hr₀ : 0 < r₀) {η : Euclid3 → ℝ}
    (hη1 : ∀ x ∈ flatBox (r₀ / 4), η x = 1) {c : ℝ}
    {p p₀ : Lp ℝ 2 (volume.restrict ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3))}
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hp₀_ae : (p₀ : Euclid3 → ℝ) =ᵐ[volume.restrict (flatBox r₀)] fun x ↦ (p : Euclid3 → ℝ) x - c)
    (hpH : (pH : Euclid3 → ℝ) =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
      ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3).indicator
        (fun x ↦ η x * (p₀ : Euclid3 → ℝ) x)) :
    ∀ᵐ x ∂volume.restrict (flatBox (r₀ / 4)), (pH : Euclid3 → ℝ) x = (p : Euclid3 → ℝ) x - c := by
  have hsub_q : flatBox (r₀ / 4) ⊆ flatBox r₀ := flatBox_mono (by linarith only [hr₀])
  have hsub_H : flatBox (r₀ / 4) ⊆ (upperHalfSpace3 : Set Euclid3) :=
    flatBox_subset_upperHalfSpace3 (r₀ / 4)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_H hpH,
    ae_restrict_of_ae_restrict_of_subset hsub_q hp₀_ae,
    ae_restrict_mem (isOpen_flatBox (r₀ / 4)).measurableSet] with x h1 h2 hx
  have hxQ : x ∈ ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3) := hsub_q hx
  rw [h1, indicator_of_mem hxQ, hη1 x hx, one_mul, h2]

private lemma exists_halfSpace_cutoff_data {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (η : Euclid3 → ℝ) (N : ℝ),
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ ball (0 : Euclid3) (3 * r₀ / 4) ∧
      (∀ x ∈ flatBox (r₀ / 4), η x = 1) ∧
      0 ≤ N ∧ (∀ x, |η x| ≤ N) ∧ (∀ x, ‖∇ η x‖ ≤ N) := by
  rcases (isCompact_closedBall (0 : Euclid3) (r₀ / 2)).exists_contDiff_cutoff_with_bounds
      (U := ball (0 : Euclid3) (3 * r₀ / 4)) isOpen_ball
      (closedBall_subset_ball (show r₀ / 2 < 3 * r₀ / 4 by linarith only [hr₀])) with
    ⟨η, N, hη, -, hη1, hηc, hηs, hN, hηN, hgN⟩
  exact ⟨η, N, hη, hηc, hηs,
    fun x hx ↦ interior_subset (hη1 (flatBox_quarter_subset_closedBall hr₀ hx)), hN, hηN, hgN⟩

private lemma exists_flattened_stokes_cutoff_halfSpace_step
    {M r₀ C_cut C_nec : ℝ} (hr₀ : 0 < r₀) (hC_cut : 0 ≤ C_cut) (hC_nec : 0 ≤ C_nec)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηs : tsupport η ⊆ ball (0 : Euclid3) (3 * r₀ / 4))
    (hη_eq1 : ∀ x ∈ flatBox (r₀ / 4), η x = 1)
    {N : ℝ} (hN : 0 ≤ N) (hηN : ∀ x, |η x| ≤ N) (hgN : ∀ x, ‖∇ η x‖ ≤ N)
    (f : Fin 3 → Lp ℝ 2 (volume.restrict (flatBox r₀)))
    (h : W1p volume (flatBoxOpen r₀) 2) (u : Fin 3 → W1p volume (flatBoxOpen r₀) 2)
    (p : Lp ℝ 2 (volume.restrict (flatBox r₀)))
    (hcut : ∀ (p₀ : Lp ℝ 2 (volume.restrict ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3))),
      IsWeakFlattenedStokesOn hψ (flatBoxOpen r₀) f h u p₀ →
      (∀ j : Fin 3, W1p.contDiffSMul η hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) (u j) ∈
        w1p0Submodule volume (flatBoxOpen r₀) 2) →
      ∃ (fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)))
        (hH : W1p volume upperHalfSpace3 2) (uH : Fin 3 → W1p0 volume upperHalfSpace3 2)
        (pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))),
        IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH
          (fun j ↦ (uH j : W1p volume upperHalfSpace3 2)) pH ∧
        (∀ j : Fin 3, W1p.value (uH j : W1p volume upperHalfSpace3 2)
            =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
          ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3).indicator
            (fun x ↦ η x * W1p.value (u j) x)) ∧
        (∀ j : Fin 3, W1p.gradient (uH j : W1p volume upperHalfSpace3 2)
            =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
          ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3).indicator
            (fun x ↦ η x • W1p.gradient (u j) x + W1p.value (u j) x • ∇ η x)) ∧
        ((pH : Euclid3 → ℝ) =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
          ((flatBoxOpen r₀ : Opens Euclid3) : Set Euclid3).indicator
            (fun x ↦ η x * (p₀ : Euclid3 → ℝ) x)) ∧
        (∑ j : Fin 3, ‖fH j‖ + ‖hH‖ + ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ +
          ‖pH‖ ≤ C_cut * (∑ j : Fin 3, ‖f j‖ + ‖h‖ + ∑ j : Fin 3, ‖u j‖ + ‖p₀‖)))
    (hnec : ∃ (c : ℝ) (p₀ : Lp ℝ 2 (volume.restrict (flatBox r₀))),
      (p₀ : Euclid3 → ℝ) =ᵐ[volume.restrict (flatBox r₀)] (fun x ↦ (p : Euclid3 → ℝ) x - c) ∧
      IsWeakFlattenedStokesOn hψ (flatBoxOpen r₀) f h u p₀ ∧
      ‖p₀‖ ≤ C_nec * (∑ j : Fin 3, ‖W1p.gradient (u j)‖ + ∑ j : Fin 3, ‖f j‖))
    (hu0 : ∀ j : Fin 3, ∃ v : W1p0 volume (flatBoxOpen r₀) 2,
      W1p.value (v : W1p volume (flatBoxOpen r₀) 2) =ᵐ[volume.restrict (flatBox r₀)]
        fun x ↦ η x * W1p.value (u j) x) :
    ∃ (c : ℝ)
      (fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)))
      (hH : W1p volume upperHalfSpace3 2)
      (uH : Fin 3 → W1p0 volume upperHalfSpace3 2)
      (pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))),
      IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH
        (fun j ↦ (uH j : W1p volume upperHalfSpace3 2)) pH ∧
      (∀ j : Fin 3,
        W1p.restrictL (flatBoxOpen_le_upperHalfSpace3 (r₀ / 4))
          (uH j : W1p volume upperHalfSpace3 2) =
        W1p.restrictL (flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])) (u j)) ∧
      (∀ᵐ x ∂volume.restrict (flatBox (r₀ / 4)),
        (pH : Euclid3 → ℝ) x = (p : Euclid3 → ℝ) x - c) ∧
      (∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
        x ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
          W1p.value (uH j : W1p volume upperHalfSpace3 2) x = 0 ∧
          W1p.gradient (uH j : W1p volume upperHalfSpace3 2) x = 0) ∧
      (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
        x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → (pH : Euclid3 → ℝ) x = 0) ∧
      (∑ j : Fin 3, ‖fH j‖ + ‖hH‖ + ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ +
        ‖pH‖ ≤ C_cut * (1 + C_nec) * (∑ j : Fin 3, ‖f j‖ + ‖h‖ + ∑ j : Fin 3, ‖u j‖)) := by
  rcases hnec with ⟨c, p₀, hp₀_ae, hs₀, hp₀_norm⟩
  have hmem : ∀ j : Fin 3,
      W1p.contDiffSMul η hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x) (u j) ∈
        w1p0Submodule volume (flatBoxOpen r₀) 2 :=
    fun j ↦ contDiffSMul_mem_w1p0_of_exists_value_ae hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgN x)
      (u j) (hu0 j)
  rcases hcut p₀ hs₀ hmem with ⟨fH, hH, uH, pH, hsH, huH_val, huH_grad, hpH_ae, hbound⟩
  exact ⟨c, fH, hH, uH, pH, hsH,
    fun j ↦ restrictL_quarter_eq_of_indicator_mul hr₀ hη_eq1 (huH_val j),
    halfSpace_cutoff_pres_quarter hr₀ hη_eq1 hp₀_ae hpH_ae,
    fun j ↦ halfSpace_cutoff_support_vel hηs (huH_val j) (huH_grad j),
    halfSpace_cutoff_support_pres hηs hpH_ae,
    halfSpace_cutoff_arith hC_cut hC_nec (norm_nonneg h)
      (Finset.sum_le_sum fun j _ ↦ W1p.norm_gradient_le (u j)) hp₀_norm hbound⟩

/-- **Pressure-free half-space cutoff localization on a flat box**: any weak flattened Stokes
solution `(u, p)` on `flatBoxOpen r₀` vanishing on the flat bottom boundary `{y₂ = 0}` admits a
constant pressure shift `c` and a global weak flattened Stokes solution `(uH, pH)` on
`upperHalfSpace3` with `uH j ∈ H¹₀(upperHalfSpace3)` that agrees with `(u, p - c)` on
`flatBoxOpen (r₀ / 4)`, vanishes outside `ball 0 (3 * r₀ / 4)`, and satisfies a quantitative bound
completely independent of `‖p‖`. -/
theorem exists_flattened_stokes_cutoff_halfSpace
    {M r₀ : ℝ} (hr₀ : 0 < r₀) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Fin 3 → Lp ℝ 2 (volume.restrict (flatBox r₀)))
        (h : W1p volume (flatBoxOpen r₀) 2) (u : Fin 3 → W1p volume (flatBoxOpen r₀) 2)
        (p : Lp ℝ 2 (volume.restrict (flatBox r₀))),
        IsWeakFlattenedStokesOn hψ (flatBoxOpen r₀) f h u p →
        (∀ (η : Euclid3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
          tsupport η ⊆ ball (0 : Euclid3) r₀ →
          ∀ j : Fin 3, ∃ v : W1p0 volume (flatBoxOpen r₀) 2,
            W1p.value (v : W1p volume (flatBoxOpen r₀) 2) =ᵐ[volume.restrict (flatBox r₀)]
              fun x ↦ η x * W1p.value (u j) x) →
        ∃ (c : ℝ)
          (fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)))
          (hH : W1p volume upperHalfSpace3 2)
          (uH : Fin 3 → W1p0 volume upperHalfSpace3 2)
          (pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))),
          IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH
            (fun j ↦ (uH j : W1p volume upperHalfSpace3 2)) pH ∧
          (∀ j : Fin 3,
            W1p.restrictL (flatBoxOpen_le_upperHalfSpace3 (r₀ / 4))
              (uH j : W1p volume upperHalfSpace3 2) =
            W1p.restrictL (flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])) (u j)) ∧
          (∀ᵐ x ∂volume.restrict (flatBox (r₀ / 4)),
            (pH : Euclid3 → ℝ) x = (p : Euclid3 → ℝ) x - c) ∧
          (∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
            x ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
              W1p.value (uH j : W1p volume upperHalfSpace3 2) x = 0 ∧
              W1p.gradient (uH j : W1p volume upperHalfSpace3 2) x = 0) ∧
          (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
            x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → (pH : Euclid3 → ℝ) x = 0) ∧
          (∑ j : Fin 3, ‖fH j‖ + ‖hH‖ + ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ +
            ‖pH‖ ≤ C * (∑ j : Fin 3, ‖f j‖ + ‖h‖ + ∑ j : Fin 3, ‖u j‖)) :=
  (exists_halfSpace_cutoff_data hr₀).elim fun η hηdata ↦
  hηdata.elim fun N hNdata ↦
  let ⟨hη, hηc, hηs, hη_eq1, hN, hηN, hgN⟩ := hNdata
  have hts : tsupport η ∩ (upperHalfSpace3 : Set Euclid3) ⊆ flatBox r₀ := fun x hx ↦
    ball_three_quarters_inter_upperHalfSpace3_subset_flatBox hr₀ ⟨hηs hx.1, hx.2⟩
  have hts_ball : tsupport η ⊆ ball (0 : Euclid3) r₀ :=
    hηs.trans (ball_subset_ball (by linarith only [hr₀]))
  (exists_flattened_stokes_cutoff hψ (flatBoxOpen_le_upperHalfSpace3 r₀) hη hηc hts
      hN hηN hgN).elim fun C_cut hCcut ↦
  (IsWeakFlattenedStokesOn.exists_sub_avg_pressure_bound_flatBox hr₀ hψ).elim fun C_nec hCnec ↦
  ⟨C_cut * (1 + C_nec), mul_nonneg hCcut.1 (by linarith only [hCnec.1]), fun f h u p hs hu0 ↦
    exists_flattened_stokes_cutoff_halfSpace_step hr₀ hCcut.1 hCnec.1 hψ hη hηs hη_eq1
      hN hηN hgN f h u p (fun p₀ hs₀ hmem ↦ hCcut.2 f h u p₀ hs₀ hmem) (hCnec.2 f h u p hs)
      (hu0 η hη hηc hts_ball)⟩

end HalfSpaceCutoff

end TauCeti.PDE
