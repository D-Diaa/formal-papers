/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.WeightedPHarmonic.LocalSobolev

import PaperLib.Analysis.NonlinearPotentialPDE.WeightedPHarmonic.CoordinateBridge
import PaperLib.Analysis.NonlinearPotentialPDE.WeightedPHarmonic.SqrtChainRule
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Norm Gradient Theorem for `W^{1,2}_loc` Vector Fields

This module proves the pointwise norm regularity theorem
`Manifold.HasLocalWeakCovariantDerivL2.norm_hasLocalWeakMGradientL2`: if a tangent vector
field $V$ on an open subset $\Omega \subseteq M$ admits a local weak $W^{1,2}_{\mathrm{loc}}$
covariant derivative $T$, then $x \mapsto \lVert V(x)\rVert$ belongs to
$W^{1,2}_{\mathrm{loc}}(\Omega)$ with weak gradient
$$g(x) = \mathbf{1}_{\{V \ne 0\}}(x)\,\lVert V(x)\rVert^{-1}\,T^*(x)V(x).$$

## Main declarations

* `Manifold.HasLocalWeakCovariantDerivL2.norm_hasLocalWeakMGradientL2`
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold

namespace Manifold

open TauCeti.Manifold

section NormGradientHelpers

private def hsNormSq_ng {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : F →ₗ[ℝ] F) : ℝ :=
  let b := stdOrthonormalBasis ℝ F
  ∑ i, ∑ j, inner ℝ (A (b i)) (b j) ^ 2

private lemma hsNormSq_ng_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : F →ₗ[ℝ] F) : 0 ≤ hsNormSq_ng A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma norm_adjoint_apply_sq_le_hsNormSq_ng {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : F →ₗ[ℝ] F) (v : F) :
    ‖LinearMap.adjoint A v‖ ^ 2 ≤ hsNormSq_ng A * ‖v‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ F
  have hadj : hsNormSq_ng (LinearMap.adjoint A) = hsNormSq_ng A := by
    dsimp only [hsNormSq_ng]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [LinearMap.adjoint_inner_left, real_inner_comm]
  rw [← hadj, ← b.sum_sq_inner_left (LinearMap.adjoint A v)]
  calc ∑ j, inner ℝ (LinearMap.adjoint A v) (b j) ^ 2
      ≤ ∑ j, (∑ i, inner ℝ (LinearMap.adjoint A (b i)) (b j) ^ 2) * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          have hnorm : ‖LinearMap.adjoint (LinearMap.adjoint A) (b j)‖ ^ 2 =
              ∑ i, inner ℝ (LinearMap.adjoint A (b i)) (b j) ^ 2 := by
            rw [← b.sum_sq_inner_left (LinearMap.adjoint (LinearMap.adjoint A) (b j))]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [LinearMap.adjoint_inner_left, real_inner_comm]
          rw [← LinearMap.adjoint_inner_right, ← hnorm, mul_comm, ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq
            (mul_pow _ _ 2)
    _ = hsNormSq_ng (LinearMap.adjoint A) * ‖v‖ ^ 2 := by
        rw [← Finset.sum_mul, hsNormSq_ng, Finset.sum_comm]

private lemma norm_adjoint_clm_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : F →L[ℝ] F) (v : F) :
    ‖LinearMap.adjoint A.toLinearMap v‖ ≤ ‖A‖ * ‖v‖ := by
  by_cases h0 : LinearMap.adjoint A.toLinearMap v = 0
  · rw [h0, norm_zero]; positivity
  · have hpos : 0 < ‖LinearMap.adjoint A.toLinearMap v‖ := norm_pos_iff.mpr h0
    have hsq : ‖LinearMap.adjoint A.toLinearMap v‖ ^ 2 ≤
        (‖A‖ * ‖v‖) * ‖LinearMap.adjoint A.toLinearMap v‖ := by
      rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left]
      calc inner ℝ v (A (LinearMap.adjoint A.toLinearMap v))
          ≤ ‖v‖ * ‖A (LinearMap.adjoint A.toLinearMap v)‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖A‖ * ‖LinearMap.adjoint A.toLinearMap v‖) :=
            mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ * ‖v‖ * ‖LinearMap.adjoint A.toLinearMap v‖ := by ring
    exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) hpos

private lemma exists_nonneg_bound_on_compact {M : Type*} [TopologicalSpace M]
    {f : M → ℝ} {K : Set M} (hKc : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hf
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hcx := hC x hx
  rw [Real.norm_eq_abs] at hcx
  exact hcx.trans (le_max_left _ _)

private lemma integrableOn_inner_compact_of_V
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
    [OpensMeasurableSpace M] [T2Space M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {K : Set M} (hKc : IsCompact K) {V W : (x : M) → TangentSpace I x}
    (hV_sq : IntegrableOn (fun x ↦ ‖V x‖ ^ 2) K μ)
    (hsm : AEStronglyMeasurable (fun x ↦ inner ℝ (V x) (W x)) (μ.restrict K))
    {C : ℝ} (hCnn : 0 ≤ C) (hW : ∀ x ∈ K, ‖W x‖ ≤ C) :
    IntegrableOn (fun x ↦ inner ℝ (V x) (W x)) K μ ∧
      IntegrableOn (fun x ↦ ‖inner ℝ (V x) (W x)‖ ^ 2) K μ := by
  have h1 : IntegrableOn (fun x ↦ inner ℝ (V x) (W x)) K μ := by
    have hdom : IntegrableOn (fun x ↦ C * (1 + ‖V x‖ ^ 2)) K μ :=
      ((integrableOn_const (C := (1 : ℝ)) hKc.measure_lt_top.ne).add hV_sq).const_mul C
    refine hdom.mono' hsm ((ae_restrict_mem hKc.measurableSet).mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |inner ℝ (V x) (W x)| ≤ ‖V x‖ * ‖W x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖V x‖ * C := mul_le_mul_of_nonneg_left (hW x hx) (norm_nonneg _)
      _ ≤ C * (1 + ‖V x‖ ^ 2) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖V x‖ - 1)]) hCnn
  have h2 : IntegrableOn (fun x ↦ ‖inner ℝ (V x) (W x)‖ ^ 2) K μ := by
    refine (hV_sq.const_mul (C ^ 2)).mono' (hsm.norm.pow 2)
      ((ae_restrict_mem hKc.measurableSet).mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    calc inner ℝ (V x) (W x) ^ 2
        ≤ (‖V x‖ * ‖W x‖) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ ≤ (‖V x‖ * C) ^ 2 := pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hW x hx) (norm_nonneg _)) 2
      _ = C ^ 2 * ‖V x‖ ^ 2 := by ring
  exact ⟨h1, h2⟩

private noncomputable def normGradField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (V : (x : M) → TangentSpace I x)
    (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) : TangentSpace I x := by
  classical
  exact if V x = 0 then 0 else ‖V x‖⁻¹ • LinearMap.adjoint (T x) (V x)

private lemma normGradField_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (V : (x : M) → TangentSpace I x)
    (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x) {x : M} (h : V x = 0) :
    normGradField (I := I) V T x = 0 := by
  classical
  simp [normGradField, h]

private lemma normGradField_apply_of_ne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (V : (x : M) → TangentSpace I x)
    (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x) {x : M} (h : V x ≠ 0) :
    normGradField (I := I) V T x = ‖V x‖⁻¹ • LinearMap.adjoint (T x) (V x) := by
  classical
  simp [normGradField, h]

end NormGradientHelpers

section NormGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instManifoldZeroAddOne_ng : IsManifold I (0 + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldOne_ng : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldOneAddOne_ng : IsManifold I (1 + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldTwo_ng : IsManifold I 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldAddOne_ng : IsManifold I ((∞ : ℕ∞ω) + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemOne_ng :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemZero_ng :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := (∞ : ℕ∞ω))

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

section NormGradientProof

omit [I.Boundaryless] in
private lemma aestronglyMeasurable_inner_cov
    {Ω : Set M} (hΩ : IsOpen Ω) {V : (x : M) → TangentSpace I x}
    {T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : HasLocalWeakCovariantDerivL2 I Ω V T)
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    AEStronglyMeasurable (fun x ↦ inner ℝ (T x (X x)) (Y x))
      ((TauCeti.riemannianVolume I M).restrict Ω) := by
  classical
  let _ := I.locallyCompactSpace
  let _ := ChartedSpace.locallyCompactSpace H M
  rcases (hasLocalWeakCovariantDerivL2_def I Ω V T).mp hT with ⟨-, -, -, hT_ibp⟩
  have hpt : ∀ y : M, ∃ (Ky : Set M) (χy : M → ℝ),
      IsOpen (interior Ky) ∧ (y ∈ Ω → y ∈ interior Ky ∧ Ky ⊆ Ω ∧
        ContMDiff I 𝓘(ℝ) ∞ χy ∧ HasCompactSupport χy ∧ tsupport χy ⊆ Ω ∧
        ∀ z ∈ Ky, χy z = 1) := fun y ↦ by
    by_cases hy : y ∈ Ω
    · obtain ⟨Ky, _, hy_int, hKyΩ, χy, hχcd, hχc, hχsupp, hχone⟩ :=
        exists_compact_nhds_cutoff (I := I) hΩ hy
      exact ⟨Ky, χy, isOpen_interior, fun _ ↦
        ⟨mem_interior_iff_mem_nhds.mpr hy_int, hKyΩ, hχcd, hχc, hχsupp, hχone⟩⟩
    · exact ⟨∅, 0, isOpen_interior, fun h ↦ (hy h).elim⟩
  choose Ky χy hKy_open hKy_spec using hpt
  obtain ⟨tK, htKc, htK_sub, hKcov⟩ := countable_open_cover_of_sigmaCompact I
    (fun y _ ↦ hKy_open y) (fun y hy ↦ (hKy_spec y hy).1)
  have hΩ_eq : Ω = ⋃ y ∈ tK, interior (Ky y) :=
    Subset.antisymm hKcov (Set.iUnion₂_subset fun y hy ↦
      interior_subset.trans (hKy_spec y (htK_sub hy)).2.1)
  let _ := htKc.to_subtype
  rw [hΩ_eq, biUnion_eq_iUnion, aestronglyMeasurable_iUnion_iff]
  rintro ⟨y, hy⟩
  obtain ⟨_, _, hχcd, hχc, hχsupp, hχone⟩ := hKy_spec y (htK_sub hy)
  let χX : (z : M) → TangentSpace I z := fun z ↦ χy y z • X z
  have hχX_cd : ContMDiff I I.tangent ∞ (T% χX) := ContMDiff.smul_section hχcd hX
  have hχX_c : HasCompactSupport (β := E) χX :=
    hχc.of_isClosed_subset (isClosed_tsupport (α := E) χX) (tsupport_smul_subset_left _ _)
  have hspec : AEStronglyMeasurable (fun x ↦ inner ℝ (T x (χX x)) (Y x))
      ((TauCeti.riemannianVolume I M).restrict Ω) :=
    (hT_ibp χX Y hχX_cd hY hχX_c ((tsupport_smul_subset_left _ _).trans hχsupp)).2.1
  refine (hspec.mono_measure (Measure.restrict_mono
    (interior_subset.trans (hKy_spec y (htK_sub hy)).2.1) le_rfl)).congr ?_
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
  dsimp only [χX]; rw [hχone z (interior_subset hz), one_smul]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma orthonormal_frame_cov_skew_zero {n : ℕ}
    {W : Set M} (hWo : IsOpen W)
    {O : Fin n → (x : M) → TangentSpace I x}
    (hOcd : ∀ i, ContMDiff I I.tangent ∞ (T% (O i)))
    (hOorth : ∀ y ∈ W, ∃ b : OrthonormalBasis (Fin n) ℝ (TangentSpace I y), ∀ i, b i = O i y)
    (V : (x : M) → TangentSpace I x) {x : M} (hxW : x ∈ W) (v : TangentSpace I x) :
    ∑ j, inner ℝ (V x) (O j x) *
        inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) (O j) x v) = 0 := by
  obtain ⟨b, hb⟩ := hOorth x hxW
  have hskew : ∀ j k : Fin n,
      inner ℝ (O k x) ((CovariantDerivative.leviCivitaConnection I M) (O j) x v) +
        inner ℝ (O j x) ((CovariantDerivative.leviCivitaConnection I M) (O k) x v) = 0 :=
    fun j k ↦ by
      have hev : (fun y ↦ inner ℝ (O j y) (O k y)) =ᶠ[𝓝 x] fun _ ↦ if j = k then 1 else 0 := by
        filter_upwards [hWo.mem_nhds hxW] with y hy
        obtain ⟨by_, hby⟩ := hOorth y hy; rw [← hby j, ← hby k, by_.inner_eq_ite]
      have h0 : mvfderiv I (fun y ↦ inner ℝ (O j y) (O k y)) x v = 0 := by
        rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply]
      have hmc := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I (M := M))
        |>.isMetricCompatible.mvfderiv_inner_eq (FiberBundle.extend E v)
          ((hOcd j x).mdifferentiableAt (by simp)) ((hOcd k x).mdifferentiableAt (by simp))
      simp only [FiberBundle.extend_apply_self] at hmc
      rw [hmc] at h0
      have hcomm := real_inner_comm (O k x)
        ((CovariantDerivative.leviCivitaConnection I M) (O j) x v)
      linarith [h0, hcomm]
  have hexp : ∀ j : Fin n,
      inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) (O j) x v) =
        ∑ k, inner ℝ (V x) (O k x) *
          inner ℝ (O k x) ((CovariantDerivative.leviCivitaConnection I M) (O j) x v) := fun j ↦ by
    have hV : V x = ∑ k, inner ℝ (V x) (O k x) • O k x := by
      simpa only [hb, real_inner_comm] using (b.sum_repr' (V x)).symm
    conv_lhs => rw [hV, sum_inner]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left]
  set S : ℝ := ∑ j, inner ℝ (V x) (O j x) *
      inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) (O j) x v)
  have hS_eq : S = ∑ j, ∑ k, inner ℝ (V x) (O j x) * inner ℝ (V x) (O k x) *
      inner ℝ (O k x) ((CovariantDerivative.leviCivitaConnection I M) (O j) x v) := by
    dsimp only [S]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hexp j, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2S : S + S = 0 := by
    conv_lhs => lhs; rw [hS_eq]
    conv_lhs => rhs; rw [hS_eq, Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hk := hskew j k
      linear_combination inner ℝ (V x) (O j x) * inner ℝ (V x) (O k x) * hk
  linarith

omit [I.Boundaryless] in
private lemma aestronglyMeasurable_inner_normGrad
    {Ω : Set M} (hΩ : IsOpen Ω) {V : (x : M) → TangentSpace I x}
    {T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : HasLocalWeakCovariantDerivL2 I Ω V T)
    (t_cov : Set M) (W_cov : M → Set M)
    (O_cov : M → Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y)
    (htc : t_cov.Countable) (hcov_eq : Ω = ⋃ c ∈ t_cov, W_cov c)
    (hW_spec : ∀ c ∈ t_cov, IsOpen (W_cov c) ∧ W_cov c ⊆ Ω ∧
      (∀ i, ContMDiff I I.tangent ∞ (T% (O_cov c i)) ∧
        HasCompactSupport (β := E) (O_cov c i) ∧ tsupport (α := E) (O_cov c i) ⊆ Ω) ∧
      ∀ y ∈ W_cov c, ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y),
        ∀ i, b i = O_cov c i y)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X)) :
    AEStronglyMeasurable
      (fun x ↦ inner ℝ (normGradField (I := I) V T x) (X x))
      ((TauCeti.riemannianVolume I M).restrict Ω) := by
  classical
  let μ := TauCeti.riemannianVolume I M
  rcases (hasLocalWeakCovariantDerivL2_def I Ω V T).mp hT with ⟨hT_V, -, -, hT_ibp⟩
  have hadj_sm : AEStronglyMeasurable (fun x ↦ inner ℝ (LinearMap.adjoint (T x) (V x)) (X x))
      (μ.restrict Ω) := by
    let _ := htc.to_subtype
    rw [hcov_eq, biUnion_eq_iUnion, aestronglyMeasurable_iUnion_iff]
    rintro ⟨c, hc⟩
    have hWΩ := (hW_spec c hc).2.1
    have hsum : AEStronglyMeasurable
        (fun x ↦ ∑ i, inner ℝ (V x) (O_cov c i x) * inner ℝ (T x (X x)) (O_cov c i x))
        (μ.restrict (W_cov c)) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ by
        have hOi := (hW_spec c hc).2.2.1 i
        have h1 : AEStronglyMeasurable (fun x ↦ inner ℝ (V x) (O_cov c i x))
            (μ.restrict (W_cov c)) :=
          ((hT_ibp (O_cov c i) (O_cov c i) hOi.1 hOi.1 hOi.2.1 hOi.2.2).1).mono_measure
            (Measure.restrict_mono hWΩ le_rfl)
        have h2 : AEStronglyMeasurable (fun x ↦ inner ℝ (T x (X x)) (O_cov c i x))
            (μ.restrict (W_cov c)) :=
          (aestronglyMeasurable_inner_cov hΩ hT hX hOi.1).mono_measure
            (Measure.restrict_mono hWΩ le_rfl)
        exact h1.mul h2
    refine hsum.congr ((ae_restrict_mem (hW_spec c hc).1.measurableSet).mono fun x hx ↦ ?_)
    obtain ⟨b, hb⟩ := (hW_spec c hc).2.2.2 x hx
    dsimp only
    rw [LinearMap.adjoint_inner_left]
    simpa only [hb, real_inner_comm] using b.sum_inner_mul_inner (V x) (T x (X x))
  refine (hT_V.inv₀.mul hadj_sm).congr (Eventually.of_forall fun x ↦ ?_)
  change ‖V x‖⁻¹ * inner ℝ (LinearMap.adjoint (T x) (V x)) (X x) =
    inner ℝ (normGradField (I := I) V T x) (X x)
  by_cases hV0 : V x = 0
  · rw [normGradField_eq_zero (I := I) V T hV0, hV0, norm_zero, inv_zero, zero_mul, inner_zero_left]
  · rw [normGradField_apply_of_ne (I := I) V T hV0, real_inner_smul_left]

private lemma ibp_norm_chartBall {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    {Ω Wc : Set M} (hΩ : IsOpen Ω) (hWc : IsOpen Wc) (hWcΩ : Wc ⊆ Ω)
    {O : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x}
    (hOcd : ∀ i, ContMDiff I I.tangent ∞ (T% (O i)) ∧
      HasCompactSupport (β := E) (O i) ∧ tsupport (α := E) (O i) ⊆ Ω)
    (hOorth : ∀ y ∈ Wc, ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y),
      ∀ i, b i = O i y)
    {V : (x : M) → TangentSpace I x}
    {T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : HasLocalWeakCovariantDerivL2 I Ω V T)
    (α : M) {z₀ : EuclideanSpace ℝ (Fin (d + 1))} {r : ℝ} (hr : 0 < r)
    (hK2t : closedBall z₀ (2 * r) ⊆ chartTarget I hdim α)
    (hK2W : chartFromEuc I hdim α '' closedBall z₀ (2 * r) ⊆ Wc)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hXc : HasCompactSupport (β := E) X)
    (hXsub : tsupport (α := E) X ⊆
      (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' ball z₀ r) :
    ∫ x in Ω, ‖V x‖ * divergence I X x ∂TauCeti.riemannianVolume I M =
      -∫ x in Ω, inner ℝ (normGradField (I := I) V T x) (X x) ∂TauCeti.riemannianVolume I M := by
  classical
  let g : (x : M) → TangentSpace I x := normGradField (I := I) V T
  let μ := TauCeti.riemannianVolume I M
  rcases (hasLocalWeakCovariantDerivL2_def I Ω V T).mp hT with ⟨hT_V, hT_hs, hT_loc, hT_ibp⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball z₀ r, isOpen_ball⟩
  let B₂ : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball z₀ (2 * r), isOpen_ball⟩
  have hB12 : (B₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (B₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    dsimp only [B₁, B₂]
    exact ball_subset_ball (by linarith)
  have hB2t : (B₂ : Set _) ⊆ chartTarget I hdim α := ball_subset_closedBall.trans hK2t
  have hB1t : (B₁ : Set _) ⊆ chartTarget I hdim α := hB12.trans hB2t
  obtain ⟨hU1o, hU1ch, -, himg1, hfrom1⟩ := chartU_props hdim α isOpen_ball hB1t
  obtain ⟨hU2o, hU2ch, hU2src, himg2, hfrom2⟩ := chartU_props hdim α isOpen_ball hB2t
  let U₁ := (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' (B₁ : Set _)
  let U₂ := (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' (B₂ : Set _)
  have hK2c : IsCompact (closedBall z₀ (2 * r)) := isCompact_closedBall z₀ (2 * r)
  let K₂M := chartFromEuc I hdim α '' closedBall z₀ (2 * r)
  have hK2M_c : IsCompact K₂M := hK2c.image_of_continuousOn
    ((contMDiffOn_chartFromEuc hdim α).continuousOn.mono hK2t)
  have hK2M_Ω : K₂M ⊆ Ω := hK2W.trans hWcΩ
  have hK2M_src : K₂M ⊆ (extChartAt I α).source := by
    rintro _ ⟨z, hz, rfl⟩
    rw [extChartAt_source]; exact chartFromEuc_mem_chart_source hdim (hK2t hz)
  have hK2M_ch : K₂M ⊆ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
  have hU1_eq : U₁ = (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' ball z₀ r := rfl
  have hU2_eq : U₂ = (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' ball z₀ (2 * r) := rfl
  have hU1_Wc : U₁ ⊆ Wc := by
    rw [hU1_eq, ← hfrom1]; exact (image_mono (hB12.trans ball_subset_closedBall)).trans hK2W
  have hU1_Ω : U₁ ⊆ Ω := hU1_Wc.trans hWcΩ
  have hU2_K2M : U₂ ⊆ K₂M := by
    dsimp only [K₂M]; rw [hU2_eq, ← hfrom2]; exact image_mono ball_subset_closedBall
  have hU2_Ω : U₂ ⊆ Ω := hU2_K2M.trans hK2M_Ω
  let O' : Fin (d + 1) → (x : M) → TangentSpace I x := fun j ↦ O ((finCongr hdim).symm j)
  let G_field : Fin (d + 1) → (x : M) → TangentSpace I x := fun j x ↦
    LinearMap.adjoint (T x) (O' j x) +
      LinearMap.adjoint ((CovariantDerivative.leviCivitaConnection I M) (O' j) x).toLinearMap (V x)
  let uE : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun j z ↦
    inner ℝ (V (chartFromEuc I hdim α z)) (O' j (chartFromEuc I hdim α z))
  let gE : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun j z ↦ WithLp.toLp 2 fun i ↦
      inner ℝ (G_field j (chartFromEuc I hdim α z))
        (chartLocalFrame (I := I) α ((finCongr hdim).symm i) (chartFromEuc I hdim α z))
  have hV_sq_int : IntegrableOn (fun x ↦ ‖V x‖ ^ 2) K₂M μ := (hT_loc K₂M hK2M_Ω hK2M_c).1
  have hT_hs_int : IntegrableOn (fun x ↦ hsNormSq_ng (T x)) K₂M μ := (hT_loc K₂M hK2M_Ω hK2M_c).2
  have hframe_bd : ∃ C_fr : ℝ, 0 ≤ C_fr ∧ ∀ i : Fin (d + 1), ∀ x ∈ K₂M,
      ‖chartLocalFrame (I := I) α ((finCongr hdim).symm i) x‖ ≤ C_fr := by
    have hfr_cont : ∀ i : Fin (d + 1),
        ContinuousOn (fun x ↦ ‖chartLocalFrame (I := I) α ((finCongr hdim).symm i) x‖) K₂M :=
      fun i ↦ by
        have h1 := (trivializationAt E (TangentSpace I) α).contMDiffOn_localFrame_baseSet
          (I := I) (n := (∞ : ℕ∞ω)) (Module.finBasis ℝ E) ((finCongr hdim).symm i)
        rw [TangentBundle.trivializationAt_baseSet] at h1
        have h2 := (TauCeti.continuous_norm_bundle E
          (fun x : M ↦ TangentSpace I x)).comp_continuousOn (h1.continuousOn.mono hK2M_ch)
        simpa only [chartLocalFrame_def, Function.comp_def] using h2
    choose Ci hCi_nn hCi using fun i ↦ exists_nonneg_bound_on_compact hK2M_c (hfr_cont i)
    exact ⟨Finset.univ.sup' ⟨(0 : Fin (d + 1)), Finset.mem_univ _⟩ Ci,
      (hCi_nn 0).trans (Finset.le_sup' Ci (Finset.mem_univ (0 : Fin (d + 1)))), fun i x hx ↦ by
        have hci := hCi i x hx
        rw [abs_of_nonneg (norm_nonneg _)] at hci
        exact hci.trans (Finset.le_sup' Ci (Finset.mem_univ i))⟩
  obtain ⟨C_fr, hCfr_nn, hCfr⟩ := hframe_bd
  have hO_bd : ∀ j : Fin (d + 1), ∃ C_O : ℝ, 0 ≤ C_O ∧ (∀ x ∈ K₂M, ‖O' j x‖ ≤ C_O) ∧
      (∀ x ∈ K₂M, ‖(CovariantDerivative.leviCivitaConnection I M) (O' j) x‖ ≤ C_O) := fun j ↦ by
    have hOj := (hOcd ((finCongr hdim).symm j)).1
    have hDOj_apply : ∀ k : Fin (d + 1), Continuous (fun x ↦
        ‖(CovariantDerivative.leviCivitaConnection I M) (O' j) x (O' k x)‖) := fun k ↦
      (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp
        (CovariantDerivative.contMDiff_apply (CovariantDerivative.leviCivitaConnection I M)
          (hOcd ((finCongr hdim).symm k)).1 hOj).continuous
    obtain ⟨C1, hC1_nn, hC1⟩ := exists_nonneg_bound_on_compact hK2M_c
      ((TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp
        hOj.continuous).continuousOn
    choose Dk hDk_nn hDk using fun k ↦
      exists_nonneg_bound_on_compact hK2M_c (hDOj_apply k).continuousOn
    let C2 : ℝ := ∑ k : Fin (d + 1), Dk k
    have hC2_nn : 0 ≤ C2 := Finset.sum_nonneg fun k _ ↦ hDk_nn k
    refine ⟨max C1 C2, hC1_nn.trans (le_max_left _ _), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hc1 := hC1 x hx
      dsimp only [Function.comp_apply] at hc1
      rw [abs_of_nonneg (norm_nonneg _)] at hc1
      exact hc1.trans (le_max_left _ _)
    · have hxW : x ∈ Wc := hK2W <| by
        rcases hx with ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
      obtain ⟨b, hb⟩ := hOorth x hxW
      let b' := b.reindex (finCongr hdim)
      have hb' : ∀ k, b' k = O' k x := fun k ↦ by
        simp only [b', O', OrthonormalBasis.reindex_apply, hb]
      refine (ContinuousLinearMap.opNorm_le_bound _ (hC2_nn.trans (le_max_right _ _))
        fun v ↦ ?_)
      have hv_exp : v = ∑ k : Fin (d + 1), inner ℝ (b' k) v • b' k := (b'.sum_repr' v).symm
      have hA_norm : ‖(CovariantDerivative.leviCivitaConnection I M) (O' j) x v‖ ≤
          C2 * ‖v‖ := by
        conv_lhs => rw [hv_exp, map_sum]
        calc ‖∑ k : Fin (d + 1),
                (CovariantDerivative.leviCivitaConnection I M) (O' j) x
                  (inner ℝ (b' k) v • b' k)‖
            ≤ ∑ k : Fin (d + 1),
                ‖(CovariantDerivative.leviCivitaConnection I M) (O' j) x
                  (inner ℝ (b' k) v • b' k)‖ := norm_sum_le _ _
          _ = ∑ k : Fin (d + 1), |inner ℝ (b' k) v| *
                ‖(CovariantDerivative.leviCivitaConnection I M) (O' j) x (O' k x)‖ :=
              Finset.sum_congr rfl fun k _ ↦ by
                rw [map_smul, norm_smul, Real.norm_eq_abs, hb']
          _ ≤ ∑ k : Fin (d + 1), ‖v‖ * Dk k := Finset.sum_le_sum fun k _ ↦ by
                have hin : |inner ℝ (b' k) v| ≤ ‖v‖ := by
                  simpa only [b'.orthonormal.norm_eq_one, one_mul] using
                    abs_real_inner_le_norm (b' k) v
                have hdk := hDk k x hx
                rw [abs_of_nonneg (norm_nonneg _)] at hdk
                exact mul_le_mul hin hdk (norm_nonneg _) (norm_nonneg _)
          _ = C2 * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
      exact hA_norm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨χ, hχcd, hχc, hχsupp, hχone⟩ := exists_compact_cutoff_of_compact_subset_open (I := I)
    ((isOpen_extChartAt_source α).inter hΩ) hK2M_c (subset_inter hK2M_src hK2M_Ω)
  have hχe_props : ∀ i : Fin (d + 1),
      let eᵢ := chartLocalFrame (I := I) α ((finCongr hdim).symm i)
      let χe : (x : M) → TangentSpace I x :=
        fun x ↦ if x ∈ (extChartAt I α).source then χ x • eᵢ x else 0
      ContMDiff I I.tangent ∞ (T% χe) ∧ HasCompactSupport (β := E) χe ∧
        tsupport (α := E) χe ⊆ Ω ∧ ∀ x ∈ K₂M, χe x = eᵢ x := fun i ↦ by
    intro eᵢ χe
    have he_cont : ContMDiffOn I I.tangent ∞ (T% eᵢ) (extChartAt I α).source := by
      have h1 := (trivializationAt E (TangentSpace I) α).contMDiffOn_localFrame_baseSet
        (I := I) (n := (∞ : ℕ∞ω)) (Module.finBasis ℝ E) ((finCongr hdim).symm i)
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] at h1
      simpa only [eᵢ, chartLocalFrame_def] using h1
    have hχe_ts : tsupport (α := E) χe ⊆ tsupport χ := closure_minimal (fun x hx ↦ by
      by_contra hnot; apply hx; change χe x = 0; dsimp only [χe]
      split_ifs with hxs
      · rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
      · rfl) (isClosed_tsupport χ)
    have hχe_cd : ContMDiff I I.tangent ∞ (T% χe) := fun x ↦ by
      by_cases hxs : x ∈ (extChartAt I α).source
      · refine (((hχcd.contMDiffOn (s := (extChartAt I α).source)).smul_section
            he_cont).contMDiffAt ((isOpen_extChartAt_source α).mem_nhds hxs)).congr_of_eventuallyEq
            ?_
        filter_upwards [(isOpen_extChartAt_source α).mem_nhds hxs] with y hy
        simp only [χe, hy, ↓reduceIte]; rfl
      · have hnot : x ∉ tsupport χ := fun h ↦ hxs (hχsupp h).1
        refine (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
        have h0 : χe y = 0 := image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hy (hχe_ts h)
        simp only [h0]; rfl
    exact ⟨hχe_cd, hχc.of_isClosed_subset (isClosed_tsupport (α := E) χe) hχe_ts,
      hχe_ts.trans (hχsupp.trans inter_subset_right),
      fun x hx ↦ by simp only [χe, hK2M_src hx, ↓reduceIte, hχone x hx, one_smul]⟩
  have hw_exists : ∀ j : Fin (d + 1), ∃ wj : TauCeti.W1p volume B₂ 2,
      TauCeti.W1p.value wj =ᵐ[volume.restrict (B₂ : Set _)] uE j ∧
      TauCeti.W1p.gradient wj =ᵐ[volume.restrict (B₂ : Set _)] gE j := fun j ↦ by
    obtain ⟨C_O, hCO_nn, hCO_v, hCO_d⟩ := hO_bd j
    have huM_sm : AEStronglyMeasurable (fun x ↦ inner ℝ (V x) (O' j x)) (μ.restrict K₂M) :=
      ((hT_ibp (O' j) (O' j) (hOcd _).1 (hOcd _).1 (hOcd _).2.1
        (hOcd _).2.2).1).mono_measure (Measure.restrict_mono hK2M_Ω le_rfl)
    obtain ⟨huM_int, huM_sq_int⟩ :=
      integrableOn_inner_compact_of_V hK2M_c hV_sq_int huM_sm hCO_nn hCO_v
    have hgM_props : ∀ i : Fin (d + 1),
        AEStronglyMeasurable (fun x ↦ inner ℝ (G_field j x)
          (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x)) (μ.restrict K₂M) ∧
        IntegrableOn (fun x ↦ ‖inner ℝ (G_field j x)
          (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x)‖ ^ 2) K₂M μ := fun i ↦ by
      obtain ⟨hχe_cd, hχe_c, hχe_sub, hχe_one⟩ := hχe_props i
      let eᵢ := chartLocalFrame (I := I) α ((finCongr hdim).symm i)
      let χe : (x : M) → TangentSpace I x :=
        fun x ↦ if x ∈ (extChartAt I α).source then χ x • eᵢ x else 0
      let Y : (x : M) → TangentSpace I x :=
        fun x ↦ (CovariantDerivative.leviCivitaConnection I M) (O' j) x (χe x)
      have hY_cd : ContMDiff I I.tangent ∞ (T% Y) :=
        CovariantDerivative.contMDiff_apply (CovariantDerivative.leviCivitaConnection I M)
          hχe_cd (hOcd _).1
      have hY_ts : tsupport (α := E) Y ⊆ tsupport (α := E) χe := closure_minimal (fun x hx ↦ by
        by_contra hnot; apply hx; change Y x = 0; dsimp only [Y]
        have h0 : χe x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hnot
        rw [h0, map_zero]) (isClosed_tsupport _)
      have hY_c : HasCompactSupport (β := E) Y :=
        hχe_c.of_isClosed_subset (isClosed_tsupport (α := E) Y) hY_ts
      have h1_sm : AEStronglyMeasurable (fun x ↦ inner ℝ (T x (χe x)) (O' j x))
          (μ.restrict K₂M) :=
        (aestronglyMeasurable_inner_cov hΩ hT hχe_cd (hOcd _).1).mono_measure
          (Measure.restrict_mono hK2M_Ω le_rfl)
      have h2_sm : AEStronglyMeasurable (fun x ↦ inner ℝ (V x) (Y x)) (μ.restrict K₂M) :=
        ((hT_ibp Y Y hY_cd hY_cd hY_c (hY_ts.trans hχe_sub)).1).mono_measure
          (Measure.restrict_mono hK2M_Ω le_rfl)
      have hG_sm : AEStronglyMeasurable (fun x ↦ inner ℝ (G_field j x) (eᵢ x))
          (μ.restrict K₂M) := by
        refine (h1_sm.add h2_sm).congr ((ae_restrict_mem hK2M_c.measurableSet).mono fun x hx ↦ ?_)
        dsimp only [G_field, Y]
        have hχex : χe x = eᵢ x := hχe_one x hx
        change inner ℝ (T x (χe x)) (O' j x) +
            inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) (O' j) x (χe x)) =
          inner ℝ (LinearMap.adjoint (T x) (O' j x) +
            LinearMap.adjoint ((CovariantDerivative.leviCivitaConnection I M) (O' j) x).toLinearMap
              (V x)) (eᵢ x)
        rw [inner_add_left, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left,
          ContinuousLinearMap.coe_coe, hχex, real_inner_comm (O' j x)]
      have hdom : IntegrableOn (fun x ↦ 2 * C_fr ^ 2 *
          (hsNormSq_ng (T x) * C_O ^ 2 + C_O ^ 2 * ‖V x‖ ^ 2)) K₂M μ :=
        ((hT_hs_int.mul_const (C_O ^ 2)).add (hV_sq_int.const_mul (C_O ^ 2))).const_mul _
      refine ⟨hG_sm, hdom.mono' (hG_sm.norm.pow 2)
        ((ae_restrict_mem hK2M_c.measurableSet).mono fun x hx ↦ ?_)⟩
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
      let A₁ := LinearMap.adjoint (T x) (O' j x)
      let A₂ := LinearMap.adjoint
        ((CovariantDerivative.leviCivitaConnection I M) (O' j) x).toLinearMap (V x)
      have ha1 : ‖A₁‖ ^ 2 ≤ hsNormSq_ng (T x) * C_O ^ 2 :=
        (norm_adjoint_apply_sq_le_hsNormSq_ng (T x) (O' j x)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hCO_v x hx) 2)
            (hsNormSq_ng_nonneg _))
      have ha2 : ‖A₂‖ ^ 2 ≤ C_O ^ 2 * ‖V x‖ ^ 2 :=
        ((pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_clm_le _ (V x)) 2).trans
          (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (hCO_d x hx) (norm_nonneg _)) 2)).trans_eq (by ring)
      have hG_bd : ‖G_field j x‖ ^ 2 ≤ 2 * (hsNormSq_ng (T x) * C_O ^ 2 + C_O ^ 2 * ‖V x‖ ^ 2) := by
        have hsq : (‖A₁‖ + ‖A₂‖) ^ 2 ≤ 2 * (‖A₁‖ ^ 2 + ‖A₂‖ ^ 2) := by
          nlinarith [sq_nonneg (‖A₁‖ - ‖A₂‖)]
        exact ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A₁ A₂) 2).trans hsq).trans
          (by linarith)
      calc inner ℝ (G_field j x) (eᵢ x) ^ 2
          ≤ (‖G_field j x‖ * ‖eᵢ x‖) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ ≤ (‖G_field j x‖ * C_fr) ^ 2 := pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hCfr i x hx) (norm_nonneg _)) 2
        _ ≤ 2 * C_fr ^ 2 * (hsNormSq_ng (T x) * C_O ^ 2 + C_O ^ 2 * ‖V x‖ ^ 2) := by
            nlinarith [sq_nonneg C_fr]
    have hgM_int : ∀ i : Fin (d + 1), IntegrableOn (fun x ↦ inner ℝ (G_field j x)
          (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x)) K₂M μ := fun i ↦ by
      have hdom : IntegrableOn (fun x ↦ 1 + ‖inner ℝ (G_field j x)
            (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x)‖ ^ 2) K₂M μ :=
        (integrableOn_const (C := (1 : ℝ)) hK2M_c.measure_lt_top.ne).add (hgM_props i).2
      refine hdom.mono' (hgM_props i).1 (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|inner ℝ (G_field j x)
        (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x)| - 1),
        Real.norm_eq_abs (inner ℝ (G_field j x)
          (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x))]
    have huE_int : IntegrableOn (uE j) B₂ volume :=
      integrableOn_chartFromEuc hdim α isOpen_ball hK2c ball_subset_closedBall hK2t huM_int
    have hgE_int : ∀ i : Fin (d + 1), IntegrableOn (fun z ↦ gE j z i) B₂ volume := fun i ↦
      integrableOn_chartFromEuc hdim α isOpen_ball hK2c ball_subset_closedBall hK2t (hgM_int i)
    have huE_sq : IntegrableOn (fun z ↦ ‖uE j z‖ ^ 2) B₂ volume :=
      integrableOn_chartFromEuc hdim α isOpen_ball hK2c ball_subset_closedBall hK2t huM_sq_int
    have hgE_sq : ∀ i : Fin (d + 1), IntegrableOn (fun z ↦ ‖gE j z i‖ ^ 2) B₂ volume := fun i ↦
      integrableOn_chartFromEuc hdim α isOpen_ball hK2c ball_subset_closedBall hK2t (hgM_props i).2
    have : IsFiniteMeasure (volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have huE_lp : MemLp (uE j) 2 (volume.restrict (B₂ : Set _)) :=
      (memLp_two_iff_integrable_sq_norm huE_int.aestronglyMeasurable).mpr huE_sq
    have hgE_sm : AEStronglyMeasurable (gE j) (volume.restrict (B₂ : Set _)) :=
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp_aestronglyMeasurable
        (aemeasurable_pi_iff.mpr fun i ↦
          (hgE_int i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hgE_lp : MemLp (gE j) 2 (volume.restrict (B₂ : Set _)) := by
      refine (memLp_two_iff_integrable_sq_norm hgE_sm).mpr ?_
      have heq : (fun z ↦ ‖gE j z‖ ^ 2) = fun z ↦ ∑ i, ‖gE j z i‖ ^ 2 := funext fun z ↦ by
        rw [EuclideanSpace.norm_sq_eq]
      rw [heq]; exact integrable_finsetSum _ fun i _ ↦ hgE_sq i
    have hibp : ∀ i (φ : 𝓓(B₂, ℝ)),
        ∫ z, lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) * uE j z =
          -∫ z, (φ : _ → ℝ) z * gE j z i := fun i φ ↦ by
      obtain ⟨hKc_φ, hKU, hts, hXφ_cd, hdiv⟩ :=
        chartBallTestField_spec hdim α isOpen_ball hB2t i φ
      let X_φ := chartBallTestField I hdim α B₂ isOpen_ball i φ
      have hXφ_c : HasCompactSupport (β := E) X_φ := HasCompactSupport.of_support_subset_isCompact
        hKc_φ ((subset_tsupport (α := E) X_φ).trans hts)
      have hXφ_U2 : tsupport (α := E) X_φ ⊆ U₂ := hts.trans hKU
      have hXφ_Ω : tsupport (α := E) X_φ ⊆ Ω := hXφ_U2.trans hU2_Ω
      have hcov_ibp := (hT_ibp X_φ (O' j) hXφ_cd (hOcd _).1 hXφ_c hXφ_Ω).2.2
      have hzero_U2 : ∀ {F : M → ℝ}, (∀ x ∉ U₂, F x = 0) →
          ∫ x in Ω, F x ∂μ = ∫ x in U₂, F x ∂μ := fun {F} hFoff ↦ by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hFoff x fun h ↦ hx (hU2_Ω h),
          setIntegral_eq_integral_of_forall_compl_eq_zero hFoff]
      have hzero_Kφ : ∀ {F : M → ℝ}, (∀ x ∉ tsupport (α := E) X_φ, F x = 0) →
          IntegrableOn F K₂M μ → IntegrableOn F Ω μ := fun hFoff hFK ↦
        integrableOn_of_compact_zero_off hΩ hKc_φ
          (hFK.mono_set (hKU.trans hU2_K2M))
          (fun x hx ↦ hFoff x fun h ↦ hx (hts h))
      have hdiv_cont : Continuous (divergence I X_φ) :=
        (contMDiff_divergence (I := I) (n := 0) (m := (∞ : ℕ∞ω)) (k := (∞ : ℕ∞ω))
          (by simp) (by simp) (hXφ_cd.of_le (by simp))).continuous
      obtain ⟨C_d, hCd_nn, hCd⟩ := exists_nonneg_bound_on_compact hK2M_c hdiv_cont.continuousOn
      have hV_div_int : IntegrableOn (fun x ↦ inner ℝ (V x) (O' j x) * divergence I X_φ x) Ω μ :=
        hzero_Kφ (fun x hx ↦ by rw [divergence_eq_zero_of_notMem_tsupport I hx, mul_zero])
          ((huM_int.norm.mul_const C_d).mono'
            (huM_sm.mul hdiv_cont.aestronglyMeasurable)
            ((ae_restrict_mem hK2M_c.measurableSet).mono fun x hx ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hCd x hx) (abs_nonneg _)))
      let Y_φ : (x : M) → TangentSpace I x :=
        fun x ↦ (CovariantDerivative.leviCivitaConnection I M) (O' j) x (X_φ x)
      have hYφ_cd : ContMDiff I I.tangent ∞ (T% Y_φ) :=
        CovariantDerivative.contMDiff_apply (CovariantDerivative.leviCivitaConnection I M)
          hXφ_cd (hOcd _).1
      have hYφ_ts : tsupport (α := E) Y_φ ⊆ tsupport (α := E) X_φ := closure_minimal (fun x hx ↦ by
        by_contra hnot; apply hx; change Y_φ x = 0; dsimp only [Y_φ]
        have h0 : X_φ x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hnot
        rw [h0, map_zero]) (isClosed_tsupport _)
      have hYφ_c : HasCompactSupport (β := E) Y_φ :=
        hXφ_c.of_isClosed_subset (isClosed_tsupport (α := E) Y_φ) hYφ_ts
      obtain ⟨C_X, hCX_nn, hCX⟩ := exists_nonneg_bound_on_compact hK2M_c
        ((TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp
          hXφ_cd.continuous).continuousOn
      have hV_cov_int : IntegrableOn (fun x ↦ inner ℝ (V x) (Y_φ x)) Ω μ := by
        have hsm_Ω := (hT_ibp Y_φ Y_φ hYφ_cd hYφ_cd hYφ_c (hYφ_ts.trans hXφ_Ω)).1
        refine hzero_Kφ (fun x hx ↦ by
            have h0 : X_φ x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hx
            simp [Y_φ, h0]) ?_
        exact (integrableOn_inner_compact_of_V hK2M_c hV_sq_int
          (hsm_Ω.mono_measure (Measure.restrict_mono hK2M_Ω le_rfl))
          (mul_nonneg hCO_nn hCX_nn) fun x hx ↦ by
            have hcx := hCX x hx
            dsimp only [Function.comp_apply] at hcx
            rw [abs_of_nonneg (norm_nonneg _)] at hcx
            exact (((CovariantDerivative.leviCivitaConnection I M) (O' j) x).le_opNorm
              (X_φ x)).trans (mul_le_mul (hCO_d x hx) hcx (norm_nonneg _) hCO_nn)).1
      have hTX_int : IntegrableOn (fun x ↦ inner ℝ (T x (X_φ x)) (O' j x)) Ω μ := by
        have hsm_Ω := (hT_ibp X_φ (O' j) hXφ_cd (hOcd _).1 hXφ_c hXφ_Ω).2.1
        refine hzero_Kφ (fun x hx ↦ by
            have h0 : X_φ x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hx
            simp [h0]) ?_
        have hdom : IntegrableOn (fun x ↦ C_X * (1 + hsNormSq_ng (T x) * C_O ^ 2)) K₂M μ :=
          ((integrableOn_const (C := (1 : ℝ)) hK2M_c.measure_lt_top.ne).add
            (hT_hs_int.mul_const (C_O ^ 2))).const_mul C_X
        refine hdom.mono' (hsm_Ω.mono_measure (Measure.restrict_mono hK2M_Ω le_rfl))
          ((ae_restrict_mem hK2M_c.measurableSet).mono fun x hx ↦ ?_)
        rw [Real.norm_eq_abs, ← LinearMap.adjoint_inner_right]
        have ha : ‖LinearMap.adjoint (T x) (O' j x)‖ ^ 2 ≤ hsNormSq_ng (T x) * C_O ^ 2 :=
          (norm_adjoint_apply_sq_le_hsNormSq_ng (T x) (O' j x)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hCO_v x hx) 2)
              (hsNormSq_ng_nonneg _))
        have hle : ‖LinearMap.adjoint (T x) (O' j x)‖ ≤ 1 + hsNormSq_ng (T x) * C_O ^ 2 := by
          nlinarith [sq_nonneg (‖LinearMap.adjoint (T x) (O' j x)‖ - 1)]
        have hXx : ‖X_φ x‖ ≤ C_X := by
          have hcx := hCX x hx
          dsimp only [Function.comp_apply] at hcx
          rwa [abs_of_nonneg (norm_nonneg _)] at hcx
        calc |inner ℝ (X_φ x) (LinearMap.adjoint (T x) (O' j x))|
            ≤ ‖X_φ x‖ * ‖LinearMap.adjoint (T x) (O' j x)‖ := abs_real_inner_le_norm _ _
          _ ≤ C_X * (1 + hsNormSq_ng (T x) * C_O ^ 2) :=
              mul_le_mul hXx hle (norm_nonneg _) hCX_nn
      have hL_eq : ∫ x in Ω, inner ℝ (V x) (O' j x) * divergence I X_φ x ∂μ =
          ∫ z, lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) * uE j z := by
        rw [hzero_U2 (fun x hx ↦ by
            rw [divergence_eq_zero_of_notMem_tsupport I fun h ↦ hx (hXφ_U2 h), mul_zero]),
          hU2_eq, setIntegral_chartToEuc hdim α hU2ch hU2o.measurableSet, himg2]
        have hcongr : ∫ z in ball z₀ (2 * r), chartDensityCoord I hdim α z •
              (inner ℝ (V (chartFromEuc I hdim α z)) (O' j (chartFromEuc I hdim α z)) *
                divergence I X_φ (chartFromEuc I hdim α z)) =
            ∫ z in ball z₀ (2 * r),
              lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) * uE j z :=
          setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
            have hdiv_z : chartDensityCoord I hdim α z *
                divergence I X_φ (chartFromEuc I hdim α z) =
                lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) := hdiv z hz
            rw [smul_eq_mul]; dsimp only [uE]
            rw [mul_left_comm, hdiv_z, mul_comm]
        rw [hcongr]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball z₀ (2 * r)) fun z hz ↦ by
          have hev : (φ : _ → ℝ) =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport (φ : _ → ℝ)).isOpen_compl.mem_nhds
              (fun h ↦ hz (φ.tsupport_subset h))] with w hw
            exact image_eq_zero_of_notMem_tsupport hw
          rw [hev.lineDeriv_eq]; simp
      have hR_eq : ∫ x in Ω, (inner ℝ (T x (X_φ x)) (O' j x) + inner ℝ (V x) (Y_φ x)) ∂μ =
          ∫ z, (φ : _ → ℝ) z * gE j z i := by
        rw [hzero_U2 (fun x hx ↦ by
            have hX0 : X_φ x = 0 := image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hx (hXφ_U2 h)
            simp [Y_φ, hX0]),
          hU2_eq, setIntegral_chartToEuc hdim α hU2ch hU2o.measurableSet, himg2]
        have hcongr : ∫ z in ball z₀ (2 * r), chartDensityCoord I hdim α z •
              (inner ℝ (T (chartFromEuc I hdim α z) (X_φ (chartFromEuc I hdim α z)))
                  (O' j (chartFromEuc I hdim α z)) +
                inner ℝ (V (chartFromEuc I hdim α z)) (Y_φ (chartFromEuc I hdim α z))) =
            ∫ z in ball z₀ (2 * r), (φ : _ → ℝ) z * gE j z i :=
          setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
            let x := chartFromEuc I hdim α z
            have hxs : x ∈ (extChartAt I α).source := by
              rw [extChartAt_source]; exact chartFromEuc_mem_chart_source hdim (hB2t hz)
            have hρne : chartDensityCoord I hdim α z ≠ 0 :=
              (chartDensityCoord_pos hdim α (hB2t hz)).ne'
            have hX_val : X_φ x = ((φ : _ → ℝ) z / chartDensityCoord I hdim α z) •
                chartLocalFrame (I := I) α ((finCongr hdim).symm i) x := by
              dsimp only [X_φ]
              rw [chartBallTestField_apply_of_mem hdim α B₂.isOpen i φ hxs,
                chartToEuc_chartFromEuc hdim (hB2t hz), chartDensityCoord_def]
            rw [smul_eq_mul]; change chartDensityCoord I hdim α z *
              (inner ℝ (T x (X_φ x)) (O' j x) + inner ℝ (V x) (Y_φ x)) = (φ : _ → ℝ) z * gE j z i
            dsimp only [Y_φ]
            rw [hX_val, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
              ← mul_add, ← mul_assoc, mul_div_cancel₀ _ hρne]
            congr 1; dsimp only [gE, G_field]
            rw [inner_add_left, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left,
              ContinuousLinearMap.coe_coe, real_inner_comm (O' j x)]
        rw [hcongr]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball z₀ (2 * r)) fun z hz ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (φ.tsupport_subset h)), zero_mul]
      rw [← hL_eq, ← hR_eq, integral_add hTX_int hV_cov_int]
      rw [integral_add hV_cov_int hV_div_int] at hcov_ibp
      linarith
    have hweak := hasWeakFDerivOn_of_coord_ibp_euc huE_int hgE_int hibp
    refine ⟨TauCeti.W1p.mk (huE_lp.toLp _) (hgE_lp.toLp _)
      ((hweak.congr_ae huE_lp.coeFn_toLp.symm).congr_ae_deriv
        (hgE_lp.coeFn_toLp.mono fun _ h ↦ congrArg (innerSL ℝ) h.symm)),
      ?_, ?_⟩
    · rw [TauCeti.W1p.value_mk]; exact huE_lp.coeFn_toLp
    · rw [TauCeti.W1p.gradient_mk]; exact hgE_lp.coeFn_toLp
  choose w hw_val hw_grad using hw_exists
  have hsqrt := hasWeakFDerivOn_sqrt_sum_sq hr w
  have hu_ae :
      (fun z ↦ Real.sqrt (∑ j, TauCeti.W1p.value (w j) z ^ 2)) =ᵐ[volume.restrict (B₁ : Set _)]
      fun z ↦ ‖V (chartFromEuc I hdim α z)‖ := by
    filter_upwards [ae_all_iff.mpr fun j ↦ ae_restrict_of_ae_restrict_of_subset hB12 (hw_val j),
      ae_restrict_mem B₁.isOpen.measurableSet] with z hz hzB
    have hmemW : chartFromEuc I hdim α z ∈ Wc :=
      hU1_Wc (by rw [hU1_eq, ← hfrom1]; exact ⟨z, hzB, rfl⟩)
    obtain ⟨b, hb⟩ := hOorth (chartFromEuc I hdim α z) hmemW
    let b' := b.reindex (finCongr hdim)
    have hsum : ∑ j, TauCeti.W1p.value (w j) z ^ 2 = ‖V (chartFromEuc I hdim α z)‖ ^ 2 := by
      calc ∑ j, TauCeti.W1p.value (w j) z ^ 2
          = ∑ j, inner ℝ (b' j) (V (chartFromEuc I hdim α z)) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hz j, real_inner_comm]; dsimp only [uE, b', O']
              rw [OrthonormalBasis.reindex_apply, hb]
        _ = ‖V (chartFromEuc I hdim α z)‖ ^ 2 := b'.sum_sq_inner_right _
    rw [hsum, Real.sqrt_sq (norm_nonneg _)]
  let G₁ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun z ↦ WithLp.toLp 2 fun i ↦
      inner ℝ (g (chartFromEuc I hdim α z))
        (chartLocalFrame (I := I) α ((finCongr hdim).symm i) (chartFromEuc I hdim α z))
  have hg_ae : (fun z ↦ innerSL ℝ (if (∑ j, TauCeti.W1p.value (w j) z ^ 2) = 0 then 0
        else (Real.sqrt (∑ j, TauCeti.W1p.value (w j) z ^ 2))⁻¹ •
          ∑ j, TauCeti.W1p.value (w j) z • TauCeti.W1p.gradient (w j) z))
      =ᵐ[volume.restrict (B₁ : Set _)] fun z ↦ innerSL ℝ (G₁ z) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ ae_restrict_of_ae_restrict_of_subset hB12 (hw_val j),
      ae_all_iff.mpr fun j ↦ ae_restrict_of_ae_restrict_of_subset hB12 (hw_grad j),
      ae_restrict_mem B₁.isOpen.measurableSet] with z hzv hzg hzB
    congr 1; ext i
    let x := chartFromEuc I hdim α z
    have hmemW : x ∈ Wc := hU1_Wc (by dsimp only [x]; rw [hU1_eq, ← hfrom1]; exact ⟨z, hzB, rfl⟩)
    obtain ⟨b, hb⟩ := hOorth x hmemW
    let b' := b.reindex (finCongr hdim)
    have hsum : ∑ j, TauCeti.W1p.value (w j) z ^ 2 = ‖V x‖ ^ 2 := by
      calc ∑ j, TauCeti.W1p.value (w j) z ^ 2
          = ∑ j, inner ℝ (b' j) (V x) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
              rw [hzv j, real_inner_comm]; dsimp only [uE, b', O', x]
              rw [OrthonormalBasis.reindex_apply, hb]
        _ = ‖V x‖ ^ 2 := b'.sum_sq_inner_right _
    rw [hsum]
    by_cases hV0 : V x = 0
    · simp [hV0, g, G₁, x, normGradField_eq_zero]
    · have hsq_ne : ‖V x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hV0)
      rw [ite_eq_right_iff.mpr fun h ↦ (hsq_ne h).elim, Real.sqrt_sq (norm_nonneg _)]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hcoord : ∑ j, TauCeti.W1p.value (w j) z * TauCeti.W1p.gradient (w j) z i =
          inner ℝ (LinearMap.adjoint (T x) (V x))
            (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x) := by
        let eᵢ := chartLocalFrame (I := I) α ((finCongr hdim).symm i) x
        have hrew : ∑ j, TauCeti.W1p.value (w j) z * TauCeti.W1p.gradient (w j) z i =
            (∑ j, inner ℝ (V x) (O' j x) * inner ℝ (T x eᵢ) (O' j x)) +
              ∑ j, inner ℝ (V x) (O' j x) *
                inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) (O' j) x eᵢ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hzv j, hzg j]
          change inner ℝ (V x) (O' j x) *
              inner ℝ (G_field j x) eᵢ = _
          dsimp only [G_field]
          rw [inner_add_left, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left,
            ContinuousLinearMap.coe_coe, real_inner_comm (O' j x), real_inner_comm (O' j x),
            mul_add]
        have hskew := orthonormal_frame_cov_skew_zero hWc
          (fun j ↦ (hOcd ((finCongr hdim).symm j)).1)
          (fun y hy ↦ let ⟨by_, hby⟩ := hOorth y hy; ⟨by_.reindex (finCongr hdim),
            fun j ↦ by simp [OrthonormalBasis.reindex_apply, hby]⟩)
          V hmemW eᵢ
        have hpars : ∑ j, inner ℝ (V x) (O' j x) * inner ℝ (T x eᵢ) (O' j x) =
            inner ℝ (V x) (T x eᵢ) := by
          simpa only [b', OrthonormalBasis.reindex_apply, hb, real_inner_comm] using
            b'.sum_inner_mul_inner (V x) (T x eᵢ)
        rw [hrew, hskew, add_zero, hpars, ← LinearMap.adjoint_inner_left]
      rw [hcoord]; dsimp only [G₁, g, x]
      rw [normGradField_apply_of_ne (I := I) V T hV0, real_inner_smul_left]
  have hweak_norm := (hsqrt.congr_ae hu_ae).congr_ae_deriv hg_ae
  let T_triv := trivializationAt E (TangentSpace I) α
  let b_E := Module.finBasis ℝ E
  let K_X := chartToEuc I hdim α '' tsupport (α := E) X
  have hts_src : tsupport (α := E) X ⊆ (chartAt H α).source := by
    rw [← extChartAt_source (I := I)]; exact hXsub.trans inter_subset_left
  have hKX_c : IsCompact K_X := hXc.isCompact.image_of_continuousOn
    ((contMDiffOn_chartToEuc hdim α).continuousOn.mono hts_src)
  have hKX_B1 : K_X ⊆ (B₁ : Set _) := by rintro _ ⟨x, hx, rfl⟩; exact (hXsub hx).2
  let φ_raw : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun i z ↦
    if z ∈ (B₁ : Set _) then chartDensityCoord I hdim α z *
      T_triv.localFrameCoeff I b_E ((finCongr hdim).symm i)
        (chartFromEuc I hdim α z) (X (chartFromEuc I hdim α z))
    else 0
  have hφ_off : ∀ i z, z ∉ K_X → φ_raw i z = 0 := fun i z hz ↦ by
    dsimp only [φ_raw]; split_ifs with hzB
    · have hxm : chartFromEuc I hdim α z ∉ tsupport (α := E) X := fun hm ↦
        hz ⟨chartFromEuc I hdim α z, hm, chartToEuc_chartFromEuc hdim (hB1t hzB)⟩
      have hX0 : X (chartFromEuc I hdim α z) = 0 :=
        image_eq_zero_of_notMem_tsupport (α := E) hxm
      simp [hX0]
    · rfl
  have hφ_cd : ∀ i : Fin (d + 1), ContDiff ℝ ∞ (φ_raw i) := fun i ↦ by
    have hψ_on : ContDiffOn ℝ ∞ (fun z ↦ chartDensityCoord I hdim α z *
        T_triv.localFrameCoeff I b_E ((finCongr hdim).symm i)
          (chartFromEuc I hdim α z) (X (chartFromEuc I hdim α z))) (B₁ : Set _) := by
      have hU1_base : MapsTo id U₁ T_triv.baseSet := fun y hy ↦ by
        dsimp only [T_triv]; rw [TangentBundle.trivializationAt_baseSet]; exact hU1ch hy
      have hX_triv : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun y ↦ (T_triv ⟨y, X y⟩).2) U₁ :=
        ((T_triv.contMDiffOn_iff (fun y hy ↦ T_triv.mem_source.mpr (hU1_base hy))).1
          (hX.contMDiffOn (s := U₁))).2
      have hX_coord : ContMDiffOn I 𝓘(ℝ) ∞
          (fun y ↦ T_triv.localFrameCoeff I b_E ((finCongr hdim).symm i) y (X y)) U₁ :=
        ((b_E.coord ((finCongr hdim).symm i)).toContinuousLinearMap.contMDiff.comp_contMDiffOn
          hX_triv).congr fun y hy ↦ by
            have hyb : y ∈ T_triv.baseSet := hU1_base hy
            rw [Bundle.Trivialization.localFrameCoeff_eq_coeff (I := I) (b := b_E)
              (s := X) (i := (finCongr hdim).symm i) T_triv hyb]
            rfl
      exact ((contDiffOn_chartDensityCoord hdim α).mono hB1t).mul
        (contMDiffOn_iff_contDiffOn.mp (hX_coord.comp ((contMDiffOn_chartFromEuc hdim α).mono hB1t)
          fun z hz ↦ by rw [hU1_eq, ← hfrom1]; exact ⟨z, hz, rfl⟩))
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ (B₁ : Set _)
    · exact (hψ_on.contDiffAt (B₁.isOpen.mem_nhds hz)).congr_of_eventuallyEq
        (eventually_of_mem (B₁.isOpen.mem_nhds hz) fun w hw ↦ by simp only [φ_raw, hw, ↓reduceIte])
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKX_c.isClosed.isOpen_compl.mem_nhds fun h ↦ hz (hKX_B1 h)] with w hw
      exact hφ_off i w hw
  let φ_tf : Fin (d + 1) → 𝓓(B₁, ℝ) := fun i ↦
    ⟨φ_raw i, hφ_cd i, HasCompactSupport.of_support_subset_isCompact hKX_c fun z hz ↦ by
        by_contra hnot; exact hz (hφ_off i z hnot),
      (closure_minimal (fun z hz ↦ by by_contra hnot; exact hz (hφ_off i z hnot))
        hKX_c.isClosed).trans hKX_B1⟩
  have hibp_i : ∀ i : Fin (d + 1),
      ∫ z, lineDeriv ℝ (φ_tf i : _ → ℝ) z (EuclideanSpace.single i 1) *
          ‖V (chartFromEuc I hdim α z)‖ =
        -∫ z, (φ_tf i : _ → ℝ) z * G₁ z i := fun i ↦ by
    have hld := ((TauCeti.hasWeakFDerivOn_iff.mp hweak_norm)
      (EuclideanSpace.single i 1)).integral_lineDeriv_smul_eq_neg_integral_smul (φ_tf i)
    simpa only [innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul,
      starRingEnd_apply, star_trivial, one_mul] using hld
  have hv_K2M_int : IntegrableOn (fun x ↦ ‖V x‖) K₂M μ :=
    ((integrableOn_const (C := (1 : ℝ)) hK2M_c.measure_lt_top.ne).add hV_sq_int).mono'
      (hT_V.mono_measure (Measure.restrict_mono hK2M_Ω le_rfl))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
        nlinarith [sq_nonneg (‖V x‖ - 1)])
  have hvE_int : IntegrableOn (fun z ↦ ‖V (chartFromEuc I hdim α z)‖) B₁ volume :=
    (integrableOn_chartFromEuc hdim α isOpen_ball hK2c ball_subset_closedBall hK2t
      hv_K2M_int).mono_set hB12
  have hG1_int : ∀ i : Fin (d + 1), IntegrableOn (fun z ↦ G₁ z i) B₁ volume := fun i ↦ by
    obtain ⟨hχe_cd, -, -, hχe_one⟩ := hχe_props i
    let eᵢ := chartLocalFrame (I := I) α ((finCongr hdim).symm i)
    let χe : (x : M) → TangentSpace I x :=
      fun x ↦ if x ∈ (extChartAt I α).source then χ x • eᵢ x else 0
    have hadj_sm : AEStronglyMeasurable (fun x ↦ inner ℝ (LinearMap.adjoint (T x) (V x)) (eᵢ x))
        (μ.restrict K₂M) := by
      have hsum : AEStronglyMeasurable (fun x ↦ ∑ j, inner ℝ (V x) (O' j x) *
          inner ℝ (T x (χe x)) (O' j x)) (μ.restrict K₂M) :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (((hT_ibp (O' j) (O' j) (hOcd _).1 (hOcd _).1 (hOcd _).2.1
            (hOcd _).2.2).1).mono_measure (Measure.restrict_mono hK2M_Ω le_rfl)).mul
            ((aestronglyMeasurable_inner_cov hΩ hT hχe_cd (hOcd _).1).mono_measure
              (Measure.restrict_mono hK2M_Ω le_rfl))
      refine hsum.congr ((ae_restrict_mem hK2M_c.measurableSet).mono fun x hx ↦ ?_)
      obtain ⟨b, hb⟩ := hOorth x (hK2W (by simpa only [K₂M] using hx))
      let b' := b.reindex (finCongr hdim)
      have hχex : χe x = eᵢ x := hχe_one x hx
      dsimp only
      rw [hχex, LinearMap.adjoint_inner_left]
      simpa only [b', O', OrthonormalBasis.reindex_apply, hb, real_inner_comm] using
        b'.sum_inner_mul_inner (V x) (T x (eᵢ x))
    have hg_sm : AEStronglyMeasurable (fun x ↦ inner ℝ (g x) (eᵢ x)) (μ.restrict K₂M) :=
      ((hT_V.mono_measure (Measure.restrict_mono hK2M_Ω le_rfl)).inv₀.mul hadj_sm).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only [g]
          by_cases h0 : V x = 0
          · simp [normGradField_eq_zero, h0]
          · rw [normGradField_apply_of_ne (I := I) V T h0, real_inner_smul_left]; rfl)
    have hg_K2M : IntegrableOn (fun x ↦ inner ℝ (g x) (eᵢ x)) K₂M μ := by
      have hdom : IntegrableOn (fun x ↦ C_fr * (1 + hsNormSq_ng (T x))) K₂M μ :=
        ((integrableOn_const (C := (1 : ℝ)) hK2M_c.measure_lt_top.ne).add hT_hs_int).const_mul C_fr
      refine hdom.mono' hg_sm ((ae_restrict_mem hK2M_c.measurableSet).mono fun x hx ↦ ?_)
      rw [Real.norm_eq_abs]
      have hg_le : ‖g x‖ ^ 2 ≤ hsNormSq_ng (T x) := by
        dsimp only [g]
        by_cases h0 : V x = 0
        · simp [normGradField_eq_zero, h0, hsNormSq_ng_nonneg]
        · have hpos : 0 < ‖V x‖ := norm_pos_iff.mpr h0
          rw [normGradField_apply_of_ne (I := I) V T h0, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hpos, mul_pow, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hpos), mul_comm]
          exact norm_adjoint_apply_sq_le_hsNormSq_ng (T x) (V x)
      have hgle1 : ‖g x‖ ≤ 1 + hsNormSq_ng (T x) := by nlinarith [sq_nonneg (‖g x‖ - 1)]
      calc |inner ℝ (g x) (eᵢ x)| ≤ ‖g x‖ * ‖eᵢ x‖ := abs_real_inner_le_norm _ _
        _ ≤ (1 + hsNormSq_ng (T x)) * C_fr :=
            mul_le_mul hgle1 (hCfr i x hx) (norm_nonneg _) (by linarith [hsNormSq_ng_nonneg (T x)])
        _ = C_fr * (1 + hsNormSq_ng (T x)) := mul_comm _ _
    exact (integrableOn_chartFromEuc hdim α isOpen_ball hK2c ball_subset_closedBall hK2t
      hg_K2M).mono_set hB12
  have hsum_ld : ∑ i : Fin (d + 1),
      ∫ z, lineDeriv ℝ (φ_tf i : _ → ℝ) z (EuclideanSpace.single i 1) *
        ‖V (chartFromEuc I hdim α z)‖ =
      ∫ x in Ω, ‖V x‖ * divergence I X x ∂μ := by
    have hpt_z : ∀ z ∈ (B₁ : Set _),
        ∑ i : Fin (d + 1), lineDeriv ℝ (φ_tf i : _ → ℝ) z (EuclideanSpace.single i 1) =
          chartDensityCoord I hdim α z *
            divergence I X (chartFromEuc I hdim α z) := fun z hz ↦ by
      let x := chartFromEuc I hdim α z
      have hxs : x ∈ (extChartAt I α).source := by
        rw [extChartAt_source]; exact chartFromEuc_mem_chart_source hdim (hB1t hz)
      have hxb : x ∈ T_triv.baseSet := by
        dsimp only [T_triv]
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
        exact hxs
      rw [chartDensityCoord_def]
      change _ = TauCeti.chartVolumeDensity (I := I) α x * divergence I X x
      rw [TauCeti.chartVolumeDensity_mul_divergence α hxb ((hX x).mdifferentiableAt (by simp)),
        ← (finCongr hdim).symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hxU1 : x ∈ U₁ := by
        rw [hU1_eq, ← hfrom1]; exact ⟨z, hz, rfl⟩
      have hev : (fun y ↦ TauCeti.chartVolumeDensity (I := I) α y *
          T_triv.localFrameCoeff I b_E ((finCongr hdim).symm i) y (X y)) =ᶠ[𝓝 x]
          (φ_tf i : _ → ℝ) ∘ chartToEuc I hdim α := by
        filter_upwards [hU1o.mem_nhds (hU1_eq ▸ hxU1)] with y hy
        change _ = if chartToEuc I hdim α y ∈ (B₁ : Set _) then _ else _
        have hyB : chartToEuc I hdim α y ∈ (B₁ : Set _) := hy.2
        simp only [hyB, ↓reduceIte]
        rw [chartDensityCoord_def, chartFromEuc_chartToEuc hdim (hU1ch hy)]
      rw [hev.mvfderiv_eq, mvfderiv_chartLocalFrame_chartFromEuc hdim α (hU1ch (hU1_eq ▸ hxU1))
        (((φ_tf i).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_chartToEuc hdim α)).contMDiffAt
        ((chartAt H α).open_source.mem_nhds (hU1ch (hU1_eq ▸ hxU1)))
        |>.mdifferentiableAt (by simp)) i, chartToEuc_chartFromEuc hdim (hB1t hz)]
      have hev_E : ((fun y ↦ (φ_tf i : _ → ℝ) (chartToEuc I hdim α y)) ∘ chartFromEuc I hdim α)
          =ᶠ[𝓝 z] (φ_tf i : _ → ℝ) := by
        filter_upwards [(isOpen_chartTarget hdim α).mem_nhds (hB1t hz)] with w hw
        change (φ_tf i : _ → ℝ) (chartToEuc I hdim α (chartFromEuc I hdim α w)) = _
        rw [chartToEuc_chartFromEuc hdim hw]
      rw [((φ_tf i).contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv, ← hev_E.fderiv_eq]
      rfl
    have hint_ld : ∀ i : Fin (d + 1),
        Integrable (fun z ↦ lineDeriv ℝ (φ_tf i : _ → ℝ) z (EuclideanSpace.single i 1) *
          ‖V (chartFromEuc I hdim α z)‖) := fun i ↦
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hvE_int.locallyIntegrableOn
        (φ_tf i) (EuclideanSpace.single i 1)).congr (Eventually.of_forall fun _ ↦ smul_eq_mul _ _)
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_ld i,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (B₁ : Set _)) fun z hz ↦ by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hev : (φ_tf i : _ → ℝ) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport (φ_tf i : _ → ℝ)).isOpen_compl.mem_nhds
            fun h ↦ hz ((φ_tf i).tsupport_subset h)] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        rw [hev.lineDeriv_eq]; simp]
    have hcongr : ∫ z in (B₁ : Set _),
          ∑ i : Fin (d + 1), lineDeriv ℝ (φ_tf i : _ → ℝ) z (EuclideanSpace.single i 1) *
            ‖V (chartFromEuc I hdim α z)‖ =
        ∫ z in ball z₀ r, chartDensityCoord I hdim α z •
          (‖V (chartFromEuc I hdim α z)‖ * divergence I X (chartFromEuc I hdim α z)) :=
      setIntegral_congr_fun B₁.isOpen.measurableSet fun z hz ↦ by
        rw [← Finset.sum_mul, hpt_z z hz, smul_eq_mul]; ring
    rw [hcongr, ← himg1,
      ← setIntegral_chartToEuc hdim α hU1ch hU1o.measurableSet (fun x ↦ ‖V x‖ * divergence I X x),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := (extChartAt I α).source ∩
        chartToEuc I hdim α ⁻¹' ball z₀ r) fun x hx ↦ by
        rw [divergence_eq_zero_of_notMem_tsupport I fun h ↦ hx (hXsub h), mul_zero],
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
        rw [divergence_eq_zero_of_notMem_tsupport I fun h ↦ hx (hU1_Ω (hU1_eq.symm ▸ hXsub h)),
          mul_zero]]
  have hint_R : ∀ i : Fin (d + 1), Integrable (fun z ↦ (φ_tf i : _ → ℝ) z * G₁ z i) := fun i ↦
    ((hG1_int i).locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
      (φ_tf i).contDiff.continuous (φ_tf i).hasCompactSupport (φ_tf i).tsupport_subset).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hsum_R : ∑ i : Fin (d + 1), ∫ z, (φ_tf i : _ → ℝ) z * G₁ z i =
      ∫ x in Ω, inner ℝ (g x) (X x) ∂μ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_R i,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (B₁ : Set _)) fun z hz ↦ by
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz ((φ_tf i).tsupport_subset h), zero_mul]]
    have hcongr : ∫ z in (B₁ : Set _), ∑ i : Fin (d + 1), (φ_tf i : _ → ℝ) z * G₁ z i =
        ∫ z in ball z₀ r, chartDensityCoord I hdim α z •
          inner ℝ (g (chartFromEuc I hdim α z)) (X (chartFromEuc I hdim α z)) :=
      setIntegral_congr_fun B₁.isOpen.measurableSet fun z hz ↦ by
        let x := chartFromEuc I hdim α z
        have hxs : x ∈ (extChartAt I α).source := by
          rw [extChartAt_source]; exact chartFromEuc_mem_chart_source hdim (hB1t hz)
        have hxb : x ∈ T_triv.baseSet := by
          dsimp only [T_triv]
          rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]; exact hxs
        calc ∑ i : Fin (d + 1), (φ_tf i : _ → ℝ) z * G₁ z i
            = ∑ i : Fin (d + 1), chartDensityCoord I hdim α z *
                (T_triv.localFrameCoeff I b_E ((finCongr hdim).symm i) x (X x) * G₁ z i) :=
              Finset.sum_congr rfl fun i _ ↦ by
                have hzB : z ∈ (B₁ : Set _) := hz
                change (if z ∈ (B₁ : Set _) then _ else 0) * G₁ z i = _
                simp only [hzB, ↓reduceIte, mul_assoc]; rfl
          _ = chartDensityCoord I hdim α z *
                ∑ k : Fin (Module.finrank ℝ E), T_triv.localFrameCoeff I b_E k x (X x) *
                  inner ℝ (g x) (chartLocalFrame (I := I) α k x) := by
              rw [← Finset.mul_sum]
              refine congrArg (chartDensityCoord I hdim α z * ·) ?_
              dsimp only [G₁, x]
              exact Equiv.sum_comp (finCongr hdim).symm
                (fun k ↦ T_triv.localFrameCoeff I b_E k x (X x) *
                  inner ℝ (g x) (chartLocalFrame (I := I) α k x))
          _ = chartDensityCoord I hdim α z • inner ℝ (g x) (X x) := by
              rw [smul_eq_mul]; refine congrArg (chartDensityCoord I hdim α z * ·) ?_
              have hXexp := b_E.eq_sum_repr_continuousLinearMapAt_smul_localFrame hxb (X x)
              conv_rhs => rw [hXexp, inner_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by
                rw [real_inner_smul_right,
                  Bundle.Trivialization.localFrameCoeff_eq_coeff (I := I) T_triv hxb,
                  chartLocalFrame_def, T_triv.continuousLinearMapAt_apply_of_mem (R := ℝ) hxb (X x)]
    rw [hcongr, ← himg1,
      ← setIntegral_chartToEuc hdim α hU1ch hU1o.measurableSet (fun x ↦ inner ℝ (g x) (X x)),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := (extChartAt I α).source ∩
        chartToEuc I hdim α ⁻¹' ball z₀ r) fun x hx ↦ by
        have hX0 : X x = 0 := image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hx (hXsub h)
        rw [hX0, inner_zero_right],
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
        have hX0 : X x = 0 :=
          image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hx (hU1_Ω (hU1_eq.symm ▸ hXsub h))
        rw [hX0, inner_zero_right]]
  have hcomb : ∑ i : Fin (d + 1),
      ∫ z, lineDeriv ℝ (φ_tf i : _ → ℝ) z (EuclideanSpace.single i 1) *
        ‖V (chartFromEuc I hdim α z)‖ =
      -∑ i : Fin (d + 1), ∫ z, (φ_tf i : _ → ℝ) z * G₁ z i := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hibp_i i
  rw [hsum_ld, hsum_R] at hcomb; exact hcomb

/-- **Norm gradient theorem for $W^{1,2}_{\mathrm{loc}}(\Omega)$ vector fields**: if a tangent
vector field $V$ on an open subset $\Omega \subseteq M$ admits a local weak
$W^{1,2}_{\mathrm{loc}}(\Omega)$ covariant derivative $T$, then its pointwise norm
$x \mapsto \lVert V(x)\rVert$ belongs to $W^{1,2}_{\mathrm{loc}}(\Omega)$. -/
theorem HasLocalWeakCovariantDerivL2.norm_hasLocalWeakMGradientL2
    {Ω : Set M} (hΩ : IsOpen Ω) {V : (x : M) → TangentSpace I x}
    {T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : HasLocalWeakCovariantDerivL2 I Ω V T) :
    ∃ g : (x : M) → TangentSpace I x,
      HasLocalWeakMGradientLp I 2 Ω (fun x ↦ ‖V x‖) g := by
  classical
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | hdim_pos
  · have hV0 : ∀ x, V x = 0 := fun x ↦ by
      have hsubE : Subsingleton E := (Module.finrank_eq_zero_iff_of_free ℝ E).mp hdim0
      have e := (trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x
        (by simp [TangentBundle.trivializationAt_baseSet, mem_chart_source])
      exact e.injective (Subsingleton.elim _ _)
    refine ⟨0, ?_⟩
    simpa [hV0] using HasLocalWeakMGradientLp.of_contMDiffOn_one (I := I)
      (by positivity : (0 : ℝ) ≤ 2) hΩ (contMDiffOn_const (c := (0 : ℝ)))
  obtain ⟨d, hdim⟩ : ∃ d : ℕ, Module.finrank ℝ E = d + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  let g : (x : M) → TangentSpace I x := normGradField (I := I) V T
  refine ⟨g, ?_⟩
  let μ := TauCeti.riemannianVolume I M
  rcases (hasLocalWeakCovariantDerivL2_def I Ω V T).mp hT with ⟨hT_V, -, hT_loc, -⟩
  obtain ⟨t_cov, W_cov, O_cov, htc, hcov_eq, hW_spec⟩ :=
    exists_countable_smooth_orthonormal_cover (I := I) hΩ
  have hg_inner_meas : ∀ X : (x : M) → TangentSpace I x, ContMDiff I I.tangent ∞ (T% X) →
      AEStronglyMeasurable (fun x ↦ inner ℝ (g x) (X x)) (μ.restrict Ω) := fun X hX ↦
    aestronglyMeasurable_inner_normGrad hΩ hT t_cov W_cov O_cov htc hcov_eq hW_spec hX
  have hg_norm_meas : AEStronglyMeasurable (fun x ↦ ‖g x‖) (μ.restrict Ω) := by
    let _ := htc.to_subtype
    rw [hcov_eq, biUnion_eq_iUnion, aestronglyMeasurable_iUnion_iff]
    rintro ⟨c, hc⟩
    have hWΩ := (hW_spec c hc).2.1
    have hsum : AEStronglyMeasurable
        (fun x ↦ Real.sqrt (∑ i, inner ℝ (g x) (O_cov c i x) ^ 2))
        (μ.restrict (W_cov c)) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          ((hg_inner_meas (O_cov c i) ((hW_spec c hc).2.2.1 i).1).mono_measure
            (Measure.restrict_mono hWΩ le_rfl)).pow 2)
    refine hsum.congr ((ae_restrict_mem (hW_spec c hc).1.measurableSet).mono fun x hx ↦ ?_)
    obtain ⟨b, hb⟩ := (hW_spec c hc).2.2.2 x hx
    have hsq : ∑ i, inner ℝ (g x) (O_cov c i x) ^ 2 = ‖g x‖ ^ 2 := by
      simpa only [hb, real_inner_comm] using b.sum_sq_inner_right (g x)
    dsimp only; rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  have hg_norm_le : ∀ x, ‖g x‖ ^ 2 ≤ hsNormSq_ng (T x) := fun x ↦ by
    dsimp only [g]
    by_cases h0 : V x = 0
    · rw [normGradField_eq_zero (I := I) V T h0, norm_zero, sq, mul_zero]
      exact hsNormSq_ng_nonneg (T x)
    · have hpos : 0 < ‖V x‖ := norm_pos_iff.mpr h0
      rw [normGradField_apply_of_ne (I := I) V T h0, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hpos, mul_pow, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hpos), mul_comm]
      exact norm_adjoint_apply_sq_le_hsNormSq_ng (T x) (V x)
  have hcomp_lp : ∀ K ⊆ Ω, IsCompact K →
      IntegrableOn (fun x ↦ |‖V x‖| ^ (2 : ℝ)) K μ ∧
        IntegrableOn (fun x ↦ ‖g x‖ ^ (2 : ℝ)) K μ := fun K hKΩ hKc ↦ by
    have hV2 : IntegrableOn (fun x ↦ |‖V x‖| ^ (2 : ℝ)) K μ := by
      simpa [abs_norm] using (hT_loc K hKΩ hKc).1
    have hg2 : IntegrableOn (fun x ↦ ‖g x‖ ^ (2 : ℝ)) K μ := by
      have hmeas : AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ (2 : ℝ)) (μ.restrict K) :=
        ((hg_norm_meas.mono_measure (Measure.restrict_mono hKΩ le_rfl)).pow 2).congr
          (Eventually.of_forall fun x ↦ by simp)
      refine (hT_loc K hKΩ hKc).2.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
      change ‖‖g x‖ ^ (2 : ℝ)‖ ≤ _
      rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)]
      exact hg_norm_le x
    exact ⟨hV2, hg2⟩
  refine (hasLocalWeakMGradientLp_def I 2 Ω (fun x ↦ ‖V x‖) g).mpr
    ⟨hT_V, hg_norm_meas, hcomp_lp, fun X hX hXc hXsub ↦ ?_⟩
  refine ⟨hg_inner_meas X hX, ?_⟩
  let _ := I.locallyCompactSpace
  let _ := ChartedSpace.locallyCompactSpace H M
  have hpt : ∀ a : M, ∃ (c : M) (z₀ : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ),
      a ∈ tsupport (α := E) X → c ∈ t_cov ∧ 0 < r ∧
        closedBall z₀ (2 * r) ⊆ chartTarget I hdim a ∧
        chartFromEuc I hdim a '' closedBall z₀ (2 * r) ⊆ W_cov c ∧
        a ∈ (extChartAt I a).source ∩ chartToEuc I hdim a ⁻¹' ball z₀ r := fun a ↦ by
    by_cases ha : a ∈ tsupport (α := E) X
    · have haΩ : a ∈ Ω := hXsub ha
      obtain ⟨c, hct, haW⟩ := Set.mem_iUnion₂.mp (hcov_eq ▸ haΩ)
      have ha_ch : a ∈ (chartAt H a).source := mem_chart_source H a
      have ha_src : a ∈ (extChartAt I a).source := by rwa [extChartAt_source (I := I)]
      let z₀ := chartToEuc I hdim a a
      have hz₀_t : z₀ ∈ chartTarget I hdim a := chartToEuc_mem_chartTarget hdim ha_ch
      have hcont : ContinuousAt (chartFromEuc I hdim a) z₀ :=
        (contMDiffOn_chartFromEuc hdim a).continuousOn.continuousAt
          ((isOpen_chartTarget hdim a).mem_nhds hz₀_t)
      have hnhds : chartTarget I hdim a ∩ chartFromEuc I hdim a ⁻¹' W_cov c ∈ 𝓝 z₀ :=
        Filter.inter_mem ((isOpen_chartTarget hdim a).mem_nhds hz₀_t)
          (hcont.preimage_mem_nhds <| by
            simpa only [mem_preimage, z₀, chartFromEuc_chartToEuc hdim ha_ch] using
              (hW_spec c hct).1.mem_nhds haW)
      obtain ⟨s, hspos, hs_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      let r := s / 3
      have hr : 0 < r := by positivity
      have hcb_ball : closedBall z₀ (2 * r) ⊆ ball z₀ s :=
        closedBall_subset_ball (by dsimp only [r]; linarith)
      refine ⟨c, z₀, r, fun _ ↦ ⟨hct, hr, (hcb_ball.trans hs_sub).trans inter_subset_left,
        image_subset_iff.mpr ((hcb_ball.trans hs_sub).trans inter_subset_right),
        ⟨ha_src, mem_ball_self hr⟩⟩⟩
    · refine ⟨a, 0, 1, fun h ↦ (ha h).elim⟩
  choose c_pt z_pt r_pt hpt_spec using hpt
  let U_pt : M → Set M := fun a ↦ if a ∈ tsupport (α := E) X then
    (extChartAt I a).source ∩ chartToEuc I hdim a ⁻¹' ball (z_pt a) (r_pt a) else ∅
  have hU_open : ∀ a ∈ tsupport (α := E) X, IsOpen (U_pt a) := fun a ha ↦ by
    simp only [U_pt, ha, ↓reduceIte]
    exact (chartU_props hdim a isOpen_ball
      ((ball_subset_ball (by linarith [(hpt_spec a ha).2.1])).trans
        (ball_subset_closedBall.trans (hpt_spec a ha).2.2.1))).1
  have hU_mem : ∀ a ∈ tsupport (α := E) X, a ∈ U_pt a := fun a ha ↦ by
    simp only [U_pt, ha, ↓reduceIte]; exact (hpt_spec a ha).2.2.2.2
  obtain ⟨s, hs_sub, hs_cov⟩ := hXc.isCompact.elim_finite_subcover_image
    (fun a ha ↦ hU_open a ha) (fun a ha ↦ Set.mem_biUnion ha (hU_mem a ha))
  have hs_fin : ∀ t : Finset M, (∀ a ∈ t, a ∈ tsupport (α := E) X) →
      ∀ (Y : (x : M) → TangentSpace I x), ContMDiff I I.tangent ∞ (T% Y) →
      HasCompactSupport (β := E) Y → tsupport (α := E) Y ⊆ Ω →
      tsupport (α := E) Y ⊆ ⋃ a ∈ t, U_pt a →
      ∫ x in Ω, ‖V x‖ * divergence I Y x ∂μ = -∫ x in Ω, inner ℝ (g x) (Y x) ∂μ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ Y _ _ _ hYsub
      have hY0 : ∀ x, Y x = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ by
        have := hYsub h; simp at this
      have hdiv0 : ∀ x, divergence I Y x = 0 := fun x ↦ by
        rw [divergence_eq_zero_of_notMem_tsupport I]
        intro h; have := hYsub h; simp at this
      simp [hY0, hdiv0]
    | insert a t ha_not ih =>
      intro hat_sub Y hY hYc hYΩ hYcov
      have ha_ts : a ∈ tsupport (α := E) X := hat_sub a (Finset.mem_insert_self a t)
      have ht_ts : ∀ b ∈ t, b ∈ tsupport (α := E) X :=
        fun b hb ↦ hat_sub b (Finset.mem_insert_of_mem hb)
      let U_rest : Set M := ⋃ b ∈ t, U_pt b
      have hU_rest_open : IsOpen U_rest :=
        isOpen_biUnion fun b hb ↦ hU_open b (ht_ts b hb)
      let K_rem : Set M := tsupport (α := E) Y \ U_rest
      have hK_rem_c : IsCompact K_rem := hYc.isCompact.diff hU_rest_open
      have hK_rem_sub : K_rem ⊆ U_pt a := fun x ⟨hxY, hxR⟩ ↦ by
        rcases Set.mem_iUnion₂.mp (hYcov hxY) with ⟨b, hb, hxb⟩
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact hxb
        · exact (hxR (Set.mem_iUnion₂.mpr ⟨b, hbt, hxb⟩)).elim
      have hUa_open : IsOpen (U_pt a) := hU_open a ha_ts
      have hL_pt : ∀ y : M, ∃ Ly : Set M, IsCompact Ly ∧
          (y ∈ K_rem → y ∈ interior Ly ∧ Ly ⊆ U_pt a) := fun y ↦ by
        by_cases hy : y ∈ K_rem
        · obtain ⟨Ly, hLyc, hy_int, hLyU⟩ := exists_compact_subset hUa_open (hK_rem_sub hy)
          exact ⟨Ly, hLyc, fun _ ↦ ⟨hy_int, hLyU⟩⟩
        · exact ⟨∅, isCompact_empty, fun h ↦ (hy h).elim⟩
      choose Ly hLyc hLy_spec using hL_pt
      obtain ⟨tL, htLK, htL_cov⟩ := hK_rem_c.elim_nhds_subcover (fun y ↦ interior (Ly y))
        fun y hy ↦ interior_mem_nhds.mpr (mem_interior_iff_mem_nhds.mp (hLy_spec y hy).1)
      let L : Set M := ⋃ y ∈ tL, Ly y
      have hLc : IsCompact L := tL.isCompact_biUnion fun y _ ↦ hLyc y
      have hLUa : L ⊆ U_pt a := Set.iUnion₂_subset fun y hy ↦ (hLy_spec y (htLK y hy)).2
      have hK_rem_int : K_rem ⊆ interior L := htL_cov.trans <| Set.iUnion₂_subset fun y hy ↦
        interior_mono (Set.subset_biUnion_of_mem hy)
      obtain ⟨χ, hχcd, hχc, hχsupp, hχone⟩ :=
        exists_compact_cutoff_of_compact_subset_open (I := I) hUa_open hLc hLUa
      let Y₁ : (x : M) → TangentSpace I x := fun x ↦ χ x • Y x
      let Y₂ : (x : M) → TangentSpace I x := fun x ↦ (1 - χ x) • Y x
      have hY1_cd : ContMDiff I I.tangent ∞ (T% Y₁) := ContMDiff.smul_section hχcd hY
      have hY1_c : HasCompactSupport (β := E) Y₁ :=
        hχc.of_isClosed_subset (isClosed_tsupport (α := E) Y₁) (tsupport_smul_subset_left _ _)
      have hY1_Ua : tsupport (α := E) Y₁ ⊆ U_pt a := (tsupport_smul_subset_left _ _).trans hχsupp
      have hY1_sub : tsupport (α := E) Y₁ ⊆
          (extChartAt I a).source ∩ chartToEuc I hdim a ⁻¹' ball (z_pt a) (r_pt a) := by
        simpa only [U_pt, ha_ts, ↓reduceIte] using hY1_Ua
      obtain ⟨hc_t, hr_pos, hK2t, hK2W, -⟩ := hpt_spec a ha_ts
      have h_ibp1 := ibp_norm_chartBall hdim hΩ (hW_spec _ hc_t).1 (hW_spec _ hc_t).2.1
        (hW_spec _ hc_t).2.2.1 (hW_spec _ hc_t).2.2.2 hT a hr_pos hK2t hK2W hY1_cd hY1_c hY1_sub
      have hY2_cd : ContMDiff I I.tangent ∞ (T% Y₂) :=
        ContMDiff.smul_section (contMDiff_const.sub hχcd) hY
      have hY2_c : HasCompactSupport (β := E) Y₂ :=
        hYc.of_isClosed_subset (isClosed_tsupport (α := E) Y₂) (tsupport_smul_subset_right _ _)
      have hY2_Ω : tsupport (α := E) Y₂ ⊆ Ω := (tsupport_smul_subset_right _ _).trans hYΩ
      have hY2_rest : tsupport (α := E) Y₂ ⊆ U_rest := fun x hx ↦ by
        by_contra hxR
        have hxL : x ∈ interior L := hK_rem_int ⟨tsupport_smul_subset_right _ _ hx, hxR⟩
        have hY2_zero : Y₂ =ᶠ[𝓝 x] 0 := by
          filter_upwards [isOpen_interior.mem_nhds hxL] with w hw
          dsimp only [Y₂]
          rw [hχone w (interior_subset hw), sub_self, zero_smul]
          rfl
        exact notMem_tsupport_iff_eventuallyEq.mpr hY2_zero hx
      have h_ibp2 := ih ht_ts Y₂ hY2_cd hY2_c hY2_Ω hY2_rest
      have hY_add : ∀ x, Y x = Y₁ x + Y₂ x := fun x ↦ by
        dsimp only [Y₁, Y₂]; rw [← add_smul, add_sub_cancel, one_smul]
      have hint_V : ∀ (Z : (x : M) → TangentSpace I x), ContMDiff I I.tangent ∞ (T% Z) →
          HasCompactSupport (β := E) Z → tsupport (α := E) Z ⊆ Ω →
          IntegrableOn (fun x ↦ ‖V x‖ * divergence I Z x) Ω μ := fun Z hZ hZc hZΩ ↦ by
        have hdiv_cd : ContMDiff I 𝓘(ℝ) 0 (divergence I Z) :=
          contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
            (hZ.of_le (by simp))
        obtain ⟨CZ, _, hCZ⟩ := exists_nonneg_bound_on_compact hZc.isCompact
          hdiv_cd.continuous.continuousOn
        have hV1 : IntegrableOn (fun x ↦ ‖V x‖) (tsupport (α := E) Z) μ :=
          ((integrableOn_const (C := (1 : ℝ)) hZc.isCompact.measure_lt_top.ne).add
            (hT_loc _ hZΩ hZc.isCompact).1).mono'
            (hT_V.mono_measure (Measure.restrict_mono hZΩ le_rfl))
            (Eventually.of_forall fun x ↦ by
              change ‖‖V x‖‖ ≤ 1 + ‖V x‖ ^ 2
              rw [Real.norm_of_nonneg (norm_nonneg _)]; nlinarith [sq_nonneg (‖V x‖ - 1)])
        exact integrableOn_of_compact_zero_off hΩ hZc.isCompact
          ((hV1.mul_const CZ).mono'
            ((hT_V.mono_measure (Measure.restrict_mono hZΩ le_rfl)).mul
              hdiv_cd.continuous.aestronglyMeasurable)
            ((ae_restrict_mem hZc.isCompact.measurableSet).mono fun x hx ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_norm]
              exact mul_le_mul_of_nonneg_left (hCZ x hx) (norm_nonneg _)))
          fun x hx ↦ by rw [divergence_eq_zero_of_notMem_tsupport I hx, mul_zero]
      have hint_g : ∀ (Z : (x : M) → TangentSpace I x), ContMDiff I I.tangent ∞ (T% Z) →
          HasCompactSupport (β := E) Z → tsupport (α := E) Z ⊆ Ω →
          IntegrableOn (fun x ↦ inner ℝ (g x) (Z x)) Ω μ := fun Z hZ hZc hZΩ ↦ by
        obtain ⟨CZ, _, hCZ⟩ := exists_nonneg_bound_on_compact hZc.isCompact
          ((TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp
            hZ.continuous).continuousOn
        have hg1 : IntegrableOn (fun x ↦ ‖g x‖) (tsupport (α := E) Z) μ :=
          ((integrableOn_const (C := (1 : ℝ)) hZc.isCompact.measure_lt_top.ne).add
            (by simpa using (hcomp_lp _ hZΩ hZc.isCompact).2)).mono'
            (hg_norm_meas.mono_measure (Measure.restrict_mono hZΩ le_rfl))
            (Eventually.of_forall fun x ↦ by
              change ‖‖g x‖‖ ≤ 1 + ‖g x‖ ^ 2
              rw [Real.norm_of_nonneg (norm_nonneg _)]; nlinarith [sq_nonneg (‖g x‖ - 1)])
        exact integrableOn_of_compact_zero_off hΩ hZc.isCompact
          ((hg1.mul_const CZ).mono'
            ((hg_inner_meas Z hZ).mono_measure (Measure.restrict_mono hZΩ le_rfl))
            ((ae_restrict_mem hZc.isCompact.measurableSet).mono fun x hx ↦ by
              rw [Real.norm_eq_abs]
              have hZx : ‖Z x‖ ≤ CZ := by
                have h1 := hCZ x hx
                change |‖Z x‖| ≤ CZ at h1
                rwa [abs_norm] at h1
              exact (abs_real_inner_le_norm (g x) (Z x)).trans
                (mul_le_mul_of_nonneg_left hZx (norm_nonneg _))))
          fun x hx ↦ by
            have hZ0 : Z x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hx
            rw [hZ0, inner_zero_right]
      have hY1_Ω : tsupport (α := E) Y₁ ⊆ Ω := hY1_sub.trans <| by
        obtain ⟨_, _, _, -, hfrom_a⟩ := chartU_props hdim a isOpen_ball
          ((ball_subset_ball (by linarith : r_pt a ≤ 2 * r_pt a)).trans
            (ball_subset_closedBall.trans hK2t))
        rw [← hfrom_a]
        exact ((image_mono ((ball_subset_ball (by linarith : r_pt a ≤ 2 * r_pt a)).trans
          ball_subset_closedBall)).trans hK2W).trans (hW_spec _ hc_t).2.1
      have hL_split : ∫ x in Ω, ‖V x‖ * divergence I Y x ∂μ =
          ∫ x in Ω, ‖V x‖ * divergence I Y₁ x ∂μ + ∫ x in Ω, ‖V x‖ * divergence I Y₂ x ∂μ := by
        rw [← integral_add (hint_V Y₁ hY1_cd hY1_c hY1_Ω) (hint_V Y₂ hY2_cd hY2_c hY2_Ω)]
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
        have heq_Y : Y = Y₁ + Y₂ := funext hY_add
        rw [heq_Y, divergence_add I Y₁ Y₂ x ((hY1_cd x).mdifferentiableAt (by simp))
          ((hY2_cd x).mdifferentiableAt (by simp)), mul_add]
      have hR_split : ∫ x in Ω, inner ℝ (g x) (Y x) ∂μ =
          ∫ x in Ω, inner ℝ (g x) (Y₁ x) ∂μ + ∫ x in Ω, inner ℝ (g x) (Y₂ x) ∂μ := by
        rw [← integral_add (hint_g Y₁ hY1_cd hY1_c hY1_Ω) (hint_g Y₂ hY2_cd hY2_c hY2_Ω)]
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
        rw [hY_add x, inner_add_right]
      rw [hL_split, hR_split, h_ibp1, h_ibp2, neg_add]
  exact hs_fin hs_cov.1.toFinset (fun a ha ↦ hs_sub (hs_cov.1.mem_toFinset.mp ha))
    X hX hXc hXsub (hs_cov.2.trans <| Set.iUnion₂_mono' fun a ha ↦
      ⟨a, hs_cov.1.mem_toFinset.mpr ha, Subset.rfl⟩)

end NormGradientProof

end NormGradient

end Manifold

end
