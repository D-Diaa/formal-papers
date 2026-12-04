/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.SpherePinching
public import PaperLib.Geometry.Riemannian.BoundaryScalarRigidity
public import Mathlib.Topology.Covering.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ExteriorSquare
public import TauCeti.LinearAlgebra.Orientation.Prod
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering
public import TauCeti.Topology.FiberBundle.Principal.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.VectorBundle.GramSchmidt

/-!
# Spin-Map Rigidity Predicates, Lipschitz Differential Bounds, and Space-Form Bridges

standard Lean axioms Riemannian geometry and spin-topology infrastructure for
boundary-scalar-curvature
rigidity on manifolds with boundary:

1. **Map rigidity predicates & Lipschitz differential bounds**: `IsLambdaTwoNonincreasing`,
   `IsRiemannianCoveringMap`, `isLambdaTwoNonincreasing_of_norm_mfderiv_le`,
   `norm_mfderiv_le_of_lipschitzWith`, `norm_mfderiv_le_of_lipschitzWith_one`, and
   `isLambdaTwoNonincreasing_of_lipschitzWith_one`.
2. **Spin maps & `FlatClosedBall` topology**: `spinProjEquiv`, `IsSpinMap`,
   `isSpinMap_of_globalFrames`, `eulerChar_eq_one_of_diffeomorph_flatClosedBall`, and
   `isSpinMap_of_diffeomorph_flatClosedBall`.
3. **Curvature rigidity predicates & space-form bridges**: `HasNonnegCurvatureOperator`,
   `IsFlatManifold`, `IsRicciFlatManifold`, `HasStrictRicciPinching`,
   `hasNonnegCurvatureOperator_of_hasConstantSectionalCurvature_nonneg`,
   `isFlatManifold_of_hasConstantSectionalCurvature_zero`,
   `hasPositiveRicciCurvature_and_pinching_of_hasConstantSectionalCurvature_pos`, and
   `HasSpaceFormInwardCollar.{scalarCurvature_eq,hasNonnegCurvatureOperator_of_nonneg,
   isFlatManifold_of_zero,hasPositiveRicciCurvature_of_pos,isConvexBoundary_of_nonpos}`.
4. **standard Lean axioms `FlatClosedBall` witnesses**: `isConvexBoundary_flatClosedBall`,
   `isFlatManifold_flatClosedBall`, `hasNonnegCurvatureOperator_flatClosedBall`, and
   `isRicciFlatManifold_flatClosedBall`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Real Set
  TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti

namespace PaperLib.Geometry.Riemannian

/-! ### 1. Map Rigidity Predicates and Lipschitz Differential Bounds -/

section MapRigidityPredicates

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A smooth map `f : N → M` is `Λ²`-nonincreasing if `⋀² df` is nonexpanding at every point. -/
@[expose]
def IsLambdaTwoNonincreasing [FiniteDimensional ℝ E_N] [FiniteDimensional ℝ E]
    (f : N → M) : Prop :=
  ∀ (x : N) (a : ⋀[ℝ]^2 (TangentSpace I_N x)),
    ‖exteriorPower.map 2 (mfderiv I_N I f x).toLinearMap a‖ ≤ ‖a‖

theorem isLambdaTwoNonincreasing_def [FiniteDimensional ℝ E_N] [FiniteDimensional ℝ E]
    (f : N → M) :
    IsLambdaTwoNonincreasing I_N I f =
      ∀ (x : N) (a : ⋀[ℝ]^2 (TangentSpace I_N x)),
        ‖exteriorPower.map 2 (mfderiv I_N I f x).toLinearMap a‖ ≤ ‖a‖ :=
  rfl

@[grind =]
theorem isLambdaTwoNonincreasing_iff [FiniteDimensional ℝ E_N] [FiniteDimensional ℝ E]
    (f : N → M) :
    IsLambdaTwoNonincreasing I_N I f ↔
      ∀ (x : N) (a : ⋀[ℝ]^2 (TangentSpace I_N x)),
        ‖exteriorPower.map 2 (mfderiv I_N I f x).toLinearMap a‖ ≤ ‖a‖ :=
  Iff.rfl

private theorem norm_exteriorPower_map_two_le {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : V →ₗ[ℝ] W) (hA : ∀ v : V, ‖A v‖ ≤ ‖v‖) (a : ⋀[ℝ]^2 V) :
    ‖exteriorPower.map 2 A a‖ ≤ ‖a‖ := by
  let T : V →ₗ[ℝ] V := LinearMap.adjoint A ∘ₗ A
  have hT : T.IsSymmetric := fun u v ↦ by
    simp only [T, LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  let b := hT.eigenvectorBasis rfl; let μ := hT.eigenvalues rfl
  have hμ_inner : ∀ i j, ⟪A (b i), A (b j)⟫ = if i = j then μ i else 0 := fun i j ↦ by
    rw [show ⟪A (b i), A (b j)⟫ = ⟪T (b i), b j⟫ by
        simp only [T, LinearMap.comp_apply, LinearMap.adjoint_inner_left],
      hT.apply_eigenvectorBasis rfl i, real_inner_smul_left, b.inner_eq_ite]
    split_ifs <;> simp [μ]
  have hμ_bounds : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1 := fun i ↦ by
    have hself := hμ_inner i i; simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hself
    have hle := hA (b i); rw [b.orthonormal.1 i] at hle
    exact ⟨hself ▸ sq_nonneg _, by nlinarith [norm_nonneg (A (b i))]⟩
  let B := b.exteriorPower 2
  let e : Set.powersetCard (Fin (Module.finrank ℝ V)) 2 →
      (Fin 2 ↪o Fin (Module.finrank ℝ V)) := Set.powersetCard.ofFinEmbEquiv.symm
  have hB_inner : ∀ s t : Set.powersetCard (Fin (Module.finrank ℝ V)) 2,
      ⟪exteriorPower.map 2 A (B s), exteriorPower.map 2 A (B t)⟫ =
        if s = t then μ (e s 0) * μ (e s 1) else 0 := fun s t ↦ by
    have hmap : ∀ u, exteriorPower.map 2 A (B u) =
        exteriorPower.ιMulti ℝ 2 (fun k ↦ A (b (e u k))) := fun u ↦ by
      rw [show B u = exteriorPower.ιMulti_family ℝ 2 b u by
        simp [B, OrthonormalBasis.exteriorPower, exteriorPower.coe_basis]]
      simp [exteriorPower.ιMulti_family, e, Function.comp_def]
    rw [hmap s, hmap t, exteriorPower.inner_ιMulti_ιMulti]
    split_ifs with hst
    · subst hst; simp [Matrix.det_fin_two, hμ_inner]
    · obtain ⟨x, hxt, hxs⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne t s).mp (.symm hst)
      simp only [Set.mem_range, not_exists,
        ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hxs hxt
      obtain ⟨i, rfl⟩ := hxt
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [e, hμ_inner, hxs j]
  have hnorm_sq : ‖exteriorPower.map 2 A a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← B.sum_repr' a]
    conv_rhs => rw [← B.sum_repr' a]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      hB_inner, B.inner_eq_ite, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      mul_one]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hprod : μ (e s 0) * μ (e s 1) ≤ 1 := by nlinarith [hμ_bounds (e s 0), hμ_bounds (e s 1)]
    nlinarith [mul_self_nonneg ⟪B s, a⟫]
  nlinarith [norm_nonneg (exteriorPower.map 2 A a), norm_nonneg a]

/-- Every map whose differential has operator norm at most `1` everywhere is `Λ²`-nonincreasing. -/
theorem isLambdaTwoNonincreasing_of_norm_mfderiv_le [FiniteDimensional ℝ E_N]
    [FiniteDimensional ℝ E] {f : N → M}
    (hf : ∀ (x : N) (v : TangentSpace I_N x), ‖mfderiv I_N I f x v‖ ≤ ‖v‖) :
    IsLambdaTwoNonincreasing I_N I f :=
  fun x a ↦ norm_exteriorPower_map_two_le (mfderiv I_N I f x).toLinearMap (hf x) a

/-- A map `f : N → M` is a Riemannian covering map if it is a covering map and a local isometry. -/
@[expose]
def IsRiemannianCoveringMap (f : N → M) : Prop :=
  IsCoveringMap f ∧ TauCeti.IsLocalRiemannianIsometry I_N I f

theorem isRiemannianCoveringMap_def (f : N → M) :
    IsRiemannianCoveringMap I_N I f =
      (IsCoveringMap f ∧ TauCeti.IsLocalRiemannianIsometry I_N I f) :=
  rfl

@[grind =]
theorem isRiemannianCoveringMap_iff (f : N → M) :
    IsRiemannianCoveringMap I_N I f ↔
      IsCoveringMap f ∧ TauCeti.IsLocalRiemannianIsometry I_N I f :=
  Iff.rfl

end MapRigidityPredicates

section LipschitzMap

variable {d : ℕ}
  {N : Type*} [TopologicalSpace N] [T3Space N] [ChartedSpace (EuclideanHalfSpace (d + 1)) N]
  [IsManifold (𝓡∂ (d + 1)) 1 N] [RiemannianBundle (fun x : N ↦ TangentSpace (𝓡∂ (d + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (d + 1)))
    (fun x : N ↦ TangentSpace (𝓡∂ (d + 1)) x)]
  {M : Type*} [TopologicalSpace M] [T3Space M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
  [IsManifold (𝓡∂ (d + 1)) 1 M] [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (d + 1)))
    (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]

/-- Every `C¹` `L`-Lipschitz map between Riemannian manifolds-with-boundary has differential of
operator norm at most `L` at every point. -/
theorem norm_mfderiv_le_of_lipschitzWith {f : N → M}
    (hf : ContMDiff (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) 1 f) {L : ℝ≥0}
    (hlip : let _ := EMetricSpace.ofRiemannianMetric (𝓡∂ (d + 1)) N
      let _ := EMetricSpace.ofRiemannianMetric (𝓡∂ (d + 1)) M; LipschitzWith L f)
    (x : N) (v : TangentSpace (𝓡∂ (d + 1)) x) :
    ‖mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) f x v‖ ≤ (L : ℝ) * ‖v‖ := by
  let I := 𝓡∂ (d + 1); let E := EuclideanSpace ℝ (Fin (d + 1))
  let e_x := trivializationAt E (TangentSpace I) x
  suffices hpos : ∀ u : TangentSpace I x, 0 ≤ (e_x.continuousLinearMapAt ℝ x u) 0 →
      ‖mfderiv I I f x u‖ ≤ (L : ℝ) * ‖u‖ by
    rcases le_total 0 ((e_x.continuousLinearMapAt ℝ x v) 0) with hv | hv
    · exact hpos v hv
    · simpa [map_neg, norm_neg] using hpos (-v) (by rw [map_neg, PiLp.neg_apply]; linarith)
  intro u hu0; set y : M := f x; set w : TangentSpace I y := mfderiv I I f x u
  by_cases hw : w = 0; · simp only [hw, norm_zero]; positivity
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min 1 (δ / ((L : ℝ) * (‖u‖ + 2) + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  suffices hmul : ‖w‖ ≤ (1 + ε) * (L : ℝ) * (‖u‖ + ε) by
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε * ((L : ℝ) * (‖u‖ + 2) + 1) ≤ δ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (div_mul_cancel₀ _ (by positivity)).le
    have hε3 : ε * (L : ℝ) * (‖u‖ + 1 + ε) ≤ ε * (L : ℝ) * (‖u‖ + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ‖w‖ ≤ (1 + ε) * (L : ℝ) * (‖u‖ + ε) := hmul
      _ = (L : ℝ) * ‖u‖ + ε * (L : ℝ) * (‖u‖ + 1 + ε) := by ring
      _ ≤ (L : ℝ) * ‖u‖ + ε * (L : ℝ) * (‖u‖ + 2) := by linarith
      _ ≤ (L : ℝ) * ‖u‖ + ε * ((L : ℝ) * (‖u‖ + 2) + 1) := by nlinarith
      _ ≤ (L : ℝ) * ‖u‖ + δ := by linarith
  let e_y := trivializationAt E (TangentSpace I : M → Type _) y
  have hy_base : y ∈ e_y.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) y
  let Λ : E →L[ℝ] ℝ := (innerSL ℝ ((‖w‖⁻¹ : ℝ) • w)).comp (e_y.symmL ℝ y)
  let φ : M → ℝ := fun z ↦ Λ (extChartAt I y z)
  have hΛw : Λ (e_y.continuousLinearMapAt ℝ y w) = ‖w‖ := by
    simp only [Λ, ContinuousLinearMap.comp_apply, e_y.symmL_continuousLinearMapAt hy_base,
      innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hw_pos.ne', one_mul]
  let S : Set E := (e_y.continuousLinearMapAt ℝ y) '' Metric.sphere (0 : TangentSpace I y) 1
  have htube : ∀ᶠ z in 𝓝 y, ∀ ξ ∈ S, (1 + ε)⁻¹ < ‖e_y.symmL ℝ z ξ‖ := by
    have hcont : ContinuousOn (fun p : M × E ↦ ‖e_y.symmL ℝ p.1 p.2‖) (e_y.baseSet ×ˢ univ) :=
      ((TauCeti.continuous_norm_bundle E (TangentSpace I)).comp_continuousOn
        e_y.continuousOn_symm).congr fun p hp ↦ by simp [e_y.symmL_apply hp.1]
    have hopen : IsOpen {p : M × E | p.1 ∈ e_y.baseSet ∧ (1 + ε)⁻¹ < ‖e_y.symmL ℝ p.1 p.2‖} := by
      simpa [Set.inter_def] using
        hcont.isOpen_inter_preimage (e_y.open_baseSet.prod isOpen_univ) isOpen_Ioi
    obtain ⟨U, _, hU_open, _, hyU, hSV, hUV⟩ := generalized_tube_lemma isCompact_singleton
      ((isCompact_sphere (0 : TangentSpace I y) 1).image (e_y.continuousLinearMapAt ℝ y).continuous)
      hopen fun ⟨z, ξ⟩ ⟨hz, hξ⟩ ↦ ⟨(mem_singleton_iff.mp hz) ▸ hy_base, by
        rcases mem_singleton_iff.mp hz with rfl; rcases hξ with ⟨v₀, hv₀, rfl⟩
        rw [e_y.symmL_continuousLinearMapAt hy_base, mem_sphere_zero_iff_norm.mp hv₀]
        exact inv_lt_one_of_one_lt₀ (by linarith)⟩
    exact Filter.mem_of_superset (hU_open.mem_nhds (hyU rfl)) fun z hz ξ hξ ↦
      (hUV (Set.mk_mem_prod hz (hSV hξ))).2
  obtain ⟨U, ⟨hU_mem, _⟩, hU_sub⟩ := (nhds_basis_opens' y).mem_iff.mp
    (Filter.inter_mem htube (chart_source_mem_nhds (EuclideanHalfSpace (d + 1)) y))
  have hΛ_bound : ∀ z ∈ U, ∀ ξ : TangentSpace I z,
      |Λ (e_y.continuousLinearMapAt ℝ z ξ)| ≤ (1 + ε) * ‖ξ‖ := fun z hz ξ ↦ by
    have hz_base : z ∈ e_y.baseSet := by simpa [e_y] using (hU_sub hz).2
    set η : E := e_y.continuousLinearMapAt ℝ z ξ; set a := e_y.symmL ℝ y η
    refine ((abs_real_inner_le_norm ((‖w‖⁻¹ : ℝ) • w) a).trans_eq (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne', one_mul])).trans ?_
    by_cases ha : a = 0; · simp only [ha, norm_zero]; positivity
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hlt := (hU_sub hz).1 ((‖a‖⁻¹ : ℝ) • η) ⟨(‖a‖⁻¹ : ℝ) • a, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos),
        inv_mul_cancel₀ ha_pos.ne'], by rw [map_smul, e_y.continuousLinearMapAt_symmL hy_base]⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos),
      e_y.symmL_continuousLinearMapAt hz_base ξ] at hlt
    have hmul' := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ (1 + ε) * ‖a‖)
    have h1 : (1 + ε) * ‖a‖ * (1 + ε)⁻¹ = ‖a‖ := by field_simp [(by linarith : (1 + ε) ≠ 0)]
    have h2 : (1 + ε) * ‖a‖ * (‖a‖⁻¹ * ‖ξ‖) = (1 + ε) * ‖ξ‖ := by field_simp [ha_pos.ne']
    linarith
  obtain ⟨c, hc_pos, hc_sub⟩ := setOfPred_riemannianEDist_lt_subset_nhds' I hU_mem
  have hφ_edist : ∀ z : M, riemannianEDist I y z < c →
      ‖φ z - φ y‖ₑ ≤ ENNReal.ofReal (1 + ε) * riemannianEDist I y z := fun z hzc ↦ by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    have hε_ne : ENNReal.ofReal (1 + ε) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    obtain ⟨d', hd'_gt, hd'_lt⟩ := exists_between (lt_min hzc <| by
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hε_ne) (Or.inl ENNReal.ofReal_ne_top), mul_comm])
    have hd'_r : ENNReal.ofReal (1 + ε) * d' < r := by
      have h3 := lt_of_lt_of_le hd'_lt (min_le_right _ _)
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hε_ne) (Or.inl ENNReal.ofReal_ne_top), mul_comm] at h3
    obtain ⟨η, hη0, hη1, hη_cmd, hη_len⟩ := exists_lt_of_riemannianEDist_lt hd'_gt
    have hη_mem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ U := fun t ht ↦ hc_sub <|
      (riemannianEDist_le_pathELength
        (hη_cmd.mono (Icc_subset_Icc_right ht.2)) hη0 rfl ht.1).trans_lt (lt_of_le_of_lt
          (by gcongr; exact ht.2) (hη_len.trans (lt_of_lt_of_le hd'_lt (min_le_left _ _))))
    have hφη_c1 : ContDiffOn ℝ 1 (φ ∘ η) (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp <|
      (Λ.contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt.mono fun z hz ↦ (hU_sub hz).2)).comp hη_cmd hη_mem
    calc ‖φ z - φ y‖ₑ = ‖(φ ∘ η) 1 - (φ ∘ η) 0‖ₑ := by simp [hη0, hη1]
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (φ ∘ η) (Icc 0 1) t‖ₑ :=
          eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hφη_c1 zero_le_one
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + ε) *
            ‖mfderivWithin 𝓘(ℝ) I η (Icc 0 1) t 1‖ₑ := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
          have hhz := (hU_sub (hη_mem t ht)).2
          have hfd := Λ.hasFDerivAt.comp_hasFDerivWithinAt t
            (((mdifferentiableAt_extChartAt (I := I) hhz).hasMFDerivAt.comp_hasMFDerivWithinAt t
              (hη_cmd.mdifferentiableOn one_ne_zero t ht).hasMFDerivWithinAt).hasFDerivWithinAt)
          have hd : derivWithin (φ ∘ η) (Icc 0 1) t =
              Λ (e_y.continuousLinearMapAt ℝ (η t) (mfderivWithin 𝓘(ℝ) I η (Icc 0 1) t 1)) := by
            rw [← fderivWithin_derivWithin]
            change fderivWithin ℝ (Λ ∘ extChartAt I y ∘ η) (Icc 0 1) t 1 = _
            rw [hfd.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
            change Λ (mfderiv I 𝓘(ℝ, E) (extChartAt I y) (η t)
              (mfderivWithin 𝓘(ℝ) I η (Icc 0 1) t 1)) = _
            rw [← TangentBundle.continuousLinearMapAt_trivializationAt hhz]; rfl
          rw [hd, ← ofReal_norm, Real.norm_eq_abs, ← ofReal_norm,
            ← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal (hΛ_bound (η t) (hη_mem t ht) _)
      _ = ENNReal.ofReal (1 + ε) * pathELength I η 0 1 := by
          rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            pathELength_eq_lintegral_mfderivWithin_Icc]
      _ ≤ r := (mul_le_mul_of_nonneg_left hη_len.le zero_le).trans hd'_r.le
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := I) x)
  let u_E : E := e_x.continuousLinearMapAt ℝ x u; let δ₀ : ℝ := r₀ / (‖u_E‖ + 1)
  have hδ₀_pos : 0 < δ₀ := div_pos hr₀_pos (by positivity)
  let ray : ℝ → E := fun t ↦ extChartAt I x x + t • u_E
  have hray_mem : ∀ t ∈ Icc (0 : ℝ) δ₀, ray t ∈ (extChartAt I x).target := fun t ht ↦ hr₀_sub ⟨by
    rw [Metric.mem_ball, dist_eq_norm, show ray t - extChartAt I x x = t • u_E by simp [ray],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hlt : δ₀ * ‖u_E‖ < r₀ := by
      dsimp only [δ₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg u_E]
    nlinarith [mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u_E)], by
    rw [range_modelWithCornersEuclideanHalfSpace]
    have hx0 : 0 ≤ (extChartAt I x x) 0 := by
      have h := mem_range_self (f := I) (chartAt (EuclideanHalfSpace (d + 1)) x x)
      rwa [range_modelWithCornersEuclideanHalfSpace] at h
    change 0 ≤ (extChartAt I x x) 0 + t * u_E 0; nlinarith [ht.1]⟩
  let γ : ℝ → N := fun t ↦ (extChartAt I x).symm (ray t)
  have hray_c1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) 1 ray :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hγ_c1 : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 δ₀) :=
    (contMDiffOn_extChartAt_symm x).comp hray_c1.contMDiffOn hray_mem
  have hγ0 : γ 0 = x := by simp [γ, ray]
  have hγ_vel0 : curveVelocityWithin I γ (Icc 0 δ₀) 0 = u := by
    have hcomp := mfderivWithin_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, E)) (I'' := I) (0 : ℝ)
      (mdifferentiableWithinAt_extChartAt_symm (hray_mem 0 ⟨le_rfl, hδ₀_pos.le⟩))
      (hray_c1.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt
      (fun t ht ↦ extChartAt_target_subset_range x (hray_mem t ht))
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
        (uniqueDiffOn_Icc hδ₀_pos 0 ⟨le_rfl, hδ₀_pos.le⟩))
    have hray_d : HasDerivAt ray u_E 0 := by
      simpa [ray] using ((hasDerivAt_id (0 : ℝ)).smul_const u_E).const_add (extChartAt I x x)
    have hray_md : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) ray (Icc 0 δ₀) 0 1 =
        (NormedSpace.fromTangentSpace (ray 0)).symm u_E := by
      rw [mfderivWithin_eq_fderivWithin, hray_d.hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc hδ₀_pos 0 ⟨le_rfl, hδ₀_pos.le⟩)]
      change (NormedSpace.fromTangentSpace (ray 0)).symm ((1 : ℝ) • u_E) = _; rw [one_smul]
    rw [curveVelocityWithin_apply]
    change mfderivWithin 𝓘(ℝ) I ((extChartAt I x).symm ∘ ray) (Icc 0 δ₀) 0 1 = u
    rw [hcomp, ContinuousLinearMap.comp_apply, hray_md, show ray 0 = extChartAt I x x by simp [ray],
      ← TangentBundle.symmL_trivializationAt (I := I) (x₀ := x) (mem_chart_source _ x)]
    exact e_x.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt E (TangentSpace I) x) u
  have hφfγ_deriv : HasDerivWithinAt (φ ∘ f ∘ γ) ‖w‖ (Icc 0 δ₀) 0 := by
    have hcomp1 := (hf.mdifferentiableAt one_ne_zero (x := γ 0)).hasMFDerivAt
      |>.comp_hasMFDerivWithinAt 0
        (hγ_c1.mdifferentiableOn one_ne_zero 0 ⟨le_rfl, hδ₀_pos.le⟩).hasMFDerivWithinAt
    have hcomp2 := (mdifferentiableAt_extChartAt (I := I) (x := y) (by
      rw [Function.comp_apply, hγ0]; exact mem_chart_source _ y)).hasMFDerivAt
      |>.comp_hasMFDerivWithinAt 0 hcomp1
    have hval : ∀ {z : N}, z = x →
        Λ (NormedSpace.fromTangentSpace _
          (mfderiv I 𝓘(ℝ, E) (extChartAt I y) (f z) (mfderiv I I f z u))) = ‖w‖ := by
      rintro _ rfl
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ y)]
      exact hΛw
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    refine (Λ.hasFDerivAt.comp_hasFDerivWithinAt 0 hcomp2.hasFDerivWithinAt).congr_fderiv ?_
    ext; simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    have hvel : mfderivWithin 𝓘(ℝ) I γ (Icc 0 δ₀) 0 (1 : ℝ) = u := by
      have h := hγ_vel0; rw [curveVelocityWithin_apply] at h; exact h
    change Λ (NormedSpace.fromTangentSpace _
      (mfderiv I 𝓘(ℝ, E) (extChartAt I y) (f (γ 0))
        (mfderiv I I f (γ 0) (mfderivWithin 𝓘(ℝ) I γ (Icc 0 δ₀) 0 (1 : ℝ))))) = ‖w‖
    rw [hvel]; exact hval hγ0
  have hLHS : Tendsto (fun t : ℝ ↦ |φ (f (γ t)) - φ (f x)| / t) (𝓝[>] 0) (𝓝 ‖w‖) := by
    have habs : Tendsto (fun t : ℝ ↦ |slope (φ ∘ f ∘ γ) 0 t|) (𝓝[>] 0) (𝓝 |‖w‖|) :=
      continuous_abs.continuousAt.tendsto.comp
        ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
          (hφfγ_deriv.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hδ₀_pos)))
    rw [abs_of_nonneg (norm_nonneg w)] at habs
    refine habs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [slope_def_field, Function.comp_apply, hγ0, sub_zero, abs_div, abs_of_pos ht]
  have hspeed_cont := hγ_c1.continuousOn_norm_curveVelocityWithin
    (fun s hs ↦ uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc hδ₀_pos s hs))
  have hvel_norm : ‖curveVelocityWithin I γ (Icc 0 δ₀) 0‖ = ‖u‖ := by
    rw [hγ_vel0]
    exact (fun {z : N} (hz : z = x) ↦ by subst hz; rfl : ∀ {z : N}, z = x →
      @Norm.norm (TangentSpace I z) _ u = ‖u‖) hγ0
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hspeed_cont 0 ⟨le_rfl, hδ₀_pos.le⟩).eventually
      (gt_mem_nhds (by dsimp only; rw [hvel_norm]; exact lt_add_of_pos_right ‖u‖ hε_pos)))
  have hlin : Tendsto (fun t : ℝ ↦ (L : ℝ) * ((‖u‖ + ε) * t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (‖u‖ + ε)).const_mul (L : ℝ)).mono_left
        nhdsWithin_le_nhds
  have htend :
      Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((L : ℝ) * ((‖u‖ + ε) * t))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hlin
  refine le_of_tendsto hLHS ?_
  filter_upwards [Ioc_mem_nhdsGT (lt_min hδ₀_pos (half_pos hr₁_pos)),
    htend.eventually (gt_mem_nhds hc_pos)] with t ht htc
  have ht0 : 0 < t := ht.1
  have hlen : pathELength I γ 0 t ≤ ENNReal.ofReal ((‖u‖ + ε) * t) := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo]
    calc ∫⁻ s in Ioo 0 t, ‖mfderiv 𝓘(ℝ) I γ s 1‖ₑ
        ≤ ∫⁻ _ in Ioo 0 t, ENNReal.ofReal (‖u‖ + ε) := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
          have hmem : Icc 0 δ₀ ∈ 𝓝 s :=
            Icc_mem_nhds hs.1 (hs.2.trans_le (ht.2.trans (min_le_left _ _)))
          have hbound : ‖curveVelocityWithin I γ (Icc 0 δ₀) s‖ ≤ ‖u‖ + ε := (hr₁_sub ⟨by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1.le]
            exact lt_of_le_of_lt ((hs.2.le.trans ht.2).trans (min_le_right _ _)) (by linarith),
            hs.1.le, (hs.2.le.trans ht.2).trans (min_le_left _ _)⟩).le
          rw [curveVelocityWithin_of_mem_nhds hmem, curveVelocity_apply] at hbound
          exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal hbound)
      _ = ENNReal.ofReal ((‖u‖ + ε) * t) := by
          rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero,
            ENNReal.ofReal_mul (by positivity)]
  have hf_edist :
      riemannianEDist I y (f (γ t)) ≤ ENNReal.ofReal ((L : ℝ) * ((‖u‖ + ε) * t)) := by
    have hl : riemannianEDist I (f x) (f (γ t)) ≤ (L : ℝ≥0∞) * riemannianEDist I x (γ t) :=
      hlip x (γ t)
    rw [← ENNReal.ofReal_coe_nnreal] at hl
    exact hl.trans ((mul_le_mul_of_nonneg_left ((riemannianEDist_le_pathELength
      (hγ_c1.mono (Icc_subset_Icc_right (ht.2.trans (min_le_left _ _)))) hγ0 rfl ht0.le).trans
      hlen) zero_le).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)
  have hφ_t := (hφ_edist (f (γ t)) (hf_edist.trans_lt htc)).trans
    (mul_le_mul_of_nonneg_left hf_edist zero_le)
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hφ_t
  exact (div_le_iff₀ ht0).mpr (by linarith)

/-- Every `C¹` `1`-Lipschitz map between Riemannian manifolds-with-boundary has differential of
operator norm at most `1` at every point. -/
theorem norm_mfderiv_le_of_lipschitzWith_one {f : N → M}
    (hf : ContMDiff (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) 1 f)
    (hlip : let _ := EMetricSpace.ofRiemannianMetric (𝓡∂ (d + 1)) N
      let _ := EMetricSpace.ofRiemannianMetric (𝓡∂ (d + 1)) M; LipschitzWith 1 f)
    (x : N) (v : TangentSpace (𝓡∂ (d + 1)) x) :
    ‖mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) f x v‖ ≤ ‖v‖ := by
  simpa using norm_mfderiv_le_of_lipschitzWith hf hlip x v

/-- Every `C¹` `1`-Lipschitz map between Riemannian manifolds-with-boundary is
`Λ²`-nonincreasing. -/
theorem isLambdaTwoNonincreasing_of_lipschitzWith_one {f : N → M}
    (hf : ContMDiff (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) 1 f)
    (hlip : let _ := EMetricSpace.ofRiemannianMetric (𝓡∂ (d + 1)) N
      let _ := EMetricSpace.ofRiemannianMetric (𝓡∂ (d + 1)) M; LipschitzWith 1 f) :
    IsLambdaTwoNonincreasing (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) f :=
  isLambdaTwoNonincreasing_of_norm_mfderiv_le (𝓡∂ (d + 1)) (𝓡∂ (d + 1))
    (norm_mfderiv_le_of_lipschitzWith_one hf hlip)

end LipschitzMap

/-! ### 2. Spin Structures on Pullback Bundles and `IsSpinMap` -/

section SpinMap

/-- The canonical orientation-preserving linear isometric equivalence of `ℝ^m` induced by an
element of `Spin(m)` via the double-cover projection `Spin(m) → SO(m)`. -/
@[expose]
def spinProjEquiv (m : ℕ) [NeZero m] (g : CliffordAlgebra.realCliffordSpinGroupZero m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  let L : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    (CliffordAlgebra.realCliffordSpinProjectionZero m g : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
  { toLinearEquiv := e.trans (L.trans e.symm)
    norm_map' := fun v ↦ by
      have horth : ∀ x : Fin m → ℝ,
          TauCeti.realCliffordForm m 0 (L x) = TauCeti.realCliffordForm m 0 x :=
        TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp
          (TauCeti.QuadraticMap.specialOrthogonalGroup_le_orthogonalGroup _
            (CliffordAlgebra.realCliffordSpinProjectionZero m g).2)
      have hsq : ∀ w : EuclideanSpace ℝ (Fin m),
          ‖w‖ ^ 2 = TauCeti.realCliffordForm m 0 (e w) := fun w ↦ by
        rw [EuclideanSpace.norm_sq_eq, TauCeti.realCliffordForm_zero_eq_weightedSumSquares_one,
          QuadraticMap.weightedSumSquares_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [e, Real.norm_eq_abs, sq]
      have hnorm_sq : ‖(e.trans (L.trans e.symm)) v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [hsq, hsq]; simpa [e] using horth (e v)
      nlinarith [norm_nonneg ((e.trans (L.trans e.symm)) v), norm_nonneg v] }

theorem spinProjEquiv_def (m : ℕ) [NeZero m] (g : CliffordAlgebra.realCliffordSpinGroupZero m)
    (v : EuclideanSpace ℝ (Fin m)) :
    spinProjEquiv m g v = (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
      ((CliffordAlgebra.realCliffordSpinProjectionZero m g : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ) v)) :=
  rfl

@[simp]
theorem spinProjEquiv_mul (m : ℕ) [NeZero m]
    (g h : CliffordAlgebra.realCliffordSpinGroupZero m) (v : EuclideanSpace ℝ (Fin m)) :
    spinProjEquiv m (g * h) v = spinProjEquiv m g (spinProjEquiv m h v) := by
  simp [spinProjEquiv]

@[simp]
theorem det_spinProjEquiv (m : ℕ) [NeZero m] (g : CliffordAlgebra.realCliffordSpinGroupZero m) :
    LinearEquiv.det (spinProjEquiv m g).toLinearEquiv = 1 := by
  let e : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  let L : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    (CliffordAlgebra.realCliffordSpinProjectionZero m g : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
  rw [show (spinProjEquiv m g).toLinearEquiv = (e.symm.trans L).trans e by ext; rfl,
    LinearEquiv.det_conj L e, TauCeti.QuadraticMap.det_coe_specialOrthogonalGroup]

private theorem continuous_spinProjEquiv_apply (m : ℕ) [NeZero m] (v : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun g : CliffordAlgebra.realCliffordSpinGroupZero m ↦ spinProjEquiv m g v) := by
  let proj := CliffordAlgebra.realCliffordSpinProjectionZero m
  have hbasis : ∀ j : Fin m, Continuous (fun g : CliffordAlgebra.realCliffordSpinGroupZero m ↦
      (proj g : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (Pi.basisFun ℝ (Fin m) j)) :=
    ((Pi.basisFun ℝ (Fin m)).continuous_iff_apply _).mp
      (TauCeti.continuous_linearEquiv_toLinearMap.comp
        ((TauCeti.QuadraticMap.continuous_coe_specialOrthogonalGroup_pi _).comp proj.continuous))
  have hpi : Continuous (fun g : CliffordAlgebra.realCliffordSpinGroupZero m ↦
      (proj g : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (WithLp.ofLp v)) := by
    have heq : (fun g : CliffordAlgebra.realCliffordSpinGroupZero m ↦
        (proj g : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (WithLp.ofLp v)) = fun g ↦ ∑ j : Fin m,
          v.ofLp j • (proj g : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (Pi.basisFun ℝ (Fin m) j) :=
      funext fun g ↦ by
        conv_lhs => rw [← (Pi.basisFun ℝ (Fin m)).sum_repr (WithLp.ofLp v)]
        simp [map_sum, map_smul]
    rw [heq]
    exact Finset.univ.induction_on continuous_const fun j s _ ih ↦ by
      simp_rw [Finset.sum_insert ‹j ∉ s›]
      exact ((continuous_const (y := v.ofLp j)).smul (hbasis j)).add ih
  exact (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.continuous_of_finiteDimensional.comp hpi

section SpinMapPredicate

variable (d : ℕ)
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (d + 1)) N]
  [IsManifold (𝓡∂ (d + 1)) 1 N] [RiemannianBundle (fun x : N ↦ TangentSpace (𝓡∂ (d + 1)) x)]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
  [IsManifold (𝓡∂ (d + 1)) 1 M] [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]

/-- A map `f : N → M` between oriented `(d + 1)`-dimensional Riemannian manifolds-with-boundary
is a **spin map** if the oriented rank-`2(d + 1)` Riemannian vector bundle `TN ⊕ f^* TM` admits a
Spin structure: a principal `Spin(2(d + 1))`-bundle `P → N` together with a continuous,
`Spin(2(d + 1))`-equivariant, positively oriented family of orthonormal frames of `TN ⊕ f^* TM`. -/
@[expose]
def IsSpinMap (o_N : TauCeti.Manifold.Orientation (𝓡∂ (d + 1)) N (Fin (d + 1)))
    (o_M : TauCeti.Manifold.Orientation (𝓡∂ (d + 1)) M (Fin (d + 1))) (f : N → M) : Prop :=
  let G := CliffordAlgebra.realCliffordSpinGroupZero ((d + 1) + (d + 1))
  ∃ (P : N → Type) (_ : TopologicalSpace (Bundle.TotalSpace G P))
    (_ : ∀ x, TopologicalSpace (P x)) (_ : FiberBundle G P) (_ : ∀ x, MulAction Gᵐᵒᵖ (P x))
    (_ : TauCeti.PrincipalBundle G P)
    (ξ : ∀ p : Bundle.TotalSpace G P, EuclideanSpace ℝ (Fin ((d + 1) + (d + 1))) ≃ₗᵢ[ℝ]
      WithLp 2 (TangentSpace (𝓡∂ (d + 1)) p.1 × TangentSpace (𝓡∂ (d + 1)) (f p.1))),
    (∀ v, Continuous (fun p ↦
      Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) p.1 (ξ p v).fst)) ∧
    (∀ v, Continuous (fun p ↦
      Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) (f p.1) (ξ p v).snd)) ∧
    (∀ (x : N) (p : P x) (g : G) v,
      ξ ⟨x, @SMul.smul _ _ (inferInstance : MulAction Gᵐᵒᵖ (P x)).toSemigroupAction.toSMul
        (MulOpposite.op g) p⟩ v = ξ ⟨x, p⟩ (spinProjEquiv ((d + 1) + (d + 1)) g v)) ∧
    (∀ p,
      ((EuclideanSpace.basisFun (Fin ((d + 1) + (d + 1))) ℝ).toBasis.map
        ((ξ p).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _))).orientation =
        _root_.Orientation.prod (o_N.orientationAt p.1) (o_M.orientationAt (f p.1))
          (by simp) (by simp))

@[grind =]
theorem isSpinMap_iff (o_N : TauCeti.Manifold.Orientation (𝓡∂ (d + 1)) N (Fin (d + 1)))
    (o_M : TauCeti.Manifold.Orientation (𝓡∂ (d + 1)) M (Fin (d + 1))) (f : N → M) :
    IsSpinMap d o_N o_M f ↔
      let G := CliffordAlgebra.realCliffordSpinGroupZero ((d + 1) + (d + 1))
      ∃ (P : N → Type) (_ : TopologicalSpace (Bundle.TotalSpace G P))
        (_ : ∀ x, TopologicalSpace (P x)) (_ : FiberBundle G P) (_ : ∀ x, MulAction Gᵐᵒᵖ (P x))
        (_ : TauCeti.PrincipalBundle G P)
        (ξ : ∀ p : Bundle.TotalSpace G P, EuclideanSpace ℝ (Fin ((d + 1) + (d + 1))) ≃ₗᵢ[ℝ]
          WithLp 2 (TangentSpace (𝓡∂ (d + 1)) p.1 × TangentSpace (𝓡∂ (d + 1)) (f p.1))),
        (∀ v, Continuous (fun p ↦
          Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) p.1 (ξ p v).fst)) ∧
        (∀ v, Continuous (fun p ↦
          Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) (f p.1) (ξ p v).snd)) ∧
        (∀ (x : N) (p : P x) (g : G) v,
          ξ ⟨x, @SMul.smul _ _ (inferInstance : MulAction Gᵐᵒᵖ (P x)).toSemigroupAction.toSMul
            (MulOpposite.op g) p⟩ v = ξ ⟨x, p⟩ (spinProjEquiv ((d + 1) + (d + 1)) g v)) ∧
        (∀ p,
          ((EuclideanSpace.basisFun (Fin ((d + 1) + (d + 1))) ℝ).toBasis.map
            ((ξ p).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _))).orientation =
            _root_.Orientation.prod (o_N.orientationAt p.1) (o_M.orientationAt (f p.1))
              (by simp) (by simp)) :=
  Iff.rfl

end SpinMapPredicate

private theorem exists_oriented_orthonormal_frame {d : ℕ}
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (d + 1)) X]
    [IsManifold (𝓡∂ (d + 1)) 1 X] [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (d + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : X ↦ TangentSpace (𝓡∂ (d + 1)) x)]
    (o : TauCeti.Manifold.Orientation (𝓡∂ (d + 1)) X (Fin (d + 1)))
    (frame : (x : X) → Module.Basis (Fin (d + 1)) ℝ (TangentSpace (𝓡∂ (d + 1)) x))
    (hframe : ∀ i : Fin (d + 1), Continuous (fun x : X ↦
      Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) x (frame x i))) :
    ∃ b : (x : X) → OrthonormalBasis (Fin (d + 1)) ℝ (TangentSpace (𝓡∂ (d + 1)) x),
      (∀ i : Fin (d + 1), Continuous (fun x : X ↦
        Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) x (b x i))) ∧
      (∀ x : X, (b x).toBasis.orientation = o.orientationAt x) := by
  let E := EuclideanSpace ℝ (Fin (d + 1)); let I := 𝓡∂ (d + 1)
  have hcard : ∀ x : X, Fintype.card (Fin (d + 1)) = Module.finrank ℝ (TangentSpace I x) := fun x ↦
    (o.finrank_tangentSpace_eq x).symm
  let b₀ : (x : X) → OrthonormalBasis (Fin (d + 1)) ℝ (TangentSpace I x) := fun x ↦
    (basisOfOrthonormalOfCardEqFinrank
      (InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℝ) (frame x).linearIndependent)
      (hcard x)).toOrthonormalBasis (by
        rw [coe_basisOfOrthonormalOfCardEqFinrank]
        exact InnerProductSpace.gramSchmidtNormed_orthonormal (frame x).linearIndependent)
  have hb₀_cont : ∀ i, Continuous (fun x : X ↦ Bundle.TotalSpace.mk' E x (b₀ x i)) := fun i ↦ by
    simpa [b₀] using Continuous.gramSchmidtNormed_bundle (𝕜 := ℝ) (F := E) (E := TangentSpace I)
      (b := id) (v := fun j x ↦ frame x j) i (fun j _ ↦ hframe j)
      fun x ↦ (frame x).linearIndependent.linearIndepOn _
  let s : X → ℝ := fun x ↦ (_root_.Orientation.signBasis (o.orientationAt x) (b₀ x).toBasis : ℝ)
  have hs_sq : ∀ x, s x = 1 ∨ s x = -1 := fun x ↦ by
    rcases Int.units_eq_one_or (_root_.Orientation.signBasis (o.orientationAt x) (b₀ x).toBasis)
      with h | h <;> simp [s, h]
  have hs_cont : Continuous s := continuous_iff_continuousAt.mpr fun x₀ ↦ by
    let triv := trivializationAt E (TangentSpace I) x₀
    have hx₀ : x₀ ∈ triv.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have ho_ev := o.toVectorBundleOrientation.eventually_mapOrientation_eq
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]) triv hx₀
    let β : ∀ x : X, x ∈ triv.baseSet → Module.Basis (Fin (d + 1)) ℝ E := fun x hx ↦
      (b₀ x).toBasis.map (triv.linearEquivAt ℝ x hx)
    have hdet_cont : ContinuousAt (fun x : X ↦ (β x₀ hx₀).det (fun i ↦ (triv ⟨x, b₀ x i⟩).2)) x₀ :=
      by simpa [Function.comp_def] using
        ((β x₀ hx₀).det.toContinuousAlternatingMap.cont.continuousAt.comp
          (f := fun x i ↦ (triv ⟨x, b₀ x i⟩).2) (continuousAt_pi.mpr fun i ↦
            continuous_snd.continuousAt.comp
              ((triv.continuousAt (triv.mem_source.mpr hx₀)).comp (hb₀_cont i).continuousAt)))
    have hdet0 : (β x₀ hx₀).det (fun i ↦ (triv ⟨x₀, b₀ x₀ i⟩).2) = 1 := by
      have : (fun i ↦ (triv ⟨x₀, b₀ x₀ i⟩).2) = (β x₀ hx₀ : Fin (d + 1) → E) := rfl
      rw [this, Module.Basis.det_self]
    refine (continuousAt_const (y := s x₀)).congr ?_
    filter_upwards [ho_ev, hdet_cont.eventually (lt_mem_nhds (a := (0 : ℝ)) (by
        dsimp only; rw [hdet0]; exact zero_lt_one)),
      triv.open_baseSet.mem_nhds hx₀] with x hox hdet hx
    have hβ_eq : (β x hx).orientation = (β x₀ hx₀).orientation :=
      ((Module.Basis.orientation_eq_iff_det_pos (β x₀ hx₀) (β x hx)).mpr hdet).symm
    have hox' : _root_.Orientation.map (Fin (d + 1)) (triv.linearEquivAt ℝ x hx)
        (o.orientationAt x) = _root_.Orientation.map (Fin (d + 1))
          (triv.linearEquivAt ℝ x₀ hx₀) (o.orientationAt x₀) := by
      simpa only [Bundle.Trivialization.mapOrientation_apply,
        TauCeti.Manifold.Orientation.toVectorBundleOrientation_apply] using hox hx
    have hsx : _root_.Orientation.signBasis (o.orientationAt x) (b₀ x).toBasis =
        _root_.Orientation.signBasis (o.orientationAt x₀) (b₀ x₀).toBasis := by
      rw [← _root_.Orientation.signBasis_map (o.orientationAt x) (b₀ x).toBasis
          (triv.linearEquivAt ℝ x hx),
        ← _root_.Orientation.signBasis_map (o.orientationAt x₀) (b₀ x₀).toBasis
          (triv.linearEquivAt ℝ x₀ hx₀), hox']
      set o' := _root_.Orientation.map (Fin (d + 1)) (triv.linearEquivAt ℝ x₀ hx₀)
        (o.orientationAt x₀)
      change o'.signBasis (β x hx) = o'.signBasis (β x₀ hx₀)
      rcases (β x₀ hx₀).orientation_eq_or_eq_neg o' with hpos | hneg
      · rw [hpos, ← hβ_eq, _root_.Orientation.signBasis_orientation,
          hβ_eq, _root_.Orientation.signBasis_orientation]
      · rw [hneg, ← hβ_eq, _root_.Orientation.signBasis_neg,
          _root_.Orientation.signBasis_orientation, hβ_eq, _root_.Orientation.signBasis_neg,
          _root_.Orientation.signBasis_orientation]
    simp [s, hsx]
  let v : (x : X) → Fin (d + 1) → TangentSpace I x := fun x i ↦
    if i = 0 then s x • b₀ x i else b₀ x i
  have hv_orth : ∀ x, Orthonormal ℝ (v x) := fun x ↦ ⟨fun i ↦ by
    dsimp only [v]; split_ifs
    · rcases hs_sq x with h | h <;> simp [h, (b₀ x).orthonormal.1]
    · exact (b₀ x).orthonormal.1 i, fun i j hij ↦ by
    dsimp only [v]; split_ifs <;> simp [real_inner_smul_left, real_inner_smul_right,
      (b₀ x).orthonormal.2 hij]⟩
  let b : (x : X) → OrthonormalBasis (Fin (d + 1)) ℝ (TangentSpace I x) := fun x ↦
    (basisOfOrthonormalOfCardEqFinrank (hv_orth x) (hcard x)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hv_orth x)
  refine ⟨b, fun i ↦ ?_, fun x ↦ ?_⟩
  · have hb_eq : (fun x : X ↦ Bundle.TotalSpace.mk' E x (b x i)) =
        fun x ↦ Bundle.TotalSpace.mk' E x (v x i) := funext fun x ↦ by
      simp only [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    rw [hb_eq]; dsimp only [v]; split_ifs with hi
    · refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
      let triv := trivializationAt E (TangentSpace I) x₀
      have hx₀ : x₀ ∈ triv.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
      rw [FiberBundle.continuousAt_totalSpace]
      refine ⟨continuousAt_id, (hs_cont.continuousAt.smul (continuous_snd.continuousAt.comp
        ((triv.continuousAt (triv.mem_source.mpr hx₀)).comp (hb₀_cont i).continuousAt)))
        |>.congr_of_eventuallyEq ?_⟩
      filter_upwards [triv.open_baseSet.mem_nhds hx₀] with x hx
      change (triv ⟨x, s x • b₀ x i⟩).2 = s x • (triv ⟨x, b₀ x i⟩).2
      simp only [← triv.continuousLinearMapAt_apply_of_mem (R := ℝ) hx, map_smul]
    · exact hb₀_cont i
  · rcases (b₀ x).toBasis.orientation_eq_or_eq_neg (o.orientationAt x) with hpos | hneg
    · have hs1 : s x = 1 := by simp [s, hpos, _root_.Orientation.signBasis_orientation]
      rw [show (b x).toBasis = (b₀ x).toBasis by ext i; simp [b, v, hs1], hpos.symm]
    · have hs1 : s x = -1 := by
        simp [s, hneg, _root_.Orientation.signBasis_neg, _root_.Orientation.signBasis_orientation]
      have hb_neg : (b x).toBasis = (b₀ x).toBasis.unitsSMul (Function.update 1 0 (-1)) := by
        ext i; by_cases hi : i = 0 <;> simp [b, v, hs1, hi, Module.Basis.unitsSMul_apply]
      rw [hb_neg, Module.Basis.orientation_neg_single, hneg]

/-- Any continuous map `f : N → M` between oriented `(d + 1)`-dimensional Riemannian
manifolds-with-boundary admitting continuous global tangent frames is a spin map. -/
theorem isSpinMap_of_globalFrames {d : ℕ}
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (d + 1)) N]
    [IsManifold (𝓡∂ (d + 1)) 1 N] [RiemannianBundle (fun x : N ↦ TangentSpace (𝓡∂ (d + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : N ↦ TangentSpace (𝓡∂ (d + 1)) x)]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
    [IsManifold (𝓡∂ (d + 1)) 1 M] [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (d + 1)))
      (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]
    (o_N : TauCeti.Manifold.Orientation (𝓡∂ (d + 1)) N (Fin (d + 1)))
    (frame_N : (x : N) → Module.Basis (Fin (d + 1)) ℝ (TangentSpace (𝓡∂ (d + 1)) x))
    (hframe_N : ∀ i : Fin (d + 1), Continuous (fun x : N ↦
      Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) x (frame_N x i)))
    (o_M : TauCeti.Manifold.Orientation (𝓡∂ (d + 1)) M (Fin (d + 1)))
    (frame_M : (y : M) → Module.Basis (Fin (d + 1)) ℝ (TangentSpace (𝓡∂ (d + 1)) y))
    (hframe_M : ∀ i : Fin (d + 1), Continuous (fun y : M ↦
      Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) y (frame_M y i)))
    {f : N → M} (hf : Continuous f) :
    IsSpinMap d o_N o_M f := by
  let G := CliffordAlgebra.realCliffordSpinGroupZero ((d + 1) + (d + 1)); let I := 𝓡∂ (d + 1)
  obtain ⟨b_N, hbN_cont, hbN_ori⟩ := exists_oriented_orthonormal_frame o_N frame_N hframe_N
  obtain ⟨b_M, hbM_cont, hbM_ori⟩ := exists_oriented_orthonormal_frame o_M frame_M hframe_M
  let Φ₀ : ∀ x : N, EuclideanSpace ℝ (Fin ((d + 1) + (d + 1))) ≃ₗᵢ[ℝ]
      WithLp 2 (TangentSpace I x × TangentSpace I (f x)) := fun x ↦
    { toLinearEquiv :=
        { toFun := fun v ↦ WithLp.toLp 2
            (∑ i : Fin (d + 1), v (Fin.castAdd (d + 1) i) • b_N x i,
             ∑ j : Fin (d + 1), v (Fin.natAdd (d + 1) j) • b_M (f x) j)
          map_add' := fun v w ↦ WithLp.ofLp_injective 2 <| Prod.ext
            (by simp [add_smul, Finset.sum_add_distrib])
            (by simp [add_smul, Finset.sum_add_distrib])
          map_smul' := fun c v ↦ WithLp.ofLp_injective 2 <| Prod.ext
            (by simp [mul_smul, Finset.smul_sum]) (by simp [mul_smul, Finset.smul_sum])
          invFun := fun u ↦ WithLp.toLp 2 (Fin.addCases
            (fun i ↦ (b_N x).repr u.fst i) (fun j ↦ (b_M (f x)).repr u.snd j))
          left_inv := fun v ↦ by
            ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
              simp [Pi.single_apply, mul_ite]
          right_inv := fun u ↦ WithLp.ofLp_injective 2 <| Prod.ext
            (by simpa using (b_N x).sum_repr u.fst) (by simpa using (b_M (f x)).sum_repr u.snd) }
      norm_map' := fun v ↦ by
        let u := WithLp.toLp 2 (∑ i : Fin (d + 1), v (Fin.castAdd (d + 1) i) • b_N x i,
          ∑ j : Fin (d + 1), v (Fin.natAdd (d + 1) j) • b_M (f x) j)
        change ‖u‖ = ‖v‖
        have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
          have h1 : ‖u.fst‖ ^ 2 = ∑ i : Fin (d + 1), ‖v (Fin.castAdd (d + 1) i)‖ ^ 2 := by
            rw [← (b_N x).repr.norm_map, EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [u, Pi.single_apply, mul_ite]
          have h2 : ‖u.snd‖ ^ 2 = ∑ j : Fin (d + 1), ‖v (Fin.natAdd (d + 1) j)‖ ^ 2 := by
            rw [← (b_M (f x)).repr.norm_map, EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [u, Pi.single_apply, mul_ite]
          rw [h1, h2, ← Fin.sum_univ_add (f := fun i ↦ ‖v.ofLp i‖ ^ 2)]
        nlinarith [norm_nonneg u, norm_nonneg v] }
  let ξ : ∀ p : Bundle.TotalSpace G (Bundle.Trivial N G),
      EuclideanSpace ℝ (Fin ((d + 1) + (d + 1))) ≃ₗᵢ[ℝ]
        WithLp 2 (TangentSpace I p.1 × TangentSpace I (f p.1)) :=
    fun p ↦ (spinProjEquiv ((d + 1) + (d + 1)) p.2).trans (Φ₀ p.1)
  have hsum_cont : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (d + 1)) Y]
      [IsManifold (𝓡∂ (d + 1)) 1 Y] (g : Bundle.TotalSpace G (Bundle.Trivial N G) → Y)
      (c : Fin (d + 1) → Bundle.TotalSpace G (Bundle.Trivial N G) → ℝ)
      (sec : Fin (d + 1) → (y : Y) → TangentSpace (𝓡∂ (d + 1)) y),
      Continuous g → (∀ i, Continuous (c i)) →
      (∀ i, Continuous (fun y : Y ↦
        Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) y (sec i y))) →
      Continuous (fun p ↦ Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) (g p)
        (∑ i : Fin (d + 1), c i p • sec i (g p))) := fun {Y} _ _ _ g c sec hg hc hsec ↦
    continuous_iff_continuousAt.mpr fun p₀ ↦ by
      let triv := trivializationAt (EuclideanSpace ℝ (Fin (d + 1)))
        (TangentSpace (𝓡∂ (d + 1)) : Y → Type _) (g p₀)
      have hp₀ := mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin (d + 1)))
        (TangentSpace (𝓡∂ (d + 1))) (g p₀)
      rw [FiberBundle.continuousAt_totalSpace]
      have hterm : ∀ i, ContinuousAt (fun p ↦ c i p • (triv ⟨g p, sec i (g p)⟩).2) p₀ := fun i ↦
        (hc i).continuousAt.smul (continuous_snd.continuousAt.comp
          ((triv.continuousAt (triv.mem_source.mpr hp₀)).comp ((hsec i).comp hg).continuousAt))
      have hsum : ContinuousAt (fun p ↦ ∑ i : Fin (d + 1), c i p • (triv ⟨g p, sec i (g p)⟩).2)
          p₀ := Finset.univ.induction_on continuousAt_const fun i s _ ih ↦ by
        simp_rw [Finset.sum_insert ‹i ∉ s›]; exact (hterm i).add ih
      refine ⟨hg.continuousAt, hsum.congr_of_eventuallyEq ?_⟩
      filter_upwards [hg.continuousAt (triv.open_baseSet.mem_nhds hp₀)] with p hp
      change (triv ⟨g p, ∑ i : Fin (d + 1), c i p • sec i (g p)⟩).2 = _
      simp only [← triv.continuousLinearMapAt_apply_of_mem (R := ℝ) hp, map_sum, map_smul]
  have hp2_cont : Continuous (fun p : Bundle.TotalSpace G (Bundle.Trivial N G) ↦ p.2) :=
    continuous_snd.comp (Bundle.Trivial.isInducing_toProd N G).continuous
  refine ⟨Bundle.Trivial N G, inferInstance, inferInstance, inferInstance, inferInstance,
    TauCeti.PrincipalBundle.trivial N G, ξ, fun v ↦ ?_, fun v ↦ ?_, fun x p g v ↦ ?_, fun p ↦ ?_⟩
  · exact hsum_cont (fun p ↦ p.1)
      (fun i p ↦ spinProjEquiv ((d + 1) + (d + 1)) p.2 v (Fin.castAdd (d + 1) i))
      (fun i x ↦ b_N x i) (FiberBundle.continuous_proj G (Bundle.Trivial N G))
      (fun i ↦ (PiLp.continuous_apply 2 _ (Fin.castAdd (d + 1) i)).comp
        ((continuous_spinProjEquiv_apply _ v).comp hp2_cont)) hbN_cont
  · exact hsum_cont (fun p ↦ f p.1)
      (fun j p ↦ spinProjEquiv ((d + 1) + (d + 1)) p.2 v (Fin.natAdd (d + 1) j))
      (fun j y ↦ b_M y j) (hf.comp (FiberBundle.continuous_proj G (Bundle.Trivial N G)))
      (fun j ↦ (PiLp.continuous_apply 2 _ (Fin.natAdd (d + 1) j)).comp
        ((continuous_spinProjEquiv_apply _ v).comp hp2_cont)) hbM_cont
  · change Φ₀ x (spinProjEquiv _ (p * g) v) = Φ₀ x (spinProjEquiv _ p (spinProjEquiv _ g v))
    rw [spinProjEquiv_mul]
  · let B₀ := (EuclideanSpace.basisFun (Fin ((d + 1) + (d + 1))) ℝ).toBasis
    let e₂ := WithLp.linearEquiv 2 ℝ (TangentSpace I p.1 × TangentSpace I (f p.1))
    let eSpin := (spinProjEquiv ((d + 1) + (d + 1)) p.2).toLinearEquiv
    let eΦ := (Φ₀ p.1).toLinearEquiv.trans e₂
    have hmap_spin : (B₀.map eSpin).orientation = B₀.orientation := by
      rw [Module.Basis.orientation_map, _root_.Orientation.map_eq_iff_det_pos _ _
        (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]
      have hdet : LinearMap.det (eSpin : EuclideanSpace ℝ (Fin ((d + 1) + (d + 1))) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin ((d + 1) + (d + 1)))) = 1 := by
        rw [← LinearEquiv.coe_det, det_spinProjEquiv]; rfl
      rw [hdet]; exact zero_lt_one
    have hne : ∀ i j : Fin (d + 1), Fin.castAdd (d + 1) i ≠ j.addNat (d + 1) := fun i j h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hΦ₀_basis : B₀.map eΦ =
        ((b_N p.1).toBasis.prod (b_M (f p.1)).toBasis).reindex finSumFinEquiv := by
      ext k
      · rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
        · rw [Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
          simp [B₀, eΦ, e₂, Φ₀, EuclideanSpace.basisFun_apply, Module.Basis.prod_apply,
            Fin.castAdd_inj]
        · rw [Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
          simp [B₀, eΦ, e₂, Φ₀, EuclideanSpace.basisFun_apply, Module.Basis.prod_apply, hne]
      · rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
        · rw [Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
          simp [B₀, eΦ, e₂, Φ₀, EuclideanSpace.basisFun_apply, Module.Basis.prod_apply,
            (hne _ _).symm]
        · rw [Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
          simp [B₀, eΦ, e₂, Φ₀, EuclideanSpace.basisFun_apply, Module.Basis.prod_apply]
    have hcomp_b : B₀.map ((ξ p).toLinearEquiv.trans e₂) = (B₀.map eSpin).map eΦ := by
      ext k <;> rfl
    rw [hcomp_b, Module.Basis.orientation_map, hmap_spin, ← Module.Basis.orientation_map,
      hΦ₀_basis, ← _root_.Orientation.prod_basis_orientation, hbN_ori, hbM_ori]

/-- Any continuous map `f : N → M` between oriented `(d + 1)`-dimensional Riemannian
manifolds-with-boundary both diffeomorphic to `FlatClosedBall d` is a spin map. -/
theorem isSpinMap_of_diffeomorph_flatClosedBall {d : ℕ}
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (d + 1)) N]
    [IsManifold (𝓡∂ (d + 1)) ∞ N] [RiemannianBundle (fun x : N ↦ TangentSpace (𝓡∂ (d + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : N ↦ TangentSpace (𝓡∂ (d + 1)) x)]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
    [IsManifold (𝓡∂ (d + 1)) ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (d + 1)))
      (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]
    (Φ_N : Diffeomorph (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) N (FlatClosedBall d) ∞)
    (Φ_M : Diffeomorph (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) M (FlatClosedBall d) ∞)
    (o_N : TauCeti.Manifold.Orientation (𝓡∂ (d + 1)) N (Fin (d + 1)))
    (o_M : TauCeti.Manifold.Orientation (𝓡∂ (d + 1)) M (Fin (d + 1)))
    {f : N → M} (hf : Continuous f) :
    let _ : IsManifold (𝓡∂ (d + 1)) 1 N := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold (𝓡∂ (d + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
    IsSpinMap d o_N o_M f := by
  let _ : IsManifold (𝓡∂ (d + 1)) 1 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (d + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨frame_N, hframe_N⟩ := exists_continuous_globalFrame_of_diffeomorph_flatClosedBall Φ_N
  obtain ⟨frame_M, hframe_M⟩ := exists_continuous_globalFrame_of_diffeomorph_flatClosedBall Φ_M
  exact isSpinMap_of_globalFrames o_N frame_N hframe_N o_M frame_M hframe_M hf

/-- Any smooth manifold-with-boundary diffeomorphic to `FlatClosedBall d` has finite CW type and
Euler characteristic `1` (hence nonzero). -/
theorem eulerChar_eq_one_of_diffeomorph_flatClosedBall {d : ℕ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
    (Φ : Diffeomorph (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) M (FlatClosedBall d) ∞) :
    ∃ _ : TauCeti.FiniteCWType M, TauCeti.eulerChar M = 1 := by
  let e : M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    Φ.toHomeomorph.trans (TauCeti.WithMetric.homeomorph (flatClosedBallMetric d))
  have _ : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).contractibleSpace ⟨0, by simp⟩
  let _ : TauCeti.FiniteCWType M := e.finiteCWType
  exact ⟨inferInstance, e.eulerChar_eq.trans TauCeti.eulerChar_of_contractibleSpace⟩

end SpinMap

/-! ### 3. Curvature Rigidity Predicates and Space-Form Bridges -/

section RigidityPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (M) in
/-- A Riemannian manifold `M` has nonnegative curvature operator if its curvature endomorphism on
`⋀² T_x M` is positive semidefinite at every point `x : M`. -/
@[expose]
def HasNonnegCurvatureOperator : Prop :=
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  ∀ (x : M) (a : ⋀[ℝ]^2 (TangentSpace I x)),
    0 ≤ inner ℝ ((leviCivitaConnection I M).curvatureEndomorphism
      (isMetricCompatible_leviCivitaConnection I) x a) a

@[grind =]
theorem hasNonnegCurvatureOperator_iff :
    HasNonnegCurvatureOperator I M ↔
      let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∀ (x : M) (a : ⋀[ℝ]^2 (TangentSpace I x)),
        0 ≤ inner ℝ ((leviCivitaConnection I M).curvatureEndomorphism
          (isMetricCompatible_leviCivitaConnection I) x a) a :=
  Iff.rfl

variable (M) in
/-- A Riemannian manifold `M` is flat if its Riemann curvature tensor vanishes identically. -/
@[expose]
def IsFlatManifold : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), (leviCivitaConnection I M).curvatureTensor x u v w = 0

@[grind =]
theorem isFlatManifold_iff :
    IsFlatManifold I M ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u v w = 0 :=
  Iff.rfl

variable (M) in
/-- A Riemannian manifold `M` is Ricci-flat if its Ricci tensor vanishes identically. -/
@[expose]
def IsRicciFlatManifold : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v = 0

@[grind =]
theorem isRicciFlatManifold_iff :
    IsRicciFlatManifold I M ↔
      ∀ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v = 0 :=
  Iff.rfl

variable (M) in
/-- A Riemannian manifold `M` satisfies `0 < Ric < (1/2) R g`. -/
@[expose]
def HasStrictRicciPinching : Prop :=
  ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
    0 < (leviCivitaConnection I M).ricciTensor x v v ∧
    (leviCivitaConnection I M).ricciTensor x v v <
      (1 / 2 : ℝ) * (leviCivitaConnection I M).scalarCurvature x * inner ℝ v v

@[grind =]
theorem hasStrictRicciPinching_iff :
    HasStrictRicciPinching I M ↔
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
        0 < (leviCivitaConnection I M).ricciTensor x v v ∧
        (leviCivitaConnection I M).ricciTensor x v v <
          (1 / 2 : ℝ) * (leviCivitaConnection I M).scalarCurvature x * inner ℝ v v :=
  Iff.rfl

/-- A flat Riemannian manifold is automatically Ricci-flat. -/
theorem isRicciFlatManifold_of_isFlatManifold (hflat : IsFlatManifold I M) :
    IsRicciFlatManifold I M := fun x u v ↦ by
  have hcurv : (leviCivitaConnection I M).curvatureTensor x = 0 := by
    ext u' v' w'; exact hflat x u' v' w'
  rw [(leviCivitaConnection I M).ricciTensor_eq_zero_of_curvatureTensor_eq_zero x hcurv]; simp

/-- A flat Riemannian manifold has nonnegative (in fact zero) curvature operator. -/
theorem hasNonnegCurvatureOperator_of_isFlatManifold (hflat : IsFlatManifold I M) :
    HasNonnegCurvatureOperator I M := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro x a
  have hzero : (leviCivitaConnection I M).curvatureEndomorphism
      (isMetricCompatible_leviCivitaConnection I) x = 0 := by
    rw [CovariantDerivative.curvatureEndomorphism_eq_iff]
    intro u v; simp [hflat x (u 0) (u 1) (v 1)]
  rw [hzero]; simp

/-- Constant nonnegative sectional curvature `K ≥ 0` implies a nonnegative curvature operator. -/
theorem hasNonnegCurvatureOperator_of_hasConstantSectionalCurvature_nonneg {K : ℝ} (hK : 0 ≤ K)
    (hsec : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) :
    HasNonnegCurvatureOperator I M := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro x a
  have hop := (hsec.hasSectionalCurvatureAt x).curvatureEndomorphism_eq_smul_id
    (torsion_leviCivitaConnection_eq_zero I)
  rw [hop, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left]
  exact mul_nonneg hK real_inner_self_nonneg

/-- A manifold with constant sectional curvature `K = 0` is flat and therefore Ricci-flat. -/
theorem isFlatManifold_of_hasConstantSectionalCurvature_zero
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 0) :
    IsFlatManifold I M := fun x u v w ↦ by
  rw [(hK.hasSectionalCurvatureAt x).curvatureTensor_eq_smul_inner_sub
    (torsion_leviCivitaConnection_eq_zero I), zero_smul]

/-- In dimension at least `2`, constant sectional curvature `K > 0` implies positive Ricci
curvature (`TauCeti.Manifold.HasPositiveRicciCurvature`), and in dimension at least `4` it implies
the strict pinching `0 < Ric < (1/2) R g`. -/
theorem hasPositiveRicciCurvature_and_pinching_of_hasConstantSectionalCurvature_pos
    {K : ℝ} (hK : 0 < K) (hdim2 : 2 ≤ Module.finrank ℝ E)
    (hsec : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) :
    HasPositiveRicciCurvature I M ∧
    (4 ≤ Module.finrank ℝ E → HasStrictRicciPinching I M) := by
  refine ⟨hsec.hasPositiveRicciCurvature hK hdim2, fun hdim4 x v hv ↦ ?_⟩
  have hric : (leviCivitaConnection I M).ricciTensor x v v =
      ((Module.finrank ℝ E : ℝ) - 1) * K * inner ℝ v v := by
    simpa [LinearMap.smul_apply, smul_eq_mul] using LinearMap.congr_fun
      (LinearMap.congr_fun ((hsec.hasSectionalCurvatureAt x).ricciTensor_eq
        (torsion_leviCivitaConnection_eq_zero I)) v) v
  have hsc : (leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * K := by
    simpa using (hsec.hasSectionalCurvatureAt x).scalarCurvature_eq
  rw [hric, hsc, real_inner_self_eq_norm_sq]
  have hdim4' : (4 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim4
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hpos : 0 < ((Module.finrank ℝ E : ℝ) - 1) * K := mul_pos (by linarith) hK
  exact ⟨mul_pos hpos hvpos, mul_lt_mul_of_pos_right (by nlinarith) hvpos⟩

end RigidityPredicates

section SpaceFormCollarBridges

variable {d : ℕ} {K : ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]
  [IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
    (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]

/-- A space-form inward-collar target `M` has constant sectional curvature `K`. -/
theorem HasSpaceFormInwardCollar.hasConstantSectionalCurvature
    (hM : HasSpaceFormInwardCollar d K M) :
    (leviCivitaConnection (𝓡∂ (d + 1)) M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡∂ (d + 1))) K := by
  obtain ⟨⟨F_S, _, _, _, hdimS, S, _, _, _, _, _, _, _, hK_S, ι_M, hιM⟩, _, _⟩ := hM
  have hιM_loc : TauCeti.IsLocalRiemannianIsometry (𝓡∂ (d + 1)) 𝓘(ℝ, F_S) ι_M :=
    { contMDiff := hιM.contMDiff
      isInvertible_mfderiv := fun y ↦ TauCeti.isInvertible_mfderiv_of_injective
        (by rw [finrank_euclideanSpace_fin, hdimS.out])
        (hιM.isIsometricImmersion.mfderiv_injective y)
      inner_mfderiv := hιM.inner_mfderiv }
  rw [hasConstantSectionalCurvature_iff]
  intro x
  rw [hasSectionalCurvatureAt_iff]
  intro u v huv
  rw [← hιM_loc.sectionalCurvature_mfderiv x u v]
  obtain ⟨e, he⟩ := hιM_loc.exists_linearIsometryEquiv_eq_mfderiv x
  have huv' : LinearIndependent ℝ
      ![mfderiv (𝓡∂ (d + 1)) 𝓘(ℝ, F_S) ι_M x u,
        mfderiv (𝓡∂ (d + 1)) 𝓘(ℝ, F_S) ι_M x v] := by
    have h1 : ![mfderiv (𝓡∂ (d + 1)) 𝓘(ℝ, F_S) ι_M x u,
        mfderiv (𝓡∂ (d + 1)) 𝓘(ℝ, F_S) ι_M x v] = e.toLinearMap ∘ ![u, v] := by
      funext i; fin_cases i
      · exact (he u).symm
      · exact (he v).symm
    rw [h1]; exact huv.map' e.toLinearMap e.ker
  exact (hK_S.hasSectionalCurvatureAt (ι_M x)).sectionalCurvature_eq _ _ huv'

/-- Scalar curvature of a space-form inward-collar target equals `(d + 1) * d * K` everywhere. -/
theorem HasSpaceFormInwardCollar.scalarCurvature_eq
    (hM : HasSpaceFormInwardCollar d K M) (y : M) :
    (leviCivitaConnection (𝓡∂ (d + 1)) M).scalarCurvature y =
      ((d + 1 : ℕ) : ℝ) * (d : ℝ) * K := by
  have hsc := (hM.hasConstantSectionalCurvature.hasSectionalCurvatureAt y).scalarCurvature_eq
  rw [finrank_tangentSpace, finrank_euclideanSpace_fin] at hsc
  simpa [Nat.cast_add, Nat.cast_one] using hsc

/-- A space-form inward-collar target with `0 ≤ K` has nonnegative curvature operator. -/
theorem HasSpaceFormInwardCollar.hasNonnegCurvatureOperator_of_nonneg
    (hM : HasSpaceFormInwardCollar d K M) (hK : 0 ≤ K) :
    HasNonnegCurvatureOperator (𝓡∂ (d + 1)) M :=
  hasNonnegCurvatureOperator_of_hasConstantSectionalCurvature_nonneg (𝓡∂ (d + 1)) hK
    hM.hasConstantSectionalCurvature

/-- A space-form inward-collar target with `K = 0` is flat. -/
theorem HasSpaceFormInwardCollar.isFlatManifold_of_zero
    (hM : HasSpaceFormInwardCollar d 0 M) :
    IsFlatManifold (𝓡∂ (d + 1)) M :=
  isFlatManifold_of_hasConstantSectionalCurvature_zero (𝓡∂ (d + 1))
    hM.hasConstantSectionalCurvature

/-- A space-form inward-collar target with `0 < K` and `1 ≤ d` has positive Ricci curvature. -/
theorem HasSpaceFormInwardCollar.hasPositiveRicciCurvature_of_pos
    (hM : HasSpaceFormInwardCollar d K M) (hK : 0 < K) (hd : 1 ≤ d) :
    HasPositiveRicciCurvature (𝓡∂ (d + 1)) M :=
  hM.hasConstantSectionalCurvature.hasPositiveRicciCurvature hK
    (by rw [finrank_euclideanSpace_fin]; omega)

omit [T2Space M] in
/-- A space-form inward-collar target with `K ≤ 0` has convex boundary. -/
theorem HasSpaceFormInwardCollar.isConvexBoundary_of_nonpos
    (hM : HasSpaceFormInwardCollar d K M) (hK : K ≤ 0) :
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
        (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    IsConvexBoundary d M := by
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hconv := hM.2.2 hK
  rw [isConvexBoundary_iff]
  intro x hx v
  let ν := unitOutwardNormal hx
  let vT := v - inner ℝ v ν • ν
  have hvT : inner ℝ vT ν = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitOutwardNormal]
    ring
  have hII_eq : boundarySecondFundamentalForm hx v v = boundarySecondFundamentalForm hx vT vT := by
    conv_lhs => rw [show v = vT + inner ℝ v ν • ν by simp [vT]]
    simp only [ν, boundarySecondFundamentalForm_add_left, boundarySecondFundamentalForm_add_right,
      boundarySecondFundamentalForm_smul_left, boundarySecondFundamentalForm_smul_right,
      boundarySecondFundamentalForm_unitOutwardNormal_left,
      boundarySecondFundamentalForm_unitOutwardNormal_right, mul_zero, add_zero]
  rw [hII_eq]
  by_cases hvT0 : vT = 0
  · simp [hvT0]
  · exact (hconv x hx vT hvT0 hvT).le

end SpaceFormCollarBridges

/-! ### 4. standard Lean axioms `FlatClosedBall` Rigidity Witnesses -/

section FlatClosedBallWitnesses

/-- The flat closed unit ball `FlatClosedBall d` has convex boundary (`II ≥ 0`). -/
theorem isConvexBoundary_flatClosedBall (d : ℕ) : IsConvexBoundary d (FlatClosedBall d) := by
  rw [isConvexBoundary_iff]
  intro x hx v
  let ν := unitOutwardNormal hx
  let vT := v - inner ℝ v ν • ν
  have hvT : inner ℝ vT ν = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitOutwardNormal]
    ring
  have hII_eq : boundarySecondFundamentalForm hx v v = boundarySecondFundamentalForm hx vT vT := by
    conv_lhs => rw [show v = vT + inner ℝ v ν • ν by simp [vT]]
    simp only [ν, boundarySecondFundamentalForm_add_left, boundarySecondFundamentalForm_add_right,
      boundarySecondFundamentalForm_smul_left, boundarySecondFundamentalForm_smul_right,
      boundarySecondFundamentalForm_unitOutwardNormal_left,
      boundarySecondFundamentalForm_unitOutwardNormal_right, mul_zero, add_zero]
  have hv0 : ((fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z) vT) 0 = 0 :=
    (inner_unitOutwardNormal_eq_zero_iff_apply_zero hx vT).mp hvT
  let bx : ↥((𝓡∂ (d + 1)).boundary (FlatClosedBall d)) := ⟨x, hx⟩
  let u : TangentSpace (𝓡 d) bx :=
    TauCeti.euclideanHalfSpaceBoundaryProj d (vT : EuclideanSpace ℝ (Fin (d + 1)))
  have hvu : mfderiv (𝓡 d) (𝓡∂ (d + 1)) boundaryInclusion bx u = vT := by
    rw [TauCeti.mfderiv_subtypeVal_boundary (M := FlatClosedBall d) bx]
    exact TauCeti.euclideanHalfSpaceBoundaryParam_proj
      (TauCeti.mem_euclideanHalfSpaceBoundary.mpr hv0)
  rw [hII_eq, ← hvu, boundarySecondFundamentalForm_flatClosedBall_boundaryInclusion]
  exact real_inner_self_nonneg

/-- The flat closed unit ball `FlatClosedBall d` is a flat manifold. -/
theorem isFlatManifold_flatClosedBall (d : ℕ) :
    IsFlatManifold (𝓡∂ (d + 1)) (FlatClosedBall d) := by
  let _ : IsContMDiffRiemannianBundle
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro x u v w
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal d
  apply hiso.mfderiv_injective x
  rw [map_zero, hiso.mfderiv_curvatureTensor,
    curvatureTensor_leviCivitaConnection_model_space (flatClosedBallVal d x)]
  simp

/-- The flat closed unit ball `FlatClosedBall d` has nonnegative curvature operator. -/
theorem hasNonnegCurvatureOperator_flatClosedBall (d : ℕ) :
    HasNonnegCurvatureOperator (𝓡∂ (d + 1)) (FlatClosedBall d) :=
  hasNonnegCurvatureOperator_of_isFlatManifold (𝓡∂ (d + 1)) (isFlatManifold_flatClosedBall d)

/-- The flat closed unit ball `FlatClosedBall d` is Ricci-flat. -/
theorem isRicciFlatManifold_flatClosedBall (d : ℕ) :
    IsRicciFlatManifold (𝓡∂ (d + 1)) (FlatClosedBall d) :=
  isRicciFlatManifold_of_isFlatManifold (𝓡∂ (d + 1)) (isFlatManifold_flatClosedBall d)

end FlatClosedBallWitnesses

end PaperLib.Geometry.Riemannian

end
