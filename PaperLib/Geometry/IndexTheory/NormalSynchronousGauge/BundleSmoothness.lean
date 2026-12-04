/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.RadialTransport
public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.UniformBounds
public import TauCeti.Dynamics.Flow.Variational
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Topology.VectorBundle.Radius

/-!
# Smoothness and Uniform `C^L` Bounds for Radial Bundle Parallel Transport

Establishes smooth parameter dependence for finite-dimensional linear ODE propagators,
global `C^∞` regularity of radial parallel transport and synchronous sections on normal balls,
joint `(x₀, y)` smoothness in local orthonormal bundle frames, `O(n)` equivariance of iterated
Fréchet derivatives, and compact-manifold uniform `C^L` geometric and bundle bounds.

## Main declarations

- `TauCeti.contDiffOn_linear_propagator_of_contDiffOn`: smooth parameter dependence on `U × [0, 1]`
  for finite-dimensional linear ODE propagators `Ψ' = A * Ψ`, `Ψ(0) = 1`.
- `TauCeti.opNorm_radialParallelBundle_le`, `TauCeti.opNorm_radialParallelBundle_symm_le`,
  `TauCeti.inner_radialParallelBundle_symm_frame`: operator norm and adjoint identities for
  `radialParallelBundle`.
- `TauCeti.frameRadialPropagatorOn`, `TauCeti.contDiffOn_frameRadialPropagator`,
  `TauCeti.contMDiffOn_radialParallelBundle_normalMap`,
  `TauCeti.contDiffOn_radialParallelBundle_symm_comp`: `C^∞` regularity of frame propagators,
  transported sections in normal coordinates, and synchronous pullbacks.
- `TauCeti.radialParallelSection`, `TauCeti.radialParallelSection_riemannianExp`,
  `TauCeti.radialParallelSection_normalMap`, `TauCeti.radialParallelSection_self`,
  `TauCeti.inner_radialParallelSection`, `TauCeti.contMDiffOn_radialParallelBundle_section`:
  radial parallel (synchronous) bundle sections on normal balls and their `C^∞` regularity.
- `TauCeti.exists_local_bundleFrame_radialParallel_contDiffOn`,
  `TauCeti.norm_iteratedFDeriv_inner_radialParallelBundle_changeBasis`: local joint `(x₀, y)`
  `C^∞` regularity in orthonormal bundle frames and exact `O(n)` equivariance of iterated Fréchet
  derivatives.
- `TauCeti.exists_uniform_radialFrameCover`, `TauCeti.exists_uniform_bundleRadial_bounds`:
  compact-manifold uniform normal radii, radial frame covers, positive volume-density lower bounds,
  and uniform `C^L` bounds on metric, inverse metric, volume density, and bundle parallel transport.
- `TauCeti.bundleSmoothness_sphere_fin2_witness`: non-vacuity witness on the round 2-sphere
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Finset Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix NNReal Topology

namespace TauCeti

private theorem eq_of_totalSpace_mk_eq {M F : Type*} {V : M → Type*} {α : Type*}
    (f : ∀ x, V x → α) {x₁ x₂ : M} {z₁ : V x₁} {z₂ : V x₂}
    (h : TotalSpace.mk' F x₁ z₁ = TotalSpace.mk' F x₂ z₂) : f x₁ z₁ = f x₂ z₂ := by
  obtain ⟨hx, h₂⟩ := Bundle.TotalSpace.ext_iff.mp h
  dsimp only at hx h₂; subst hx; rw [eq_of_heq h₂]

/-! ### 1. Smooth parameter dependence for finite-dimensional linear ODE propagators -/

section LinearPropagator

/-- **Smooth parameter dependence for finite-dimensional linear ODE propagators**: if
`A : P → ℝ → (B →L[ℝ] B)` is `C^∞` on an open set `O ⊇ U × [0, 1]` and
`Ψ : P → ℝ → (B →L[ℝ] B)` satisfies `Ψ p 0 = 1` and `(Ψ p)' t = A p t * Ψ p t` on `[0, 1]`
for every `p ∈ U`, then `(p, t) ↦ Ψ p t` is `C^∞` on `U × [0, 1]`. -/
theorem contDiffOn_linear_propagator_of_contDiffOn
    {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {U : Set P} {O : Set (P × ℝ)} {A Ψ : P → ℝ → (B →L[ℝ] B)}
    (hU : IsOpen U) (hO : IsOpen O) (hUO : U ×ˢ Set.Icc (0 : ℝ) 1 ⊆ O)
    (hA : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ A q.1 q.2) O)
    (hΨ₀ : ∀ p ∈ U, Ψ p 0 = 1)
    (hΨ_deriv : ∀ p ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (Ψ p) (A p t * Ψ p t) t) :
    ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ Ψ q.1 q.2) (U ×ˢ Set.Icc (0 : ℝ) 1) := by
  rintro ⟨p₀, t₀⟩ ⟨hp₀, ht₀⟩
  have hΨ₀_cont : ContinuousOn (Ψ p₀) (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    (hΨ_deriv p₀ hp₀ t ht).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨ₀_cont
  let R : ℝ := max M 0 + 1
  let X := P × (B →L[ℝ] B)
  let O' : Set (ℝ × X) := {q | (q.2.1, q.1) ∈ O}
  have hO'_open : IsOpen O' :=
    hO.preimage ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
  let K : Set (ℝ × X) := Set.Icc (0 : ℝ) 1 ×ˢ ({p₀} ×ˢ Metric.closedBall (0 : B →L[ℝ] B) R)
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod (isCompact_singleton.prod (isCompact_closedBall _ _))
  have hKO' : K ⊆ O' := fun q hq ↦ by
    have hp : q.2.1 = p₀ := Set.mem_singleton_iff.mp hq.2.1
    exact hUO ⟨hp ▸ hp₀, hq.1⟩
  let F : ℝ × X → X := fun q ↦ (0, A q.2.1 q.1 * q.2.2)
  have hF_cd : ContDiffOn ℝ ∞ F O' :=
    contDiffOn_const.prodMk
      ((hA.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).contDiffOn
        fun _ hq ↦ hq).mul (contDiff_snd.comp contDiff_snd).contDiffOn)
  obtain ⟨G, hG, hGc, -, -, hGeq⟩ :=
    hF_cd.exists_contDiff_eventuallyEq_on_isCompact hK_comp hO'_open hKO'
  let W_eq : Set (ℝ × X) := interior {q : ℝ × X | G q = F q}
  have hKW : K ⊆ W_eq := fun q hq ↦ mem_interior_iff_mem_nhds.mpr (hGeq q hq)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hGc (hG.of_le (by simp)) one_ne_zero
  let v : ℝ → X → X := fun t x ↦ G (t, x)
  have hS : LipschitzWith (max 0 C) (timeDependentSuspension v) := by
    convert (LipschitzWith.const (1 : ℝ)).prodMk hC using 1
    funext ⟨t, x⟩; simp [v]
  let φ : ℝ → X → X := timeDependentFlow v hS 0
  have hφ_cd : ContDiff ℝ ∞ (fun q : P × ℝ ↦ (φ q.2 (q.1, 1)).2) := by
    rw [contDiff_infty]; intro m
    have hflow := contDiff_timeDependentFlow hS m (hG.of_le (by simp))
    have hin : ContDiff ℝ (m + 1) (fun q : P × ℝ ↦ (((0 : ℝ), q.2), (q.1, (1 : B →L[ℝ] B)))) :=
      (contDiff_const.prodMk contDiff_snd).prodMk (contDiff_fst.prodMk contDiff_const)
    exact (contDiff_snd.comp (hflow.comp hin)).of_le (by exact_mod_cast Nat.le_succ m)
  have hv_lip : ∀ t : ℝ, LipschitzOnWith C (v t) Set.univ := fun t ↦
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [v, Prod.dist_eq] using hC.dist_le_mul (t, x) (t, y)).lipschitzOnWith
  have hγ₀_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t, (p₀, Ψ p₀ t)) ∈ K := fun t ht ↦
    ⟨ht, Set.mem_singleton p₀, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hM t ht).trans ((le_max_left M 0).trans (by linarith))⟩
  have hφ_p₀ : Set.EqOn (fun t ↦ φ t (p₀, 1)) (fun t ↦ (p₀, Ψ p₀ t)) (Set.Icc (0 : ℝ) 1) :=
    ODE_solution_unique_of_mem_Icc_right (fun t _ ↦ hv_lip t)
      (fun t _ ↦ (hasDerivAt_timeDependentFlow v hS 0 t (p₀, 1)).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_timeDependentFlow v hS 0 t (p₀, 1)).hasDerivWithinAt)
      (fun _ _ ↦ Set.mem_univ _) (continuousOn_const.prodMk hΨ₀_cont)
      (fun t ht ↦ by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
        have hGF : v t (p₀, Ψ p₀ t) = F (t, (p₀, Ψ p₀ t)) := interior_subset (hKW (hγ₀_mem t ht'))
        rw [hGF]; exact ((hasDerivAt_const t p₀).prodMk (hΨ_deriv p₀ hp₀ t ht')).hasDerivWithinAt)
      (fun _ _ ↦ Set.mem_univ _) (by simp [φ, hΨ₀ p₀ hp₀])
  have hmap_cont : Continuous fun q : ℝ × P ↦ (q.1, φ q.1 (q.2, 1)) :=
    continuous_fst.prodMk ((continuous_timeDependentFlow v hS).comp
      ((continuous_const.prodMk continuous_fst).prodMk (continuous_snd.prodMk continuous_const)))
  obtain ⟨T', V₁, -, hV₁_open, hIT', hp₀V₁, hsub⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_singleton (x := p₀)) (isOpen_interior.preimage hmap_cont) fun q hq ↦ by
      have hp : q.2 = p₀ := Set.mem_singleton_iff.mp hq.2
      have hEq : φ q.1 (p₀, 1) = (p₀, Ψ p₀ q.1) := hφ_p₀ hq.1
      rw [Set.mem_preimage, hp, hEq]; exact hKW (hγ₀_mem q.1 hq.1)
  let V : Set P := U ∩ V₁
  have hp₀V : p₀ ∈ V := ⟨hp₀, hp₀V₁ rfl⟩
  have hφ_eq : ∀ p ∈ V, ∀ t ∈ Set.Icc (0 : ℝ) 1, (φ t (p, 1)).2 = Ψ p t := by
    intro p hp
    have hmemW : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t, φ t (p, 1)) ∈ W_eq := fun t ht ↦
      hsub (Set.mk_mem_prod (hIT' ht) hp.2)
    have hfst : Set.EqOn (fun t ↦ (φ t (p, 1)).1) (fun _ ↦ p) (Set.Icc (0 : ℝ) 1) :=
      ODE_solution_unique_of_mem_Icc_right (v := fun _ _ ↦ (0 : P)) (K := 0)
        (fun _ _ ↦ (LipschitzWith.const (0 : P)).lipschitzOnWith)
        (fun t _ ↦ ((hasDerivAt_timeDependentFlow v hS 0 t (p, 1)).hasFDerivAt.fst
          |>.hasDerivAt).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          have hd := (hasDerivAt_timeDependentFlow v hS 0 t (p, 1)).hasFDerivAt.fst.hasDerivAt
          have hGF : v t (φ t (p, 1)) = F (t, φ t (p, 1)) :=
            interior_subset (hmemW t ⟨ht.1, ht.2.le⟩)
          have hd' : HasDerivAt (fun s ↦ (φ s (p, 1)).1) 0 t := by
            convert hd using 1
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
              one_smul, ContinuousLinearMap.coe_fst']
            rw [hGF]
          exact hd'.hasDerivWithinAt)
        (fun _ _ ↦ Set.mem_univ _) continuousOn_const
        (fun t _ ↦ (hasDerivAt_const t p).hasDerivWithinAt) (fun _ _ ↦ Set.mem_univ _)
        (by simp [φ])
    have hA_cont : ContinuousOn (fun t : ℝ ↦ A p t) (Set.Icc (0 : ℝ) 1) :=
      hA.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
        hUO ⟨hp.1, ht⟩
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
    let L₀ : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
    have hlip : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        LipschitzOnWith L₀ (fun Y : B →L[ℝ] B ↦ A p t * Y) Set.univ := fun t ht ↦
      (LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
        exact (ContinuousLinearMap.opNorm_comp_le (A p t) (Y₁ - Y₂)).trans
          (mul_le_mul_of_nonneg_right ((hL t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _))
            (norm_nonneg _))).lipschitzOnWith
    exact ODE_solution_unique_of_mem_Icc_right hlip
      (fun t _ ↦ ((hasDerivAt_timeDependentFlow v hS 0 t (p, 1)).hasFDerivAt.snd
        |>.hasDerivAt).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
        have hd := (hasDerivAt_timeDependentFlow v hS 0 t (p, 1)).hasFDerivAt.snd.hasDerivAt
        have hGF : v t (φ t (p, 1)) = F (t, φ t (p, 1)) := interior_subset (hmemW t ht')
        have h1 : (φ t (p, 1)).1 = p := hfst ht'
        have hd' : HasDerivAt (fun s ↦ (φ s (p, 1)).2) (A p t * (φ t (p, 1)).2) t := by
          convert hd using 1
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
            one_smul, ContinuousLinearMap.coe_snd']
          rw [hGF]
          exact congrArg (fun x ↦ A x t * (φ t (p, 1)).2) h1.symm
        exact hd'.hasDerivWithinAt)
      (fun _ _ ↦ Set.mem_univ _)
      (fun t ht ↦ (hΨ_deriv p hp.1 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hΨ_deriv p hp.1 t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (fun _ _ ↦ Set.mem_univ _) (by simp [φ, hΨ₀ p hp.1])
  have hev : (fun q : P × ℝ ↦ Ψ q.1 q.2) =ᶠ[𝓝[U ×ˢ Set.Icc (0 : ℝ) 1] (p₀, t₀)]
      fun q : P × ℝ ↦ (φ q.2 (q.1, 1)).2 := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [((hU.inter hV₁_open).prod isOpen_univ).mem_nhds ⟨hp₀V, trivial⟩] with q hq hqU
    exact (hφ_eq q.1 hq.1 q.2 hqU.2).symm
  exact hφ_cd.contDiffWithinAt.congr_of_eventuallyEq hev (hφ_eq p₀ hp₀V t₀ ht₀).symm

end LinearPropagator

/-! ### 2. Normal-ball slice smoothness and synchronous bundle sections -/

section SliceSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- Operator norm bound `‖(radialParallelBundle ...).toLinearIsometry.toContinuousLinearMap‖ ≤ 1`.
-/
theorem opNorm_radialParallelBundle_le (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (v : TangentSpace I x₀) :
    ‖(radialParallelBundle cov hcov x₀ v).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
  (radialParallelBundle cov hcov x₀ v).toLinearIsometry.norm_toContinuousLinearMap_le

/-- Operator norm bound
`‖(radialParallelBundle ...).symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1`. -/
theorem opNorm_radialParallelBundle_symm_le (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (v : TangentSpace I x₀) :
    ‖(radialParallelBundle cov hcov x₀ v).symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
  (radialParallelBundle cov hcov x₀ v).symm.toLinearIsometry.norm_toContinuousLinearMap_le

/-- Adjoint identity `⟪(radialParallelBundle ...).symm s, w⟫ = ⟪s, radialParallelBundle ... w⟫`. -/
theorem inner_radialParallelBundle_symm_frame (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (v : TangentSpace I x₀)
    (s : V (riemannianExp I M x₀ v)) (w : V x₀) :
    ⟪(radialParallelBundle cov hcov x₀ v).symm s, w⟫_ℝ =
      ⟪s, radialParallelBundle cov hcov x₀ v w⟫_ℝ := by
  let T := radialParallelBundle cov hcov x₀ v
  rw [← T.inner_map_map (T.symm s) w, T.apply_symm_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- Rank-one expansion of `bundleFrameConnOp` derived purely from its coordinate API. -/
private theorem bundleFrameConnOp_eq_sum_rankOne {d : ℕ} (cov : CovariantDerivative I F V)
    (u : Fin d → (x : M) → V x) (q : M) (X : TangentSpace I q) :
    bundleFrameConnOp cov u q X = ∑ a : Fin d, ∑ b : Fin d,
      bundleFrameConnCoeff cov u a b q X •
        InnerProductSpace.rankOne ℝ (EuclideanSpace.basisFun (Fin d) ℝ a)
          (EuclideanSpace.basisFun (Fin d) ℝ b) := by
  classical
  ext z a
  rw [bundleFrameConnOp_apply_coord,
    ← EuclideanSpace.basisFun_inner (Fin d) ℝ
      ((∑ x : Fin d, ∑ i : Fin d, bundleFrameConnCoeff cov u x i q X •
        InnerProductSpace.rankOne ℝ (EuclideanSpace.basisFun (Fin d) ℝ x)
          (EuclideanSpace.basisFun (Fin d) ℝ i)) z) a]
  simp only [sum_apply, smul_apply, inner_sum, real_inner_smul_right,
    InnerProductSpace.rankOne_apply]
  simp only [EuclideanSpace.basisFun_inner,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- Smoothness of `bundleFrameConnOp` along a smooth family of basepoints and tangent vectors
parameterized by an open set `O ⊆ Q`. -/
private theorem contDiffOn_bundleFrameConnOp_of_contMDiffOn
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {d : ℕ}
    {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W)
    {O : Set Q} {γ : Q → M} {γ' : ∀ q : Q, TangentSpace I (γ q)}
    (hγ : ContMDiffOn 𝓘(ℝ, Q) I ∞ γ O) (hγW : Set.MapsTo γ O W)
    (hγ' : ContMDiffOn 𝓘(ℝ, Q) I.tangent ∞ (fun q ↦ TotalSpace.mk' E (γ q) (γ' q)) O) :
    ContDiffOn ℝ ∞ (fun q : Q ↦ bundleFrameConnOp cov u (γ q) (γ' q)) O := by
  have hcovOn := CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (F := F)
    (n := (⊤ : ℕ∞)) cov hW
  have hcoeff (a b : Fin d) :
      ContDiffOn ℝ ∞ (fun q : Q ↦ bundleFrameConnCoeff cov u a b (γ q) (γ' q)) O := by
    simp_rw [bundleFrameConnCoeff_def]; rw [← contMDiffOn_iff_contDiffOn]
    have hcov_ub : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] F)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] V y) y (cov (u b) y)) W := by
      have hub : CMDiff[W] ((⊤ : ℕ∞) + 1) (T% (u b)) := by simpa using hu.contMDiffOn b
      simpa using hcovOn.contMDiff hub
    exact ContMDiffOn.inner_bundle ((hcov_ub.comp hγ hγW).clm_bundle_apply hγ')
      ((hu.contMDiffOn a).comp hγ hγW)
  simp_rw [bundleFrameConnOp_eq_sum_rankOne]
  exact ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ (hcoeff a b).smul contDiffOn_const

/-- Chain-rule identification of the time-direction differential `d/dt|_{t} Φ(p, t)` with the
radial exponential velocity `d(exp_q)_{t v}(v)`. -/
private theorem mfderiv_radial_time_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : P × ℝ → M} {p : P} {t : ℝ} {q : M} {v : TangentSpace I q}
    (hΦ_md : MDifferentiableAt 𝓘(ℝ, P × ℝ) I Φ (p, t))
    (hv_dom : t • v ∈ expDomain I M q)
    (hslice : ∀ s : ℝ, Φ (p, s) = riemannianExp I M q (s • v)) :
    mfderiv 𝓘(ℝ, P × ℝ) I Φ (p, t) (0, (1 : ℝ)) =
      mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) (t • v) v := by
  have hι : HasFDerivAt (fun s : ℝ ↦ (p, s)) (ContinuousLinearMap.inr ℝ P ℝ) t :=
    (hasFDerivAt_const p t).prodMk (hasFDerivAt_id t)
  have hcomp := mfderiv_comp_apply t hΦ_md hι.differentiableAt.mdifferentiableAt (1 : ℝ)
  have hι_mf : mfderiv 𝓘(ℝ) 𝓘(ℝ, P × ℝ) (fun s : ℝ ↦ (p, s)) t (1 : ℝ) = (0, (1 : ℝ)) := by
    rw [hι.hasMFDerivAt.mfderiv]; rfl
  rw [hι_mf] at hcomp
  let vE : E := v
  have hlin : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, TangentSpace I q) (fun s : ℝ ↦ s • v) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight vE) :=
    ((hasFDerivAt_id (𝕜 := ℝ) t).smul_const vE).hasMFDerivAt
  have hexp : HasMFDerivAt 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) (t • v)
      (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) (t • v)) :=
    ((contMDiffAt_riemannianExp hv_dom).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp2 : mfderiv 𝓘(ℝ) I (riemannianExp I M q ∘ fun s : ℝ ↦ s • v) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) (t • v) v := by
    have h1 := mfderiv_comp_apply t hexp.mdifferentiableAt hlin.mdifferentiableAt (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ, TangentSpace I q) (fun s : ℝ ↦ s • v) t (1 : ℝ) = v := by
      rw [hlin.mfderiv]
      exact one_smul ℝ vE
    exact h1.trans (congrArg (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) (t • v)) h2)
  have hfun : Φ ∘ (fun s : ℝ ↦ (p, s)) = riemannianExp I M q ∘ (fun s : ℝ ↦ s • v) :=
    funext hslice
  rw [← hcomp, hfun, hcomp2]

/-- Time-1 frame radial propagator restricted to `U` (defaulting to `1` outside `U`). -/
def frameRadialPropagatorOn {n d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hray : ∀ y ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • e.repr.symm y ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • e.repr.symm y) ∈ W)
    (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hy : y ∈ U then
    frameRadialPropagator cov hW hu x₀ (e.repr.symm y) (hray y hy) 1
  else 1

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- Evaluates `frameRadialPropagatorOn` at an interior ray coordinate `y ∈ U`. -/
@[simp]
theorem frameRadialPropagatorOn_of_mem {n d : ℕ} {W : Set M} {u : Fin d → (x : M) → V x}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hray : ∀ y ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • e.repr.symm y ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • e.repr.symm y) ∈ W)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U) :
    frameRadialPropagatorOn cov hW hu x₀ e hray y =
      frameRadialPropagator cov hW hu x₀ (e.repr.symm y) (hray y hy) 1 := by
  classical simp [frameRadialPropagatorOn, hy]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private theorem contDiffOn_frameRadialPropagator_on {n d : ℕ} {W : Set M}
    {u : Fin d → (x : M) → V x} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hray : ∀ y ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • e.repr.symm y ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • e.repr.symm y) ∈ W) :
    ContDiffOn ℝ ∞ (frameRadialPropagatorOn cov hW hu x₀ e hray) U := by
  classical
  let Vn := EuclideanSpace ℝ (Fin n)
  let Φ : Vn × ℝ → M := fun q ↦ riemannianExp I M x₀ (q.2 • e.repr.symm q.1)
  let O : Set (Vn × ℝ) := {q : Vn × ℝ | q.2 • e.repr.symm q.1 ∈ expDomain I M x₀ ∧ Φ q ∈ W}
  have hsmul_cd : ContDiff ℝ ∞ (fun q : Vn × ℝ ↦ q.2 • e.repr.symm q.1) :=
    contDiff_snd.smul (e.repr.symm.toContinuousLinearEquiv.contDiff.comp contDiff_fst)
  have hO₁_open : IsOpen {q : Vn × ℝ | q.2 • e.repr.symm q.1 ∈ expDomain I M x₀} :=
    (isOpen_expDomain x₀).preimage hsmul_cd.continuous
  have hΦ_cd : ContMDiffOn 𝓘(ℝ, Vn × ℝ) I ∞ Φ {q | q.2 • e.repr.symm q.1 ∈ expDomain I M x₀} :=
    (contMDiffOn_riemannianExp x₀).comp hsmul_cd.contMDiff.contMDiffOn fun _ hq ↦ hq
  have hO_open : IsOpen O := hΦ_cd.continuousOn.isOpen_inter_preimage hO₁_open hW
  have hUO : U ×ˢ Set.Icc (0 : ℝ) 1 ⊆ O := fun q hq ↦ hray q.1 hq.1 q.2 hq.2
  have hΦ_O : ContMDiffOn 𝓘(ℝ, Vn × ℝ) I ∞ Φ O := hΦ_cd.mono fun _ hq ↦ hq.1
  have hA_cd : ContDiffOn ℝ ∞
      (fun q : Vn × ℝ ↦ -bundleFrameConnOp (F := F) cov u (Φ q)
        (mfderiv 𝓘(ℝ, Vn × ℝ) I Φ q (0, 1))) O :=
    (contDiffOn_bundleFrameConnOp_of_contMDiffOn cov hW hu hΦ_O (fun _ hq ↦ hq.2)
      (hΦ_O.contMDiffOn_totalSpaceMk_mfderiv_apply (by simp) hO_open (0, (1 : ℝ)))).neg
  let Ψ : Vn → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := fun y t ↦
    if hy : y ∈ U then frameRadialPropagator cov hW hu x₀ (e.repr.symm y) (hray y hy) t else 1
  have hΨ_cd := contDiffOn_linear_propagator_of_contDiffOn (P := Vn) (B := EuclideanSpace ℝ (Fin d))
    (A := fun y t ↦ -bundleFrameConnOp (F := F) cov u (Φ (y, t))
      (mfderiv 𝓘(ℝ, Vn × ℝ) I Φ (y, t) (0, 1)))
    (Ψ := Ψ) hU hO_open hUO hA_cd
    (fun y hy ↦ by
      dsimp only [Ψ]; split_ifs with h'
      · exact frameRadialPropagator_zero (V := V) cov hW hu x₀ (e.repr.symm y) (hray y h')
      · exact absurd hy h')
    fun y hy t ht ↦ by
      have hfun : Ψ y = frameRadialPropagator cov hW hu x₀ (e.repr.symm y) (hray y hy) := by
        funext s; dsimp only [Ψ]; split_ifs with h'
        · rfl
        · exact absurd hy h'
      have hvel := mfderiv_radial_time_eq (q := x₀) (v := e.repr.symm y)
        ((hΦ_O.contMDiffAt (hO_open.mem_nhds (hUO ⟨hy, ht⟩))).mdifferentiableAt (by simp))
        (hray y hy t ht).1 (fun _ ↦ rfl)
      rw [hfun, hvel]
      exact hasDerivAt_frameRadialPropagator cov hW hu x₀ (e.repr.symm y) (hray y hy) ht
  refine (hΨ_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun y hy ↦ ⟨hy, zero_le_one, le_rfl⟩).congr fun y hy ↦ ?_
  simp [frameRadialPropagatorOn, Ψ, hy]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- `C^∞` smoothness of `frameRadialPropagatorOn` on `Metric.ball 0 r`. -/
theorem contDiffOn_frameRadialPropagator {n d : ℕ} {W : Set M}
    {u : Fin d → (x : M) → V x} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hW : IsOpen W) (hu : IsLocalFrameOn I F ∞ u W) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) {r : ℝ}
    (hray : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • e.repr.symm y ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • e.repr.symm y) ∈ W) :
    ContDiffOn ℝ ∞ (frameRadialPropagatorOn cov hW hu x₀ e hray) (Metric.ball 0 r) :=
  contDiffOn_frameRadialPropagator_on cov hW hu x₀ e Metric.isOpen_ball hray

/-- On any ball where every radial ray admits a smooth orthonormal frame cover,
`y ↦ (normalMap x₀ e y, radialParallelBundle cov hcov x₀ (∑ i, y i • e i) w)` is `C^∞`. -/
theorem contMDiffOn_radialParallelBundle_normalMap {n : ℕ}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) {r : ℝ}
    (hcov_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      HasRadialFrameCover I F V x₀ (e.repr.symm y))
    (w : V x₀) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (I.prod 𝓘(ℝ, F)) ∞
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        TotalSpace.mk' F (normalMap I M x₀ e y)
          (radialParallelBundle cov hcov x₀ (∑ i, y i • e i) w))
      (Metric.ball 0 r) := by
  intro y₀ hy₀
  let Vn := EuclideanSpace ℝ (Fin n)
  let d := Module.finrank ℝ F
  obtain ⟨W, u, hW, hu, hu_orth, hray₀⟩ :=
    (hasRadialFrameCover_def (I := I) (F := F) (V := V) x₀ (e.repr.symm y₀)).mp
      (hcov_ball y₀ hy₀)
  have hsmul_cont : Continuous fun q : Vn × ℝ ↦ q.2 • e.repr.symm q.1 :=
    continuous_snd.smul (e.repr.symm.continuous.comp continuous_fst)
  have hO₁_open : IsOpen {q : Vn × ℝ | q.2 • e.repr.symm q.1 ∈ expDomain I M x₀} :=
    (isOpen_expDomain x₀).preimage hsmul_cont
  have hΦ_cont : ContinuousOn (fun q : Vn × ℝ ↦ riemannianExp I M x₀ (q.2 • e.repr.symm q.1))
      {q | q.2 • e.repr.symm q.1 ∈ expDomain I M x₀} :=
    (contMDiffOn_riemannianExp x₀).continuousOn.comp hsmul_cont.continuousOn fun _ hq ↦ hq
  have hO_open : IsOpen {q : Vn × ℝ | q.2 • e.repr.symm q.1 ∈ expDomain I M x₀ ∧
      riemannianExp I M x₀ (q.2 • e.repr.symm q.1) ∈ W} :=
    hΦ_cont.isOpen_inter_preimage hO₁_open hW
  obtain ⟨U₁, T', hU₁_open, -, hy₀U₁, hIT', hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := y₀)) isCompact_Icc hO_open fun q hq ↦ by
      have h0 := hray₀ q.2 hq.2
      rw [← Set.mem_singleton_iff.mp hq.1] at h0
      exact h0
  let U : Set Vn := U₁ ∩ Metric.ball 0 r
  have hU_open : IsOpen U := hU₁_open.inter Metric.isOpen_ball
  have hy₀U : y₀ ∈ U := ⟨hy₀U₁ rfl, hy₀⟩
  have hrayU : ∀ y ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • e.repr.symm y ∈ expDomain I M x₀ ∧ riemannianExp I M x₀ (t • e.repr.symm y) ∈ W :=
    fun y hy t ht ↦ hsub (Set.mk_mem_prod hy.1 (hIT' ht))
  have hΨ_cd := contDiffOn_frameRadialPropagator_on cov hW hu x₀ e hU_open hrayU
  let b₀ := bundleFrameOrthonormalBasis hu hu_orth (mem_of_radialRay_zero (hrayU y₀ hy₀U))
  have hnormU : ContMDiffOn 𝓘(ℝ, Vn) I ∞ (normalMap I M x₀ e) U := by
    have hfn : normalMap I M x₀ e = riemannianExp I M x₀ ∘ (e.repr.symm.toContinuousLinearEquiv) :=
      funext (normalMap_eq_riemannianExp_repr_symm x₀ e)
    rw [hfn]
    exact (contMDiffOn_riemannianExp x₀).comp
      e.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn fun y hy ↦ by
        have h1 : (e.repr.symm y) ∈ expDomain I M x₀ := by
          have hr1 := (hrayU y hy 1 ⟨zero_le_one, le_rfl⟩).1
          rwa [one_smul] at hr1
        exact h1
  have hnormW : Set.MapsTo (normalMap I M x₀ e) U W := fun y hy ↦ by
    rw [normalMap_eq_riemannianExp_repr_symm]
    simpa only [one_smul] using (hrayU y hy 1 ⟨zero_le_one, le_rfl⟩).2
  have hsum_cd : ContMDiffOn 𝓘(ℝ, Vn) (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (normalMap I M x₀ e y)
        (∑ a : Fin d, (frameRadialPropagatorOn cov hW hu x₀ e hrayU y (b₀.repr w) a) •
          u a (normalMap I M x₀ e y))) U := by
    refine ContMDiffOn.sum_sectionAlong (F := F) (V := V) Finset.univ
      (fun a y ↦ (frameRadialPropagatorOn cov hW hu x₀ e hrayU y (b₀.repr w) a) •
        u a (normalMap I M x₀ e y)) hnormU fun a _ ↦ ?_
    have hcoeff : ContMDiffOn 𝓘(ℝ, Vn) 𝓘(ℝ) ∞
        (fun y ↦ frameRadialPropagatorOn cov hW hu x₀ e hrayU y (b₀.repr w) a) U :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) a).contDiff.comp_contDiffOn
        (hΨ_cd.clm_apply contDiffOn_const))).contMDiffOn
    exact hcoeff.smul_totalSpace ((hu.contMDiffOn a).comp hnormU hnormW)
  have heqU : Set.EqOn
      (fun y : Vn ↦ TotalSpace.mk' F (normalMap I M x₀ e y)
        (radialParallelBundle cov hcov x₀ (∑ i, y i • e i) w))
      (fun y : Vn ↦ TotalSpace.mk' F (normalMap I M x₀ e y)
        (∑ a : Fin d, (frameRadialPropagatorOn cov hW hu x₀ e hrayU y (b₀.repr w) a) •
          u a (normalMap I M x₀ e y))) U := fun y hy ↦ by
    have hray_sum : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        t • (∑ i, y i • e i) ∈ expDomain I M x₀ ∧
          riemannianExp I M x₀ (t • (∑ i, y i • e i)) ∈ W := fun t ht ↦ by
      rw [e.sum_repr_symm]; exact hrayU y hy t ht
    have hmk1 := totalSpace_mk_radialParallelBundle_eq_frameRadialParallel cov hcov hW hu hu_orth
      x₀ (∑ i, y i • e i) hray_sum w
    have hsum_eq : ∑ a : Fin d, (frameRadialPropagatorOn cov hW hu x₀ e hrayU y (b₀.repr w) a) •
          u a (normalMap I M x₀ e y) =
        radialParallelBundle cov hcov x₀ (∑ i, y i • e i) w := by
      refine (eq_sum_frame_of_inner_eq hu hu_orth (hnormW hy) _ _ fun a ↦ ?_).symm
      have hinner := eq_of_totalSpace_mk_eq (fun q z ↦ ⟪u a q, z⟫_ℝ) hmk1
      dsimp only at hinner
      change ⟪u a (riemannianExp I M x₀ (∑ i, y i • e i)), _⟫_ℝ = _
      have hfr := inner_frameRadialParallel_frame cov hcov hW hu hu_orth x₀
        (∑ i, y i • e i) hray_sum (1 : ℝ) ⟨zero_le_one, le_rfl⟩ w a
      rw [hinner]
      refine hfr.trans ?_
      rw [frameRadialPropagatorOn_of_mem _ _ _ _ _ _ hy]
      have hprop_eq : frameRadialPropagator cov hW hu x₀ (∑ i, y i • e i) hray_sum 1 =
          frameRadialPropagator cov hW hu x₀ (e.repr.symm y) (hrayU y hy) 1 := by
        congr 1; exact e.sum_repr_symm y
      rw [hprop_eq]
    exact congrArg (TotalSpace.mk' F (normalMap I M x₀ e y)) hsum_eq.symm
  exact ((hsum_cd.congr heqU).contMDiffAt (hU_open.mem_nhds hy₀U)).contMDiffWithinAt

/-- Radial parallel (synchronous) bundle section extending `w ∈ V x₀` across the exponential image
`riemannianExp I M x₀ '' Metric.ball 0 r` via `riemannianLog`, and `0` outside. -/
def radialParallelSection (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} (r : ℝ) (w : V x₀) (q : M) : V q := by
  classical
  exact if hq : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r then
    ((riemannianLog_def (I := I) (M := M) x₀ (Metric.ball 0 r) ▸
      Function.invFunOn_eq hq) :
        riemannianExp I M x₀ (riemannianLog I M x₀ (Metric.ball 0 r) q) = q) ▸
      radialParallelBundle cov hcov x₀ (riemannianLog I M x₀ (Metric.ball 0 r) q) w
  else 0

/-- Evaluation of `radialParallelSection` at `riemannianExp I M x₀ v` on a normal ball. -/
@[simp]
theorem radialParallelSection_riemannianExp (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r)) (w : V x₀)
    {v : TangentSpace I x₀} (hv : v ∈ Metric.ball 0 r) :
    radialParallelSection cov hcov r w (riemannianExp I M x₀ v) =
      radialParallelBundle cov hcov x₀ v w := by
  classical
  have hq : riemannianExp I M x₀ v ∈ riemannianExp I M x₀ '' Metric.ball 0 r :=
    Set.mem_image_of_mem _ hv
  have hmk : TotalSpace.mk' F (riemannianExp I M x₀ v)
        (radialParallelSection cov hcov r w (riemannianExp I M x₀ v)) =
      TotalSpace.mk' F (riemannianExp I M x₀ v) (radialParallelBundle cov hcov x₀ v w) := by
    simp only [radialParallelSection, hq, ↓reduceDIte]
    have hcast : ∀ (q₁ q₂ : M) (hq' : q₁ = q₂) (z : V q₁),
        TotalSpace.mk' F q₂ (hq' ▸ z) = TotalSpace.mk' F q₁ z := by
      intro q₁ q₂ hq' z; subst hq'; rfl
    rw [hcast _ _ _, riemannianLog_def, h.injOn.leftInvOn_invFunOn hv]
  exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp hmk).2

/-- Evaluation of `radialParallelSection` at `normalMap I M x₀ e y` on a normal ball. -/
@[simp]
theorem radialParallelSection_normalMap {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (w : V x₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    radialParallelSection cov hcov r w (normalMap I M x₀ e y) =
      radialParallelBundle cov hcov x₀ (∑ i, y i • e i) w := by
  have hv : ∑ i, y i • e i ∈ Metric.ball (0 : TangentSpace I x₀) r := by
    rw [e.sum_repr_symm]
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
  exact radialParallelSection_riemannianExp cov hcov h w hv

/-- Evaluation of `radialParallelSection` at the basepoint `x₀`. -/
@[simp]
theorem radialParallelSection_self (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r)) (w : V x₀) :
    radialParallelSection cov hcov r w x₀ = w := by
  have hmk : TotalSpace.mk' F x₀ (radialParallelSection cov hcov r w x₀) =
      TotalSpace.mk' F x₀ w :=
    (congrArg (fun p : M ↦ TotalSpace.mk' F p (radialParallelSection cov hcov r w p))
      (riemannianExp_zero (I := I) (M := M) x₀)).symm.trans
      ((congrArg (TotalSpace.mk' F (riemannianExp I M x₀ 0))
        (radialParallelSection_riemannianExp cov hcov h w h.zero_mem)).trans
        (radialParallelBundle_zero_totalSpace cov hcov x₀ w))
  exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp hmk).2

/-- `radialParallelSection` preserves inner products on `riemannianExp I M x₀ '' Metric.ball 0 r`.
-/
theorem inner_radialParallelSection (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ} (w₁ w₂ : V x₀)
    {q : M} (hq : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r) :
    ⟪radialParallelSection cov hcov r w₁ q, radialParallelSection cov hcov r w₂ q⟫_ℝ =
      ⟪w₁, w₂⟫_ℝ := by
  classical
  simp only [radialParallelSection, hq, ↓reduceDIte]
  have hcast : ∀ (q₁ q₂ : M) (hq' : q₁ = q₂) (z₁ z₂ : V q₁),
      ⟪hq' ▸ z₁, hq' ▸ z₂⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
    intro q₁ q₂ hq' z₁ z₂; subst hq'; rfl
  rw [hcast _ _ _]
  exact (radialParallelBundle cov hcov x₀ (riemannianLog I M x₀ (Metric.ball 0 r) q)).inner_map_map
    w₁ w₂

/-- `C^∞` smoothness of `radialParallelSection` on `riemannianExp I M x₀ '' Metric.ball 0 r`. -/
theorem contMDiffOn_radialParallelBundle_section (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (w : V x₀) :
    CMDiff[riemannianExp I M x₀ '' Metric.ball 0 r] ∞
      (T% (radialParallelSection cov hcov r w)) := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x₀)
  let logE : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I x₀))) :=
    fun q ↦ e.repr (riemannianLog I M x₀ (Metric.ball 0 r) q)
  have hlogE : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I x₀)))) ∞
      logE (riemannianExp I M x₀ '' Metric.ball 0 r) :=
    e.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn h.contMDiffOn_riemannianLog
  have hmaps : Set.MapsTo logE (riemannianExp I M x₀ '' Metric.ball 0 r) (Metric.ball 0 r) := by
    intro q hq
    simpa only [logE, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using
      riemannianLog_mem hq
  have hnorm_cd := contMDiffOn_radialParallelBundle_normalMap cov hcov x₀ e (r := r)
    (fun y hy ↦ hcov_ball (e.repr.symm y) (by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy)) w
  refine (hnorm_cd.comp hlogE hmaps).congr fun q hq ↦ ?_
  have hnm : normalMap I M x₀ e (logE q) = q := by
    rw [normalMap_eq_riemannianExp_repr_symm]
    simp only [logE, LinearIsometryEquiv.symm_apply_apply, riemannianLog_def,
      Function.invFunOn_eq hq]
  exact ((congrArg (fun p : M ↦ TotalSpace.mk' F p (radialParallelSection cov hcov r w p))
      hnm).symm.trans
    (congrArg (TotalSpace.mk' F (normalMap I M x₀ e (logE q)))
      (radialParallelSection_normalMap cov hcov h e w (hmaps hq))))

/-- Smoothness of the parallel-transport pullback
`y ↦ (radialParallelBundle cov hcov x₀ (∑ i, y i • e i)).symm (σ (normalMap I M x₀ e y))`
on `Metric.ball 0 r`. -/
theorem contDiffOn_radialParallelBundle_symm_comp {n : ℕ}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) {r : ℝ}
    (hcov_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      HasRadialFrameCover I F V x₀ (e.repr.symm y))
    {U : Set M} {σ : ∀ x : M, V x} (hσ : CMDiff[U] ∞ (T% σ))
    (hmap : normalMap I M x₀ e '' Metric.ball 0 r ⊆ U) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (radialParallelBundle cov hcov x₀ (∑ i, y i • e i)).symm
          (σ (normalMap I M x₀ e y)))
      (Metric.ball 0 r) := by
  have hfd : FiniteDimensional ℝ (V x₀) :=
    ((trivializationAt F V x₀).linearEquivAt ℝ x₀
      (FiberBundle.mem_baseSet_trivializationAt' x₀)).symm.finiteDimensional
  let b₀ := stdOrthonormalBasis ℝ (V x₀)
  have hnorm_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ (normalMap I M x₀ e)
      (Metric.ball 0 r) := by
    have hfn : normalMap I M x₀ e = riemannianExp I M x₀ ∘ (e.repr.symm.toContinuousLinearEquiv) :=
      funext (normalMap_eq_riemannianExp_repr_symm x₀ e)
    rw [hfn]
    refine (contMDiffOn_riemannianExp x₀).comp
      e.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn fun y hy ↦ ?_
    obtain ⟨W, u, -, -, -, hray⟩ :=
      (hasRadialFrameCover_def (I := I) (F := F) (V := V) x₀ _).mp (hcov_ball y hy)
    have h1 := (hray 1 ⟨zero_le_one, le_rfl⟩).1
    rw [one_smul] at h1
    exact h1
  have hcoord : ∀ a, ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ⟪b₀ a, (radialParallelBundle cov hcov x₀ (∑ i, y i • e i)).symm
          (σ (normalMap I M x₀ e y))⟫_ℝ) (Metric.ball 0 r) := fun a ↦ by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
          ⟪b₀ a, (radialParallelBundle cov hcov x₀ (∑ i, y i • e i)).symm
            (σ (normalMap I M x₀ e y))⟫_ℝ) =
        fun y : EuclideanSpace ℝ (Fin n) ↦
          ⟪radialParallelBundle cov hcov x₀ (∑ i, y i • e i) (b₀ a),
            σ (normalMap I M x₀ e y)⟫_ℝ := by
      funext y
      have hinner2 : ∀ (q₁ q₂ : M) (hq' : q₁ = q₂) (T : V x₀ ≃ₗᵢ[ℝ] V q₁) (s₂ : V q₂),
          ⟪b₀ a, T.symm (hq'.symm ▸ s₂)⟫_ℝ = ⟪T (b₀ a), hq'.symm ▸ s₂⟫_ℝ := by
        intro q₁ q₂ hq' T s₂; subst hq'
        rw [← T.inner_map_map (b₀ a) (T.symm s₂), T.apply_symm_apply]
      have hres := hinner2 (riemannianExp I M x₀ (∑ i, y i • e i)) (normalMap I M x₀ e y)
        (normalMap_def I M x₀ e y).symm
        (radialParallelBundle cov hcov x₀ (∑ i, y i • e i)) (σ (normalMap I M x₀ e y))
      simpa only [normalMap_def] using hres
    rw [heq, ← contMDiffOn_iff_contDiffOn]
    exact ContMDiffOn.inner_bundle
      (contMDiffOn_radialParallelBundle_normalMap cov hcov x₀ e hcov_ball (b₀ a))
      (hσ.comp hnorm_cd fun y hy ↦ hmap (Set.mem_image_of_mem _ hy))
  have hexp : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (radialParallelBundle cov hcov x₀ (∑ i, y i • e i)).symm (σ (normalMap I M x₀ e y))) =
      fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ a, ⟪b₀ a, (radialParallelBundle cov hcov x₀ (∑ i, y i • e i)).symm
          (σ (normalMap I M x₀ e y))⟫_ℝ • b₀ a := by
    funext y
    simpa only [OrthonormalBasis.repr_apply_apply] using (b₀.sum_repr _).symm
  rw [hexp]
  exact ContDiffOn.sum fun a _ ↦ (hcoord a).smul contDiffOn_const

end SliceSmoothness

/-! ### 3. Joint `(x₀, y)` smoothness and compact-manifold uniform `C^L` bundle bounds -/

section JointAndCompactBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- Local patch around `y₀ : M` carrying smooth orthonormal frames of `TangentSpace I` and `V`,
a uniform normal radius `r₀ > 0`, and exponential image containment inside both frame domains. -/
private lemma exists_local_bundleFrame_normalBall (y₀ : M) :
    let n := Module.finrank ℝ E
    let d := Module.finrank ℝ F
    ∃ (W_M W_V W₀ : Set M)
      (e_fr : Fin n → (x : M) → TangentSpace I x) (u_fr : Fin d → (x : M) → V x) (r₀ : ℝ),
      IsOpen W_M ∧ IsOpen W_V ∧ IsOpen W₀ ∧ y₀ ∈ W₀ ∧
      W₀ ⊆ W_M ∧ W₀ ⊆ W_V ∧ W₀ ⊆ (extChartAt I y₀).source ∧
      IsLocalFrameOn I E ∞ e_fr W_M ∧ (∀ x ∈ W_M, Orthonormal ℝ (fun i ↦ e_fr i x)) ∧
      IsLocalFrameOn I F ∞ u_fr W_V ∧ (∀ x ∈ W_V, Orthonormal ℝ (fun a ↦ u_fr a x)) ∧
      0 < r₀ ∧
      (∀ q ∈ W₀, IsNormalDomain I M q (Metric.ball 0 r₀) ∧
        riemannianExp I M q '' Metric.ball 0 r₀ ⊆ W_M ∧
        riemannianExp I M q '' Metric.ball 0 r₀ ⊆ W_V) := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨W_M, hW_M_open, hy₀_M, e_fr, he_frame, he_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x) y₀
  obtain ⟨W_V, hW_V_open, hy₀_V, u_fr, hu_frame, hu_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := F) (V := V) y₀
  obtain ⟨r_norm, hr_norm, W_unif, hW_unif_nhds, hW_unif_norm⟩ :=
    exists_mem_nhds_forall_isNormalDomain_ball (I := I) (M := M) y₀
  obtain ⟨W_u, hW_u_sub, hW_u_open, hy₀_u⟩ := mem_nhds_iff.1 hW_unif_nhds
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let O_exp : Set (TangentBundle I M) :=
    {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj} ∩
      (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) ⁻¹' (W_M ∩ W_V)
  have hO_exp_open : IsOpen O_exp :=
    contMDiffOn_riemannianExp_tangentBundle.continuousOn.isOpen_inter_preimage
      isOpen_setOfPred_mem_expDomain (hW_M_open.inter hW_V_open)
  have hy₀_O : zeroSection E (TangentSpace I) y₀ ∈ O_exp :=
    ⟨zero_mem_expDomain y₀, by simpa only [Set.mem_preimage, zeroSection, riemannianExp_zero]
      using ⟨hy₀_M, hy₀_V⟩⟩
  obtain ⟨r₁, hr₁, hball⟩ := IsOpen.exists_pos_forall_norm_le_subset_bundle hO_exp_open hy₀_O
  obtain ⟨A, hAball, hA_open, hy₀_A⟩ := eventually_nhds_iff.1 hball
  let r₀ : ℝ := min r_norm r₁
  have hr₀ : 0 < r₀ := lt_min hr_norm hr₁
  let W₀ : Set M := W_M ∩ W_V ∩ W_u ∩ A ∩ (extChartAt I y₀).source
  have hW₀_open : IsOpen W₀ :=
    (((hW_M_open.inter hW_V_open).inter hW_u_open).inter hA_open).inter
      (isOpen_extChartAt_source y₀)
  refine ⟨W_M, W_V, W₀, e_fr, u_fr, r₀, hW_M_open, hW_V_open, hW₀_open,
    ⟨⟨⟨⟨hy₀_M, hy₀_V⟩, hy₀_u⟩, hy₀_A⟩, mem_extChartAt_source y₀⟩,
    fun _ h ↦ h.1.1.1.1, fun _ h ↦ h.1.1.1.2, fun _ h ↦ h.2,
    he_frame, he_orth, hu_frame, hu_orth, hr₀, fun q hq ↦ ?_⟩
  refine ⟨(hW_unif_norm q (hW_u_sub hq.1.1.2)).1.ball
      (Metric.ball_subset_ball (min_le_left _ _)) hr₀, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hAball q hq.1.2 v ((mem_ball_zero_iff.1 hv).le.trans (min_le_right _ _))).2.1
  · rintro _ ⟨v, hv, rfl⟩
    exact (hAball q hq.1.2 v ((mem_ball_zero_iff.1 hv).le.trans (min_le_right _ _))).2.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] in
private lemma contMDiffOn_radialChartLift {y₀ : M} {W_M W₀ : Set M}
    (hW₀_M : W₀ ⊆ W_M) (hW₀_src : W₀ ⊆ (extChartAt I y₀).source)
    {toV : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {e_fr : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x}
    (he_frame : IsLocalFrameOn I E ∞ e_fr W_M) :
    let n := Module.finrank ℝ E
    let Vn := EuclideanSpace ℝ (Fin n)
    let U_coord : Set Vn := toV '' (extChartAt I y₀ '' W₀)
    let cFromV : Vn → M := fun u ↦ (extChartAt I y₀).symm (toV.symm u)
    let lift : (Vn × Vn) × ℝ → TangentBundle I M := fun q ↦
      TotalSpace.mk' E (cFromV q.1.1) (q.2 • ∑ i : Fin n, q.1.2 i • e_fr i (cFromV q.1.1))
    ContMDiffOn 𝓘(ℝ, (Vn × Vn) × ℝ) I.tangent ∞ lift ((U_coord ×ˢ Set.univ) ×ˢ Set.univ) := by
  let n := Module.finrank ℝ E
  let Vn := EuclideanSpace ℝ (Fin n)
  let c := extChartAt I y₀
  let U_coord : Set Vn := toV '' (c '' W₀)
  let cFromV : Vn → M := fun u ↦ c.symm (toV.symm u)
  let S_dom : Set ((Vn × Vn) × ℝ) := (U_coord ×ˢ Set.univ) ×ˢ Set.univ
  have hcFromV_mem : ∀ u ∈ U_coord, cFromV u ∈ W₀ := by
    rintro u ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    simpa only [cFromV, ContinuousLinearEquiv.symm_apply_apply, c.left_inv (hW₀_src hq)] using hq
  have hcFromV_cd : ContMDiffOn 𝓘(ℝ, Vn) I ∞ cFromV U_coord := by
    refine (contMDiffOn_extChartAt_symm (I := I) y₀).comp
      toV.symm.contDiff.contMDiff.contMDiffOn ?_
    rintro u ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    simp only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact c.map_source (hW₀_src hq)
  have hb : ContMDiffOn 𝓘(ℝ, (Vn × Vn) × ℝ) I ∞ (fun q : (Vn × Vn) × ℝ ↦ cFromV q.1.1) S_dom :=
    hcFromV_cd.comp (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn fun _ hq ↦ hq.1.1
  have hsum : ContMDiffOn 𝓘(ℝ, (Vn × Vn) × ℝ) I.tangent ∞
      (fun q : (Vn × Vn) × ℝ ↦ TotalSpace.mk' E (cFromV q.1.1)
        (∑ i : Fin n, q.1.2 i • e_fr i (cFromV q.1.1))) S_dom := by
    refine ContMDiffOn.sum_sectionAlong (F := E) (V := fun x : M ↦ TangentSpace I x) Finset.univ
      (fun i q ↦ q.1.2 i • e_fr i (cFromV q.1.1)) hb fun i _ ↦ ?_
    have hsc : ContMDiffOn 𝓘(ℝ, (Vn × Vn) × ℝ) 𝓘(ℝ) ∞ (fun q : (Vn × Vn) × ℝ ↦ q.1.2 i)
        S_dom :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp
        (contDiff_snd.comp contDiff_fst)).contMDiff.contMDiffOn
    exact hsc.smul_totalSpace
      ((he_frame.contMDiffOn i).comp hb fun _ hq ↦ hW₀_M (hcFromV_mem _ hq.1.1))
  exact contDiff_snd.contMDiff.contMDiffOn.smul_totalSpace hsum

private lemma frameRadialPropagator_chart_eq_inner
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {y₀ : M} {W_V W₀ : Set M}
    (hW_V_open : IsOpen W_V) (hW₀_V : W₀ ⊆ W_V) (hW₀_src : W₀ ⊆ (extChartAt I y₀).source)
    {toV : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {e_fr : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x}
    {u_fr : Fin (Module.finrank ℝ F) → (x : M) → V x}
    (hu_frame : IsLocalFrameOn I F ∞ u_fr W_V)
    (hu_orth : ∀ x ∈ W_V, Orthonormal ℝ (fun a ↦ u_fr a x))
    {r₀ : ℝ}
    (hray_par : ∀ p ∈ (toV '' (extChartAt I y₀ '' W₀)) ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        t • (∑ i, p.2 i • e_fr i ((extChartAt I y₀).symm (toV.symm p.1))) ∈
            expDomain I M ((extChartAt I y₀).symm (toV.symm p.1)) ∧
          riemannianExp I M ((extChartAt I y₀).symm (toV.symm p.1))
            (t • ∑ i, p.2 i • e_fr i ((extChartAt I y₀).symm (toV.symm p.1))) ∈ W_V)
    {q : M} (hq : q ∈ W₀) (e_q : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I q))
    (he_q : ∀ i, e_q i = e_fr i q)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ Metric.ball 0 r₀)
    (b a : Fin (Module.finrank ℝ F)) :
    let n := Module.finrank ℝ E
    let Vn := EuclideanSpace ℝ (Fin n)
    let cFromV : Vn → M := fun u ↦ (extChartAt I y₀).symm (toV.symm u)
    let U_par : Set (Vn × Vn) := (toV '' (extChartAt I y₀ '' W₀)) ×ˢ Metric.ball (0 : Vn) r₀
    let hp : (toV (extChartAt I y₀ q), y) ∈ U_par :=
      ⟨⟨extChartAt I y₀ q, ⟨q, hq, rfl⟩, rfl⟩, hy⟩
    frameRadialPropagator cov hW_V_open hu_frame (cFromV (toV (extChartAt I y₀ q)))
        (∑ i : Fin n, y i • e_fr i (cFromV (toV (extChartAt I y₀ q))))
        (hray_par (toV (extChartAt I y₀ q), y) hp) 1
        (EuclideanSpace.single a (1 : ℝ)) b =
      ⟪u_fr b (normalMap I M q e_q y),
        radialParallelBundle cov hcov q (∑ i, y i • e_q i) (u_fr a q)⟫_ℝ := by
  let n := Module.finrank ℝ E
  let Vn := EuclideanSpace ℝ (Fin n)
  let c := extChartAt I y₀
  let cFromV : Vn → M := fun u ↦ c.symm (toV.symm u)
  let hp : (toV (c q), y) ∈ (toV '' (c '' W₀)) ×ˢ Metric.ball (0 : Vn) r₀ :=
    ⟨⟨c q, ⟨q, hq, rfl⟩, rfl⟩, hy⟩
  have hcFrom : cFromV (toV (c q)) = q := by
    simp only [cFromV, ContinuousLinearEquiv.symm_apply_apply]; exact c.left_inv (hW₀_src hq)
  have hv_eq : ∑ i : Fin n, y i • e_fr i q = ∑ i : Fin n, y i • e_q i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [he_q i]
  have hray_q : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • (∑ i : Fin n, y i • e_q i) ∈ expDomain I M q ∧
        riemannianExp I M q (t • ∑ i : Fin n, y i • e_q i) ∈ W_V := fun t ht ↦ by
    have hr := hray_par (toV (c q), y) hp t ht
    change t • (∑ i : Fin n, y i • e_fr i (cFromV (toV (c q)))) ∈
        expDomain I M (cFromV (toV (c q))) ∧
      riemannianExp I M (cFromV (toV (c q)))
        (t • ∑ i : Fin n, y i • e_fr i (cFromV (toV (c q)))) ∈ W_V at hr
    rw [hcFrom, hv_eq] at hr; exact hr
  have hmk := totalSpace_mk_radialParallelBundle_eq_frameRadialParallel cov hcov hW_V_open hu_frame
    hu_orth q (∑ i : Fin n, y i • e_q i) hray_q (u_fr a q)
  have hinner := eq_of_totalSpace_mk_eq (fun x z ↦ ⟪u_fr b x, z⟫_ℝ) hmk
  dsimp only at hinner
  have hfr_inner := inner_frameRadialParallel_frame cov hcov hW_V_open hu_frame hu_orth q
    (∑ i : Fin n, y i • e_q i) hray_q (1 : ℝ) ⟨zero_le_one, le_rfl⟩ (u_fr a q) b
  have hrepr_a : (bundleFrameOrthonormalBasis hu_frame hu_orth (hW₀_V hq)).repr (u_fr a q) =
      EuclideanSpace.single a (1 : ℝ) := by
    rw [← bundleFrameOrthonormalBasis_apply hu_frame hu_orth (hW₀_V hq) a,
      OrthonormalBasis.repr_self]
  have hprop_eq :
      frameRadialPropagator cov hW_V_open hu_frame (cFromV (toV (c q)))
          (∑ i : Fin n, y i • e_fr i (cFromV (toV (c q)))) (hray_par (toV (c q), y) hp) 1 =
        frameRadialPropagator cov hW_V_open hu_frame q (∑ i : Fin n, y i • e_q i) hray_q 1 := by
    have hgen : ∀ (q₁ q₂ : M) (_ : q₁ = q₂) (v₁ : TangentSpace I q₁) (v₂ : TangentSpace I q₂)
        (_ : HEq v₁ v₂)
        (hr₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          t • v₁ ∈ expDomain I M q₁ ∧ riemannianExp I M q₁ (t • v₁) ∈ W_V)
        (hr₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          t • v₂ ∈ expDomain I M q₂ ∧ riemannianExp I M q₂ (t • v₂) ∈ W_V),
        frameRadialPropagator cov hW_V_open hu_frame q₁ v₁ hr₁ 1 =
          frameRadialPropagator cov hW_V_open hu_frame q₂ v₂ hr₂ 1 := by
      intro q₁ q₂ hq' v₁ v₂ hv' hr₁ hr₂; subst hq'; cases eq_of_heq hv'; rfl
    refine hgen _ _ hcFrom _ _ ?_ _ _
    have hsum_heq : ∀ (q₁ q₂ : M) (_ : q₁ = q₂),
        HEq (∑ i : Fin n, y i • e_fr i q₁) (∑ i : Fin n, y i • e_fr i q₂) := by
      intro q₁ q₂ hq'; subst hq'; exact HEq.rfl
    exact (hsum_heq _ _ hcFrom).trans (heq_of_eq hv_eq)
  change (frameRadialPropagator cov hW_V_open hu_frame (cFromV (toV (c q)))
      (∑ i : Fin n, y i • e_fr i (cFromV (toV (c q)))) (hray_par (toV (c q), y) hp) 1
      (EuclideanSpace.single a (1 : ℝ))).ofLp b =
    ⟪u_fr b (riemannianExp I M q (∑ i, y i • e_q i)),
      radialParallelBundle cov hcov q (∑ i, y i • e_q i) (u_fr a q)⟫_ℝ
  rw [hinner, hfr_inner, hprop_eq, hrepr_a]

/-- **Local joint `(x₀, y)` `C^∞` smoothness of bundle radial parallel transport**: around every
point `y₀ : M`, there exist smooth orthonormal local frames `(W_M, e_fr)` of `TangentSpace I` and
`(W_V, u_fr)` of `V`, an open chart neighborhood `W₀ ⊆ W_M ∩ W_V`, a uniform normal radius
`r₀ > 0`, and a smooth matrix family `U_mat` on chart-normal coordinates agreeing with
`⟪u_fr b (normalMap q e_q y), radialParallelBundle cov hcov q (∑ i, y i • e_q i) (u_fr a q)⟫_ℝ`
whenever `e_q i = e_fr i q`. -/
theorem exists_local_bundleFrame_radialParallel_contDiffOn
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (y₀ : M) :
    let n := Module.finrank ℝ E
    let d := Module.finrank ℝ F
    let Vn := EuclideanSpace ℝ (Fin n)
    ∃ (toV : E ≃L[ℝ] Vn) (W_M W_V W₀ : Set M)
      (e_fr : Fin n → (x : M) → TangentSpace I x)
      (u_fr : Fin d → (x : M) → V x) (r₀ : ℝ)
      (U_mat : Vn × Vn → Matrix (Fin d) (Fin d) ℝ),
      IsOpen W_M ∧ IsOpen W_V ∧ IsOpen W₀ ∧ y₀ ∈ W₀ ∧
      W₀ ⊆ W_M ∧ W₀ ⊆ W_V ∧ W₀ ⊆ (extChartAt I y₀).source ∧
      IsLocalFrameOn I E ∞ e_fr W_M ∧ (∀ x ∈ W_M, Orthonormal ℝ (fun i ↦ e_fr i x)) ∧
      IsLocalFrameOn I F ∞ u_fr W_V ∧ (∀ x ∈ W_V, Orthonormal ℝ (fun a ↦ u_fr a x)) ∧
      0 < r₀ ∧
      (∀ q ∈ W₀, IsNormalDomain I M q (Metric.ball 0 r₀) ∧
        riemannianExp I M q '' Metric.ball 0 r₀ ⊆ W_M ∧
        riemannianExp I M q '' Metric.ball 0 r₀ ⊆ W_V) ∧
      IsOpen (toV '' (extChartAt I y₀ '' W₀)) ∧
      (∀ b a : Fin d,
        ContDiffOn ℝ ∞ (fun p ↦ U_mat p b a)
          ((toV '' (extChartAt I y₀ '' W₀)) ×ˢ Metric.ball 0 r₀)) ∧
      ∀ (q : M) (_ : q ∈ W₀) (e_q : OrthonormalBasis (Fin n) ℝ (TangentSpace I q)),
        (∀ i : Fin n, e_q i = e_fr i q) →
        ∀ y ∈ Metric.ball (0 : Vn) r₀, ∀ b a : Fin d,
          U_mat (toV (extChartAt I y₀ q), y) b a =
            ⟪u_fr b (normalMap I M q e_q y),
              radialParallelBundle cov hcov q (∑ i, y i • e_q i) (u_fr a q)⟫_ℝ := by
  classical
  let n := Module.finrank ℝ E
  let d := Module.finrank ℝ F
  let Vn := EuclideanSpace ℝ (Fin n)
  let toV : E ≃L[ℝ] Vn :=
    (LinearEquiv.ofFinrankEq E Vn
      (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm).toContinuousLinearEquiv
  obtain ⟨W_M, W_V, W₀, e_fr, u_fr, r₀, hW_M_open, hW_V_open, hW₀_open, hy₀_W₀,
    hW₀_M, hW₀_V, hW₀_src, he_frame, he_orth, hu_frame, hu_orth, hr₀, hW₀_norm⟩ :=
    exists_local_bundleFrame_normalBall (I := I) (F := F) (V := V) y₀
  let c := extChartAt I y₀
  let U_coord : Set Vn := toV '' (c '' W₀)
  have hU_coord_open : IsOpen U_coord :=
    toV.toHomeomorph.isOpenMap _ (isOpen_chartImage_of_isOpen y₀ hW₀_open hW₀_src)
  let cFromV : Vn → M := fun u ↦ c.symm (toV.symm u)
  have hcFromV_mem : ∀ u ∈ U_coord, cFromV u ∈ W₀ := by
    rintro u ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    simpa only [cFromV, ContinuousLinearEquiv.symm_apply_apply, c.left_inv (hW₀_src hq)] using hq
  let lift : (Vn × Vn) × ℝ → TangentBundle I M := fun q ↦
    TotalSpace.mk' E (cFromV q.1.1) (q.2 • ∑ i : Fin n, q.1.2 i • e_fr i (cFromV q.1.1))
  let S_dom : Set ((Vn × Vn) × ℝ) := (U_coord ×ˢ Set.univ) ×ˢ Set.univ
  have hS_dom_open : IsOpen S_dom := (hU_coord_open.prod isOpen_univ).prod isOpen_univ
  have hlift_cd := contMDiffOn_radialChartLift (I := I) hW₀_M hW₀_src (toV := toV) he_frame
  let S₁ : Set ((Vn × Vn) × ℝ) :=
    S_dom ∩ lift ⁻¹' {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj}
  have hS₁_open : IsOpen S₁ :=
    hlift_cd.continuousOn.isOpen_inter_preimage hS_dom_open isOpen_setOfPred_mem_expDomain
  let Φ : (Vn × Vn) × ℝ → M := fun q ↦ riemannianExp I M (lift q).proj (lift q).2
  have hΦ_S₁ : ContMDiffOn 𝓘(ℝ, (Vn × Vn) × ℝ) I ∞ Φ S₁ :=
    contMDiffOn_riemannianExp_tangentBundle.comp (hlift_cd.mono inter_subset_left) fun _ hq ↦ hq.2
  let O : Set ((Vn × Vn) × ℝ) := S₁ ∩ Φ ⁻¹' W_V
  have hO_open : IsOpen O := hΦ_S₁.continuousOn.isOpen_inter_preimage hS₁_open hW_V_open
  have hΦ_O : ContMDiffOn 𝓘(ℝ, (Vn × Vn) × ℝ) I ∞ Φ O := hΦ_S₁.mono inter_subset_left
  let U_par : Set (Vn × Vn) := U_coord ×ˢ Metric.ball (0 : Vn) r₀
  have hray_par : ∀ p ∈ U_par, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • (∑ i : Fin n, p.2 i • e_fr i (cFromV p.1)) ∈ expDomain I M (cFromV p.1) ∧
        riemannianExp I M (cFromV p.1) (t • ∑ i : Fin n, p.2 i • e_fr i (cFromV p.1)) ∈ W_V := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩ t ht
    have hq : cFromV u ∈ W₀ := hcFromV_mem u hu
    let e_ref := localFrameBasis he_frame he_orth (hW₀_M hq)
    have hsum_eq : ∑ i : Fin n, y i • e_fr i (cFromV u) = e_ref.repr.symm y := by
      rw [← e_ref.sum_repr_symm y]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [localFrameBasis_apply]
    have htv_ball : t • (∑ i : Fin n, y i • e_fr i (cFromV u)) ∈
        Metric.ball (0 : TangentSpace I (cFromV u)) r₀ := by
      rw [hsum_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1,
        LinearIsometryEquiv.norm_map]
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y) ht.2) hy
    exact ⟨(hW₀_norm _ hq).1.subset_expDomain htv_ball,
      (hW₀_norm _ hq).2.2 (Set.mem_image_of_mem _ htv_ball)⟩
  have hUO : U_par ×ˢ Set.Icc (0 : ℝ) 1 ⊆ O := fun q hq ↦
    ⟨⟨⟨⟨hq.1.1, trivial⟩, trivial⟩, (hray_par q.1 hq.1 q.2 hq.2).1⟩,
      (hray_par q.1 hq.1 q.2 hq.2).2⟩
  have hA_cd : ContDiffOn ℝ ∞
      (fun q : (Vn × Vn) × ℝ ↦
        -bundleFrameConnOp (F := F) cov u_fr (Φ q)
          (mfderiv 𝓘(ℝ, (Vn × Vn) × ℝ) I Φ q ((0 : Vn × Vn), (1 : ℝ))))
      O :=
    (contDiffOn_bundleFrameConnOp_of_contMDiffOn cov hW_V_open hu_frame hΦ_O (fun _ hq ↦ hq.2)
      (hΦ_O.contMDiffOn_totalSpaceMk_mfderiv_apply (by simp) hO_open
        ((0 : Vn × Vn), (1 : ℝ)))).neg
  let Ψ : (Vn × Vn) → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := fun p t ↦
    if hp : p ∈ U_par then
      frameRadialPropagator cov hW_V_open hu_frame (cFromV p.1)
        (∑ i : Fin n, p.2 i • e_fr i (cFromV p.1)) (hray_par p hp) t
    else 1
  have hΨ_cd := contDiffOn_linear_propagator_of_contDiffOn (P := Vn × Vn)
    (B := EuclideanSpace ℝ (Fin d))
    (A := fun p t ↦ -bundleFrameConnOp (F := F) cov u_fr (Φ (p, t))
      (mfderiv 𝓘(ℝ, (Vn × Vn) × ℝ) I Φ (p, t) ((0 : Vn × Vn), (1 : ℝ))))
    (Ψ := Ψ) (hU_coord_open.prod Metric.isOpen_ball) hO_open hUO hA_cd
    (fun p hp ↦ by
      dsimp only [Ψ]
      split_ifs with h'
      · exact frameRadialPropagator_zero (V := V) cov hW_V_open hu_frame (cFromV p.1)
          (∑ i : Fin n, p.2 i • e_fr i (cFromV p.1)) (hray_par p h')
      · exact absurd hp h')
    fun p hp t ht ↦ by
      have hfun : Ψ p = frameRadialPropagator cov hW_V_open hu_frame (cFromV p.1)
          (∑ i : Fin n, p.2 i • e_fr i (cFromV p.1)) (hray_par p hp) := by
        funext s; dsimp only [Ψ]
        split_ifs with h'
        · rfl
        · exact absurd hp h'
      have hvel := mfderiv_radial_time_eq (q := cFromV p.1)
        (v := ∑ i : Fin n, p.2 i • e_fr i (cFromV p.1))
        ((hΦ_O.contMDiffAt (hO_open.mem_nhds (hUO ⟨hp, ht⟩))).mdifferentiableAt (by simp))
        (hray_par p hp t ht).1 (fun _ ↦ rfl)
      change HasDerivAt (Ψ p)
        (-bundleFrameConnOp cov u_fr (Φ (p, t))
          (mfderiv 𝓘(ℝ, (Vn × Vn) × ℝ) I Φ (p, t) ((0 : Vn × Vn), (1 : ℝ))) * Ψ p t) t
      rw [hfun, hvel]
      exact hasDerivAt_frameRadialPropagator cov hW_V_open hu_frame (cFromV p.1)
        (∑ i : Fin n, p.2 i • e_fr i (cFromV p.1)) (hray_par p hp) ht
  have hΨ1_cd : ContDiffOn ℝ ∞ (fun p : Vn × Vn ↦ Ψ p 1) U_par :=
    hΨ_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun p hp ↦ ⟨hp, zero_le_one, le_rfl⟩
  let U_mat : Vn × Vn → Matrix (Fin d) (Fin d) ℝ := fun p ↦
    Matrix.of fun b a ↦ Ψ p 1 (EuclideanSpace.single a (1 : ℝ)) b
  have hU_mat_cd : ∀ b a : Fin d, ContDiffOn ℝ ∞ (fun p ↦ U_mat p b a) U_par := fun b a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) b).contDiff.comp_contDiffOn
      (hΨ1_cd.clm_apply contDiffOn_const)
  refine ⟨toV, W_M, W_V, W₀, e_fr, u_fr, r₀, U_mat, hW_M_open, hW_V_open, hW₀_open, hy₀_W₀,
    hW₀_M, hW₀_V, hW₀_src, he_frame, he_orth, hu_frame, hu_orth, hr₀, hW₀_norm, hU_coord_open,
    hU_mat_cd, fun q hq e_q he_q y hy b a ↦ ?_⟩
  have hp : (toV (c q), y) ∈ U_par := ⟨⟨c q, ⟨q, hq, rfl⟩, rfl⟩, hy⟩
  change Ψ (toV (c q), y) 1 (EuclideanSpace.single a (1 : ℝ)) b = _
  have hΨ_pt : Ψ (toV (c q), y) 1 = frameRadialPropagator cov hW_V_open hu_frame
      (cFromV (toV (c q))) (∑ i : Fin n, y i • e_fr i (cFromV (toV (c q))))
      (hray_par (toV (c q), y) hp) 1 := by
    dsimp only [Ψ]
    split_ifs with h'
    · rfl
    · exact absurd hp h'
  rw [hΨ_pt]
  exact frameRadialPropagator_chart_eq_inner cov hcov hW_V_open hW₀_V hW₀_src hu_frame hu_orth
    hray_par hq e_q he_q hy b a

/-- Exact `O(n)` equivariance of iterated Fréchet derivatives of inner products against
`radialParallelBundle` under change of orthonormal basis at `x₀`. -/
theorem norm_iteratedFDeriv_inner_radialParallelBundle_changeBasis {n : ℕ}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M)
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (u : (x : M) → V x) (w : V x₀) (y : EuclideanSpace ℝ (Fin n)) (l : ℕ) :
    ‖iteratedFDeriv ℝ l
        (fun z ↦ ⟪u (normalMap I M x₀ e z),
          radialParallelBundle cov hcov x₀ (∑ i, z i • e i) w⟫_ℝ) y‖ =
      ‖iteratedFDeriv ℝ l
        (fun z ↦ ⟪u (normalMap I M x₀ e' z),
          radialParallelBundle cov hcov x₀ (∑ i, z i • e' i) w⟫_ℝ)
        (e'.repr (e.repr.symm y))‖ := by
  let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := e.repr.symm.trans e'.repr
  have hfn : (fun z ↦ ⟪u (normalMap I M x₀ e z),
        radialParallelBundle cov hcov x₀ (∑ i, z i • e i) w⟫_ℝ) =
      (fun z ↦ ⟪u (normalMap I M x₀ e' z),
        radialParallelBundle cov hcov x₀ (∑ i, z i • e' i) w⟫_ℝ) ∘ Q := by
    funext z
    have hv : ∑ i : Fin n, z i • e i = ∑ i : Fin n, (Q z) i • e' i := by
      rw [e.sum_repr_symm, e'.sum_repr_symm]
      change e.repr.symm z = e'.repr.symm (e'.repr (e.repr.symm z))
      rw [LinearIsometryEquiv.symm_apply_apply]
    have hmk : TotalSpace.mk' F (riemannianExp I M x₀ (∑ i, z i • e i))
          (radialParallelBundle cov hcov x₀ (∑ i, z i • e i) w) =
        TotalSpace.mk' F (riemannianExp I M x₀ (∑ i, (Q z) i • e' i))
          (radialParallelBundle cov hcov x₀ (∑ i, (Q z) i • e' i) w) := by rw [hv]
    exact eq_of_totalSpace_mk_eq (fun q s ↦ ⟪u q, s⟫_ℝ) hmk
  rw [hfn]
  exact Q.norm_iteratedFDeriv_comp_right _ y l

/-- Precompact local patch with uniform `C^L` bounds on bundle radial parallel-transport entries. -/
private lemma exists_precompact_bundleRadial_patch
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (y₀ : M) :
    let n := Module.finrank ℝ E
    let d := Module.finrank ℝ F
    let Vn := EuclideanSpace ℝ (Fin n)
    ∃ (W_cov K_loc W_M W_V : Set M)
      (e_fr : Fin n → (x : M) → TangentSpace I x) (u_fr : Fin d → (x : M) → V x) (r₀ : ℝ),
      IsOpen W_cov ∧ y₀ ∈ W_cov ∧ W_cov ⊆ K_loc ∧ IsCompact K_loc ∧
      IsOpen W_M ∧ IsOpen W_V ∧ K_loc ⊆ W_M ∧ K_loc ⊆ W_V ∧
      IsLocalFrameOn I E ∞ e_fr W_M ∧ (∀ x ∈ W_M, Orthonormal ℝ (fun i ↦ e_fr i x)) ∧
      IsLocalFrameOn I F ∞ u_fr W_V ∧ (∀ x ∈ W_V, Orthonormal ℝ (fun a ↦ u_fr a x)) ∧
      0 < r₀ ∧
      (∀ q ∈ K_loc, IsNormalDomain I M q (Metric.ball 0 r₀) ∧
        riemannianExp I M q '' Metric.ball 0 r₀ ⊆ W_M ∧
        riemannianExp I M q '' Metric.ball 0 r₀ ⊆ W_V) ∧
      ∀ r' : ℝ, 0 < r' → r' < r₀ → ∀ L : ℕ, ∃ C > 0, ∀ q ∈ K_loc,
        ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I q))
          (y : Vn), y ∈ Metric.closedBall (0 : Vn) r' → ∀ l ≤ L, ∀ a b : Fin d,
          ‖iteratedFDeriv ℝ l
            (fun z ↦ ⟪u_fr b (normalMap I M q e z),
              radialParallelBundle cov hcov q (∑ i, z i • e i) (u_fr a q)⟫_ℝ) y‖ ≤ C := by
  let n := Module.finrank ℝ E
  let d := Module.finrank ℝ F
  let Vn := EuclideanSpace ℝ (Fin n)
  obtain ⟨toV, W_M, W_V, W₀, e_fr, u_fr, r₀, U_mat, hW_M_open, hW_V_open, hW₀_open, hy₀_W₀,
    hW₀_M, hW₀_V, hW₀_src, he_frame, he_orth, hu_frame, hu_orth, hr₀, hW₀_norm, hU_open,
    hU_mat_cd, hU_eq⟩ :=
    exists_local_bundleFrame_radialParallel_contDiffOn (I := I) (M := M) (F := F) (V := V)
      cov hcov y₀
  let c := extChartAt I y₀
  let U_coord : Set Vn := toV '' (c '' W₀)
  let u₀ : Vn := toV (c y₀)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hU_open u₀ ⟨c y₀, ⟨y₀, hy₀_W₀, rfl⟩, rfl⟩
  let K_coord : Set Vn := Metric.closedBall u₀ (δ / 2)
  have hK_coord_comp : IsCompact K_coord := isCompact_closedBall u₀ (δ / 2)
  have hK_coord_sub : K_coord ⊆ U_coord :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  let cFromV : Vn → M := fun u ↦ c.symm (toV.symm u)
  have hcFromV_mem : ∀ u ∈ U_coord, cFromV u ∈ W₀ := by
    rintro u ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    simpa only [cFromV, ContinuousLinearEquiv.symm_apply_apply, c.left_inv (hW₀_src hq)] using hq
  have hcFromV_cont : ContinuousOn cFromV U_coord := by
    refine (continuousOn_extChartAt_symm y₀).comp toV.symm.continuous.continuousOn ?_
    rintro u ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact c.map_source (hW₀_src hq)
  let K_loc : Set M := cFromV '' K_coord
  have hK_loc_W₀ : K_loc ⊆ W₀ := by rintro _ ⟨u, hu, rfl⟩; exact hcFromV_mem u (hK_coord_sub hu)
  let W_cov : Set M := W₀ ∩ (fun q ↦ toV (c q)) ⁻¹' Metric.ball u₀ (δ / 2)
  refine ⟨W_cov, K_loc, W_M, W_V, e_fr, u_fr, r₀,
    (toV.continuous.comp_continuousOn
      ((continuousOn_extChartAt y₀).mono hW₀_src)).isOpen_inter_preimage hW₀_open
      Metric.isOpen_ball,
    ⟨hy₀_W₀, Metric.mem_ball_self (half_pos hδ_pos)⟩,
    fun q hq ↦ ⟨toV (c q), Metric.ball_subset_closedBall hq.2, by
      simp only [cFromV, ContinuousLinearEquiv.symm_apply_apply]; exact c.left_inv (hW₀_src hq.1)⟩,
    hK_coord_comp.image_of_continuousOn (hcFromV_cont.mono hK_coord_sub),
    hW_M_open, hW_V_open, hK_loc_W₀.trans hW₀_M, hK_loc_W₀.trans hW₀_V, he_frame, he_orth,
    hu_frame, hu_orth, hr₀, fun q hq ↦ hW₀_norm q (hK_loc_W₀ hq), fun r' hr'_pos hr'_lt L ↦ ?_⟩
  have hB_sub : Metric.closedBall (0 : Vn) r' ⊆ Metric.ball (0 : Vn) r₀ :=
    Metric.closedBall_subset_ball hr'_lt
  choose CU hCU_nn hCU using fun (b a : Fin d) (l : ℕ) ↦
    exists_compact_slice_iteratedFDeriv_bound hU_open Metric.isOpen_ball (hU_mat_cd b a)
      hK_coord_comp hK_coord_sub (isCompact_closedBall 0 r') hB_sub l
  let C : ℝ := 1 + ∑ l ∈ Finset.range (L + 1), ∑ b : Fin d, ∑ a : Fin d, CU b a l
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ l ∈ Finset.range (L + 1), ∑ b : Fin d, ∑ a : Fin d, CU b a l :=
      Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun b _ ↦
        Finset.sum_nonneg fun a _ ↦ hCU_nn b a l
    linarith
  refine ⟨C, hC_pos, fun q hqK e y hy l hl a b ↦ ?_⟩
  rcases hqK with ⟨u, huK, rfl⟩
  have hqW₀ : cFromV u ∈ W₀ := hcFromV_mem u (hK_coord_sub huK)
  have htoV_eq : toV (c (cFromV u)) = u := by
    rcases hK_coord_sub huK with ⟨z, ⟨q', hq', rfl⟩, rfl⟩
    simp only [cFromV, ContinuousLinearEquiv.symm_apply_apply, c.left_inv (hW₀_src hq')]
  let e_ref := localFrameBasis he_frame he_orth (hW₀_M hqW₀)
  let y' : Vn := e_ref.repr (e.repr.symm y)
  have hy' : y' ∈ Metric.closedBall (0 : Vn) r' := by
    simpa only [Metric.mem_closedBall, dist_zero_right, y', LinearIsometryEquiv.norm_map] using hy
  rw [norm_iteratedFDeriv_inner_radialParallelBundle_changeBasis cov hcov (cFromV u) e e_ref
    (u_fr b) (u_fr a (cFromV u)) y l]
  have hev : (fun z ↦ ⟪u_fr b (normalMap I M (cFromV u) e_ref z),
        radialParallelBundle cov hcov (cFromV u) (∑ i, z i • e_ref i) (u_fr a (cFromV u))⟫_ℝ)
      =ᶠ[𝓝 y'] fun z ↦ U_mat (u, z) b a := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hB_sub hy')] with z hz
    have hU := hU_eq (cFromV u) hqW₀ e_ref
      (localFrameBasis_apply he_frame he_orth (hW₀_M hqW₀)) z hz b a
    rw [htoV_eq] at hU; exact hU.symm
  rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
  refine (hCU b a l u huK y' hy').trans ?_
  have hba : CU b a l ≤ ∑ b' : Fin d, ∑ a' : Fin d, CU b' a' l :=
    (Finset.single_le_sum (fun a' _ ↦ hCU_nn b a' l) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun b' _ ↦ Finset.sum_nonneg fun a' _ ↦ hCU_nn b' a' l)
        (Finset.mem_univ b))
  have hlt := Finset.single_le_sum
    (f := fun k ↦ ∑ b' : Fin d, ∑ a' : Fin d, CU b' a' k)
    (fun k _ ↦ Finset.sum_nonneg fun b' _ ↦ Finset.sum_nonneg fun a' _ ↦ hCU_nn b' a' k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  linarith

variable (I M F V) [CompactSpace M]

/-- On a compact boundaryless smooth Riemannian manifold with a smooth finite-rank Riemannian vector
bundle `(F, V)`, there is a uniform normal radius `r > 0` such that every ball `Metric.ball 0 r` is
a normal domain and admits smooth orthonormal radial frame covers for both `TangentSpace I` and
`V`. -/
theorem exists_uniform_radialFrameCover :
    ∃ r > 0, (∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r)) ∧
      ∀ x₀ : M, ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I E (fun x : M ↦ TangentSpace I x) x₀ v ∧
        HasRadialFrameCover I F V x₀ v := by
  choose W_M W_V W₀ e_fr u_fr r₀ hW_M_open hW_V_open hW₀_open hy₀_W₀
    _ _ _ he_frame he_orth hu_frame hu_orth hr₀ hW₀_norm using
    exists_local_bundleFrame_normalBall (I := I) (M := M) (F := F) (V := V)
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover W₀ hW₀_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hy₀_W₀ x⟩
  rcases t.eq_empty_or_nonempty with rfl | ht
  · refine ⟨1, one_pos, fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀),
      fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀)⟩
  let r : ℝ := t.inf' ht r₀
  have hr_pos : 0 < r := (Finset.lt_inf'_iff ht).2 fun p _ ↦ hr₀ p
  have hr_le : ∀ p ∈ t, r ≤ r₀ p := fun p hp ↦ Finset.inf'_le r₀ hp
  refine ⟨r, hr_pos, fun x₀ ↦ ?_, fun x₀ v hv ↦ ?_⟩
  · obtain ⟨p, hp, hx₀p⟩ := Set.mem_iUnion₂.1 (ht_cov (Set.mem_univ x₀))
    exact (hW₀_norm p x₀ hx₀p).1.ball (Metric.ball_subset_ball (hr_le p hp)) hr_pos
  · obtain ⟨p, hp, hx₀p⟩ := Set.mem_iUnion₂.1 (ht_cov (Set.mem_univ x₀))
    have hnorm := (hW₀_norm p x₀ hx₀p).1.ball (Metric.ball_subset_ball (hr_le p hp)) hr_pos
    exact ⟨hasRadialFrameCover_of_subset (hW_M_open p) (he_frame p) (he_orth p)
        hnorm.subset_expDomain
        ((Set.image_mono (Metric.ball_subset_ball (hr_le p hp))).trans (hW₀_norm p x₀ hx₀p).2.1) hv,
      hasRadialFrameCover_of_subset (hW_V_open p) (hu_frame p) (hu_orth p)
        hnorm.subset_expDomain
        ((Set.image_mono (Metric.ball_subset_ball (hr_le p hp))).trans (hW₀_norm p x₀ hx₀p).2.2)
        hv⟩

/-- **Master compact-manifold uniform geometric and bundle `C^L` bounds**: on a compact
boundaryless smooth Riemannian manifold `(M, g)` with a smooth finite-rank Riemannian vector bundle
`(F, V)` and smooth metric-compatible connection `cov`, there exist a uniform normal radius
`r > 0`, a finite compact patch cover `(K α, W_M α, W_V α, e_fr α, u_fr α)`, uniform radial frame
covers on `Metric.ball 0 r`, a uniform positive lower bound on `normalCoordVolDensity`, and uniform
`C^L` bounds on `Metric.closedBall 0 (r / 2)` for `normalMetricMatrix`, `normalInvMetricMatrix`,
`normalCoordVolDensity`, and bundle parallel-transport matrix entries. -/
theorem exists_uniform_bundleRadial_bounds
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) :
    let n := Module.finrank ℝ E
    let d := Module.finrank ℝ F
    let Vn := EuclideanSpace ℝ (Fin n)
    ∃ (r : ℝ) (N : ℕ) (K W_M W_V : Fin N → Set M)
      (e_fr : Fin N → Fin n → (x : M) → TangentSpace I x)
      (u_fr : Fin N → Fin d → (x : M) → V x),
      0 < r ∧
      (∀ α : Fin N, IsCompact (K α) ∧ IsOpen (W_M α) ∧ IsOpen (W_V α) ∧
        K α ⊆ W_M α ∧ K α ⊆ W_V α ∧
        IsLocalFrameOn I E ∞ (e_fr α) (W_M α) ∧
        (∀ x ∈ W_M α, Orthonormal ℝ (fun i ↦ e_fr α i x)) ∧
        IsLocalFrameOn I F ∞ (u_fr α) (W_V α) ∧
        (∀ x ∈ W_V α, Orthonormal ℝ (fun a ↦ u_fr α a x))) ∧
      (∀ x₀ : M, ∃ α : Fin N, x₀ ∈ K α ∧
        riemannianExp I M x₀ '' Metric.ball 0 r ⊆ W_M α ∧
        riemannianExp I M x₀ '' Metric.ball 0 r ⊆ W_V α) ∧
      (∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r)) ∧
      (∀ x₀ : M, ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I E (fun x : M ↦ TangentSpace I x) x₀ v ∧
        HasRadialFrameCover I F V x₀ v) ∧
      (∃ c > 0, ∀ (x₀ : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
        (y : Vn), y ∈ Metric.closedBall (0 : Vn) (r / 2) →
        c ≤ normalCoordVolDensity I M x₀ e y) ∧
      ∀ L : ℕ, ∃ C > 0,
        (∀ (x₀ : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
          (y : Vn), y ∈ Metric.closedBall (0 : Vn) (r / 2) → ∀ l ≤ L,
          (∀ i j : Fin n,
            ‖iteratedFDeriv ℝ l (fun z ↦ normalMetricMatrix I M x₀ e z i j) y‖ ≤ C) ∧
          (∀ i j : Fin n,
            ‖iteratedFDeriv ℝ l (fun z ↦ normalInvMetricMatrix I M x₀ e z i j) y‖ ≤ C) ∧
          ‖iteratedFDeriv ℝ l (normalCoordVolDensity I M x₀ e) y‖ ≤ C) ∧
        ∀ (α : Fin N) (x₀ : M), x₀ ∈ K α →
          ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
            (y : Vn), y ∈ Metric.closedBall (0 : Vn) (r / 2) → ∀ l ≤ L,
            ∀ a b : Fin d,
              ‖iteratedFDeriv ℝ l
                (fun z ↦ ⟪u_fr α b (normalMap I M x₀ e z),
                  radialParallelBundle cov hcov x₀ (∑ i, z i • e i) (u_fr α a x₀)⟫_ℝ) y‖ ≤ C := by
  classical
  let Vn := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  obtain ⟨r_geom, hr_geom, hnorm_geom, ⟨c_vol, hc_vol, hvol_low⟩, hgeom_deriv⟩ :=
    exists_uniform_normalGeometry_bounds I M
  choose W_cov K_loc W_M W_V e_fr u_fr r₀ hW_cov_open hy₀_cov hW_cov_K hK_comp
    hW_M_open hW_V_open hK_M hK_V he_frame he_orth hu_frame hu_orth hr₀ hK_norm hK_bnds using
    exists_precompact_bundleRadial_patch (I := I) (M := M) (F := F) (V := V) cov hcov
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover W_cov hW_cov_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hy₀_cov x⟩
  rcases t.eq_empty_or_nonempty with rfl | ht
  · refine ⟨1, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, one_pos,
      fun α ↦ α.elim0, fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀),
      fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀),
      fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀),
      ⟨1, one_pos, fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀)⟩,
      fun _ ↦ ⟨1, one_pos, fun x₀ ↦ by simpa using ht_cov (Set.mem_univ x₀), fun α ↦ α.elim0⟩⟩
  let N : ℕ := t.card
  let idx : Fin N ≃ {x // x ∈ t} := t.equivFin.symm
  let r_bdl : ℝ := t.inf' ht r₀
  have hr_bdl : 0 < r_bdl := (Finset.lt_inf'_iff ht).2 fun p _ ↦ hr₀ p
  let r : ℝ := min r_geom r_bdl
  have hr_pos : 0 < r := lt_min hr_geom hr_bdl
  have hr_le_r₀ : ∀ α : Fin N, r ≤ r₀ (idx α).1 := fun α ↦
    (min_le_right _ _).trans (Finset.inf'_le r₀ (idx α).2)
  have hhalf_sub : Metric.closedBall (0 : Vn) (r / 2) ⊆ Metric.closedBall (0 : Vn) (r_geom / 2) :=
    Metric.closedBall_subset_closedBall (by linarith [min_le_left r_geom r_bdl])
  have hcov_patch : ∀ x₀ : M, ∃ α : Fin N, x₀ ∈ K_loc (idx α).1 ∧
      riemannianExp I M x₀ '' Metric.ball 0 r ⊆ W_M (idx α).1 ∧
      riemannianExp I M x₀ '' Metric.ball 0 r ⊆ W_V (idx α).1 := fun x₀ ↦ by
    obtain ⟨p, hp, hx₀p⟩ := Set.mem_iUnion₂.1 (ht_cov (Set.mem_univ x₀))
    let α : Fin N := idx.symm ⟨p, hp⟩
    have hx₀K : x₀ ∈ K_loc (idx α).1 := by simpa [α] using hW_cov_K p hx₀p
    exact ⟨α, hx₀K,
      (Set.image_mono (Metric.ball_subset_ball (hr_le_r₀ α))).trans
        (hK_norm (idx α).1 x₀ hx₀K).2.1,
      (Set.image_mono (Metric.ball_subset_ball (hr_le_r₀ α))).trans
        (hK_norm (idx α).1 x₀ hx₀K).2.2⟩
  have hnorm_all : ∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r) := fun x₀ ↦
    (hnorm_geom x₀).ball (Metric.ball_subset_ball (min_le_left _ _)) hr_pos
  refine ⟨r, N, fun α ↦ K_loc (idx α).1, fun α ↦ W_M (idx α).1, fun α ↦ W_V (idx α).1,
    fun α ↦ e_fr (idx α).1, fun α ↦ u_fr (idx α).1, hr_pos,
    fun α ↦ ⟨hK_comp _, hW_M_open _, hW_V_open _, hK_M _, hK_V _, he_frame _, he_orth _,
      hu_frame _, hu_orth _⟩,
    hcov_patch, hnorm_all, fun x₀ v hv ↦ ?_,
    ⟨c_vol, hc_vol, fun x₀ e y hy ↦ hvol_low x₀ e y (hhalf_sub hy)⟩, fun L ↦ ?_⟩
  · obtain ⟨α, -, hsubM, hsubV⟩ := hcov_patch x₀
    exact ⟨hasRadialFrameCover_of_subset (hW_M_open _) (he_frame _) (he_orth _)
        (hnorm_all x₀).subset_expDomain hsubM hv,
      hasRadialFrameCover_of_subset (hW_V_open _) (hu_frame _) (hu_orth _)
        (hnorm_all x₀).subset_expDomain hsubV hv⟩
  · obtain ⟨C_g, hC_g_pos, hC_g⟩ := hgeom_deriv L
    choose C_b hC_b_pos hC_b using fun α : Fin N ↦
      hK_bnds (idx α).1 (r / 2) (half_pos hr_pos)
        ((half_lt_self hr_pos).trans_le (hr_le_r₀ α)) L
    have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty := by
      obtain ⟨p, hp⟩ := ht; exact ⟨idx.symm ⟨p, hp⟩, Finset.mem_univ _⟩
    let C : ℝ := max C_g (Finset.univ.sup' hN_ne C_b)
    refine ⟨C, hC_g_pos.trans_le (le_max_left _ _), fun x₀ e y hy l hl ↦ ?_,
      fun α x₀ hx₀ e y hy l hl a b ↦ ?_⟩
    · obtain ⟨hM, hI, hV⟩ := hC_g x₀ e y (hhalf_sub hy) l hl
      exact ⟨fun i j ↦ (hM i j).trans (le_max_left _ _),
        fun i j ↦ (hI i j).trans (le_max_left _ _), hV.trans (le_max_left _ _)⟩
    · exact (hC_b α x₀ hx₀ e y hy l hl a b).trans
        ((Finset.le_sup' C_b (Finset.mem_univ α)).trans (le_max_right _ _))

end JointAndCompactBounds

/-! ### 4. Non-vacuity witness on the round 2-sphere -/

section SphereWitness

/-- Non-vacuity witness instantiating the uniform radial frame cover and smooth synchronous
sections for the Levi-Civita connection on the nontrivial compact boundaryless round 2-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem bundleSmoothness_sphere_fin2_witness :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]⟩
    let _ : IsManifold (𝓡 2) ∞ S := IsManifold.of_le (n := ω) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : S ↦ TangentSpace (𝓡 2) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    Nontrivial S ∧
      ∃ r > 0, (∀ x₀ : S, IsNormalDomain (𝓡 2) S x₀ (Metric.ball 0 r)) ∧
        (∀ x₀ : S, ∀ v ∈ Metric.ball (0 : TangentSpace (𝓡 2) x₀) r,
          HasRadialFrameCover (𝓡 2) (EuclideanSpace ℝ (Fin 2))
            (fun x : S ↦ TangentSpace (𝓡 2) x) x₀ v) ∧
        ∀ (x₀ : S) (w : TangentSpace (𝓡 2) x₀),
          ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
            (T% (radialParallelSection (leviCivitaConnection (𝓡 2) S)
              (isMetricCompatible_leviCivitaConnection (𝓡 2)) r w))
            (riemannianExp (𝓡 2) S x₀ '' Metric.ball 0 r) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  let _ : IsManifold (𝓡 2) ∞ S := IsManifold.of_le (n := ω) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hnt : Nontrivial S := by
    let p₁ : S := ⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
    let p₂ : S := ⟨EuclideanSpace.single 1 (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
    refine ⟨⟨p₁, p₂, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : S ↦ x.1.ofLp 0) h
    norm_num [p₁, p₂] at h0
  obtain ⟨r, hr, hnorm, hcov⟩ := exists_uniform_radialFrameCover (𝓡 2) S
    (EuclideanSpace ℝ (Fin 2)) (fun x : S ↦ TangentSpace (𝓡 2) x)
  exact ⟨hnt, r, hr, hnorm, fun x₀ v hv ↦ (hcov x₀ v hv).2, fun x₀ w ↦
    contMDiffOn_radialParallelBundle_section (leviCivitaConnection (𝓡 2) S)
      (isMetricCompatible_leviCivitaConnection (𝓡 2)) (hnorm x₀)
      (fun v hv ↦ (hcov x₀ v hv).2) w⟩

end SphereWitness

end TauCeti

end
