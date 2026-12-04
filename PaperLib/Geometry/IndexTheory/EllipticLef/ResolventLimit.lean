/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticTrace
public import PaperLib.Geometry.IndexTheory.EllipticLef.ParametrixKernel
public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticCases
import PaperLib.Geometry.IndexTheory.EllipticLef.FixedPointLimit

/-!
# Small-`ε` Global Resolvent Trace Limit and Proof of the Elliptic Atiyah–Bott Formula

This module completes the pure-proof under standard Lean axioms of the Atiyah–Bott Lefschetz
fixed-point theorem for
elliptic differential operators on closed smooth manifolds:

1. **Measurability and global trace limit**: `tendsto_operatorTrace_pullbackResolvent` combines
   `operatorTrace_pullbackResolvent_eq_integral` with the uniform `O(ε)` parametrix replacement,
   off-fixed-point decay, near-fixed-point localization (`ParametrixKernel`), and the single
   fixed-point scaling limit (`FixedPointLimit`).
2. **Main theorem**: `atiyahBott_elliptic_lefschetz_fixedPoint_proof` handles the degenerate cases
   via `EllipticCases` and equates the `ε → 0⁺` limit with `supertrace_resolventPow_eq_lefschetz`.
-/

open scoped Manifold ContDiff InnerProductSpace FourierTransform SchwartzMap LineDeriv
  BesselPotentialSpace
open Bundle MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open PaperLib.Geometry.IndexTheory

namespace TauCeti

open PaperLib.Geometry.IndexTheory

noncomputable section

public section

section ResolventLimit

private theorem finrank_lt_two_mul_order_mul (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d N : ℕ} (hd : 0 < d) (hN : Module.finrank ℝ E + 1 ≤ N) :
    (Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) : ℝ) <
      2 * ((((d + d) * N : ℕ) : ℤ) : ℝ) := by
  rw [finrank_euclideanSpace_fin]
  have h1 : Module.finrank ℝ E < 2 * ((d + d) * N) := by nlinarith
  exact_mod_cast h1

/-! ### Part 3: Measurability, Global `O(ε)` Localization, and Single-Bundle Trace Limit -/

private theorem measurable_comp_adjoint_of_continuous_apply
    {X H' : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {r : ℕ} (A B : X → H' →L[ℂ] EuclideanSpace ℂ (Fin r))
    (hA_cont : ∀ u : H', Continuous fun x ↦ A x u)
    (hB_cont : ∀ u : H', Continuous fun x ↦ B x u)
    (S : H' →L[ℂ] H') (hS_hs : S.IsHilbertSchmidt)
    (hS_ker : ∀ u : H', S u = 0 → ∀ x, A x u = 0) :
    Measurable fun x ↦ A x ∘L (B x).adjoint := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H'
  let supp : Set ι := Function.support fun m ↦ ‖S (b m)‖ ^ 2
  have hsupp_cnt : supp.Countable := (hS_hs.summable_norm_sq_apply b).countable_support
  let _ : Countable supp := hsupp_cnt.to_subtype
  let _ : Countable (Finset supp) := inferInstance
  let matToCLM : (Fin r → Fin r → ℂ) →L[ℂ]
      (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun m ↦ LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ WithLp.toLp 2 fun a ↦ ∑ c : Fin r, m a c * v.ofLp c
            map_add' := fun v₁ v₂ ↦ PiLp.ext fun a ↦ by
              simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c v ↦ PiLp.ext fun a ↦ by
              simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring }
        map_add' := fun m₁ m₂ ↦ ContinuousLinearMap.ext fun v ↦ PiLp.ext fun a ↦ by
          simp only [add_apply, WithLp.ofLp_add, Pi.add_apply, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c m ↦ ContinuousLinearMap.ext fun v ↦ PiLp.ext fun a ↦ by
          simp only [smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hmat_eq : (fun x ↦ A x ∘L (B x).adjoint) = fun x ↦
      matToCLM (fun a c ↦ inner ℂ (EuclideanSpace.single a (1 : ℂ))
        ((A x ∘L (B x).adjoint) (EuclideanSpace.single c (1 : ℂ)))) := by
    funext x
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun a ↦ ?_
    change ((A x ∘L (B x).adjoint) v).ofLp a =
      ∑ c : Fin r, inner ℂ (EuclideanSpace.single a (1 : ℂ))
        ((A x ∘L (B x).adjoint) (EuclideanSpace.single c (1 : ℂ))) * v.ofLp c
    have hv : v = ∑ c : Fin r, v.ofLp c • EuclideanSpace.single c (1 : ℂ) := by
      refine PiLp.ext fun c ↦ ?_
      simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [PiLp.inner_apply, Finset.sum_eq_single a]
    · simp [mul_comm]
    · intro j _ hja; simp [hja]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hmat_eq]
  refine matToCLM.continuous.measurable.comp
    (Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦ ?_)
  have hentry_eq : (fun x ↦ inner ℂ (EuclideanSpace.single a (1 : ℂ))
        ((A x ∘L (B x).adjoint) (EuclideanSpace.single c (1 : ℂ)))) =
      fun x ↦ ∑' m : supp,
        inner ℂ (EuclideanSpace.single a (1 : ℂ)) (A x (b m.1)) *
          inner ℂ (B x (b m.1)) (EuclideanSpace.single c (1 : ℂ)) := by
    funext x
    have h1 := (b.tsum_inner_mul_inner ((A x).adjoint (EuclideanSpace.single a (1 : ℂ)))
      ((B x).adjoint (EuclideanSpace.single c (1 : ℂ)))).symm
    rw [ContinuousLinearMap.adjoint_inner_left] at h1
    change inner ℂ (EuclideanSpace.single a (1 : ℂ))
      ((A x ∘L (B x).adjoint) (EuclideanSpace.single c (1 : ℂ))) = _ at h1
    rw [h1]
    have h2 : (fun m : ι ↦
        inner ℂ ((A x).adjoint (EuclideanSpace.single a (1 : ℂ))) (b m) *
          inner ℂ (b m) ((B x).adjoint (EuclideanSpace.single c (1 : ℂ)))) =
        fun m : ι ↦ inner ℂ (EuclideanSpace.single a (1 : ℂ)) (A x (b m)) *
          inner ℂ (B x (b m)) (EuclideanSpace.single c (1 : ℂ)) := by
      funext m
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    rw [h2]
    have hsub : Function.support (fun m : ι ↦
        inner ℂ (EuclideanSpace.single a (1 : ℂ)) (A x (b m)) *
          inner ℂ (B x (b m)) (EuclideanSpace.single c (1 : ℂ))) ⊆ supp := by
      intro m hm
      by_contra hns
      have hS0 : S (b m) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (Function.notMem_support.mp hns))
      exact hm (by dsimp only; rw [hS_ker (b m) hS0 x, inner_zero_right, zero_mul])
    exact (tsum_subtype_eq_of_support_subset hsub).symm
  rw [hentry_eq]
  have hhas : ∀ x, HasSum (fun m : supp ↦
      inner ℂ (EuclideanSpace.single a (1 : ℂ)) (A x (b m.1)) *
        inner ℂ (B x (b m.1)) (EuclideanSpace.single c (1 : ℂ)))
      (∑' m : supp, inner ℂ (EuclideanSpace.single a (1 : ℂ)) (A x (b m.1)) *
        inner ℂ (B x (b m.1)) (EuclideanSpace.single c (1 : ℂ))) := by
    intro x
    refine (Summable.hasSum ?_)
    have hsumm := (b.summable_inner_mul_inner ((A x).adjoint (EuclideanSpace.single a (1 : ℂ)))
      ((B x).adjoint (EuclideanSpace.single c (1 : ℂ)))).comp_injective
        (Subtype.val_injective : Function.Injective (Subtype.val : supp → ι))
    refine hsumm.congr fun m ↦ ?_
    change inner ℂ ((A x).adjoint (EuclideanSpace.single a (1 : ℂ))) (b m.1) *
      inner ℂ (b m.1) ((B x).adjoint (EuclideanSpace.single c (1 : ℂ))) = _
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  refine measurable_of_tendsto_metrizable' (Filter.atTop : Filter (Finset supp))
    (fun s ↦ ?_) (tendsto_pi_nhds.mpr fun x ↦ hhas x)
  exact (continuous_finsetSum s fun m _ ↦
    (continuous_const.inner (hA_cont (b m.1))).mul
      ((hB_cont (b m.1)).inner continuous_const)).measurable

section WithAtlasAndFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private theorem measurable_globalPair_resolventPowLift (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (M₁ : ℕ)
    (hkM : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * M₁ : ℕ) : ℤ) : ℝ))
    (i j : Fin A.m) :
    Measurable fun q : CoordinateSpace (Module.finrank ℝ E) × CoordinateSpace (Module.finrank ℝ E) ↦
      globalPair O hkM (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M₁) i j q.1 q.2 := by
  let R := resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M₁
  have hrew : (fun q : CoordinateSpace (Module.finrank ℝ E) × CoordinateSpace (Module.finrank ℝ E) ↦
        globalPair O hkM R i j q.1 q.2) =
      fun q ↦ (evRecover O hkM j q.2 ∘L R) ∘L (evRecover O hkM i q.1 ∘L R).adjoint := by
    funext q; exact globalPair_eq O hkM R i j q.1 q.2
  rw [hrew]
  exact measurable_comp_adjoint_of_continuous_apply
    (X := CoordinateSpace (Module.finrank ℝ E) × CoordinateSpace (Module.finrank ℝ E))
    (H' := GlobalSobolev O 0)
    (fun q ↦ evRecover O hkM j q.2 ∘L R)
    (fun q ↦ evRecover O hkM i q.1 ∘L R)
    (fun u ↦ (continuous_evRecover O hkM j (R u)).comp continuous_snd)
    (fun u ↦ (continuous_evRecover O hkM i (R u)).comp continuous_fst)
    (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε M₁)
    (isHilbertSchmidt_resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε M₁ hkM)
    (fun u hu q ↦ by
      have h0 : R u = 0 := by
        have hinc := congrArg (fun T ↦ T u)
          (resolventPowOp_eq O L hL_pos hL_symm hL_nonneg hd hε M₁)
        rw [hu] at hinc
        exact globalInclusion_injective O _ (by rw [map_zero]; exact hinc.symm)
      change evRecover O hkM j q.2 (R u) = 0
      rw [h0, map_zero])

omit [BoundarylessManifold I M] in
private theorem exists_pullbackResolvent_weight_bound (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : ContMDiff I I ∞ f) :
    ∃ M_w : ℝ, 0 ≤ M_w ∧ ∀ (i j : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)),
      y ∈ ball 0 (A.radius i) → f (A.csymm i y) ∈ A.dom j →
      |A.γ i (A.csymm i y) ^ 2 * A.density i y * A.γ j (f (A.csymm i y)) ^ 2| *
        ‖liftMatCLM O φ i j (A.csymm i y)‖ ≤ M_w := by
  let n : ℕ := Module.finrank ℝ E
  have hpair : ∀ i j : Fin A.m, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ ball (0 : CoordinateSpace n) (A.radius i),
      f (A.csymm i y) ∈ A.dom j →
      |A.γ i (A.csymm i y) ^ 2 * A.density i y * A.γ j (f (A.csymm i y)) ^ 2| *
        ‖liftMatCLM O φ i j (A.csymm i y)‖ ≤ B := by
    intro i j
    let CDj : Set M := A.csymm j '' closedBall 0 (A.radius j)
    have hCDj_closed : IsClosed CDj := by
      dsimp only [CDj]
      rw [A.csymm_eq]
      exact ((isCompact_closedBall (0 : CoordinateSpace n) (A.radius j)).image_of_continuousOn
        ((continuousOn_centeredChartSymm I (fun _ hz ↦ A.target_subset_ball j hz)).mono
          (closedBall_subset_ball (by linarith [A.radius_pos j])))).isClosed
    have hCDj_sub : CDj ⊆ A.bigDom j := by
      rintro _ ⟨z, hz, rfl⟩
      rw [A.bigDom_eq, A.csymm_eq]
      exact ⟨z, closedBall_subset_ball (by linarith [A.radius_pos j]) hz, rfl⟩
    let K : Set (CoordinateSpace n) :=
      closedBall 0 (A.radius i) ∩ (fun y ↦ f (A.csymm i y)) ⁻¹' CDj
    have hsym_cont : ContinuousOn (A.csymm i) (closedBall 0 (A.radius i)) := by
      rw [A.csymm_eq]
      exact (continuousOn_centeredChartSymm I (fun _ hz ↦ A.target_subset_ball i hz)).mono
        (closedBall_subset_ball (by linarith [A.radius_pos i]))
    have hK_closed : IsClosed K :=
      (hf.continuous.comp_continuousOn hsym_cont).preimage_isClosed_of_isClosed
        isClosed_closedBall hCDj_closed
    have hK_comp' : IsCompact K :=
      (isCompact_closedBall _ _).of_isClosed_subset hK_closed Set.inter_subset_left
    have hF_cont : ContinuousOn (fun y : CoordinateSpace n ↦
        |A.γ i (A.csymm i y) ^ 2 * A.density i y * A.γ j (f (A.csymm i y)) ^ 2| *
          ‖liftMatCLM O φ i j (A.csymm i y)‖) K := by
      intro y hy
      have hy_big : A.csymm i y ∈ A.bigDom i := by
        rw [A.bigDom_eq, A.csymm_eq]
        exact ⟨y, closedBall_subset_ball (by linarith [A.radius_pos i]) hy.1, rfl⟩
      have hfx_big : f (A.csymm i y) ∈ A.bigDom j := hCDj_sub hy.2
      have hsym_at : ContinuousAt (A.csymm i) y := by
        rw [A.csymm_eq]
        exact (continuousOn_centeredChartSymm I
            (fun _ hz ↦ A.target_subset_ball i hz)).continuousAt
          (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith [A.radius_pos i]) hy.1))
      have hγi_at : ContinuousAt (fun z ↦ A.γ i (A.csymm i z)) y :=
        (A.γ i).2.continuous.continuousAt.comp hsym_at
      have hρ_at : ContinuousAt (A.density i) y :=
        (A.contDiffAt_density (i := i)
          (closedBall_subset_ball (by linarith [A.radius_pos i]) hy.1)).continuousAt
      have hγj_at : ContinuousAt (fun z ↦ A.γ j (f (A.csymm i z))) y :=
        ContinuousAt.comp (g := fun x ↦ A.γ j x) (f := fun z ↦ f (A.csymm i z))
          (A.γ j).2.continuous.continuousAt (hf.continuous.continuousAt.comp hsym_at)
      have hlift_at : ContinuousAt (fun z ↦ liftMatCLM O φ i j (A.csymm i z)) y :=
        (continuousAt_liftMatCLM O T φ hT hf.continuous hy_big hfx_big).comp hsym_at
      exact (((((hγi_at.pow 2).mul hρ_at).mul (hγj_at.pow 2)).abs).mul hlift_at.norm
        ).continuousWithinAt
    obtain ⟨B, hB⟩ := hK_comp'.exists_bound_of_continuousOn hF_cont
    refine ⟨max B 0, le_max_right _ _, fun y hy hfx ↦ ?_⟩
    have hyK : y ∈ K := ⟨ball_subset_closedBall hy, by
      dsimp only [CDj]
      rw [A.dom_eq] at hfx
      rw [A.csymm_eq j]
      exact Set.image_mono ball_subset_closedBall hfx⟩
    have hb := hB y hyK
    rw [Real.norm_of_nonneg (by positivity)] at hb
    exact hb.trans (le_max_left _ _)
  choose Bij hBij_nn hBij using hpair
  refine ⟨∑ i : Fin A.m, ∑ j : Fin A.m, Bij i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hBij_nn i j,
    fun i j y hy hfx ↦ ?_⟩
  exact (hBij i j y hy hfx).trans ((Finset.single_le_sum (fun j' _ ↦ hBij_nn i j')
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hBij_nn i' j') (Finset.mem_univ i)))

private theorem integrableOn_pullbackResolvent_chartIntegrand (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : ContMDiff I I ∞ f) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (M₁ : ℕ)
    (hkM : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * M₁ : ℕ) : ℤ) : ℝ))
    (M_w : ℝ) (hMw_nn : 0 ≤ M_w)
    (hMw : ∀ (i j : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)),
      y ∈ ball 0 (A.radius i) → f (A.csymm i y) ∈ A.dom j →
      |A.γ i (A.csymm i y) ^ 2 * A.density i y * A.γ j (f (A.csymm i y)) ^ 2| *
        ‖liftMatCLM O φ i j (A.csymm i y)‖ ≤ M_w)
    (i : Fin A.m) :
    IntegrableOn (fun y : CoordinateSpace (Module.finrank ℝ E) ↦
      (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
        ∑ j : Fin A.m,
          (A.dom j).indicator (fun x ↦
            (((A.γ j x) ^ 2 : ℝ) : ℂ) *
              LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
                ((liftMatCLM O φ i j (A.csymm i y) ∘L
                  globalPair O hkM (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M₁)
                    i j y (A.cmap j x)).toLinearMap))
            (f (A.csymm i y))) (ball 0 (A.radius i)) volume := by
  let n : ℕ := Module.finrank ℝ E
  let r : ℕ := Module.finrank ℝ F
  let E_F := EuclideanSpace ℂ (Fin r)
  let trF := traceCLM ℂ E_F
  let R := resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M₁
  have hsym_cont : ContinuousOn (A.csymm i) (ball 0 (A.radius i)) := by
    rw [A.csymm_eq]
    exact (continuousOn_centeredChartSymm I (fun _ hz ↦ A.target_subset_ball i hz)).mono
      (ball_subset_ball (by linarith [A.radius_pos i]))
  have hpre_cont : ContinuousOn (fun y ↦
      (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ)) (ball 0 (A.radius i)) := by
    intro y hy
    have hsym_at := hsym_cont.continuousAt (isOpen_ball.mem_nhds hy)
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((((A.γ i).2.continuous.continuousAt.comp hsym_at).pow 2).mul
        (A.contDiffAt_density (i := i) (ball_subset_ball (by linarith [A.radius_pos i]) hy)
          ).continuousAt)).continuousWithinAt
  have hterm_meas : ∀ j : Fin A.m, AEStronglyMeasurable (fun y ↦
      (A.dom j).indicator (fun x ↦
        (((A.γ j x) ^ 2 : ℝ) : ℂ) *
          LinearMap.trace ℂ E_F
            ((liftMatCLM O φ i j (A.csymm i y) ∘L
              globalPair O hkM R i j y (A.cmap j x)).toLinearMap))
        (f (A.csymm i y))) (volume.restrict (ball 0 (A.radius i))) := by
    intro j
    let Uj : Set (CoordinateSpace n) :=
      {y ∈ ball 0 (A.radius i) | f (A.csymm i y) ∈ A.dom j}
    have hUj_open : IsOpen Uj :=
      (hf.continuous.comp_continuousOn hsym_cont).isOpen_inter_preimage isOpen_ball
        (A.isOpen_dom j)
    have hpair_meas : Measurable fun q : CoordinateSpace n × CoordinateSpace n ↦
        globalPair O hkM R i j q.1 q.2 :=
      measurable_globalPair_resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M₁ hkM i j
    have hmap_cont : ContinuousOn (fun y ↦ (y, A.cmap j (f (A.csymm i y)))) Uj := by
      intro y hy
      have hsym_at := hsym_cont.continuousAt (isOpen_ball.mem_nhds hy.1)
      have hfx_at : ContinuousAt (fun z ↦ f (A.csymm i z)) y :=
        hf.continuous.continuousAt.comp hsym_at
      have hcm_at : ContinuousAt (A.cmap j) (f (A.csymm i y)) := by
        rw [A.cmap_eq]
        exact (continuousOn_centeredChart I (A.center j)).continuousAt
          (Filter.mem_of_superset ((A.isOpen_dom j).mem_nhds hy.2)
            (fun z hz ↦ A.closedBigDom_subset_source j
              (A.bigDom_subset_closedBigDom j (A.dom_subset_bigDom j hz))))
      exact (continuousAt_id.prodMk (ContinuousAt.comp (g := A.cmap j)
        (f := fun z ↦ f (A.csymm i z)) hcm_at hfx_at)).continuousWithinAt
    have hgp_meas : AEStronglyMeasurable (fun y ↦
        globalPair O hkM R i j y (A.cmap j (f (A.csymm i y)))) (volume.restrict Uj) :=
      (hpair_meas.comp_aemeasurable
        (hmap_cont.aemeasurable hUj_open.measurableSet)).aestronglyMeasurable
    have hlift_cont : ContinuousOn (fun y ↦ liftMatCLM O φ i j (A.csymm i y)) Uj := by
      intro y hy
      have hsym_at := hsym_cont.continuousAt (isOpen_ball.mem_nhds hy.1)
      exact ((continuousAt_liftMatCLM O T φ hT hf.continuous
        (A.dom_subset_bigDom i (by rw [A.dom_eq, A.csymm_eq]; exact ⟨y, hy.1, rfl⟩))
        (A.dom_subset_bigDom j hy.2)).comp hsym_at).continuousWithinAt
    have hγj_cont : ContinuousOn (fun y ↦ (((A.γ j (f (A.csymm i y))) ^ 2 : ℝ) : ℂ)) Uj := by
      intro y hy
      have hsym_at := hsym_cont.continuousAt (isOpen_ball.mem_nhds hy.1)
      exact (Complex.continuous_ofReal.continuousAt.comp
        ((ContinuousAt.comp (g := fun x ↦ A.γ j x) (f := fun z ↦ f (A.csymm i z))
          (A.γ j).2.continuous.continuousAt
          (hf.continuous.continuousAt.comp hsym_at)).pow 2)).continuousWithinAt
    have hraw_meas : AEStronglyMeasurable (fun y ↦
        (((A.γ j (f (A.csymm i y))) ^ 2 : ℝ) : ℂ) *
          trF (liftMatCLM O φ i j (A.csymm i y) ∘L
            globalPair O hkM R i j y (A.cmap j (f (A.csymm i y)))))
        (volume.restrict Uj) := by
      have hcomp_meas : AEStronglyMeasurable (fun y ↦
          liftMatCLM O φ i j (A.csymm i y) ∘L
            globalPair O hkM R i j y (A.cmap j (f (A.csymm i y))))
          (volume.restrict Uj) :=
        (ContinuousLinearMap.compL ℂ E_F E_F E_F).continuous₂.comp_aestronglyMeasurable
          ((hlift_cont.aestronglyMeasurable hUj_open.measurableSet).prodMk hgp_meas)
      exact (hγj_cont.aestronglyMeasurable hUj_open.measurableSet).mul
        (trF.continuous.comp_aestronglyMeasurable hcomp_meas)
    have hraw_ind : AEStronglyMeasurable (Uj.indicator fun y ↦
        (((A.γ j (f (A.csymm i y))) ^ 2 : ℝ) : ℂ) *
          trF (liftMatCLM O φ i j (A.csymm i y) ∘L
            globalPair O hkM R i j y (A.cmap j (f (A.csymm i y))))) volume :=
      (aestronglyMeasurable_indicator_iff hUj_open.measurableSet).mpr hraw_meas
    refine (hraw_ind.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    by_cases hfx : f (A.csymm i y) ∈ A.dom j
    · have hyU : y ∈ Uj := ⟨hy, hfx⟩
      rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hfx, traceCLM_apply]
    · have hnot : y ∉ Uj := fun h ↦ hfx h.2
      simp only [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hfx]
  have hFR_meas : AEStronglyMeasurable (fun y ↦
      (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
        ∑ j : Fin A.m,
          (A.dom j).indicator (fun x ↦
            (((A.γ j x) ^ 2 : ℝ) : ℂ) *
              LinearMap.trace ℂ E_F
                ((liftMatCLM O φ i j (A.csymm i y) ∘L
                  globalPair O hkM R i j y (A.cmap j x)).toLinearMap))
            (f (A.csymm i y))) (volume.restrict (ball 0 (A.radius i))) :=
    (hpre_cont.aestronglyMeasurable measurableSet_ball).mul
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hterm_meas j)
  obtain ⟨B_ev, hBev_nn, hBev⟩ := exists_norm_evRecover_le O hkM
  let B_gp : ℝ := (B_ev * ‖R‖) * (B_ev * ‖R‖)
  refine IntegrableOn.of_bound measure_ball_lt_top hFR_meas
    ((A.m : ℝ) * (M_w * (‖trF‖ * B_gp)))
    (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : Fin A.m, ‖(((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
          (A.dom j).indicator (fun x ↦
            (((A.γ j x) ^ 2 : ℝ) : ℂ) *
              LinearMap.trace ℂ E_F
                ((liftMatCLM O φ i j (A.csymm i y) ∘L
                  globalPair O hkM R i j y (A.cmap j x)).toLinearMap))
            (f (A.csymm i y))‖
      ≤ ∑ _j : Fin A.m, M_w * (‖trF‖ * B_gp) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hfx : f (A.csymm i y) ∈ A.dom j
        · rw [Set.indicator_of_mem hfx, ← mul_assoc, ← Complex.ofReal_mul, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, ← traceCLM_apply]
          have hgp_bd : ‖globalPair O hkM R i j y (A.cmap j (f (A.csymm i y)))‖ ≤ B_gp := by
            rw [globalPair_eq]
            calc _ ≤ ‖evRecover O hkM j (A.cmap j (f (A.csymm i y))) ∘L R‖ *
                    ‖(evRecover O hkM i y ∘L R).adjoint‖ := opNorm_comp_le _ _
              _ = ‖evRecover O hkM j (A.cmap j (f (A.csymm i y))) ∘L R‖ *
                    ‖evRecover O hkM i y ∘L R‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
              _ ≤ (B_ev * ‖R‖) * (B_ev * ‖R‖) :=
                  mul_le_mul ((opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_right (hBev _ _) (norm_nonneg _)))
                    ((opNorm_comp_le _ _).trans
                      (mul_le_mul_of_nonneg_right (hBev _ _) (norm_nonneg _)))
                    (norm_nonneg _) (by positivity)
          calc _ ≤ |A.γ i (A.csymm i y) ^ 2 * A.density i y * A.γ j (f (A.csymm i y)) ^ 2| *
                  (‖trF‖ * (‖liftMatCLM O φ i j (A.csymm i y)‖ * B_gp)) := by
                gcongr
                exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
                  ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hgp_bd (norm_nonneg _)))
                  (norm_nonneg _))
            _ = (|A.γ i (A.csymm i y) ^ 2 * A.density i y * A.γ j (f (A.csymm i y)) ^ 2| *
                  ‖liftMatCLM O φ i j (A.csymm i y)‖) * (‖trF‖ * B_gp) := by ring
            _ ≤ M_w * (‖trF‖ * B_gp) := by gcongr; exact hMw i j y hy hfx
        · rw [Set.indicator_of_notMem hfx, mul_zero, norm_zero]
          dsimp only [B_gp]; positivity
    _ = (A.m : ℝ) * (M_w * (‖trF‖ * B_gp)) := by simp

private theorem integrableOn_fixChart_localParametrix (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : ContMDiff I I ∞ f)
    {M₁ : ℕ} (hmPow : Module.finrank ℝ E < 2 * d * M₁) (N : ℕ)
    (p : {x : M // f x = x}) {ε : ℝ} (hε : 0 < ε) :
    let l₀ := A.fixChart p
    let f_loc : CoordinateSpace (Module.finrank ℝ E) → CoordinateSpace (Module.finrank ℝ E) :=
      fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y))
    IntegrableOn (fun y ↦
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
        ((liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
          ∫ w in ball 0 (A.fixOuterRadius p),
            paramKernel O hd L hL_pos l₀ M₁ N hε (f_loc y) w ∘L
              (paramKernel O hd L hL_pos l₀ M₁ N hε y w).adjoint).toLinearMap))
      (ball 0 (A.fixInnerRadius p)) volume := by
  intro l₀ f_loc
  let n : ℕ := Module.finrank ℝ E
  let r : ℕ := Module.finrank ℝ F
  let E_F := EuclideanSpace ℂ (Fin r)
  let trF := traceCLM ℂ E_F
  have hfloc_c : ContinuousOn f_loc (closedBall 0 (A.fixInnerRadius p)) := fun y hy ↦
    (contDiffAt_fixChart_fLoc A hf p hy).continuousAt.continuousWithinAt
  have hlift_c : ContinuousOn (fun y ↦ liftMatCLM O φ l₀ l₀ (A.csymm l₀ y))
      (closedBall 0 (A.fixInnerRadius p)) := by
    intro y hy
    have hy_big : A.csymm l₀ y ∈ A.bigDom l₀ := by
      rw [A.bigDom_eq, A.csymm_eq]
      exact ⟨y, closedBall_subset_ball (by
        linarith [A.fixInnerRadius_pos p, A.two_mul_fixInnerRadius_le p,
          A.fixOuterRadius_le p, A.radius_pos l₀]) hy, rfl⟩
    have hfx_big : f (A.csymm l₀ y) ∈ A.bigDom l₀ := by
      have h1 : f (A.csymm l₀ y) ∈ A.fixBall p := by
        rw [A.fixBall_eq, A.csymm_eq, A.center_fixChart p]
        exact A.mapsTo_f_fixInner p ⟨y, hy, rfl⟩
      exact A.dom_subset_bigDom l₀ (A.fixBall_subset_dom p h1)
    have hsym_c : ContinuousAt (A.csymm l₀) y := by
      rw [A.csymm_eq]
      exact (continuousOn_centeredChartSymm I
          (fun _ hz ↦ A.target_subset_ball l₀ hz)).continuousAt
        (isOpen_ball.mem_nhds
          (closedBall_subset_ball (by
            linarith [A.fixInnerRadius_pos p, A.two_mul_fixInnerRadius_le p,
              A.fixOuterRadius_le p, A.radius_pos l₀]) hy))
    exact ((continuousAt_liftMatCLM O T φ hT hf.continuous hy_big hfx_big).comp
      hsym_c).continuousWithinAt
  have hpk_cont : Continuous (fun q : CoordinateSpace n × CoordinateSpace n ↦
      paramKernel O hd L hL_pos l₀ M₁ N hε q.1 q.2) := by
    have hrew : (fun q : CoordinateSpace n × CoordinateSpace n ↦
          paramKernel O hd L hL_pos l₀ M₁ N hε q.1 q.2) =
        fun q ↦ ∑ k ∈ Finset.range (N + 1),
          ((ε : ℂ) ^ k) • paramKernelTerm O hd L hL_pos l₀ M₁ k hε q.1 q.2 := by
      funext q; rw [paramKernel_eq_sum]
    rw [hrew]
    exact continuous_finsetSum _ fun k _ ↦
      (continuous_const_smul ((ε : ℂ) ^ k)).comp
        (continuous_paramKernelTerm O hd L hL_pos l₀ hmPow k hε)
  have hprod_c : ContinuousOn (fun q : CoordinateSpace n × CoordinateSpace n ↦
      trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ q.1) ∘L
        paramKernel O hd L hL_pos l₀ M₁ N hε (f_loc q.1) q.2 ∘L
        (paramKernel O hd L hL_pos l₀ M₁ N hε q.1 q.2).adjoint))
      (closedBall 0 (A.fixInnerRadius p) ×ˢ closedBall 0 (A.fixOuterRadius p)) := by
    have hc1 : ContinuousOn (fun q : CoordinateSpace n × CoordinateSpace n ↦
        liftMatCLM O φ l₀ l₀ (A.csymm l₀ q.1))
        (closedBall 0 (A.fixInnerRadius p) ×ˢ closedBall 0 (A.fixOuterRadius p)) :=
      hlift_c.comp continuousOn_fst fun q hq ↦ hq.1
    have hfloc_fst : ContinuousOn
        (fun q : CoordinateSpace n × CoordinateSpace n ↦ f_loc q.1)
        (closedBall 0 (A.fixInnerRadius p) ×ˢ closedBall 0 (A.fixOuterRadius p)) :=
      hfloc_c.comp continuousOn_fst fun q hq ↦ hq.1
    have hc2 : ContinuousOn (fun q : CoordinateSpace n × CoordinateSpace n ↦
        paramKernel O hd L hL_pos l₀ M₁ N hε (f_loc q.1) q.2)
        (closedBall 0 (A.fixInnerRadius p) ×ˢ closedBall 0 (A.fixOuterRadius p)) :=
      hpk_cont.comp_continuousOn (hfloc_fst.prodMk continuousOn_snd)
    have hc3 : ContinuousOn (fun q : CoordinateSpace n × CoordinateSpace n ↦
        (paramKernel O hd L hL_pos l₀ M₁ N hε q.1 q.2).adjoint)
        (closedBall 0 (A.fixInnerRadius p) ×ˢ closedBall 0 (A.fixOuterRadius p)) :=
      ContinuousLinearMap.adjoint.continuous.comp_continuousOn hpk_cont.continuousOn
    have h23 :=
      ((ContinuousLinearMap.compL ℂ E_F E_F E_F).continuous.comp_continuousOn hc2).clm_apply hc3
    have h123 :=
      ((ContinuousLinearMap.compL ℂ E_F E_F E_F).continuous.comp_continuousOn hc1).clm_apply h23
    exact trF.continuous.comp_continuousOn h123
  have hprod_int : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ q.1) ∘L
        paramKernel O hd L hL_pos l₀ M₁ N hε (f_loc q.1) q.2 ∘L
        (paramKernel O hd L hL_pos l₀ M₁ N hε q.1 q.2).adjoint))
      ((volume.restrict (ball 0 (A.fixInnerRadius p))).prod
        (volume.restrict (ball 0 (A.fixOuterRadius p)))) := by
    rw [Measure.prod_restrict]
    exact (hprod_c.integrableOn_compact
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).mono_set
      (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
  refine hprod_int.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y _
  have hint_w : IntegrableOn (fun w ↦
      paramKernel O hd L hL_pos l₀ M₁ N hε (f_loc y) w ∘L
        (paramKernel O hd L hL_pos l₀ M₁ N hε y w).adjoint)
      (ball 0 (A.fixOuterRadius p)) volume := by
    have hc : Continuous (fun w ↦
        paramKernel O hd L hL_pos l₀ M₁ N hε (f_loc y) w ∘L
          (paramKernel O hd L hL_pos l₀ M₁ N hε y w).adjoint) :=
      ((ContinuousLinearMap.compL ℂ E_F E_F E_F).continuous.comp
        (hpk_cont.comp (continuous_const.prodMk continuous_id))).clm_apply
        (ContinuousLinearMap.adjoint.continuous.comp
          (hpk_cont.comp (continuous_const.prodMk continuous_id)))
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  let L_tr : (E_F →L[ℂ] E_F) →L[ℂ] ℂ :=
    trF.comp (ContinuousLinearMap.compL ℂ E_F E_F E_F (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y)))
  have hcomm := L_tr.integral_comp_comm hint_w
  dsimp only [L_tr] at hcomm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply] at hcomm
  exact hcomm.trans (traceCLM_apply _)

private noncomputable def pullbackResolventIntegrand (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (M₁ : ℕ)
    (hkM : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * M₁ : ℕ) : ℤ) : ℝ))
    (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) : ℂ :=
  (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
    ∑ j : Fin A.m,
      (A.dom j).indicator (fun x ↦
        (((A.γ j x) ^ 2 : ℝ) : ℂ) *
          LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
            ((liftMatCLM O φ i j (A.csymm i y) ∘L
              globalPair O hkM (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M₁)
                i j y (A.cmap j x)).toLinearMap))
        (f (A.csymm i y))

private theorem norm_pullbackResolventIntegrand_offFixedPt_le (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hd : 0 < d) (M₁ : ℕ)
    (hkM : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * M₁ : ℕ) : ℤ) : ℝ))
    {M_w Crep Coff : ℝ} (hMw_nn : 0 ≤ M_w) (hCrep_nn : 0 ≤ Crep) (hCoff_nn : 0 ≤ Coff)
    (hMw : ∀ (i j : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)),
      y ∈ ball 0 (A.radius i) → f (A.csymm i y) ∈ A.dom j →
      |A.γ i (A.csymm i y) ^ 2 * A.density i y * A.γ j (f (A.csymm i y)) ^ 2| *
        ‖liftMatCLM O φ i j (A.csymm i y)‖ ≤ M_w)
    (hCrep : ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ (i j : Fin A.m) (y z : CoordinateSpace (Module.finrank ℝ E)),
        ‖globalPair O hkM (globalParametrix O hd L hL_pos M₁ (Module.finrank ℝ E) hε) i j y z -
          globalPair O hkM (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M₁) i j y z‖ ≤
          Crep * ε)
    (hCoff : ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ (i j : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)),
        y ∈ ball 0 (A.radius i) →
        A.csymm i y ∉ ⋃ p : {x : M // f x = x}, A.fixInnerBall p →
        f (A.csymm i y) ∈ A.dom j →
        ‖globalPair O hkM (globalParametrix O hd L hL_pos M₁ (Module.finrank ℝ E) hε) i j y
          (A.cmap j (f (A.csymm i y)))‖ ≤ Coff * ε)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) (hy : y ∈ ball 0 (A.radius i))
    (hnot : A.csymm i y ∉ ⋃ p : {x : M // f x = x}, A.fixInnerBall p) :
    ‖pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd hε M₁ hkM i y‖ ≤
      (A.m : ℝ) *
        (M_w * (‖traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))‖ * (Crep + Coff))) *
        ε := by
  let trF := traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
  dsimp only [pullbackResolventIntegrand]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : Fin A.m, _
      ≤ ∑ _j : Fin A.m, M_w * (‖trF‖ * (Crep + Coff)) * ε := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hfx : f (A.csymm i y) ∈ A.dom j
        · rw [Set.indicator_of_mem hfx, ← mul_assoc, ← Complex.ofReal_mul, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, ← traceCLM_apply]
          have hgp_le : ‖globalPair O hkM
                (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M₁)
                i j y (A.cmap j (f (A.csymm i y)))‖ ≤ (Crep + Coff) * ε := by
            let P := globalParametrix O hd L hL_pos M₁ (Module.finrank ℝ E) hε
            let R := resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M₁
            have h1 := hCrep hε hε1 i j y (A.cmap j (f (A.csymm i y)))
            have h2 := hCoff hε hε1 i j y hy hnot hfx
            calc ‖globalPair O hkM R i j y (A.cmap j (f (A.csymm i y)))‖
                = ‖-(globalPair O hkM P i j y (A.cmap j (f (A.csymm i y))) -
                    globalPair O hkM R i j y (A.cmap j (f (A.csymm i y)))) +
                    globalPair O hkM P i j y (A.cmap j (f (A.csymm i y)))‖ := by
                  congr 1; abel
              _ ≤ ‖globalPair O hkM P i j y (A.cmap j (f (A.csymm i y))) -
                    globalPair O hkM R i j y (A.cmap j (f (A.csymm i y)))‖ +
                  ‖globalPair O hkM P i j y (A.cmap j (f (A.csymm i y)))‖ :=
                  (norm_add_le _ _).trans_eq (by rw [norm_neg])
              _ ≤ Crep * ε + Coff * ε := add_le_add h1 h2
              _ = (Crep + Coff) * ε := by ring
          calc _ ≤ |A.γ i (A.csymm i y) ^ 2 * A.density i y * A.γ j (f (A.csymm i y)) ^ 2| *
                  (‖trF‖ *
                    (‖liftMatCLM O φ i j (A.csymm i y)‖ * ((Crep + Coff) * ε))) := by
                gcongr
                exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
                  ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hgp_le (norm_nonneg _)))
                  (norm_nonneg _))
            _ = (|A.γ i (A.csymm i y) ^ 2 * A.density i y * A.γ j (f (A.csymm i y)) ^ 2| *
                  ‖liftMatCLM O φ i j (A.csymm i y)‖) * (‖trF‖ * (Crep + Coff)) * ε := by ring
            _ ≤ M_w * (‖trF‖ * (Crep + Coff)) * ε := by
                have hε0 : 0 ≤ ε := hε.le
                gcongr; exact hMw i j y hy hfx
        · rw [Set.indicator_of_notMem hfx, mul_zero, norm_zero]
          have hε0 : 0 ≤ ε := hε.le; positivity
    _ = (A.m : ℝ) * (M_w * (‖trF‖ * (Crep + Coff))) * ε := by simp [mul_assoc]

private theorem tendsto_pullbackResolventIntegrand_fixChart (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : ContMDiff I I ∞ f) (hd : 0 < d) (M₁ : ℕ)
    (hkM : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * M₁ : ℕ) : ℤ) : ℝ))
    (hmPow : Module.finrank ℝ E < 2 * d * M₁)
    {M_w Crep Coff : ℝ} (hMw_nn : 0 ≤ M_w) (hCrep_nn : 0 ≤ Crep) (hCoff_nn : 0 ≤ Coff)
    (hMw : ∀ (i j : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)),
      y ∈ ball 0 (A.radius i) → f (A.csymm i y) ∈ A.dom j →
      |A.γ i (A.csymm i y) ^ 2 * A.density i y * A.γ j (f (A.csymm i y)) ^ 2| *
        ‖liftMatCLM O φ i j (A.csymm i y)‖ ≤ M_w)
    (hCrep : ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ (i j : Fin A.m) (y z : CoordinateSpace (Module.finrank ℝ E)),
        ‖globalPair O hkM (globalParametrix O hd L hL_pos M₁ (Module.finrank ℝ E) hε) i j y z -
          globalPair O hkM (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M₁) i j y z‖ ≤
          Crep * ε)
    (hCoff : ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ (i j : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)),
        y ∈ ball 0 (A.radius i) →
        A.csymm i y ∉ ⋃ p : {x : M // f x = x}, A.fixInnerBall p →
        f (A.csymm i y) ∈ A.dom j →
        ‖globalPair O hkM (globalParametrix O hd L hL_pos M₁ (Module.finrank ℝ E) hε) i j y
          (A.cmap j (f (A.csymm i y)))‖ ≤ Coff * ε)
    (p : {x : M // f x = x}) :
    Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
        ∫ y in ball 0 (A.radius (A.fixChart p)),
          pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM
            (A.fixChart p) y)
      (Filter.comap Subtype.val (𝓝[>] 0))
      (𝓝 (((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) /
        |localLefschetzDet I f p| : ℝ) : ℂ))) := by
  classical
  let lPos : Filter {ε : ℝ // 0 < ε} := Filter.comap Subtype.val (𝓝[>] 0)
  let n : ℕ := Module.finrank ℝ E
  let r : ℕ := Module.finrank ℝ F
  let trF := traceCLM ℂ (EuclideanSpace ℂ (Fin r))
  let l₀ := A.fixChart p
  let f_loc : CoordinateSpace n → CoordinateSpace n :=
    fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y))
  have hε_tendsto : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦ ε.1) lPos (𝓝 0) :=
    (tendsto_comap : Tendsto Subtype.val lPos (𝓝[>] 0)).mono_right nhdsWithin_le_nhds
  have hε_le1 : ∀ᶠ ε : {ε : ℝ // 0 < ε} in lPos, ε.1 ≤ 1 :=
    hε_tendsto.eventually (Iic_mem_nhds zero_lt_one)
  have hsub_in : ball (0 : CoordinateSpace n) (A.fixInnerRadius p) ⊆
      ball (0 : CoordinateSpace n) (A.radius l₀) :=
    ball_subset_ball (by
      linarith [A.fixInnerRadius_pos p, A.two_mul_fixInnerRadius_le p, A.fixOuterRadius_le p])
  obtain ⟨Cloc, hCloc_nn, hCloc⟩ :=
    exists_norm_evRecover_globalParametrix_fixChart_sub_le O hd L hL_pos hmPow n hkM p
  let locInt : {ε : ℝ // 0 < ε} → ℂ := fun ε ↦
    ∫ y in ball 0 (A.fixInnerRadius p),
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r))
        ((liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
          ∫ w in ball 0 (A.fixOuterRadius p),
            paramKernel O hd L hL_pos l₀ M₁ n ε.2 (f_loc y) w ∘L
              (paramKernel O hd L hL_pos l₀ M₁ n ε.2 y w).adjoint).toLinearMap)
  have hloc_lim : Tendsto locInt lPos
      (𝓝 (((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) /
        |localLefschetzDet I f p| : ℝ) : ℂ))) :=
    tendsto_fixChart_localParametrix_integral O hd L hL_pos T φ hT hf hmPow n p
  have hdiff_lim : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
      (∫ y in ball 0 (A.radius l₀),
        pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM l₀ y) -
        locInt ε) lPos (𝓝 0) := by
    let K_out : ℝ := ((A.m : ℝ) * (M_w * (‖trF‖ * (Crep + Coff)))) *
      volume.real (ball (0 : CoordinateSpace n) (A.radius l₀))
    let K_in : ℝ := (M_w * (‖trF‖ * (Crep + Cloc))) *
      volume.real (ball (0 : CoordinateSpace n) (A.fixInnerRadius p))
    have hbd : ∀ᶠ ε : {ε : ℝ // 0 < ε} in lPos,
        ‖(∫ y in ball 0 (A.radius l₀),
            pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM l₀ y) -
          locInt ε‖ ≤ (K_in + K_out) * ε.1 := by
      filter_upwards [hε_le1] with ε hε1
      have hFR_int : IntegrableOn
          (pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM l₀)
          (ball 0 (A.radius l₀)) volume :=
        integrableOn_pullbackResolvent_chartIntegrand O L hL_pos hL_symm hL_nonneg T φ hT hf hd
          ε.2 M₁ hkM M_w hMw_nn hMw l₀
      have hsplit : ∫ y in ball 0 (A.radius l₀),
            pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM l₀ y =
          (∫ y in ball 0 (A.fixInnerRadius p),
              pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM l₀ y) +
            ∫ y in ball 0 (A.radius l₀) \ ball 0 (A.fixInnerRadius p),
              pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM l₀ y := by
        have h := setIntegral_union (μ := volume)
          (f := pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM l₀)
          disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
          (hFR_int.mono_set hsub_in) (hFR_int.mono_set Set.sdiff_subset)
        rwa [Set.union_sdiff_cancel hsub_in] at h
      rw [hsplit, add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [add_mul]
      refine add_le_add ?_ ?_
      · have hloc_int : IntegrableOn (fun y ↦
            LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r))
              ((liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                ∫ w in ball 0 (A.fixOuterRadius p),
                  paramKernel O hd L hL_pos l₀ M₁ n ε.2 (f_loc y) w ∘L
                    (paramKernel O hd L hL_pos l₀ M₁ n ε.2 y w).adjoint).toLinearMap))
            (ball 0 (A.fixInnerRadius p)) volume :=
          integrableOn_fixChart_localParametrix O hd L hL_pos T φ hT hf hmPow n p ε.2
        rw [← integral_sub (hFR_int.mono_set hsub_in) hloc_int]
        have hpt_in : ∀ y ∈ ball (0 : CoordinateSpace n) (A.fixInnerRadius p),
            ‖pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM l₀ y -
              LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r))
                ((liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                  ∫ w in ball 0 (A.fixOuterRadius p),
                    paramKernel O hd L hL_pos l₀ M₁ n ε.2 (f_loc y) w ∘L
                      (paramKernel O hd L hL_pos l₀ M₁ n ε.2 y w).adjoint).toLinearMap)‖ ≤
            (M_w * (‖trF‖ * (Crep + Cloc))) * ε.1 := by
          intro y hy
          have hy_out : y ∈ ball 0 (A.fixOuterRadius p) :=
            ball_subset_ball (by linarith [A.two_mul_fixInnerRadius_le p, A.fixInnerRadius_pos p])
              hy
          have hy_fb : A.csymm l₀ y ∈ A.fixBall p := by
            rw [A.fixBall_eq, A.csymm_eq, A.center_fixChart p]
            exact ⟨y, hy_out, rfl⟩
          have hfx_fb : f (A.csymm l₀ y) ∈ A.fixBall p := by
            rw [A.fixBall_eq, A.csymm_eq, A.center_fixChart p]
            exact A.mapsTo_f_fixInner p ⟨y, ball_subset_closedBall hy, rfl⟩
          have hfx_dom : f (A.csymm l₀ y) ∈ A.dom l₀ := A.fixBall_subset_dom p hfx_fb
          have hfloc_ball : f_loc y ∈ ball 0 (A.fixOuterRadius p) := by
            obtain ⟨z, hz, hz_eq⟩ := A.mapsTo_f_fixInner p ⟨y, ball_subset_closedBall hy, rfl⟩
            have hcm : f_loc y = z := by
              dsimp only [f_loc]
              rw [← hz_eq]
              have h := A.cmap_csymm (i := l₀) (y := z) (ball_subset_closedBall
                (ball_subset_ball (by linarith [A.fixOuterRadius_le p, A.radius_pos l₀]) hz))
              dsimp only [l₀] at h
              simpa only [A.cmap_eq, A.csymm_eq, A.center_fixChart p] using h
            rwa [hcm]
          have hFR_simp :
              pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM l₀ y =
              LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r))
                ((liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                  globalPair O hkM (resolventPowLift O L hL_pos hL_symm hL_nonneg hd ε.2 M₁)
                    l₀ l₀ y (f_loc y)).toLinearMap) := by
            dsimp only [pullbackResolventIntegrand]
            rw [A.γ_fixChart_eq_one hy_fb, A.density_fixChart_eq_one hy_out]
            simp only [one_pow, one_mul, Complex.ofReal_one]
            rw [Finset.sum_eq_single l₀]
            · rw [Set.indicator_of_mem hfx_dom, A.γ_fixChart_eq_one hfx_fb]
              simp only [one_pow, Complex.ofReal_one, one_mul]
              congr 4
              dsimp only [f_loc]; rw [A.cmap_eq, A.csymm_eq, A.center_fixChart p]
            · intro j _ hj
              have hnot_dom : f (A.csymm l₀ y) ∉ A.dom j := fun h ↦
                Set.disjoint_left.mp (A.disjoint_bigDom_fixBall p j hj)
                  ((A.bigDom_eq j).subset (A.dom_subset_bigDom j h))
                  ((A.fixBall_eq p).subset hfx_fb)
              exact Set.indicator_of_notMem hnot_dom _
            · intro h; exact absurd (Finset.mem_univ l₀) h
          rw [hFR_simp, ← traceCLM_apply, ← traceCLM_apply, ← map_sub, ← comp_sub]
          have hlift_le : ‖liftMatCLM O φ l₀ l₀ (A.csymm l₀ y)‖ ≤ M_w := by
            have h := hMw l₀ l₀ y (hsub_in hy) hfx_dom
            rwa [A.γ_fixChart_eq_one hy_fb, A.density_fixChart_eq_one hy_out,
              A.γ_fixChart_eq_one hfx_fb, one_pow, one_mul, one_mul, abs_one, one_mul] at h
          have hker_diff : ‖globalPair O hkM
                (resolventPowLift O L hL_pos hL_symm hL_nonneg hd ε.2 M₁) l₀ l₀ y (f_loc y) -
              ∫ w in ball 0 (A.fixOuterRadius p),
                paramKernel O hd L hL_pos l₀ M₁ n ε.2 (f_loc y) w ∘L
                  (paramKernel O hd L hL_pos l₀ M₁ n ε.2 y w).adjoint‖ ≤ (Crep + Cloc) * ε.1 := by
            let P := globalParametrix O hd L hL_pos M₁ n ε.2
            let R := resolventPowLift O L hL_pos hL_symm hL_nonneg hd ε.2 M₁
            have h1 := hCrep ε.2 hε1 l₀ l₀ y (f_loc y)
            have h2 := hCloc ε.2 hε1 y (f_loc y) hy hfloc_ball
            calc _ = ‖-(globalPair O hkM P l₀ l₀ y (f_loc y) -
                    globalPair O hkM R l₀ l₀ y (f_loc y)) +
                  (globalPair O hkM P l₀ l₀ y (f_loc y) -
                    ∫ w in ball 0 (A.fixOuterRadius p),
                      paramKernel O hd L hL_pos l₀ M₁ n ε.2 (f_loc y) w ∘L
                        (paramKernel O hd L hL_pos l₀ M₁ n ε.2 y w).adjoint)‖ := by
                  congr 1; abel
              _ ≤ ‖globalPair O hkM P l₀ l₀ y (f_loc y) -
                    globalPair O hkM R l₀ l₀ y (f_loc y)‖ +
                  ‖globalPair O hkM P l₀ l₀ y (f_loc y) -
                    ∫ w in ball 0 (A.fixOuterRadius p),
                      paramKernel O hd L hL_pos l₀ M₁ n ε.2 (f_loc y) w ∘L
                        (paramKernel O hd L hL_pos l₀ M₁ n ε.2 y w).adjoint‖ :=
                  (norm_add_le _ _).trans_eq (by rw [norm_neg])
              _ ≤ Crep * ε.1 + Cloc * ε.1 := add_le_add h1 h2
              _ = (Crep + Cloc) * ε.1 := by ring
          calc _ ≤ ‖trF‖ *
                (‖liftMatCLM O φ l₀ l₀ (A.csymm l₀ y)‖ * ((Crep + Cloc) * ε.1)) :=
                (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
                  ((opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_left hker_diff (norm_nonneg _))) (norm_nonneg _))
            _ ≤ ‖trF‖ * (M_w * ((Crep + Cloc) * ε.1)) := by
                have hε0 : 0 ≤ ε.1 := ε.2.le; gcongr
            _ = M_w * (‖trF‖ * (Crep + Cloc)) * ε.1 := by ring
        calc ‖∫ y in ball 0 (A.fixInnerRadius p), _‖
            ≤ (M_w * (‖trF‖ * (Crep + Cloc)) * ε.1) *
                volume.real (ball (0 : CoordinateSpace n) (A.fixInnerRadius p)) :=
              norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hpt_in
          _ = K_in * ε.1 := by dsimp only [K_in]; ring
      · have hpt_out : ∀ y ∈ ball (0 : CoordinateSpace n) (A.radius l₀) \
            ball (0 : CoordinateSpace n) (A.fixInnerRadius p),
            ‖pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM l₀ y‖ ≤
              ((A.m : ℝ) * (M_w * (‖trF‖ * (Crep + Coff)))) * ε.1 := by
          intro y ⟨hy_in, hy_out⟩
          refine norm_pullbackResolventIntegrand_offFixedPt_le O L hL_pos hL_symm hL_nonneg φ hd
            M₁ hkM hMw_nn hCrep_nn hCoff_nn hMw hCrep hCoff ε.2 hε1 l₀ y hy_in fun hmem ↦ ?_
          obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hmem
          by_cases hqp : q = p
          · subst hqp
            rw [A.fixInnerBall_eq] at hq
            obtain ⟨z, hz, hz_eq⟩ := hq
            have hyz : y = z := by
              have h1 := A.cmap_csymm (i := l₀) (y := y)
                (ball_subset_closedBall (ball_subset_ball (by linarith [A.radius_pos l₀]) hy_in))
              have h2 := A.cmap_csymm (i := l₀) (y := z)
                (ball_subset_closedBall (ball_subset_ball (by
                  linarith [A.fixInnerRadius_pos q, A.two_mul_fixInnerRadius_le q,
                    A.fixOuterRadius_le q, A.radius_pos l₀]) hz))
              rw [A.csymm_eq, A.center_fixChart q] at h2
              rw [← h1, ← h2, hz_eq]
            exact hy_out (hyz ▸ hz)
          · have hne : l₀ ≠ A.fixChart q := fun heq ↦ hqp (A.fixChart_injective heq).symm
            exact Set.disjoint_left.mp (A.disjoint_bigDom_fixBall q l₀ hne)
              ((A.bigDom_eq l₀).subset
                (A.dom_subset_bigDom l₀ (by rw [A.dom_eq, A.csymm_eq]; exact ⟨y, hy_in, rfl⟩)))
              ((A.fixBall_eq q).subset (A.fixInnerBall_subset_fixBall q hq))
        have hvol_lt : volume (ball (0 : CoordinateSpace n) (A.radius l₀) \
            ball (0 : CoordinateSpace n) (A.fixInnerRadius p)) < ⊤ :=
          (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
        have hvol_le : volume.real (ball (0 : CoordinateSpace n) (A.radius l₀) \
            ball (0 : CoordinateSpace n) (A.fixInnerRadius p)) ≤
            volume.real (ball (0 : CoordinateSpace n) (A.radius l₀)) :=
          measureReal_mono Set.sdiff_subset measure_ball_lt_top.ne
        calc ‖∫ y in ball 0 (A.radius l₀) \ ball 0 (A.fixInnerRadius p),
              pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM l₀ y‖
            ≤ (((A.m : ℝ) * (M_w * (‖trF‖ * (Crep + Coff)))) * ε.1) *
                volume.real (ball (0 : CoordinateSpace n) (A.radius l₀) \
                  ball (0 : CoordinateSpace n) (A.fixInnerRadius p)) :=
              norm_setIntegral_le_of_norm_le_const hvol_lt hpt_out
          _ ≤ (((A.m : ℝ) * (M_w * (‖trF‖ * (Crep + Coff)))) * ε.1) *
                volume.real (ball (0 : CoordinateSpace n) (A.radius l₀)) :=
              mul_le_mul_of_nonneg_left hvol_le (by have hε0 : 0 ≤ ε.1 := ε.2.le; positivity)
          _ = K_out * ε.1 := by dsimp only [K_out]; ring
    exact squeeze_zero_norm' hbd
      (by simpa only [mul_zero] using hε_tendsto.const_mul (K_in + K_out))
  have hadd := hdiff_lim.add hloc_lim
  simpa only [sub_add_cancel, zero_add] using hadd

/-- **Single-bundle global trace limit**: as `ε → 0⁺`, the operator trace of
`pullbackOp ∘L resolventPowLift ... (M₁ + M₁)` converges to
`∑ p, ((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) / |localLefschetzDet I f p| : ℝ) : ℂ)`. -/
theorem tendsto_operatorTrace_pullbackResolvent (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : ContMDiff I I ∞ f) (hd : 0 < d) [Fintype {x : M // f x = x}] :
    let m₀ := Module.finrank ℝ E + 1
    let M₁ := m₀ + m₀
    let hkN : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
        2 * ((((d + d) * (M₁ + M₁) : ℕ) : ℤ) : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      exact_mod_cast (show Module.finrank ℝ E < 2 * ((d + d) * (M₁ + M₁)) by
        dsimp only [M₁, m₀]; nlinarith)
    let lPos : Filter {ε : ℝ // 0 < ε} := Filter.comap Subtype.val (𝓝[>] 0)
    Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
      (pullbackOp O T φ hT hf.continuous hkN ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd ε.2 (M₁ + M₁)).operatorTrace)
      lPos
      (𝓝 (∑ p : {x : M // f x = x},
        (((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) /
          |localLefschetzDet I f p| : ℝ) : ℂ)))) := by
  classical
  intro m₀ M₁ hkN lPos
  let n : ℕ := Module.finrank ℝ E
  let r : ℕ := Module.finrank ℝ F
  let trF := traceCLM ℂ (EuclideanSpace ℂ (Fin r))
  let hkM : Module.finrank ℝ (CoordinateSpace n) < 2 * ((((d + d) * M₁ : ℕ) : ℤ) : ℝ) :=
    finrank_lt_two_mul_order_mul E hd (by omega)
  have hmPow : n < 2 * d * M₁ := by
    have h1 : 1 ≤ d := hd
    have h2 : 2 * (n + 1) = M₁ := by dsimp only [M₁, m₀]; omega
    nlinarith
  have hε_tendsto : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦ ε.1) lPos (𝓝 0) :=
    (tendsto_comap : Tendsto Subtype.val lPos (𝓝[>] 0)).mono_right nhdsWithin_le_nhds
  have hε_le1 : ∀ᶠ ε : {ε : ℝ // 0 < ε} in lPos, ε.1 ≤ 1 :=
    hε_tendsto.eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨M_w, hMw_nn, hMw⟩ := exists_pullbackResolvent_weight_bound O T φ hT hf
  obtain ⟨Crep, hCrep_nn, hCrep⟩ :=
    exists_norm_evRecover_parametrix_sub_resolvent_le O hd L hL_pos hL_symm hL_nonneg
      M₁ n le_rfl hkM
  obtain ⟨Coff, hCoff_nn, hCoff⟩ :=
    exists_norm_evRecover_globalParametrix_offFixedPt_le O hd L hL_pos hf.continuous hmPow n hkM
  let F_R : {ε : ℝ // 0 < ε} → Fin A.m → CoordinateSpace n → ℂ := fun ε i y ↦
    pullbackResolventIntegrand O L hL_pos hL_symm hL_nonneg φ hd ε.2 M₁ hkM i y
  have htr_eq : ∀ ε : {ε : ℝ // 0 < ε},
      (pullbackOp O T φ hT hf.continuous hkN ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd ε.2 (M₁ + M₁)).operatorTrace =
      ∑ i : Fin A.m, ∫ y in ball 0 (A.radius i), F_R ε i y := by
    intro ε
    have hkm : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
        2 * ((((d + d) * m₀ : ℕ) : ℤ) : ℝ) :=
      finrank_lt_two_mul_order_mul E hd (by omega)
    have h := operatorTrace_pullbackResolvent_eq_integral O L hL_pos hL_symm hL_nonneg
      T φ hT hf.continuous hd ε.2 m₀ m₀ M₁ hkm hkm hkM hkM hkN
    dsimp only [F_R, pullbackResolventIntegrand]
    convert h using 3
    ext y
    congr 2
    ext j
    congr 1
    funext x
    rw [globalPair_eq]
  have hnonfix_lim : ∀ i : Fin A.m, (∀ p : {x : M // f x = x}, i ≠ A.fixChart p) →
      Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦ ∫ y in ball 0 (A.radius i), F_R ε i y) lPos (𝓝 0) := by
    intro i hi
    let K_off : ℝ := ((A.m : ℝ) * (M_w * (‖trF‖ * (Crep + Coff)))) *
      volume.real (ball (0 : CoordinateSpace n) (A.radius i))
    have hbd : ∀ᶠ ε : {ε : ℝ // 0 < ε} in lPos,
        ‖∫ y in ball 0 (A.radius i), F_R ε i y‖ ≤ K_off * ε.1 := by
      filter_upwards [hε_le1] with ε hε1
      have hpt : ∀ y ∈ ball (0 : CoordinateSpace n) (A.radius i),
          ‖F_R ε i y‖ ≤ ((A.m : ℝ) * (M_w * (‖trF‖ * (Crep + Coff)))) * ε.1 := by
        intro y hy
        refine norm_pullbackResolventIntegrand_offFixedPt_le O L hL_pos hL_symm hL_nonneg φ hd
          M₁ hkM hMw_nn hCrep_nn hCoff_nn hMw hCrep hCoff ε.2 hε1 i y hy fun hmem ↦ ?_
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmem
        have hdisj := A.disjoint_bigDom_fixBall p i (hi p)
        exact Set.disjoint_left.mp hdisj
          ((A.bigDom_eq i).subset
            (A.dom_subset_bigDom i (by rw [A.dom_eq, A.csymm_eq]; exact ⟨y, hy, rfl⟩)))
          ((A.fixBall_eq p).subset (A.fixInnerBall_subset_fixBall p hp))
      calc ‖∫ y in ball 0 (A.radius i), F_R ε i y‖
          ≤ (((A.m : ℝ) * (M_w * (‖trF‖ * (Crep + Coff)))) * ε.1) *
              volume.real (ball (0 : CoordinateSpace n) (A.radius i)) :=
            norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hpt
        _ = K_off * ε.1 := by dsimp only [K_off]; ring
    exact squeeze_zero_norm' hbd (by simpa only [mul_zero] using hε_tendsto.const_mul K_off)
  have hfix_lim : ∀ p : {x : M // f x = x},
      Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦ ∫ y in ball 0 (A.radius (A.fixChart p)),
          F_R ε (A.fixChart p) y) lPos
        (𝓝 (((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) /
          |localLefschetzDet I f p| : ℝ) : ℂ))) := fun p ↦
    tendsto_pullbackResolventIntegrand_fixChart O L hL_pos hL_symm hL_nonneg T φ hT hf hd M₁ hkM
      hmPow hMw_nn hCrep_nn hCoff_nn hMw hCrep hCoff p
  let fixImg : Finset (Fin A.m) := Finset.univ.image A.fixChart
  have hsplit_sum : ∀ ε : {ε : ℝ // 0 < ε},
      (pullbackOp O T φ hT hf.continuous hkN ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd ε.2 (M₁ + M₁)).operatorTrace =
      (∑ p : {x : M // f x = x},
          ∫ y in ball 0 (A.radius (A.fixChart p)), F_R ε (A.fixChart p) y) +
        ∑ i ∈ Finset.univ \ fixImg, ∫ y in ball 0 (A.radius i), F_R ε i y := by
    intro ε
    rw [htr_eq ε, ← Finset.sum_sdiff (Finset.subset_univ fixImg), add_comm,
      Finset.sum_image fun p _ q _ hpq ↦ A.fixChart_injective hpq]
  have hfix_sum := tendsto_finsetSum Finset.univ fun p _ ↦ hfix_lim p
  have hnonfix_sum : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
      ∑ i ∈ Finset.univ \ fixImg, ∫ y in ball 0 (A.radius i), F_R ε i y) lPos (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ \ fixImg) fun i hi ↦
        hnonfix_lim i fun p hp ↦ (Finset.mem_sdiff.mp hi).2
          (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp.symm⟩)
  simpa only [add_zero] using (hfix_sum.add hnonfix_sum).congr fun ε ↦ (hsplit_sum ε).symm

end WithAtlasAndFrame

/-! ### Part 4: Complete Proof of the Elliptic Atiyah–Bott Fixed-Point Formula -/

/-- **Atiyah–Bott Lefschetz fixed-point theorem for elliptic differential operators**: complete
proof under standard Lean axioms combining the degenerate base cases (`EllipticCases`) with the
small-`ε` resolvent
supertrace limit (`EllipticTrace` + `tendsto_operatorTrace_pullbackResolvent`). -/
theorem atiyahBott_elliptic_lefschetz_fixedPoint_proof
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (hD : IsEllipticDifferentialOperator D) (f : M → M) (hf : ContMDiff I I ∞ f)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1)
    [Fintype {x // f x = x}]
    (Tpos : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (Tneg : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (hcomm : Tneg.comp D.1 = D.1.comp Tpos)
    (φV : ∀ x, V (f x) →ₗ[ℝ] V x) (φW : ∀ x, W (f x) →ₗ[ℝ] W x)
    (hTpos : ∀ s x, Tpos s x = φV x (s (f x))) (hTneg : ∀ t x, Tneg t x = φW x (t (f x))) :
    FiniteDimensional ℝ (LinearMap.ker D.1) ∧
      FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) ∧
      LinearMap.trace ℝ (LinearMap.ker D.1) (Tpos.restrict (mapsTo_ker_of_comm hcomm)) -
        LinearMap.trace ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1)
          (Submodule.mapQ (LinearMap.range D.1) (LinearMap.range D.1) Tneg
            (mapsTo_range_of_comm hcomm)) =
        ∑ x : {x // f x = x},
          (LinearMap.trace ℝ (V x.1) (fixedFiberEndo f φV x) -
            LinearMap.trace ℝ (W x.1) (fixedFiberEndo f φW x)) /
            |localLefschetzDet I f x| := by
  by_cases hM : IsEmpty M
  · exact atiyahBott_elliptic_of_isEmpty I D f Tpos Tneg hcomm φV φW
  · rw [not_isEmpty_iff] at hM
    by_cases hdim : Module.finrank ℝ E = 0
    · exact atiyahBott_elliptic_of_finrank_zero I hdim D f Tpos Tneg hcomm φV φW hTpos hTneg
    · have hdim_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hdim
      by_cases hd0 : d = 0
      · subst hd0
        exact atiyahBott_elliptic_of_order_zero I D hD hdim_pos f Tpos Tneg hcomm φV φW hTpos hTneg
      · have hd : 0 < d := Nat.pos_of_ne_zero hd0
        by_cases hrF : Module.finrank ℝ F = 0
        · exact atiyahBott_elliptic_of_fiber_zero I D hD hdim_pos hrF f Tpos Tneg hcomm φV φW
        · let U : M → Set M := fun x ↦
            (trivializationAt F V x).baseSet ∩ (trivializationAt G W x).baseSet
          have hU_open : ∀ x, IsOpen (U x) := fun x ↦
            (trivializationAt F V x).open_baseSet.inter (trivializationAt G W x).open_baseSet
          have hU_mem : ∀ x, x ∈ U x := fun x ↦
            ⟨FiberBundle.mem_baseSet_trivializationAt' x,
              FiberBundle.mem_baseSet_trivializationAt' x⟩
          obtain ⟨A⟩ := exists_fixedPtAtlas I f hf hnd U hU_open hU_mem
          obtain ⟨OV⟩ := exists_orthoFrame (F := F) (V := V) A fun i ↦ by
            rw [A.closedBigDom_eq]
            exact (A.closedBigDom_subset_U i).trans Set.inter_subset_left
          obtain ⟨OW⟩ := exists_orthoFrame (F := G) (V := W) A fun i ↦ by
            rw [A.closedBigDom_eq]
            exact (A.closedBigDom_subset_U i).trans Set.inter_subset_right
          have hker_fd : FiniteDimensional ℝ (LinearMap.ker D.1) :=
            finiteDimensional_ker_elliptic OV OW D hD hd
          have hcoker_fd : FiniteDimensional ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1) :=
            finiteDimensional_coker_elliptic OV OW D hD hd
          refine ⟨hker_fd, hcoker_fd, ?_⟩
          let lPos : Filter {ε : ℝ // 0 < ε} := Filter.comap Subtype.val (𝓝[>] 0)
          have hlPos_neBot : lPos.NeBot := Filter.comap_neBot fun t ht ↦ by
            obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
            refine ⟨⟨δ / 2, by linarith⟩, hsub ⟨?_, Set.mem_Ioi.mpr (by linarith)⟩⟩
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
            linarith
          have hlimV := tendsto_operatorTrace_pullbackResolvent OV (laplacianV OV OW D)
            (laplacianV_pos OV OW D hD) (atlasIntegral_laplacianV_symm OV OW D)
            (laplacianV_nonneg OV OW D) Tpos φV hTpos hf hd
          have hlimW := tendsto_operatorTrace_pullbackResolvent OW (laplacianW OV OW D)
            (laplacianW_pos OV OW D hD) (atlasIntegral_laplacianW_symm OV OW D)
            (laplacianW_nonneg OV OW D) Tneg φW hTneg hf hd
          have hlim_sub := hlimV.sub hlimW
          have hconst : ∀ ε : {ε : ℝ // 0 < ε},
              (pullbackOp OV Tpos φV hTpos hf.continuous
                  (finrank_lt_two_mul_order_mul E hd (by omega)) ∘L
                resolventPowLift OV (laplacianV OV OW D)
                  (laplacianV_pos OV OW D hD) (atlasIntegral_laplacianV_symm OV OW D)
                  (laplacianV_nonneg OV OW D) hd ε.2
                  ((Module.finrank ℝ E + 1 + (Module.finrank ℝ E + 1)) +
                    (Module.finrank ℝ E + 1 + (Module.finrank ℝ E + 1)))).operatorTrace -
              (pullbackOp OW Tneg φW hTneg hf.continuous
                  (finrank_lt_two_mul_order_mul E hd (by omega)) ∘L
                resolventPowLift OW (laplacianW OV OW D)
                  (laplacianW_pos OV OW D hD) (atlasIntegral_laplacianW_symm OV OW D)
                  (laplacianW_nonneg OV OW D) hd ε.2
                  ((Module.finrank ℝ E + 1 + (Module.finrank ℝ E + 1)) +
                    (Module.finrank ℝ E + 1 + (Module.finrank ℝ E + 1)))).operatorTrace =
              ((LinearMap.trace ℝ (LinearMap.ker D.1) (Tpos.restrict (mapsTo_ker_of_comm hcomm)) -
                LinearMap.trace ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1)
                  (Submodule.mapQ (LinearMap.range D.1) (LinearMap.range D.1) Tneg
                    (mapsTo_range_of_comm hcomm)) : ℝ) : ℂ) := fun ε ↦
            supertrace_resolventPow_eq_lefschetz OV OW D hD hd ε.2 Tpos Tneg hcomm φV φW
              hTpos hTneg hf.continuous
              (Module.finrank ℝ E + 1) (Module.finrank ℝ E + 1)
              (Module.finrank ℝ E + 1 + (Module.finrank ℝ E + 1))
              (finrank_lt_two_mul_order_mul E hd (by omega))
              (finrank_lt_two_mul_order_mul E hd (by omega))
              (finrank_lt_two_mul_order_mul E hd (by omega))
              (finrank_lt_two_mul_order_mul E hd (by omega))
          have hlim_const : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
              (pullbackOp OV Tpos φV hTpos hf.continuous
                  (finrank_lt_two_mul_order_mul E hd (by omega)) ∘L
                resolventPowLift OV (laplacianV OV OW D)
                  (laplacianV_pos OV OW D hD) (atlasIntegral_laplacianV_symm OV OW D)
                  (laplacianV_nonneg OV OW D) hd ε.2
                  ((Module.finrank ℝ E + 1 + (Module.finrank ℝ E + 1)) +
                    (Module.finrank ℝ E + 1 + (Module.finrank ℝ E + 1)))).operatorTrace -
              (pullbackOp OW Tneg φW hTneg hf.continuous
                  (finrank_lt_two_mul_order_mul E hd (by omega)) ∘L
                resolventPowLift OW (laplacianW OV OW D)
                  (laplacianW_pos OV OW D hD) (atlasIntegral_laplacianW_symm OV OW D)
                  (laplacianW_nonneg OV OW D) hd ε.2
                  ((Module.finrank ℝ E + 1 + (Module.finrank ℝ E + 1)) +
                    (Module.finrank ℝ E + 1 + (Module.finrank ℝ E + 1)))).operatorTrace)
              lPos
              (𝓝 ((LinearMap.trace ℝ (LinearMap.ker D.1)
                    (Tpos.restrict (mapsTo_ker_of_comm hcomm)) -
                  LinearMap.trace ℝ (Cₛ^∞⟮I; G, W⟯ ⧸ LinearMap.range D.1)
                    (Submodule.mapQ (LinearMap.range D.1) (LinearMap.range D.1) Tneg
                      (mapsTo_range_of_comm hcomm)) : ℝ) : ℂ)) :=
            tendsto_const_nhds.congr fun ε ↦ (hconst ε).symm
          have hEqC := tendsto_nhds_unique hlim_const hlim_sub
          apply Complex.ofReal_injective
          rw [hEqC, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Complex.ofReal_sub, sub_div]

end ResolventLimit

end

end

end TauCeti
