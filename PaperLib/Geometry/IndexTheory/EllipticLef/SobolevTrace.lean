module

public import PaperLib.Geometry.IndexTheory.EllipticLef.SobolevEval
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

/-!
# Geometric Pullback Operator, Finite-Rank Trace, and Integral Trace Formula

This file constructs the bounded geometric pullback operator `pullbackOp` on `GlobalSobolev`,
proves the finite-dimensional orthogonal projection trace identity, and establishes the exact
chartwise integral trace formula via Riesz vectors, Parseval, and Fubini (`integral_tsum`).
-/

noncomputable section

open scoped Manifold ContDiff InnerProductSpace FourierTransform SchwartzMap BesselPotentialSpace
  ENNReal
open Bundle MeasureTheory Metric Set Filter Topology ContinuousLinearMap ZeroAtInfty
open PaperLib

namespace TauCeti

open PaperLib.Geometry.IndexTheory

public section

section PullbackAndTrace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Complexified continuous linear operator on `EuclideanSpace ℂ (Fin r)` associated to the real
frame lift matrix `O.liftMat φ i j x`. -/
def liftMatCLM (O : OrthoFrame A F V) (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x)
    (i j : Fin A.m) (x : M) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun a ↦
        ∑ b : Fin (Module.finrank ℝ F), ((O.liftMat φ i j x a b : ℝ) : ℂ) * v.ofLp b
      map_add' := fun v₁ v₂ ↦ by
        refine PiLp.ext fun a ↦ ?_
        simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        refine PiLp.ext fun a ↦ ?_
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring }

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
@[simp]
theorem liftMatCLM_apply_ofLp (O : OrthoFrame A F V) (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x)
    (i j : Fin A.m) (x : M) (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
    (a : Fin (Module.finrank ℝ F)) :
    (liftMatCLM O φ i j x v).ofLp a =
      ∑ b : Fin (Module.finrank ℝ F), ((O.liftMat φ i j x a b : ℝ) : ℂ) * v.ofLp b := by
  dsimp only [liftMatCLM]
  rfl

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem trace_liftMatCLM_fixChart (O : OrthoFrame A F V) (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x)
    (p : {x : M // f x = x}) (ψ : V p.1 →ₗ[ℝ] V p.1)
    (hψ : ∀ v : V p.1, ψ v = φ p.1 (p.2.symm ▸ v)) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
        (liftMatCLM O φ (A.fixChart p) (A.fixChart p) p.1).toLinearMap =
      ((LinearMap.trace ℝ (V p.1) ψ : ℝ) : ℂ) := by
  let e := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ F)) ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace,
    ← O.trace_liftMat_fixChart φ p ψ hψ, Matrix.trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply]
  dsimp only [e]
  rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    liftMatCLM_apply_ofLp]
  simp [EuclideanSpace.single]

theorem continuousAt_liftMatCLM (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {i j : Fin A.m} {x₀ : M}
    (hxi : x₀ ∈ A.bigDom i) (hfxj : f x₀ ∈ A.bigDom j) :
    ContinuousAt (fun x ↦ liftMatCLM O φ i j x) x₀ := by
  let r := Module.finrank ℝ F
  let M_of : (Fin r → Fin r → ℝ) →L[ℝ]
      (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun m ↦ LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ WithLp.toLp 2 fun a ↦ ∑ b : Fin r, (m a b : ℂ) * v.ofLp b
            map_add' := fun v₁ v₂ ↦ PiLp.ext fun a ↦ by
              simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c v ↦ PiLp.ext fun a ↦ by
              simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ ↦ by ring }
        map_add' := fun m₁ m₂ ↦ ContinuousLinearMap.ext fun v ↦ PiLp.ext fun a ↦ by
          simp only [add_apply, WithLp.ofLp_add, Pi.add_apply, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c m ↦ ContinuousLinearMap.ext fun v ↦ PiLp.ext fun a ↦ by
          simp only [smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            Complex.real_smul, Finset.mul_sum, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
            Complex.ofReal_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by ring }
  have hcomp : (fun x ↦ liftMatCLM O φ i j x) = fun x ↦ M_of (fun a b ↦ O.liftMat φ i j x a b) := by
    funext x
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun a ↦ ?_
    rw [liftMatCLM_apply_ofLp]
    rfl
  rw [hcomp]
  refine M_of.continuous.continuousAt.comp ?_
  rw [continuousAt_pi]
  intro a
  rw [continuousAt_pi]
  intro b
  exact (O.contMDiffAt_liftMat T φ hT hf hxi hfxj a b).continuousAt

/-- Pointwise weighted chart formula for the pullback `T` acting on `GlobalSobolev O k`. -/
def pullbackChartFn (O : OrthoFrame A F V) (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (u : GlobalSobolev O k) (y : CoordinateSpace (Module.finrank ℝ E)) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  (ball 0 (A.radius i)).indicator (fun y ↦
    ((A.chartWeight i y : ℝ) : ℂ) •
      ∑ j : Fin A.m,
        (A.dom j).indicator (fun x ↦
          (((A.γ j x) ^ 2 : ℝ) : ℂ) •
            liftMatCLM O φ i j (A.csymm i y) (evRecover O hk j (A.cmap j x) u))
          (f (A.csymm i y))) y

theorem pullbackChartFn_eq_zero_of_notMem_ball (O : OrthoFrame A F V)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (u : GlobalSobolev O k) {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∉ ball 0 (A.radius i)) :
    pullbackChartFn O φ hk i u y = 0 := by
  dsimp only [pullbackChartFn]
  exact Set.indicator_of_notMem hy _

private theorem continuous_pullbackChartFn (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (u : GlobalSobolev O k) :
    Continuous (pullbackChartFn O φ hk i u) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  by_cases hy₀ : y₀ ∈ ball 0 (A.radius i)
  · have hy₀_big : y₀ ∈ ball 0 (2 * A.radius i) :=
      ball_subset_ball (by linarith [A.radius_pos i]) hy₀
    have hcs_cont : ContinuousAt (A.csymm i) y₀ := by
      rw [A.csymm_eq]
      exact (contMDiffAt_centeredChartSymm I isOpen_ball
        (fun _ hz ↦ A.target_subset_ball i hz) hy₀_big).continuousAt
    have hfcs_cont : ContinuousAt (fun y ↦ f (A.csymm i y)) y₀ :=
      (hf.continuousAt (x := A.csymm i y₀)).comp hcs_cont
    have hxi : A.csymm i y₀ ∈ A.bigDom i :=
      A.dom_subset_bigDom i (by rw [A.dom_eq, ← A.csymm_eq]; exact ⟨y₀, hy₀, rfl⟩)
    have hterm : ∀ j : Fin A.m, ContinuousAt
        (fun y ↦ (A.dom j).indicator (fun x ↦
          (((A.γ j x) ^ 2 : ℝ) : ℂ) •
            liftMatCLM O φ i j (A.csymm i y) (evRecover O hk j (A.cmap j x) u))
          (f (A.csymm i y))) y₀ := by
      intro j
      by_cases hfxj : f (A.csymm i y₀) ∈ tsupport (A.γ j)
      · have hdom : f (A.csymm i y₀) ∈ A.dom j := by
          rw [A.dom_eq]; exact A.tsupport_γ_subset j hfxj
        have hopen_nbhd : ∀ᶠ y in 𝓝 y₀, f (A.csymm i y) ∈ A.dom j :=
          hfcs_cont.preimage_mem_nhds ((A.isOpen_dom j).mem_nhds hdom)
        have hcm_cont : ContinuousAt (fun y ↦ A.cmap j (f (A.csymm i y))) y₀ := by
          have h1 : ContinuousAt (A.cmap j) (f (A.csymm i y₀)) := by
            rw [A.cmap_eq]
            exact (contMDiffAt_centeredChart I (A.dom_subset_source j hdom)).continuousAt
          exact ContinuousAt.comp (g := A.cmap j) (f := fun y ↦ f (A.csymm i y)) h1 hfcs_cont
        have hcont_in : ContinuousAt
            (fun y ↦ (((A.γ j (f (A.csymm i y))) ^ 2 : ℝ) : ℂ) •
              liftMatCLM O φ i j (A.csymm i y)
                (evRecover O hk j (A.cmap j (f (A.csymm i y))) u)) y₀ := by
          refine ((Complex.continuous_ofReal.continuousAt.comp
              (((A.γ j).2.continuous.continuousAt.comp hfcs_cont).pow 2))).smul ?_
          exact ((continuousAt_liftMatCLM O T φ hT hf hxi (A.dom_subset_bigDom j hdom)).comp
            hcs_cont).clm_apply ((continuous_evRecover O hk j u).continuousAt.comp hcm_cont)
        exact hcont_in.congr (by
          filter_upwards [hopen_nbhd] with y hy
          rw [Set.indicator_of_mem hy])
      · have hγ0 : ∀ᶠ z in 𝓝 (f (A.csymm i y₀)), A.γ j z = 0 :=
          notMem_tsupport_iff_eventuallyEq.mp hfxj
        have hev0 : (fun y ↦ (A.dom j).indicator (fun x ↦
            (((A.γ j x) ^ 2 : ℝ) : ℂ) •
              liftMatCLM O φ i j (A.csymm i y) (evRecover O hk j (A.cmap j x) u))
            (f (A.csymm i y))) =ᶠ[𝓝 y₀] 0 := by
          filter_upwards [hfcs_cont.preimage_mem_nhds hγ0] with y hy
          have hy' : A.γ j (f (A.csymm i y)) = 0 := hy
          by_cases hdom : f (A.csymm i y) ∈ A.dom j
          · rw [Set.indicator_of_mem hdom]; simp [hy']
          · exact Set.indicator_of_notMem hdom _
        exact continuousAt_const.congr hev0.symm
    have hball_nbhd : ∀ᶠ y in 𝓝 y₀, y ∈ ball 0 (A.radius i) := isOpen_ball.mem_nhds hy₀
    have hcont_in : ContinuousAt (fun y ↦ ((A.chartWeight i y : ℝ) : ℂ) •
        ∑ j : Fin A.m, (A.dom j).indicator (fun x ↦
          (((A.γ j x) ^ 2 : ℝ) : ℂ) •
            liftMatCLM O φ i j (A.csymm i y) (evRecover O hk j (A.cmap j x) u))
          (f (A.csymm i y))) y₀ :=
      (Complex.continuous_ofReal.continuousAt.comp
        (A.contDiff_chartWeight i).continuous.continuousAt).smul
        (tendsto_finsetSum _ fun j _ ↦ hterm j)
    exact hcont_in.congr (by
      filter_upwards [hball_nbhd] with y hy
      dsimp only [pullbackChartFn]
      rw [Set.indicator_of_mem hy])
  · have hnot_tsupp : y₀ ∉ tsupport (A.chartWeight i) :=
      fun h ↦ hy₀ (A.tsupport_chartWeight_subset i h)
    have hw0 : ∀ᶠ y in 𝓝 y₀, A.chartWeight i y = 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot_tsupp
    have hev0 : pullbackChartFn O φ hk i u =ᶠ[𝓝 y₀] 0 := by
      filter_upwards [hw0] with y hy
      dsimp only [pullbackChartFn]
      by_cases hb : y ∈ ball 0 (A.radius i)
      · rw [Set.indicator_of_mem hb]; simp [hy]
      · exact Set.indicator_of_notMem hb _
    exact continuousAt_const.congr hev0.symm

private theorem exists_norm_pullbackChartFn_le (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i : Fin A.m) (u : GlobalSobolev O k)
      (y : CoordinateSpace (Module.finrank ℝ E)),
        ‖pullbackChartFn O φ hk i u y‖ ≤ B * ‖u‖ := by
  obtain ⟨Cr, hCr0, hCr⟩ := exists_norm_evRecover_le O hk
  have hterm_bd : ∀ i j : Fin A.m, ∃ Cij : ℝ, 0 ≤ Cij ∧
      ∀ y ∈ ball 0 (A.radius i), f (A.csymm i y) ∈ A.dom j →
        |A.chartWeight i y| * ((A.γ j (f (A.csymm i y))) ^ 2 *
          ‖liftMatCLM O φ i j (A.csymm i y)‖) ≤ Cij := by
    intro i j
    let g : CoordinateSpace (Module.finrank ℝ E) → ℝ :=
      (ball 0 (A.radius i) ∩ (fun y ↦ f (A.csymm i y)) ⁻¹' A.dom j).indicator
        (fun y ↦ |A.chartWeight i y| * ((A.γ j (f (A.csymm i y))) ^ 2 *
          ‖liftMatCLM O φ i j (A.csymm i y)‖))
    have hg_cont : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro y₀
      by_cases hy₀ : y₀ ∈ ball 0 (A.radius i)
      · have hy₀_big : y₀ ∈ ball 0 (2 * A.radius i) :=
          ball_subset_ball (by linarith [A.radius_pos i]) hy₀
        have hcs_cont : ContinuousAt (A.csymm i) y₀ := by
          rw [A.csymm_eq]
          exact (contMDiffAt_centeredChartSymm I isOpen_ball
            (fun _ hz ↦ A.target_subset_ball i hz) hy₀_big).continuousAt
        have hfcs_cont : ContinuousAt (fun y ↦ f (A.csymm i y)) y₀ :=
          (hf.continuousAt (x := A.csymm i y₀)).comp hcs_cont
        have hxi : A.csymm i y₀ ∈ A.bigDom i :=
          A.dom_subset_bigDom i (by rw [A.dom_eq, ← A.csymm_eq]; exact ⟨y₀, hy₀, rfl⟩)
        by_cases hfxj : f (A.csymm i y₀) ∈ tsupport (A.γ j)
        · have hdom : f (A.csymm i y₀) ∈ A.dom j := by
            rw [A.dom_eq]; exact A.tsupport_γ_subset j hfxj
          have hnbhd : ∀ᶠ y in 𝓝 y₀,
              y ∈ ball 0 (A.radius i) ∩ (fun z ↦ f (A.csymm i z)) ⁻¹' A.dom j :=
            Filter.inter_mem (isOpen_ball.mem_nhds hy₀)
              (hfcs_cont.preimage_mem_nhds ((A.isOpen_dom j).mem_nhds hdom))
          have hci : ContinuousAt (fun y ↦ |A.chartWeight i y| *
              ((A.γ j (f (A.csymm i y))) ^ 2 * ‖liftMatCLM O φ i j (A.csymm i y)‖)) y₀ :=
            ((A.contDiff_chartWeight i).continuous.continuousAt.abs).mul
              ((((A.γ j).2.continuous.continuousAt.comp hfcs_cont).pow 2).mul
                (((continuousAt_liftMatCLM O T φ hT hf hxi (A.dom_subset_bigDom j hdom)).comp
                  hcs_cont).norm))
          exact hci.congr (by
            filter_upwards [hnbhd] with y hy
            dsimp only [g]
            rw [Set.indicator_of_mem hy])
        · have hγ0 : ∀ᶠ z in 𝓝 (f (A.csymm i y₀)), A.γ j z = 0 :=
            notMem_tsupport_iff_eventuallyEq.mp hfxj
          have hev0 : g =ᶠ[𝓝 y₀] 0 := by
            filter_upwards [hfcs_cont.preimage_mem_nhds hγ0] with y hy
            have hy' : A.γ j (f (A.csymm i y)) = 0 := hy
            dsimp only [g]
            by_cases hm : y ∈ ball 0 (A.radius i) ∩ (fun z ↦ f (A.csymm i z)) ⁻¹' A.dom j
            · rw [Set.indicator_of_mem hm]; simp [hy']
            · exact Set.indicator_of_notMem hm _
          exact continuousAt_const.congr hev0.symm
      · have hnot : y₀ ∉ tsupport (A.chartWeight i) :=
          fun h ↦ hy₀ (A.tsupport_chartWeight_subset i h)
        have hw0 : ∀ᶠ y in 𝓝 y₀, A.chartWeight i y = 0 :=
          notMem_tsupport_iff_eventuallyEq.mp hnot
        have hev0 : g =ᶠ[𝓝 y₀] 0 := by
          filter_upwards [hw0] with y hy
          dsimp only [g]
          by_cases hm : y ∈ ball 0 (A.radius i) ∩ (fun z ↦ f (A.csymm i z)) ⁻¹' A.dom j
          · rw [Set.indicator_of_mem hm]; simp [hy]
          · exact Set.indicator_of_notMem hm _
        exact continuousAt_const.congr hev0.symm
    obtain ⟨Cij, hCij⟩ := (isCompact_closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
      (A.radius i)).exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨max Cij 0, le_max_right _ _, fun y hy hdom ↦ ?_⟩
    have hm : y ∈ ball 0 (A.radius i) ∩ (fun z ↦ f (A.csymm i z)) ⁻¹' A.dom j := ⟨hy, hdom⟩
    have hg_eq : g y = |A.chartWeight i y| * ((A.γ j (f (A.csymm i y))) ^ 2 *
        ‖liftMatCLM O φ i j (A.csymm i y)‖) := Set.indicator_of_mem hm _
    have hg_nonneg : 0 ≤ g y := by rw [hg_eq]; positivity
    have h1 := hCij y (ball_subset_closedBall hy)
    rw [Real.norm_of_nonneg hg_nonneg, hg_eq] at h1
    exact h1.trans (le_max_left _ _)
  choose Cij hCij0 hCij using hterm_bd
  let B : ℝ := (∑ i : Fin A.m, ∑ j : Fin A.m, Cij i j) * Cr
  refine ⟨B, mul_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCij0 i j) hCr0,
    fun i u y ↦ ?_⟩
  dsimp only [pullbackChartFn]
  by_cases hy : y ∈ ball 0 (A.radius i)
  · rw [Set.indicator_of_mem hy, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |A.chartWeight i y| *
          ‖∑ j : Fin A.m, (A.dom j).indicator (fun x ↦
              (((A.γ j x) ^ 2 : ℝ) : ℂ) •
                liftMatCLM O φ i j (A.csymm i y) (evRecover O hk j (A.cmap j x) u))
            (f (A.csymm i y))‖
        ≤ |A.chartWeight i y| *
            ∑ j : Fin A.m, ‖(A.dom j).indicator (fun x ↦
              (((A.γ j x) ^ 2 : ℝ) : ℂ) •
                liftMatCLM O φ i j (A.csymm i y) (evRecover O hk j (A.cmap j x) u))
              (f (A.csymm i y))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
      _ = ∑ j : Fin A.m, |A.chartWeight i y| *
            ‖(A.dom j).indicator (fun x ↦
              (((A.γ j x) ^ 2 : ℝ) : ℂ) •
                liftMatCLM O φ i j (A.csymm i y) (evRecover O hk j (A.cmap j x) u))
              (f (A.csymm i y))‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin A.m, Cij i j * (Cr * ‖u‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hdom : f (A.csymm i y) ∈ A.dom j
          · rw [Set.indicator_of_mem hdom, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (sq_nonneg _)]
            have h1 : ‖liftMatCLM O φ i j (A.csymm i y)
                (evRecover O hk j (A.cmap j (f (A.csymm i y))) u)‖ ≤
                ‖liftMatCLM O φ i j (A.csymm i y)‖ * (Cr * ‖u‖) := by
              calc _ ≤ ‖liftMatCLM O φ i j (A.csymm i y)‖ *
                      ‖evRecover O hk j (A.cmap j (f (A.csymm i y))) u‖ := le_opNorm _ _
                _ ≤ ‖liftMatCLM O φ i j (A.csymm i y)‖ * (Cr * ‖u‖) :=
                    mul_le_mul_of_nonneg_left
                      ((le_opNorm _ u).trans (mul_le_mul_of_nonneg_right (hCr j _) (norm_nonneg u)))
                      (norm_nonneg _)
            have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (A.γ j (f (A.csymm i y))))
            have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (A.chartWeight i y))
            have h4 : |A.chartWeight i y| *
                ((A.γ j (f (A.csymm i y))) ^ 2 *
                  (‖liftMatCLM O φ i j (A.csymm i y)‖ * (Cr * ‖u‖))) =
                (|A.chartWeight i y| * ((A.γ j (f (A.csymm i y))) ^ 2 *
                  ‖liftMatCLM O φ i j (A.csymm i y)‖)) * (Cr * ‖u‖) := by ring
            rw [h4] at h3
            exact h3.trans (mul_le_mul_of_nonneg_right (hCij i j y hy hdom)
              (mul_nonneg hCr0 (norm_nonneg u)))
          · rw [Set.indicator_of_notMem hdom, norm_zero, mul_zero]
            exact mul_nonneg (hCij0 i j) (mul_nonneg hCr0 (norm_nonneg u))
      _ = (∑ j : Fin A.m, Cij i j) * (Cr * ‖u‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i' : Fin A.m, ∑ j : Fin A.m, Cij i' j) * (Cr * ‖u‖) :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ hCij0 i' j)
              (Finset.mem_univ i)) (mul_nonneg hCr0 (norm_nonneg u))
      _ = B * ‖u‖ := by dsimp only [B]; ring
  · rw [Set.indicator_of_notMem hy, norm_zero]
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j _ ↦ hCij0 i' j) hCr0) (norm_nonneg u)

private theorem pullbackChartFn_chartEmbedGlobal (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x))) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯))
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    pullbackChartFn O φ hk i (chartEmbedGlobal O k s) y =
      chartEmbed O (ComplexPair.map T s) i y := by
  dsimp only [pullbackChartFn]
  by_cases hy : y ∈ ball 0 (A.radius i)
  · rw [Set.indicator_of_mem hy]
    refine PiLp.ext fun a ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      chartEmbed_apply_ofLp, ComplexPair.map_re, ComplexPair.map_im]
    have hterm : ∀ j : Fin A.m,
        ((A.dom j).indicator (fun x ↦
          (((A.γ j x) ^ 2 : ℝ) : ℂ) •
            liftMatCLM O φ i j (A.csymm i y)
              (evRecover O hk j (A.cmap j x) (chartEmbedGlobal O k s)))
          (f (A.csymm i y))).ofLp a =
        (((A.γ j (f (A.csymm i y))) ^ 2 : ℝ) : ℂ) *
          ((O.frameCoord i (A.csymm i y) a (T s.re (A.csymm i y)) : ℂ) +
            Complex.I * (O.frameCoord i (A.csymm i y) a (T s.im (A.csymm i y)) : ℂ)) := by
      intro j
      by_cases hdom : f (A.csymm i y) ∈ A.dom j
      · rw [Set.indicator_of_mem hdom]
        by_cases hγ : A.γ j (f (A.csymm i y)) = 0
        · simp [hγ]
        · have hη1 : A.η j (f (A.csymm i y)) = 1 :=
            (A.η_eq_one_nhds j).self_of_nhdsSet _ (subset_tsupport _ hγ)
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, liftMatCLM_apply_ofLp]
          congr 1
          have hcoord : ∀ b : Fin (Module.finrank ℝ F),
              (evRecover O hk j (A.cmap j (f (A.csymm i y))) (chartEmbedGlobal O k s)).ofLp b =
                (O.frameCoord j (f (A.csymm i y)) b (s.re (f (A.csymm i y))) : ℂ) +
                  Complex.I *
                    (O.frameCoord j (f (A.csymm i y)) b (s.im (f (A.csymm i y))) : ℂ) := by
            intro b
            rw [evRecover_chartEmbedGlobal, chartPullSchwartz_apply_ofLp,
              chartPullSection_apply, chartPullSection_apply]
            have hball : A.cmap j (f (A.csymm i y)) ∈ ball 0 (A.radius j) :=
              A.cmap_mem_ball_of_mem_dom hdom
            rw [Set.indicator_of_mem hball, Set.indicator_of_mem hball,
              A.csymm_cmap (A.bigDom_subset_closedBigDom j (A.dom_subset_bigDom j hdom)),
              hη1, one_mul, one_mul]
          simp_rw [hcoord, mul_add, Finset.sum_add_distrib]
          have hre_sum : ∀ u : Cₛ^∞⟮I; F, V⟯,
              ∑ b : Fin (Module.finrank ℝ F),
                ((O.liftMat φ i j (A.csymm i y) a b : ℝ) : ℂ) *
                  (O.frameCoord j (f (A.csymm i y)) b (u (f (A.csymm i y))) : ℂ) =
                (O.frameCoord i (A.csymm i y) a (T u (A.csymm i y)) : ℂ) := by
            intro u
            conv_rhs =>
              rw [hT u (A.csymm i y),
                ← O.sum_frameCoord_smul_frame (A.dom_subset_bigDom j hdom) (u (f (A.csymm i y))),
                map_sum, map_sum, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [map_smul, map_smul, O.liftMat_def, smul_eq_mul, Complex.ofReal_mul, mul_comm]
          rw [hre_sum s.re]
          congr 1
          have him : ∑ b : Fin (Module.finrank ℝ F),
              ((O.liftMat φ i j (A.csymm i y) a b : ℝ) : ℂ) *
                (Complex.I * (O.frameCoord j (f (A.csymm i y)) b (s.im (f (A.csymm i y))) : ℂ)) =
              Complex.I * ∑ b : Fin (Module.finrank ℝ F),
                ((O.liftMat φ i j (A.csymm i y) a b : ℝ) : ℂ) *
                  (O.frameCoord j (f (A.csymm i y)) b (s.im (f (A.csymm i y))) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
          rw [him, hre_sum s.im]
      · rw [Set.indicator_of_notMem hdom]
        have hγ0 : A.γ j (f (A.csymm i y)) = 0 := A.γ_eq_zero_of_not_mem_dom hdom
        simp [hγ0]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, A.sum_γ_sq (f (A.csymm i y)),
      Complex.ofReal_one, one_mul]
  · rw [Set.indicator_of_notMem hy]
    refine PiLp.ext fun a ↦ ?_
    have hw0 : A.chartWeight i y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (A.tsupport_chartWeight_subset i h)
    rw [chartEmbed_apply_ofLp, hw0, Complex.ofReal_zero, zero_mul, WithLp.ofLp_zero, Pi.zero_apply]

private theorem memLp_pullbackChartFn (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (u : GlobalSobolev O k) :
    MemLp (pullbackChartFn O φ hk i u) 2 volume := by
  have hcont := continuous_pullbackChartFn O T φ hT hf hk i u
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have hint_cb : IntegrableOn (fun y ↦ ‖pullbackChartFn O φ hk i u y‖ ^ 2)
      (closedBall 0 (A.radius i)) volume :=
    (hcont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine ((integrable_indicator_iff measurableSet_closedBall).mpr hint_cb).congr
    (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ closedBall 0 (A.radius i)
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    dsimp only
    rw [pullbackChartFn_eq_zero_of_notMem_ball O φ hk i u (fun h ↦ hy (ball_subset_closedBall h)),
      norm_zero, zero_pow two_ne_zero]

private theorem pullbackChartFn_add (O : OrthoFrame A F V)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (u₁ u₂ : GlobalSobolev O k) (y : CoordinateSpace (Module.finrank ℝ E)) :
    pullbackChartFn O φ hk i (u₁ + u₂) y =
      pullbackChartFn O φ hk i u₁ y + pullbackChartFn O φ hk i u₂ y := by
  dsimp only [pullbackChartFn]
  by_cases hy : y ∈ ball 0 (A.radius i)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      ← smul_add, ← Finset.sum_add_distrib]
    refine congr_arg (((A.chartWeight i y : ℝ) : ℂ) • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    by_cases hdom : f (A.csymm i y) ∈ A.dom j
    · rw [Set.indicator_of_mem hdom, Set.indicator_of_mem hdom, Set.indicator_of_mem hdom,
        map_add, map_add, smul_add]
    · rw [Set.indicator_of_notMem hdom, Set.indicator_of_notMem hdom,
        Set.indicator_of_notMem hdom, add_zero]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy,
      Set.indicator_of_notMem hy, add_zero]

private theorem pullbackChartFn_smul (O : OrthoFrame A F V)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (c : ℂ) (u : GlobalSobolev O k) (y : CoordinateSpace (Module.finrank ℝ E)) :
    pullbackChartFn O φ hk i (c • u) y = c • pullbackChartFn O φ hk i u y := by
  dsimp only [pullbackChartFn]
  by_cases hy : y ∈ ball 0 (A.radius i)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      smul_comm c (((A.chartWeight i y : ℝ) : ℂ))]
    refine congr_arg (((A.chartWeight i y : ℝ) : ℂ) • ·) ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hdom : f (A.csymm i y) ∈ A.dom j
    · rw [Set.indicator_of_mem hdom, Set.indicator_of_mem hdom,
        map_smul, map_smul, smul_comm c (((A.γ j (f (A.csymm i y))) ^ 2 : ℝ) : ℂ)]
    · rw [Set.indicator_of_notMem hdom, Set.indicator_of_notMem hdom, smul_zero]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, smul_zero]

private def pullbackSlotFun (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (u : GlobalSobolev O k) :
    H^{((0 : ℤ) : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
  (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace (Module.finrank ℝ E))
    (EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ((0 : ℤ) : ℝ) 2).symm
    ((memLp_pullbackChartFn O T φ hT hf hk i u).toLp (pullbackChartFn O φ hk i u))

private def pullbackChartOp (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ)) :
    GlobalSobolev O k →L[ℂ]
      ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m 0 := by
  have hbd := exists_norm_pullbackChartFn_le O T φ hT hf hk
  let B := hbd.choose
  have hB0 : 0 ≤ B := hbd.choose_spec.1
  have hB : ∀ i u y, ‖pullbackChartFn O φ hk i u y‖ ≤ B * ‖u‖ := hbd.choose_spec.2
  let C_total : ℝ :=
    Real.sqrt (∑ i : Fin A.m, (volume (closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
      (A.radius i))).toReal) * B
  refine LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ pullbackSlotFun O T φ hT hf hk i u
      map_add' := fun u₁ u₂ ↦ PiLp.ext fun i ↦ by
        dsimp only [pullbackSlotFun]
        rw [WithLp.ofLp_add, Pi.add_apply, ← map_add]
        congr 1
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(memLp_pullbackChartFn O T φ hT hf hk i (u₁ + u₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_pullbackChartFn O T φ hT hf hk i u₁).toLp _)
            ((memLp_pullbackChartFn O T φ hT hf hk i u₂).toLp _),
          (memLp_pullbackChartFn O T φ hT hf hk i u₁).coeFn_toLp,
          (memLp_pullbackChartFn O T φ hT hf hk i u₂).coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, pullbackChartFn_add]
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ by
        dsimp only [pullbackSlotFun]
        rw [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, ← map_smul]
        congr 1
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(memLp_pullbackChartFn O T φ hT hf hk i (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_pullbackChartFn O T φ hT hf hk i u).toLp _),
          (memLp_pullbackChartFn O T φ hT hf hk i u).coeFn_toLp] with y h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, pullbackChartFn_smul] }
    C_total fun u ↦ ?_
  have hsq : ‖WithLp.toLp 2 (fun i : Fin A.m ↦ pullbackSlotFun O T φ hT hf hk i u)‖ ^ 2 ≤
      (C_total * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hslot : ∀ i : Fin A.m, ‖pullbackSlotFun O T φ hT hf hk i u‖ ^ 2 ≤
        (volume (closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
          (A.radius i))).toReal * (B * ‖u‖) ^ 2 := by
      intro i
      dsimp only [pullbackSlotFun]
      rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp]
      have h2 := (memLp_pullbackChartFn O T φ hT hf hk i u).eLpNorm_eq_integral_rpow_norm
        (by norm_num) (by norm_num)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
      rw [h2,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      norm_num
      have hset : (∫ y, ‖pullbackChartFn O φ hk i u y‖ ^ 2) =
          ∫ y in closedBall 0 (A.radius i), ‖pullbackChartFn O φ hk i u y‖ ^ 2 := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
        rw [pullbackChartFn_eq_zero_of_notMem_ball O φ hk i u
          (fun h ↦ hy (ball_subset_closedBall h)), norm_zero, zero_pow two_ne_zero]
      rw [hset]
      have hvol_lt : volume (closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
          (A.radius i)) < (⊤ : ℝ≥0∞) := measure_closedBall_lt_top
      calc ∫ y in closedBall 0 (A.radius i), ‖pullbackChartFn O φ hk i u y‖ ^ 2
          ≤ ∫ _y in closedBall 0 (A.radius i), (B * ‖u‖) ^ 2 :=
            setIntegral_mono_on
              (memLp_pullbackChartFn O T φ hT hf hk i u).norm.integrable_sq.integrableOn
              (integrableOn_const hvol_lt.ne) measurableSet_closedBall fun y _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hB i u y) 2
        _ = (volume (closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
              (A.radius i))).toReal * (B * ‖u‖) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def]
    calc ∑ i : Fin A.m, ‖pullbackSlotFun O T φ hT hf hk i u‖ ^ 2
        ≤ ∑ i : Fin A.m, (volume (closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
            (A.radius i))).toReal * (B * ‖u‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ hslot i
      _ = (∑ i : Fin A.m, (volume (closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
            (A.radius i))).toReal) * (B * ‖u‖) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (C_total * ‖u‖) ^ 2 := by
          dsimp only [C_total]
          rw [mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
          ring
  have hC_nn : 0 ≤ C_total * ‖u‖ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB0) (norm_nonneg u)
  exact le_of_sq_le_sq hsq hC_nn

private theorem pullbackChartOp_chartEmbedGlobal (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    pullbackChartOp O T φ hT hf hk (chartEmbedGlobal O k s) =
      (chartEmbedGlobal O 0 (ComplexPair.map T s)).1 := by
  refine PiLp.ext fun i ↦ ?_
  rw [chartEmbedGlobal_coe, chartEmbedSobolev_apply, chartSchwartzToSobolev_apply_ofLp]
  change pullbackSlotFun O T φ hT hf hk i (chartEmbedGlobal O k s) = _
  dsimp only [pullbackSlotFun]
  apply (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace (Module.finrank ℝ E))
    (EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ((0 : ℤ) : ℝ) 2).injective
  rw [LinearIsometryEquiv.apply_symm_apply, BesselPotentialSpace.toLpₗᵢ_apply]
  have hsch : (SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℤ) : ℝ) 2
      (chartEmbed O (ComplexPair.map T s) i)).toLp =
      (chartEmbed O (ComplexPair.map T s) i).toLp 2 volume := by
    rw [Int.cast_zero]
    exact SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero (p := 2)
      (chartEmbed O (ComplexPair.map T s) i)
  rw [hsch]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [(memLp_pullbackChartFn O T φ hT hf hk i (chartEmbedGlobal O k s)).coeFn_toLp,
    (chartEmbed O (ComplexPair.map T s) i).coeFn_toLp 2 volume] with y h1 h2
  rw [h1, h2, pullbackChartFn_chartEmbedGlobal O T φ hT hk i s y]

private theorem pullbackChartOp_mem_globalSobolev (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (u : GlobalSobolev O k) :
    pullbackChartOp O T φ hT hf hk u ∈ GlobalSobolev O 0 := by
  have hcl : IsClosed {u : GlobalSobolev O k |
      pullbackChartOp O T φ hT hf hk u ∈ GlobalSobolev O 0} :=
    (isClosed_globalSobolev O 0).preimage (pullbackChartOp O T φ hT hf hk).continuous
  have hsub : range (chartEmbedGlobal O k) ⊆
      {u : GlobalSobolev O k | pullbackChartOp O T φ hT hf hk u ∈ GlobalSobolev O 0} := by
    rintro _ ⟨s, rfl⟩
    change pullbackChartOp O T φ hT hf hk (chartEmbedGlobal O k s) ∈ GlobalSobolev O 0
    rw [pullbackChartOp_chartEmbedGlobal]
    exact (chartEmbedGlobal O 0 (ComplexPair.map T s)).2
  exact ((denseRange_chartEmbedGlobal O k).closure_eq ▸ closure_minimal hsub hcl)
    (Set.mem_univ u)

/-- Bounded geometric pullback operator `pullbackOp : GlobalSobolev O k →L[ℂ] GlobalSobolev O 0`
for `finrank ℝ E < 2 * k`, agreeing with `ComplexPair.map T` on smooth global sections. -/
def pullbackOp (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ)) :
    GlobalSobolev O k →L[ℂ] GlobalSobolev O 0 :=
  (pullbackChartOp O T φ hT hf hk).codRestrict (GlobalSobolev O 0)
    (pullbackChartOp_mem_globalSobolev O T φ hT hf hk)

@[simp]
theorem pullbackOp_chartEmbedGlobal (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    pullbackOp O T φ hT hf hk (chartEmbedGlobal O k s) =
      chartEmbedGlobal O 0 (ComplexPair.map T s) :=
  Subtype.ext (pullbackChartOp_chartEmbedGlobal O T φ hT hf hk s)

theorem pullbackOp_coe_ofLp_ae (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (u : GlobalSobolev O k) (i : Fin A.m) :
    (((pullbackOp O T φ hT hf hk u).1.ofLp i).toLp :
      CoordinateSpace (Module.finrank ℝ E) → EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
      =ᵐ[volume] pullbackChartFn O φ hk i u := by
  change ((pullbackSlotFun O T φ hT hf hk i u).toLp : _) =ᵐ[volume] _
  dsimp only [pullbackSlotFun]
  have h := LinearIsometryEquiv.apply_symm_apply
    (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace (Module.finrank ℝ E))
      (EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ((0 : ℤ) : ℝ) 2)
    ((memLp_pullbackChartFn O T φ hT hf hk i u).toLp (pullbackChartFn O φ hk i u))
  rw [BesselPotentialSpace.toLpₗᵢ_apply] at h
  rw [h]
  exact (memLp_pullbackChartFn O T φ hT hf hk i u).coeFn_toLp

/-- Exact `L²` inner product of `globalInclusion O _ v` with `pullbackOp ... u` as a chartwise
integral over `ball 0 (A.radius i)`. -/
theorem inner_globalInclusion_pullbackOp_eq (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (v u : GlobalSobolev O k) :
    inner ℂ (globalInclusion O (by
        have h0 : (0 : ℝ) ≤ (k : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ)
            (Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)))]
        exact_mod_cast h0 : (0 : ℤ) ≤ k) v)
      (pullbackOp O T φ hT hf hk u) =
      ∑ i : Fin A.m, ∫ y in ball 0 (A.radius i),
        (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
          ∑ j : Fin A.m,
            (A.dom j).indicator (fun x ↦
              (((A.γ j x) ^ 2 : ℝ) : ℂ) *
                inner ℂ (evRecover O hk i y v)
                  (liftMatCLM O φ i j (A.csymm i y)
                    (evRecover O hk j (A.cmap j x) u)))
              (f (A.csymm i y)) := by
  have hk0 : (0 : ℤ) ≤ k := by
    have h0 : (0 : ℝ) ≤ (k : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ)
        (Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)))]
    exact_mod_cast h0
  change inner ℂ (globalInclusion O hk0 v).1 (pullbackOp O T φ hT hf hk u).1 = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [globalInclusion_coe, chartInclusion_apply_ofLp,
    ← (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace (Module.finrank ℝ E))
      (EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ((0 : ℤ) : ℝ) 2).inner_map_map,
    BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_apply, L2.inner_def]
  have hae_v := toLp_ae_eq_evChart O hk hk0 i v
  have hae_u := pullbackOp_coe_ofLp_ae O T φ hT hf hk u i
  have hint_eq :
      (∫ y, inner ℂ ((BesselPotentialSpace.inclusion (Int.cast_le.mpr hk0) (v.1.ofLp i)).toLp y)
          (((pullbackOp O T φ hT hf hk u).1.ofLp i).toLp y)) =
        ∫ y, inner ℂ (evChart O hk i y v) (pullbackChartFn O φ hk i u y) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_v, hae_u] with y hyv hyu
    rw [hyv, hyu]
  rw [hint_eq]
  have hcompl : (∫ y, inner ℂ (evChart O hk i y v) (pullbackChartFn O φ hk i u y)) =
      ∫ y in ball 0 (A.radius i), inner ℂ (evChart O hk i y v) (pullbackChartFn O φ hk i u y) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    rw [pullbackChartFn_eq_zero_of_notMem_ball O φ hk i u hy, inner_zero_right]
  rw [hcompl]
  refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  rw [evChart_eq_chartWeight_smul_evRecover]
  dsimp only [pullbackChartFn]
  rw [Set.indicator_of_mem hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, ← sq, A.chartWeight_sq i hy, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hdom : f (A.csymm i y) ∈ A.dom j
  · rw [Set.indicator_of_mem hdom, Set.indicator_of_mem hdom, inner_smul_right]
  · rw [Set.indicator_of_notMem hdom, Set.indicator_of_notMem hdom, inner_zero_right]

/-- **Finite-dimensional projection trace identity**: if `K` is a finite-dimensional closed
subspace of a complete Hilbert space `H'` and `A` leaves `K` invariant via `A_K`, then
`(A ∘L K.starProjection).operatorTrace = LinearMap.trace ℂ K A_K`. -/
theorem operatorTrace_comp_starProjection_eq_trace {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H']
    (K : Submodule ℂ H') [FiniteDimensional ℂ K] [K.HasOrthogonalProjection]
    (A : H' →L[ℂ] H') (A_K : K →ₗ[ℂ] K) (hAK : ∀ x : K, (A_K x : H') = A x) :
    (A ∘L K.starProjection).operatorTrace = LinearMap.trace ℂ K A_K := by
  let _ : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  have hP : K.starProjection = K.subtypeL ∘L K.orthogonalProjectionOnto := by
    ext x; exact K.starProjection_apply x
  have hX : (A ∘L K.subtypeL).IsHilbertSchmidt := isHilbertSchmidt_of_finiteDimensional _
  have hY : K.orthogonalProjectionOnto.IsHilbertSchmidt := by
    rw [← isHilbertSchmidt_adjoint_iff]
    exact isHilbertSchmidt_of_finiteDimensional _
  rw [hP, ← comp_assoc, hX.operatorTrace_comp_comm hY]
  let B : K →L[ℂ] K := K.orthogonalProjectionOnto ∘L (A ∘L K.subtypeL)
  have hB_eq : ∀ x : K, B x = A_K x := fun x ↦ by
    apply Subtype.ext
    change (K.orthogonalProjectionOnto (A x) : H') = (A_K x : H')
    rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hAK x,
      Submodule.starProjection_eq_self_iff.mpr (A_K x).2]
  let e := stdOrthonormalBasis ℂ K
  let b := e.toHilbertBasis
  have hid_hs : (ContinuousLinearMap.id ℂ K).IsHilbertSchmidt :=
    isHilbertSchmidt_of_finiteDimensional _
  have hB_hs : B.IsHilbertSchmidt := isHilbertSchmidt_of_finiteDimensional _
  have htr : B.operatorTrace = ∑ i : Fin (Module.finrank ℂ K), inner ℂ (e i) (B (e i)) := by
    have h1 : B = (ContinuousLinearMap.id ℂ K).adjoint ∘L B := by
      rw [adjoint_id, id_comp]
    rw [h1, operatorTrace_adjoint_comp,
      ← tsum_inner_adjoint_comp_eq_hilbertSchmidtInner hid_hs hB_hs b]
    rw [adjoint_id, id_comp, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [OrthonormalBasis.coe_toHilbertBasis]
  rw [htr, LinearMap.trace_eq_matrix_trace ℂ e.toBasis A_K, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB_eq (e i), Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply]

/-- Helper: trace of an endomorphism of `EuclideanSpace ℂ (Fin r)` equals the sum of diagonal
inner products in the standard orthonormal basis. -/
theorem trace_euclideanSpace_eq_sum_inner {r : ℕ}
    (L : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r)) L.toLinearMap =
      ∑ a : Fin r,
        inner ℂ (EuclideanSpace.basisFun (Fin r) ℂ a)
          (L (EuclideanSpace.basisFun (Fin r) ℂ a)) := by
  let e := EuclideanSpace.basisFun (Fin r) ℂ
  rw [LinearMap.trace_eq_matrix_trace ℂ e.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply]
  rfl

private theorem inner_apply_eq_sum_adjoint {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {r : ℕ}
    (A₁ A₂ : H' →L[ℂ] EuclideanSpace ℂ (Fin r)) (x : H') :
    inner ℂ (A₁ x) (A₂ x) =
      ∑ a : Fin r,
        inner ℂ (A₂.adjoint (EuclideanSpace.basisFun (Fin r) ℂ a)) x *
          inner ℂ x (A₁.adjoint (EuclideanSpace.basisFun (Fin r) ℂ a)) := by
  let e := EuclideanSpace.basisFun (Fin r) ℂ
  rw [← e.sum_inner_mul_inner (A₁ x) (A₂ x)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm]
  congr 1
  · exact (adjoint_inner_left A₂ x (e a)).symm
  · exact (adjoint_inner_right A₁ x (e a)).symm

private theorem summable_inner_hilbertBasis_apply {H' ι : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {r : ℕ}
    (b : HilbertBasis ι ℂ H') (A₁ A₂ : H' →L[ℂ] EuclideanSpace ℂ (Fin r)) :
    Summable fun m : ι ↦ inner ℂ (A₁ (b m)) (A₂ (b m)) := by
  simp_rw [inner_apply_eq_sum_adjoint A₁ A₂]
  have hsum : ∀ s : Finset (Fin r),
      Summable fun m : ι ↦ ∑ a ∈ s,
        inner ℂ (A₂.adjoint (EuclideanSpace.basisFun (Fin r) ℂ a)) (b m) *
          inner ℂ (b m) (A₁.adjoint (EuclideanSpace.basisFun (Fin r) ℂ a)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (b.summable_inner_mul_inner _ _).add ih
  exact hsum Finset.univ

private theorem tsum_inner_hilbertBasis_eq_trace {H' ι : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {r : ℕ}
    (b : HilbertBasis ι ℂ H') (A₁ A₂ : H' →L[ℂ] EuclideanSpace ℂ (Fin r)) :
    (∑' m : ι, inner ℂ (A₁ (b m)) (A₂ (b m))) =
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r)) (A₂ ∘L A₁.adjoint).toLinearMap := by
  simp_rw [inner_apply_eq_sum_adjoint A₁ A₂]
  rw [Summable.tsum_finsetSum (fun a _ ↦ b.summable_inner_mul_inner _ _),
    trace_euclideanSpace_eq_sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [b.tsum_inner_mul_inner, adjoint_inner_left]
  rfl

private theorem lintegral_enorm_pullback_pair_le (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (hk0 : (0 : ℤ) ≤ k) (i : Fin A.m) (v u : GlobalSobolev O k) :
    (∫⁻ y in ball 0 (A.radius i),
        ‖inner ℂ (evChart O hk i y v) (pullbackChartFn O φ hk i u y)‖ₑ) ≤
      ENNReal.ofReal (‖globalInclusion O hk0 v‖ * ‖pullbackOp O T φ hT hf hk u‖) := by
  have hcont_in : Continuous fun y ↦
      inner ℂ (evChart O hk i y v) (pullbackChartFn O φ hk i u y) :=
    (continuous_evChart O hk i v).inner (continuous_pullbackChartFn O T φ hT hf hk i u)
  have hint_in : IntegrableOn (fun y ↦ inner ℂ (evChart O hk i y v) (pullbackChartFn O φ hk i u y))
      (ball 0 (A.radius i)) volume :=
    (hcont_in.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hcont1 := (continuous_evChart O hk i v).norm
  have hcont2 := (continuous_pullbackChartFn O T φ hT hf hk i u).norm
  have hm1 : MemLp (fun y ↦ ‖evChart O hk i y v‖) 2 (volume.restrict (ball 0 (A.radius i))) :=
    (memLp_two_iff_integrable_sq hcont1.aestronglyMeasurable).mpr
      (((hcont1.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  have hm2 : MemLp (fun y ↦ ‖pullbackChartFn O φ hk i u y‖) 2
      (volume.restrict (ball 0 (A.radius i))) :=
    (memLp_two_iff_integrable_sq hcont2.aestronglyMeasurable).mpr
      (((hcont2.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  have hmono : ∫ y in ball 0 (A.radius i),
        ‖inner ℂ (evChart O hk i y v) (pullbackChartFn O φ hk i u y)‖ ≤
      ∫ y in ball 0 (A.radius i), ‖evChart O hk i y v‖ * ‖pullbackChartFn O φ hk i u y‖ :=
    setIntegral_mono_on hint_in.norm (hm1.integrable_mul hm2) measurableSet_ball
      fun y _ ↦ norm_inner_le_norm _ _
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (ball 0 (A.radius i)))
    (f := fun y ↦ ‖evChart O hk i y v‖) (g := fun y ↦ ‖pullbackChartFn O φ hk i u y‖)
    (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _)
    (by simpa using hm1) (by simpa using hm2)
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow] at hholder
  have hsq1 : ∫ y in ball 0 (A.radius i), ‖evChart O hk i y v‖ ^ 2 ≤
      ‖globalInclusion O hk0 v‖ ^ 2 := by
    rw [show ‖globalInclusion O hk0 v‖ ^ 2 = ∑ i' : Fin A.m,
        ∫ y in closedBall 0 (A.radius i'), ‖evChart O hk i' y v‖ ^ 2 from
      norm_sq_globalInclusion_eq_sum_integral O hk v]
    refine le_trans (setIntegral_mono_set
      ((hcont1.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (.of_forall fun _ ↦ sq_nonneg _) ball_subset_closedBall.eventuallySubset) ?_
    exact Finset.single_le_sum
      (f := fun i' : Fin A.m ↦ ∫ y in closedBall 0 (A.radius i'), ‖evChart O hk i' y v‖ ^ 2)
      (fun i' _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsq2 : ∫ y in ball 0 (A.radius i), ‖pullbackChartFn O φ hk i u y‖ ^ 2 ≤
      ‖pullbackOp O T φ hT hf hk u‖ ^ 2 := by
    have hP_sq : ‖pullbackOp O T φ hT hf hk u‖ ^ 2 =
        ∑ i' : Fin A.m, ‖((pullbackOp O T φ hT hf hk u).1.ofLp i').toLp‖ ^ 2 := by
      change ‖(pullbackOp O T φ hT hf hk u).1‖ ^ 2 = _
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [BesselPotentialSpace.norm_toLp_eq]
    have hi_sq : ∫ y in ball 0 (A.radius i), ‖pullbackChartFn O φ hk i u y‖ ^ 2 =
        ‖((pullbackOp O T φ hT hf hk u).1.ofLp i).toLp‖ ^ 2 := by
      have hae := pullbackOp_coe_ofLp_ae O T φ hT hf hk u i
      have hmem := Lp.memLp ((pullbackOp O T φ hT hf hk u).1.ofLp i).toLp
      have h2 := hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
      rw [Lp.norm_def, h2,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      norm_num
      have hcongr : (∫ y, ‖((pullbackOp O T φ hT hf hk u).1.ofLp i).toLp y‖ ^ 2) =
          ∫ y, ‖pullbackChartFn O φ hk i u y‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with y hy
        rw [hy]
      rw [hcongr]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      rw [pullbackChartFn_eq_zero_of_notMem_ball O φ hk i u hy, norm_zero, zero_pow two_ne_zero]
    rw [hP_sq, hi_sq]
    exact Finset.single_le_sum
      (f := fun i' : Fin A.m ↦ ‖((pullbackOp O T φ hT hf hk u).1.ofLp i').toLp‖ ^ 2)
      (fun i' _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hcs : ∫ y in ball 0 (A.radius i),
        ‖inner ℂ (evChart O hk i y v) (pullbackChartFn O φ hk i u y)‖ ≤
      ‖globalInclusion O hk0 v‖ * ‖pullbackOp O T φ hT hf hk u‖ := by
    refine (hmono.trans hholder).trans ?_
    calc _ ≤ Real.sqrt (‖globalInclusion O hk0 v‖ ^ 2) *
            Real.sqrt (‖pullbackOp O T φ hT hf hk u‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hsq1) (Real.sqrt_le_sqrt hsq2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖globalInclusion O hk0 v‖ * ‖pullbackOp O T φ hT hf hk u‖ := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_in]
  exact ENNReal.ofReal_le_ofReal hcs

private theorem inner_evChart_pullbackChartFn_eq (O : OrthoFrame A F V)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (v u : GlobalSobolev O k) {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ ball 0 (A.radius i)) :
    inner ℂ (evChart O hk i y v) (pullbackChartFn O φ hk i u y) =
      (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
        ∑ j : Fin A.m,
          (A.dom j).indicator (fun x ↦
            (((A.γ j x) ^ 2 : ℝ) : ℂ) *
              inner ℂ (evRecover O hk i y v)
                (liftMatCLM O φ i j (A.csymm i y)
                  (evRecover O hk j (A.cmap j x) u)))
            (f (A.csymm i y)) := by
  dsimp only [pullbackChartFn]
  rw [evChart_eq_chartWeight_smul_evRecover, Set.indicator_of_mem hy, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq,
    A.chartWeight_sq i hy, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hdom : f (A.csymm i y) ∈ A.dom j
  · rw [Set.indicator_of_mem hdom, Set.indicator_of_mem hdom, inner_smul_right]
  · rw [Set.indicator_of_notMem hdom, Set.indicator_of_notMem hdom, inner_zero_right]

private theorem tsum_integral_pullback_chart_eq {H' ι : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (hk0 : (0 : ℤ) ≤ k) (L₁ L₂ : H' →L[ℂ] GlobalSobolev O k)
    (hS₁ : (globalInclusion O hk0 ∘L L₁).IsHilbertSchmidt)
    (hS₂ : (pullbackOp O T φ hT hf hk ∘L L₂).IsHilbertSchmidt)
    (b : HilbertBasis ι ℂ H') (i : Fin A.m) :
    (∑' m : ι, ∫ y in ball 0 (A.radius i),
        inner ℂ (evChart O hk i y (L₁ (b m))) (pullbackChartFn O φ hk i (L₂ (b m)) y)) =
      ∫ y in ball 0 (A.radius i),
        (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
          ∑ j : Fin A.m,
            (A.dom j).indicator (fun x ↦
              (((A.γ j x) ^ 2 : ℝ) : ℂ) *
                LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
                  ((liftMatCLM O φ i j (A.csymm i y) ∘L
                    (evRecover O hk j (A.cmap j x) ∘L L₂) ∘L
                    (evRecover O hk i y ∘L L₁).adjoint).toLinearMap))
              (f (A.csymm i y)) := by
  let g : ι → CoordinateSpace (Module.finrank ℝ E) → ℂ := fun m y ↦
    inner ℂ (evChart O hk i y (L₁ (b m))) (pullbackChartFn O φ hk i (L₂ (b m)) y)
  have hgi_int : ∀ m, IntegrableOn (g m) (ball 0 (A.radius i)) volume := fun m ↦
    (((continuous_evChart O hk i (L₁ (b m))).inner
      (continuous_pullbackChartFn O T φ hT hf hk i (L₂ (b m)))).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hnorm_le : ∀ m, (∫⁻ y in ball 0 (A.radius i), ‖g m y‖ₑ) ≤
      ENNReal.ofReal (‖(globalInclusion O hk0 ∘L L₁) (b m)‖ *
        ‖(pullbackOp O T φ hT hf hk ∘L L₂) (b m)‖) := fun m ↦
    lintegral_enorm_pullback_pair_le O T φ hT hf hk hk0 i (L₁ (b m)) (L₂ (b m))
  have hmul_summ : Summable fun m : ι ↦
      ‖(globalInclusion O hk0 ∘L L₁) (b m)‖ * ‖(pullbackOp O T φ hT hf hk ∘L L₂) (b m)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ by nlinarith [sq_nonneg (‖(globalInclusion O hk0 ∘L L₁) (b m)‖ -
        ‖(pullbackOp O T φ hT hf hk ∘L L₂) (b m)‖)])
      ((hS₁.summable_norm_sq_apply b).add (hS₂.summable_norm_sq_apply b))
  let supp : Set ι := Function.support fun m ↦ ‖(globalInclusion O hk0 ∘L L₁) (b m)‖ ^ 2
  have hsupp_cnt : supp.Countable := (hS₁.summable_norm_sq_apply b).countable_support
  let _ : Countable supp := hsupp_cnt.to_subtype
  have hzero_off : ∀ m, m ∉ supp → ∀ y, g m y = 0 := by
    intro m hm y
    have hS10 : globalInclusion O hk0 (L₁ (b m)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (Function.notMem_support.mp hm))
    have hL10 : L₁ (b m) = 0 :=
      globalInclusion_injective O hk0 (by rw [map_zero]; exact hS10)
    change inner ℂ (evChart O hk i y (L₁ (b m))) (pullbackChartFn O φ hk i (L₂ (b m)) y) = 0
    rw [hL10, map_zero, inner_zero_left]
  have htsum_sub_int : (∑' m : ι, ∫ y in ball 0 (A.radius i), g m y) =
      ∑' m : supp, ∫ y in ball 0 (A.radius i), g m.1 y := by
    symm
    refine tsum_subtype_eq_of_support_subset (f := fun m : ι ↦ ∫ y in ball 0 (A.radius i), g m y)
      (s := supp) fun m hm ↦ ?_
    by_contra hns
    exact hm (setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ hzero_off m hns y)
  change (∑' m : ι, ∫ y in ball 0 (A.radius i), g m y) = _
  rw [htsum_sub_int]
  have hfin_enn : (∑' m : supp, ∫⁻ y in ball 0 (A.radius i), ‖g m.1 y‖ₑ) ≠ (⊤ : ℝ≥0∞) := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun m ↦ hnorm_le m.1)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m : supp ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hmul_summ.comp_injective Subtype.val_injective)]
    exact ENNReal.ofReal_ne_top
  rw [← integral_tsum (fun m : supp ↦ (hgi_int m.1).aestronglyMeasurable) hfin_enn]
  refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  have htsum_full : (∑' m : supp, g m.1 y) = ∑' m : ι, g m y :=
    tsum_subtype_eq_of_support_subset (f := fun m : ι ↦ g m y) (s := supp) fun m hm ↦ by
      by_contra hns; exact hm (hzero_off m hns y)
  rw [htsum_full,
    tsum_congr (fun m ↦ inner_evChart_pullbackChartFn_eq O φ hk i (L₁ (b m)) (L₂ (b m)) hy),
    tsum_mul_left]
  congr 1
  have hsumm_j : ∀ j : Fin A.m, Summable fun m : ι ↦
      (A.dom j).indicator (fun x ↦
        (((A.γ j x) ^ 2 : ℝ) : ℂ) *
          inner ℂ (evRecover O hk i y (L₁ (b m)))
            (liftMatCLM O φ i j (A.csymm i y)
              (evRecover O hk j (A.cmap j x) (L₂ (b m)))))
        (f (A.csymm i y)) := by
    intro j
    by_cases hdom : f (A.csymm i y) ∈ A.dom j
    · simp_rw [Set.indicator_of_mem hdom]
      exact (summable_inner_hilbertBasis_apply b (evRecover O hk i y ∘L L₁)
        (liftMatCLM O φ i j (A.csymm i y) ∘L
          (evRecover O hk j (A.cmap j (f (A.csymm i y))) ∘L L₂))).mul_left _
    · simp_rw [Set.indicator_of_notMem hdom]
      exact summable_zero
  rw [Summable.tsum_finsetSum (fun j _ ↦ hsumm_j j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hdom : f (A.csymm i y) ∈ A.dom j
  · simp_rw [Set.indicator_of_mem hdom]
    rw [tsum_mul_left]
    congr 1
    exact tsum_inner_hilbertBasis_eq_trace b (evRecover O hk i y ∘L L₁)
      (liftMatCLM O φ i j (A.csymm i y) ∘L
        (evRecover O hk j (A.cmap j (f (A.csymm i y))) ∘L L₂))
  · simp_rw [Set.indicator_of_notMem hdom]
    exact tsum_zero

/-- **Exact chartwise integral trace formula**: for any Hilbert space `H'` and bounded lifts
`L₁, L₂ : H' →L[ℂ] GlobalSobolev O k` (`finrank ℝ E < 2 * k`) with
`S₁ := globalInclusion O _ ∘L L₁` and `S₂ := pullbackOp ... ∘L L₂` (Hilbert–Schmidt), writing
`J₁ i y := (evRecover O hk i y ∘L L₁).adjoint` and
`J₂ j z := (evRecover O hk j z ∘L L₂).adjoint`, we have
`(S₁† ∘L S₂).operatorTrace = ∑ i, ∫ y in ball 0 (A.radius i), (γ_i² ρ_i)(y) ∑ j,
  (A.dom j).indicator (fun x ↦ γ_j(x)² *
    tr(liftMatCLM φ i j (csymm i y) ∘L (J₂ j (cmap j x))† ∘L J₁ i y)) (f (csymm i y))`. -/
theorem operatorTrace_pullbackOp_comp_eq_integral {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (O : OrthoFrame A F V)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (L₁ L₂ : H' →L[ℂ] GlobalSobolev O k)
    (hS₂ : (pullbackOp O T φ hT hf hk ∘L L₂).IsHilbertSchmidt) :
    ((globalInclusion O (by
        have h0 : (0 : ℝ) ≤ (k : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ)
            (Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)))]
        exact_mod_cast h0 : (0 : ℤ) ≤ k) ∘L L₁).adjoint ∘L
        (pullbackOp O T φ hT hf hk ∘L L₂)).operatorTrace =
      ∑ i : Fin A.m, ∫ y in ball 0 (A.radius i),
        (((A.γ i (A.csymm i y)) ^ 2 * A.density i y : ℝ) : ℂ) *
          ∑ j : Fin A.m,
            (A.dom j).indicator (fun x ↦
              (((A.γ j x) ^ 2 : ℝ) : ℂ) *
                LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
                  ((liftMatCLM O φ i j (A.csymm i y) ∘L
                    (evRecover O hk j (A.cmap j x) ∘L L₂) ∘L
                    (evRecover O hk i y ∘L L₁).adjoint).toLinearMap))
              (f (A.csymm i y)) := by
  have hk0 : (0 : ℤ) ≤ k := by
    have h0 : (0 : ℝ) ≤ (k : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ)
        (Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)))]
    exact_mod_cast h0
  let S₁ : H' →L[ℂ] GlobalSobolev O 0 := globalInclusion O hk0 ∘L L₁
  let S₂ : H' →L[ℂ] GlobalSobolev O 0 := pullbackOp O T φ hT hf hk ∘L L₂
  have hS₁ : S₁.IsHilbertSchmidt := isHilbertSchmidt_of_comp_globalInclusion O hk L₁
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H'
  have htr : (S₁.adjoint ∘L S₂).operatorTrace = ∑' m : ι, inner ℂ (S₁ (b m)) (S₂ (b m)) := by
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (hS₁.adjoint.comp_mem_traceClass hS₂) b]
    exact tsum_congr fun m ↦ by rw [comp_apply, adjoint_inner_right]
  have hterm : ∀ m : ι, inner ℂ (S₁ (b m)) (S₂ (b m)) =
      ∑ i : Fin A.m, ∫ y in ball 0 (A.radius i),
        inner ℂ (evChart O hk i y (L₁ (b m))) (pullbackChartFn O φ hk i (L₂ (b m)) y) := by
    intro m
    rw [show inner ℂ (S₁ (b m)) (S₂ (b m)) = _ from
      inner_globalInclusion_pullbackOp_eq O T φ hT hf hk (L₁ (b m)) (L₂ (b m))]
    refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    exact (inner_evChart_pullbackChartFn_eq O φ hk i (L₁ (b m)) (L₂ (b m)) hy).symm
  have hmul_summ : Summable fun m : ι ↦ ‖S₁ (b m)‖ * ‖S₂ (b m)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ by nlinarith [sq_nonneg (‖S₁ (b m)‖ - ‖S₂ (b m)‖)])
      ((hS₁.summable_norm_sq_apply b).add (hS₂.summable_norm_sq_apply b))
  have hsum_i : ∀ i : Fin A.m, Summable fun m : ι ↦
      ∫ y in ball 0 (A.radius i),
        inner ℂ (evChart O hk i y (L₁ (b m))) (pullbackChartFn O φ hk i (L₂ (b m)) y) := by
    intro i
    refine Summable.of_norm_bounded hmul_summ fun m ↦ ?_
    have hint_m : IntegrableOn (fun y ↦
        inner ℂ (evChart O hk i y (L₁ (b m))) (pullbackChartFn O φ hk i (L₂ (b m)) y))
        (ball 0 (A.radius i)) volume :=
      (((continuous_evChart O hk i (L₁ (b m))).inner
        (continuous_pullbackChartFn O T φ hT hf hk i (L₂ (b m)))).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have h1 := norm_integral_le_integral_norm
      (f := fun y ↦ inner ℂ (evChart O hk i y (L₁ (b m))) (pullbackChartFn O φ hk i (L₂ (b m)) y))
      (μ := volume.restrict (ball 0 (A.radius i)))
    have h2 := lintegral_enorm_pullback_pair_le O T φ hT hf hk hk0 i (L₁ (b m)) (L₂ (b m))
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_m] at h2
    exact h1.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2)
  change (S₁.adjoint ∘L S₂).operatorTrace = _
  rw [htr, tsum_congr hterm, Summable.tsum_finsetSum (fun i _ ↦ hsum_i i)]
  exact Finset.sum_congr rfl fun i _ ↦
    tsum_integral_pullback_chart_eq O T φ hT hf hk hk0 L₁ L₂ hS₁ hS₂ b i

end PullbackAndTrace

end

end TauCeti
