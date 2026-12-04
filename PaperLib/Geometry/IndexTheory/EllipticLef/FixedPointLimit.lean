/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticTrace
public import PaperLib.Geometry.IndexTheory.EllipticLef.ParametrixKernel
import PaperLib.Geometry.IndexTheory.EllipticLef.SemiclassicalBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Single Fixed-Point Scaling Limit of the Semiclassical Parametrix

This module completes the proof of the Atiyah–Bott Lefschetz fixed-point theorem for elliptic
differential operators on closed smooth manifolds:

1. **Fourier inversion and limit kernel**: `integral_quantizationKernel_zero_eq_id` and
   `integral_double_limit_kernel_eq` evaluate the scaling-limit double integral of the leading
   semiclassical parametrix kernel at a fixed point.
2. **Single fixed-point limit**: `tendsto_fixChart_localParametrix_integral` applies the
   change of variables `w = y + ε • v`, `y = disp⁻¹ (ε • u)` and dominated convergence to obtain
   `((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) / |localLefschetzDet I f p| : ℝ) : ℂ)`.
3. **Global trace limit**: `tendsto_operatorTrace_pullbackResolvent` combines
   `operatorTrace_pullbackResolvent_eq_integral` with the uniform `O(ε)` replacement,
   off-fixed-point decay, and near-fixed-point localization estimates from `ParametrixKernel`.
4. **Main theorem**: `atiyahBott_elliptic_lefschetz_fixedPoint_proof` handles the degenerate cases
   via `EllipticCases` and equates the `ε → 0⁺` limit with `supertrace_resolventPow_eq_lefschetz`.
-/

open scoped Manifold ContDiff InnerProductSpace FourierTransform SchwartzMap LineDeriv
  BesselPotentialSpace
open Bundle MeasureTheory Metric Set Filter Topology ContinuousLinearMap

namespace TauCeti

open PaperLib.Geometry.IndexTheory

noncomputable section

public section

section FixedPointLimit

/-! ### Part 1: Auxiliary CLMs, Dominated Integrability, and Fourier Inversion -/

private def adjointRealCLM (r : ℕ) :
    (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) →L[ℝ]
      (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ T.adjoint
      map_add' := fun T₁ T₂ ↦ map_add ContinuousLinearMap.adjoint T₁ T₂
      map_smul' := fun c T ↦ by
        change ((c : ℂ) • T).adjoint = (c : ℂ) • T.adjoint
        rw [map_smulₛₗ, Complex.conj_ofReal] }

private theorem adjointRealCLM_apply {r : ℕ}
    (T : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) :
    adjointRealCLM r T = T.adjoint :=
  rfl

private theorem integrable_inv_one_add_norm_pow (n : ℕ) :
    Integrable (fun v : CoordinateSpace n ↦ ((1 + ‖v‖) ^ (n + 1))⁻¹) volume := by
  have h := TauCeti.integrable_one_add_norm_rpow_neg_add_one (n := n)
  refine h.congr (.of_forall fun v ↦ ?_)
  dsimp only
  have hpos : 0 ≤ 1 + ‖v‖ := by positivity
  have hexp : -((n : ℝ) + 1) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_neg hpos, Real.rpow_natCast]

private theorem integrable_prod_inv_one_add_norm (n : ℕ) :
    Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ((1 + ‖q.1 - q.2‖) ^ (n + 1))⁻¹ * ((1 + ‖q.2‖) ^ (n + 1))⁻¹) volume := by
  have hbase := integrable_inv_one_add_norm_pow n
  have hcont : Continuous (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ((1 + ‖q.1 - q.2‖) ^ (n + 1))⁻¹ * ((1 + ‖q.2‖) ^ (n + 1))⁻¹) := by
    have h1 : Continuous (fun q : CoordinateSpace n × CoordinateSpace n ↦
        ((1 + ‖q.1 - q.2‖) ^ (n + 1))⁻¹) :=
      Continuous.inv₀ ((continuous_const.add (continuous_fst.sub continuous_snd).norm).pow _)
        fun q ↦ pow_ne_zero _ (by positivity)
    have h2 : Continuous (fun q : CoordinateSpace n × CoordinateSpace n ↦
        ((1 + ‖q.2‖) ^ (n + 1))⁻¹) :=
      Continuous.inv₀ ((continuous_const.add continuous_snd.norm).pow _)
        fun q ↦ pow_ne_zero _ (by positivity)
    exact h1.mul h2
  have hswap_meas : AEStronglyMeasurable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ((1 + ‖q.2 - q.1‖) ^ (n + 1))⁻¹ * ((1 + ‖q.1‖) ^ (n + 1))⁻¹)
      (volume.prod volume) :=
    (hcont.comp continuous_swap).aestronglyMeasurable
  have hswap : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ((1 + ‖q.2 - q.1‖) ^ (n + 1))⁻¹ * ((1 + ‖q.1‖) ^ (n + 1))⁻¹)
      (volume.prod volume) :=
    (integrable_prod_iff hswap_meas).mpr ⟨.of_forall fun v ↦ by
        dsimp only
        exact (hbase.comp_sub_right v).mul_const _, by
      have hnorm : (fun v : CoordinateSpace n ↦ ∫ u : CoordinateSpace n,
          ‖((1 + ‖u - v‖) ^ (n + 1))⁻¹ * ((1 + ‖v‖) ^ (n + 1))⁻¹‖) =
          fun v ↦ (∫ s : CoordinateSpace n, ((1 + ‖s‖) ^ (n + 1))⁻¹) *
            ((1 + ‖v‖) ^ (n + 1))⁻¹ := by
        funext v
        have hnn : ∀ u : CoordinateSpace n,
            ‖((1 + ‖u - v‖) ^ (n + 1))⁻¹ * ((1 + ‖v‖) ^ (n + 1))⁻¹‖ =
              ((1 + ‖u - v‖) ^ (n + 1))⁻¹ * ((1 + ‖v‖) ^ (n + 1))⁻¹ :=
          fun u ↦ Real.norm_of_nonneg (by positivity)
        simp_rw [hnn, integral_mul_const]
        rw [integral_sub_right_eq_self (fun s : CoordinateSpace n ↦ ((1 + ‖s‖) ^ (n + 1))⁻¹) v]
      dsimp only
      rw [hnorm]
      exact hbase.const_mul _⟩
  exact integrable_swap_iff.mp hswap

private theorem integral_double_limit_kernel_eq {n r : ℕ}
    (M : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (K : CoordinateSpace n → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (hK_int : Integrable K volume)
    (hK_id : ∫ v, K v = ContinuousLinearMap.id ℂ _)
    (hprod_int : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      M ∘L K (q.2 - q.1) ∘L (K q.2).adjoint) volume) :
    ∫ q : CoordinateSpace n × CoordinateSpace n,
      M ∘L K (q.2 - q.1) ∘L (K q.2).adjoint = M := by
  have hprod_int' : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      M ∘L K (q.2 - q.1) ∘L (K q.2).adjoint) (volume.prod volume) := hprod_int
  rw [show (volume : Measure (CoordinateSpace n × CoordinateSpace n)) = volume.prod volume from rfl,
    integral_prod_symm _ hprod_int']
  have hinner : ∀ v : CoordinateSpace n,
      ∫ u : CoordinateSpace n, M ∘L K (v - u) ∘L (K v).adjoint = M ∘L (K v).adjoint := by
    intro v
    let L : (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) →L[ℂ]
        (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) :=
      (ContinuousLinearMap.compL ℂ _ _ _ M).comp
        ((ContinuousLinearMap.compL ℂ _ _ _).flip (K v).adjoint)
    have hK_shift : Integrable (fun u : CoordinateSpace n ↦ K (v - u)) volume :=
      hK_int.comp_sub_left v
    have hL_eq : (fun u : CoordinateSpace n ↦ M ∘L K (v - u) ∘L (K v).adjoint) =
        fun u ↦ L (K (v - u)) := rfl
    rw [hL_eq, L.integral_comp_comm hK_shift, integral_sub_left_eq_self K volume v, hK_id]
    change M ∘L ContinuousLinearMap.id ℂ _ ∘L (K v).adjoint = M ∘L (K v).adjoint
    rw [id_comp]
  simp_rw [hinner]
  have hK_adj_int : Integrable (fun v : CoordinateSpace n ↦ (K v).adjoint) volume := by
    simpa only [adjointRealCLM_apply] using (adjointRealCLM r).integrable_comp hK_int
  have hM_comm := (ContinuousLinearMap.compL ℂ _ _ _ M).integral_comp_comm hK_adj_int
  have hM_eq : (∫ v : CoordinateSpace n, M ∘L (K v).adjoint) =
      M ∘L (∫ v : CoordinateSpace n, (K v).adjoint) := hM_comm
  rw [hM_eq]
  have hadj_int : ∫ v : CoordinateSpace n, (K v).adjoint = ContinuousLinearMap.id ℂ _ := by
    have h1 := (adjointRealCLM r).integral_comp_comm hK_int
    simp only [adjointRealCLM_apply] at h1
    rw [h1, hK_id]
    exact ContinuousLinearMap.adjoint_id
  rw [hadj_int, comp_id]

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

omit [BoundarylessManifold I M] [T2Space M] [IsManifold I ∞ M] in
private theorem chartCutoff0_fixChart_zero (p : {x : M // f x = x}) :
    chartCutoff0 A (A.fixChart p) 0 = 1 := by
  let l₀ := A.fixChart p
  have h0_fix : A.csymm l₀ 0 ∈ A.fixBall p := by
    rw [A.csymm_eq, A.center_fixChart p, centeredChartSymm_zero]
    exact A.fixInnerBall_subset_fixBall p (A.mem_fixInnerBall_self p)
  have h0_ball : (0 : CoordinateSpace (Module.finrank ℝ E)) ∈ ball 0 (A.fixOuterRadius p) :=
    Metric.mem_ball_self (A.fixOuterRadius_pos p)
  have h0_rad : (0 : CoordinateSpace (Module.finrank ℝ E)) ∈ ball 0 (A.radius l₀) :=
    ball_subset_ball (le_of_lt (A.fixOuterRadius_le p)) h0_ball
  have hwt : A.chartWeight l₀ 0 = 1 := by
    rw [A.chartWeight_def, Set.indicator_of_mem h0_rad, A.γ_fixChart_eq_one h0_fix,
      A.density_fixChart_eq_one h0_ball]
    norm_num
  have h0_ts : (0 : CoordinateSpace (Module.finrank ℝ E)) ∈ tsupport (A.chartWeight l₀) :=
    subset_tsupport _ (Function.mem_support.mpr (by rw [hwt]; exact one_ne_zero))
  exact interior_subset (tsupport_chartWeight_subset_interior_chartCutoff0 A l₀ h0_ts)

private theorem integral_paramKernelTerm_zero_eq_id (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    {mPow : ℕ} (hmPow : Module.finrank ℝ E < 2 * d * mPow) (p : {x : M // f x = x}) :
    let l₀ := A.fixChart p
    Integrable (fun v ↦ paramKernelTerm O hd L hL_pos l₀ mPow 0 zero_lt_one 0 v) volume ∧
      ∫ v, paramKernelTerm O hd L hL_pos l₀ mPow 0 zero_lt_one 0 v =
        ContinuousLinearMap.id ℂ _ := by
  intro l₀
  let n : ℕ := Module.finrank ℝ E
  let g₀ := localExtPrincipalInv O hd L hL_pos l₀ (contDiff_chartCutoff1 A l₀)
    (chartCutoff1_mem_Icc A l₀) (hasCompactSupport_chartCutoff1 A l₀)
    (tsupport_chartCutoff1_subset A l₀)
  let a := PaperLib.cutParametrixSym (localCoeffCLM O O L l₀)
    (contDiff_localCoeffCLM O O L l₀) (contDiff_chartCutoff1 A l₀) d g₀
    (contDiff_chartCutoff0 A l₀) mPow 0
  have hm : -((2 * d * mPow + 0 : ℕ) : ℝ) < -(n : ℝ) := by
    have hlt : (n : ℝ) < ((2 * d * mPow + 0 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n < 2 * d * mPow + 0)
    linarith
  have hK_eq : ∀ y : CoordinateSpace n,
      paramKernelTerm O hd L hL_pos l₀ mPow 0 zero_lt_one 0 y =
        quantizationKernel a.coefficient 0 y := by
    intro y
    rw [paramKernelTerm_eq]
    congr 1
    funext q
    change (a.scaleFreq zero_lt_one).coefficient q = a.coefficient q
    rw [Symbol.coefficient_scaleFreq, one_smul]
  let g : CoordinateSpace n →
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
    fun ζ ↦ a.coefficient (0, (2 * Real.pi) • ζ)
  have hg_cont : Continuous g :=
    a.contDiff_coefficient.continuous.comp
      (continuous_const.prodMk (continuous_const_smul (2 * Real.pi)))
  have hg_int : Integrable g volume :=
    (Symbol.integrable_coefficient a hm 0).comp_smul Real.two_pi_pos.ne'
  have hFg_eq : 𝓕 g = fun y ↦ paramKernelTerm O hd L hL_pos l₀ mPow 0 zero_lt_one 0 y := by
    funext y
    rw [Real.fourier_eq, hK_eq y, quantizationKernel_def]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [g, zero_sub, inner_neg_right]
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_one_add_norm_div_pow_mul_norm_paramKernelTerm_le O hd L hL_pos l₀ hmPow 0 (n + 1)
  have hK_cont : Continuous (fun y ↦ paramKernelTerm O hd L hL_pos l₀ mPow 0 zero_lt_one 0 y) :=
    (continuous_paramKernelTerm O hd L hL_pos l₀ hmPow 0 zero_lt_one).comp
      (continuous_const.prodMk continuous_id)
  have hK_int : Integrable (fun y ↦ paramKernelTerm O hd L hL_pos l₀ mPow 0 zero_lt_one 0 y)
      volume := by
    refine ((integrable_inv_one_add_norm_pow n).const_mul C).mono' hK_cont.aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    have hb := hC zero_lt_one 0 y
    simp only [zero_sub, norm_neg, div_one, one_pow, inv_one, mul_one] at hb
    have hpos : 0 < (1 + ‖y‖) ^ (n + 1) := by positivity
    rw [le_mul_inv_iff₀ hpos, mul_comm]; exact hb
  have hFg_int : Integrable (𝓕 g) volume := by rw [hFg_eq]; exact hK_int
  have hinv := hg_int.fourier_fourierInv_eq hFg_int hg_cont.continuousAt (v := 0)
  have hlhs : 𝓕 (𝓕⁻ g) 0 = ∫ v, paramKernelTerm O hd L hL_pos l₀ mPow 0 zero_lt_one 0 v := by
    rw [Real.fourier_eq]
    have h1 : (fun s : CoordinateSpace n ↦ 𝐞 (-⟪s, (0 : CoordinateSpace n)⟫_ℝ) • 𝓕⁻ g s) =
        fun s ↦ paramKernelTerm O hd L hL_pos l₀ mPow 0 zero_lt_one 0 (-s) := by
      funext s
      rw [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, hK_eq (-s),
        quantizationKernel_eq_fourierInv, zero_sub, neg_neg]
    rw [h1, integral_neg_eq_self]
  have hrhs : g 0 = ContinuousLinearMap.id ℂ _ := by
    dsimp only [g, a]
    rw [smul_zero, PaperLib.coefficient_cutParametrixSym, chartCutoff0_fixChart_zero p,
      Complex.ofReal_one, one_smul,
      PaperLib.coefficient_parametrixSym_zero_at_zero (localCoeffCLM O O L l₀)
        (contDiff_localCoeffCLM O O L l₀) (contDiff_chartCutoff1 A l₀) d g₀
        (coefficient_localExtPrincipalInv_zero O hd L hL_pos l₀ (contDiff_chartCutoff1 A l₀)
          (chartCutoff1_mem_Icc A l₀) (hasCompactSupport_chartCutoff1 A l₀)
          (tsupport_chartCutoff1_subset A l₀)) mPow 0]
  exact ⟨hK_int, by rw [← hlhs, hinv, hrhs]⟩

/-! ### Part 2: Local Diffeomorphism Analysis and Single Fixed-Point Scaling Limit -/

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
theorem contDiffAt_fixChart_fLoc (A : FixedPtAtlas I f U) (hf : ContMDiff I I ∞ f)
    (p : {x : M // f x = x}) {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ closedBall 0 (A.fixInnerRadius p)) :
    ContDiffAt ℝ ∞ (fun z ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 z))) y := by
  let l₀ := A.fixChart p
  have hy_ball : y ∈ ball (0 : CoordinateSpace (Module.finrank ℝ E)) (2 * A.radius l₀) :=
    closedBall_subset_ball (by
      linarith [A.fixInnerRadius_pos p, A.two_mul_fixInnerRadius_le p, A.fixOuterRadius_le p,
        A.radius_pos l₀]) hy
  have htgt : ∀ z ∈ ball (0 : CoordinateSpace (Module.finrank ℝ E)) (2 * A.radius l₀),
      (modelCoordEquiv E).symm z + extChartAt I p.1 p.1 ∈ (extChartAt I p.1).target := fun z hz ↦ by
    have h := A.target_subset l₀ z (ball_subset_closedBall hz)
    rwa [A.center_fixChart p] at h
  have hsym : ContMDiffAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞
      (centeredChartSymm I p.1) y :=
    contMDiffAt_centeredChartSymm I isOpen_ball htgt hy_ball
  have hfx_ball :
      f (centeredChartSymm I p.1 y) ∈ centeredChartSymm I p.1 '' ball 0 (A.fixOuterRadius p) :=
    A.mapsTo_f_fixInner p ⟨y, hy, rfl⟩
  have hfx_src : f (centeredChartSymm I p.1 y) ∈ (extChartAt I p.1).source := by
    have h1 : f (centeredChartSymm I p.1 y) ∈ A.closedBigDom l₀ := by
      have hsub : A.fixBall p ⊆ A.closedBigDom l₀ :=
        (A.fixBall_subset_dom p).trans
          ((A.dom_subset_bigDom l₀).trans (A.bigDom_subset_closedBigDom l₀))
      apply hsub
      rw [A.fixBall_eq]
      exact hfx_ball
    have h2 := A.closedBigDom_subset_source l₀ h1
    rwa [A.center_fixChart p] at h2
  have hmap : ContMDiffAt I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) ∞ (centeredChart I p.1)
      (f (centeredChartSymm I p.1 y)) :=
    contMDiffAt_centeredChart I hfx_src
  exact ((hmap.comp _ hf.contMDiffAt).comp y hsym).contDiffAt

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
private theorem contDiffAt_fixDisp (A : FixedPtAtlas I f U) (hf : ContMDiff I I ∞ f)
    (p : {x : M // f x = x}) {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ closedBall 0 (A.fixInnerRadius p)) :
    ContDiffAt ℝ ∞ (fun z ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 z)) - z) y :=
  (contDiffAt_fixChart_fLoc A hf p hy).sub contDiffAt_id

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [IsManifold I ∞ M] in
private theorem fixDisp_zero (p : {x : M // f x = x}) :
    centeredChart I p.1
      (f (centeredChartSymm I p.1 (0 : CoordinateSpace (Module.finrank ℝ E)))) - 0 = 0 := by
  rw [sub_zero, centeredChartSymm_zero, p.2, centeredChart_self]

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [IsManifold I ∞ M] in
private theorem injOn_fixDisp (A : FixedPtAtlas I f U) (p : {x : M // f x = x}) :
    InjOn (fun z : CoordinateSpace (Module.finrank ℝ E) ↦
      centeredChart I p.1 (f (centeredChartSymm I p.1 z)) - z)
      (closedBall 0 (A.fixInnerRadius p)) := by
  intro u hu v hv hEq
  dsimp only at hEq
  have hle := A.fixDisp_lower p u hu v hv
  rw [hEq, sub_self, norm_zero] at hle
  have h0 : ‖u - v‖ ≤ 0 := nonpos_of_mul_nonpos_right hle (A.fixSlope_pos p)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
private theorem isOpen_fixDisp_image (A : FixedPtAtlas I f U) (hf : ContMDiff I I ∞ f)
    (p : {x : M // f x = x}) :
    IsOpen ((fun z : CoordinateSpace (Module.finrank ℝ E) ↦
      centeredChart I p.1 (f (centeredChartSymm I p.1 z)) - z) '' ball 0 (A.fixInnerRadius p)) := by
  let disp : CoordinateSpace (Module.finrank ℝ E) → CoordinateSpace (Module.finrank ℝ E) :=
    fun z ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 z)) - z
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨y, hy, rfl⟩
  have hcd := contDiffAt_fixDisp A hf p (ball_subset_closedBall hy)
  have hdet : (fderiv ℝ disp y).det ≠ 0 := A.fixDisp_det_ne_zero p y (ball_subset_closedBall hy)
  let e : CoordinateSpace (Module.finrank ℝ E) ≃L[ℝ] CoordinateSpace (Module.finrank ℝ E) :=
    (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)).toContinuousLinearEquiv
  have he_coe : (e : CoordinateSpace (Module.finrank ℝ E) →L[ℝ]
      CoordinateSpace (Module.finrank ℝ E)) = fderiv ℝ disp y :=
    ContinuousLinearMap.ext fun v ↦ LinearMap.equivOfIsUnitDet_apply _ v
  have hstrict : HasStrictFDerivAt disp (e : CoordinateSpace (Module.finrank ℝ E) →L[ℝ]
      CoordinateSpace (Module.finrank ℝ E)) y := by
    rw [he_coe]
    exact hcd.hasStrictFDerivAt_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hmap := hstrict.map_nhds_eq_of_equiv
  rw [← hmap]
  exact Filter.image_mem_map (isOpen_ball.mem_nhds hy)

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
private theorem exists_abs_det_fderiv_fixDisp_lower (A : FixedPtAtlas I f U)
    (hf : ContMDiff I I ∞ f) (p : {x : M // f x = x}) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
      (A.fixInnerRadius p),
      c ≤ |(fderiv ℝ
        (fun z ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 z)) - z) y).det| := by
  let disp : CoordinateSpace (Module.finrank ℝ E) → CoordinateSpace (Module.finrank ℝ E) :=
    fun z ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 z)) - z
  have hcont : ContinuousOn (fun y ↦ |(fderiv ℝ disp y).det|)
      (closedBall 0 (A.fixInnerRadius p)) := fun y hy ↦
    ((contDiff_clm_det (n := Module.finrank ℝ E)).continuous.abs.continuousAt.comp
      ((contDiffAt_fixDisp A hf p hy).continuousAt_fderiv
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))).continuousWithinAt
  have hne : (closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
      (A.fixInnerRadius p)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (A.fixInnerRadius_pos p).le⟩
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn hne hcont
  refine ⟨|(fderiv ℝ disp y₀).det|, abs_pos.mpr (A.fixDisp_det_ne_zero p y₀ hy₀),
    fun y hy ↦ isMinOn_iff.mp hmin y hy⟩

omit [CompactSpace M] [T2Space M] in
private theorem abs_det_fderiv_fixDisp_zero (A : FixedPtAtlas I f U) (hf : ContMDiff I I ∞ f)
    (p : {x : M // f x = x}) :
    |(fderiv ℝ (fun z : CoordinateSpace (Module.finrank ℝ E) ↦
        centeredChart I p.1 (f (centeredChartSymm I p.1 z)) - z) 0).det| =
      |localLefschetzDet I f p| := by
  let n := Module.finrank ℝ E
  have hfloc : DifferentiableAt ℝ (fun z : CoordinateSpace n ↦
      centeredChart I p.1 (f (centeredChartSymm I p.1 z))) 0 :=
    (contDiffAt_fixChart_fLoc A hf p (Metric.mem_closedBall_self (A.fixInnerRadius_pos p).le)
      ).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hfderiv : fderiv ℝ (fun z : CoordinateSpace n ↦
        centeredChart I p.1 (f (centeredChartSymm I p.1 z)) - z) 0 =
      -(ContinuousLinearMap.id ℝ (CoordinateSpace n) -
        fderiv ℝ (fun z ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 z))) 0) := by
    rw [show (fun z : CoordinateSpace n ↦
        centeredChart I p.1 (f (centeredChartSymm I p.1 z)) - z) =
      (fun z ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 z))) - id from rfl,
    fderiv_sub hfloc differentiableAt_id, fderiv_id, neg_sub]
  rw [hfderiv, FixedPtAtlas.localLefschetzDet_eq_fixChart_det hf p]
  let T : CoordinateSpace n →L[ℝ] CoordinateSpace n :=
    ContinuousLinearMap.id ℝ (CoordinateSpace n) -
      fderiv ℝ (fun z ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 z))) 0
  change |(-T).det| = |T.det|
  have hneg : (-T).det = (-1 : ℝ) ^ n * T.det := by
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b]
    have hm : LinearMap.toMatrix b b (-T).toLinearMap =
        -(LinearMap.toMatrix b b T.toLinearMap) := map_neg _ _
    rw [hm, Matrix.det_neg, Fintype.card_fin]
  rw [hneg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Exact change-of-variables rewriting of a single `(k, l)` localized parametrix kernel double
integral near a fixed point `p`. -/
private theorem fixChart_term_integral_eq_scaled (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hf : ContMDiff I I ∞ f)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x)
    {mPow : ℕ}
    (p : {x : M // f x = x}) (k l : ℕ) {ε : ℝ} (hε : 0 < ε)
    (inv_disp : CoordinateSpace (Module.finrank ℝ E) → CoordinateSpace (Module.finrank ℝ E))
    (hinv_left : ∀ y ∈ ball (0 : CoordinateSpace (Module.finrank ℝ E)) (A.fixInnerRadius p),
      inv_disp (centeredChart I p.1 (f (centeredChartSymm I p.1 y)) - y) = y) :
    let l₀ := A.fixChart p
    let n := Module.finrank ℝ E
    let f_loc : CoordinateSpace n → CoordinateSpace n :=
      fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y))
    let disp : CoordinateSpace n → CoordinateSpace n := fun y ↦ f_loc y - y
    let W_p : Set (CoordinateSpace n) := disp '' ball 0 (A.fixInnerRadius p)
    let Kk := paramKernelTerm O hd L hL_pos l₀ mPow k zero_lt_one
    let Kl := paramKernelTerm O hd L hL_pos l₀ mPow l zero_lt_one
    (∫ y in ball 0 (A.fixInnerRadius p), ∫ w in ball 0 (A.fixOuterRadius p),
        traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
          (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
            paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
            (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint)) =
      ∫ u : CoordinateSpace n, ∫ v : CoordinateSpace n,
        W_p.indicator (fun u' ↦
          let y := inv_disp u'
          (ball 0 (A.fixOuterRadius p)).indicator (fun _ ↦
            (|(fderiv ℝ disp y).det|⁻¹ : ℝ) •
              traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
                (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                  Kk (f_loc y) (f_loc y - (u - v)) ∘L
                  (Kl y (y + v)).adjoint))
            (y + ε • v))
          (ε • u) := by
  intro l₀ n f_loc disp W_p Kk Kl
  have hscale : ∀ (j : ℕ) (x w : CoordinateSpace n),
      paramKernelTerm O hd L hL_pos l₀ mPow j hε x w =
        (ε ^ n)⁻¹ • paramKernelTerm O hd L hL_pos l₀ mPow j zero_lt_one x
          (x - ε⁻¹ • (x - w)) := by
    intro j x w
    let a := PaperLib.cutParametrixSym (localCoeffCLM O O L l₀)
      (contDiff_localCoeffCLM O O L l₀) (contDiff_chartCutoff1 A l₀) d
      (localExtPrincipalInv O hd L hL_pos l₀ (contDiff_chartCutoff1 A l₀)
        (chartCutoff1_mem_Icc A l₀) (hasCompactSupport_chartCutoff1 A l₀)
        (tsupport_chartCutoff1_subset A l₀))
      (contDiff_chartCutoff0 A l₀) mPow j
    rw [paramKernelTerm_eq, paramKernelTerm_eq]
    have hsf : ∀ {r : ℝ} (hr : 0 < r),
        (a.scaleFreq hr).coefficient = fun q ↦ a.coefficient (q.1, r • q.2) :=
      fun _ ↦ funext fun q ↦ Symbol.coefficient_scaleFreq a _ q.1 q.2
    have h2 : (fun q : CoordinateSpace n × CoordinateSpace n ↦ a.coefficient (q.1, (1 : ℝ) • q.2)) =
        a.coefficient := funext fun q ↦ by simp
    change quantizationKernel (a.scaleFreq hε).coefficient x w =
      (ε ^ n)⁻¹ • quantizationKernel (a.scaleFreq zero_lt_one).coefficient x (x - ε⁻¹ • (x - w))
    rw [hsf hε, hsf zero_lt_one, h2]
    exact Symbol.quantizationKernel_scaleFreq_eq a.coefficient hε x w
  have hinner : ∀ y : CoordinateSpace n,
      (∫ w in ball 0 (A.fixOuterRadius p),
          traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
            (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
              paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
              (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint)) =
        (ε ^ n)⁻¹ • ∫ v : CoordinateSpace n,
          (ball 0 (A.fixOuterRadius p)).indicator (fun w ↦
            traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
              (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                Kk (f_loc y) (f_loc y - (ε⁻¹ • disp y - v)) ∘L
                (Kl y (y + v)).adjoint))
            (y + ε • v) := by
    intro y
    rw [← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self _ y]
    have hsm := Measure.integral_comp_smul_of_nonneg (volume : Measure (CoordinateSpace n))
      (fun t ↦ (ball 0 (A.fixOuterRadius p)).indicator (fun w ↦
        traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
          (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
            paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
            (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint)) (y + t))
      ε (hR := hε.le)
    rw [finrank_euclideanSpace_fin] at hsm
    have hsm' : (∫ t : CoordinateSpace n, (ball 0 (A.fixOuterRadius p)).indicator (fun w ↦
          traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
            (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
              paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
              (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint)) (y + t)) =
        (ε ^ n) • ∫ v : CoordinateSpace n, (ball 0 (A.fixOuterRadius p)).indicator (fun w ↦
          traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
            (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
              paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
              (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint)) (y + ε • v) := by
      have hpos : ε ^ n ≠ 0 := pow_ne_zero _ hε.ne'
      rw [hsm, smul_smul, mul_inv_cancel₀ hpos, one_smul]
    rw [hsm', ← integral_smul]
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    by_cases hw : y + ε • v ∈ ball 0 (A.fixOuterRadius p)
    · dsimp only
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw,
        hscale k (f_loc y) (y + ε • v), hscale l y (y + ε • v)]
      have harg1 : f_loc y - ε⁻¹ • (f_loc y - (y + ε • v)) = f_loc y - (ε⁻¹ • disp y - v) := by
        have hsub : f_loc y - (y + ε • v) = disp y - ε • v := by dsimp only [disp]; abel
        rw [hsub, smul_sub, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      have harg2 : y - ε⁻¹ • (y - (y + ε • v)) = y + v := by
        have hsub : y - (y + ε • v) = -(ε • v) := by abel
        rw [hsub, smul_neg, smul_smul, inv_mul_cancel₀ hε.ne', one_smul, sub_neg_eq_add]
      rw [harg1, harg2]
      have hpos : ε ^ n ≠ 0 := pow_ne_zero _ hε.ne'
      have hadj_sm : (((ε ^ n)⁻¹ : ℝ) • Kl y (y + v)).adjoint =
          ((ε ^ n)⁻¹ : ℝ) • (Kl y (y + v)).adjoint := by
        simpa only [adjointRealCLM_apply] using map_smul (adjointRealCLM (Module.finrank ℝ F)) _ _
      rw [hadj_sm, comp_smul, smul_comp, comp_smul, comp_smul, map_smul_of_tower,
        map_smul_of_tower, smul_smul, mul_inv_cancel₀ hpos, one_smul]
    · simp only [Set.indicator_of_notMem hw, smul_zero]
  have houter : (∫ y in ball 0 (A.fixInnerRadius p),
        (ε ^ n)⁻¹ • ∫ v : CoordinateSpace n,
          (ball 0 (A.fixOuterRadius p)).indicator (fun w ↦
            traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
              (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                Kk (f_loc y) (f_loc y - (ε⁻¹ • disp y - v)) ∘L
                (Kl y (y + v)).adjoint))
            (y + ε • v)) =
      ∫ u' in W_p,
        (|(fderiv ℝ disp (inv_disp u')).det|⁻¹ : ℝ) •
          ((ε ^ n)⁻¹ • ∫ v : CoordinateSpace n,
            (ball 0 (A.fixOuterRadius p)).indicator (fun w ↦
              traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
                (liftMatCLM O φ l₀ l₀ (A.csymm l₀ (inv_disp u')) ∘L
                  Kk (f_loc (inv_disp u')) (f_loc (inv_disp u') - (ε⁻¹ • u' - v)) ∘L
                  (Kl (inv_disp u') (inv_disp u' + v)).adjoint))
              (inv_disp u' + ε • v)) := by
    symm
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      (fun y hy ↦ ((contDiffAt_fixDisp A hf p (ball_subset_closedBall hy)).differentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt.hasFDerivWithinAt)
      ((injOn_fixDisp A p).mono ball_subset_closedBall)]
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    rw [hinv_left y hy, smul_smul,
      mul_inv_cancel₀ (abs_ne_zero.mpr (A.fixDisp_det_ne_zero p y (ball_subset_closedBall hy))),
      one_smul]
  have hstep1 : (∫ y in ball 0 (A.fixInnerRadius p), ∫ w in ball 0 (A.fixOuterRadius p),
        traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
          (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
            paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
            (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint)) =
      ∫ y in ball 0 (A.fixInnerRadius p),
        (ε ^ n)⁻¹ • ∫ v : CoordinateSpace n,
          (ball 0 (A.fixOuterRadius p)).indicator (fun w ↦
            traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
              (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                Kk (f_loc y) (f_loc y - (ε⁻¹ • disp y - v)) ∘L
                (Kl y (y + v)).adjoint))
            (y + ε • v) :=
    setIntegral_congr_fun measurableSet_ball fun y _ ↦ hinner y
  rw [hstep1, houter, ← integral_indicator (isOpen_fixDisp_image A hf p).measurableSet]
  have hsm_u := Measure.integral_comp_smul_of_nonneg (volume : Measure (CoordinateSpace n))
    (fun u' ↦ W_p.indicator (fun u' ↦
      (|(fderiv ℝ disp (inv_disp u')).det|⁻¹ : ℝ) •
        ((ε ^ n)⁻¹ • ∫ v : CoordinateSpace n,
          (ball 0 (A.fixOuterRadius p)).indicator (fun w ↦
            traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
              (liftMatCLM O φ l₀ l₀ (A.csymm l₀ (inv_disp u')) ∘L
                Kk (f_loc (inv_disp u')) (f_loc (inv_disp u') - (ε⁻¹ • u' - v)) ∘L
                (Kl (inv_disp u') (inv_disp u' + v)).adjoint))
            (inv_disp u' + ε • v))) u')
    ε (hR := hε.le)
  rw [finrank_euclideanSpace_fin] at hsm_u
  have hpos : ε ^ n ≠ 0 := pow_ne_zero _ hε.ne'
  have hsm_u' : (∫ u' : CoordinateSpace n, W_p.indicator (fun u' ↦
      (|(fderiv ℝ disp (inv_disp u')).det|⁻¹ : ℝ) •
        ((ε ^ n)⁻¹ • ∫ v : CoordinateSpace n,
          (ball 0 (A.fixOuterRadius p)).indicator (fun w ↦
            traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
              (liftMatCLM O φ l₀ l₀ (A.csymm l₀ (inv_disp u')) ∘L
                Kk (f_loc (inv_disp u')) (f_loc (inv_disp u') - (ε⁻¹ • u' - v)) ∘L
                (Kl (inv_disp u') (inv_disp u' + v)).adjoint))
            (inv_disp u' + ε • v))) u') =
      (ε ^ n) • ∫ u : CoordinateSpace n, W_p.indicator (fun u' ↦
        (|(fderiv ℝ disp (inv_disp u')).det|⁻¹ : ℝ) •
          ((ε ^ n)⁻¹ • ∫ v : CoordinateSpace n,
            (ball 0 (A.fixOuterRadius p)).indicator (fun w ↦
              traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
                (liftMatCLM O φ l₀ l₀ (A.csymm l₀ (inv_disp u')) ∘L
                  Kk (f_loc (inv_disp u')) (f_loc (inv_disp u') - (ε⁻¹ • u' - v)) ∘L
                  (Kl (inv_disp u') (inv_disp u' + v)).adjoint))
              (inv_disp u' + ε • v))) (ε • u) := by
    rw [hsm_u, smul_smul, mul_inv_cancel₀ hpos, one_smul]
  rw [hsm_u', ← integral_smul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  by_cases hu : ε • u ∈ W_p
  · simp only [Set.indicator_of_mem hu]
    rw [smul_comm (ε ^ n), smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hpos, mul_one,
      ← integral_smul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    by_cases hv : inv_disp (ε • u) + ε • v ∈ ball 0 (A.fixOuterRadius p)
    · simp only [Set.indicator_of_mem hv, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    · simp only [Set.indicator_of_notMem hv, smul_zero]
  · simp only [Set.indicator_of_notMem hu, smul_zero, integral_zero]

private theorem fixChart_localParametrix_eq_sum (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hf : ContMDiff I I ∞ f) (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x)
    {mPow : ℕ} (hmPow : Module.finrank ℝ E < 2 * d * mPow) (N : ℕ)
    (p : {x : M // f x = x}) {ε : ℝ} (hε : 0 < ε)
    (hlift_contOn : ContinuousOn
      (fun y ↦ liftMatCLM O φ (A.fixChart p) (A.fixChart p) (A.csymm (A.fixChart p) y))
      (closedBall 0 (A.fixInnerRadius p))) :
    let l₀ := A.fixChart p
    let f_loc : CoordinateSpace (Module.finrank ℝ E) → CoordinateSpace (Module.finrank ℝ E) :=
      fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y))
    let r := Module.finrank ℝ F
    (∫ y in ball 0 (A.fixInnerRadius p),
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r))
        ((liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
          ∫ w in ball 0 (A.fixOuterRadius p),
            paramKernel O hd L hL_pos l₀ mPow N hε (f_loc y) w ∘L
              (paramKernel O hd L hL_pos l₀ mPow N hε y w).adjoint).toLinearMap)) =
    ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
      ((ε : ℂ) ^ (k + l)) *
        ∫ y in ball 0 (A.fixInnerRadius p), ∫ w in ball 0 (A.fixOuterRadius p),
          traceCLM ℂ (EuclideanSpace ℂ (Fin r))
            (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
              paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
              (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint) := by
  intro l₀ f_loc r
  let n : ℕ := Module.finrank ℝ E
  let trF := traceCLM ℂ (EuclideanSpace ℂ (Fin r))
  have hfloc_cont : ContinuousOn f_loc (closedBall 0 (A.fixInnerRadius p)) := fun y hy ↦
    (contDiffAt_fixChart_fLoc A hf p hy).continuousAt.continuousWithinAt
  have hterm_cont : ∀ k l : ℕ, ContinuousOn (fun q : CoordinateSpace n × CoordinateSpace n ↦
      trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ q.1) ∘L
        paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc q.1) q.2 ∘L
        (paramKernelTerm O hd L hL_pos l₀ mPow l hε q.1 q.2).adjoint))
      (closedBall 0 (A.fixInnerRadius p) ×ˢ closedBall 0 (A.fixOuterRadius p)) := by
    intro k l
    have hc1 : ContinuousOn (fun q : CoordinateSpace n × CoordinateSpace n ↦
        liftMatCLM O φ l₀ l₀ (A.csymm l₀ q.1))
        (closedBall 0 (A.fixInnerRadius p) ×ˢ closedBall 0 (A.fixOuterRadius p)) :=
      hlift_contOn.comp continuousOn_fst fun q hq ↦ hq.1
    have hfloc_fst : ContinuousOn (fun q : CoordinateSpace n × CoordinateSpace n ↦ f_loc q.1)
        (closedBall 0 (A.fixInnerRadius p) ×ˢ closedBall 0 (A.fixOuterRadius p)) :=
      hfloc_cont.comp continuousOn_fst fun q hq ↦ hq.1
    have hc2 : ContinuousOn (fun q : CoordinateSpace n × CoordinateSpace n ↦
        paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc q.1) q.2)
        (closedBall 0 (A.fixInnerRadius p) ×ˢ closedBall 0 (A.fixOuterRadius p)) :=
      (continuous_paramKernelTerm O hd L hL_pos l₀ hmPow k hε).comp_continuousOn
        (hfloc_fst.prodMk continuousOn_snd)
    have hc3 : ContinuousOn (fun q : CoordinateSpace n × CoordinateSpace n ↦
        (paramKernelTerm O hd L hL_pos l₀ mPow l hε q.1 q.2).adjoint)
        (closedBall 0 (A.fixInnerRadius p) ×ˢ closedBall 0 (A.fixOuterRadius p)) :=
      ContinuousLinearMap.adjoint.continuous.comp_continuousOn
        (continuous_paramKernelTerm O hd L hL_pos l₀ hmPow l hε).continuousOn
    let E_F := EuclideanSpace ℂ (Fin r)
    have h23 :=
      ((ContinuousLinearMap.compL ℂ E_F E_F E_F).continuous.comp_continuousOn hc2).clm_apply hc3
    have h123 :=
      ((ContinuousLinearMap.compL ℂ E_F E_F E_F).continuous.comp_continuousOn hc1).clm_apply h23
    exact trF.continuous.comp_continuousOn h123
  have hterm_int_w : ∀ (k l : ℕ) {y : CoordinateSpace n},
      y ∈ ball 0 (A.fixInnerRadius p) →
      IntegrableOn (fun w ↦
        paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
          (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint)
        (ball 0 (A.fixOuterRadius p)) volume := by
    intro k l y _
    let E_F := EuclideanSpace ℂ (Fin r)
    have hcont : Continuous (fun w ↦
        paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
          (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint) :=
      ((ContinuousLinearMap.compL ℂ E_F E_F E_F).continuous.comp
        ((continuous_paramKernelTerm O hd L hL_pos l₀ hmPow k hε).comp
          (continuous_const.prodMk continuous_id))).clm_apply
        (ContinuousLinearMap.adjoint.continuous.comp
          ((continuous_paramKernelTerm O hd L hL_pos l₀ hmPow l hε).comp
            (continuous_const.prodMk continuous_id)))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hpt : ∀ y ∈ ball 0 (A.fixInnerRadius p),
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r))
        ((liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
          ∫ w in ball 0 (A.fixOuterRadius p),
            paramKernel O hd L hL_pos l₀ mPow N hε (f_loc y) w ∘L
              (paramKernel O hd L hL_pos l₀ mPow N hε y w).adjoint).toLinearMap) =
      ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        ((ε : ℂ) ^ (k + l)) *
          ∫ w in ball 0 (A.fixOuterRadius p),
            trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
              paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
              (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint) := by
    intro y hy
    rw [← traceCLM_apply]
    have hsum_w : (fun w ↦ paramKernel O hd L hL_pos l₀ mPow N hε (f_loc y) w ∘L
          (paramKernel O hd L hL_pos l₀ mPow N hε y w).adjoint) =
        fun w ↦ ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          ((ε : ℂ) ^ (k + l)) •
            (paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
              (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint) := by
      funext w
      simp_rw [paramKernel_eq_sum]
      rw [map_sum]
      have hcomp_sum : ∀ (A' : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
          (s : Finset ℕ) (B' : ℕ → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)),
          A' ∘L (∑ j ∈ s, B' j) = ∑ j ∈ s, A' ∘L B' j := fun A' s B' ↦
        ContinuousLinearMap.ext fun v ↦ by simp [map_sum]
      have hsum_comp : ∀ (s : Finset ℕ)
          (A' : ℕ → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
          (B' : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)),
          (∑ j ∈ s, A' j) ∘L B' = ∑ j ∈ s, A' j ∘L B' := fun s A' B' ↦
        ContinuousLinearMap.ext fun v ↦ by simp
      rw [hsum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcomp_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smulₛₗ, map_pow, Complex.conj_ofReal, smul_comp, comp_smul, smul_smul, pow_add]
    rw [hsum_w, integral_finsetSum]
    · have hcomp_sum_M : ∀ (s : Finset ℕ)
          (B' : ℕ → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)),
          liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L (∑ j ∈ s, B' j) =
            ∑ j ∈ s, liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L B' j := fun s B' ↦
        ContinuousLinearMap.ext fun v ↦ by simp [map_sum]
      rw [hcomp_sum_M, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum]
      · rw [hcomp_sum_M, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [integral_smul, comp_smul, map_smul, smul_eq_mul]
        congr 1
        let E_F := EuclideanSpace ℂ (Fin r)
        let L_tr : (E_F →L[ℂ] E_F) →L[ℂ] ℂ :=
          trF.comp (ContinuousLinearMap.compL ℂ E_F E_F E_F (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y)))
        exact (L_tr.integral_comp_comm (hterm_int_w k l hy)).symm
      · intro l _
        exact (hterm_int_w k l hy).smul ((ε : ℂ) ^ (k + l))
    · intro k _
      exact integrable_finsetSum _ fun l _ ↦ (hterm_int_w k l hy).smul ((ε : ℂ) ^ (k + l))
  have hterm_int_y : ∀ k l, IntegrableOn (fun y ↦ ∫ w in ball 0 (A.fixOuterRadius p),
      trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
        paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc y) w ∘L
        (paramKernelTerm O hd L hL_pos l₀ mPow l hε y w).adjoint))
      (ball 0 (A.fixInnerRadius p)) volume := by
    intro k l
    have hprod_int : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
        trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ q.1) ∘L
          paramKernelTerm O hd L hL_pos l₀ mPow k hε (f_loc q.1) q.2 ∘L
          (paramKernelTerm O hd L hL_pos l₀ mPow l hε q.1 q.2).adjoint))
        ((volume.restrict (ball 0 (A.fixInnerRadius p))).prod
          (volume.restrict (ball 0 (A.fixOuterRadius p)))) := by
      rw [Measure.prod_restrict]
      exact ((hterm_cont k l).integrableOn_compact
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).mono_set
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
    exact hprod_int.integral_prod_left
  rw [setIntegral_congr_fun measurableSet_ball hpt, integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ (hterm_int_y k l).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  · intro k _
    exact integrable_finsetSum _ fun l _ ↦ (hterm_int_y k l).const_mul _

private theorem aestronglyMeasurable_scaled_term_kernel (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hf : ContMDiff I I ∞ f) (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x)
    {mPow : ℕ} (hmPow : Module.finrank ℝ E < 2 * d * mPow)
    (p : {x : M // f x = x}) (k l : ℕ) (ε : ℝ)
    (inv_disp : CoordinateSpace (Module.finrank ℝ E) → CoordinateSpace (Module.finrank ℝ E))
    (hinv_mem : ∀ {w : CoordinateSpace (Module.finrank ℝ E)},
      w ∈ (fun z ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 z)) - z) ''
        ball 0 (A.fixInnerRadius p) →
      inv_disp w ∈ ball 0 (A.fixInnerRadius p))
    (hinv_contOn : ContinuousOn inv_disp
      ((fun z ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 z)) - z) ''
        ball 0 (A.fixInnerRadius p)))
    (hlift_contOn : ContinuousOn
      (fun y ↦ liftMatCLM O φ (A.fixChart p) (A.fixChart p) (A.csymm (A.fixChart p) y))
      (closedBall 0 (A.fixInnerRadius p))) :
    let l₀ := A.fixChart p
    let n := Module.finrank ℝ E
    let f_loc : CoordinateSpace n → CoordinateSpace n :=
      fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y))
    let disp : CoordinateSpace n → CoordinateSpace n := fun y ↦ f_loc y - y
    let W_p : Set (CoordinateSpace n) := disp '' ball 0 (A.fixInnerRadius p)
    let Kk := paramKernelTerm O hd L hL_pos l₀ mPow k zero_lt_one
    let Kl := paramKernelTerm O hd L hL_pos l₀ mPow l zero_lt_one
    AEStronglyMeasurable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      W_p.indicator (fun u' ↦
        let y := inv_disp u'
        (ball 0 (A.fixOuterRadius p)).indicator (fun _ ↦
          (|(fderiv ℝ disp y).det|⁻¹ : ℝ) •
            traceCLM ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
              (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                Kk (f_loc y) (f_loc y - (q.1 - q.2)) ∘L
                (Kl y (y + q.2)).adjoint))
          (y + ε • q.2))
        (ε • q.1)) volume := by
  intro l₀ n f_loc disp W_p Kk Kl
  let r := Module.finrank ℝ F
  let E_F := EuclideanSpace ℂ (Fin r)
  let trF := traceCLM ℂ E_F
  have hW_open : IsOpen W_p := isOpen_fixDisp_image A hf p
  let Sε : Set (CoordinateSpace n × CoordinateSpace n) :=
    {q | ε • q.1 ∈ W_p ∧ inv_disp (ε • q.1) + ε • q.2 ∈ ball 0 (A.fixOuterRadius p)}
  have hε1_cont : Continuous (fun q' : CoordinateSpace n × CoordinateSpace n ↦ ε • q'.1) :=
    (continuous_const_smul ε).comp continuous_fst
  have hε2_cont : Continuous (fun q' : CoordinateSpace n × CoordinateSpace n ↦ ε • q'.2) :=
    (continuous_const_smul ε).comp continuous_snd
  have hSε_open : IsOpen Sε := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq1, hq2⟩
    have h1 : {q' : CoordinateSpace n × CoordinateSpace n | ε • q'.1 ∈ W_p} ∈ 𝓝 q :=
      hε1_cont.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hq1)
    have hinv_at : ContinuousAt (fun q' : CoordinateSpace n × CoordinateSpace n ↦
        inv_disp (ε • q'.1) + ε • q'.2) q :=
      (ContinuousAt.comp (g := inv_disp)
        (f := fun q' : CoordinateSpace n × CoordinateSpace n ↦ ε • q'.1)
        (hinv_contOn.continuousAt (hW_open.mem_nhds hq1))
        hε1_cont.continuousAt).add hε2_cont.continuousAt
    have h2 : {q' : CoordinateSpace n × CoordinateSpace n |
        inv_disp (ε • q'.1) + ε • q'.2 ∈ ball 0 (A.fixOuterRadius p)} ∈ 𝓝 q :=
      hinv_at.preimage_mem_nhds (isOpen_ball.mem_nhds hq2)
    exact Filter.inter_mem h1 h2
  have hΦ_ind : (fun q : CoordinateSpace n × CoordinateSpace n ↦
        W_p.indicator (fun u' ↦
          let y := inv_disp u'
          (ball 0 (A.fixOuterRadius p)).indicator (fun _ ↦
            (|(fderiv ℝ disp y).det|⁻¹ : ℝ) •
              trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                Kk (f_loc y) (f_loc y - (q.1 - q.2)) ∘L (Kl y (y + q.2)).adjoint))
            (y + ε • q.2))
          (ε • q.1)) =
      Sε.indicator (fun q ↦
        let y := inv_disp (ε • q.1)
        (|(fderiv ℝ disp y).det|⁻¹ : ℝ) •
          trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
            Kk (f_loc y) (f_loc y - (q.1 - q.2)) ∘L (Kl y (y + q.2)).adjoint)) := by
    funext q
    by_cases hq : q ∈ Sε
    · simp only [Set.indicator_of_mem hq, Set.indicator_of_mem hq.1, Set.indicator_of_mem hq.2]
    · rw [Set.indicator_of_notMem hq]
      by_cases h1 : ε • q.1 ∈ W_p
      · have h2 : inv_disp (ε • q.1) + ε • q.2 ∉ ball 0 (A.fixOuterRadius p) :=
          fun h ↦ hq ⟨h1, h⟩
        simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
      · simp only [Set.indicator_of_notMem h1]
  have hΦ_contOn : ContinuousOn (fun q : CoordinateSpace n × CoordinateSpace n ↦
      let y := inv_disp (ε • q.1)
      (|(fderiv ℝ disp y).det|⁻¹ : ℝ) •
        trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
          Kk (f_loc y) (f_loc y - (q.1 - q.2)) ∘L (Kl y (y + q.2)).adjoint)) Sε := by
    intro q hq
    let yfun : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n :=
      fun q' ↦ inv_disp (ε • q'.1)
    have hy_at : ContinuousAt yfun q :=
      ContinuousAt.comp (g := inv_disp)
        (f := fun q' : CoordinateSpace n × CoordinateSpace n ↦ ε • q'.1)
        (hinv_contOn.continuousAt (hW_open.mem_nhds hq.1)) hε1_cont.continuousAt
    have hy_cl : yfun q ∈ closedBall 0 (A.fixInnerRadius p) :=
      ball_subset_closedBall (hinv_mem hq.1)
    have hfloc_at : ContinuousAt (fun q' ↦ f_loc (yfun q')) q :=
      ContinuousAt.comp (g := f_loc) (f := yfun)
        (contDiffAt_fixChart_fLoc A hf p hy_cl).continuousAt hy_at
    have hdet_at : ContinuousAt (fun q' ↦ |(fderiv ℝ disp (yfun q')).det|⁻¹) q :=
      (ContinuousAt.comp (g := fun y ↦ |(fderiv ℝ disp y).det|) (f := yfun)
        ((contDiff_clm_det (n := n)).continuous.abs.continuousAt.comp
          ((contDiffAt_fixDisp A hf p hy_cl).continuousAt_fderiv
            (by simp : (∞ : WithTop ℕ∞) ≠ 0)))
        hy_at).inv₀ (abs_ne_zero.mpr (A.fixDisp_det_ne_zero p _ hy_cl))
    have hlift_at : ContinuousAt (fun q' ↦ liftMatCLM O φ l₀ l₀ (A.csymm l₀ (yfun q'))) q :=
      ContinuousAt.comp (g := fun y ↦ liftMatCLM O φ l₀ l₀ (A.csymm l₀ y)) (f := yfun)
        (hlift_contOn.continuousAt
          (Filter.mem_of_superset (isOpen_ball.mem_nhds (hinv_mem hq.1))
            ball_subset_closedBall))
        hy_at
    have hKk_at : ContinuousAt (fun q' ↦
        Kk (f_loc (yfun q')) (f_loc (yfun q') - (q'.1 - q'.2))) q :=
      ContinuousAt.comp (g := fun z : CoordinateSpace n × CoordinateSpace n ↦ Kk z.1 z.2)
        (f := fun q' ↦ (f_loc (yfun q'), f_loc (yfun q') - (q'.1 - q'.2)))
        (continuous_paramKernelTerm O hd L hL_pos l₀ hmPow k zero_lt_one).continuousAt
        (hfloc_at.prodMk (hfloc_at.sub (continuous_fst.sub continuous_snd).continuousAt))
    have hKl_at : ContinuousAt (fun q' ↦ (Kl (yfun q') (yfun q' + q'.2)).adjoint) q :=
      ContinuousAt.comp (g := ContinuousLinearMap.adjoint)
        (f := fun q' ↦ Kl (yfun q') (yfun q' + q'.2))
        ContinuousLinearMap.adjoint.continuous.continuousAt
        (ContinuousAt.comp (g := fun z : CoordinateSpace n × CoordinateSpace n ↦ Kl z.1 z.2)
          (f := fun q' ↦ (yfun q', yfun q' + q'.2))
          (continuous_paramKernelTerm O hd L hL_pos l₀ hmPow l zero_lt_one).continuousAt
          (hy_at.prodMk (hy_at.add continuous_snd.continuousAt)))
    have h23_at : ContinuousAt (fun q' ↦
        Kk (f_loc (yfun q')) (f_loc (yfun q') - (q'.1 - q'.2)) ∘L
        (Kl (yfun q') (yfun q' + q'.2)).adjoint) q :=
      ((ContinuousLinearMap.compL ℂ E_F E_F E_F).continuous.continuousAt.comp
        hKk_at).clm_apply hKl_at
    have hcomp_at : ContinuousAt (fun q' ↦
        liftMatCLM O φ l₀ l₀ (A.csymm l₀ (yfun q')) ∘L
        Kk (f_loc (yfun q')) (f_loc (yfun q') - (q'.1 - q'.2)) ∘L
        (Kl (yfun q') (yfun q' + q'.2)).adjoint) q :=
      ((ContinuousLinearMap.compL ℂ E_F E_F E_F).continuous.continuousAt.comp
        hlift_at).clm_apply h23_at
    exact (hdet_at.smul (ContinuousAt.comp (g := trF) trF.continuous.continuousAt
      hcomp_at)).continuousWithinAt
  rw [hΦ_ind]
  exact (aestronglyMeasurable_indicator_iff hSε_open.measurableSet).mpr
    (hΦ_contOn.aestronglyMeasurable hSε_open.measurableSet)

/-- **Single fixed-point small-`ε` limit**: the localized parametrix trace integral around a fixed
point `p` converges along `ε → 0⁺` to
`((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) / |localLefschetzDet I f p| : ℝ) : ℂ)`. -/
theorem tendsto_fixChart_localParametrix_integral (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : ContMDiff I I ∞ f)
    {mPow : ℕ} (hmPow : Module.finrank ℝ E < 2 * d * mPow) (N : ℕ)
    (p : {x : M // f x = x}) :
    let l₀ := A.fixChart p
    let f_loc : CoordinateSpace (Module.finrank ℝ E) → CoordinateSpace (Module.finrank ℝ E) :=
      fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y))
    let lPos : Filter {ε : ℝ // 0 < ε} := Filter.comap Subtype.val (𝓝[>] 0)
    Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
      ∫ y in ball 0 (A.fixInnerRadius p),
        LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
          ((liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
            ∫ w in ball 0 (A.fixOuterRadius p),
              paramKernel O hd L hL_pos l₀ mPow N ε.2 (f_loc y) w ∘L
                (paramKernel O hd L hL_pos l₀ mPow N ε.2 y w).adjoint).toLinearMap))
      lPos
      (𝓝 (((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) /
        |localLefschetzDet I f p| : ℝ) : ℂ))) := by
  classical
  intro l₀ f_loc lPos
  let n : ℕ := Module.finrank ℝ E
  let r : ℕ := Module.finrank ℝ F
  let trF := traceCLM ℂ (EuclideanSpace ℂ (Fin r))
  let disp : CoordinateSpace n → CoordinateSpace n := fun y ↦ f_loc y - y
  let W_p : Set (CoordinateSpace n) := disp '' ball 0 (A.fixInnerRadius p)
  have hW_open : IsOpen W_p := isOpen_fixDisp_image A hf p
  have h0_W : (0 : CoordinateSpace n) ∈ W_p :=
    ⟨0, Metric.mem_ball_self (A.fixInnerRadius_pos p), fixDisp_zero p⟩
  let inv_disp : CoordinateSpace n → CoordinateSpace n :=
    fun w ↦ if hw : w ∈ W_p then hw.choose else 0
  have hinv_mem : ∀ {w}, w ∈ W_p → inv_disp w ∈ ball 0 (A.fixInnerRadius p) := fun hw ↦ by
    simp only [inv_disp, hw, ↓reduceDIte]; exact hw.choose_spec.1
  have hinv_right : ∀ {w}, w ∈ W_p → disp (inv_disp w) = w := fun hw ↦ by
    simp only [inv_disp, hw, ↓reduceDIte]; exact hw.choose_spec.2
  have hinv_left : ∀ y ∈ ball 0 (A.fixInnerRadius p), inv_disp (disp y) = y := fun y hy ↦
    injOn_fixDisp A p (ball_subset_closedBall (hinv_mem ⟨y, hy, rfl⟩))
      (ball_subset_closedBall hy) (hinv_right ⟨y, hy, rfl⟩)
  have hinv_zero : inv_disp 0 = 0 := by
    have h0 := hinv_left 0 (Metric.mem_ball_self (A.fixInnerRadius_pos p))
    rwa [show disp 0 = 0 from fixDisp_zero p] at h0
  have hinv_lip : ∀ {w₁ w₂}, w₁ ∈ W_p → w₂ ∈ W_p →
      ‖inv_disp w₁ - inv_disp w₂‖ ≤ (A.fixSlope p)⁻¹ * ‖w₁ - w₂‖ := by
    intro w₁ w₂ hw₁ hw₂
    have hlo := A.fixDisp_lower p (inv_disp w₁) (ball_subset_closedBall (hinv_mem hw₁))
      (inv_disp w₂) (ball_subset_closedBall (hinv_mem hw₂))
    change A.fixSlope p * ‖inv_disp w₁ - inv_disp w₂‖ ≤
      ‖disp (inv_disp w₁) - disp (inv_disp w₂)‖ at hlo
    rw [hinv_right hw₁, hinv_right hw₂] at hlo
    rw [inv_mul_eq_div, le_div_iff₀' (A.fixSlope_pos p)]
    exact hlo
  have hinv_contOn : ContinuousOn inv_disp W_p := by
    rw [Metric.continuousOn_iff]
    intro w hw δ hδ
    refine ⟨A.fixSlope p * δ, mul_pos (A.fixSlope_pos p) hδ, fun w' hw' hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖inv_disp w' - inv_disp w‖ ≤ (A.fixSlope p)⁻¹ * ‖w' - w‖ := hinv_lip hw' hw
      _ < (A.fixSlope p)⁻¹ * (A.fixSlope p * δ) :=
          mul_lt_mul_of_pos_left hdist (inv_pos.mpr (A.fixSlope_pos p))
      _ = δ := by field_simp [(A.fixSlope_pos p).ne']
  have hinv_contAt0 : ContinuousAt inv_disp 0 := hinv_contOn.continuousAt (hW_open.mem_nhds h0_W)
  obtain ⟨c_det, hc_det_pos, hc_det⟩ := exists_abs_det_fderiv_fixDisp_lower A hf p
  have hlift_contOn : ContinuousOn (fun y ↦ liftMatCLM O φ l₀ l₀ (A.csymm l₀ y))
      (closedBall 0 (A.fixInnerRadius p)) := by
    intro y hy
    have hy_big : A.csymm l₀ y ∈ A.bigDom l₀ := by
      rw [A.bigDom_eq, A.csymm_eq]
      exact ⟨y, closedBall_subset_ball (by
        linarith [A.fixInnerRadius_pos p, A.two_mul_fixInnerRadius_le p, A.fixOuterRadius_le p,
          A.radius_pos l₀]) hy, rfl⟩
    have hfx_big : f (A.csymm l₀ y) ∈ A.bigDom l₀ := by
      have h1 : f (A.csymm l₀ y) ∈ A.fixBall p := by
        rw [A.fixBall_eq, A.csymm_eq, A.center_fixChart p]
        exact A.mapsTo_f_fixInner p ⟨y, hy, rfl⟩
      exact A.dom_subset_bigDom l₀ (A.fixBall_subset_dom p h1)
    have hsym_cont : ContinuousAt (A.csymm l₀) y := by
      rw [A.csymm_eq]
      exact (continuousOn_centeredChartSymm I
          (fun _ hz ↦ A.target_subset_ball l₀ hz)).continuousAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by
          linarith [A.fixInnerRadius_pos p, A.two_mul_fixInnerRadius_le p, A.fixOuterRadius_le p,
            A.radius_pos l₀]) hy))
    exact ((continuousAt_liftMatCLM O T φ hT hf.continuous hy_big hfx_big).comp hsym_cont
      ).continuousWithinAt
  obtain ⟨M_lift, hM_lift_nn, hM_lift⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ closedBall (0 : CoordinateSpace n) (A.fixInnerRadius p),
        ‖liftMatCLM O φ l₀ l₀ (A.csymm l₀ y)‖ ≤ M := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : CoordinateSpace n) (A.fixInnerRadius p)
      ).exists_bound_of_continuousOn hlift_contOn
    exact ⟨max B 0, le_max_right _ _, fun y hy ↦ (hB y hy).trans (le_max_left _ _)⟩
  have hexpand : ∀ ε : {ε : ℝ // 0 < ε},
      (∫ y in ball 0 (A.fixInnerRadius p),
        LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r))
          ((liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
            ∫ w in ball 0 (A.fixOuterRadius p),
              paramKernel O hd L hL_pos l₀ mPow N ε.2 (f_loc y) w ∘L
                (paramKernel O hd L hL_pos l₀ mPow N ε.2 y w).adjoint).toLinearMap)) =
      ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        ((ε.1 : ℂ) ^ (k + l)) *
          ∫ y in ball 0 (A.fixInnerRadius p), ∫ w in ball 0 (A.fixOuterRadius p),
            trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
              paramKernelTerm O hd L hL_pos l₀ mPow k ε.2 (f_loc y) w ∘L
              (paramKernelTerm O hd L hL_pos l₀ mPow l ε.2 y w).adjoint) := fun ε ↦
    fixChart_localParametrix_eq_sum O hd L hL_pos hf φ hmPow N p ε.2 hlift_contOn
  -- Each `(k, l)` term converges to `0` (`k + l ≥ 1`) or the Atiyah–Bott value (`k = l = 0`).
  have hterm_tendsto : ∀ k l : ℕ,
      Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
        ((ε.1 : ℂ) ^ (k + l)) *
          ∫ y in ball 0 (A.fixInnerRadius p), ∫ w in ball 0 (A.fixOuterRadius p),
            trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
              paramKernelTerm O hd L hL_pos l₀ mPow k ε.2 (f_loc y) w ∘L
              (paramKernelTerm O hd L hL_pos l₀ mPow l ε.2 y w).adjoint))
        lPos
        (𝓝 (if k = 0 ∧ l = 0 then
          (((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) /
            |localLefschetzDet I f p| : ℝ) : ℂ)) else 0)) := by
    intro k l
    let Kk := paramKernelTerm O hd L hL_pos l₀ mPow k zero_lt_one
    let Kl := paramKernelTerm O hd L hL_pos l₀ mPow l zero_lt_one
    obtain ⟨Ck, hCk_nn, hCk⟩ :=
      exists_one_add_norm_div_pow_mul_norm_paramKernelTerm_le O hd L hL_pos l₀ hmPow k (n + 1)
    obtain ⟨Cl, hCl_nn, hCl⟩ :=
      exists_one_add_norm_div_pow_mul_norm_paramKernelTerm_le O hd L hL_pos l₀ hmPow l (n + 1)
    let Cdom : ℝ := c_det⁻¹ * ‖trF‖ * M_lift * Ck * Cl
    have hCdom_nn : 0 ≤ Cdom := by dsimp only [Cdom]; positivity
    let domFun : CoordinateSpace n × CoordinateSpace n → ℝ := fun q ↦
      Cdom * (((1 + ‖q.1 - q.2‖) ^ (n + 1))⁻¹ * ((1 + ‖q.2‖) ^ (n + 1))⁻¹)
    have hdom_int : Integrable domFun volume :=
      (integrable_prod_inv_one_add_norm n).const_mul Cdom
    let Φ : {ε : ℝ // 0 < ε} → CoordinateSpace n × CoordinateSpace n → ℂ := fun ε q ↦
      W_p.indicator (fun u' ↦
        let y := inv_disp u'
        (ball 0 (A.fixOuterRadius p)).indicator (fun _ ↦
          (|(fderiv ℝ disp y).det|⁻¹ : ℝ) •
            trF
              (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                Kk (f_loc y) (f_loc y - (q.1 - q.2)) ∘L
                (Kl y (y + q.2)).adjoint))
          (y + ε.1 • q.2))
        (ε.1 • q.1)
    have hΦ_bound : ∀ (ε : {ε : ℝ // 0 < ε}) (q : CoordinateSpace n × CoordinateSpace n),
        ‖Φ ε q‖ ≤ domFun q := by
      intro ε q
      dsimp only [Φ, domFun]
      by_cases hu : ε.1 • q.1 ∈ W_p
      · rw [Set.indicator_of_mem hu]
        by_cases hv : inv_disp (ε.1 • q.1) + ε.1 • q.2 ∈ ball 0 (A.fixOuterRadius p)
        · rw [Set.indicator_of_mem hv, norm_smul, Real.norm_of_nonneg (by positivity)]
          let y := inv_disp (ε.1 • q.1)
          have hy_cl : y ∈ closedBall 0 (A.fixInnerRadius p) :=
            ball_subset_closedBall (hinv_mem hu)
          have hdet_le : |(fderiv ℝ disp y).det|⁻¹ ≤ c_det⁻¹ :=
            inv_anti₀ hc_det_pos (hc_det y hy_cl)
          have hKk_le : ‖Kk (f_loc y) (f_loc y - (q.1 - q.2))‖ ≤
              Ck * ((1 + ‖q.1 - q.2‖) ^ (n + 1))⁻¹ := by
            have hb := hCk zero_lt_one (f_loc y) (f_loc y - (q.1 - q.2))
            simp only [sub_sub_cancel, div_one, one_pow, inv_one, mul_one] at hb
            have hpos : 0 < (1 + ‖q.1 - q.2‖) ^ (n + 1) := by positivity
            rw [le_mul_inv_iff₀ hpos, mul_comm]; exact hb
          have hKl_le : ‖(Kl y (y + q.2)).adjoint‖ ≤ Cl * ((1 + ‖q.2‖) ^ (n + 1))⁻¹ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
            have hb := hCl zero_lt_one y (y + q.2)
            have hsub : y - (y + q.2) = -q.2 := by abel
            simp only [hsub, norm_neg, div_one, one_pow, inv_one, mul_one] at hb
            have hpos : 0 < (1 + ‖q.2‖) ^ (n + 1) := by positivity
            rw [le_mul_inv_iff₀ hpos, mul_comm]; exact hb
          have htr_le : ‖trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                Kk (f_loc y) (f_loc y - (q.1 - q.2)) ∘L (Kl y (y + q.2)).adjoint)‖ ≤
              ‖trF‖ * (M_lift * ((Ck * ((1 + ‖q.1 - q.2‖) ^ (n + 1))⁻¹) *
                (Cl * ((1 + ‖q.2‖) ^ (n + 1))⁻¹))) := by
            calc _ ≤ ‖trF‖ * ‖liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                    Kk (f_loc y) (f_loc y - (q.1 - q.2)) ∘L (Kl y (y + q.2)).adjoint‖ :=
                  le_opNorm _ _
              _ ≤ ‖trF‖ * (‖liftMatCLM O φ l₀ l₀ (A.csymm l₀ y)‖ *
                    (‖Kk (f_loc y) (f_loc y - (q.1 - q.2))‖ * ‖(Kl y (y + q.2)).adjoint‖)) := by
                  gcongr
                  exact (opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
              _ ≤ _ := by gcongr; exact hM_lift y hy_cl
          calc |(fderiv ℝ disp y).det|⁻¹ *
                ‖trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
                  Kk (f_loc y) (f_loc y - (q.1 - q.2)) ∘L (Kl y (y + q.2)).adjoint)‖
              ≤ c_det⁻¹ * (‖trF‖ * (M_lift * ((Ck * ((1 + ‖q.1 - q.2‖) ^ (n + 1))⁻¹) *
                  (Cl * ((1 + ‖q.2‖) ^ (n + 1))⁻¹)))) :=
                mul_le_mul hdet_le htr_le (norm_nonneg _) (by positivity)
            _ = Cdom * (((1 + ‖q.1 - q.2‖) ^ (n + 1))⁻¹ * ((1 + ‖q.2‖) ^ (n + 1))⁻¹) := by
                dsimp only [Cdom]; ring
        · rw [Set.indicator_of_notMem hv, norm_zero]
          positivity
      · rw [Set.indicator_of_notMem hu, norm_zero]
        positivity
    have hΦ_meas : ∀ ε : {ε : ℝ // 0 < ε}, AEStronglyMeasurable (Φ ε) volume := fun ε ↦
      aestronglyMeasurable_scaled_term_kernel O hd L hL_pos hf φ hmPow p k l ε.1
        inv_disp hinv_mem hinv_contOn hlift_contOn
    have hΦ_int : ∀ ε : {ε : ℝ // 0 < ε}, Integrable (Φ ε) volume := fun ε ↦
      hdom_int.mono' (hΦ_meas ε) (.of_forall (hΦ_bound ε))
    have hrew : ∀ ε : {ε : ℝ // 0 < ε},
        (∫ y in ball 0 (A.fixInnerRadius p), ∫ w in ball 0 (A.fixOuterRadius p),
          trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ y) ∘L
            paramKernelTerm O hd L hL_pos l₀ mPow k ε.2 (f_loc y) w ∘L
            (paramKernelTerm O hd L hL_pos l₀ mPow l ε.2 y w).adjoint)) =
        ∫ q : CoordinateSpace n × CoordinateSpace n, Φ ε q := by
      intro ε
      rw [fixChart_term_integral_eq_scaled O hd L hL_pos hf φ p k l ε.2 inv_disp hinv_left]
      have hprod := integral_prod (Φ ε) (hΦ_int ε)
      exact hprod.symm
    simp_rw [hrew]
    have hε_tendsto : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦ ε.1) lPos (𝓝 0) :=
      (tendsto_comap : Tendsto Subtype.val lPos (𝓝[>] 0)).mono_right nhdsWithin_le_nhds
    by_cases hkl : k = 0 ∧ l = 0
    · rcases hkl with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, add_zero, pow_zero, one_mul]
      let Φ₀ : CoordinateSpace n × CoordinateSpace n → ℂ := fun q ↦
        (|(fderiv ℝ disp 0).det|⁻¹ : ℝ) •
          trF (liftMatCLM O φ l₀ l₀ p.1 ∘L Kk 0 (q.2 - q.1) ∘L (Kl 0 q.2).adjoint)
      have hpt_lim : ∀ q : CoordinateSpace n × CoordinateSpace n,
          Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦ Φ ε q) lPos (𝓝 (Φ₀ q)) := by
        intro q
        have hεu : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦ ε.1 • q.1) lPos (𝓝 0) := by
          simpa only [zero_smul] using hε_tendsto.smul_const q.1
        have hεv : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦ ε.1 • q.2) lPos (𝓝 0) := by
          simpa only [zero_smul] using hε_tendsto.smul_const q.2
        have hy_lim : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦ inv_disp (ε.1 • q.1)) lPos (𝓝 0) := by
          simpa only [Function.comp_def, hinv_zero] using hinv_contAt0.tendsto.comp hεu
        have hfloc_lim : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦ f_loc (inv_disp (ε.1 • q.1)))
            lPos (𝓝 0) := by
          have hf0 :
              centeredChart I p.1 (f (centeredChartSymm I p.1 (0 : CoordinateSpace n))) = 0 := by
            rw [centeredChartSymm_zero, p.2, centeredChart_self]
          simpa only [Function.comp_def, hf0] using (contDiffAt_fixChart_fLoc A hf p
            (Metric.mem_closedBall_self (A.fixInnerRadius_pos p).le)).continuousAt.tendsto.comp
            hy_lim
        have hW_ev : ∀ᶠ ε : {ε : ℝ // 0 < ε} in lPos, ε.1 • q.1 ∈ W_p :=
          hεu.eventually (hW_open.mem_nhds h0_W)
        have hsum_lim : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
            inv_disp (ε.1 • q.1) + ε.1 • q.2) lPos (𝓝 0) := by
          simpa only [add_zero] using hy_lim.add hεv
        have hB_ev : ∀ᶠ ε : {ε : ℝ // 0 < ε} in lPos,
            inv_disp (ε.1 • q.1) + ε.1 • q.2 ∈ ball 0 (A.fixOuterRadius p) :=
          hsum_lim.eventually
            (isOpen_ball.mem_nhds (Metric.mem_ball_self (A.fixOuterRadius_pos p)))
        have hdet_lim : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
            |(fderiv ℝ disp (inv_disp (ε.1 • q.1))).det|⁻¹) lPos
            (𝓝 |(fderiv ℝ disp 0).det|⁻¹) :=
          (((contDiff_clm_det (n := n)).continuous.abs.continuousAt.comp
            ((contDiffAt_fixDisp A hf p
              (Metric.mem_closedBall_self (A.fixInnerRadius_pos p).le)).continuousAt_fderiv
              (by simp : (∞ : WithTop ℕ∞) ≠ 0))).inv₀ (abs_ne_zero.mpr (A.fixDisp_det_ne_zero p 0
              (Metric.mem_closedBall_self (A.fixInnerRadius_pos p).le)))).tendsto.comp hy_lim
        have hlift_lim : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
            liftMatCLM O φ l₀ l₀ (A.csymm l₀ (inv_disp (ε.1 • q.1)))) lPos
            (𝓝 (liftMatCLM O φ l₀ l₀ p.1)) := by
          have hc0 : A.csymm l₀ 0 = p.1 := by
            rw [A.csymm_eq, A.center_fixChart p, centeredChartSymm_zero]
          simpa only [Function.comp_def, hc0] using (hlift_contOn.continuousAt
            (Filter.mem_of_superset (isOpen_ball.mem_nhds (Metric.mem_ball_self
              (A.fixInnerRadius_pos p))) ball_subset_closedBall)).tendsto.comp hy_lim
        have hKk_lim : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
            Kk (f_loc (inv_disp (ε.1 • q.1)))
              (f_loc (inv_disp (ε.1 • q.1)) - (q.1 - q.2))) lPos
            (𝓝 (Kk 0 (q.2 - q.1))) := by
          have hsub0 : (0 : CoordinateSpace n) - (q.1 - q.2) = q.2 - q.1 := by abel
          simpa only [Function.comp_def, Function.uncurry_apply_pair, hsub0] using
            (continuous_paramKernelTerm O hd L hL_pos l₀ hmPow 0 zero_lt_one
              ).continuousAt.tendsto.comp
              (hfloc_lim.prodMk_nhds (hfloc_lim.sub (tendsto_const_nhds (x := q.1 - q.2))))
        have hKl_lim : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
            (Kl (inv_disp (ε.1 • q.1)) (inv_disp (ε.1 • q.1) + q.2)).adjoint) lPos
            (𝓝 (Kl 0 q.2).adjoint) := by
          simpa only [Function.comp_def, Function.uncurry_apply_pair, zero_add] using
            ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp
              ((continuous_paramKernelTerm O hd L hL_pos l₀ hmPow 0 zero_lt_one
                ).continuousAt.tendsto.comp
                (hy_lim.prodMk_nhds (hy_lim.add (tendsto_const_nhds (x := q.2)))))
        have hraw : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
            (|(fderiv ℝ disp (inv_disp (ε.1 • q.1))).det|⁻¹ : ℝ) •
              trF (liftMatCLM O φ l₀ l₀ (A.csymm l₀ (inv_disp (ε.1 • q.1))) ∘L
                Kk (f_loc (inv_disp (ε.1 • q.1)))
                  (f_loc (inv_disp (ε.1 • q.1)) - (q.1 - q.2)) ∘L
                (Kl (inv_disp (ε.1 • q.1)) (inv_disp (ε.1 • q.1) + q.2)).adjoint))
            lPos (𝓝 (Φ₀ q)) := by
          refine hdet_lim.smul ((trF).continuous.continuousAt.tendsto.comp ?_)
          let E_F := EuclideanSpace ℂ (Fin r)
          have hcomp_cont : Continuous (fun z : (E_F →L[ℂ] E_F) × (E_F →L[ℂ] E_F) ↦ z.1 ∘L z.2) :=
            ((ContinuousLinearMap.compL ℂ E_F E_F E_F).continuous.comp
              continuous_fst).clm_apply continuous_snd
          have h12 := hcomp_cont.continuousAt.tendsto.comp (hKk_lim.prodMk_nhds hKl_lim)
          exact hcomp_cont.continuousAt.tendsto.comp (hlift_lim.prodMk_nhds h12)
        refine hraw.congr' ?_
        filter_upwards [hW_ev, hB_ev] with ε h1 h2
        simp only [Φ, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      have hdct : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
          ∫ q : CoordinateSpace n × CoordinateSpace n, Φ ε q) lPos
          (𝓝 (∫ q : CoordinateSpace n × CoordinateSpace n, Φ₀ q)) :=
        tendsto_integral_filter_of_dominated_convergence domFun
          (.of_forall hΦ_meas) (.of_forall fun ε ↦ .of_forall (hΦ_bound ε)) hdom_int
          (.of_forall hpt_lim)
      have hval : ∫ q : CoordinateSpace n × CoordinateSpace n, Φ₀ q =
          (((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) /
            |localLefschetzDet I f p| : ℝ) : ℂ)) := by
        obtain ⟨hK0_int, hK0_id⟩ := integral_paramKernelTerm_zero_eq_id O hd L hL_pos hmPow p
        have hprod_int : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
            liftMatCLM O φ l₀ l₀ p.1 ∘L Kk 0 (q.2 - q.1) ∘L (Kl 0 q.2).adjoint) volume := by
          have hcont : Continuous (fun q : CoordinateSpace n × CoordinateSpace n ↦
              liftMatCLM O φ l₀ l₀ p.1 ∘L Kk 0 (q.2 - q.1) ∘L (Kl 0 q.2).adjoint) := by
            let E_F := EuclideanSpace ℂ (Fin r)
            have hKk_c : Continuous (fun q : CoordinateSpace n × CoordinateSpace n ↦
                Kk 0 (q.2 - q.1)) :=
              (continuous_paramKernelTerm O hd L hL_pos l₀ hmPow 0 zero_lt_one).comp
                (continuous_const.prodMk (continuous_snd.sub continuous_fst))
            have hKl_c : Continuous (fun q : CoordinateSpace n × CoordinateSpace n ↦
                (Kl 0 q.2).adjoint) :=
              ContinuousLinearMap.adjoint.continuous.comp
                ((continuous_paramKernelTerm O hd L hL_pos l₀ hmPow 0 zero_lt_one).comp
                  (continuous_const.prodMk continuous_snd))
            have h23_c :=
              ((ContinuousLinearMap.compL ℂ E_F E_F E_F).continuous.comp hKk_c).clm_apply hKl_c
            exact (ContinuousLinearMap.compL ℂ E_F E_F E_F
              (liftMatCLM O φ l₀ l₀ p.1)).continuous.comp h23_c
          refine ((integrable_prod_inv_one_add_norm n).const_mul
            (‖liftMatCLM O φ l₀ l₀ p.1‖ * Ck * Cl)).mono' hcont.aestronglyMeasurable
            (.of_forall fun q ↦ ?_)
          have hKk_le : ‖Kk 0 (q.2 - q.1)‖ ≤ Ck * ((1 + ‖q.1 - q.2‖) ^ (n + 1))⁻¹ := by
            have hb := hCk zero_lt_one 0 (q.2 - q.1)
            have hsub : (0 : CoordinateSpace n) - (q.2 - q.1) = q.1 - q.2 := by abel
            simp only [hsub, div_one, one_pow, inv_one, mul_one] at hb
            have hpos : 0 < (1 + ‖q.1 - q.2‖) ^ (n + 1) := by positivity
            rw [le_mul_inv_iff₀ hpos, mul_comm]; exact hb
          have hKl_le : ‖(Kl 0 q.2).adjoint‖ ≤ Cl * ((1 + ‖q.2‖) ^ (n + 1))⁻¹ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
            have hb := hCl zero_lt_one 0 q.2
            simp only [zero_sub, norm_neg, div_one, one_pow, inv_one, mul_one] at hb
            have hpos : 0 < (1 + ‖q.2‖) ^ (n + 1) := by positivity
            rw [le_mul_inv_iff₀ hpos, mul_comm]; exact hb
          calc _ ≤ ‖liftMatCLM O φ l₀ l₀ p.1‖ * (‖Kk 0 (q.2 - q.1)‖ * ‖(Kl 0 q.2).adjoint‖) :=
                (opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
            _ ≤ ‖liftMatCLM O φ l₀ l₀ p.1‖ * ((Ck * ((1 + ‖q.1 - q.2‖) ^ (n + 1))⁻¹) *
                  (Cl * ((1 + ‖q.2‖) ^ (n + 1))⁻¹)) := by gcongr
            _ = _ := by ring
        dsimp only [Φ₀]
        rw [integral_smul, (trF).integral_comp_comm hprod_int,
          integral_double_limit_kernel_eq (liftMatCLM O φ l₀ l₀ p.1) (Kk 0) hK0_int hK0_id
            hprod_int,
          traceCLM_apply,
          trace_liftMatCLM_fixChart O φ p (fixedFiberEndo f φ p) (fixedFiberEndo_apply f φ p),
          abs_det_fderiv_fixDisp_zero A hf p, Complex.real_smul, ← Complex.ofReal_mul,
          div_eq_inv_mul]
      rwa [hval] at hdct
    · simp only [hkl, ↓reduceIte]
      have hpos_exp : 0 < k + l := by omega
      have hbd : ∀ ε : {ε : ℝ // 0 < ε},
          ‖((ε.1 : ℂ) ^ (k + l)) * ∫ q : CoordinateSpace n × CoordinateSpace n, Φ ε q‖ ≤
            ε.1 ^ (k + l) * ∫ q : CoordinateSpace n × CoordinateSpace n, domFun q := by
        intro ε
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ε.2.le]
        exact mul_le_mul_of_nonneg_left
          ((norm_integral_le_integral_norm _).trans
            (integral_mono (hΦ_int ε).norm hdom_int (hΦ_bound ε)))
          (pow_nonneg ε.2.le _)
      have hlim0 : Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦
          ε.1 ^ (k + l) * ∫ q : CoordinateSpace n × CoordinateSpace n, domFun q) lPos (𝓝 0) := by
        simpa only [zero_pow hpos_exp.ne', zero_mul] using
          (hε_tendsto.pow (k + l)).mul_const (∫ q, domFun q)
      exact squeeze_zero_norm hbd hlim0
  have hsum_lim := tendsto_finsetSum (Finset.range (N + 1)) fun k _ ↦
    tendsto_finsetSum (Finset.range (N + 1)) fun l _ ↦ hterm_tendsto k l
  have hsum_val : (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
      if k = 0 ∧ l = 0 then
        (((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) /
          |localLefschetzDet I f p| : ℝ) : ℂ)) else 0) =
      (((LinearMap.trace ℝ (V p.1) (fixedFiberEndo f φ p) /
        |localLefschetzDet I f p| : ℝ) : ℂ)) := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
    · intro k _ hk
      exact Finset.sum_eq_zero fun l _ ↦ by simp [hk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
  rw [hsum_val] at hsum_lim
  exact hsum_lim.congr fun ε ↦ (hexpand ε).symm


end WithAtlasAndFrame

end FixedPointLimit

end

end

end TauCeti
