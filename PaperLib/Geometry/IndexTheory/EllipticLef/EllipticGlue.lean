/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.ChartSobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import PaperLib.Analysis.Sobolev.BesselPotential.ShiftEmbedding
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich

/-!
# Global Manifold Sobolev Spaces via Chart Gluing

Constructs the integer-order global Sobolev Hilbert spaces `GlobalSobolev O k` (`k : ℤ`) of
complexified sections of a smooth finite-rank real vector bundle `(F, V)` over a compact manifold
`M` equipped with an orthonormal atlas frame `O : OrthoFrame A F V`:

1. **Gluing projection `glueProj O k` and chart recovery `chartRecover O i χ hχ k`**: bounded
   integer-order operators built from `pullbackSobolevInt` along chart transitions; `glueProj O k`
   is idempotent, commutes with Sobolev inclusions, is symmetric under `chartPairing` and
   self-adjoint at `k = 0`, and agrees with `chartEmbedSobolev O k ∘ sectionOfTuple O` on Schwartz
   tuples.
2. **Global Sobolev space `GlobalSobolev O k`**: the closed range of `glueProj O k` with
   complete inner-product structure, dense smooth sections `chartEmbedGlobal O k`, Rellich
   compactness of `globalInclusion O hk` for `k₁ < k₂`, and smooth-section identification for
   elements lifting to all `k : ℕ`.
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped BesselPotentialSpace ContDiff InnerProductSpace Manifold Matrix SchwartzMap
open PaperLib

namespace TauCeti

open PaperLib.Geometry.IndexTheory

/-! ### 1. Transition Weights, Gluing Projection, and Chart Recovery -/

section GluingOperators

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Scalar transition weight on `A.overlap i j` combining cutoff `χ`, partition function `A.γ j`,
optional `√(A.density i)`, and `1 / √(A.density j ∘ transition i j)`. -/
def lefTransWt (A : FixedPtAtlas I f U) (χ : C^∞⟮I, M; ℝ⟯) (i j : Fin A.m) (useSqrt : Bool)
    (y : CoordinateSpace (Module.finrank ℝ E)) : ℝ :=
  (A.overlap i j).indicator (fun z ↦
    χ (A.csymm i z) * A.γ j (A.csymm i z) *
      (if useSqrt then Real.sqrt (A.density i z) else 1) /
      Real.sqrt (A.density j (A.transition i j z))) y

/-- Matrix-valued transition multiplier on `CoordinateSpace n` built from `lefTransWt` and the
orthogonal frame transition matrix `O.transMat i j`. -/
def transMatCLM (O : OrthoFrame A F V) (χ : C^∞⟮I, M; ℝ⟯) (i j : Fin A.m) (useSqrt : Bool)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  (lefTransWt A χ i j useSqrt y : ℂ) •
    matrixCLM (fun a b z ↦ O.transMat i j (A.csymm i z) a b) y

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem transMatCLM_apply_ofLp (O : OrthoFrame A F V) (χ : C^∞⟮I, M; ℝ⟯) (i j : Fin A.m)
    (useSqrt : Bool) (y : CoordinateSpace (Module.finrank ℝ E))
    (v : EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) (a : Fin (Module.finrank ℝ F)) :
    (transMatCLM O χ i j useSqrt y v).ofLp a =
      (lefTransWt A χ i j useSqrt y : ℂ) *
        ∑ b : Fin (Module.finrank ℝ F), (O.transMat i j (A.csymm i y) a b : ℂ) * v.ofLp b := by
  simp only [transMatCLM, smul_apply, PiLp.smul_apply, smul_eq_mul, matrixCLM_apply]

theorem contDiff_hasCompactSupport_tsupport_transMatCLM (O : OrthoFrame A F V) (i j : Fin A.m)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (useSqrt : Bool) :
    ContDiff ℝ ∞ (transMatCLM O χ i j useSqrt) ∧
      HasCompactSupport (transMatCLM O χ i j useSqrt) ∧
      tsupport (transMatCLM O χ i j useSqrt) ⊆ (chartTransitionDiffeo A i j).source := by
  let K : Set (CoordinateSpace (Module.finrank ℝ E)) :=
    A.cmap i '' (tsupport (χ : M → ℝ) ∩ tsupport (A.γ j : M → ℝ))
  have hK_comp : IsCompact K :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((A.cmap_eq i ▸ continuousOn_centeredChart I (A.center i)).mono
        (Set.inter_subset_left.trans (hχ.trans (A.dom_subset_source i))))
  have hK_sub : K ⊆ A.overlap i j := by
    rintro _ ⟨x, ⟨hxχ, hxγ⟩, rfl⟩
    have hxi : x ∈ A.dom i := hχ hxχ
    have hxj : x ∈ A.bigDom j := A.dom_subset_bigDom j (A.dom_eq j ▸ A.tsupport_γ_subset j hxγ)
    rw [A.overlap_eq]
    refine ⟨A.cmap_mem_ball_of_mem_bigDom (A.dom_subset_bigDom i hxi), ?_⟩
    change A.csymm i (A.cmap i x) ∈ A.bigDom j
    rw [A.csymm_cmap (A.bigDom_subset_closedBigDom i (A.dom_subset_bigDom i hxi))]
    exact hxj
  have hsupp : Function.support (transMatCLM O χ i j useSqrt) ⊆ K := by
    intro y hy
    rw [Function.mem_support, transMatCLM] at hy
    have hw : lefTransWt A χ i j useSqrt y ≠ 0 := by
      intro h0
      apply hy
      rw [h0, Complex.ofReal_zero, zero_smul]
    rw [lefTransWt] at hw
    by_cases hyv : y ∈ A.overlap i j
    · rw [Set.indicator_of_mem hyv] at hw
      have hnum : χ (A.csymm i y) * A.γ j (A.csymm i y) ≠ 0 := by
        intro h0
        apply hw
        rw [h0, zero_mul, zero_div]
      have hy2 : y ∈ closedBall 0 (2 * A.radius i) :=
        ball_subset_closedBall (A.overlap_eq i j ▸ hyv).1
      exact ⟨A.csymm i y, ⟨subset_tsupport _ (left_ne_zero_of_mul hnum),
        subset_tsupport _ (right_ne_zero_of_mul hnum)⟩, A.cmap_csymm hy2⟩
    · rw [Set.indicator_of_notMem hyv] at hw
      exact absurd rfl hw
  have hcs : HasCompactSupport (transMatCLM O χ i j useSqrt) :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hsupp
  have hts : tsupport (transMatCLM O χ i j useSqrt) ⊆ (chartTransitionDiffeo A i j).source :=
    (closure_minimal hsupp hK_comp.isClosed).trans hK_sub
  have hsm : ContDiff ℝ ∞ (transMatCLM O χ i j useSqrt) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyv : y ∈ A.overlap i j
    · have hy_ball : y ∈ ball 0 (2 * A.radius i) := (A.overlap_eq i j ▸ hyv).1
      have hx_i : A.csymm i y ∈ A.bigDom i := by
        rw [A.bigDom_eq, A.csymm_eq]
        exact ⟨y, hy_ball, rfl⟩
      have hx_j : A.csymm i y ∈ A.bigDom j := (A.overlap_eq i j ▸ hyv).2
      have hcs_y : ContMDiffAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞ (A.csymm i) y :=
        A.csymm_eq i ▸ contMDiffAt_centeredChartSymm I isOpen_ball
          (fun _ hz ↦ A.target_subset_ball i hz) hy_ball
      have hχ_y : ContDiffAt ℝ ∞ (fun z ↦ χ (A.csymm i z)) y :=
        contMDiffAt_iff_contDiffAt.mp ((χ.contMDiff _).comp y hcs_y)
      have hγ_y : ContDiffAt ℝ ∞ (fun z ↦ A.γ j (A.csymm i z)) y :=
        contMDiffAt_iff_contDiffAt.mp (((A.γ j).contMDiff _).comp y hcs_y)
      have hsq1 : ContDiffAt ℝ ∞
          (fun z ↦ if useSqrt then Real.sqrt (A.density i z) else (1 : ℝ)) y := by
        cases useSqrt
        · exact contDiffAt_const
        · exact (Real.contDiffAt_sqrt (ne_of_gt (A.density_pos hy_ball))).comp y
            (A.contDiffAt_density hy_ball)
      have hty : A.transition i j y ∈ ball 0 (2 * A.radius j) :=
        (A.overlap_eq j i ▸ A.transition_mem_overlap hyv).1
      have hsq2 : ContDiffAt ℝ ∞
          (fun z ↦ Real.sqrt (A.density j (A.transition i j z))) y :=
        (Real.contDiffAt_sqrt (ne_of_gt (A.density_pos hty))).comp y
          ((A.contDiffAt_density hty).comp y (A.contDiffAt_transition hyv))
      have hsq2_ne : Real.sqrt (A.density j (A.transition i j y)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (A.density_pos hty))
      have hw_y : ContDiffAt ℝ ∞ (lefTransWt A χ i j useSqrt) y := by
        have hev : lefTransWt A χ i j useSqrt =ᶠ[𝓝 y] fun z ↦
            χ (A.csymm i z) * A.γ j (A.csymm i z) *
              (if useSqrt then Real.sqrt (A.density i z) else 1) /
              Real.sqrt (A.density j (A.transition i j z)) := by
          filter_upwards [(A.isOpen_overlap i j).mem_nhds hyv] with z hz
          exact Set.indicator_of_mem hz _
        exact (((hχ_y.mul hγ_y).mul hsq1).div hsq2 hsq2_ne).congr_of_eventuallyEq hev
      have hmat_y : ContDiffAt ℝ ∞
          (matrixCLM (fun a b z ↦ O.transMat i j (A.csymm i z) a b)) y := by
        let e1 := PiLp.continuousLinearEquiv 2 ℂ
          (fun _ : Fin (Module.finrank ℝ F) ↦ ℂ)
        let proj : Fin (Module.finrank ℝ F) →
            EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ] ℂ :=
          fun b ↦ ContinuousLinearMap.proj b ∘L e1.toContinuousLinearMap
        let single : Fin (Module.finrank ℝ F) →
            ℂ →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
          fun a ↦ (e1.symm : (Fin (Module.finrank ℝ F) → ℂ) →L[ℂ] _) ∘L
            ContinuousLinearMap.single ℂ (fun _ : Fin (Module.finrank ℝ F) ↦ ℂ) a
        have heq : matrixCLM (fun a b z ↦ O.transMat i j (A.csymm i z) a b) = fun z ↦
            ∑ a : Fin (Module.finrank ℝ F), ∑ b : Fin (Module.finrank ℝ F),
              ((O.transMat i j (A.csymm i z) a b : ℂ)) • ((single a).comp (proj b)) := by
          funext z
          ext v a
          simp only [matrixCLM_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
            ContinuousLinearMap.comp_apply, WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul,
            single, proj, e1]
          simp only [ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
            WithLp.ofLp_toLp, ContinuousLinearMap.single_apply, Pi.single_apply,
            ContinuousLinearMap.proj_apply, PiLp.continuousLinearEquiv_apply]
          symm
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca
            simp [Ne.symm hca]
          · intro h
            exact absurd (Finset.mem_univ a) h
        rw [heq]
        refine ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦ ?_
        have htm : ContDiffAt ℝ ∞ (fun z ↦ O.transMat i j (A.csymm i z) a b) y :=
          contMDiffAt_iff_contDiffAt.mp
            ((O.contMDiffAt_transMat hx_i hx_j a b).comp y hcs_y)
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y htm).smul contDiffAt_const
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y hw_y).smul hmat_y
    · have hyK : y ∉ K := fun h ↦ hyv (hK_sub h)
      have hev : transMatCLM O χ i j useSqrt =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hyK] with z hz
        by_contra hne
        exact hz (hsupp (Function.mem_support.mpr hne))
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact ⟨hsm, hcs, hts⟩

/-- Single chart-to-chart gluing/recovery operator on `H^k`. -/
def transSobolevOp (O : OrthoFrame A F V) (i j : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (useSqrt : Bool) (k : ℤ) :
    H^{(k : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) →L[ℂ]
      H^{(k : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
  let h := contDiff_hasCompactSupport_tsupport_transMatCLM O i j χ hχ useSqrt
  pullbackSobolevInt (chartTransitionDiffeo A i j) (transMatCLM O χ i j useSqrt)
    h.1 h.2.1 h.2.2 k

/-- Chart recovery operator `R_χ^i` on `ChartSobolev` of order `k`, reconstructing the chart-`i`
cutoff coordinate function `χ • frameCoord_i(sectionOfTuple u)`. -/
def chartRecover (O : OrthoFrame A F V) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (k : ℤ) :
    ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k →L[ℂ]
      H^{(k : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
  ∑ j : Fin A.m,
    transSobolevOp O i j χ hχ false k ∘L
      chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k j

/-- Chart recovery with the inner cutoff `A.η i`. -/
def chartRecoverEta (O : OrthoFrame A F V) (i : Fin A.m) (k : ℤ) :
    ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k →L[ℂ]
      H^{(k : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
  chartRecover O i (A.η i) (tsupport_η_subset_dom A i) k

theorem chartRecoverEta_def (O : OrthoFrame A F V) (i : Fin A.m) (k : ℤ) :
    chartRecoverEta O i k = chartRecover O i (A.η i) (tsupport_η_subset_dom A i) k := rfl

/-- Chart recovery with the outer cutoff `A.ζ i`. -/
def chartRecoverZeta (O : OrthoFrame A F V) (i : Fin A.m) (k : ℤ) :
    ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k →L[ℂ]
      H^{(k : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
  chartRecover O i (A.ζ i) (tsupport_ζ_subset_dom A i) k

theorem chartRecoverZeta_def (O : OrthoFrame A F V) (i : Fin A.m) (k : ℤ) :
    chartRecoverZeta O i k = chartRecover O i (A.ζ i) (tsupport_ζ_subset_dom A i) k := rfl

/-- The global gluing projection `P_k : ChartSobolev k →L[ℂ] ChartSobolev k`. -/
def glueProj (O : OrthoFrame A F V) (k : ℤ) :
    ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k →L[ℂ]
      ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k :=
  chartTupleCLM fun i ↦
    ∑ j : Fin A.m,
      transSobolevOp O i j (A.γ i) (A.dom_eq i ▸ A.tsupport_γ_subset i) true k ∘L
        chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k j

private theorem chartRecover_pointwise_schwartz (O : OrthoFrame A F V) (i : Fin A.m)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (useSqrt : Bool)
    (u : Fin A.m → 𝓢(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))))
    (y : CoordinateSpace (Module.finrank ℝ E)) (a : Fin (Module.finrank ℝ F)) :
    (∑ j : Fin A.m,
      (pullbackSchwartz (chartTransitionDiffeo A i j) (transMatCLM O χ i j useSqrt)
        (contDiff_hasCompactSupport_tsupport_transMatCLM O i j χ hχ useSqrt).1
        (contDiff_hasCompactSupport_tsupport_transMatCLM O i j χ hχ useSqrt).2.1
        (contDiff_hasCompactSupport_tsupport_transMatCLM O i j χ hχ useSqrt).2.2 (u j) y).ofLp a) =
      (chartSectionSchwartzFun O χ useSqrt i (sectionOfTuple O u) y).ofLp a := by
  by_cases hy : y ∈ ball 0 (A.radius i)
  · have hy2 : y ∈ ball 0 (2 * A.radius i) := by
      have hr := A.radius_pos i
      exact ball_subset_ball (by linarith) hy
    rw [chartSectionSchwartzFun_apply_ofLp, Set.indicator_of_mem hy]
    have hsec_re : O.frameCoord i (A.csymm i y) a ((sectionOfTuple O u).re (A.csymm i y)) =
        ∑ j : Fin A.m, (A.dom j).indicator (fun x ↦
          (A.γ j x / Real.sqrt (A.density j (A.cmap j x))) *
            ∑ b : Fin (Module.finrank ℝ F),
              O.transMat i j x a b * ((u j (A.cmap j x)).ofLp b).re) (A.csymm i y) := by
      rw [sectionOfTuple_re_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum]
      by_cases hxj : A.csymm i y ∈ A.dom j
      · simp only [Set.indicator_of_mem hxj, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [O.frameCoord_def, ← O.transMat_def]
        ring
      · simp [Set.indicator_of_notMem hxj]
    have hsec_im : O.frameCoord i (A.csymm i y) a ((sectionOfTuple O u).im (A.csymm i y)) =
        ∑ j : Fin A.m, (A.dom j).indicator (fun x ↦
          (A.γ j x / Real.sqrt (A.density j (A.cmap j x))) *
            ∑ b : Fin (Module.finrank ℝ F),
              O.transMat i j x a b * ((u j (A.cmap j x)).ofLp b).im) (A.csymm i y) := by
      rw [sectionOfTuple_im_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum]
      by_cases hxj : A.csymm i y ∈ A.dom j
      · simp only [Set.indicator_of_mem hxj, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [O.frameCoord_def, ← O.transMat_def]
        ring
      · simp [Set.indicator_of_notMem hxj]
    rw [hsec_re, hsec_im, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pullbackSchwartz_apply, transMatCLM_apply_ofLp, lefTransWt]
    change ((((A.overlap i j).indicator _ y) : ℝ) : ℂ) *
        ∑ b, (O.transMat i j (A.csymm i y) a b : ℂ) * (u j (A.transition i j y)).ofLp b = _
    by_cases hxj : A.csymm i y ∈ A.dom j
    · have hyv : y ∈ A.overlap i j := by
        rw [A.overlap_eq]
        exact ⟨hy2, A.dom_subset_bigDom j hxj⟩
      rw [Set.indicator_of_mem hyv, Set.indicator_of_mem hxj, Set.indicator_of_mem hxj,
        A.transition_apply]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      conv_lhs => rw [← Complex.re_add_im ((u j (A.cmap j (A.csymm i y))).ofLp b)]
      ring
    · have hγ0 : A.γ j (A.csymm i y) = 0 := A.γ_eq_zero_of_not_mem_dom hxj
      rw [Set.indicator_of_notMem hxj, Set.indicator_of_notMem hxj]
      by_cases hyv : y ∈ A.overlap i j
      · rw [Set.indicator_of_mem hyv, hγ0]
        simp
      · rw [Set.indicator_of_notMem hyv]
        simp
  · rw [chartSectionSchwartzFun_apply_ofLp, Set.indicator_of_notMem hy]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [pullbackSchwartz_apply, transMatCLM_apply_ofLp, lefTransWt]
    by_cases hyv : y ∈ A.overlap i j
    · rw [Set.indicator_of_mem hyv]
      have hnot : A.csymm i y ∉ A.dom i := by
        intro hmem
        have h2 : y ∈ closedBall 0 (2 * A.radius i) :=
          ball_subset_closedBall (A.overlap_eq i j ▸ hyv).1
        have heq : A.cmap i (A.csymm i y) = y := A.cmap_csymm h2
        exact hy (heq ▸ A.cmap_mem_ball_of_mem_dom hmem)
      have hχ0 : χ (A.csymm i y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hχ h)
      simp [hχ0]
    · rw [Set.indicator_of_notMem hyv]
      simp

/-- On Schwartz tuples, `chartRecover O i χ hχ k` equals `chartPullSchwartz O i χ hχ` applied to
`sectionOfTuple O u`. -/
theorem chartRecover_chartSchwartzToSobolev (O : OrthoFrame A F V) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (k : ℤ)
    (u : Fin A.m → 𝓢(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    chartRecover O i χ hχ k (chartSchwartzToSobolev _ _ _ k u) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (chartPullSchwartz O i χ hχ (sectionOfTuple O u)) := by
  simp only [chartRecover, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, chartProjCLM_apply, chartSchwartzToSobolev_apply_ofLp,
    transSobolevOp, pullbackSobolevInt_toBesselPotentialSpaceCLM, ← map_sum]
  congr 1
  ext y a
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hval : (chartPullSchwartz O i χ hχ (sectionOfTuple O u) y).ofLp a =
      (chartSectionSchwartzFun O χ false i (sectionOfTuple O u) y).ofLp a := by
    rw [chartPullSchwartz_apply_ofLp, chartSectionSchwartzFun_apply_ofLp, chartPullSection_apply,
      chartPullSection_apply]
    by_cases hy : y ∈ ball 0 (A.radius i)
    · simp only [Set.indicator_of_mem hy, Bool.false_eq_true, ↓reduceIte, mul_one,
        Complex.ofReal_mul]
      ring
    · simp [Set.indicator_of_notMem hy]
  rw [hval]
  exact chartRecover_pointwise_schwartz O i χ hχ false u y a

/-- On embedded smooth sections, `chartRecover O i χ hχ k` recovers `chartPullSchwartz`. -/
theorem chartRecover_chartEmbedSobolev (O : OrthoFrame A F V) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (k : ℤ) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    chartRecover O i χ hχ k (chartEmbedSobolev O k s) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (chartPullSchwartz O i χ hχ s) := by
  rw [chartEmbedSobolev_apply, chartRecover_chartSchwartzToSobolev, sectionOfTuple_chartEmbed]

theorem chartRecoverEta_chartEmbedSobolev (O : OrthoFrame A F V) (i : Fin A.m) (k : ℤ)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    chartRecoverEta O i k (chartEmbedSobolev O k s) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (chartPullSchwartz O i (A.η i) (tsupport_η_subset_dom A i) s) :=
  chartRecover_chartEmbedSobolev O i (A.η i) (tsupport_η_subset_dom A i) k s

theorem chartRecoverZeta_chartEmbedSobolev (O : OrthoFrame A F V) (i : Fin A.m) (k : ℤ)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    chartRecoverZeta O i k (chartEmbedSobolev O k s) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (chartPullSchwartz O i (A.ζ i) (tsupport_ζ_subset_dom A i) s) :=
  chartRecover_chartEmbedSobolev O i (A.ζ i) (tsupport_ζ_subset_dom A i) k s

/-- On Schwartz tuples, `glueProj O k` agrees with `chartEmbedSobolev O k ∘ sectionOfTuple O`. -/
theorem glueProj_chartSchwartzToSobolev (O : OrthoFrame A F V) (k : ℤ)
    (u : Fin A.m → 𝓢(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    glueProj O k (chartSchwartzToSobolev _ _ _ k u) =
      chartEmbedSobolev O k (sectionOfTuple O u) := by
  refine PiLp.ext fun i ↦ ?_
  simp only [glueProj, chartTupleCLM_apply_ofLp, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, chartProjCLM_apply, chartSchwartzToSobolev_apply_ofLp,
    transSobolevOp, pullbackSobolevInt_toBesselPotentialSpaceCLM, ← map_sum,
    chartEmbedSobolev_apply]
  congr 1
  ext y a
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hval : (chartEmbed O (sectionOfTuple O u) i y).ofLp a =
      (chartSectionSchwartzFun O (A.γ i) true i (sectionOfTuple O u) y).ofLp a := by
    rw [chartEmbed_apply_ofLp, chartSectionSchwartzFun_apply_ofLp, A.chartWeight_def]
    by_cases hy : y ∈ ball 0 (A.radius i)
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  rw [hval]
  exact chartRecover_pointwise_schwartz O i (A.γ i) (A.dom_eq i ▸ A.tsupport_γ_subset i)
    true u y a

/-- `glueProj O k` fixes every embedded smooth section. -/
theorem glueProj_chartEmbedSobolev (O : OrthoFrame A F V) (k : ℤ)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    glueProj O k (chartEmbedSobolev O k s) = chartEmbedSobolev O k s := by
  conv_lhs => rw [chartEmbedSobolev_apply]
  rw [glueProj_chartSchwartzToSobolev, sectionOfTuple_chartEmbed]

/-- `glueProj O k` is idempotent for every integer order `k : ℤ`. -/
theorem glueProj_comp_glueProj (O : OrthoFrame A F V) (k : ℤ) :
    glueProj O k ∘L glueProj O k = glueProj O k := by
  refine chartSobolev_clm_ext fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, glueProj_chartSchwartzToSobolev, glueProj_chartEmbedSobolev]

/-- `glueProj` commutes with Sobolev inclusions `chartInclusion`. -/
theorem chartInclusion_comp_glueProj (O : OrthoFrame A F V) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    chartInclusion (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk ∘L glueProj O k₂ =
      glueProj O k₁ ∘L chartInclusion (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk := by
  refine chartSobolev_clm_ext fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, glueProj_chartSchwartzToSobolev,
    chartInclusion_chartEmbedSobolev, chartInclusion_chartSchwartzToSobolev]

/-- `chartRecover` commutes with Sobolev inclusions. -/
theorem inclusion_comp_chartRecover (O : OrthoFrame A F V) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    BesselPotentialSpace.inclusion (Int.cast_le.mpr hk) ∘L chartRecover O i χ hχ k₂ =
      chartRecover O i χ hχ k₁ ∘L
        chartInclusion (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk := by
  refine chartSobolev_clm_ext fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, chartRecover_chartSchwartzToSobolev,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    chartInclusion_chartSchwartzToSobolev]

theorem inclusion_comp_chartRecoverEta (O : OrthoFrame A F V) (i : Fin A.m) {k₁ k₂ : ℤ}
    (hk : k₁ ≤ k₂) :
    BesselPotentialSpace.inclusion (Int.cast_le.mpr hk) ∘L chartRecoverEta O i k₂ =
      chartRecoverEta O i k₁ ∘L
        chartInclusion (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk :=
  inclusion_comp_chartRecover O i (A.η i) (tsupport_η_subset_dom A i) hk

theorem inclusion_comp_chartRecoverZeta (O : OrthoFrame A F V) (i : Fin A.m) {k₁ k₂ : ℤ}
    (hk : k₁ ≤ k₂) :
    BesselPotentialSpace.inclusion (Int.cast_le.mpr hk) ∘L chartRecoverZeta O i k₂ =
      chartRecoverZeta O i k₁ ∘L
        chartInclusion (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk :=
  inclusion_comp_chartRecover O i (A.ζ i) (tsupport_ζ_subset_dom A i) hk

/-- Multiplying a recovered chart function (`χ * γ_i = γ_i`) by `chartWeightSchwartz A i` yields
the `i`-th slot of `glueProj O k`. -/
theorem smulLeftCLM_chartWeight_chartRecover (O : OrthoFrame A F V) (i : Fin A.m)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i)
    (hχγ : ∀ x, χ x * A.γ i x = A.γ i x) (k : ℤ)
    (u : ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k) :
    BesselPotentialSpace.smulLeftCLM (k : ℝ) (chartWeightSchwartz A i)
        (chartRecover O i χ hχ k u) =
      (glueProj O k u).ofLp i := by
  have heq : BesselPotentialSpace.smulLeftCLM (k : ℝ) (chartWeightSchwartz A i) ∘L
        chartRecover O i χ hχ k =
      chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k i ∘L glueProj O k := by
    refine chartSobolev_clm_ext fun w ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, chartRecover_chartSchwartzToSobolev,
      chartProjCLM_apply, glueProj_chartSchwartzToSobolev, chartEmbedSobolev_apply,
      chartSchwartzToSobolev_apply_ofLp]
    refine BesselPotentialSpace.ext ?_
    rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    congr 1
    ext y a
    rw [SchwartzMap.smulLeftCLM_apply_apply (chartWeightSchwartz A i).hasTemperateGrowth,
      PiLp.smul_apply, smul_eq_mul, chartWeightSchwartz_apply, chartPullSchwartz_apply_ofLp,
      chartEmbed_apply_ofLp, chartPullSection_apply, chartPullSection_apply, A.chartWeight_def]
    by_cases hy : y ∈ ball 0 (A.radius i)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have hmul : A.γ i (A.csymm i y) * Real.sqrt (A.density i y) * χ (A.csymm i y) =
          A.γ i (A.csymm i y) * Real.sqrt (A.density i y) := by
        calc A.γ i (A.csymm i y) * Real.sqrt (A.density i y) * χ (A.csymm i y)
            = (χ (A.csymm i y) * A.γ i (A.csymm i y)) * Real.sqrt (A.density i y) := by ring
          _ = A.γ i (A.csymm i y) * Real.sqrt (A.density i y) := by rw [hχγ]
      let fr := (O.frameCoord i (A.csymm i y) a ((sectionOfTuple O w).re (A.csymm i y)) : ℂ)
      let fi := (O.frameCoord i (A.csymm i y) a ((sectionOfTuple O w).im (A.csymm i y)) : ℂ)
      simp only [Complex.ofReal_mul]
      calc ((A.γ i (A.csymm i y) : ℂ) * (Real.sqrt (A.density i y) : ℂ)) *
              ((χ (A.csymm i y) : ℂ) * fr + Complex.I * ((χ (A.csymm i y) : ℂ) * fi))
          = (((A.γ i (A.csymm i y) * Real.sqrt (A.density i y) * χ (A.csymm i y) : ℝ) : ℂ)) *
              (fr + Complex.I * fi) := by
              simp only [Complex.ofReal_mul]
              ring
        _ = ((A.γ i (A.csymm i y) : ℂ) * (Real.sqrt (A.density i y) : ℂ)) *
              (fr + Complex.I * fi) := by
              rw [hmul, Complex.ofReal_mul]
    · simp [Set.indicator_of_notMem hy]
  exact congrArg (fun T ↦ T u) heq

/-- `glueProj O 0` is self-adjoint with respect to the `ChartSobolev ... 0` inner product. -/
theorem inner_glueProj_zero (O : OrthoFrame A F V)
    (u v : ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m 0) :
    inner ℂ (glueProj O 0 u) v = inner ℂ u (glueProj O 0 v) := by
  have h1 : ∀ u₀ : Fin A.m → 𝓢(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))),
      ∀ v₀ : Fin A.m → 𝓢(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))),
      inner ℂ (glueProj O 0 (chartSchwartzToSobolev _ _ _ 0 u₀))
          (chartSchwartzToSobolev _ _ _ 0 v₀) =
        inner ℂ (chartSchwartzToSobolev _ _ _ 0 u₀)
          (glueProj O 0 (chartSchwartzToSobolev _ _ _ 0 v₀)) := by
    intro u₀ v₀
    have hγ_dom : ∀ k : Fin A.m, tsupport (A.γ k : M → ℝ) ⊆ A.dom k := fun k ↦
      A.dom_eq k ▸ A.tsupport_γ_subset k
    have hL : inner ℂ (glueProj O 0 (chartSchwartzToSobolev _ _ _ 0 u₀))
        (chartSchwartzToSobolev _ _ _ 0 v₀) =
        ∑ i : Fin A.m, ∑ j : Fin A.m,
          ∫ y in A.overlap i j,
            (lefTransWt A (A.γ i) i j true y : ℂ) *
              inner ℂ (matrixCLM (fun a b z ↦ O.transMat i j (A.csymm i z) a b) y
                (u₀ j (A.transition i j y))) (v₀ i y) := by
      rw [glueProj_chartSchwartzToSobolev, chartEmbedSobolev_apply,
        inner_chartSchwartzToSobolev_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsch (y : CoordinateSpace (Module.finrank ℝ E)) :
          chartEmbed O (sectionOfTuple O u₀) i y =
            ∑ j : Fin A.m,
              pullbackSchwartz (chartTransitionDiffeo A i j)
                (transMatCLM O (A.γ i) i j true)
                (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
                  (hγ_dom i) true).1
                (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
                  (hγ_dom i) true).2.1
                (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
                  (hγ_dom i) true).2.2 (u₀ j) y := by
        refine PiLp.ext fun a ↦ ?_
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        have hval : (chartEmbed O (sectionOfTuple O u₀) i y).ofLp a =
            (chartSectionSchwartzFun O (A.γ i) true i (sectionOfTuple O u₀) y).ofLp a := by
          rw [chartEmbed_apply_ofLp, chartSectionSchwartzFun_apply_ofLp, A.chartWeight_def]
          by_cases hy : y ∈ ball 0 (A.radius i)
          · simp [Set.indicator_of_mem hy]
          · simp [Set.indicator_of_notMem hy]
        rw [hval]
        exact (chartRecover_pointwise_schwartz O i (A.γ i) (hγ_dom i) true u₀ y a).symm
      have hsum_int : ∀ j : Fin A.m,
          Integrable (fun y ↦ inner ℂ
            (pullbackSchwartz (chartTransitionDiffeo A i j)
              (transMatCLM O (A.γ i) i j true)
              (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
                (hγ_dom i) true).1
              (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
                (hγ_dom i) true).2.1
              (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
                (hγ_dom i) true).2.2 (u₀ j) y) (v₀ i y)) := fun j ↦ by
        let w := pullbackSchwartz (chartTransitionDiffeo A i j) (transMatCLM O (A.γ i) i j true)
          (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
            (hγ_dom i) true).1
          (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
            (hγ_dom i) true).2.1
          (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
            (hγ_dom i) true).2.2 (u₀ j)
        refine (L2.integrable_inner (𝕜 := ℂ) (w.toLp 2) ((v₀ i).toLp 2)).congr ?_
        filter_upwards [w.coeFn_toLp 2 volume, (v₀ i).coeFn_toLp 2 volume] with y hw hv
        rw [hw, hv]
      have hpt : ∀ y, inner ℂ (chartEmbed O (sectionOfTuple O u₀) i y) (v₀ i y) =
          ∑ j : Fin A.m, inner ℂ
            (pullbackSchwartz (chartTransitionDiffeo A i j)
              (transMatCLM O (A.γ i) i j true)
              (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
                (hγ_dom i) true).1
              (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
                (hγ_dom i) true).2.1
              (contDiff_hasCompactSupport_tsupport_transMatCLM O i j (A.γ i)
                (hγ_dom i) true).2.2 (u₀ j) y) (v₀ i y) := fun y ↦ by
        rw [hsch y, sum_inner]
      rw [integral_congr_ae (.of_forall hpt), integral_finsetSum _ fun j _ ↦ hsum_int j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_indicator (A.isOpen_overlap i j).measurableSet]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [pullbackSchwartz_apply, transMatCLM, smul_apply, inner_smul_left, Complex.conj_ofReal]
      by_cases hyv : y ∈ A.overlap i j
      · rw [Set.indicator_of_mem hyv]
        rfl
      · rw [Set.indicator_of_notMem hyv, lefTransWt, Set.indicator_of_notMem hyv,
          Complex.ofReal_zero, zero_mul]
    have hR : inner ℂ (chartSchwartzToSobolev _ _ _ 0 u₀)
        (glueProj O 0 (chartSchwartzToSobolev _ _ _ 0 v₀)) =
        ∑ i : Fin A.m, ∑ j : Fin A.m,
          ∫ z in A.overlap j i,
            (lefTransWt A (A.γ j) j i true z : ℂ) *
              inner ℂ (u₀ j z)
                (matrixCLM (fun a b w ↦ O.transMat j i (A.csymm j w) a b) z
                  (v₀ i (A.transition j i z))) := by
      rw [glueProj_chartSchwartzToSobolev, chartEmbedSobolev_apply,
        inner_chartSchwartzToSobolev_zero, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsch (z : CoordinateSpace (Module.finrank ℝ E)) :
          chartEmbed O (sectionOfTuple O v₀) j z =
            ∑ i : Fin A.m,
              pullbackSchwartz (chartTransitionDiffeo A j i)
                (transMatCLM O (A.γ j) j i true)
                (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
                  (hγ_dom j) true).1
                (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
                  (hγ_dom j) true).2.1
                (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
                  (hγ_dom j) true).2.2 (v₀ i) z := by
        refine PiLp.ext fun a ↦ ?_
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        have hval : (chartEmbed O (sectionOfTuple O v₀) j z).ofLp a =
            (chartSectionSchwartzFun O (A.γ j) true j (sectionOfTuple O v₀) z).ofLp a := by
          rw [chartEmbed_apply_ofLp, chartSectionSchwartzFun_apply_ofLp, A.chartWeight_def]
          by_cases hz : z ∈ ball 0 (A.radius j)
          · simp [Set.indicator_of_mem hz]
          · simp [Set.indicator_of_notMem hz]
        rw [hval]
        exact (chartRecover_pointwise_schwartz O j (A.γ j) (hγ_dom j) true v₀ z a).symm
      have hsum_int : ∀ i : Fin A.m,
          Integrable (fun z ↦ inner ℂ (u₀ j z)
            (pullbackSchwartz (chartTransitionDiffeo A j i)
              (transMatCLM O (A.γ j) j i true)
              (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
                (hγ_dom j) true).1
              (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
                (hγ_dom j) true).2.1
              (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
                (hγ_dom j) true).2.2 (v₀ i) z)) := fun i ↦ by
        let w := pullbackSchwartz (chartTransitionDiffeo A j i) (transMatCLM O (A.γ j) j i true)
          (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
            (hγ_dom j) true).1
          (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
            (hγ_dom j) true).2.1
          (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
            (hγ_dom j) true).2.2 (v₀ i)
        refine (L2.integrable_inner (𝕜 := ℂ) ((u₀ j).toLp 2) (w.toLp 2)).congr ?_
        filter_upwards [(u₀ j).coeFn_toLp 2 volume, w.coeFn_toLp 2 volume] with z hu hw
        rw [hu, hw]
      have hpt : ∀ z, inner ℂ (u₀ j z) (chartEmbed O (sectionOfTuple O v₀) j z) =
          ∑ i : Fin A.m, inner ℂ (u₀ j z)
            (pullbackSchwartz (chartTransitionDiffeo A j i)
              (transMatCLM O (A.γ j) j i true)
              (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
                (hγ_dom j) true).1
              (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
                (hγ_dom j) true).2.1
              (contDiff_hasCompactSupport_tsupport_transMatCLM O j i (A.γ j)
                (hγ_dom j) true).2.2 (v₀ i) z) := fun z ↦ by
        rw [hsch z, inner_sum]
      rw [integral_congr_ae (.of_forall hpt), integral_finsetSum _ fun i _ ↦ hsum_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_indicator (A.isOpen_overlap j i).measurableSet]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [pullbackSchwartz_apply, transMatCLM, smul_apply, inner_smul_right]
      by_cases hzv : z ∈ A.overlap j i
      · rw [Set.indicator_of_mem hzv]
        rfl
      · rw [Set.indicator_of_notMem hzv, lefTransWt, Set.indicator_of_notMem hzv,
          Complex.ofReal_zero, zero_mul]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hf' : ∀ y ∈ A.overlap i j,
        HasFDerivWithinAt (A.transition i j) (fderiv ℝ (A.transition i j) y) (A.overlap i j) y :=
      fun y hy ↦
        HasFDerivAt.hasFDerivWithinAt
          ((A.contDiffAt_transition hy).differentiableAt (by simp)).hasFDerivAt
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
      (A.isOpen_overlap i j).measurableSet hf' (A.injOn_transition i j)
      (fun z ↦ (lefTransWt A (A.γ j) j i true z : ℂ) *
        inner ℂ (u₀ j z)
          (matrixCLM (fun a b w ↦ O.transMat j i (A.csymm j w) a b) z
            (v₀ i (A.transition j i z))))
    rw [A.transition_image_overlap i j] at hcov
    rw [hcov]
    refine setIntegral_congr_fun (A.isOpen_overlap i j).measurableSet fun y hy ↦ ?_
    have hty : A.transition i j y ∈ A.overlap j i := A.transition_mem_overlap hy
    have hcs : A.csymm j (A.transition i j y) = A.csymm i y := A.csymm_transition hy
    have htt : A.transition j i (A.transition i j y) = y := A.transition_transition hy
    have hinner :
        inner ℂ (matrixCLM (fun a b z ↦ O.transMat i j (A.csymm i z) a b) y
            (u₀ j (A.transition i j y))) (v₀ i y) =
          inner ℂ (u₀ j (A.transition i j y))
            (matrixCLM (fun a b w ↦ O.transMat j i (A.csymm j w) a b) (A.transition i j y)
              (v₀ i y)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        matrixCLM_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
        Finset.mul_sum, Finset.sum_mul, hcs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have htr : O.transMat j i (A.csymm i y) b a = O.transMat i j (A.csymm i y) a b := by
        have h := congrFun (congrFun (O.transMat_transpose i j (A.csymm i y)) b) a
        simpa [Matrix.transpose_apply] using h.symm
      rw [htr]
      ring
    have hw_eq : lefTransWt A (A.γ i) i j true y =
        |(fderiv ℝ (A.transition i j) y).det| *
          lefTransWt A (A.γ j) j i true (A.transition i j y) := by
      rw [lefTransWt, lefTransWt, Set.indicator_of_mem hy, Set.indicator_of_mem hty, hcs, htt]
      simp only [↓reduceIte]
      have hdi : 0 < A.density i y := A.density_pos (A.overlap_eq i j ▸ hy).1
      have hdj : 0 < A.density j (A.transition i j y) :=
        A.density_pos (A.overlap_eq j i ▸ hty).1
      have hcoc := A.density_cocycle hy
      have hsq_eq : Real.sqrt (A.density i y) =
          Real.sqrt (A.density j (A.transition i j y)) *
            Real.sqrt |(fderiv ℝ (A.transition i j) y).det| := by
        rw [hcoc, Real.sqrt_mul (le_of_lt hdj)]
      have hsq_j_ne : Real.sqrt (A.density j (A.transition i j y)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hdj)
      have hsq_i_ne : Real.sqrt (A.density i y) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hdi)
      have hdet_sq : (Real.sqrt |(fderiv ℝ (A.transition i j) y).det|) ^ 2 =
          |(fderiv ℝ (A.transition i j) y).det| := Real.sq_sqrt (abs_nonneg _)
      rw [← hdet_sq, hsq_eq]
      field_simp [hsq_j_ne, hsq_i_ne]
    rw [htt, ← hinner, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← hw_eq]
  have h2 : ∀ u₀, ∀ v,
      inner ℂ (glueProj O 0 (chartSchwartzToSobolev _ _ _ 0 u₀)) v =
        inner ℂ (chartSchwartzToSobolev _ _ _ 0 u₀) (glueProj O 0 v) := fun u₀ v ↦ by
    have hcontL : Continuous fun w ↦
        inner ℂ (glueProj O 0 (chartSchwartzToSobolev _ _ _ 0 u₀)) w :=
      continuous_const.inner continuous_id
    have hcontR : Continuous fun w ↦
        inner ℂ (chartSchwartzToSobolev _ _ _ 0 u₀) (glueProj O 0 w) :=
      continuous_const.inner (glueProj O 0).continuous
    exact congrFun ((denseRange_chartSchwartzToSobolev _ _ _ 0).equalizer
      hcontL hcontR (funext (h1 u₀))) v
  have hcontL : Continuous fun w ↦ inner ℂ (glueProj O 0 w) v :=
    (glueProj O 0).continuous.inner continuous_const
  have hcontR : Continuous fun w ↦ inner ℂ w (glueProj O 0 v) :=
    continuous_id.inner continuous_const
  exact congrFun ((denseRange_chartSchwartzToSobolev _ _ _ 0).equalizer
    hcontL hcontR (funext fun u₀ ↦ h2 u₀ v)) u

/-- Symmetry of `glueProj` under the `H^k`–`H^{-k}` pairing `chartPairing`. -/
theorem chartPairing_glueProj (O : OrthoFrame A F V) (k : ℤ)
    (u : ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k)
    (v : ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m (-k)) :
    chartPairing _ _ _ k (glueProj O k u) v = chartPairing _ _ _ k u (glueProj O (-k) v) := by
  have h1 : ∀ u₀, ∀ v,
      chartPairing _ _ _ k (glueProj O k (chartSchwartzToSobolev _ _ _ k u₀)) v =
        chartPairing _ _ _ k (chartSchwartzToSobolev _ _ _ k u₀) (glueProj O (-k) v) :=
    fun u₀ v ↦ by
      have hcontL := continuous_chartPairing_right (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k
        (glueProj O k (chartSchwartzToSobolev _ _ _ k u₀))
      have hcontR := (continuous_chartPairing_right (Module.finrank ℝ E) (Module.finrank ℝ F)
        A.m k (chartSchwartzToSobolev _ _ _ k u₀)).comp (glueProj O (-k)).continuous
      refine congrFun ((denseRange_chartSchwartzToSobolev _ _ _ (-k)).equalizer hcontL hcontR
        (funext fun v₀ ↦ ?_)) v
      dsimp only [Function.comp_apply]
      rw [glueProj_chartSchwartzToSobolev, glueProj_chartSchwartzToSobolev,
        chartEmbedSobolev_apply, chartEmbedSobolev_apply,
        chartPairing_chartSchwartzToSobolev, chartPairing_chartSchwartzToSobolev,
        ← chartEmbedSobolev_apply O 0, ← glueProj_chartSchwartzToSobolev O 0 u₀,
        inner_glueProj_zero O, glueProj_chartSchwartzToSobolev O 0 v₀,
        chartEmbedSobolev_apply]
  have hcontL := (continuous_chartPairing_left (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k
    v).comp (glueProj O k).continuous
  have hcontR := continuous_chartPairing_left (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k
    (glueProj O (-k) v)
  exact congrFun ((denseRange_chartSchwartzToSobolev _ _ _ k).equalizer hcontL hcontR
    (funext fun u₀ ↦ h1 u₀ v)) u

end GluingOperators

/-! ### 2. Global Sobolev Subspaces, Rellich Compactness, and Smooth Identification -/

section GlobalSobolevSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The global Sobolev space `H^k(M, V ⊗ ℂ)` realized as the closed range of the gluing
projection `glueProj O k` inside `ChartSobolev`. -/
def GlobalSobolev (O : OrthoFrame A F V) (k : ℤ) :
    Submodule ℂ (ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k) :=
  LinearMap.range (glueProj O k).toLinearMap

theorem mem_globalSobolev_iff (O : OrthoFrame A F V) (k : ℤ)
    (u : ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k) :
    u ∈ GlobalSobolev O k ↔ glueProj O k u = u := by
  constructor
  · rintro ⟨w, rfl⟩
    exact congrArg (fun T ↦ T w) (glueProj_comp_glueProj O k)
  · intro hu
    exact ⟨u, hu⟩

theorem isClosed_globalSobolev (O : OrthoFrame A F V) (k : ℤ) :
    IsClosed (GlobalSobolev O k : Set (ChartSobolev (Module.finrank ℝ E)
      (Module.finrank ℝ F) A.m k)) := by
  have heq : (GlobalSobolev O k : Set (ChartSobolev (Module.finrank ℝ E)
      (Module.finrank ℝ F) A.m k)) = {u | glueProj O k u = u} := by
    ext u
    exact mem_globalSobolev_iff O k u
  rw [heq]
  exact isClosed_eq (glueProj O k).continuous continuous_id

instance completeSpace_globalSobolev (O : OrthoFrame A F V) (k : ℤ) :
    CompleteSpace (GlobalSobolev O k) :=
  (isClosed_globalSobolev O k).completeSpace_coe

/-- Continuous projection `ChartSobolev k →L[ℂ] GlobalSobolev O k`. -/
def globalProj (O : OrthoFrame A F V) (k : ℤ) :
    ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k →L[ℂ] GlobalSobolev O k :=
  (glueProj O k).codRestrict (GlobalSobolev O k) fun u ↦ ⟨u, rfl⟩

@[simp]
theorem globalProj_coe (O : OrthoFrame A F V) (k : ℤ)
    (u : ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k) :
    ((globalProj O k u : GlobalSobolev O k) : ChartSobolev _ _ _ k) = glueProj O k u := rfl

@[simp]
theorem globalProj_subtype (O : OrthoFrame A F V) (k : ℤ) (u : GlobalSobolev O k) :
    globalProj O k u.1 = u := by
  apply Subtype.ext
  exact (mem_globalSobolev_iff O k u.1).mp u.2

/-- Smooth-section embedding into `GlobalSobolev O k`. -/
def chartEmbedGlobal (O : OrthoFrame A F V) (k : ℤ) :
    ComplexPair (Cₛ^∞⟮I; F, V⟯) →ₗ[ℂ] GlobalSobolev O k :=
  (chartEmbedSobolev O k).codRestrict (GlobalSobolev O k) fun s ↦
    (mem_globalSobolev_iff O k _).mpr (glueProj_chartEmbedSobolev O k s)

@[simp]
theorem chartEmbedGlobal_coe (O : OrthoFrame A F V) (k : ℤ) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    ((chartEmbedGlobal O k s : GlobalSobolev O k) : ChartSobolev _ _ _ k) =
      chartEmbedSobolev O k s := rfl

theorem chartEmbedGlobal_injective (O : OrthoFrame A F V) (k : ℤ) :
    Function.Injective (chartEmbedGlobal O k) := fun _ _ h ↦
  chartEmbedSobolev_injective O k (congrArg Subtype.val h)

theorem inner_chartEmbedGlobal_zero (O : OrthoFrame A F V) (s t : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    inner ℂ (chartEmbedGlobal O 0 s) (chartEmbedGlobal O 0 t) = complexAtlasInner O s t :=
  inner_chartEmbedSobolev_zero O s t

/-- Smooth global sections are dense in `GlobalSobolev O k` for every `k : ℤ`. -/
theorem denseRange_chartEmbedGlobal (O : OrthoFrame A F V) (k : ℤ) :
    DenseRange (chartEmbedGlobal O k) := by
  have hsub : Set.range (fun u ↦ globalProj O k (chartSchwartzToSobolev _ _ _ k u)) ⊆
      Set.range (chartEmbedGlobal O k) := by
    rintro _ ⟨u, rfl⟩
    refine ⟨sectionOfTuple O u, ?_⟩
    apply Subtype.ext
    exact (glueProj_chartSchwartzToSobolev O k u).symm
  have hsurj : Function.Surjective (globalProj O k) := fun u ↦ ⟨u.1, globalProj_subtype O k u⟩
  have hdense : DenseRange (fun u ↦ globalProj O k (chartSchwartzToSobolev _ _ _ k u)) :=
    hsurj.denseRange.comp (denseRange_chartSchwartzToSobolev _ _ _ k) (globalProj O k).continuous
  exact hdense.mono hsub

/-- Two continuous linear maps on `GlobalSobolev O k` agreeing on smooth sections are equal. -/
theorem globalSobolev_clm_ext {k : ℤ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (O : OrthoFrame A F V) {S T : GlobalSobolev O k →L[ℂ] E'}
    (h : ∀ s, S (chartEmbedGlobal O k s) = T (chartEmbedGlobal O k s)) :
    S = T :=
  ContinuousLinearMap.ext fun u ↦
    congrFun ((denseRange_chartEmbedGlobal O k).equalizer
      S.continuous T.continuous (funext h)) u

/-- Global Sobolev inclusion `GlobalSobolev O k₂ →L[ℂ] GlobalSobolev O k₁` for `k₁ ≤ k₂`. -/
def globalInclusion (O : OrthoFrame A F V) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    GlobalSobolev O k₂ →L[ℂ] GlobalSobolev O k₁ :=
  (chartInclusion (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk ∘L
      (GlobalSobolev O k₂).subtypeL).codRestrict (GlobalSobolev O k₁) fun u ↦ by
    rw [mem_globalSobolev_iff]
    have hcomm := congrArg (fun T ↦ T u.1) (chartInclusion_comp_glueProj O hk)
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype] at hcomm ⊢
    rw [← hcomm, (mem_globalSobolev_iff O k₂ u.1).mp u.2]

@[simp]
theorem globalInclusion_coe (O : OrthoFrame A F V) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂)
    (u : GlobalSobolev O k₂) :
    ((globalInclusion O hk u : GlobalSobolev O k₁) : ChartSobolev _ _ _ k₁) =
      chartInclusion (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk u.1 := rfl

@[simp]
theorem globalInclusion_chartEmbedGlobal (O : OrthoFrame A F V) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    globalInclusion O hk (chartEmbedGlobal O k₂ s) = chartEmbedGlobal O k₁ s := by
  apply Subtype.ext
  exact chartInclusion_chartEmbedSobolev O hk s

theorem globalInclusion_self (O : OrthoFrame A F V) (k : ℤ) (u : GlobalSobolev O k) :
    globalInclusion O (le_refl k) u = u := by
  apply Subtype.ext
  exact chartInclusion_self _ _ _ k u.1

theorem globalInclusion_comp (O : OrthoFrame A F V) {k₁ k₂ k₃ : ℤ} (h₁₂ : k₁ ≤ k₂)
    (h₂₃ : k₂ ≤ k₃) (u : GlobalSobolev O k₃) :
    globalInclusion O h₁₂ (globalInclusion O h₂₃ u) = globalInclusion O (h₁₂.trans h₂₃) u := by
  apply Subtype.ext
  exact chartInclusion_comp _ _ _ h₁₂ h₂₃ u.1

theorem globalInclusion_injective (O : OrthoFrame A F V) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    Function.Injective (globalInclusion O hk) := fun _ _ h ↦
  Subtype.ext (chartInclusion_injective _ _ _ hk (congrArg Subtype.val h))

theorem norm_globalInclusion_apply_le (O : OrthoFrame A F V) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂)
    (u : GlobalSobolev O k₂) :
    ‖globalInclusion O hk u‖ ≤ ‖u‖ :=
  norm_chartInclusion_apply_le _ _ _ hk u.1

/-- Nondegeneracy of `chartPairing` restricted to `GlobalSobolev O (-k)` tested against smooth
sections. -/
theorem eq_zero_of_chartPairing_chartEmbedGlobal_eq_zero (O : OrthoFrame A F V) (k : ℤ)
    (v : GlobalSobolev O (-k))
    (hv : ∀ s : ComplexPair (Cₛ^∞⟮I; F, V⟯),
      chartPairing _ _ _ k (chartEmbedGlobal O k s).1 v.1 = 0) : v = 0 := by
  have hall : ∀ u : GlobalSobolev O k, chartPairing _ _ _ k u.1 v.1 = 0 := by
    have hcontL : Continuous fun u : GlobalSobolev O k ↦ chartPairing _ _ _ k u.1 v.1 :=
      (continuous_chartPairing_left _ _ _ k v.1).comp (GlobalSobolev O k).subtypeL.continuous
    exact fun u ↦ congrFun ((denseRange_chartEmbedGlobal O k).equalizer
      hcontL continuous_const (funext hv)) u
  apply Subtype.ext
  refine eq_zero_of_chartPairing_eq_zero _ _ _ k v.1 fun z ↦ ?_
  have hv_fix : glueProj O (-k) v.1 = v.1 := (mem_globalSobolev_iff O (-k) v.1).mp v.2
  rw [← hv_fix, ← chartPairing_glueProj O k z v.1]
  exact hall (globalProj O k z)

/-- Every `u : GlobalSobolev O k` has its `i`-th chart slot fixed by multiplication with
`chartWeightCutSchwartz A i`. -/
theorem smulLeftCLM_chartWeightCut_eq_self (O : OrthoFrame A F V) (i : Fin A.m) (k : ℤ)
    (u : GlobalSobolev O k) :
    BesselPotentialSpace.smulLeftCLM (k : ℝ) (chartWeightCutSchwartz A i) (u.1.ofLp i) =
      u.1.ofLp i := by
  have heq : (BesselPotentialSpace.smulLeftCLM (k : ℝ) (chartWeightCutSchwartz A i) ∘L
        chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k i ∘L
        (GlobalSobolev O k).subtypeL) =
      chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k i ∘L
        (GlobalSobolev O k).subtypeL := by
    refine globalSobolev_clm_ext O fun s ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      chartEmbedGlobal_coe, chartProjCLM_apply, chartEmbedSobolev_apply,
      chartSchwartzToSobolev_apply_ofLp]
    refine BesselPotentialSpace.ext ?_
    rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    congr 1
    ext y a
    rw [SchwartzMap.smulLeftCLM_apply_apply (chartWeightCutSchwartz A i).hasTemperateGrowth,
      PiLp.smul_apply, smul_eq_mul, chartEmbed_apply_ofLp, ← mul_assoc,
      chartWeightCutSchwartz_mul_chartWeight]
  exact congrArg (fun T ↦ T u) heq

/-- On `GlobalSobolev O k`, multiplying `chartRecoverEta O i k u.1` by `chartWeightSchwartz A i`
returns `u.1.ofLp i`. -/
theorem smulLeftCLM_chartWeight_chartRecoverEta (O : OrthoFrame A F V) (i : Fin A.m) (k : ℤ)
    (u : GlobalSobolev O k) :
    BesselPotentialSpace.smulLeftCLM (k : ℝ) (chartWeightSchwartz A i)
        (chartRecoverEta O i k u.1) =
      u.1.ofLp i := by
  rw [chartRecoverEta, smulLeftCLM_chartWeight_chartRecover O i (A.η i)
    (tsupport_η_subset_dom A i) (A.η_mul_γ i) k u.1, (mem_globalSobolev_iff O k u.1).mp u.2]

/-- On `GlobalSobolev O k`, multiplying `chartRecoverZeta O i k u.1` by `chartWeightSchwartz A i`
returns `u.1.ofLp i`. -/
theorem smulLeftCLM_chartWeight_chartRecoverZeta (O : OrthoFrame A F V) (i : Fin A.m) (k : ℤ)
    (u : GlobalSobolev O k) :
    BesselPotentialSpace.smulLeftCLM (k : ℝ) (chartWeightSchwartz A i)
        (chartRecoverZeta O i k u.1) =
      u.1.ofLp i := by
  have hζγ : ∀ x, A.ζ i x * A.γ i x = A.γ i x := fun x ↦ by
    calc A.ζ i x * A.γ i x = A.ζ i x * (A.η i x * A.γ i x) := by rw [A.η_mul_γ]
      _ = (A.ζ i x * A.η i x) * A.γ i x := by ring
      _ = A.η i x * A.γ i x := by rw [A.ζ_mul_η]
      _ = A.γ i x := A.η_mul_γ i x
  rw [chartRecoverZeta, smulLeftCLM_chartWeight_chartRecover O i (A.ζ i)
    (tsupport_ζ_subset_dom A i) hζγ k u.1, (mem_globalSobolev_iff O k u.1).mp u.2]

/-- **Rellich compactness on `M`**: for `k₁ < k₂`, the global Sobolev inclusion
`GlobalSobolev O k₂ →L[ℂ] GlobalSobolev O k₁` is a compact operator. -/
theorem isCompactOperator_globalInclusion (O : OrthoFrame A F V) {k₁ k₂ : ℤ} (hk : k₁ < k₂) :
    IsCompactOperator (globalInclusion O hk.le) := by
  have hdecomp : globalInclusion O hk.le =
      globalProj O k₁ ∘L
        (∑ i : Fin A.m,
          chartSingleCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k₁ i ∘L
            (BesselPotentialSpace.inclusion (Int.cast_le.mpr hk.le) ∘L
              BesselPotentialSpace.smulLeftCLM (k₂ : ℝ) (chartWeightCutSchwartz A i)) ∘L
            chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k₂ i ∘L
            (GlobalSobolev O k₂).subtypeL) := by
    ext1 u
    apply Subtype.ext
    simp only [globalInclusion_coe, ContinuousLinearMap.comp_apply, globalProj_coe,
      FunLike.coe_sum, Finset.sum_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      chartProjCLM_apply, smulLeftCLM_chartWeightCut_eq_self]
    have hsum : ∑ i : Fin A.m,
        chartSingleCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k₁ i
          (BesselPotentialSpace.inclusion (Int.cast_le.mpr hk.le) (u.1.ofLp i)) =
        chartInclusion (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk.le u.1 :=
      sum_chartSingleCLM_comp_chartProjCLM _ _ _ k₁ (chartInclusion _ _ _ hk.le u.1)
    rw [hsum]
    have hmem : chartInclusion (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk.le u.1 ∈
        GlobalSobolev O k₁ := (globalInclusion O hk.le u).2
    exact ((mem_globalSobolev_iff O k₁ _).mp hmem).symm
  rw [hdecomp]
  have hsum_comp : IsCompactOperator
      (∑ i : Fin A.m,
        chartSingleCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k₁ i ∘L
          (BesselPotentialSpace.inclusion (Int.cast_le.mpr hk.le) ∘L
            BesselPotentialSpace.smulLeftCLM (k₂ : ℝ) (chartWeightCutSchwartz A i)) ∘L
          chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k₂ i ∘L
          (GlobalSobolev O k₂).subtypeL) := by
    have hzero : IsCompactOperator (0 : GlobalSobolev O k₂ →L[ℂ]
        ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k₁) :=
      isCompactOperator_zero
    refine Finset.sum_induction _ (fun T ↦ IsCompactOperator T) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      hzero fun i _ ↦ ?_
    have hrel := BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM
      (E := CoordinateSpace (Module.finrank ℝ E))
      (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
      (chartWeightCutSchwartz A i) (Int.cast_lt.mpr hk)
    exact ((hrel.comp_clm (chartProjCLM _ _ _ k₂ i ∘L (GlobalSobolev O k₂).subtypeL)).clm_comp
      (chartSingleCLM _ _ _ k₁ i))
  rw [ContinuousLinearMap.coe_comp, FunLike.coe_sum]
  exact hsum_comp.clm_comp (globalProj O k₁)

private theorem toDistr_eq_toLp_intZero {E' F' : Type*} [MeasurableSpace E']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [BorelSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    (w : H^{((0 : ℤ) : ℝ)}(E', F')) :
    w.toDistr = (w.toLp : 𝓢'(E', F')) := by
  have h0 : ((0 : ℤ) : ℝ) = (0 : ℝ) := Int.cast_zero
  revert w
  rw [h0]
  intro w
  have h := BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply (E := E') (F := F') (p := 2) w.toLp
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.symm_apply_apply,
    BesselPotentialSpace.toLpₗᵢ_apply] at h
  exact h

private theorem toLp_toBesselPotentialSpaceCLM_intZero {E' F' : Type*} [MeasurableSpace E']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [BorelSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    (g : 𝓢(E', F')) :
    (SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℤ) : ℝ) 2 g).toLp = g.toLp 2 := by
  have h0 : ((0 : ℤ) : ℝ) = (0 : ℝ) := Int.cast_zero
  rw [h0, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]

/-- **Smooth-section identification**: any element `u₀ : GlobalSobolev O 0` that lifts to
`GlobalSobolev O k` for every `k : ℕ` is the embedding of a unique smooth complexified section
`s : ComplexPair (Cₛ^∞⟮I; F, V⟯)`. -/
theorem exists_chartEmbedGlobal_of_forall_mem_globalSobolev (O : OrthoFrame A F V)
    (u₀ : GlobalSobolev O 0)
    (hlift : ∀ k : ℕ, ∃ uk : GlobalSobolev O k,
      globalInclusion O (Int.natCast_nonneg k) uk = u₀) :
    ∃! s : ComplexPair (Cₛ^∞⟮I; F, V⟯), chartEmbedGlobal O 0 s = u₀ := by
  let n := Module.finrank ℝ E
  let r := Module.finrank ℝ F
  have hchart_schwartz (i : Fin A.m) :
      ∃ g : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)),
        SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℤ) : ℝ) 2 g = u₀.1.ofLp i := by
    have hmem_sob (m : ℕ) :
        ∃ g : CoordinateSpace n → EuclideanSpace ℂ (Fin r),
          ContDiff ℝ m g ∧ (u₀.1.ofLp i).toLp =ᵐ[volume] g := by
      let k : ℕ := n + m + 1
      obtain ⟨uk, huk⟩ := hlift k
      have hi_inc : BesselPotentialSpace.inclusion (Int.cast_le.mpr (Int.natCast_nonneg k))
          (uk.1.ofLp i) = u₀.1.ofLp i :=
        congrArg (fun w ↦ w.1.ofLp i) huk
      have hu_distr : ((u₀.1.ofLp i).toLp : 𝓢'(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) =
          (uk.1.ofLp i).toDistr := by
        rw [← toDistr_eq_toLp_intZero (u₀.1.ofLp i), ← hi_inc,
          BesselPotentialSpace.toDistr_inclusion]
      have hS : TemperedDistribution.MemSobolev (k : ℝ) 2
          ((u₀.1.ofLp i).toLp : 𝓢'(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :=
        ⟨(uk.1.ofLp i).toLp, by
          have hb := (uk.1.ofLp i).bessel_toDistr_eq_toLp
          rw [← hu_distr] at hb
          exact_mod_cast hb⟩
      have hdim : Module.finrank ℝ (CoordinateSpace n) + 2 * m < 2 * ((k : ℕ) : ℝ) := by
        have hfr : Module.finrank ℝ (CoordinateSpace n) = n := finrank_euclideanSpace_fin
        rw [hfr]
        push_cast [k]
        linarith
      exact hS.exists_contDiff_ae_eq hdim
    obtain ⟨g, hg0, hgae⟩ := hmem_sob 0
    have hcont : Continuous g := hg0.continuous
    have hsmooth : ContDiff ℝ ∞ g := by
      rw [contDiff_infty]
      intro m
      obtain ⟨gm, hgm, hgmae⟩ := hmem_sob m
      have heq : g = gm :=
        (hcont.ae_eq_iff_eq volume hgm.continuous).mp (hgae.symm.trans hgmae)
      exact heq ▸ hgm
    have hcut_ae : (fun y ↦ chartWeightCutSchwartz A i y • g y) =ᵐ[volume] g := by
      have hcut0 := smulLeftCLM_chartWeightCut_eq_self O i 0 u₀
      have h1 := PaperLib.Analysis.Sobolev.coeFn_toLp_smulLeftCLM_intZero
        (chartWeightCutSchwartz A i) (u₀.1.ofLp i)
      rw [hcut0] at h1
      filter_upwards [h1, hgae] with y hy1 hy2
      rw [← hy2, ← hy1, hy2]
    have hcut_eq : ∀ y, chartWeightCutSchwartz A i y • g y = g y :=
      congrFun
        ((((chartWeightCutSchwartz A i).continuous.smul hcont).ae_eq_iff_eq volume hcont).mp
          hcut_ae)
    have hcs : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (A.radius i))
        fun y hy ↦ ball_subset_closedBall (tsupport_chartWeightCutSchwartz_subset A i ?_)
      refine subset_tsupport _ fun h0 ↦ hy ?_
      have h := hcut_eq y
      rw [h0, zero_smul] at h
      exact h.symm
    let gS : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) := hcs.toSchwartzMap hsmooth
    refine ⟨gS, ?_⟩
    apply BesselPotentialSpace.injective_toLp (CoordinateSpace n) (EuclideanSpace ℂ (Fin r))
      ((0 : ℤ) : ℝ) 2
    rw [toLp_toBesselPotentialSpaceCLM_intZero]
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [gS.coeFn_toLp 2 volume, hgae] with y hy1 hy2
    rw [hy1, hy2]
    exact HasCompactSupport.toSchwartzMap_toFun hcs hsmooth y
  choose gS hgS using hchart_schwartz
  let s : ComplexPair (Cₛ^∞⟮I; F, V⟯) := sectionOfTuple O gS
  refine ⟨s, ?_, fun s' hs' ↦ chartEmbedGlobal_injective O 0 (hs'.trans ?_)⟩
  · apply Subtype.ext
    have htu : chartSchwartzToSobolev n r A.m 0 gS = u₀.1 := by
      refine PiLp.ext fun i ↦ ?_
      exact hgS i
    change chartEmbedSobolev O 0 (sectionOfTuple O gS) = u₀.1
    rw [← glueProj_chartSchwartzToSobolev O 0 gS, htu, (mem_globalSobolev_iff O 0 u₀.1).mp u₀.2]
  · apply Subtype.ext
    have htu : chartSchwartzToSobolev n r A.m 0 gS = u₀.1 := by
      refine PiLp.ext fun i ↦ ?_
      exact hgS i
    change u₀.1 = chartEmbedSobolev O 0 (sectionOfTuple O gS)
    rw [← glueProj_chartSchwartzToSobolev O 0 gS, htu, (mem_globalSobolev_iff O 0 u₀.1).mp u₀.2]

end GlobalSobolevSpace

end TauCeti
