module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticGlue
public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticSymbol
import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic

/-!
# Global Elliptic Operators, Regularity, and Hodge Green Operator

This file lifts differential operators between smooth vector bundles over a closed manifold `M` to
bounded linear maps on the global Sobolev spaces `GlobalSobolev O k`, proves the global elliptic
a priori estimate and one-shot Sobolev regularity lift from the localized pseudodifferential
parametrix (`PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic`), and constructs:

1. `lefDiffOpSob`: global Sobolev realization of any differential operator `D` of order `d`.
2. `laplacianOp`, `lef_apriori_est`, `elliptic_regularity_lift`.
3. `laplacianKer`, `laplacianKerEquiv`, `finiteDimensional_laplacianKer`,
   `exists_poincare_laplacian`, `greenEquiv`, `greenOp`, `greenOp0`, Hodge identities, smoothness
   and symmetry of `greenOp0`.
-/

noncomputable section

open scoped Manifold ContDiff InnerProductSpace FourierTransform SchwartzMap LineDeriv
  BesselPotentialSpace
open Bundle MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open PaperLib

namespace TauCeti

open PaperLib.Geometry.IndexTheory

public section

/-! ### 1. Global Differential Operators on `GlobalSobolev` -/

section GlobalDiffOp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

private theorem lineDerivOp_apply_ofLp {n r : ℕ} (w : CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) (y : CoordinateSpace n) (a : Fin r) :
    (∂_{w} u y).ofLp a =
      ∂_{w} (u.postcompCLM (EuclideanSpace.proj a : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ)) y := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let L : EuclideanSpace ℂ (Fin r) →L[ℝ] ℂ :=
    (EuclideanSpace.proj a : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ).restrictScalars ℝ
  have hcomp :
      ((u.postcompCLM (EuclideanSpace.proj a : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ)) :
          CoordinateSpace n → ℂ) =
        L ∘ (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) := by
    funext z
    exact SchwartzMap.postcompCLM_apply _ u z
  have hfd : HasFDerivAt (L ∘ (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r)))
      (L.comp (fderiv ℝ (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) y)) y :=
    L.hasFDerivAt.comp y (u.differentiableAt (x := y)).hasFDerivAt
  rw [hcomp, hfd.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private theorem iteratedLineDerivOp_apply_ofLp {n r : ℕ} :
    ∀ {m : ℕ} (v : Fin m → CoordinateSpace n)
      (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) (y : CoordinateSpace n) (a : Fin r),
      (∂^{v} u y).ofLp a =
        ∂^{v} (u.postcompCLM (EuclideanSpace.proj a : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ)) y
  | 0, v, u, y, a => by
    simp [SchwartzMap.postcompCLM_apply]
  | m + 1, v, u, y, a => by
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      lineDerivOp_apply_ofLp]
    have hfun :
        (∂^{Fin.tail v} u).postcompCLM
            (EuclideanSpace.proj a : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ) =
          ∂^{Fin.tail v} (u.postcompCLM
            (EuclideanSpace.proj a : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ)) := by
      ext z
      rw [SchwartzMap.postcompCLM_apply]
      exact iteratedLineDerivOp_apply_ofLp (Fin.tail v) u z a
    rw [hfun]

/-- Quantization of `localOpSymbol OV OW D i` on `chartPullSchwartz OV i (A.ζ i) s` equals
`chartPullSchwartz OW i (A.η i) (ComplexPair.map D.1 s)`. -/
theorem quantizeSobolev_localOpSymbol_chartPullSchwartz
    (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (k : ℤ) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    (localOpSymbol OV OW D i).toSymbol.quantizeSobolev
        (hasCompactSpatialSupport_localOpSymbol OV OW D i) (k : ℝ)
        (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (chartPullSchwartz OV i (A.ζ i) (tsupport_ζ_subset_dom A i) s)) =
      SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) - (d : ℝ)) 2
        (chartPullSchwartz OW i (A.η i) (tsupport_η_subset_dom A i) (ComplexPair.map D.1 s)) := by
  refine BesselPotentialSpace.ext ?_
  ext1 φ
  rw [Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  congr 1
  refine PiLp.ext fun b ↦ ?_
  rw [quantizeSchwartzValue_localOpSymbol, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [WithLp.ofLp_sum, Finset.sum_apply, localCoeffCLM_apply]
  have hderiv : ∀ (α : Fin (Module.finrank ℝ E) → ℕ) (a : Fin (Module.finrank ℝ F)),
      (∂^{multiIndexDirs α}
        (chartPullSchwartz OV i (A.ζ i) (tsupport_ζ_subset_dom A i) s) y).ofLp a =
      (coordMultiDeriv (Module.finrank ℝ E) α
        (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s.re) y : ℂ) +
      Complex.I * (coordMultiDeriv (Module.finrank ℝ E) α
        (chartPullSection OV i (A.ζ i) (tsupport_ζ_subset_dom A i) a s.im) y : ℂ) := by
    intro α a
    rw [iteratedLineDerivOp_apply_ofLp]
    refine iteratedLineDerivOp_multiIndexDirs_eq_coordMultiDeriv _ _ _ (fun z ↦ ?_) α y
    rw [SchwartzMap.postcompCLM_apply]
    exact chartPullSchwartz_apply_ofLp OV i (A.ζ i) (tsupport_ζ_subset_dom A i) s z a
  simp_rw [hderiv, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  rw [chartPullSchwartz_apply_ofLp, ComplexPair.map_re, ComplexPair.map_im,
    chartPullSection_apply_D_eq_sum OV OW D i b s.re y,
    chartPullSection_apply_D_eq_sum OV OW D i b s.im y]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Global Sobolev realization `D_k : GlobalSobolev OV k →L[ℂ] GlobalSobolev OW (k - d)` of a
differential operator `D` of order `d`. -/
def lefDiffOpSob (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) (k : ℤ) :
    GlobalSobolev OV k →L[ℂ] GlobalSobolev OW (k - (d : ℤ)) :=
  globalProj OW (k - (d : ℤ)) ∘L
    chartTupleCLM fun i ↦
      BesselPotentialSpace.smulLeftCLM ((k - (d : ℤ) : ℤ) : ℝ) (chartWeightSchwartz A i) ∘L
        BesselPotentialSpace.inclusion (by push_cast; exact le_rfl) ∘L
        (localOpSymbol OV OW D i).toSymbol.quantizeSobolev
          (hasCompactSpatialSupport_localOpSymbol OV OW D i) (k : ℝ) ∘L
        chartRecoverZeta OV i k ∘L
        (GlobalSobolev OV k).subtypeL

@[simp]
theorem diffOpSobolev_chartEmbedGlobal (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) (k : ℤ)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    lefDiffOpSob OV OW D k (chartEmbedGlobal OV k s) =
      chartEmbedGlobal OW (k - (d : ℤ)) (ComplexPair.map D.1 s) := by
  have htup :
      (chartTupleCLM fun i ↦
        BesselPotentialSpace.smulLeftCLM ((k - (d : ℤ) : ℤ) : ℝ) (chartWeightSchwartz A i) ∘L
          BesselPotentialSpace.inclusion (by push_cast; exact le_rfl) ∘L
          (localOpSymbol OV OW D i).toSymbol.quantizeSobolev
            (hasCompactSpatialSupport_localOpSymbol OV OW D i) (k : ℝ) ∘L
          chartRecoverZeta OV i k ∘L
          (GlobalSobolev OV k).subtypeL) (chartEmbedGlobal OV k s) =
        (chartEmbedGlobal OW (k - (d : ℤ)) (ComplexPair.map D.1 s)).1 := by
    refine PiLp.ext fun i ↦ ?_
    simp only [chartTupleCLM_apply_ofLp, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, chartEmbedGlobal_coe, chartRecoverZeta_chartEmbedSobolev,
      quantizeSobolev_localOpSymbol_chartPullSchwartz,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
    rw [← chartRecoverEta_chartEmbedSobolev OW i (k - (d : ℤ)) (ComplexPair.map D.1 s),
      ← chartEmbedGlobal_coe OW (k - (d : ℤ)) (ComplexPair.map D.1 s)]
    exact smulLeftCLM_chartWeight_chartRecoverEta OW i (k - (d : ℤ))
      (chartEmbedGlobal OW (k - (d : ℤ)) (ComplexPair.map D.1 s))
  dsimp only [lefDiffOpSob]
  rw [ContinuousLinearMap.comp_apply, htup, globalProj_subtype]

/-- Chartwise compatibility of `lefDiffOpSob` with `localOpSymbol` quantization and
`chartRecoverEta`/`chartRecoverZeta` on all of `GlobalSobolev OV k`. -/
theorem quantizeSobolev_localOpSymbol_chartRecoverZeta (OV : OrthoFrame A F V)
    (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.m) (k : ℤ) (u : GlobalSobolev OV k) :
    BesselPotentialSpace.inclusion (by push_cast; exact le_rfl)
        ((localOpSymbol OV OW D i).toSymbol.quantizeSobolev
          (hasCompactSpatialSupport_localOpSymbol OV OW D i) (k : ℝ)
          (chartRecoverZeta OV i k u.1)) =
      chartRecoverEta OW i (k - (d : ℤ)) (lefDiffOpSob OV OW D k u).1 := by
  have heq :
      (BesselPotentialSpace.inclusion (by push_cast; exact le_rfl) ∘L
        (localOpSymbol OV OW D i).toSymbol.quantizeSobolev
          (hasCompactSpatialSupport_localOpSymbol OV OW D i) (k : ℝ) ∘L
        chartRecoverZeta OV i k ∘L
        (GlobalSobolev OV k).subtypeL) =
      (chartRecoverEta OW i (k - (d : ℤ)) ∘L
        (GlobalSobolev OW (k - (d : ℤ))).subtypeL ∘L
        lefDiffOpSob OV OW D k) := by
    refine globalSobolev_clm_ext OV fun s ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      chartEmbedGlobal_coe, diffOpSobolev_chartEmbedGlobal, chartRecoverZeta_chartEmbedSobolev,
      quantizeSobolev_localOpSymbol_chartPullSchwartz,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      chartRecoverEta_chartEmbedSobolev]
  exact congrArg (fun T ↦ T u) heq

/-- `lefDiffOpSob` commutes with global Sobolev inclusions. -/
theorem globalInclusion_comp_diffOpSobolev (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    globalInclusion OW (by omega : k₁ - (d : ℤ) ≤ k₂ - (d : ℤ)) ∘L lefDiffOpSob OV OW D k₂ =
      lefDiffOpSob OV OW D k₁ ∘L globalInclusion OV hk := by
  refine globalSobolev_clm_ext OV fun s ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, diffOpSobolev_chartEmbedGlobal,
    globalInclusion_chartEmbedGlobal]

/-- Functoriality of `lefDiffOpSob` under composition of differential operators. -/
theorem diffOpSobolev_comp {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] {Z : M → Type*} [TopologicalSpace (TotalSpace K Z)]
    [∀ x, AddCommGroup (Z x)] [∀ x, Module ℝ (Z x)] [∀ x, TopologicalSpace (Z x)]
    [FiberBundle K Z] [VectorBundle ℝ K Z] [ContMDiffVectorBundle ∞ K Z I]
    (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) (OZ : OrthoFrame A K Z) {d₁ d₂ : ℕ}
    (D₁ : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d₁)
    (D₂ : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; K, Z⟯ d₂) (k : ℤ) :
    lefDiffOpSob OW OZ D₂ (k - (d₁ : ℤ)) ∘L lefDiffOpSob OV OW D₁ k =
      globalInclusion OZ (by omega : k - (d₁ : ℤ) - (d₂ : ℤ) ≤ k - ((d₂ + d₁ : ℕ) : ℤ)) ∘L
        lefDiffOpSob OV OZ ⟨D₂.1.comp D₁.1, comp_mem_differentialOperators D₂.2 D₁.2⟩ k := by
  refine globalSobolev_clm_ext OV fun s ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, diffOpSobolev_chartEmbedGlobal,
    globalInclusion_chartEmbedGlobal]
  congr 1

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
/-- The atlas integral of the zero function is zero. -/
theorem atlasIntegral_zero {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (A : FixedPtAtlas I f U) :
    A.atlasIntegral (fun _ : M ↦ (0 : F')) = 0 := by
  simp [A.atlasIntegral_def]

omit [CompactSpace M] [T2Space M] in
/-- Additivity of `atlasIntegral` for continuous functions on `M`. -/
theorem atlasIntegral_add_of_continuous {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (A : FixedPtAtlas I f U) {g₁ g₂ : M → F'} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    A.atlasIntegral (fun x ↦ g₁ x + g₂ x) = A.atlasIntegral g₁ + A.atlasIntegral g₂ := by
  have hint : ∀ g : M → F', Continuous g → ∀ j : Fin A.m,
      IntegrableOn (fun y ↦ ((A.γ j (A.csymm j y)) ^ 2 * A.density j y) • g (A.csymm j y))
        (ball 0 (A.radius j)) := fun g hg j ↦ by
    have hcb : closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius j) ⊆
        ball 0 (2 * A.radius j) :=
      closedBall_subset_ball (by have := A.radius_pos j; linarith)
    have hcs := (A.csymm_eq j ▸
      continuousOn_centeredChartSymm I fun _ hz ↦ A.target_subset_ball j hz).mono hcb
    have hγ := (A.γ j).2.continuous.continuousOn.comp hcs (Set.mapsTo_univ _ _)
    have hρ : ContinuousOn (A.density j) (closedBall 0 (A.radius j)) := fun z hz ↦
      (A.contDiffAt_density (hcb hz)).continuousAt.continuousWithinAt
    have hg' := hg.continuousOn.comp hcs (Set.mapsTo_univ _ _)
    exact (((hγ.pow 2).mul hρ).smul hg').integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  exact A.atlasIntegral_add (hint g₁ hg₁) (hint g₂ hg₂)

omit [CompactSpace M] [T2Space M] in
/-- Subtraction of `atlasIntegral` for continuous functions on `M`. -/
theorem atlasIntegral_sub_of_continuous {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (A : FixedPtAtlas I f U) {g₁ g₂ : M → F'} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    A.atlasIntegral (fun x ↦ g₁ x - g₂ x) = A.atlasIntegral g₁ - A.atlasIntegral g₂ := by
  have h1 : (fun x ↦ g₁ x - g₂ x) = fun x ↦ g₁ x + ((-1 : ℝ) • g₂) x := by
    funext x; simp [sub_eq_add_neg]
  rw [h1, atlasIntegral_add_of_continuous A hg₁ (hg₂.const_smul (-1 : ℝ)),
    show ((-1 : ℝ) • g₂) = fun x ↦ (-1 : ℝ) • g₂ x from rfl,
    A.atlasIntegral_smul (-1 : ℝ) g₂]
  simp [sub_eq_add_neg]

omit [CompactSpace M] [T2Space M] in
/-- Complexified `atlasIntegral`-symmetry of a differential operator `L`. -/
theorem complexAtlasInner_symm_of_atlasIntegral_symm (O : OrthoFrame A F V) {m : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ m)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (s t : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    complexAtlasInner O (ComplexPair.map L.1 s) t =
      complexAtlasInner O s (ComplexPair.map L.1 t) := by
  rw [complexAtlasInner_def, complexAtlasInner_def, ComplexPair.map_re, ComplexPair.map_im,
    ComplexPair.map_re, ComplexPair.map_im]
  have hre :
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s.re x) (t.re x) +
          O.fiberInner x (L.1 s.im x) (t.im x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s.re x) (L.1 t.re x) +
          O.fiberInner x (s.im x) (L.1 t.im x)) := by
    rw [atlasIntegral_add_of_continuous A (O.contMDiff_fiberInner (L.1 s.re) t.re).continuous
        (O.contMDiff_fiberInner (L.1 s.im) t.im).continuous,
      atlasIntegral_add_of_continuous A (O.contMDiff_fiberInner s.re (L.1 t.re)).continuous
        (O.contMDiff_fiberInner s.im (L.1 t.im)).continuous,
      hL_symm s.re t.re, hL_symm s.im t.im]
  have him :
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s.re x) (t.im x) -
          O.fiberInner x (L.1 s.im x) (t.re x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s.re x) (L.1 t.im x) -
          O.fiberInner x (s.im x) (L.1 t.re x)) := by
    rw [atlasIntegral_sub_of_continuous A (O.contMDiff_fiberInner (L.1 s.re) t.im).continuous
        (O.contMDiff_fiberInner (L.1 s.im) t.re).continuous,
      atlasIntegral_sub_of_continuous A (O.contMDiff_fiberInner s.re (L.1 t.im)).continuous
        (O.contMDiff_fiberInner s.im (L.1 t.re)).continuous,
      hL_symm s.re t.im, hL_symm s.im t.re]
  rw [hre, him]

/-- Distributional symmetry of `lefDiffOpSob` for any `atlasIntegral`-symmetric operator `L` of
order `m`. -/
theorem chartPairing_diffOpSobolev_symm (O : OrthoFrame A F V) {m : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ m)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (u : GlobalSobolev O (m : ℤ)) (v : GlobalSobolev O 0) :
    chartPairing (Module.finrank ℝ E) (Module.finrank ℝ F) A.m (m : ℤ) u.1
        (globalInclusion O (by omega : -(m : ℤ) ≤ 0 - (m : ℤ)) (lefDiffOpSob O O L 0 v)).1 =
      inner ℂ (globalInclusion O (by omega : 0 ≤ (m : ℤ) - (m : ℤ))
        (lefDiffOpSob O O L (m : ℤ) u)) v := by
  have h1 : ∀ s : ComplexPair (Cₛ^∞⟮I; F, V⟯), ∀ v : GlobalSobolev O 0,
      chartPairing (Module.finrank ℝ E) (Module.finrank ℝ F) A.m (m : ℤ)
          (chartEmbedGlobal O (m : ℤ) s).1
          (globalInclusion O (by omega : -(m : ℤ) ≤ 0 - (m : ℤ)) (lefDiffOpSob O O L 0 v)).1 =
        inner ℂ (globalInclusion O (by omega : 0 ≤ (m : ℤ) - (m : ℤ))
          (lefDiffOpSob O O L (m : ℤ) (chartEmbedGlobal O (m : ℤ) s))) v := by
    intro s v
    have hcontL : Continuous fun w : GlobalSobolev O 0 ↦
        chartPairing (Module.finrank ℝ E) (Module.finrank ℝ F) A.m (m : ℤ)
          (chartEmbedGlobal O (m : ℤ) s).1
          (globalInclusion O (by omega : -(m : ℤ) ≤ 0 - (m : ℤ)) (lefDiffOpSob O O L 0 w)).1 :=
      (continuous_chartPairing_right _ _ _ (m : ℤ) _).comp
        ((GlobalSobolev O (-(m : ℤ))).subtypeL.continuous.comp
          ((globalInclusion O (by omega : -(m : ℤ) ≤ 0 - (m : ℤ))).continuous.comp
            (lefDiffOpSob O O L 0).continuous))
    have hcontR : Continuous fun w : GlobalSobolev O 0 ↦
        inner ℂ (globalInclusion O (by omega : 0 ≤ (m : ℤ) - (m : ℤ))
          (lefDiffOpSob O O L (m : ℤ) (chartEmbedGlobal O (m : ℤ) s))) w :=
      continuous_const.inner continuous_id
    refine congrFun ((denseRange_chartEmbedGlobal O 0).equalizer hcontL hcontR
      (funext fun t ↦ ?_)) v
    dsimp only [Function.comp_apply]
    rw [diffOpSobolev_chartEmbedGlobal, diffOpSobolev_chartEmbedGlobal,
      globalInclusion_chartEmbedGlobal, globalInclusion_chartEmbedGlobal,
      chartEmbedGlobal_coe, chartEmbedGlobal_coe, chartEmbedSobolev_apply, chartEmbedSobolev_apply,
      chartPairing_chartSchwartzToSobolev, ← chartEmbedSobolev_apply O 0,
      ← chartEmbedSobolev_apply O 0, inner_chartEmbedSobolev_zero, inner_chartEmbedGlobal_zero,
      complexAtlasInner_symm_of_atlasIntegral_symm O L hL_symm]
  have hcontL : Continuous fun w : GlobalSobolev O (m : ℤ) ↦
      chartPairing (Module.finrank ℝ E) (Module.finrank ℝ F) A.m (m : ℤ) w.1
        (globalInclusion O (by omega : -(m : ℤ) ≤ 0 - (m : ℤ)) (lefDiffOpSob O O L 0 v)).1 :=
    (continuous_chartPairing_left _ _ _ (m : ℤ) _).comp
      (GlobalSobolev O (m : ℤ)).subtypeL.continuous
  have hcontR : Continuous fun w : GlobalSobolev O (m : ℤ) ↦
      inner ℂ (globalInclusion O (by omega : 0 ≤ (m : ℤ) - (m : ℤ))
        (lefDiffOpSob O O L (m : ℤ) w)) v :=
    ((globalInclusion O _).continuous.comp (lefDiffOpSob O O L (m : ℤ)).continuous).inner
      continuous_const
  exact congrFun ((denseRange_chartEmbedGlobal O (m : ℤ)).equalizer hcontL hcontR
    (funext fun s ↦ h1 s v)) u

/-- Formal `L²`-adjointness of `lefDiffOpSob` for `D` and `formalAdjointOp OV OW D`. -/
theorem inner_diffOpSobolev_formalAdjoint (OV : OrthoFrame A F V) (OW : OrthoFrame A G W) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (u : GlobalSobolev OV (d : ℤ)) (v : GlobalSobolev OW (d : ℤ)) :
    inner ℂ (globalInclusion OW (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
          (lefDiffOpSob OV OW D (d : ℤ) u))
        (globalInclusion OW (Int.natCast_nonneg d) v) =
      inner ℂ (globalInclusion OV (Int.natCast_nonneg d) u)
        (globalInclusion OV (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
          (lefDiffOpSob OW OV (formalAdjointOp OV OW D) (d : ℤ) v)) := by
  have hsmooth : ∀ s t,
      complexAtlasInner OW (ComplexPair.map D.1 s) t =
        complexAtlasInner OV s (ComplexPair.map (formalAdjointOp OV OW D).1 t) := by
    intro s t
    rw [complexAtlasInner_def, complexAtlasInner_def, ComplexPair.map_re, ComplexPair.map_im,
      ComplexPair.map_re, ComplexPair.map_im]
    have hre :
        A.atlasIntegral (fun x ↦ OW.fiberInner x (D.1 s.re x) (t.re x) +
            OW.fiberInner x (D.1 s.im x) (t.im x)) =
          A.atlasIntegral (fun x ↦ OV.fiberInner x (s.re x) ((formalAdjointOp OV OW D).1 t.re x) +
            OV.fiberInner x (s.im x) ((formalAdjointOp OV OW D).1 t.im x)) := by
      rw [atlasIntegral_add_of_continuous A (OW.contMDiff_fiberInner (D.1 s.re) t.re).continuous
          (OW.contMDiff_fiberInner (D.1 s.im) t.im).continuous,
        atlasIntegral_add_of_continuous A
          (OV.contMDiff_fiberInner s.re ((formalAdjointOp OV OW D).1 t.re)).continuous
          (OV.contMDiff_fiberInner s.im ((formalAdjointOp OV OW D).1 t.im)).continuous,
        atlasIntegral_fiberInner_formalAdjoint OV OW D s.re t.re,
        atlasIntegral_fiberInner_formalAdjoint OV OW D s.im t.im, formalAdjointOp_coe]
    have him :
        A.atlasIntegral (fun x ↦ OW.fiberInner x (D.1 s.re x) (t.im x) -
            OW.fiberInner x (D.1 s.im x) (t.re x)) =
          A.atlasIntegral (fun x ↦ OV.fiberInner x (s.re x) ((formalAdjointOp OV OW D).1 t.im x) -
            OV.fiberInner x (s.im x) ((formalAdjointOp OV OW D).1 t.re x)) := by
      rw [atlasIntegral_sub_of_continuous A (OW.contMDiff_fiberInner (D.1 s.re) t.im).continuous
          (OW.contMDiff_fiberInner (D.1 s.im) t.re).continuous,
        atlasIntegral_sub_of_continuous A
          (OV.contMDiff_fiberInner s.re ((formalAdjointOp OV OW D).1 t.im)).continuous
          (OV.contMDiff_fiberInner s.im ((formalAdjointOp OV OW D).1 t.re)).continuous,
        atlasIntegral_fiberInner_formalAdjoint OV OW D s.re t.im,
        atlasIntegral_fiberInner_formalAdjoint OV OW D s.im t.re, formalAdjointOp_coe]
    rw [hre, him]
  have h1 : ∀ s, ∀ v : GlobalSobolev OW (d : ℤ),
      inner ℂ (globalInclusion OW (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
            (lefDiffOpSob OV OW D (d : ℤ) (chartEmbedGlobal OV (d : ℤ) s)))
          (globalInclusion OW (Int.natCast_nonneg d) v) =
        inner ℂ (globalInclusion OV (Int.natCast_nonneg d) (chartEmbedGlobal OV (d : ℤ) s))
          (globalInclusion OV (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
            (lefDiffOpSob OW OV (formalAdjointOp OV OW D) (d : ℤ) v)) := by
    intro s v
    have hcontL : Continuous fun w : GlobalSobolev OW (d : ℤ) ↦
        inner ℂ (globalInclusion OW (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
            (lefDiffOpSob OV OW D (d : ℤ) (chartEmbedGlobal OV (d : ℤ) s)))
          (globalInclusion OW (Int.natCast_nonneg d) w) :=
      continuous_const.inner (globalInclusion OW _).continuous
    have hcontR : Continuous fun w : GlobalSobolev OW (d : ℤ) ↦
        inner ℂ (globalInclusion OV (Int.natCast_nonneg d) (chartEmbedGlobal OV (d : ℤ) s))
          (globalInclusion OV (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
            (lefDiffOpSob OW OV (formalAdjointOp OV OW D) (d : ℤ) w)) :=
      continuous_const.inner ((globalInclusion OV _).continuous.comp
        (lefDiffOpSob OW OV (formalAdjointOp OV OW D) (d : ℤ)).continuous)
    refine congrFun ((denseRange_chartEmbedGlobal OW (d : ℤ)).equalizer hcontL hcontR
      (funext fun t ↦ ?_)) v
    dsimp only [Function.comp_apply]
    rw [diffOpSobolev_chartEmbedGlobal, diffOpSobolev_chartEmbedGlobal,
      globalInclusion_chartEmbedGlobal, globalInclusion_chartEmbedGlobal,
      globalInclusion_chartEmbedGlobal, globalInclusion_chartEmbedGlobal,
      inner_chartEmbedGlobal_zero, inner_chartEmbedGlobal_zero, hsmooth]
  have hcontL : Continuous fun w : GlobalSobolev OV (d : ℤ) ↦
      inner ℂ (globalInclusion OW (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
          (lefDiffOpSob OV OW D (d : ℤ) w))
        (globalInclusion OW (Int.natCast_nonneg d) v) :=
    ((globalInclusion OW _).continuous.comp (lefDiffOpSob OV OW D (d : ℤ)).continuous).inner
      continuous_const
  have hcontR : Continuous fun w : GlobalSobolev OV (d : ℤ) ↦
      inner ℂ (globalInclusion OV (Int.natCast_nonneg d) w)
        (globalInclusion OV (by omega : 0 ≤ (d : ℤ) - (d : ℤ))
          (lefDiffOpSob OW OV (formalAdjointOp OV OW D) (d : ℤ) v)) :=
    (globalInclusion OV _).continuous.inner continuous_const
  exact congrFun ((denseRange_chartEmbedGlobal OV (d : ℤ)).equalizer hcontL hcontR
    (funext fun s ↦ h1 s v)) u

end GlobalDiffOp

/-! ### 2. Elliptic Regularity, Harmonic Space, and Green Operator for a Positive Laplacian -/

section PositiveLaplacian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Nonnegative-order Sobolev action `H^{2d + k} →L[ℂ] H^k` of a Laplacian `L` of order `2d`. -/
def laplacianOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d)) (k : ℕ) :
    GlobalSobolev O (((d + d) + k : ℕ) : ℤ) →L[ℂ] GlobalSobolev O (k : ℤ) :=
  globalInclusion O (by omega : (k : ℤ) ≤ (((d + d) + k : ℕ) : ℤ) - ((d + d : ℕ) : ℤ)) ∘L
    lefDiffOpSob O O L (((d + d) + k : ℕ) : ℤ)

omit [BoundarylessManifold I M] in
theorem laplacianOp_eq (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d)) (k : ℕ) :
    laplacianOp O L k =
      globalInclusion O (by omega : (k : ℤ) ≤ (((d + d) + k : ℕ) : ℤ) - ((d + d : ℕ) : ℤ)) ∘L
        lefDiffOpSob O O L (((d + d) + k : ℕ) : ℤ) := by
  dsimp only [laplacianOp]

omit [BoundarylessManifold I M] in
theorem laplacianOp_chartEmbedGlobal (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d)) (k : ℕ)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    laplacianOp O L k (chartEmbedGlobal O (((d + d) + k : ℕ) : ℤ) s) =
      chartEmbedGlobal O (k : ℤ) (ComplexPair.map L.1 s) := by
  dsimp only [laplacianOp]
  rw [ContinuousLinearMap.comp_apply, diffOpSobolev_chartEmbedGlobal,
    globalInclusion_chartEmbedGlobal]

omit [BoundarylessManifold I M] in
theorem laplacianOp_zero_chartEmbedGlobal (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    laplacianOp O L 0 (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s) =
      chartEmbedGlobal O 0 (ComplexPair.map L.1 s) :=
  laplacianOp_chartEmbedGlobal O L 0 s

omit [BoundarylessManifold I M] in
theorem globalInclusion_comp_laplacianOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    globalInclusion O (Int.ofNat_le.mpr hk) ∘L laplacianOp O L k₂ =
      laplacianOp O L k₁ ∘L globalInclusion O (Int.ofNat_le.mpr (Nat.add_le_add_left hk _)) := by
  refine globalSobolev_clm_ext O fun s ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, laplacianOp_chartEmbedGlobal,
    globalInclusion_chartEmbedGlobal]

omit [BoundarylessManifold I M] in
theorem norm_laplacianOp_apply (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (k : ℕ) (u : GlobalSobolev O (((d + d) + k : ℕ) : ℤ)) :
    ‖laplacianOp O L k u‖ = ‖lefDiffOpSob O O L (((d + d) + k : ℕ) : ℤ) u‖ := by
  apply le_antisymm
  · exact norm_globalInclusion_apply_le O _ _
  · have hback := norm_globalInclusion_apply_le O
      (by omega : (((d + d) + k : ℕ) : ℤ) - ((d + d : ℕ) : ℤ) ≤ (k : ℤ)) (laplacianOp O L k u)
    dsimp only [laplacianOp] at hback
    rw [ContinuousLinearMap.comp_apply, globalInclusion_comp, globalInclusion_self] at hback
    exact hback

omit [BoundarylessManifold I M] in
theorem norm_laplacianOp_zero_apply (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (u : GlobalSobolev O ((d + d : ℕ) : ℤ)) :
    ‖laplacianOp O L 0 u‖ = ‖lefDiffOpSob O O L ((d + d : ℕ) : ℤ) u‖ :=
  norm_laplacianOp_apply O L 0 u

omit [BoundarylessManifold I M] [T2Space M] in
private theorem tsupport_chartWeightSchwartz_subset_real (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (chartWeightSchwartz A i : CoordinateSpace (Module.finrank ℝ E) → ℂ) ⊆
      tsupport (A.chartWeight i) := by
  refine closure_mono fun y hy ↦ ?_
  rw [Function.mem_support] at hy ⊢
  rw [chartWeightSchwartz_apply] at hy
  exact fun h0 ↦ hy (by simp [h0])

private theorem norm_bessel_inclusion_of_eq {E' F' : Type*} [MeasurableSpace E']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [BorelSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    {s₁ s₂ : ℝ} (h : s₁ = s₂) (w : H^{s₂}(E', F')) :
    ‖BesselPotentialSpace.inclusion (le_of_eq h) w‖ = ‖w‖ := by
  apply le_antisymm
  · exact BesselPotentialSpace.norm_inclusion_apply_le _ _
  · have hback := BesselPotentialSpace.norm_inclusion_apply_le (le_of_eq h.symm)
      (BesselPotentialSpace.inclusion (le_of_eq h) w)
    rw [BesselPotentialSpace.inclusion_inclusion, BesselPotentialSpace.inclusion_self] at hback
    exact hback

/-- **Global elliptic a priori estimate** for any positive Laplacian `L` of order `2d`. -/
theorem lef_apriori_est (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    {t k : ℤ} (htk : t ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : GlobalSobolev O k,
      ‖u‖ ≤ C * (‖lefDiffOpSob O O L k u‖ + ‖globalInclusion O htk u‖) := by
  have hchart (i : Fin A.m) : ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ u : GlobalSobolev O k,
      ‖u.1.ofLp i‖ ≤ Ci * (‖lefDiffOpSob O O L k u‖ + ‖globalInclusion O htk u‖) := by
    obtain ⟨a_ext, ha_ell, ha_eq⟩ := exists_elliptic_extension_laplacian O L hL_pos i
    obtain ⟨C₀, hC₀0, hC₀⟩ := ClassicalSymbol.exists_norm_smulLeftCLM_le_quantizeSobolev
      ha_ell (hasCompactSpatialSupport_localOpSymbol O O L i)
      (hasCompactSupport_chartWeightSchwartz A i)
      (fun x hx ↦ ha_eq x (tsupport_chartWeightSchwartz_subset_real A i hx))
      (Int.cast_le.mpr htk)
    let M₁ := ‖chartRecoverEta O i (k - ((d + d : ℕ) : ℤ))‖
    let M₂ := ‖chartRecoverZeta O i t‖
    let Ci := C₀ * max M₁ M₂
    refine ⟨Ci, mul_nonneg hC₀0 (le_trans (norm_nonneg _) (le_max_left _ _)), fun u ↦ ?_⟩
    have hsm := hC₀ (chartRecoverZeta O i k u.1)
    rw [smulLeftCLM_chartWeight_chartRecoverZeta O i k u] at hsm
    have hq_norm :
        ‖(localOpSymbol O O L i).toSymbol.quantizeSobolev
            (hasCompactSpatialSupport_localOpSymbol O O L i) (k : ℝ)
            (chartRecoverZeta O i k u.1)‖ ≤
          M₁ * ‖lefDiffOpSob O O L k u‖ := by
      have hheq : ((k - ((d + d : ℕ) : ℤ) : ℤ) : ℝ) = (k : ℝ) - ((d + d : ℕ) : ℝ) := by
        push_cast; rfl
      rw [← norm_bessel_inclusion_of_eq hheq, quantizeSobolev_localOpSymbol_chartRecoverZeta]
      exact (chartRecoverEta O i (k - ((d + d : ℕ) : ℤ))).le_opNorm (lefDiffOpSob O O L k u).1
    have hinc_norm :
        ‖BesselPotentialSpace.inclusion (Int.cast_le.mpr htk) (chartRecoverZeta O i k u.1)‖ ≤
          M₂ * ‖globalInclusion O htk u‖ := by
      have hcomm := congrArg (fun T ↦ T u.1) (inclusion_comp_chartRecoverZeta O i htk)
      simp only [ContinuousLinearMap.comp_apply] at hcomm
      rw [hcomm, ← globalInclusion_coe O htk u]
      exact (chartRecoverZeta O i t).le_opNorm (globalInclusion O htk u).1
    have hM1 : M₁ ≤ max M₁ M₂ := le_max_left _ _
    have hM2 : M₂ ≤ max M₁ M₂ := le_max_right _ _
    calc ‖u.1.ofLp i‖
        ≤ C₀ * (‖(localOpSymbol O O L i).toSymbol.quantizeSobolev
            (hasCompactSpatialSupport_localOpSymbol O O L i) (k : ℝ)
            (chartRecoverZeta O i k u.1)‖ +
          ‖BesselPotentialSpace.inclusion (Int.cast_le.mpr htk) (chartRecoverZeta O i k u.1)‖) :=
            hsm
      _ ≤ C₀ * (M₁ * ‖lefDiffOpSob O O L k u‖ + M₂ * ‖globalInclusion O htk u‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hq_norm hinc_norm) hC₀0
      _ ≤ C₀ * (max M₁ M₂ * ‖lefDiffOpSob O O L k u‖ +
            max M₁ M₂ * ‖globalInclusion O htk u‖) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right hM1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hM2 (norm_nonneg _))) hC₀0
      _ = Ci * (‖lefDiffOpSob O O L k u‖ + ‖globalInclusion O htk u‖) := by
          dsimp only [Ci]; ring
  choose Cfun hCfun0 hCfun using hchart
  refine ⟨∑ i : Fin A.m, Cfun i, Finset.sum_nonneg fun i _ ↦ hCfun0 i, fun u ↦ ?_⟩
  have hnorm_sum : ‖u‖ ≤ ∑ i : Fin A.m, ‖u.1.ofLp i‖ := by
    change ‖u.1‖ ≤ ∑ i : Fin A.m, ‖u.1.ofLp i‖
    rw [PiLp.norm_eq_of_L2]
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _⟩
  calc ‖u‖ ≤ ∑ i : Fin A.m, ‖u.1.ofLp i‖ := hnorm_sum
    _ ≤ ∑ i : Fin A.m, Cfun i * (‖lefDiffOpSob O O L k u‖ + ‖globalInclusion O htk u‖) :=
        Finset.sum_le_sum fun i _ ↦ hCfun i u
    _ = (∑ i : Fin A.m, Cfun i) * (‖lefDiffOpSob O O L k u‖ + ‖globalInclusion O htk u‖) :=
        (Finset.sum_mul _ _ _).symm

/-- **One-shot global elliptic regularity lift**: for any `k₀ ≤ k₁`, if `L u ∈ H^{k₁ - 2d}` then
`u` lifts to `GlobalSobolev O k₁`. -/
theorem elliptic_regularity_lift (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁) (u : GlobalSobolev O k₀)
    (w : GlobalSobolev O (k₁ - ((d + d : ℕ) : ℤ)))
    (hu : lefDiffOpSob O O L k₀ u =
      globalInclusion O (by omega : k₀ - ((d + d : ℕ) : ℤ) ≤ k₁ - ((d + d : ℕ) : ℤ)) w) :
    ∃ u₁ : GlobalSobolev O k₁, globalInclusion O hk u₁ = u := by
  have hchart (i : Fin A.m) :
      ∃ v : H^{(k₁ : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
          EuclideanSpace ℂ (Fin (Module.finrank ℝ F))),
        BesselPotentialSpace.inclusion (Int.cast_le.mpr hk) v = u.1.ofLp i := by
    obtain ⟨a_ext, ha_ell, ha_eq⟩ := exists_elliptic_extension_laplacian O L hL_pos i
    let fi : H^{(k₁ : ℝ) - ((d + d : ℕ) : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
      BesselPotentialSpace.inclusion (by push_cast; exact le_rfl)
        (chartRecoverEta O i (k₁ - ((d + d : ℕ) : ℤ)) w.1)
    have hq_eq :
        (localOpSymbol O O L i).toSymbol.quantizeSobolev
            (hasCompactSpatialSupport_localOpSymbol O O L i) (k₀ : ℝ)
            (chartRecoverZeta O i k₀ u.1) =
          BesselPotentialSpace.inclusion
            (by linarith [Int.cast_le (R := ℝ).mpr hk] :
              (k₀ : ℝ) - ((d + d : ℕ) : ℝ) ≤ (k₁ : ℝ) - ((d + d : ℕ) : ℝ)) fi := by
      refine BesselPotentialSpace.ext ?_
      have h1 := congrArg BesselPotentialSpace.toDistr
        (quantizeSobolev_localOpSymbol_chartRecoverZeta O O L i k₀ u)
      have h2 := congrArg (fun T ↦ T w.1)
        (inclusion_comp_chartRecoverEta O i
          (by omega : k₀ - ((d + d : ℕ) : ℤ) ≤ k₁ - ((d + d : ℕ) : ℤ)))
      simp only [ContinuousLinearMap.comp_apply] at h2
      rw [BesselPotentialSpace.toDistr_inclusion, hu, globalInclusion_coe, ← h2] at h1
      rw [h1]
      dsimp only [fi]
      simp only [BesselPotentialSpace.toDistr_inclusion]
    obtain ⟨v, hv⟩ := ClassicalSymbol.exists_inclusion_eq_smulLeftCLM_of_quantizeSobolev_eq
      ha_ell (hasCompactSpatialSupport_localOpSymbol O O L i)
      (hasCompactSupport_chartWeightSchwartz A i)
      (fun x hx ↦ ha_eq x (tsupport_chartWeightSchwartz_subset_real A i hx))
      (Int.cast_le.mpr hk) hq_eq
    rw [smulLeftCLM_chartWeight_chartRecoverZeta O i k₀ u] at hv
    exact ⟨v, hv⟩
  choose v hv using hchart
  let vTup : ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k₁ := WithLp.toLp 2 v
  have hinc : chartInclusion (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk vTup = u.1 := by
    refine PiLp.ext fun i ↦ ?_
    rw [chartInclusion_apply_ofLp]
    exact hv i
  have hmem : vTup ∈ GlobalSobolev O k₁ := by
    rw [mem_globalSobolev_iff]
    refine chartInclusion_injective (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk ?_
    have hcomm := congrArg (fun T ↦ T vTup) (chartInclusion_comp_glueProj O hk)
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [hcomm, hinc, (mem_globalSobolev_iff O k₀ u.1).mp u.2]
  exact ⟨⟨vTup, hmem⟩, Subtype.ext hinc⟩

/-- The `H^0` kernel of a Laplacian `L` of order `2d`. -/
def laplacianKer (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d)) :
    Submodule ℂ (GlobalSobolev O 0) :=
  LinearMap.ker (lefDiffOpSob O O L 0).toLinearMap

omit [BoundarylessManifold I M] in
/-- Membership characterization for `laplacianKer`. -/
theorem mem_laplacianKer_iff (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    {u : GlobalSobolev O 0} :
    u ∈ laplacianKer O L ↔ lefDiffOpSob O O L 0 u = 0 :=
  Iff.rfl

omit [BoundarylessManifold I M] in
theorem isClosed_laplacianKer (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d)) :
    IsClosed (laplacianKer O L : Set (GlobalSobolev O 0)) :=
  isClosed_eq (lefDiffOpSob O O L 0).continuous continuous_const

instance completeSpace_laplacianKer (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d)) :
    CompleteSpace (laplacianKer O L) :=
  (isClosed_laplacianKer O L).completeSpace_coe

instance hasOrthogonalProjection_laplacianKer (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d)) :
    (laplacianKer O L).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (laplacianKer O L)

/-- Every `u ∈ laplacianKer O L` is the embedding of a unique smooth complexified section in
`ker (ComplexPair.map L.1)`. -/
theorem exists_chartEmbedGlobal_of_mem_laplacianKer (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    {u : GlobalSobolev O 0} (hu : u ∈ laplacianKer O L) :
    ∃! s : ComplexPair (Cₛ^∞⟮I; F, V⟯),
      chartEmbedGlobal O 0 s = u ∧ ComplexPair.map L.1 s = 0 := by
  have hlift : ∀ k : ℕ, ∃ uk : GlobalSobolev O k,
      globalInclusion O (Int.natCast_nonneg k) uk = u := fun k ↦
    elliptic_regularity_lift O L hL_pos (Int.natCast_nonneg k) u 0 (by
      have h0 : lefDiffOpSob O O L 0 u = 0 := hu
      rw [h0, map_zero])
  obtain ⟨s, hs, hs_uniq⟩ := exists_chartEmbedGlobal_of_forall_mem_globalSobolev O u hlift
  have hLs : ComplexPair.map L.1 s = 0 := by
    apply chartEmbedGlobal_injective O (0 - ((d + d : ℕ) : ℤ))
    rw [← diffOpSobolev_chartEmbedGlobal, hs, map_zero]
    exact hu
  exact ⟨s, ⟨hs, hLs⟩, fun s' hs' ↦ hs_uniq s' hs'.1⟩

/-- Complex-linear equivalence between `laplacianKer O L` and
`LinearMap.ker (ComplexPair.map L.1)`. -/
def laplacianKerEquiv (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v) :
    LinearMap.ker (ComplexPair.map L.1) ≃ₗ[ℂ] laplacianKer O L :=
  LinearEquiv.ofBijective
    { toFun s := ⟨chartEmbedGlobal O 0 s.1, by
        change lefDiffOpSob O O L 0 (chartEmbedGlobal O 0 s.1) = 0
        rw [diffOpSobolev_chartEmbedGlobal, s.2, map_zero]⟩
      map_add' s₁ s₂ := Subtype.ext (map_add (chartEmbedGlobal O 0) s₁.1 s₂.1)
      map_smul' c s := Subtype.ext (map_smul (chartEmbedGlobal O 0) c s.1) }
    ⟨fun s₁ s₂ h ↦ Subtype.ext (chartEmbedGlobal_injective O 0 (congrArg Subtype.val h)),
     fun u ↦ by
       obtain ⟨s, ⟨hs1, hs2⟩, -⟩ := exists_chartEmbedGlobal_of_mem_laplacianKer O L hL_pos u.2
       exact ⟨⟨s, hs2⟩, Subtype.ext hs1⟩⟩

/-- **Finite dimensionality of the harmonic space** `laplacianKer O L` for `0 < d`. -/
theorem finiteDimensional_laplacianKer (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hd : 0 < d) :
    FiniteDimensional ℂ (laplacianKer O L) := by
  obtain ⟨C, hC0, hC⟩ := lef_apriori_est O L hL_pos
    (by omega : (0 : ℤ) ≤ ((d + d : ℕ) : ℤ))
  have hcomp := isCompactOperator_globalInclusion O (by omega : (0 : ℤ) < ((d + d : ℕ) : ℤ))
  obtain ⟨K, hKc, hKsub⟩ := hcomp.image_closedBall_subset_compact C
  refine FiniteDimensional.of_isCompact_closedBall₀ ℂ zero_lt_one ?_
  have hsub : ((↑) : laplacianKer O L → GlobalSobolev O 0) '' closedBall 0 1 ⊆ K := by
    rintro _ ⟨u, hu, rfl⟩
    have hu1 : ‖u.1‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu
    obtain ⟨u₁, hu₁⟩ := elliptic_regularity_lift O L hL_pos
      (by omega : (0 : ℤ) ≤ ((d + d : ℕ) : ℤ)) u.1 0 (by
        have h0 : lefDiffOpSob O O L 0 u.1 = 0 := u.2
        rw [h0, map_zero])
    have hLu₁ : lefDiffOpSob O O L ((d + d : ℕ) : ℤ) u₁ = 0 := by
      refine globalInclusion_injective O
        (by omega : 0 - ((d + d : ℕ) : ℤ) ≤ ((d + d : ℕ) : ℤ) - ((d + d : ℕ) : ℤ)) ?_
      have hcomm := congrArg (fun T ↦ T u₁)
        (globalInclusion_comp_diffOpSobolev O O L (by omega : (0 : ℤ) ≤ ((d + d : ℕ) : ℤ)))
      simp only [ContinuousLinearMap.comp_apply] at hcomm
      rw [hcomm, hu₁, map_zero]
      exact u.2
    have hnorm : ‖u₁‖ ≤ C := by
      have h := hC u₁
      rw [hLu₁, norm_zero, zero_add, hu₁] at h
      exact h.trans (by nlinarith)
    exact hKsub ⟨u₁, by simpa [mem_closedBall, dist_zero_right] using hnorm, hu₁⟩
  have hcl : IsClosed (((↑) : laplacianKer O L → GlobalSobolev O 0) '' closedBall 0 1) := by
    have heq : ((↑) : laplacianKer O L → GlobalSobolev O 0) '' closedBall 0 1 =
        (laplacianKer O L : Set (GlobalSobolev O 0)) ∩ closedBall 0 1 := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u.2, by simpa [mem_closedBall, dist_zero_right] using hu⟩
      · rintro ⟨hx1, hx2⟩
        exact ⟨⟨x, hx1⟩, by simpa [mem_closedBall, dist_zero_right] using hx2, rfl⟩
    rw [heq]
    exact (isClosed_laplacianKer O L).inter isClosed_closedBall
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hKc.of_isClosed_subset hcl hsub)

/-- **Poincaré inequality** for `L` on `(laplacianKer O L)ᗮ`. -/
theorem exists_poincare_laplacian (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : GlobalSobolev O ((d + d : ℕ) : ℤ),
      globalInclusion O (Int.natCast_nonneg (d + d)) u ∈ (laplacianKer O L)ᗮ →
        ‖u‖ ≤ C * ‖laplacianOp O L 0 u‖ := by
  by_contra hno
  push Not at hno
  have hseq : ∀ m : ℕ, ∃ u : GlobalSobolev O ((d + d : ℕ) : ℤ),
      globalInclusion O (Int.natCast_nonneg (d + d)) u ∈ (laplacianKer O L)ᗮ ∧
      ‖u‖ = 1 ∧ ‖laplacianOp O L 0 u‖ ≤ ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    obtain ⟨u, hu_orth, hgt⟩ := hno ((m : ℝ) + 1) (by positivity)
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt (by positivity) hgt
    have hu_ne : ‖u‖ ≠ 0 := ne_of_gt hu_pos
    let v : GlobalSobolev O ((d + d : ℕ) : ℤ) := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [map_smul]
      exact Submodule.smul_mem _ _ hu_orth
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_pos)),
        inv_mul_cancel₀ hu_ne]
    · rw [map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_pos))]
      have hdiv : ‖laplacianOp O L 0 u‖ / ‖u‖ ≤ ((m : ℝ) + 1)⁻¹ := by
        rw [div_le_iff₀ hu_pos]
        have h1 : ((m : ℝ) + 1)⁻¹ * ‖u‖ ≥ ‖laplacianOp O L 0 u‖ := by
          rw [inv_mul_eq_div, ge_iff_le, le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
          linarith
        exact h1
      simpa [div_eq_inv_mul] using hdiv
  choose u hu_orth hu_norm hu_L using hseq
  have hcomp := isCompactOperator_globalInclusion O (by omega : (0 : ℤ) < ((d + d : ℕ) : ℤ))
  obtain ⟨K, hKc, hKsub⟩ := hcomp.image_closedBall_subset_compact 1
  have hmemK : ∀ m : ℕ, globalInclusion O (Int.natCast_nonneg (d + d)) (u m) ∈ K := fun m ↦
    hKsub ⟨u m, by simp [mem_closedBall, dist_zero_right, hu_norm m], rfl⟩
  obtain ⟨w₀, -, φ, hφ_mono, hφ_tend⟩ := hKc.tendsto_subseq hmemK
  have hw₀_orth : w₀ ∈ (laplacianKer O L)ᗮ :=
    (Submodule.isClosed_orthogonal (laplacianKer O L)).mem_of_tendsto hφ_tend
      (Eventually.of_forall fun m ↦ hu_orth (φ m))
  have hL_tend : Tendsto (fun m ↦ laplacianOp O L 0 (u (φ m))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ hu_L (φ m)) ?_
    have hnat : Tendsto (fun m : ℕ ↦ ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)))
    exact hnat
  have hw₀_ker : w₀ ∈ laplacianKer O L := by
    change lefDiffOpSob O O L 0 w₀ = 0
    have h1 : Tendsto (fun m ↦ lefDiffOpSob O O L 0
        (globalInclusion O (Int.natCast_nonneg (d + d)) (u (φ m)))) atTop
        (𝓝 (lefDiffOpSob O O L 0 w₀)) :=
      ((lefDiffOpSob O O L 0).continuous.tendsto w₀).comp hφ_tend
    have h2 : Tendsto (fun m ↦ lefDiffOpSob O O L 0
        (globalInclusion O (Int.natCast_nonneg (d + d)) (u (φ m)))) atTop (𝓝 0) := by
      have heq : (fun m ↦ lefDiffOpSob O O L 0
            (globalInclusion O (Int.natCast_nonneg (d + d)) (u (φ m)))) =
          fun m ↦ globalInclusion O (by omega : 0 - ((d + d : ℕ) : ℤ) ≤ 0)
            (laplacianOp O L 0 (u (φ m))) := by
        funext m
        have hcomm := congrArg (fun T ↦ T (u (φ m)))
          (globalInclusion_comp_diffOpSobolev O O L (Int.natCast_nonneg (d + d)))
        simp only [ContinuousLinearMap.comp_apply] at hcomm
        dsimp only [laplacianOp]
        rw [ContinuousLinearMap.comp_apply, globalInclusion_comp]
        exact hcomm.symm
      rw [heq]
      have h3 :=
        ((globalInclusion O (by omega : 0 - ((d + d : ℕ) : ℤ) ≤ 0)).continuous.tendsto 0).comp
          hL_tend
      rw [map_zero] at h3
      exact h3
    exact tendsto_nhds_unique h1 h2
  have hw₀_zero : w₀ = 0 := by
    have h0 : inner ℂ w₀ w₀ = 0 := (Submodule.mem_orthogonal _ _).mp hw₀_orth w₀ hw₀_ker
    exact inner_self_eq_zero.mp h0
  rw [hw₀_zero] at hφ_tend
  obtain ⟨C₀, hC₀0, hC₀⟩ := lef_apriori_est O L hL_pos (Int.natCast_nonneg (d + d))
  have hrhs_tend : Tendsto (fun m ↦ C₀ * (‖lefDiffOpSob O O L ((d + d : ℕ) : ℤ) (u (φ m))‖ +
      ‖globalInclusion O (Int.natCast_nonneg (d + d)) (u (φ m))‖)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ ‖lefDiffOpSob O O L ((d + d : ℕ) : ℤ) (u (φ m))‖) atTop (𝓝 0) := by
      simp_rw [← norm_laplacianOp_zero_apply O L]
      exact tendsto_zero_iff_norm_tendsto_zero.mp hL_tend
    have h2 : Tendsto (fun m ↦ ‖globalInclusion O (Int.natCast_nonneg (d + d)) (u (φ m))‖)
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hφ_tend
    simpa using (h1.add h2).const_mul C₀
  have h1_le : ∀ m, (1 : ℝ) ≤ C₀ * (‖lefDiffOpSob O O L ((d + d : ℕ) : ℤ) (u (φ m))‖ +
      ‖globalInclusion O (Int.natCast_nonneg (d + d)) (u (φ m))‖) := fun m ↦ by
    simpa only [hu_norm (φ m)] using hC₀ (u (φ m))
  have hcontr : (1 : ℝ) ≤ 0 := ge_of_tendsto hrhs_tend (Eventually.of_forall h1_le)
  linarith

/-- Helper: a bounded-below CLM from a complete normed space has closed range. -/
theorem isClosed_range_of_norm_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (T : E₁ →L[ℂ] E₂) {C : ℝ} (hC : 0 < C) (hb : ∀ x, ‖x‖ ≤ C * ‖T x‖) :
    IsClosed (LinearMap.range T.toLinearMap : Set E₂) := by
  have hanti : AntilipschitzWith (Real.toNNReal C) T := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    rw [Real.coe_toNNReal C hC.le]
    simpa only [dist_eq_norm, ← map_sub] using hb (x - y)
  exact hanti.isClosed_range T.uniformContinuous

/-- Helper: a bounded-below CLM into a complete inner product space whose range has trivial
orthogonal complement is a `ContinuousLinearEquiv`. -/
def clEquivOfBoundAndOrthBot {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (T : E₁ →L[ℂ] E₂) {C : ℝ} (hC : 0 < C) (hb : ∀ x, ‖x‖ ≤ C * ‖T x‖)
    (horth : ∀ w ∈ (LinearMap.range T.toLinearMap)ᗮ, w = 0) :
    E₁ ≃L[ℂ] E₂ := by
  have hinj : LinearMap.ker T.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h0 : ‖x‖ ≤ 0 := by
      have h := hb x
      have hx0 : T x = 0 := hx
      rw [hx0, norm_zero, mul_zero] at h
      exact h
    exact norm_le_zero_iff.mp h0
  have hsurj : LinearMap.range T.toLinearMap = ⊤ := by
    let R : Submodule ℂ E₂ := LinearMap.range T.toLinearMap
    have hcl : IsClosed (R : Set E₂) := isClosed_range_of_norm_le T hC hb
    let _ : CompleteSpace R := hcl.completeSpace_coe
    let _ : R.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R
    rw [Submodule.eq_top_iff']
    intro y
    have hsub : y - R.starProjection y ∈ Rᗮ := R.sub_starProjection_mem_orthogonal y
    have h0 : y - R.starProjection y = 0 := horth _ hsub
    have heq : y = R.starProjection y := sub_eq_zero.mp h0
    rw [heq]
    exact R.starProjection_apply_mem y
  exact ContinuousLinearEquiv.ofBijective T hinj hsurj

theorem clEquivOfBoundAndOrthBot_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (T : E₁ →L[ℂ] E₂) {C : ℝ} (hC : 0 < C) (hb : ∀ x, ‖x‖ ≤ C * ‖T x‖)
    (horth : ∀ w ∈ (LinearMap.range T.toLinearMap)ᗮ, w = 0) (x : E₁) :
    clEquivOfBoundAndOrthBot T hC hb horth x = T x := by
  dsimp only [clEquivOfBoundAndOrthBot]
  rfl

/-- The `H^{2d}` domain orthogonal to `laplacianKer O L`. -/
def laplacianOrthDom (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d)) :
    Submodule ℂ (GlobalSobolev O ((d + d : ℕ) : ℤ)) :=
  ((laplacianKer O L)ᗮ).comap (globalInclusion O (Int.natCast_nonneg (d + d))).toLinearMap

omit [BoundarylessManifold I M] in
theorem isClosed_laplacianOrthDom (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d)) :
    IsClosed (laplacianOrthDom O L : Set (GlobalSobolev O ((d + d : ℕ) : ℤ))) :=
  (Submodule.isClosed_orthogonal (laplacianKer O L)).preimage
    (globalInclusion O (Int.natCast_nonneg (d + d))).continuous

omit [BoundarylessManifold I M] in
/-- Every `laplacianOp O L 0 u` is orthogonal to `laplacianKer O L`. -/
theorem laplacianOp_mem_orthogonal (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (u : GlobalSobolev O ((d + d : ℕ) : ℤ)) :
    laplacianOp O L 0 u ∈ (laplacianKer O L)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro k hk
  rw [← inner_conj_symm]
  have h := chartPairing_diffOpSobolev_symm O L hL_symm u k
  have hk0 : lefDiffOpSob O O L 0 k = 0 := hk
  rw [hk0, map_zero] at h
  have hp0 : chartPairing (Module.finrank ℝ E) (Module.finrank ℝ F) A.m ((d + d : ℕ) : ℤ)
      u.1 (0 : GlobalSobolev O (-((d + d : ℕ) : ℤ))).1 = 0 := by
    rw [chartPairing_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change inner ℂ (u.1.ofLp i).toLp (0 : H^{(-((d + d : ℕ) : ℤ) : ℝ)}(_, _)).toLp = 0
    simp
  rw [hp0] at h
  have hL0 : inner ℂ (laplacianOp O L 0 u) k = 0 := h.symm
  rw [hL0, map_zero]

private def greenLinearMap (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x))) :
    laplacianOrthDom O L →L[ℂ] (laplacianKer O L)ᗮ :=
  (laplacianOp O L 0 ∘L (laplacianOrthDom O L).subtypeL).codRestrict
    (laplacianKer O L)ᗮ fun u ↦ laplacianOp_mem_orthogonal O L hL_symm u.1

private theorem greenLinearMap_orth_eq_zero (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (w : (laplacianKer O L)ᗮ)
    (hw : w ∈ (LinearMap.range (greenLinearMap O L hL_symm).toLinearMap)ᗮ) : w = 0 := by
  have hinner_all : ∀ s : ComplexPair (Cₛ^∞⟮I; F, V⟯),
      inner ℂ (laplacianOp O L 0 (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s)) w.1 = 0 := by
    intro s
    let k0 : GlobalSobolev O 0 :=
      (laplacianKer O L).starProjection (chartEmbedGlobal O 0 s)
    have hk0_mem : k0 ∈ laplacianKer O L := (laplacianKer O L).starProjection_apply_mem _
    obtain ⟨sk, ⟨hsk1, hsk2⟩, -⟩ :=
      exists_chartEmbedGlobal_of_mem_laplacianKer O L hL_pos hk0_mem
    let u_orth : GlobalSobolev O ((d + d : ℕ) : ℤ) :=
      chartEmbedGlobal O ((d + d : ℕ) : ℤ) (s - sk)
    have hu_orth_mem : u_orth ∈ laplacianOrthDom O L := by
      change globalInclusion O (Int.natCast_nonneg (d + d)) u_orth ∈ (laplacianKer O L)ᗮ
      rw [show globalInclusion O (Int.natCast_nonneg (d + d)) u_orth =
            chartEmbedGlobal O 0 s - k0 by
          dsimp only [u_orth]
          rw [globalInclusion_chartEmbedGlobal, map_sub, hsk1]]
      exact (laplacianKer O L).sub_starProjection_mem_orthogonal _
    have hLu : laplacianOp O L 0 u_orth =
        laplacianOp O L 0 (chartEmbedGlobal O ((d + d : ℕ) : ℤ) s) := by
      dsimp only [u_orth]
      rw [laplacianOp_zero_chartEmbedGlobal, laplacianOp_zero_chartEmbedGlobal, map_sub, hsk2,
        sub_zero]
    rw [← hLu]
    exact (Submodule.mem_orthogonal _ _).mp hw
      (greenLinearMap O L hL_symm ⟨u_orth, hu_orth_mem⟩) ⟨⟨u_orth, hu_orth_mem⟩, rfl⟩
  have hker : w.1 ∈ laplacianKer O L := by
    change lefDiffOpSob O O L 0 w.1 = 0
    refine globalInclusion_injective O
      (by omega : -((d + d : ℕ) : ℤ) ≤ 0 - ((d + d : ℕ) : ℤ)) ?_
    rw [map_zero]
    refine eq_zero_of_chartPairing_chartEmbedGlobal_eq_zero O ((d + d : ℕ) : ℤ) _ fun s ↦ ?_
    rw [chartPairing_diffOpSobolev_symm O L hL_symm]
    exact hinner_all s
  apply Subtype.ext
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp w.2 w.1 hker)

/-- Continuous linear equivalence `L : laplacianOrthDom O L ≃L[ℂ] (laplacianKer O L)ᗮ`. -/
def greenEquiv (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) :
    laplacianOrthDom O L ≃L[ℂ] (laplacianKer O L)ᗮ :=
  @clEquivOfBoundAndOrthBot _ _ _ _ (isClosed_laplacianOrthDom O L).completeSpace_coe _ _ _
    (greenLinearMap O L hL_symm) _
    (exists_poincare_laplacian O L hL_pos hd).choose_spec.1
    (fun u ↦ (exists_poincare_laplacian O L hL_pos hd).choose_spec.2 u.1 u.2)
    (greenLinearMap_orth_eq_zero O L hL_pos hL_symm)

private theorem greenEquiv_apply_coe (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) (u : laplacianOrthDom O L) :
    ((greenEquiv O L hL_pos hL_symm hd u : (laplacianKer O L)ᗮ) : GlobalSobolev O 0) =
      laplacianOp O L 0 u.1 :=
  congrArg Subtype.val
    (@clEquivOfBoundAndOrthBot_apply _ _ _ _
      (isClosed_laplacianOrthDom O L).completeSpace_coe _ _ _ _ _ _ _ _ u)

/-- The Green operator `G : GlobalSobolev O 0 →L[ℂ] GlobalSobolev O (2d)` inverting `L` on
`(laplacianKer O L)ᗮ` and vanishing on `laplacianKer O L`. -/
def greenOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) :
    GlobalSobolev O 0 →L[ℂ] GlobalSobolev O ((d + d : ℕ) : ℤ) :=
  (laplacianOrthDom O L).subtypeL ∘L
    (greenEquiv O L hL_pos hL_symm hd).symm.toContinuousLinearMap ∘L
    (laplacianKer O L)ᗮ.orthogonalProjectionOnto

/-- The `H^0 → H^0` Green operator `G₀ = ι ∘ G`. -/
def greenOp0 (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) :
    GlobalSobolev O 0 →L[ℂ] GlobalSobolev O 0 :=
  globalInclusion O (Int.natCast_nonneg (d + d)) ∘L greenOp O L hL_pos hL_symm hd

theorem greenOp0_apply (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) (u : GlobalSobolev O 0) :
    greenOp0 O L hL_pos hL_symm hd u =
      globalInclusion O (Int.natCast_nonneg (d + d)) (greenOp O L hL_pos hL_symm hd u) := by
  dsimp only [greenOp0, ContinuousLinearMap.comp_apply]

private theorem greenOp_apply_eq (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) (u : GlobalSobolev O 0) :
    greenOp O L hL_pos hL_symm hd u =
      ((greenEquiv O L hL_pos hL_symm hd).symm
        ((laplacianKer O L)ᗮ.orthogonalProjectionOnto u)).1 := rfl

theorem greenOp0_mem_orthogonal (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) (u : GlobalSobolev O 0) :
    greenOp0 O L hL_pos hL_symm hd u ∈ (laplacianKer O L)ᗮ :=
  ((greenEquiv O L hL_pos hL_symm hd).symm ((laplacianKer O L)ᗮ.orthogonalProjectionOnto u)).2

/-- **Hodge identity (right inverse)**: `L (G u) = u - P_{ker L} u`. -/
theorem laplacianOp_greenOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) (u : GlobalSobolev O 0) :
    laplacianOp O L 0 (greenOp O L hL_pos hL_symm hd u) =
      u - (laplacianKer O L).starProjection u := by
  have happ := congrArg Subtype.val
    ((greenEquiv O L hL_pos hL_symm hd).apply_symm_apply
      ((laplacianKer O L)ᗮ.orthogonalProjectionOnto u))
  rw [greenEquiv_apply_coe, ← greenOp_apply_eq, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_orthogonal_val] at happ
  exact happ

omit [BoundarylessManifold I M] in
private theorem starProjection_laplacianOp_eq_zero (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (u : GlobalSobolev O ((d + d : ℕ) : ℤ)) :
    (laplacianKer O L).starProjection (laplacianOp O L 0 u) = 0 := by
  let k := (laplacianKer O L).starProjection (laplacianOp O L 0 u)
  have hk_mem : k ∈ laplacianKer O L := (laplacianKer O L).starProjection_apply_mem _
  have hk_orth : k ∈ (laplacianKer O L)ᗮ := by
    have h1 := laplacianOp_mem_orthogonal O L hL_symm u
    have h2 := (laplacianKer O L).sub_starProjection_mem_orthogonal (laplacianOp O L 0 u)
    have hsub : laplacianOp O L 0 u - (laplacianOp O L 0 u - k) = k := sub_sub_cancel _ _
    rw [← hsub]
    exact Submodule.sub_mem (laplacianKer O L)ᗮ h1 h2
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hk_orth k hk_mem)

/-- **Hodge identity (left inverse)**: `G₀ (L u) = ι u - P_{ker L} (ι u)`. -/
theorem greenOp0_laplacianOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) (u : GlobalSobolev O ((d + d : ℕ) : ℤ)) :
    greenOp0 O L hL_pos hL_symm hd (laplacianOp O L 0 u) =
      globalInclusion O (Int.natCast_nonneg (d + d)) u -
        (laplacianKer O L).starProjection (globalInclusion O (Int.natCast_nonneg (d + d)) u) := by
  let u0 : GlobalSobolev O 0 := globalInclusion O (Int.natCast_nonneg (d + d)) u
  obtain ⟨sk, ⟨hsk1, hsk2⟩, -⟩ := exists_chartEmbedGlobal_of_mem_laplacianKer O L hL_pos
    ((laplacianKer O L).starProjection_apply_mem u0)
  let u_orth : GlobalSobolev O ((d + d : ℕ) : ℤ) :=
    u - chartEmbedGlobal O ((d + d : ℕ) : ℤ) sk
  have hu_orth_mem : u_orth ∈ laplacianOrthDom O L := by
    change globalInclusion O (Int.natCast_nonneg (d + d)) u_orth ∈ (laplacianKer O L)ᗮ
    dsimp only [u_orth]
    rw [map_sub, globalInclusion_chartEmbedGlobal, hsk1]
    exact (laplacianKer O L).sub_starProjection_mem_orthogonal u0
  have hLu : laplacianOp O L 0 u_orth = laplacianOp O L 0 u := by
    dsimp only [u_orth]
    rw [map_sub, laplacianOp_zero_chartEmbedGlobal, hsk2, map_zero, sub_zero]
  have horth_proj :
      (laplacianKer O L)ᗮ.orthogonalProjectionOnto (laplacianOp O L 0 u) =
        greenEquiv O L hL_pos hL_symm hd ⟨u_orth, hu_orth_mem⟩ := by
    apply Subtype.ext
    rw [greenEquiv_apply_coe, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val,
      starProjection_laplacianOp_eq_zero O L hL_symm u, sub_zero]
    exact hLu.symm
  have hsymm := (greenEquiv O L hL_pos hL_symm hd).symm_apply_apply ⟨u_orth, hu_orth_mem⟩
  have hg : greenOp O L hL_pos hL_symm hd (laplacianOp O L 0 u) = u_orth :=
    (greenOp_apply_eq O L hL_pos hL_symm hd (laplacianOp O L 0 u)).trans
      ((congrArg (fun z ↦ ((greenEquiv O L hL_pos hL_symm hd).symm z).1) horth_proj).trans
        (congrArg Subtype.val hsymm))
  rw [greenOp0_apply, hg]
  dsimp only [u_orth]
  rw [map_sub, globalInclusion_chartEmbedGlobal, hsk1]

theorem greenOp_of_mem_ker (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) {u : GlobalSobolev O 0} (hu : u ∈ laplacianKer O L) :
    greenOp O L hL_pos hL_symm hd u = 0 := by
  have hproj : (laplacianKer O L)ᗮ.orthogonalProjectionOnto u = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr hu, sub_self, ZeroMemClass.coe_zero]
  exact (greenOp_apply_eq O L hL_pos hL_symm hd u).trans
    ((congrArg (fun z ↦ ((greenEquiv O L hL_pos hL_symm hd).symm z).1) hproj).trans
      (congrArg Subtype.val (greenEquiv O L hL_pos hL_symm hd).symm.map_zero))

/-- Smoothness of `greenOp`: if `s` is smooth, `greenOp (chartEmbedGlobal O 0 s)` is the embedding
of a unique smooth complexified section `t`. -/
theorem exists_chartEmbedGlobal_greenOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    ∃! t : ComplexPair (Cₛ^∞⟮I; F, V⟯),
      chartEmbedGlobal O ((d + d : ℕ) : ℤ) t =
        greenOp O L hL_pos hL_symm hd (chartEmbedGlobal O 0 s) := by
  obtain ⟨sk, ⟨hsk1, -⟩, -⟩ := exists_chartEmbedGlobal_of_mem_laplacianKer O L hL_pos
    ((laplacianKer O L).starProjection_apply_mem (chartEmbedGlobal O 0 s))
  let g0 := greenOp0 O L hL_pos hL_symm hd (chartEmbedGlobal O 0 s)
  have hLg0 : lefDiffOpSob O O L 0 g0 =
      globalInclusion O (by omega : 0 - ((d + d : ℕ) : ℤ) ≤ 0) (chartEmbedGlobal O 0 (s - sk)) := by
    have hcomm := congrArg (fun T ↦ T (greenOp O L hL_pos hL_symm hd (chartEmbedGlobal O 0 s)))
      (globalInclusion_comp_diffOpSobolev O O L (Int.natCast_nonneg (d + d)))
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    have h1 := laplacianOp_greenOp O L hL_pos hL_symm hd (chartEmbedGlobal O 0 s)
    dsimp only [g0, greenOp0]
    rw [ContinuousLinearMap.comp_apply, ← hcomm, ← globalInclusion_comp O
      (by omega : 0 - ((d + d : ℕ) : ℤ) ≤ 0)
      (by omega : 0 ≤ ((d + d : ℕ) : ℤ) - ((d + d : ℕ) : ℤ))]
    change globalInclusion O _ (laplacianOp O L 0 (greenOp O L hL_pos hL_symm hd _)) = _
    rw [h1, ← hsk1, ← map_sub]
  have hlift : ∀ k : ℕ, ∃ uk : GlobalSobolev O k,
      globalInclusion O (Int.natCast_nonneg k) uk = g0 := fun k ↦
    elliptic_regularity_lift O L hL_pos (Int.natCast_nonneg k) g0
      (chartEmbedGlobal O ((k : ℤ) - ((d + d : ℕ) : ℤ)) (s - sk)) (by
        rw [hLg0, globalInclusion_chartEmbedGlobal, globalInclusion_chartEmbedGlobal])
  obtain ⟨t, ht0, ht_uniq⟩ := exists_chartEmbedGlobal_of_forall_mem_globalSobolev O g0 hlift
  have ht2 : chartEmbedGlobal O ((d + d : ℕ) : ℤ) t =
      greenOp O L hL_pos hL_symm hd (chartEmbedGlobal O 0 s) := by
    refine globalInclusion_injective O (Int.natCast_nonneg (d + d)) ?_
    rw [globalInclusion_chartEmbedGlobal]
    exact ht0
  refine ⟨t, ht2, fun t' ht' ↦ ht_uniq t' ?_⟩
  dsimp only at ht' ⊢
  rw [← globalInclusion_chartEmbedGlobal O (Int.natCast_nonneg (d + d)) t', ht']
  rfl

/-- Symmetry of `greenOp0` on `GlobalSobolev O 0`. -/
theorem inner_greenOp0_symm (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hd : 0 < d) (u v : GlobalSobolev O 0) :
    inner ℂ (greenOp0 O L hL_pos hL_symm hd u) v =
      inner ℂ u (greenOp0 O L hL_pos hL_symm hd v) := by
  have hv_split : v = (laplacianKer O L).starProjection v +
      laplacianOp O L 0 (greenOp O L hL_pos hL_symm hd v) := by
    rw [laplacianOp_greenOp O L hL_pos hL_symm hd v, add_sub_cancel]
  have hu_split : u = (laplacianKer O L).starProjection u +
      laplacianOp O L 0 (greenOp O L hL_pos hL_symm hd u) := by
    rw [laplacianOp_greenOp O L hL_pos hL_symm hd u, add_sub_cancel]
  have hgu_orth : inner ℂ (greenOp0 O L hL_pos hL_symm hd u)
      ((laplacianKer O L).starProjection v) = 0 := by
    rw [← inner_conj_symm]
    rw [(Submodule.mem_orthogonal _ _).mp (greenOp0_mem_orthogonal O L hL_pos hL_symm hd u) _
      ((laplacianKer O L).starProjection_apply_mem v), map_zero]
  have hgv_orth : inner ℂ ((laplacianKer O L).starProjection u)
      (greenOp0 O L hL_pos hL_symm hd v) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (greenOp0_mem_orthogonal O L hL_pos hL_symm hd v) _
      ((laplacianKer O L).starProjection_apply_mem u)
  have hsymm_L : ∀ x y : GlobalSobolev O ((d + d : ℕ) : ℤ),
      inner ℂ (globalInclusion O (Int.natCast_nonneg (d + d)) x) (laplacianOp O L 0 y) =
        inner ℂ (laplacianOp O L 0 x) (globalInclusion O (Int.natCast_nonneg (d + d)) y) := by
    intro x y
    have h1 := chartPairing_diffOpSobolev_symm O L hL_symm x
      (globalInclusion O (Int.natCast_nonneg (d + d)) y)
    have h2 := chartPairing_inclusion_right (Module.finrank ℝ E) (Module.finrank ℝ F) A.m
      (Int.natCast_nonneg (d + d)) x.1 (laplacianOp O L 0 y).1
    have hcomm := congrArg (fun T ↦ T y)
      (globalInclusion_comp_diffOpSobolev O O L (Int.natCast_nonneg (d + d)))
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    have hinc :
        globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0 - ((d + d : ℕ) : ℤ))
            (lefDiffOpSob O O L 0 (globalInclusion O (Int.natCast_nonneg (d + d)) y)) =
          globalInclusion O (by omega : -((d + d : ℕ) : ℤ) ≤ 0) (laplacianOp O L 0 y) := by
      rw [← hcomm]
      dsimp only [laplacianOp]
      rw [ContinuousLinearMap.comp_apply, globalInclusion_comp, globalInclusion_comp]
      rfl
    rw [hinc, globalInclusion_coe] at h1
    exact h2.symm.trans h1
  calc inner ℂ (greenOp0 O L hL_pos hL_symm hd u) v
      = inner ℂ (greenOp0 O L hL_pos hL_symm hd u)
          ((laplacianKer O L).starProjection v +
            laplacianOp O L 0 (greenOp O L hL_pos hL_symm hd v)) := by rw [← hv_split]
    _ = inner ℂ (greenOp0 O L hL_pos hL_symm hd u)
          (laplacianOp O L 0 (greenOp O L hL_pos hL_symm hd v)) := by
        rw [inner_add_right, hgu_orth, zero_add]
    _ = inner ℂ (laplacianOp O L 0 (greenOp O L hL_pos hL_symm hd u))
          (greenOp0 O L hL_pos hL_symm hd v) := hsymm_L _ _
    _ = inner ℂ ((laplacianKer O L).starProjection u +
          laplacianOp O L 0 (greenOp O L hL_pos hL_symm hd u))
          (greenOp0 O L hL_pos hL_symm hd v) := by
        rw [inner_add_left, hgv_orth, zero_add]
    _ = inner ℂ u (greenOp0 O L hL_pos hL_symm hd v) := by rw [← hu_split]

end PositiveLaplacian

end

end TauCeti
