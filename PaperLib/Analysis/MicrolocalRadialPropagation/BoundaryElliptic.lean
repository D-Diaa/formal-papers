module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BoundaryAgmon
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.Fredholm.ContinuousFamily
public import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Boundary Indicial Fredholm Index Zero, Smooth Regularity, and Uniform Line Bounds

Builds on `BoundaryAgmon` to establish the complete boundary indicial Fredholm theory for
Melrose's $\mathrm{b}$-calculus on a compact smooth $(n + 1)$-manifold with boundary $(X, \rho)$
equipped with a collar `c : RhoCollar ρ`, a collar-product metric `hc : IsCollarProductMetric c`,
and a `BChartAtlas c`:

1. **Fredholmness and index $0$** (`isFredholm_closedDiffOpExtend_mellinNormalOp`,
   `index_closedDiffOpExtend_mellinNormalOp_eq_zero`): combines the compact a priori estimate,
   Peetre's lemma, Hilbert-adjoint intertwining, large-$|\zeta|$ invertibility, and continuity
   of the Fredholm index on $\mathbb{C}$.
2. **Global $C^\infty$ elliptic regularity on $\partial X$**
   (`mem_range_embedClosedSmooth_of_mellinNormalOp_eq`): lifts `LocalElliptic`'s distributional
   Schwartz regularity through `chartMulCLM` and `closedReconCLM`.
3. **Adjoint bijectivity equivalence and uniform indicial-line Agmon bound**
   (`bijective_mellinNormalOp_iff_bijective_extend`,
   `bijective_bdryFormalAdjoint_mellinNormalOp_iff`,
   `exists_uniform_param_bound_of_bijective_line`): proves the boundary-adjoint bijectivity field
   of `ManifoldBCalculus` and yields the uniform-in-$\zeta$ parameter-Sobolev estimate along any
   invertible indicial line $\mathrm{Im}\,\sigma = -\ell$.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: indicial Fredholmness,
  index zero, smooth regularity, adjoint bijectivity, and uniform line estimates.
-/

public section

noncomputable section

open MeasureTheory Real Filter Set Topology Bundle
open scoped ContDiff SchwartzMap InnerProductSpace LineDeriv FourierTransform Manifold
  BesselPotentialSpace

namespace Microlocal

open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

section BoundaryFredholm

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

omit [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)] in
/-- `closedInner` agrees with `bdryInner` on $C^\infty(\partial X; \mathbb{C})$. -/
private lemma hasFormalAdjoint_closedInner_mellinNormalOp (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ) (hc : IsCollarProductMetric c (c.eps / 4)) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k) (σ : ℂ) :
    HasFormalAdjoint closedInner (mellinNormalOp c hρ G σ)
      (mellinNormalOp c hρ (bFormalAdjoint hρ G) (starRingEnd ℂ σ)) := by
  have h := hasFormalAdjoint_mellinNormalOp_of_mem c hρ hc hG (starRingEnd ℂ σ)
  rw [starRingEnd_self_apply] at h
  intro g h'
  have hgh := h g h'
  have heq : ∀ u v : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯,
      bdryInner u v = closedInner u v := fun u v ↦ by
    rw [bdryInner_def]
    rfl
  rwa [heq, heq] at hgh

/-- Explicit Hilbert-adjoint intertwining formula for the Sobolev extension of
$\widehat{N}_\sigma(G)$. -/
lemma adjoint_closedDiffOpExtend_mellinNormalOp (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k) (σ : ℂ) (r : ℝ) :
    let cov := atlas.bdryCov
    let hGadj : bFormalAdjoint hρ G ∈ bDiffOpSubmodule ρ k :=
      bFormalAdjoint_mem_bDiffOpSubmodule hρ hG
    let hord : -(r - (k : ℝ)) - (k : ℝ) = -r := by ring
    let Tadj : ClosedSobolevSpace cov (-(r - (k : ℝ))) →L[ℂ] ClosedSobolevSpace cov (-r) :=
      (closedSobolevCast cov hord).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (closedDiffOpExtend cov
          (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hGadj (starRingEnd ℂ σ))
          (-(r - (k : ℝ))))
    ContinuousLinearMap.adjoint
        (closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r) =
      (closedDualIntertwiner cov r).toContinuousLinearMap ∘L Tadj ∘L
        (closedDualIntertwiner cov (r - (k : ℝ))).symm.toContinuousLinearMap := by
  intro cov hGadj hord Tadj
  refine adjoint_eq_closedDualIntertwiner_comp cov
    (hasFormalAdjoint_closedInner_mellinNormalOp c hρ hc hG σ) _ Tadj
    (fun g ↦ closedDiffOpExtend_embedClosedSmooth cov _ r g) (fun h ↦ ?_)
  simp only [Tadj, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, closedDiffOpExtend_embedClosedSmooth,
    closedSobolevCast_embedClosedSmooth]

omit [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
/-- Ellipticity of `bFormalAdjoint hρ G` follows immediately from ellipticity of `G`. -/
private lemma elliptic_bFormalAdjoint (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ} {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (hell : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k G q ≠ 0) :
    ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k (bFormalAdjoint hρ G) q ≠ 0 := by
  intro q
  have h1 := principalSymbol_formalAdjoint c hρ (m := (k : ℝ))
    (by rwa [psiBOp_natCast]) q
  rw [principalSymbol_natCast, principalSymbol_natCast] at h1
  rw [h1]
  exact (map_ne_zero (starRingEnd ℂ)).mpr (hell q)

/-- Every $\mathrm{b}$-elliptic operator $G \in \mathrm{Diff}_{\mathrm{b}}^k(X)$ has a Fredholm
indicial operator $\widehat{N}_\sigma(G) : H^r(\partial X) \to H^{r - k}(\partial X)$ for all
$\sigma \in \mathbb{C}$ and $r \in \mathbb{R}$. -/
theorem isFredholm_closedDiffOpExtend_mellinNormalOp (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (hell : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k G q ≠ 0)
    (σ : ℂ) (r : ℝ) :
    (closedDiffOpExtend atlas.bdryCov
      (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r).IsFredholm := by
  let cov := atlas.bdryCov
  let T := closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r
  obtain ⟨C, _, hC⟩ := exists_closedDiffOpExtend_compact_estimate hρ atlas hG hell σ r
  have hK : IsCompactOperator (C • closedSobolevIncl cov (by linarith : r - 1 ≤ r)) :=
    (isCompactOperator_closedSobolevIncl cov (by linarith : r - 1 < r)).smul C
  have hker : FiniteDimensional ℂ (LinearMap.ker T.toLinearMap) :=
    T.finiteDimensional_ker_of_compact_estimate hK hC
  have hclosed : IsClosed (LinearMap.range T.toLinearMap :
      Set (ClosedSobolevSpace cov (r - (k : ℝ)))) :=
    T.isClosed_range_of_compact_estimate hK hC
  let hGadj : bFormalAdjoint hρ G ∈ bDiffOpSubmodule ρ k :=
    bFormalAdjoint_mem_bDiffOpSubmodule hρ hG
  let Tadj0 := closedDiffOpExtend cov
    (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hGadj (starRingEnd ℂ σ)) (-(r - (k : ℝ)))
  obtain ⟨Ca, _, hCa⟩ := exists_closedDiffOpExtend_compact_estimate hρ atlas hGadj
    (elliptic_bFormalAdjoint hρ hG hell) (starRingEnd ℂ σ) (-(r - (k : ℝ)))
  have hKa : IsCompactOperator (Ca • closedSobolevIncl cov
      (by linarith : -(r - (k : ℝ)) - 1 ≤ -(r - (k : ℝ)))) :=
    (isCompactOperator_closedSobolevIncl cov
      (by linarith : -(r - (k : ℝ)) - 1 < -(r - (k : ℝ)))).smul Ca
  have hker_adj0 : FiniteDimensional ℂ (LinearMap.ker Tadj0.toLinearMap) :=
    Tadj0.finiteDimensional_ker_of_compact_estimate hKa hCa
  have hker_adj : FiniteDimensional ℂ
      (LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap) := by
    have hadj := adjoint_closedDiffOpExtend_mellinNormalOp hρ hc atlas hG σ r
    let hord : -(r - (k : ℝ)) - (k : ℝ) = -r := by ring
    let Φ : ClosedSobolevSpace cov (r - (k : ℝ)) ≃L[ℂ]
        ClosedSobolevSpace cov (-(r - (k : ℝ))) :=
      (closedDualIntertwiner cov (r - (k : ℝ))).symm
    let Ψ : ClosedSobolevSpace cov (-(r - (k : ℝ)) - (k : ℝ)) ≃L[ℂ]
        ClosedSobolevSpace cov r :=
      (closedSobolevCast cov hord).toContinuousLinearEquiv.trans (closedDualIntertwiner cov r)
    have heq_ker : LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap =
        (LinearMap.ker Tadj0.toLinearMap).comap Φ.toLinearMap := by
      ext y
      simp only [LinearMap.mem_ker, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
      change ContinuousLinearMap.adjoint T y = 0 ↔ Tadj0 (Φ y) = 0
      have hTy : ContinuousLinearMap.adjoint T y = Ψ (Tadj0 (Φ y)) := by
        have h1 := congrArg (fun L : ClosedSobolevSpace cov (r - (k : ℝ)) →L[ℂ] _ ↦ L y) hadj
        simpa only [Φ, Ψ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          ContinuousLinearEquiv.trans_apply] using h1
      rw [hTy]
      exact ⟨fun h ↦ Ψ.injective (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩
    rw [heq_ker]
    exact FiniteDimensional.of_injective (Φ.toLinearEquiv.submoduleComap _)
      (fun a b h ↦ Subtype.ext (Φ.injective (congrArg Subtype.val h)))
  have hcoker : FiniteDimensional ℂ
      (ClosedSobolevSpace cov (r - (k : ℝ)) ⧸ LinearMap.range T.toLinearMap) :=
    (T.cokerEquivKerAdjoint hclosed).symm.toLinearEquiv.finiteDimensional
  exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker T hker hcoker

/-- For every $\mathrm{b}$-elliptic operator $G \in \mathrm{Diff}_{\mathrm{b}}^k(X)$, the
Fredholm index of $\widehat{N}_\sigma(G) : H^r(\partial X) \to H^{r - k}(\partial X)$ is $0$
for all $\sigma \in \mathbb{C}$ and $r \in \mathbb{R}$. -/
theorem index_closedDiffOpExtend_mellinNormalOp_eq_zero (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (hell : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k G q ≠ 0)
    (σ : ℂ) (r : ℝ) :
    (closedDiffOpExtend atlas.bdryCov
      (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r).index = 0 := by
  let cov := atlas.bdryCov
  let hGadj : bFormalAdjoint hρ G ∈ bDiffOpSubmodule ρ k :=
    bFormalAdjoint_mem_bDiffOpSubmodule hρ hG
  have hell_adj := elliptic_bFormalAdjoint hρ hG hell
  obtain ⟨M₁, C₁, hM₁, hC₁, hbd1⟩ := exists_large_zeta_param_bound hρ atlas hG hell 0 r
  obtain ⟨M₂, C₂, hM₂, hC₂, hbd2⟩ :=
    exists_large_zeta_param_bound hρ atlas hGadj hell_adj 0 (-(r - (k : ℝ)))
  let ζ₀ : ℝ := max M₁ M₂ + 1
  have hζ₀1 : M₁ ≤ |ζ₀| := by
    have hpos : 0 ≤ ζ₀ := by linarith [le_max_left M₁ M₂]
    rw [abs_of_nonneg hpos]
    linarith [le_max_left M₁ M₂]
  have hζ₀2 : M₂ ≤ |ζ₀| := by
    have hpos : 0 ≤ ζ₀ := by linarith [le_max_right M₁ M₂]
    rw [abs_of_nonneg hpos]
    linarith [le_max_right M₁ M₂]
  let σ₀ : ℂ := ((2 * π * ζ₀ : ℝ) : ℂ)
  have hσ₀_eq : ((2 * π * ζ₀ : ℝ) : ℂ) - Complex.I * ((0 : ℝ) : ℂ) = σ₀ := by simp [σ₀]
  have hσ₀_conj : starRingEnd ℂ σ₀ = σ₀ := Complex.conj_ofReal _
  have hker_zero : ∀ {H : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
      (hH : H ∈ bDiffOpSubmodule ρ k) {s C : ℝ} (_hC : 0 ≤ C),
      (∀ g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯,
        closedParamNormSq cov s ζ₀ g ≤
          C * closedParamNormSq cov (s - (k : ℝ)) ζ₀ (mellinNormalOp c hρ H σ₀ g)) →
      LinearMap.ker (closedDiffOpExtend cov
        (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hH σ₀) s).toLinearMap = ⊥ := by
    intro H hH s C hC hbd
    let a1 : ℝ := (1 + |ζ₀| ^ 2) ^ (-|s|)
    let a2 : ℝ := (1 + |ζ₀| ^ 2) ^ |s - (k : ℝ)|
    have ha1 : 0 < a1 := Real.rpow_pos_of_pos (by positivity) _
    let D : ℝ := √(C * a2 / a1)
    let TH := closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hH σ₀) s
    have hnorm : ∀ u : ClosedSobolevSpace cov s, ‖u‖ ≤ D * ‖TH u‖ := by
      have hsm : ∀ g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯,
          ‖embedClosedSmooth cov s g‖ ≤ D * ‖TH (embedClosedSmooth cov s g)‖ := fun g ↦ by
        have hb1 := (closedParamNormSq_equiv_bounded cov s (le_rfl : |ζ₀| ≤ |ζ₀|) g).1
        have hb2 := (closedParamNormSq_equiv_bounded cov (s - (k : ℝ)) (le_rfl : |ζ₀| ≤ |ζ₀|)
          (mellinNormalOp c hρ H σ₀ g)).2
        have hsq : ‖embedClosedSmooth cov s g‖ ^ 2 ≤
            (D * ‖TH (embedClosedSmooth cov s g)‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), closedDiffOpExtend_embedClosedSmooth,
            div_mul_eq_mul_div, le_div_iff₀ ha1]
          have h1 := hb1.trans ((hbd g).trans (mul_le_mul_of_nonneg_left hb2 hC))
          linarith
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      have hcl : IsClosed {u : ClosedSobolevSpace cov s | ‖u‖ ≤ D * ‖TH u‖} :=
        isClosed_le continuous_norm (continuous_const.mul TH.continuous.norm)
      exact fun u ↦ closure_minimal (by rintro _ ⟨g, rfl⟩; exact hsm g) hcl
        ((denseRange_embedClosedSmooth cov s) u)
    rw [Submodule.eq_bot_iff]
    intro u hu
    have h0 : TH u = 0 := hu
    have hle := hnorm u
    rw [h0, norm_zero, mul_zero] at hle
    exact norm_le_zero_iff.mp hle
  let T₀ := closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ₀) r
  have hT₀_fred := isFredholm_closedDiffOpExtend_mellinNormalOp hρ hc atlas hG hell σ₀ r
  have hkerT₀ : LinearMap.ker T₀.toLinearMap = ⊥ :=
    hker_zero hG hC₁ (fun g ↦ by simpa only [hσ₀_eq] using hbd1 ζ₀ hζ₀1 g)
  have hkerAdj₀ : LinearMap.ker (ContinuousLinearMap.adjoint T₀).toLinearMap = ⊥ := by
    have hker_a := hker_zero hGadj hC₂ (fun g ↦ by simpa only [hσ₀_eq] using hbd2 ζ₀ hζ₀2 g)
    have hadj := adjoint_closedDiffOpExtend_mellinNormalOp hρ hc atlas hG σ₀ r
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h1 : ContinuousLinearMap.adjoint T₀ y = 0 := hy
    rw [hadj] at h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h1
    have h2 := (closedDualIntertwiner cov r).injective (h1.trans (map_zero _).symm)
    let hord : -(r - (k : ℝ)) - (k : ℝ) = -r := by ring
    have h3 := (closedSobolevCast cov hord).injective (h2.trans (map_zero _).symm)
    have h4 : (closedDiffOpExtend cov
        (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hGadj σ₀) (-(r - (k : ℝ))))
        ((closedDualIntertwiner cov (r - (k : ℝ))).symm y) = 0 := by
      have hcast_eq : closedDiffOpExtend cov
          (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hGadj (starRingEnd ℂ σ₀))
          (-(r - (k : ℝ))) =
          closedDiffOpExtend cov
            (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hGadj σ₀) (-(r - (k : ℝ))) := by
        refine closedSobolev_clm_ext fun g ↦ ?_
        rw [closedDiffOpExtend_embedClosedSmooth, closedDiffOpExtend_embedClosedSmooth, hσ₀_conj]
      rwa [← hcast_eq]
    have h5 : (closedDualIntertwiner cov (r - (k : ℝ))).symm y = 0 := by
      rw [Submodule.eq_bot_iff] at hker_a
      exact hker_a _ h4
    exact (closedDualIntertwiner cov (r - (k : ℝ))).symm.injective (by rw [h5, map_zero])
  have hidx₀ : T₀.index = 0 := by
    rw [ContinuousLinearMap.index_eq_finrank_sub T₀, hkerT₀, finrank_bot,
      LinearEquiv.finrank_eq (T₀.cokerEquivKerAdjoint hT₀_fred.isClosed_range).toLinearEquiv,
      hkerAdj₀, finrank_bot]
    simp
  have hconst := Continuous.index_eq_of_preconnectedSpace
    (continuous_closedDiffOpExtend_mellinNormalOp hρ cov hG r)
    (fun z ↦ isFredholm_closedDiffOpExtend_mellinNormalOp hρ hc atlas hG hell z r) σ σ₀
  rw [hconst, hidx₀]

omit [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
/-- **Global $C^\infty$ elliptic regularity** for $\widehat{N}_\sigma(G)$ on $\partial X$: if
$u \in H^r(\partial X)$ maps under the Sobolev extension of $\widehat{N}_\sigma(G)$ to a smooth
function $f \in C^\infty(\partial X; \mathbb{C})$, then $u$ is represented by a smooth function
$g \in C^\infty(\partial X; \mathbb{C})$. -/
theorem mem_range_embedClosedSmooth_of_mellinNormalOp_eq (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (hell : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k G q ≠ 0)
    (σ : ℂ) (r : ℝ) (u : ClosedSobolevSpace atlas.bdryCov r)
    (f : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯)
    (hu : closedDiffOpExtend atlas.bdryCov
        (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r u =
      embedClosedSmooth atlas.bdryCov (r - (k : ℝ)) f) :
    ∃ g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯,
      u = embedClosedSmooth atlas.bdryCov r g := by
  let cov := atlas.bdryCov
  let ζ : ℝ := σ.re / (2 * π)
  let ℓ : ℝ := -σ.im
  have hσ : ((2 * π * ζ : ℝ) : ℂ) - Complex.I * (ℓ : ℂ) = σ := by
    have hre : 2 * π * ζ = σ.re := mul_div_cancel₀ σ.re (by positivity : (2 * π : ℝ) ≠ 0)
    rw [hre]
    apply Complex.ext <;> simp [ℓ]
  have hchart : ∀ i : Fin cov.count, ∃ w : 𝓢(TauCeti.CoordinateSpace n, ℂ),
      u.1 i = SchwartzMap.toBesselPotentialSpaceCLM r 2 w := by
    intro i
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
    let φ := closedLocWeight cov i
    have hφ_cs : HasCompactSupport (φ : TauCeti.CoordinateSpace n → ℂ) :=
      hasCompactSupport_closedLocWeight cov i
    have hφ_sub : tsupport (φ : TauCeti.CoordinateSpace n → ℂ) ⊆ ei.target :=
      (tsupport_closedLocWeight_subset cov i).trans (closedChartCompact_subset_target cov i)
    obtain ⟨χ, hχ_cs, hχ_sub, hχ_eq⟩ :=
      exists_complex_schwartz_cutoff_between hφ_cs ei.open_target hφ_sub
    obtain ⟨ψ, hψ_cs, hψ_sub, hψ_eq⟩ :=
      exists_complex_schwartz_cutoff_between hχ_cs ei.open_target hχ_sub
    obtain ⟨ψ', hψ'_cs, hψ'_sub, hψ'_eq⟩ :=
      exists_complex_schwartz_cutoff_between hψ_cs ei.open_target hψ_sub
    obtain ⟨W, hW_open, hψ_W, hW_sub, hψ'_one⟩ :=
      exists_open_between_eq_one ei.open_target hψ_sub hψ'_eq
    obtain ⟨_, N, _, _, _, _, _, hsymN, hmelN, _⟩ :=
      exists_collarCoordDiffOp hρ atlas i ℓ ψ' hψ'_cs hψ'_sub hW_open hW_sub hψ'_one hG
    have hell_N : ∀ z ∈ tsupport (φ : TauCeti.CoordinateSpace n → ℂ),
        ∀ ξ : TauCeti.CoordinateSpace (n + 1), ξ ≠ 0 →
          N.principalPoly (consCoord 0 z) ξ ≠ 0 := by
      intro z hz ξ hξ
      have hz1 : z ∈ tsupport (χ : TauCeti.CoordinateSpace n → ℂ) :=
        subset_tsupport _ (by
          have h1' : χ z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ_eq z hz)
          simp [Function.mem_support, h1'])
      have hzW : z ∈ W := hψ_W (subset_tsupport _ (by
        have h2' : ψ z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hψ_eq z hz1)
        simp [Function.mem_support, h2']))
      have htail : tailCoord (consCoord (0 : ℝ) z) ∈ W := by rwa [tailCoord_consCoord]
      rw [hsymN htail hξ, tailCoord_consCoord]
      exact homogExt_ne_zero_of_ne_zero (k : ℝ)
        (collarLift_snd_ne_zero hρ atlas i (q := (0, z)) ⟨⟨le_rfl, c.eps_pos⟩, hW_sub hzW⟩ hξ)
        (hell _)
    have hell_slice := exists_sliceOp_elliptic_const N ζ hφ_cs hell_N
    let symχ := TauCeti.Symbol.inclusion (by simp : (0 : ℝ) + (k : ℝ) ≤ (k : ℝ))
      ((spatialScalarSymbol χ χ.smooth').comp (N.sliceOp ζ).toSymbol)
    have hsymχ_cs : symχ.HasCompactSpatialSupport :=
      ((hasCompactSpatialSupport_spatialScalarSymbol χ.smooth' hχ_cs).comp_right _).inclusion _
    let Q := symχ.quantizeSobolev hsymχ_cs r
    have hclm_eq : Q.comp (chartMulCLM cov i ψ hψ_cs hψ_sub r) =
        (chartMulCLM cov i χ hχ_cs hχ_sub (r - (k : ℝ))).comp
          (closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r) := by
      refine closedSobolev_clm_ext fun g ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, chartMulCLM_embedClosedSmooth,
        closedDiffOpExtend_embedClosedSmooth]
      refine BesselPotentialSpace.ext ?_
      ext η
      rw [TauCeti.Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      congr 1
      have hqval : TauCeti.quantizeSchwartzValue symχ.coefficient
          (chartMulSchwartz cov i ψ hψ_cs hψ_sub g) z =
          χ z * (N.sliceOp ζ).applySchwartz (chartMulSchwartz cov i ψ hψ_cs hψ_sub g) z := by
        rw [← (N.sliceOp ζ).quantizeSchwartzValue_toSymbol _ z, TauCeti.quantizeSchwartzValue_def,
          TauCeti.quantizeSchwartzValue_def, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        simp only [symχ, TauCeti.Symbol.coefficient_inclusion, TauCeti.Symbol.coefficient_comp,
          coefficient_spatialScalarSymbol, ContinuousLinearMap.comp_apply,
          smul_apply, ContinuousLinearMap.id_apply]
        rw [smul_comm, smul_eq_mul]
      rw [hqval, chartMulSchwartz_apply]
      by_cases hz : z ∈ tsupport (χ : TauCeti.CoordinateSpace n → ℂ)
      · have hzt : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target := hχ_sub hz
        have hzW : z ∈ W := hψ_W (subset_tsupport _ (by
          have h2' : ψ z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hψ_eq z hz)
          simp [Function.mem_support, h2']))
        have hev : (chartMulSchwartz cov i ψ hψ_cs hψ_sub g :
            TauCeti.CoordinateSpace n → ℂ) =ᶠ[𝓝 z] fun y ↦ g (ei.symm y) := by
          filter_upwards [mem_nhdsSet_iff_forall.mp hψ_eq z hz, ei.open_target.mem_nhds hzt]
            with y hy1 hy2
          rw [chartMulSchwartz_apply, Set.indicator_of_mem hy2, hy1, one_mul]
        rw [Set.indicator_of_mem hzt, hmelN ζ g _ hzW hev, hσ]
      · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        rw [hχ0, zero_mul]
        symm
        exact Set.indicator_apply_eq_zero.mpr fun _ ↦ by rw [hχ0, zero_mul]
    have hQu : (Q (chartMulCLM cov i ψ hψ_cs hψ_sub r u)).toDistr =
        (SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
          (chartMulSchwartz cov i χ hχ_cs hχ_sub f)).toDistr := by
      have h1 := congrArg (fun L : ClosedSobolevSpace cov r →L[ℂ] _ ↦ L u) hclm_eq
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h1
      rw [h1]
      have hu' : closedDiffOpExtend cov
            (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r u =
          embedClosedSmooth cov (r - (k : ℝ)) f := hu
      rw [hu', chartMulCLM_embedClosedSmooth]
    obtain ⟨w, _, _, hw_distr⟩ := local_elliptic_regularity_schwartz (N.sliceOp ζ) φ χ
      hφ_cs hχ_cs hχ_eq hell_slice (chartMulCLM cov i ψ hψ_cs hψ_sub r u)
      (chartMulSchwartz cov i χ hχ_cs hχ_sub f) hQu
    have hsmul_eq : (BesselPotentialSpace.smulLeftCLM r φ).comp
          (chartMulCLM cov i ψ hψ_cs hψ_sub r) =
        (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin cov.count ↦ H^{r}(TauCeti.CoordinateSpace n, ℂ)) i).comp
          (closedSobolevSubmodule cov r).subtypeL := by
      refine closedSobolev_clm_ext fun g ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, chartMulCLM_embedClosedSmooth,
        Submodule.coe_subtypeL, Submodule.coe_subtype, PiLp.proj_apply]
      have hsmul_sch : BesselPotentialSpace.smulLeftCLM r φ
            (SchwartzMap.toBesselPotentialSpaceCLM r 2
              (chartMulSchwartz cov i ψ hψ_cs hψ_sub g)) =
          SchwartzMap.toBesselPotentialSpaceCLM r 2
            (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace n → ℂ)
              (chartMulSchwartz cov i ψ hψ_cs hψ_sub g)) := by
        apply BesselPotentialSpace.ext
        rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
      rw [hsmul_sch]
      change SchwartzMap.toBesselPotentialSpaceCLM r 2 _ =
        SchwartzMap.toBesselPotentialSpaceCLM r 2 (closedLocSchwartz cov i g)
      congr 1
      rw [closedLocSchwartz_eq_chartMulSchwartz cov i g]
      refine chartMulSchwartz_smulLeft cov i φ ψ hφ_cs hφ_sub hψ_cs hψ_sub (fun z hz ↦ ?_) g
      have hz1 : z ∈ tsupport (χ : TauCeti.CoordinateSpace n → ℂ) :=
        subset_tsupport _ (by
          have h1' : χ z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ_eq z hz)
          simp [Function.mem_support, h1'])
      exact mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hψ_eq z hz1)
    have hui : u.1 i = BesselPotentialSpace.smulLeftCLM r φ
        (chartMulCLM cov i ψ hψ_cs hψ_sub r u) := by
      have h1 := congrArg (fun L : ClosedSobolevSpace cov r →L[ℂ] _ ↦ L u) hsmul_eq
      simpa only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, PiLp.proj_apply] using h1.symm
    exact ⟨w, by rw [hui]; exact BesselPotentialSpace.ext hw_distr⟩
  choose w hw using hchart
  refine ⟨closedReconSmooth cov w, ?_⟩
  rw [← closedReconCLM_self cov r u, ← closedReconCLM_toBessel cov r w]
  congr 1
  exact PiLp.ext fun i ↦ hw i

end BoundaryFredholm

/-! ### Section 3: Bijectivity Equivalences and Uniform Indicial-Line Agmon Bound -/

section BoundaryBijectivity

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Smooth bijectivity of $\widehat{N}_\sigma(G)$ on $C^\infty(\partial X; \mathbb{C})$ is
equivalent to bijectivity of its Sobolev extension $H^r(\partial X) \to H^{r-k}(\partial X)$
for any $r \in \mathbb{R}$, and also equivalent to injectivity on $C^\infty(\partial X)$. -/
theorem bijective_mellinNormalOp_iff_bijective_extend (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (hell : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k G q ≠ 0)
    (σ : ℂ) (r : ℝ) :
    Function.Bijective (mellinNormalOp c hρ G σ) ↔
      Function.Bijective (closedDiffOpExtend atlas.bdryCov
        (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r) := by
  let cov := atlas.bdryCov
  let T := closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) r
  have hT_fred := isFredholm_closedDiffOpExtend_mellinNormalOp hρ hc atlas hG hell σ r
  have hT_idx := index_closedDiffOpExtend_mellinNormalOp_eq_zero hρ hc atlas hG hell σ r
  constructor
  · intro hbij
    have hker : LinearMap.ker T.toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      have h0 : T u = embedClosedSmooth cov (r - (k : ℝ)) 0 := by
        rw [map_zero]; exact hu
      obtain ⟨g, rfl⟩ :=
        mem_range_embedClosedSmooth_of_mellinNormalOp_eq hρ atlas hG hell σ r u 0 h0
      rw [closedDiffOpExtend_embedClosedSmooth] at h0
      have hg0 : mellinNormalOp c hρ G σ g = 0 := embedClosedSmooth_injective cov (r - (k : ℝ)) h0
      have hg : g = 0 := hbij.1 (by rw [hg0, map_zero])
      rw [hg, map_zero]
    exact (ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp
      (hT_fred.isInvertible_of_index_eq_zero hT_idx (Or.inl hker))).2
  · intro hT_bij
    constructor
    · intro g₁ g₂ h12
      have hT_eq : T (embedClosedSmooth cov r g₁) = T (embedClosedSmooth cov r g₂) := by
        rw [closedDiffOpExtend_embedClosedSmooth, closedDiffOpExtend_embedClosedSmooth, h12]
      exact embedClosedSmooth_injective cov r (hT_bij.1 hT_eq)
    · intro f
      obtain ⟨u, hu⟩ := hT_bij.2 (embedClosedSmooth cov (r - (k : ℝ)) f)
      obtain ⟨g, rfl⟩ :=
        mem_range_embedClosedSmooth_of_mellinNormalOp_eq hρ atlas hG hell σ r u f hu
      rw [closedDiffOpExtend_embedClosedSmooth] at hu
      exact ⟨g, embedClosedSmooth_injective cov (r - (k : ℝ)) hu⟩

/-- Non-bijectivity of $\widehat{N}_\sigma(G)$ on $C^\infty(\partial X)$ produces a nonzero
smooth kernel element $g \in C^\infty(\partial X; \mathbb{C})$. -/
lemma exists_nonzero_ker_mellinNormalOp_of_not_bijective (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (hell : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k G q ≠ 0)
    (σ : ℂ) (hnb : ¬Function.Bijective (mellinNormalOp c hρ G σ)) :
    ∃ g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯,
      g ≠ 0 ∧ mellinNormalOp c hρ G σ g = 0 := by
  let cov := atlas.bdryCov
  let T := closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG σ) 0
  have hT_fred := isFredholm_closedDiffOpExtend_mellinNormalOp hρ hc atlas hG hell σ 0
  have hT_idx := index_closedDiffOpExtend_mellinNormalOp_eq_zero hρ hc atlas hG hell σ 0
  have hT_nb : ¬Function.Bijective T := by
    intro hb
    exact hnb ((bijective_mellinNormalOp_iff_bijective_extend hρ hc atlas hG hell σ 0).mpr hb)
  have hker_ne : LinearMap.ker T.toLinearMap ≠ ⊥ := by
    intro hbot
    exact hT_nb (ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp
      (hT_fred.isInvertible_of_index_eq_zero hT_idx (Or.inl hbot))).2
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hu0 : T u = embedClosedSmooth cov (0 - (k : ℝ)) 0 := by rw [map_zero]; exact hu_ker
  obtain ⟨g, rfl⟩ :=
    mem_range_embedClosedSmooth_of_mellinNormalOp_eq hρ atlas hG hell σ 0 u 0 hu0
  rw [closedDiffOpExtend_embedClosedSmooth] at hu0
  refine ⟨g, fun hg0 ↦ hu_ne (by rw [hg0, map_zero]),
    embedClosedSmooth_injective cov (0 - (k : ℝ)) hu0⟩

/-- **Boundary-adjoint bijectivity equivalence** (Field 1 of `ManifoldBCalculus`): for any
$\mathrm{b}$-elliptic $A \in \Psi_{\mathrm{b}}^m(X)$ and any $\sigma \in \mathbb{C}$,
$(\widehat{N}_\sigma(A))^\dagger$ is bijective on $C^\infty(\partial X; \mathbb{C})$ if and
only if $\widehat{N}_\sigma(A)$ is bijective on $C^\infty(\partial X; \mathbb{C})$. -/
theorem bijective_bdryFormalAdjoint_mellinNormalOp_iff (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) {m : ℝ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m)
    (hell : ∀ q : UnitTangentBundle n X, principalSymbol c m A q ≠ 0) (σ : ℂ) :
    Function.Bijective (bdryFormalAdjointOp hρ (mellinNormalOp c hρ A σ)) ↔
      Function.Bijective (mellinNormalOp c hρ A σ) := by
  by_cases hX : IsEmpty X
  · have hsub : Subsingleton (C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :=
      ⟨fun g₁ g₂ ↦ by ext y; exact (hX.false y.1).elim⟩
    exact ⟨fun _ ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
      fun _ ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩
  · rw [not_isEmpty_iff] at hX
    have hnat : ∃ k : ℕ, (k : ℝ) = m := by
      by_contra hnot
      obtain ⟨x₀⟩ := hX
      obtain ⟨q₀, -⟩ := UnitTangentBundle.baseProj_surjective (n := n) x₀
      have h0 := hell q₀
      rw [principalSymbol_of_not_nat c hnot] at h0
      exact h0 rfl
    rcases hnat with ⟨k, rfl⟩
    rw [psiBOp_natCast] at hA
    have hell_k : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k A q ≠ 0 := fun q ↦ by
      simpa only [principalSymbol_natCast] using hell q
    have hAadj : bFormalAdjoint hρ A ∈ bDiffOpSubmodule ρ k :=
      bFormalAdjoint_mem_bDiffOpSubmodule hρ hA
    have hell_adj := elliptic_bFormalAdjoint hρ hA hell_k
    have hconj_eq : bdryFormalAdjointOp hρ (mellinNormalOp c hρ A σ) =
        mellinNormalOp c hρ (bFormalAdjoint hρ A) (starRingEnd ℂ σ) := by
      have h1 := mellinNormalOp_formalAdjoint c hρ hc (m := (k : ℝ)) (A := A)
        (by rwa [psiBOp_natCast]) (starRingEnd ℂ σ)
      rw [starRingEnd_self_apply] at h1
      exact h1.symm
    rw [hconj_eq,
      bijective_mellinNormalOp_iff_bijective_extend hρ hc atlas hAadj hell_adj
        (starRingEnd ℂ σ) (-(0 - (k : ℝ))),
      bijective_mellinNormalOp_iff_bijective_extend hρ hc atlas hA hell_k σ 0]
    let cov := atlas.bdryCov
    let T := closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hA σ) 0
    let Tadj0 := closedDiffOpExtend cov
      (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hAadj (starRingEnd ℂ σ)) (-(0 - (k : ℝ)))
    have hT_fred := isFredholm_closedDiffOpExtend_mellinNormalOp hρ hc atlas hA hell_k σ 0
    have hT_idx := index_closedDiffOpExtend_mellinNormalOp_eq_zero hρ hc atlas hA hell_k σ 0
    have hTa_fred := isFredholm_closedDiffOpExtend_mellinNormalOp hρ hc atlas hAadj hell_adj
      (starRingEnd ℂ σ) (-(0 - (k : ℝ)))
    have hTa_idx := index_closedDiffOpExtend_mellinNormalOp_eq_zero hρ hc atlas hAadj hell_adj
      (starRingEnd ℂ σ) (-(0 - (k : ℝ)))
    have hadj := adjoint_closedDiffOpExtend_mellinNormalOp hρ hc atlas hA σ 0
    let hord : -(0 - (k : ℝ)) - (k : ℝ) = -0 := by ring
    let Φ : ClosedSobolevSpace cov (0 - (k : ℝ)) ≃L[ℂ]
        ClosedSobolevSpace cov (-(0 - (k : ℝ))) :=
      (closedDualIntertwiner cov (0 - (k : ℝ))).symm
    let Ψ : ClosedSobolevSpace cov (-(0 - (k : ℝ)) - (k : ℝ)) ≃L[ℂ]
        ClosedSobolevSpace cov 0 :=
      (closedSobolevCast cov hord).toContinuousLinearEquiv.trans (closedDualIntertwiner cov 0)
    have hker_iff : LinearMap.ker Tadj0.toLinearMap = ⊥ ↔
        LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap = ⊥ := by
      have hTy : ∀ y, ContinuousLinearMap.adjoint T y = Ψ (Tadj0 (Φ y)) := fun y ↦ by
        have h1 := congrArg (fun L : ClosedSobolevSpace cov (0 - (k : ℝ)) →L[ℂ] _ ↦ L y) hadj
        simpa only [Φ, Ψ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          ContinuousLinearEquiv.trans_apply] using h1
      constructor
      · intro hbot
        rw [Submodule.eq_bot_iff] at hbot ⊢
        intro y hy
        have h1 : Ψ (Tadj0 (Φ y)) = 0 := by rw [← hTy y]; exact hy
        have h2 : Tadj0 (Φ y) = 0 := Ψ.injective (by rw [h1, map_zero])
        have h3 : Φ y = 0 := hbot _ h2
        exact Φ.injective (by rw [h3, map_zero])
      · intro hbot
        rw [Submodule.eq_bot_iff] at hbot ⊢
        intro z hz
        have h1 : ContinuousLinearMap.adjoint T (Φ.symm z) = 0 := by
          rw [hTy, ContinuousLinearEquiv.apply_symm_apply, show Tadj0 z = 0 from hz, map_zero]
        have h2 : Φ.symm z = 0 := hbot _ h1
        exact Φ.symm.injective (by rw [h2, map_zero])
    constructor
    · intro hTa_bij
      have hker_a : LinearMap.ker Tadj0.toLinearMap = ⊥ :=
        LinearMap.ker_eq_bot.mpr hTa_bij.1
      exact (ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp
        (hT_fred.isInvertible_of_index_eq_zero hT_idx (Or.inr (hker_iff.mp hker_a)))).2
    · intro hT_bij
      have hker_adj : LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        obtain ⟨x, hx⟩ := hT_bij.2 y
        have hinner : ⟪y, y⟫_ℂ = 0 := by
          calc ⟪y, y⟫_ℂ = ⟪T x, y⟫_ℂ := by rw [hx]
            _ = ⟪x, ContinuousLinearMap.adjoint T y⟫_ℂ :=
                (ContinuousLinearMap.adjoint_inner_right T x y).symm
            _ = 0 := by rw [show ContinuousLinearMap.adjoint T y = 0 from hy, inner_zero_right]
        exact inner_self_eq_zero.mp hinner
      exact (ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp
        (hTa_fred.isInvertible_of_index_eq_zero hTa_idx (Or.inl (hker_iff.mpr hker_adj)))).2

/-- **Uniform indicial-line parameter-Sobolev bound**: if $\widehat{N}_\sigma(G)$ is bijective on
$C^\infty(\partial X; \mathbb{C})$ for every $\sigma$ on the line $\mathrm{Im}\,\sigma = -\ell$,
then there exists $C \ge 0$ (uniform over all $\zeta \in \mathbb{R}$ and all
$g \in C^\infty(\partial X; \mathbb{C})$) such that
$$\|g\|_{H^r_\zeta(\partial X)}^2 \le C
  \|\widehat{N}_{2\pi\zeta - i\ell}(G) g\|_{H^{r - k}_\zeta(\partial X)}^2.$$ -/
theorem exists_uniform_param_bound_of_bijective_line (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) {k : ℕ}
    {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (hell : ∀ q : UnitTangentBundle n X, diffPrincipalSymbol c k G q ≠ 0)
    (ℓ r : ℝ)
    (hbij : ∀ σ : ℂ, σ.im = -ℓ → Function.Bijective (mellinNormalOp c hρ G σ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ) (g : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯),
      closedParamNormSq atlas.bdryCov r ζ g ≤
        C * closedParamNormSq atlas.bdryCov (r - (k : ℝ)) ζ
          (mellinNormalOp c hρ G ((2 * π * ζ : ℝ) - Complex.I * (ℓ : ℂ)) g) := by
  let cov := atlas.bdryCov
  obtain ⟨M₀, C_big, hM₀, hC_big, hbig⟩ := exists_large_zeta_param_bound hρ atlas hG hell ℓ r
  let σOf : ℝ → ℂ := fun ζ ↦ ((2 * π * ζ : ℝ) : ℂ) - Complex.I * (ℓ : ℂ)
  have hσOf_cont : Continuous σOf :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).sub continuous_const
  let TOf : ℝ → ClosedSobolevSpace cov r →L[ℂ] ClosedSobolevSpace cov (r - (k : ℝ)) :=
    fun ζ ↦ closedDiffOpExtend cov (mellinNormalOp_mem_closedDiffOpSubmodule c hρ hG (σOf ζ)) r
  have hTOf_cont : Continuous TOf :=
    (continuous_closedDiffOpExtend_mellinNormalOp hρ cov hG r).comp hσOf_cont
  have hloc : ∀ ζ₀ : ℝ, ∃ U : Set ℝ, IsOpen U ∧ ζ₀ ∈ U ∧ ∃ C_U : ℝ, 0 ≤ C_U ∧
      ∀ ζ ∈ U, ∀ u : ClosedSobolevSpace cov r, ‖u‖ ≤ C_U * ‖TOf ζ u‖ := by
    intro ζ₀
    have him : (σOf ζ₀).im = -ℓ := by simp [σOf]
    have hT_bij : Function.Bijective (TOf ζ₀) :=
      (bijective_mellinNormalOp_iff_bijective_extend hρ hc atlas hG hell (σOf ζ₀) r).mp
        (hbij (σOf ζ₀) him)
    let e := ContinuousLinearEquiv.ofBijective (TOf ζ₀)
      (LinearMap.ker_eq_bot.mpr hT_bij.1) (LinearMap.range_eq_top.mpr hT_bij.2)
    let K₀ : ℝ := max ‖e.symm.toContinuousLinearMap‖ 1
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hbd₀ : ∀ u : ClosedSobolevSpace cov r, ‖u‖ ≤ K₀ * ‖TOf ζ₀ u‖ := fun u ↦ by
      have h1 : e.symm (TOf ζ₀ u) = u := e.symm_apply_apply u
      calc ‖u‖ = ‖e.symm.toContinuousLinearMap (TOf ζ₀ u)‖ := by
            change ‖u‖ = ‖e.symm (TOf ζ₀ u)‖
            rw [h1]
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖TOf ζ₀ u‖ := e.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ K₀ * ‖TOf ζ₀ u‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    let U : Set ℝ := {ζ : ℝ | ‖TOf ζ - TOf ζ₀‖ < (2 * K₀)⁻¹}
    have hU_open : IsOpen U :=
      isOpen_lt (hTOf_cont.sub continuous_const).norm continuous_const
    have hζ₀_U : ζ₀ ∈ U := by
      change ‖TOf ζ₀ - TOf ζ₀‖ < (2 * K₀)⁻¹
      rw [sub_self, norm_zero]
      positivity
    refine ⟨U, hU_open, hζ₀_U, 2 * K₀, by positivity, fun ζ hζ u ↦ ?_⟩
    have hdiff : ‖(TOf ζ - TOf ζ₀) u‖ ≤ (2 * K₀)⁻¹ * ‖u‖ :=
      (ContinuousLinearMap.le_opNorm _ u).trans
        (mul_le_mul_of_nonneg_right (le_of_lt hζ) (norm_nonneg u))
    have htri : ‖TOf ζ₀ u‖ ≤ ‖TOf ζ u‖ + ‖(TOf ζ - TOf ζ₀) u‖ := by
      have heq : TOf ζ₀ u = TOf ζ u - (TOf ζ - TOf ζ₀) u := by simp
      rw [heq]
      exact norm_sub_le _ _
    have h1 : ‖u‖ ≤ K₀ * (‖TOf ζ u‖ + (2 * K₀)⁻¹ * ‖u‖) :=
      (hbd₀ u).trans (mul_le_mul_of_nonneg_left (by linarith) hK₀_pos.le)
    have h2 : K₀ * (‖TOf ζ u‖ + (2 * K₀)⁻¹ * ‖u‖) = K₀ * ‖TOf ζ u‖ + (1 / 2) * ‖u‖ := by
      have hKne : K₀ ≠ 0 := hK₀_pos.ne'
      field_simp [hKne]
    linarith
  choose U hU_open hζ_U CU hCU0 hU_bd using hloc
  obtain ⟨S, hS_cov⟩ := (isCompact_Icc (a := -M₀) (b := M₀)).elim_finite_subcover U hU_open
    (fun ζ _ ↦ Set.mem_iUnion.mpr ⟨ζ, hζ_U ζ⟩)
  let C_comp : ℝ := ∑ ζ₀ ∈ S, CU ζ₀
  have hC_comp0 : 0 ≤ C_comp := Finset.sum_nonneg fun ζ₀ _ ↦ hCU0 ζ₀
  let a1 : ℝ := (1 + M₀ ^ 2) ^ |r|
  let a2 : ℝ := (1 + M₀ ^ 2) ^ (-|r - (k : ℝ)|)
  have ha2 : 0 < a2 := Real.rpow_pos_of_pos (by positivity) _
  let C_mid : ℝ := a1 * C_comp ^ 2 / a2
  refine ⟨max C_big C_mid, le_trans hC_big (le_max_left _ _), fun ζ g ↦ ?_⟩
  by_cases hζ : M₀ ≤ |ζ|
  · exact (hbig ζ hζ g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (closedParamNormSq_nonneg _ _ _ _))
  · push Not at hζ
    have hζ_Icc : ζ ∈ Set.Icc (-M₀) M₀ := abs_le.mp hζ.le
    have hmem := hS_cov hζ_Icc
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨ζ₀, hζ₀S, hζU⟩
    have hCU_le : CU ζ₀ ≤ C_comp := Finset.single_le_sum (fun x _ ↦ hCU0 x) hζ₀S
    have hnorm : ‖embedClosedSmooth cov r g‖ ≤
        C_comp * ‖embedClosedSmooth cov (r - (k : ℝ)) (mellinNormalOp c hρ G (σOf ζ) g)‖ := by
      have h1 := hU_bd ζ₀ ζ hζU (embedClosedSmooth cov r g)
      rw [show TOf ζ (embedClosedSmooth cov r g) =
        embedClosedSmooth cov (r - (k : ℝ)) (mellinNormalOp c hρ G (σOf ζ) g) from
        closedDiffOpExtend_embedClosedSmooth cov _ r g] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hCU_le (norm_nonneg _))
    have hb_hi := (closedParamNormSq_equiv_bounded cov r hζ.le g).2
    have hb_lo := (closedParamNormSq_equiv_bounded cov (r - (k : ℝ)) hζ.le
      (mellinNormalOp c hρ G (σOf ζ) g)).1
    have hmid : closedParamNormSq cov r ζ g ≤
        C_mid * closedParamNormSq cov (r - (k : ℝ)) ζ (mellinNormalOp c hρ G (σOf ζ) g) := by
      have hsq : ‖embedClosedSmooth cov r g‖ ^ 2 ≤
          C_comp ^ 2 * ‖embedClosedSmooth cov (r - (k : ℝ))
            (mellinNormalOp c hρ G (σOf ζ) g)‖ ^ 2 := by
        calc ‖embedClosedSmooth cov r g‖ ^ 2
            ≤ (C_comp * ‖embedClosedSmooth cov (r - (k : ℝ))
                (mellinNormalOp c hρ G (σOf ζ) g)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = _ := mul_pow _ _ _
      have ha1 : 0 ≤ a1 := by positivity
      calc closedParamNormSq cov r ζ g
          ≤ a1 * ‖embedClosedSmooth cov r g‖ ^ 2 := hb_hi
        _ ≤ a1 * (C_comp ^ 2 * ‖embedClosedSmooth cov (r - (k : ℝ))
              (mellinNormalOp c hρ G (σOf ζ) g)‖ ^ 2) := mul_le_mul_of_nonneg_left hsq ha1
        _ = C_mid * (a2 * ‖embedClosedSmooth cov (r - (k : ℝ))
              (mellinNormalOp c hρ G (σOf ζ) g)‖ ^ 2) := by
            dsimp only [C_mid]
            field_simp [ha2.ne']
        _ ≤ C_mid * closedParamNormSq cov (r - (k : ℝ)) ζ (mellinNormalOp c hρ G (σOf ζ) g) :=
            mul_le_mul_of_nonneg_left hb_lo (by positivity)
    exact hmid.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (closedParamNormSq_nonneg _ _ _ _))

end BoundaryBijectivity

end Microlocal

end
