module

public import PaperLib.Geometry.Finsler.HomotheticFlow
public import PaperLib.Geometry.Finsler.ProfileRegularity
public import PaperLib.Geometry.Finsler.Reversibility

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Unit

/-!
# Manifold Generalized $(\alpha, \beta)$-Metrics, Smooth Dual Profiles, and Zermelo Navigation

Manifold-level theory of generalized $(\alpha, \beta)$-metrics
$F_x(y) = \lVert y \rVert_g \Phi(\lVert B_x \rVert_g^2,
\langle B_x, y \rangle_g / \lVert y \rVert_g)$ on Riemannian manifolds $(M, I)$: reversibility
invariance under linear equivalences, dual-profile and surface-area bundle coefficients, $C^\infty$
smoothness and differentiability across $\{B_x = 0\}$, the $\Lambda(q, r)$ chain rule, general and
geodesic-normal mean-curvature comparisons, transnormal--CMC, and Zermelo Randers navigation.

## Main declarations

- `FinslerGeometry.isReversible_comp_linearEquiv_iff`, `reversibility_comp_linearEquiv`.
- `FinslerGeometry.manifoldGenAlphaBetaMetric`, `manifoldGenAlphaBeta{Psi,PsiR,UnitNormal}`,
  `manifoldGenAlphaBetaLambda{,Q,R}`, `manifoldRandersNavMetric`.
- `FinslerGeometry.manifold_genAlphaBeta_normal_volume_flux_comparison`,
  `mvfderiv_manifoldGenAlphaBetaLambda`, `manifold_genAlphaBeta_general_meanCurvature_comparison`,
  `manifold_genAlphaBeta_reduced_meanCurvature_comparison`,
  `manifold_genAlphaBeta_transnormal_cmc_characterization`,
  `manifold_genAlphaBeta_isFinslerIsoparametricOn_reparametrization`,
  `weightedMeanCurvature_manifoldRandersNavMetric{,_of_homothetic}`.
-/

@[expose] public section
open Bundle CovariantDerivative Filter Set VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Topology
/-! ### 1. Reversibility Invariance Under Linear Equivalences -/
namespace FinslerGeometry
section ReversibilityLinearEquiv
variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
/-- Precomposing `F : E₂ → ℝ` with `e : E₁ ≃ₗ[ℝ] E₂` preserves `IsReversible`. -/
@[grind =] theorem isReversible_comp_linearEquiv_iff (F : E₂ → ℝ) (e : E₁ ≃ₗ[ℝ] E₂) :
    IsReversible (F ∘ e) ↔ IsReversible F := by
  rw [isReversible_iff, isReversible_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ by dsimp only [Function.comp_apply]; rw [map_neg, h]⟩
  simpa only [Function.comp_apply, map_neg, e.apply_symm_apply] using h (e.symm y)

/-- Precomposing `F : E₂ → ℝ` with `e : E₁ ≃ₗ[ℝ] E₂` preserves `reversibility`. -/
@[simp, grind =] theorem reversibility_comp_linearEquiv (F : E₂ → ℝ) (e : E₁ ≃ₗ[ℝ] E₂) :
    reversibility (F ∘ e) = reversibility F := by
  rw [reversibility_def, reversibility_def]; congr 1; ext r; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, e.map_ne_zero_iff.mpr hx, by dsimp only [Function.comp_apply]; rw [map_neg]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.symm y, e.symm.map_ne_zero_iff.mpr hy,
      by dsimp only [Function.comp_apply]; rw [map_neg, e.apply_symm_apply]⟩
end ReversibilityLinearEquiv
/-! ### 2. Manifold Generalized $(\alpha, \beta)$-Metrics and Derived Bundle Coefficients -/
section ManifoldAlphaBetaCalculus
open TauCeti TauCeti.Manifold
section ManifoldAlphaBetaDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
private lemma inner_mem_Icc_sqrt_norm_sq {x : M} {B nBar : TangentSpace I x} (hnBar : ‖nBar‖ = 1) :
    inner ℝ B nBar ∈ Set.Icc (-Real.sqrt (‖B‖ ^ 2)) (Real.sqrt (‖B‖ ^ 2)) :=
  abs_le.mp <| (abs_real_inner_le_norm B nBar).trans_eq <| by
    rw [hnBar, mul_one, Real.sqrt_sq (norm_nonneg B)]
section ExplicitMetricDefs
variable (I) (B : Π x : M, TangentSpace I x) (Φ : ℝ → ℝ → ℝ) (nBar : Π x : M, TangentSpace I x)
  (x : M) (y : TangentSpace I x)
/-- Manifold generalized `(α, β)`-metric `F_x(y) = ‖y‖_g * Φ(‖B x‖_g², ⟪B x, y⟫_g / ‖y‖_g)`. -/
noncomputable def manifoldGenAlphaBetaMetric : ℝ := fiberGenAlphaBetaNorm (B x) Φ y

theorem manifoldGenAlphaBetaMetric_def :
    manifoldGenAlphaBetaMetric I B Φ x = fiberGenAlphaBetaNorm (B x) Φ := rfl

@[grind =] theorem manifoldGenAlphaBetaMetric_apply :
    manifoldGenAlphaBetaMetric I B Φ x y = fiberGenAlphaBetaNorm (B x) Φ y := rfl

@[simp, grind =] theorem manifoldGenAlphaBetaMetric_zero :
    manifoldGenAlphaBetaMetric I B Φ x 0 = 0 := fiberGenAlphaBetaNorm_zero (B x) Φ

@[simp] theorem manifoldGenAlphaBetaMetric_const_one :
    manifoldGenAlphaBetaMetric I B (fun _ _ ↦ (1 : ℝ)) x y = ‖y‖ :=
  fiberGenAlphaBetaNorm_const_one (B x) y

/-- Dual-profile bundle coefficient `ψ(‖B x‖², ⟪B x, nBar x⟫)`. -/
noncomputable def manifoldGenAlphaBetaPsi : ℝ :=
  genAlphaBetaDualProfile Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x))

theorem manifoldGenAlphaBetaPsi_def : manifoldGenAlphaBetaPsi I B Φ nBar x =
    genAlphaBetaDualProfile Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x)) := rfl

@[simp, grind =] theorem manifoldGenAlphaBetaPsi_apply : manifoldGenAlphaBetaPsi I B Φ nBar x =
    genAlphaBetaDualProfile Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x)) := rfl

/-- Angular partial-derivative bundle coefficient `ψ_r(‖B x‖², ⟪B x, nBar x⟫)`. -/
noncomputable def manifoldGenAlphaBetaPsiR : ℝ :=
  deriv (genAlphaBetaDualProfile Φ (‖B x‖ ^ 2)) (inner ℝ (B x) (nBar x))

theorem manifoldGenAlphaBetaPsiR_def : manifoldGenAlphaBetaPsiR I B Φ nBar x =
    deriv (genAlphaBetaDualProfile Φ (‖B x‖ ^ 2)) (inner ℝ (B x) (nBar x)) := rfl

@[simp, grind =] theorem manifoldGenAlphaBetaPsiR_apply : manifoldGenAlphaBetaPsiR I B Φ nBar x =
    deriv (genAlphaBetaDualProfile Φ (‖B x‖ ^ 2)) (inner ℝ (B x) (nBar x)) := rfl

/-- Finsler unit normal field `n_F(x) = ℒ_{F_x}⁻¹(ψ(x)⁻¹ • ⟪nBar(x), ·⟫_g)`. -/
noncomputable def manifoldGenAlphaBetaUnitNormal : TangentSpace I x :=
  fiberLegendreInv (manifoldGenAlphaBetaMetric I B Φ x)
    ((manifoldGenAlphaBetaPsi I B Φ nBar x)⁻¹ • innerSL ℝ (nBar x))

theorem manifoldGenAlphaBetaUnitNormal_def : manifoldGenAlphaBetaUnitNormal I B Φ nBar x =
    fiberLegendreInv (manifoldGenAlphaBetaMetric I B Φ x)
      ((manifoldGenAlphaBetaPsi I B Φ nBar x)⁻¹ • innerSL ℝ (nBar x)) := rfl
end ExplicitMetricDefs
/-- Pointwise evaluation of `manifoldGenAlphaBetaMetric` at a nonzero tangent vector `y ≠ 0`. -/
@[grind =] theorem manifoldGenAlphaBetaMetric_of_ne_zero (B : Π x : M, TangentSpace I x)
    (Φ : ℝ → ℝ → ℝ) (x : M) {y : TangentSpace I x} (hy : y ≠ 0) :
    manifoldGenAlphaBetaMetric I B Φ x y = ‖y‖ * Φ (‖B x‖ ^ 2) (inner ℝ (B x) y / ‖y‖) :=
  fiberGenAlphaBetaNorm_of_ne_zero (B x) Φ hy

/-- Strict positivity of `manifoldGenAlphaBetaPsi` along `‖nBar x‖ = 1` when `Φ` is regular. -/
theorem manifoldGenAlphaBetaPsi_pos {B nBar : Π x : M, TangentSpace I x} {Φ : ℝ → ℝ → ℝ} {x : M}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) (hnBar : ‖nBar x‖ = 1) :
    0 < manifoldGenAlphaBetaPsi I B Φ nBar x :=
  genAlphaBetaDualProfile_pos hΦ (inner_mem_Icc_sqrt_norm_sq hnBar)
end ManifoldAlphaBetaDefs
section ManifoldAlphaBetaLambdaDefs
variable (vol : FinslerVolumeChoice) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (B : Π x : M, TangentSpace I x) (Φ : ℝ → ℝ → ℝ) (nBar : Π x : M, TangentSpace I x) (x : M)
/-- Hypersurface volume conversion coefficient `Λ(q(x), r(x)) = ρ_vol(q(x)) * ψ(q(x), r(x))`. -/
noncomputable def manifoldGenAlphaBetaLambda : ℝ :=
  genAlphaBetaLambda vol (Module.finrank ℝ E) Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x))

theorem manifoldGenAlphaBetaLambda_def : manifoldGenAlphaBetaLambda vol I B Φ nBar x =
    genAlphaBetaLambda vol (Module.finrank ℝ E) Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x)) := rfl

@[simp, grind =] theorem manifoldGenAlphaBetaLambda_apply :
    manifoldGenAlphaBetaLambda vol I B Φ nBar x =
      genAlphaBetaLambda vol (Module.finrank ℝ E) Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x)) := rfl

/-- Right-sided `q`-partial derivative bundle coefficient `Λ_q(q(x), r(x))` on `(M, I)`. -/
noncomputable def manifoldGenAlphaBetaLambdaQ : ℝ :=
  genAlphaBetaLambdaQ vol (Module.finrank ℝ E) Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x))

theorem manifoldGenAlphaBetaLambdaQ_def : manifoldGenAlphaBetaLambdaQ vol I B Φ nBar x =
    genAlphaBetaLambdaQ vol (Module.finrank ℝ E) Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x)) := rfl

@[simp, grind =] theorem manifoldGenAlphaBetaLambdaQ_apply :
    manifoldGenAlphaBetaLambdaQ vol I B Φ nBar x =
      genAlphaBetaLambdaQ vol (Module.finrank ℝ E) Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x)) := rfl

/-- Angular `r`-partial derivative bundle coefficient `Λ_r(q(x), r(x))` on `(M, I)`. -/
noncomputable def manifoldGenAlphaBetaLambdaR : ℝ :=
  genAlphaBetaLambdaR vol (Module.finrank ℝ E) Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x))

theorem manifoldGenAlphaBetaLambdaR_def : manifoldGenAlphaBetaLambdaR vol I B Φ nBar x =
    genAlphaBetaLambdaR vol (Module.finrank ℝ E) Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x)) := rfl

@[simp, grind =] theorem manifoldGenAlphaBetaLambdaR_apply :
    manifoldGenAlphaBetaLambdaR vol I B Φ nBar x =
      genAlphaBetaLambdaR vol (Module.finrank ℝ E) Φ (‖B x‖ ^ 2) (inner ℝ (B x) (nBar x)) := rfl
end ManifoldAlphaBetaLambdaDefs
section ManifoldBase
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
private instance instFiniteDimensionalTangentSpace [FiniteDimensional ℝ E] (x : M) :
    FiniteDimensional ℝ (TangentSpace I x) :=
  (tangentSpaceCastModel I x).symm.toLinearEquiv.finiteDimensional

private lemma mvfderiv_comp_hasDerivWithinAt_Ici {g : ℝ → ℝ} {g' : ℝ} {q : M → ℝ} {x : M}
    (hg : HasDerivWithinAt g g' (Set.Ici 0) (q x)) (hq : MDifferentiableAt I 𝓘(ℝ) q x)
    (hnn : ∀ y, 0 ≤ q y) : MDifferentiableAt I 𝓘(ℝ) (g ∘ q) x ∧
      ∀ v : TangentSpace I x, mvfderiv I (g ∘ q) x v = g' * mvfderiv I q x v := by
  have hcomp := hasMFDerivWithinAt_univ.mp <| HasMFDerivWithinAt.comp x
    hg.hasFDerivWithinAt.hasMFDerivWithinAt hq.hasMFDerivAt.hasMFDerivWithinAt (fun y _ ↦ hnn y)
  refine ⟨hcomp.mdifferentiableAt, fun v ↦ ?_⟩
  rw [mvfderiv_apply_eq_mfderiv_apply, DFunLike.congr_fun hcomp.mfderiv v]
  change mvfderiv I q x v * g' = g' * mvfderiv I q x v; exact mul_comm _ _
section BundleBase
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {B nBar W : Π x : M, TangentSpace I x} {Φ : ℝ → ℝ → ℝ} {f : M → ℝ} {x : M}
/-- Strict positivity of `manifoldGenAlphaBetaLambda` for `finrank ℝ E ≥ 2` and `‖nBar x‖ = 1`. -/
theorem manifoldGenAlphaBetaLambda_pos (vol : FinslerVolumeChoice) (hn : 2 ≤ Module.finrank ℝ E)
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) (hnBar : ‖nBar x‖ = 1) :
    0 < manifoldGenAlphaBetaLambda vol I B Φ nBar x :=
  genAlphaBetaLambda_pos vol hn hΦ (inner_mem_Icc_sqrt_norm_sq hnBar)

variable (I) in
/-- **Manifold Zermelo Randers Navigation Metric** solving `‖y / F_x(y) - W_x‖_g = 1`. -/
noncomputable def manifoldRandersNavMetric (W : Π x : M, TangentSpace I x) (x : M)
    (y : TangentSpace I x) : ℝ := manifoldGenAlphaBetaMetric I W randersNavProfile x y

theorem manifoldRandersNavMetric_def (W : Π x : M, TangentSpace I x) :
    manifoldRandersNavMetric I W = manifoldGenAlphaBetaMetric I W randersNavProfile := rfl

@[simp, grind =] theorem manifoldRandersNavMetric_apply (W : Π x : M, TangentSpace I x) (x : M)
    (y : TangentSpace I x) :
    manifoldRandersNavMetric I W x y = manifoldGenAlphaBetaMetric I W randersNavProfile x y := rfl

/-- Dual profile `ψ_ZR(x) = 1 + ⟪B x, nBar x⟫` of `randersNavProfile` for `‖B x‖² < 1`. -/
theorem manifoldGenAlphaBetaPsi_randersNavProfile (hB : ‖B x‖ ^ 2 < 1) (hnBar : ‖nBar x‖ = 1) :
    manifoldGenAlphaBetaPsi I B randersNavProfile nBar x = 1 + inner ℝ (B x) (nBar x) :=
  genAlphaBetaDualProfile_randersNavProfile (sq_nonneg _) hB (inner_mem_Icc_sqrt_norm_sq hnBar)

/-- Constant angular derivative `ψ_{ZR,r}(x) = 1` of `randersNavProfile` for `‖B x‖² < 1`. -/
theorem manifoldGenAlphaBetaPsiR_randersNavProfile (hB : ‖B x‖ ^ 2 < 1) (hnBar : ‖nBar x‖ = 1) :
    manifoldGenAlphaBetaPsiR I B randersNavProfile nBar x = 1 :=
  deriv_genAlphaBetaDualProfile_randersNavProfile (sq_nonneg _) hB
    (inner_mem_Icc_sqrt_norm_sq hnBar)

private lemma contMDiffAt_mgradient_norm_and_unit_of_add_one [FiniteDimensional ℝ E] {n : ℕ∞ω}
    [IsManifold I 1 M] [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiffAt I 𝓘(ℝ) (n + 1) f x) (hf_reg : mvfderiv I f x ≠ 0) :
    ContMDiffAt I I.tangent n (T% (fun y ↦ NormedSpace.normalize (mgradient I f y))) x ∧
      ContMDiffAt I 𝓘(ℝ) n (fun y ↦ ‖mgradient I f y‖) x ∧ (∀ᶠ y in 𝓝 x, mgradient I f y ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, ‖NormedSpace.normalize (mgradient I f y)‖ = 1 := by
  have hg_ne : mgradient I f x ≠ 0 := mt mgradient_eq_zero_iff.mp hf_reg
  have hgrad_sm := contMDiffAt_mgradient hf
  have hsq_sm : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ inner ℝ (mgradient I f y) (mgradient I f y)) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hgrad_sm hgrad_sm
  have hsq_ne : inner ℝ (mgradient I f x) (mgradient I f x) ≠ 0 := by
    rwa [real_inner_self_eq_norm_sq, pow_ne_zero_iff two_ne_zero, norm_ne_zero_iff]
  have hnorm_sm : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ ‖mgradient I f y‖) x := by
    simpa only [Function.comp_def, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
      ((Real.contDiffAt_sqrt hsq_ne).contMDiffAt.of_le le_top).comp x hsq_sm
  have hg_ev : ∀ᶠ y in 𝓝 x, mgradient I f y ≠ 0 :=
    (hnorm_sm.continuousAt.eventually (lt_mem_nhds (norm_pos_iff.mpr hg_ne))).mono fun _ hy ↦
      norm_pos_iff.mp hy
  exact ⟨contMDiffAt_normalize_mgradient hf hg_ne, hnorm_sm, hg_ev,
    hg_ev.mono fun _ hy ↦ NormedSpace.norm_normalize hy⟩
/-! ### 3. Fiberwise Duality, Density, Normal/Flux Comparison, and Level-Set Gradient Bridges -/
section FiberDualityAndComparison
variable [FiniteDimensional ℝ E]
/-- Fiberwise strong convexity of `manifoldGenAlphaBetaMetric` when `Φ` is regular at `‖B x‖²`. -/
theorem isFiberMinkowskiNorm_manifoldGenAlphaBetaMetric
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    IsFiberMinkowskiNorm (manifoldGenAlphaBetaMetric I B Φ x) :=
  isFiberMinkowskiNorm_fiberGenAlphaBetaNorm hΦ

/-- Dual-norm formula `F_x*(ξ) = ‖ξ‖_g * ψ(‖B x‖², ξ(B x) / ‖ξ‖_g)` for `ξ ≠ 0`. -/
theorem fiberDualNorm_manifoldGenAlphaBetaMetric (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    fiberDualNorm (manifoldGenAlphaBetaMetric I B Φ x) ξ =
      ‖ξ‖ * genAlphaBetaDualProfile Φ (‖B x‖ ^ 2) (ξ (B x) / ‖ξ‖) :=
  fiberDualNorm_fiberGenAlphaBetaNorm hΦ hξ

/-- Factorization `ρ_vol(F_x) = ρ_vol(‖B x‖²)` of `manifoldAmbientDensity` for `finrank ℝ E ≥ 2`. -/
theorem manifoldAmbientDensity_manifoldGenAlphaBetaMetric (vol : FinslerVolumeChoice)
    (hn : 2 ≤ Module.finrank ℝ E) (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ) x =
      vol.genAlphaBetaDensity (Module.finrank ℝ E) Φ (‖B x‖ ^ 2) := by
  have hnx : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by rwa [TauCeti.finrank_tangentSpace]
  rw [manifoldAmbientDensity_apply, manifoldGenAlphaBetaMetric_def,
    densityRatio_fiberGenAlphaBetaNorm vol hnx hΦ, TauCeti.finrank_tangentSpace]

/-- Strict positivity of `manifoldAmbientDensity` for `finrank ℝ E ≥ 2`. -/
theorem manifoldAmbientDensity_manifoldGenAlphaBetaMetric_pos (vol : FinslerVolumeChoice)
    (hn : 2 ≤ Module.finrank ℝ E) (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    0 < manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ) x :=
  (manifoldAmbientDensity_manifoldGenAlphaBetaMetric vol hn hΦ).symm ▸
    hΦ.genAlphaBetaDensity_pos vol hn

/-- Tangential-normal decomposition `n_F(x) = ψ(x) • nBar(x) + ψ_r(x) • B^⊤(x)`. -/
theorem manifoldGenAlphaBetaUnitNormal_eq (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hnBar : ‖nBar x‖ = 1) : manifoldGenAlphaBetaUnitNormal I B Φ nBar x =
      manifoldGenAlphaBetaPsi I B Φ nBar x • nBar x +
        manifoldGenAlphaBetaPsiR I B Φ nBar x • (B x - inner ℝ (B x) (nBar x) • nBar x) := by
  simpa only [manifoldGenAlphaBetaUnitNormal_def, manifoldGenAlphaBetaMetric_def,
    manifoldGenAlphaBetaPsi_apply, manifoldGenAlphaBetaPsiR_apply, real_inner_comm (nBar x) (B x)]
    using (fiber_genAlphaBeta_conormal_normal_comparison hΦ hnBar).2.1

/-- Density-weighted normal decomposition `ρ(x) • n_F(x) = Λ(x) • nBar(x) + Λ_r(x) • B^⊤(x)`. -/
theorem manifoldAmbientDensity_smul_manifoldGenAlphaBetaUnitNormal (vol : FinslerVolumeChoice)
    (hn : 2 ≤ Module.finrank ℝ E) (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hnBar : ‖nBar x‖ = 1) : manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ) x •
      manifoldGenAlphaBetaUnitNormal I B Φ nBar x =
    manifoldGenAlphaBetaLambda vol I B Φ nBar x • nBar x + manifoldGenAlphaBetaLambdaR vol I B Φ
      nBar x • (B x - inner ℝ (B x) (nBar x) • nBar x) := by
  rw [manifoldAmbientDensity_manifoldGenAlphaBetaMetric vol hn hΦ,
    manifoldGenAlphaBetaUnitNormal_eq hΦ hnBar, smul_add, smul_smul, smul_smul,
    manifoldGenAlphaBetaLambda_apply, manifoldGenAlphaBetaLambdaR_apply, genAlphaBetaLambda_apply,
    genAlphaBetaLambdaR_apply, manifoldGenAlphaBetaPsi_apply, manifoldGenAlphaBetaPsiR_apply]

/-- **Manifold Fiberwise Normal, Hypersurface Volume, and Flux Comparison.** -/
theorem manifold_genAlphaBeta_normal_volume_flux_comparison (vol : FinslerVolumeChoice) {m : ℕ}
    (hm : 1 ≤ m) (hdim : Module.finrank ℝ E = m + 1)
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) (Ω : TangentSpace I x [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ)
    (hnBar : ‖nBar x‖ = 1) (e : Fin m → TangentSpace I x)
    (he_orth : ∀ i, inner ℝ (nBar x) (e i) = 0) :
    let ν_F : TangentSpace I x →L[ℝ] ℝ :=
      (manifoldGenAlphaBetaPsi I B Φ nBar x)⁻¹ • innerSL ℝ (nBar x)
    fiberDualNorm (manifoldGenAlphaBetaMetric I B Φ x) ν_F = 1 ∧
      manifoldGenAlphaBetaUnitNormal I B Φ nBar x =
        manifoldGenAlphaBetaPsi I B Φ nBar x • nBar x +
          manifoldGenAlphaBetaPsiR I B Φ nBar x • (B x - inner ℝ (B x) (nBar x) • nBar x) ∧
      (manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ) x • Ω)
          (Fin.cons (manifoldGenAlphaBetaUnitNormal I B Φ nBar x) e) =
        manifoldGenAlphaBetaLambda vol I B Φ nBar x * Ω (Fin.cons (nBar x) e) ∧
      ∀ X : TangentSpace I x, ν_F X * manifoldGenAlphaBetaLambda vol I B Φ nBar x =
        manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ) x * inner ℝ (nBar x) X := by
  intro ν_F
  have hdim_x : Module.finrank ℝ (TangentSpace I x) = m + 1 := by
    rwa [TauCeti.finrank_tangentSpace]
  have hf := fiber_genAlphaBeta_normal_volume_flux_comparison vol hm hdim_x hΦ Ω hnBar e he_orth
  have hν : ν_F = (genAlphaBetaDualProfile Φ (‖B x‖ ^ 2)
      (inner ℝ (nBar x) (B x)))⁻¹ • innerSL ℝ (nBar x) := by
    simp only [ν_F, manifoldGenAlphaBetaPsi_apply, real_inner_comm (nBar x) (B x)]
  refine ⟨by rw [manifoldGenAlphaBetaMetric_def, hν]; exact hf.1,
    manifoldGenAlphaBetaUnitNormal_eq hΦ hnBar, ?_, fun X ↦ ?_⟩
  · rw [manifoldAmbientDensity_apply, manifoldGenAlphaBetaUnitNormal_def,
      manifoldGenAlphaBetaMetric_def, manifoldGenAlphaBetaPsi_apply,
      manifoldGenAlphaBetaLambda_apply, hdim, real_inner_comm (nBar x) (B x)]; exact hf.2.2.2.1
  · rw [hν, manifoldGenAlphaBetaLambda_apply, hdim, real_inner_comm (nBar x) (B x),
      manifoldAmbientDensity_apply, manifoldGenAlphaBetaMetric_def]; exact hf.2.2.2.2 X

/-- Fiberwise strong convexity of `manifoldRandersNavMetric` for `‖W x‖² < 1`. -/
theorem isFiberMinkowskiNorm_manifoldRandersNavMetric (hW : ‖W x‖ ^ 2 < 1) :
    IsFiberMinkowskiNorm (manifoldRandersNavMetric I W x) :=
  isFiberMinkowskiNorm_manifoldGenAlphaBetaMetric
    (isSmoothGenAlphaBetaProfile_randersNavProfile (sq_nonneg _) hW).toIsRegularGenAlphaBetaProfile

/-- Exact Randers dual norm `F_x*(ξ) = ‖ξ‖_g + ξ(W x)` for `‖W x‖² < 1`. -/
theorem fiberDualNorm_manifoldRandersNavMetric (hW : ‖W x‖ ^ 2 < 1)
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    fiberDualNorm (manifoldRandersNavMetric I W x) ξ = ‖ξ‖ + ξ (W x) :=
  fiberDualNorm_randersNavProfile hW ξ

/-- Unit Busemann--Hausdorff density `ρ_BH(F_x) = 1` of `manifoldRandersNavMetric`. -/
theorem manifoldAmbientDensity_manifoldRandersNavMetric (hn : 1 ≤ Module.finrank ℝ E)
    (hW : ‖W x‖ ^ 2 < 1) :
    manifoldAmbientDensity .busemannHausdorff (manifoldRandersNavMetric I W) x = 1 := by
  have hnx : 1 ≤ Module.finrank ℝ (TangentSpace I x) := by rwa [TauCeti.finrank_tangentSpace]
  rw [manifoldAmbientDensity_apply, FinslerVolumeChoice.densityRatio_busemannHausdorff,
    manifoldRandersNavMetric_def, manifoldGenAlphaBetaMetric_def]
  exact fiberBusemannHausdorffRatio_randersNavProfile hnx hW

/-- Zermelo wind superposition `n_F(x) = nBar(x) + W(x)` for `randersNavProfile`. -/
theorem manifoldGenAlphaBetaUnitNormal_randersNavProfile (hW : ‖W x‖ ^ 2 < 1)
    (hnBar : ‖nBar x‖ = 1) :
    manifoldGenAlphaBetaUnitNormal I W randersNavProfile nBar x = nBar x + W x := by
  rw [manifoldGenAlphaBetaUnitNormal_def, manifoldGenAlphaBetaMetric_def,
    manifoldGenAlphaBetaPsi_randersNavProfile hW hnBar, real_inner_comm (nBar x) (W x)]
  exact fiberLegendreInv_randersNavProfile hW hnBar
section LevelSetGradientBridge
variable [IsManifold I 1 M]
private lemma pos_and_unit_of_mvfderiv_ne_zero (hreg : mvfderiv I f x ≠ 0)
    (hnBar : nBar x = ‖mgradient I f x‖⁻¹ • mgradient I f x) :
    0 < ‖mgradient I f x‖ ∧ ‖nBar x‖ = 1 := by
  have hg_pos : 0 < ‖mgradient I f x‖ := norm_pos_iff.mpr (mt mgradient_eq_zero_iff.mp hreg)
  exact ⟨hg_pos, by rw [hnBar, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le),
    inv_mul_cancel₀ hg_pos.ne']⟩

/-- At noncritical `mvfderiv I f x ≠ 0`, `F_x*(df_x) = ‖grad f(x)‖_g * ψ(x)` along unit `grad f`. -/
theorem fiberDualNorm_mvfderiv_manifoldGenAlphaBetaMetric
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) (hreg : mvfderiv I f x ≠ 0)
    (hnBar : nBar x = ‖mgradient I f x‖⁻¹ • mgradient I f x) :
    fiberDualNorm (manifoldGenAlphaBetaMetric I B Φ x) (mvfderiv I f x) =
      ‖mgradient I f x‖ * manifoldGenAlphaBetaPsi I B Φ nBar x := by
  have hnorm_eq : ‖mvfderiv I f x‖ = ‖mgradient I f x‖ := by
    rw [mgradient_def, LinearIsometryEquiv.norm_map]
  have hr_eq : mvfderiv I f x (B x) / ‖mvfderiv I f x‖ = inner ℝ (B x) (nBar x) := by
    rw [hnorm_eq, hnBar, real_inner_smul_right, inner_mgradient_right, div_eq_inv_mul]
  rw [fiberDualNorm_manifoldGenAlphaBetaMetric hΦ hreg, hr_eq, hnorm_eq,
    manifoldGenAlphaBetaPsi_apply]

/-- At any noncritical point `mvfderiv I f x ≠ 0`, `∇_F f(x) = (‖grad f(x)‖_g * ψ(x)) • n_F(x)`. -/
theorem manifoldFinslerGrad_manifoldGenAlphaBetaMetric
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) (hreg : mvfderiv I f x ≠ 0)
    (hnBar : nBar x = ‖mgradient I f x‖⁻¹ • mgradient I f x) :
    manifoldFinslerGrad I (manifoldGenAlphaBetaMetric I B Φ) f x =
      (‖mgradient I f x‖ * manifoldGenAlphaBetaPsi I B Φ nBar x) •
        manifoldGenAlphaBetaUnitNormal I B Φ nBar x := by
  obtain ⟨hg_pos, hnBar_unit⟩ := pos_and_unit_of_mvfderiv_ne_zero hreg hnBar
  have hψ_pos := manifoldGenAlphaBetaPsi_pos hΦ hnBar_unit
  have hcov : mvfderiv I f x = (‖mgradient I f x‖ * manifoldGenAlphaBetaPsi I B Φ nBar x) •
      ((manifoldGenAlphaBetaPsi I B Φ nBar x)⁻¹ • innerSL ℝ (nBar x)) := by
    ext v; simp only [smul_apply, innerSL_apply_apply ℝ, hnBar, real_inner_smul_left,
      inner_mgradient, smul_eq_mul]; field_simp [hg_pos.ne', hψ_pos.ne']
  rw [manifoldFinslerGrad_def, hcov, (isFiberMinkowskiNorm_manifoldGenAlphaBetaMetric
    hΦ).fiberLegendreInv_pos_smul (mul_pos hg_pos hψ_pos), manifoldGenAlphaBetaUnitNormal_def]

/-- Agreement of `manifoldFinslerUnitNormal` and `manifoldGenAlphaBetaUnitNormal` for `df_x ≠ 0`. -/
theorem manifoldFinslerUnitNormal_manifoldGenAlphaBetaMetric
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) (hreg : mvfderiv I f x ≠ 0)
    (hnBar : nBar x = ‖mgradient I f x‖⁻¹ • mgradient I f x) :
    manifoldFinslerUnitNormal I (manifoldGenAlphaBetaMetric I B Φ) f x =
      manifoldGenAlphaBetaUnitNormal I B Φ nBar x := by
  obtain ⟨hg_pos, hnBar_unit⟩ := pos_and_unit_of_mvfderiv_ne_zero hreg hnBar
  have hψ_pos := manifoldGenAlphaBetaPsi_pos hΦ hnBar_unit
  rw [manifoldFinslerUnitNormal_def, fiberDualNorm_mvfderiv_manifoldGenAlphaBetaMetric hΦ hreg
    hnBar, manifoldFinslerGrad_manifoldGenAlphaBetaMetric hΦ hreg hnBar, smul_smul,
    inv_mul_cancel₀ (mul_pos hg_pos hψ_pos).ne', one_smul]

/-- Level-set Finsler unit normal `n_F(x) = ‖grad f(x)‖⁻¹ • grad f(x) + W(x)` for navigation. -/
theorem manifoldFinslerUnitNormal_manifoldRandersNavMetric (hreg : mvfderiv I f x ≠ 0)
    (hW : ‖W x‖ ^ 2 < 1) : manifoldFinslerUnitNormal I (manifoldRandersNavMetric I W) f x =
      ‖mgradient I f x‖⁻¹ • mgradient I f x + W x := by
  let uBar : Π y : M, TangentSpace I y := fun y ↦ ‖mgradient I f y‖⁻¹ • mgradient I f y
  have hprof := (isSmoothGenAlphaBetaProfile_randersNavProfile
    (sq_nonneg _) hW).toIsRegularGenAlphaBetaProfile
  rw [manifoldRandersNavMetric_def, manifoldFinslerUnitNormal_manifoldGenAlphaBetaMetric hprof hreg
    (nBar := uBar) rfl, manifoldGenAlphaBetaUnitNormal_randersNavProfile hW
    (pos_and_unit_of_mvfderiv_ne_zero hreg (nBar := uBar) rfl).2]
end LevelSetGradientBridge
end FiberDualityAndComparison
/-! ### 4. Smoothness and Differentiability Across `{B x = 0}` and the `Λ` Chain Rule -/
section CoefficientRegularityMDiff
variable [IsManifold I 1 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
private lemma mdiffAt_norm_sq_section (hB : MDiffAt (T% B) x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ‖B y‖ ^ 2) x := by
  have h : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ inner ℝ (B y) (B y)) x :=
    mdifferentiableAt_inner hB hB
  simpa only [real_inner_self_eq_norm_sq] using h

private lemma mdiffAt_comp_Ici_prod_univ {G : ℝ × ℝ → ℝ}
    (hG : ContDiffWithinAt ℝ ∞ G (Set.Ici 0 ×ˢ Set.univ) (‖B x‖ ^ 2, inner ℝ (B x) (nBar x)))
    (hB : MDiffAt (T% B) x) (hnBar : MDiffAt (T% nBar) x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ G (‖B y‖ ^ 2, inner ℝ (B y) (nBar y))) x := by
  have hpair := ((mdiffAt_norm_sq_section hB).prodMk_space
    (mdifferentiableAt_inner hB hnBar)).mdifferentiableWithinAt (s := Set.univ)
  have hGd := (hG.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableWithinAt one_ne_zero
  have hmaps : Set.univ ⊆ (fun y ↦ (‖B y‖ ^ 2, inner ℝ (B y) (nBar y))) ⁻¹'
      (Set.Ici 0 ×ˢ Set.univ) := fun y _ ↦ ⟨sq_nonneg _, Set.mem_univ _⟩
  exact mdifferentiableWithinAt_univ.mp (hGd.mdifferentiableWithinAt.comp x hpair hmaps)

/-- Differentiability of `manifoldAmbientDensity` across `{B x = 0}` for `finrank ℝ E ≥ 2`. -/
theorem mdiffAt_manifoldAmbientDensity_manifoldGenAlphaBetaMetric [FiniteDimensional ℝ E]
    (vol : FinslerVolumeChoice) (hn : 2 ≤ Module.finrank ℝ E) (hB : MDiffAt (T% B) x)
    (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hreg : ∀ᶠ y in 𝓝 x, IsRegularGenAlphaBetaProfile Φ (‖B y‖ ^ 2)) :
    MDiffAt (manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ)) x :=
  (mvfderiv_comp_hasDerivWithinAt_Ici (q := fun y ↦ ‖B y‖ ^ 2)
    (hΦ.hasDerivWithinAt_genAlphaBetaDensity vol (Module.finrank ℝ E))
    (mdiffAt_norm_sq_section hB) (fun y ↦ sq_nonneg (‖B y‖))).1.congr_of_eventuallyEq
    (hreg.mono fun _ hy ↦ manifoldAmbientDensity_manifoldGenAlphaBetaMetric vol hn hy)

/-- Differentiability of `manifoldGenAlphaBetaPsi` across `{B x = 0}`. -/
theorem mdiffAt_manifoldGenAlphaBetaPsi (hB : MDiffAt (T% B) x) (hnBar : MDiffAt (T% nBar) x)
    (hunit : ‖nBar x‖ = 1) (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    MDiffAt (manifoldGenAlphaBetaPsi I B Φ nBar) x :=
  mdiffAt_comp_Ici_prod_univ (hΦ.contDiffAt_uncurry_genAlphaBetaDualProfile
    (inner_mem_Icc_sqrt_norm_sq hunit)).contDiffWithinAt hB hnBar

/-- Differentiability of `manifoldGenAlphaBetaPsiR` across `{B x = 0}`. -/
theorem mdiffAt_manifoldGenAlphaBetaPsiR (hB : MDiffAt (T% B) x) (hnBar : MDiffAt (T% nBar) x)
    (hunit : ‖nBar x‖ = 1) (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    MDiffAt (manifoldGenAlphaBetaPsiR I B Φ nBar) x :=
  mdiffAt_comp_Ici_prod_univ (hΦ.contDiffAt_deriv_snd_genAlphaBetaDualProfile
    (inner_mem_Icc_sqrt_norm_sq hunit)).contDiffWithinAt hB hnBar

/-- Differentiability of `manifoldGenAlphaBetaLambda` across `{B x = 0}`. -/
theorem mdiffAt_manifoldGenAlphaBetaLambda (vol : FinslerVolumeChoice) (hB : MDiffAt (T% B) x)
    (hnBar : MDiffAt (T% nBar) x) (hunit : ‖nBar x‖ = 1)
    (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    MDiffAt (manifoldGenAlphaBetaLambda vol I B Φ nBar) x :=
  mdiffAt_comp_Ici_prod_univ (contDiffWithinAt_uncurry_genAlphaBetaLambda vol (Module.finrank ℝ E)
    hΦ (inner_mem_Icc_sqrt_norm_sq hunit)) hB hnBar

/-- Differentiability of `manifoldGenAlphaBetaLambdaQ` across `{B x = 0}`. -/
theorem mdiffAt_manifoldGenAlphaBetaLambdaQ (vol : FinslerVolumeChoice) (hB : MDiffAt (T% B) x)
    (hnBar : MDiffAt (T% nBar) x) (hunit : ‖nBar x‖ = 1)
    (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    MDiffAt (manifoldGenAlphaBetaLambdaQ vol I B Φ nBar) x :=
  mdiffAt_comp_Ici_prod_univ (contDiffWithinAt_uncurry_genAlphaBetaLambdaQ vol (Module.finrank ℝ E)
    hΦ (inner_mem_Icc_sqrt_norm_sq hunit)) hB hnBar

/-- Differentiability of `manifoldGenAlphaBetaLambdaR` across `{B x = 0}`. -/
theorem mdiffAt_manifoldGenAlphaBetaLambdaR (vol : FinslerVolumeChoice) (hB : MDiffAt (T% B) x)
    (hnBar : MDiffAt (T% nBar) x) (hunit : ‖nBar x‖ = 1)
    (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    MDiffAt (manifoldGenAlphaBetaLambdaR vol I B Φ nBar) x :=
  mdiffAt_comp_Ici_prod_univ (contDiffWithinAt_uncurry_genAlphaBetaLambdaR vol (Module.finrank ℝ E)
    hΦ (inner_mem_Icc_sqrt_norm_sq hunit)) hB hnBar

/-- **Manifold Chain Rule for `manifoldGenAlphaBetaLambda` Across `{B x = 0}`.** -/
theorem mvfderiv_manifoldGenAlphaBetaLambda (vol : FinslerVolumeChoice) (hB : MDiffAt (T% B) x)
    (hnBar : MDiffAt (T% nBar) x) (hunit : ‖nBar x‖ = 1)
    (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) (v : TangentSpace I x) :
    mvfderiv I (manifoldGenAlphaBetaLambda vol I B Φ nBar) x v =
      manifoldGenAlphaBetaLambdaQ vol I B Φ nBar x * mvfderiv I (fun y ↦ ‖B y‖ ^ 2) x v +
        manifoldGenAlphaBetaLambdaR vol I B Φ nBar x *
          mvfderiv I (fun y ↦ inner ℝ (B y) (nBar y)) x v := by
  set n := Module.finrank ℝ E; set qf : M → ℝ := fun y ↦ ‖B y‖ ^ 2
  set rf : M → ℝ := fun y ↦ inner ℝ (B y) (nBar y)
  obtain ⟨hρ_md, hρ_mv⟩ := mvfderiv_comp_hasDerivWithinAt_Ici (q := qf)
    (hΦ.hasDerivWithinAt_genAlphaBetaDensity vol n) (mdiffAt_norm_sq_section hB)
    (fun y ↦ sq_nonneg (‖B y‖))
  let Ψ : ℝ × ℝ → ℝ := Function.uncurry (genAlphaBetaDualProfile Φ)
  have hΨ_diff : DifferentiableAt ℝ Ψ (qf x, rf x) :=
    ((hΦ.contDiffAt_uncurry_genAlphaBetaDualProfile
      (inner_mem_Icc_sqrt_norm_sq hunit)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt
      one_ne_zero
  have hΨ_q : fderiv ℝ Ψ (qf x, rf x) (1, 0) =
      deriv (fun q' ↦ genAlphaBetaDualProfile Φ q' (rf x)) (qf x) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, id_eq, Ψ, Function.uncurry_apply_pair] using
      (hΨ_diff.hasFDerivAt.comp (qf x)
        ((hasFDerivAt_id (qf x)).prodMk (hasFDerivAt_const (rf x) (qf x)))).hasDerivAt.deriv.symm
  have hΨ_r : fderiv ℝ Ψ (qf x, rf x) (0, 1) = deriv (genAlphaBetaDualProfile Φ (qf x)) (rf x) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, id_eq, Ψ, Function.uncurry_apply_pair] using
      (hΨ_diff.hasFDerivAt.comp (rf x)
        ((hasFDerivAt_const (qf x) (rf x)).prodMk (hasFDerivAt_id (rf x)))).hasDerivAt.deriv.symm
  have hpair_md := (mdiffAt_norm_sq_section hB).prodMk_space (mdifferentiableAt_inner hB hnBar)
  have hpair_mv : mvfderiv I (fun y ↦ (qf y, rf y)) x v = (mvfderiv I qf x v, mvfderiv I rf x v) :=
    Prod.ext (ContinuousLinearMap.mvfderiv_comp_apply (ContinuousLinearMap.fst ℝ ℝ ℝ)
      hpair_md v).symm
      (ContinuousLinearMap.mvfderiv_comp_apply (ContinuousLinearMap.snd ℝ ℝ ℝ) hpair_md v).symm
  have hψ_mv : mvfderiv I (manifoldGenAlphaBetaPsi I B Φ nBar) x v =
      deriv (fun q' ↦ genAlphaBetaDualProfile Φ q' (rf x)) (qf x) * mvfderiv I qf x v +
        deriv (genAlphaBetaDualProfile Φ (qf x)) (rf x) * mvfderiv I rf x v := by
    change mvfderiv I (Ψ ∘ fun y ↦ (qf y, rf y)) x v = _
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt (g := fun y ↦ (qf y, rf y)) hΨ_diff
        hpair_md v, hpair_mv, show (mvfderiv I qf x v, mvfderiv I rf x v) =
        mvfderiv I qf x v • ((1 : ℝ), (0 : ℝ)) + mvfderiv I rf x v • ((0 : ℝ), (1 : ℝ)) by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            smul_eq_mul, mul_one, mul_zero, add_zero, zero_add],
      map_add, map_smul, map_smul, hΨ_q, hΨ_r, smul_eq_mul, smul_eq_mul]; ring
  have hΛ_eq : manifoldGenAlphaBetaLambda vol I B Φ nBar =
      (vol.genAlphaBetaDensity n Φ ∘ qf) * manifoldGenAlphaBetaPsi I B Φ nBar := funext fun _ ↦ rfl
  rw [hΛ_eq, mvfderiv_mul hρ_md (mdiffAt_manifoldGenAlphaBetaPsi hB hnBar hunit hΦ), add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hρ_mv v, hψ_mv,
    manifoldGenAlphaBetaLambdaQ_apply, manifoldGenAlphaBetaLambdaR_apply,
    genAlphaBetaLambdaQ_apply, genAlphaBetaLambdaR_apply]
  dsimp only [Function.comp_apply, manifoldGenAlphaBetaPsi_apply, qf, rf, n]; ring

/-- Differentiability of `T% (manifoldGenAlphaBetaUnitNormal I B Φ nBar)` across `{B x = 0}`. -/
theorem mdiffAt_manifoldGenAlphaBetaUnitNormal [FiniteDimensional ℝ E] (hB : MDiffAt (T% B) x)
    (hnBar : MDiffAt (T% nBar) x) (hunit : ∀ᶠ y in 𝓝 x, ‖nBar y‖ = 1)
    (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hreg : ∀ᶠ y in 𝓝 x, IsRegularGenAlphaBetaProfile Φ (‖B y‖ ^ 2)) :
    MDiffAt (T% (manifoldGenAlphaBetaUnitNormal I B Φ nBar)) x := by
  have hψ := mdiffAt_manifoldGenAlphaBetaPsi hB hnBar hunit.self_of_nhds hΦ
  have hψr := mdiffAt_manifoldGenAlphaBetaPsiR hB hnBar hunit.self_of_nhds hΦ
  have htan := mdifferentiableAt_sub_section hB
    ((mdifferentiableAt_inner hB hnBar).smul_section hnBar)
  refine (mdifferentiableAt_add_section (hψ.smul_section hnBar)
    (hψr.smul_section htan)).congr_of_eventuallyEq ?_
  filter_upwards [hreg, hunit] with y hy_reg hy_unit
  exact congrArg (TotalSpace.mk' E y) (manifoldGenAlphaBetaUnitNormal_eq hy_reg hy_unit)
end CoefficientRegularityMDiff
section CoefficientRegularityContMDiff
variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
private lemma contMDiffAt_norm_sq_section (hB : ContMDiffAt I I.tangent ∞ (T% B) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ‖B y‖ ^ 2) x := by
  have h : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (B y) (B y)) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hB hB
  simpa only [real_inner_self_eq_norm_sq] using h

private lemma contMDiffAt_comp_Ici_prod_univ {G : ℝ × ℝ → ℝ}
    (hG : ContDiffWithinAt ℝ ∞ G (Set.Ici 0 ×ˢ Set.univ) (‖B x‖ ^ 2, inner ℝ (B x) (nBar x)))
    (hB : ContMDiffAt I I.tangent ∞ (T% B) x) (hnBar : ContMDiffAt I I.tangent ∞ (T% nBar) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ G (‖B y‖ ^ 2, inner ℝ (B y) (nBar y))) x := by
  have hpair := ((contMDiffAt_norm_sq_section hB).prodMk_space
    (ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hB hnBar)).contMDiffWithinAt (s := Set.univ)
  have hmaps : Set.MapsTo (fun y ↦ (‖B y‖ ^ 2, inner ℝ (B y) (nBar y))) Set.univ
      (Set.Ici 0 ×ˢ Set.univ) := fun y _ ↦ ⟨sq_nonneg _, Set.mem_univ _⟩
  exact contMDiffWithinAt_univ.mp (hG.contMDiffWithinAt.comp x hpair hmaps)

/-- Smoothness (`C^∞`) of `manifoldAmbientDensity` across `{B x = 0}` for `finrank ℝ E ≥ 2`. -/
theorem contMDiffAt_manifoldAmbientDensity_manifoldGenAlphaBetaMetric [FiniteDimensional ℝ E]
    (vol : FinslerVolumeChoice) (hn : 2 ≤ Module.finrank ℝ E)
    (hB : ContMDiffAt I I.tangent ∞ (T% B) x) (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hreg : ∀ᶠ y in 𝓝 x, IsRegularGenAlphaBetaProfile Φ (‖B y‖ ^ 2)) :
    ContMDiffAt I 𝓘(ℝ) ∞ (manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ)) x := by
  have hq := (contMDiffAt_norm_sq_section hB).contMDiffWithinAt (s := Set.univ)
  have hcomp : ContMDiffAt I 𝓘(ℝ) ∞
      ((vol.genAlphaBetaDensity (Module.finrank ℝ E) Φ) ∘ fun y ↦ ‖B y‖ ^ 2) x :=
    contMDiffWithinAt_univ.mp ((hΦ.contDiffWithinAt_genAlphaBetaDensity vol
      (Module.finrank ℝ E)).contMDiffWithinAt.comp x hq (fun y _ ↦ sq_nonneg (‖B y‖)))
  exact hcomp.congr_of_eventuallyEq
    (hreg.mono fun _ hy ↦ manifoldAmbientDensity_manifoldGenAlphaBetaMetric vol hn hy)

/-- Smoothness (`C^∞`) of `manifoldGenAlphaBetaPsi` across `{B x = 0}`. -/
theorem contMDiffAt_manifoldGenAlphaBetaPsi (hB : ContMDiffAt I I.tangent ∞ (T% B) x)
    (hnBar : ContMDiffAt I I.tangent ∞ (T% nBar) x) (hunit : ‖nBar x‖ = 1)
    (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    ContMDiffAt I 𝓘(ℝ) ∞ (manifoldGenAlphaBetaPsi I B Φ nBar) x :=
  contMDiffAt_comp_Ici_prod_univ (hΦ.contDiffAt_uncurry_genAlphaBetaDualProfile
    (inner_mem_Icc_sqrt_norm_sq hunit)).contDiffWithinAt hB hnBar

/-- Smoothness (`C^∞`) of `manifoldGenAlphaBetaPsiR` across `{B x = 0}`. -/
theorem contMDiffAt_manifoldGenAlphaBetaPsiR (hB : ContMDiffAt I I.tangent ∞ (T% B) x)
    (hnBar : ContMDiffAt I I.tangent ∞ (T% nBar) x) (hunit : ‖nBar x‖ = 1)
    (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    ContMDiffAt I 𝓘(ℝ) ∞ (manifoldGenAlphaBetaPsiR I B Φ nBar) x :=
  contMDiffAt_comp_Ici_prod_univ (hΦ.contDiffAt_deriv_snd_genAlphaBetaDualProfile
    (inner_mem_Icc_sqrt_norm_sq hunit)).contDiffWithinAt hB hnBar

/-- Smoothness (`C^∞`) of `manifoldGenAlphaBetaLambda` across `{B x = 0}`. -/
theorem contMDiffAt_manifoldGenAlphaBetaLambda (vol : FinslerVolumeChoice)
    (hB : ContMDiffAt I I.tangent ∞ (T% B) x) (hnBar : ContMDiffAt I I.tangent ∞ (T% nBar) x)
    (hunit : ‖nBar x‖ = 1) (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    ContMDiffAt I 𝓘(ℝ) ∞ (manifoldGenAlphaBetaLambda vol I B Φ nBar) x :=
  contMDiffAt_comp_Ici_prod_univ (contDiffWithinAt_uncurry_genAlphaBetaLambda vol
    (Module.finrank ℝ E) hΦ (inner_mem_Icc_sqrt_norm_sq hunit)) hB hnBar

/-- Smoothness (`C^∞`) of `manifoldGenAlphaBetaLambdaQ` across `{B x = 0}`. -/
theorem contMDiffAt_manifoldGenAlphaBetaLambdaQ (vol : FinslerVolumeChoice)
    (hB : ContMDiffAt I I.tangent ∞ (T% B) x) (hnBar : ContMDiffAt I I.tangent ∞ (T% nBar) x)
    (hunit : ‖nBar x‖ = 1) (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    ContMDiffAt I 𝓘(ℝ) ∞ (manifoldGenAlphaBetaLambdaQ vol I B Φ nBar) x :=
  contMDiffAt_comp_Ici_prod_univ (contDiffWithinAt_uncurry_genAlphaBetaLambdaQ vol
    (Module.finrank ℝ E) hΦ (inner_mem_Icc_sqrt_norm_sq hunit)) hB hnBar

/-- Smoothness (`C^∞`) of `manifoldGenAlphaBetaLambdaR` across `{B x = 0}`. -/
theorem contMDiffAt_manifoldGenAlphaBetaLambdaR (vol : FinslerVolumeChoice)
    (hB : ContMDiffAt I I.tangent ∞ (T% B) x) (hnBar : ContMDiffAt I I.tangent ∞ (T% nBar) x)
    (hunit : ‖nBar x‖ = 1) (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) :
    ContMDiffAt I 𝓘(ℝ) ∞ (manifoldGenAlphaBetaLambdaR vol I B Φ nBar) x :=
  contMDiffAt_comp_Ici_prod_univ (contDiffWithinAt_uncurry_genAlphaBetaLambdaR vol
    (Module.finrank ℝ E) hΦ (inner_mem_Icc_sqrt_norm_sq hunit)) hB hnBar

/-- Smoothness (`C^∞`) of `T% (manifoldGenAlphaBetaUnitNormal I B Φ nBar)` across `{B x = 0}`. -/
theorem contMDiffAt_manifoldGenAlphaBetaUnitNormal [FiniteDimensional ℝ E]
    (hB : ContMDiffAt I I.tangent ∞ (T% B) x) (hnBar : ContMDiffAt I I.tangent ∞ (T% nBar) x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖nBar y‖ = 1) (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hreg : ∀ᶠ y in 𝓝 x, IsRegularGenAlphaBetaProfile Φ (‖B y‖ ^ 2)) :
    ContMDiffAt I I.tangent ∞ (T% (manifoldGenAlphaBetaUnitNormal I B Φ nBar)) x := by
  have hψ := contMDiffAt_manifoldGenAlphaBetaPsi hB hnBar hunit.self_of_nhds hΦ
  have hψr := contMDiffAt_manifoldGenAlphaBetaPsiR hB hnBar hunit.self_of_nhds hΦ
  have hin : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (B y) (nBar y)) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hB hnBar
  refine ((hψ.smul_section hnBar).add_section
    (hψr.smul_section (hB.sub_section (hin.smul_section hnBar)))).congr_of_eventuallyEq ?_
  filter_upwards [hreg, hunit] with y hy_reg hy_unit
  exact congrArg (TotalSpace.mk' E y) (manifoldGenAlphaBetaUnitNormal_eq hy_reg hy_unit)

/-- Smoothness (`C^∞`) of `manifoldFinslerUnitNormal` across `{B x = 0}` where `df_x ≠ 0`. -/
theorem contMDiffAt_manifoldFinslerUnitNormal_manifoldGenAlphaBetaMetric [FiniteDimensional ℝ E]
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x) (hf_reg : mvfderiv I f x ≠ 0)
    (hB : ContMDiffAt I I.tangent ∞ (T% B) x) (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hreg : ∀ᶠ y in 𝓝 x, IsRegularGenAlphaBetaProfile Φ (‖B y‖ ^ 2)) : ContMDiffAt I I.tangent ∞
      (T% (manifoldFinslerUnitNormal I (manifoldGenAlphaBetaMetric I B Φ) f)) x := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  obtain ⟨hnBar_sm, _, hg_ev, hunit⟩ :=
    contMDiffAt_mgradient_norm_and_unit_of_add_one (n := ∞) (by simpa using hf) hf_reg
  refine (contMDiffAt_manifoldGenAlphaBetaUnitNormal hB hnBar_sm hunit hΦ
    hreg).congr_of_eventuallyEq (by filter_upwards [hreg, hg_ev] with y hy_reg hy_g
                                    exact congrArg (TotalSpace.mk' E y)
                                      (manifoldFinslerUnitNormal_manifoldGenAlphaBetaMetric hy_reg
                                        (mt mgradient_eq_zero_iff.mpr hy_g) rfl))

/-- Smoothness (`C^∞`) of `manifoldFinslerGrad` across `{B x = 0}` where `mvfderiv I f x ≠ 0`. -/
theorem contMDiffAt_manifoldFinslerGrad_manifoldGenAlphaBetaMetric [FiniteDimensional ℝ E]
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x) (hf_reg : mvfderiv I f x ≠ 0)
    (hB : ContMDiffAt I I.tangent ∞ (T% B) x) (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hreg : ∀ᶠ y in 𝓝 x, IsRegularGenAlphaBetaProfile Φ (‖B y‖ ^ 2)) : ContMDiffAt I I.tangent ∞
      (T% (manifoldFinslerGrad I (manifoldGenAlphaBetaMetric I B Φ) f)) x := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  obtain ⟨hnBar_sm, hnorm_sm, hg_ev, hunit⟩ :=
    contMDiffAt_mgradient_norm_and_unit_of_add_one (n := ∞) (by simpa using hf) hf_reg
  refine ((hnorm_sm.mul (contMDiffAt_manifoldGenAlphaBetaPsi hB hnBar_sm hunit.self_of_nhds
    hΦ)).smul_section (contMDiffAt_manifoldGenAlphaBetaUnitNormal hB hnBar_sm hunit hΦ
    hreg)).congr_of_eventuallyEq ?_
  filter_upwards [hreg, hg_ev] with y hy_reg hy_g
  exact congrArg (TotalSpace.mk' E y) (manifoldFinslerGrad_manifoldGenAlphaBetaMetric
    hy_reg (mt mgradient_eq_zero_iff.mpr hy_g) rfl)
end CoefficientRegularityContMDiff
/-! ### 5. Unconditional Manifold Mean-Curvature Comparison, Transnormal--CMC, and Navigation -/
section SecondOrderManifold
variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
/-- Differentiability (`MDiffAt`) of `T% (manifoldFinslerUnitNormal ...)` across `{B x = 0}`. -/
theorem mdiffAt_manifoldFinslerUnitNormal_manifoldGenAlphaBetaMetric
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hf_reg : mvfderiv I f x ≠ 0) (hB : MDiffAt (T% B) x)
    (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hreg : ∀ᶠ y in 𝓝 x, IsRegularGenAlphaBetaProfile Φ (‖B y‖ ^ 2)) :
    MDiffAt (T% (manifoldFinslerUnitNormal I (manifoldGenAlphaBetaMetric I B Φ) f)) x := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  obtain ⟨hnBar_sm, _, hg_ev, hunit⟩ := contMDiffAt_mgradient_norm_and_unit_of_add_one (n := 1)
    (by simpa only [one_add_one_eq_two] using hf) hf_reg
  refine (mdiffAt_manifoldGenAlphaBetaUnitNormal hB (hnBar_sm.mdifferentiableAt one_ne_zero) hunit
    hΦ hreg).congr_of_eventuallyEq ?_
  filter_upwards [hreg, hg_ev] with y hy_reg hy_g
  exact congrArg (TotalSpace.mk' E y) (manifoldFinslerUnitNormal_manifoldGenAlphaBetaMetric
    hy_reg (mt mgradient_eq_zero_iff.mpr hy_g) rfl)

/-- Differentiability (`MDiffAt`) of `T% (manifoldFinslerGrad ...)` across `{B x = 0}`. -/
theorem mdiffAt_manifoldFinslerGrad_manifoldGenAlphaBetaMetric
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hf_reg : mvfderiv I f x ≠ 0) (hB : MDiffAt (T% B) x)
    (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hreg : ∀ᶠ y in 𝓝 x, IsRegularGenAlphaBetaProfile Φ (‖B y‖ ^ 2)) :
    MDiffAt (T% (manifoldFinslerGrad I (manifoldGenAlphaBetaMetric I B Φ) f)) x := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  obtain ⟨hnBar_sm, hnorm_sm, hg_ev, hunit⟩ := contMDiffAt_mgradient_norm_and_unit_of_add_one
    (n := 1) (by simpa only [one_add_one_eq_two] using hf) hf_reg
  have hnBar_md := hnBar_sm.mdifferentiableAt one_ne_zero
  refine (((hnorm_sm.mdifferentiableAt one_ne_zero).mul
    (mdiffAt_manifoldGenAlphaBetaPsi hB hnBar_md hunit.self_of_nhds hΦ)).smul_section
    (mdiffAt_manifoldGenAlphaBetaUnitNormal hB hnBar_md hunit hΦ hreg)).congr_of_eventuallyEq ?_
  filter_upwards [hreg, hg_ev] with y hy_reg hy_g
  exact congrArg (TotalSpace.mk' E y) (manifoldFinslerGrad_manifoldGenAlphaBetaMetric
    hy_reg (mt mgradient_eq_zero_iff.mpr hy_g) rfl)

/-- **Unconditional General Manifold Mean-Curvature Comparison** across `{B x = 0}`. -/
theorem manifold_genAlphaBeta_general_meanCurvature_comparison (vol : FinslerVolumeChoice)
    (hn : 2 ≤ Module.finrank ℝ E) (hB : MDiffAt (T% B) x) (hnBar : MDiffAt (T% nBar) x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖nBar y‖ = 1) (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hreg : ∀ᶠ y in 𝓝 x, IsRegularGenAlphaBetaProfile Φ (‖B y‖ ^ 2)) :
    manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ) x *
        weightedMeanCurvature I (manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ))
          (manifoldGenAlphaBetaUnitNormal I B Φ nBar) x =
      manifoldGenAlphaBetaLambda vol I B Φ nBar x * riemannianMeanCurvature I nBar x -
        generalMeanCurvatureCorrection I (fun y ↦ ‖B y‖ ^ 2) B nBar
          (manifoldGenAlphaBetaLambdaQ vol I B Φ nBar)
          (manifoldGenAlphaBetaLambdaR vol I B Φ nBar) x :=
  mul_weightedMeanCurvature_eq_general
    (manifoldAmbientDensity_manifoldGenAlphaBetaMetric_pos vol hn hΦ.toIsRegularGenAlphaBetaProfile)
    (mdiffAt_manifoldAmbientDensity_manifoldGenAlphaBetaMetric vol hn hB hΦ hreg) hnBar hB
    (mdiffAt_manifoldGenAlphaBetaLambda vol hB hnBar hunit.self_of_nhds hΦ)
    (mdiffAt_manifoldGenAlphaBetaLambdaR vol hB hnBar hunit.self_of_nhds hΦ)
    (mdiffAt_manifoldGenAlphaBetaUnitNormal hB hnBar hunit hΦ hreg) hunit
    (by filter_upwards [hreg, hunit] with y hy_reg hy_unit
        exact manifoldAmbientDensity_smul_manifoldGenAlphaBetaUnitNormal vol hn hy_reg hy_unit)
    (mvfderiv_manifoldGenAlphaBetaLambda vol hB hnBar hunit.self_of_nhds hΦ (nBar x))

/-- **Unconditional Geodesic-Normal Reduced Mean-Curvature Comparison** when `∇_{nBar} nBar = 0`. -/
theorem manifold_genAlphaBeta_reduced_meanCurvature_comparison (vol : FinslerVolumeChoice)
    (hn : 2 ≤ Module.finrank ℝ E) (hB : MDiffAt (T% B) x) (hnBar : MDiffAt (T% nBar) x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖nBar y‖ = 1) (hgeo : leviCivitaConnection I M nBar x (nBar x) = 0)
    (hΦ : IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hreg : ∀ᶠ y in 𝓝 x, IsRegularGenAlphaBetaProfile Φ (‖B y‖ ^ 2)) :
    weightedMeanCurvature I (manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ))
        (manifoldGenAlphaBetaUnitNormal I B Φ nBar) x =
      manifoldGenAlphaBetaPsi I B Φ nBar x * riemannianMeanCurvature I nBar x -
        mvfderiv I (manifoldGenAlphaBetaPsi I B Φ nBar) x (nBar x) -
        reducedMeanCurvatureCorrection I
          (manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ)) nBar
          (manifoldGenAlphaBetaUnitNormal I B Φ nBar) B (manifoldGenAlphaBetaPsiR I B Φ nBar) x ∧
      generalMeanCurvatureCorrection I (fun y ↦ ‖B y‖ ^ 2) B nBar
          (manifoldGenAlphaBetaLambdaQ vol I B Φ nBar)
          (manifoldGenAlphaBetaLambdaR vol I B Φ nBar) x =
        manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ) x *
          mvfderiv I (manifoldGenAlphaBetaPsi I B Φ nBar) x (nBar x) +
        manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ) x *
          reducedMeanCurvatureCorrection I
            (manifoldAmbientDensity vol (manifoldGenAlphaBetaMetric I B Φ)) nBar
            (manifoldGenAlphaBetaUnitNormal I B Φ nBar) B
            (manifoldGenAlphaBetaPsiR I B Φ nBar) x := by
  have hψ := mdiffAt_manifoldGenAlphaBetaPsi hB hnBar hunit.self_of_nhds hΦ
  have hψr := mdiffAt_manifoldGenAlphaBetaPsiR hB hnBar hunit.self_of_nhds hΦ
  refine ⟨weightedMeanCurvature_eq_reduced hnBar hB hψ hψr hunit hgeo ?_,
    generalMeanCurvatureCorrection_eq_mul_reduced
      (manifoldAmbientDensity_manifoldGenAlphaBetaMetric_pos vol hn
        hΦ.toIsRegularGenAlphaBetaProfile)
      (mdiffAt_manifoldAmbientDensity_manifoldGenAlphaBetaMetric vol hn hB hΦ hreg)
      hψ hψr hnBar hB hunit.self_of_nhds hgeo ?_ ?_
      (manifoldGenAlphaBetaUnitNormal_eq hΦ.toIsRegularGenAlphaBetaProfile hunit.self_of_nhds)
      (mvfderiv_manifoldGenAlphaBetaLambda vol hB hnBar hunit.self_of_nhds hΦ (nBar x))⟩
  · filter_upwards [hreg, hunit] with y hy_reg hy_unit
    exact manifoldGenAlphaBetaUnitNormal_eq hy_reg hy_unit
  · filter_upwards [hreg] with y hy_reg
    rw [manifoldGenAlphaBetaLambda_apply, genAlphaBetaLambda_apply,
      manifoldAmbientDensity_manifoldGenAlphaBetaMetric vol hn hy_reg,
      manifoldGenAlphaBetaPsi_apply]
  · filter_upwards [hreg] with y hy_reg
    rw [manifoldGenAlphaBetaLambdaR_apply, genAlphaBetaLambdaR_apply,
      manifoldAmbientDensity_manifoldGenAlphaBetaMetric vol hn hy_reg,
      manifoldGenAlphaBetaPsiR_apply]

private lemma mdiffAt_grad_on_open_of_transnormal {U : Set M} {aF : ℝ → ℝ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 f x) (hB : ∀ x ∈ U, MDiffAt (T% B) x)
    (hΦ : ∀ x ∈ U, IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (htrans : IsFinslerTransnormalOn I
      (fun x ↦ fiberDualNorm (manifoldGenAlphaBetaMetric I B Φ x)) U f aF) :
    (∀ x ∈ U, IsFiberMinkowskiNorm (manifoldGenAlphaBetaMetric I B Φ x)) ∧ (∀ x ∈ U, MDiffAt f x) ∧
      ∀ x ∈ U, MDiffAt (T% (manifoldFinslerGrad I (manifoldGenAlphaBetaMetric I B Φ) f)) x := by
  have hF : ∀ x ∈ U, IsFiberMinkowskiNorm (manifoldGenAlphaBetaMetric I B Φ x) := fun x hx ↦
    isFiberMinkowskiNorm_manifoldGenAlphaBetaMetric (hΦ x hx).toIsRegularGenAlphaBetaProfile
  have hf_md : ∀ x ∈ U, MDiffAt f x := fun x hx ↦ (hf x hx).mdifferentiableAt (by simp)
  have htrans' := (isFinslerTransnormalOn_iff _ U f aF).mp htrans
  refine ⟨hF, hf_md, fun x hx ↦ ?_⟩
  obtain ⟨ha_pos, hd_eq⟩ := htrans' x hx
  exact mdiffAt_manifoldFinslerGrad_manifoldGenAlphaBetaMetric (hf x hx)
    ((fiberDualNorm_mvfderiv_pos_iff (hF x hx) f).mp (hd_eq.symm ▸ ha_pos)) (hB x hx) (hΦ x hx)
    (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ (hΦ y hy).toIsRegularGenAlphaBetaProfile)

/-- **Manifold Generalized `(α, β)` Transnormal--CMC Characterization** across `{B x = 0}`. -/
theorem manifold_genAlphaBeta_transnormal_cmc_characterization (ρ : M → ℝ) {U : Set M} {aF : ℝ → ℝ}
    (hU : IsOpen U) (hf : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 f x) (hB : ∀ x ∈ U, MDiffAt (T% B) x)
    (hΦ : ∀ x ∈ U, IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2)) (htrans : IsFinslerTransnormalOn I
      (fun x ↦ fiberDualNorm (manifoldGenAlphaBetaMetric I B Φ x)) U f aF)
    (ha : ∀ x ∈ U, DifferentiableAt ℝ aF (f x)) :
    (∀ x ∈ U, finslerLaplacian I ρ (manifoldFinslerGrad I (manifoldGenAlphaBetaMetric I B Φ)) f x =
      aF (f x) * deriv aF (f x) - aF (f x) * weightedMeanCurvature I ρ
        (manifoldFinslerUnitNormal I (manifoldGenAlphaBetaMetric I B Φ) f) x) ∧
    (∀ x ∈ U, weightedMeanCurvature I ρ
        (manifoldFinslerUnitNormal I (manifoldGenAlphaBetaMetric I B Φ) f) x =
      deriv aF (f x) - finslerLaplacian I ρ
        (manifoldFinslerGrad I (manifoldGenAlphaBetaMetric I B Φ)) f x / aF (f x)) ∧
    ((∃ bF : ℝ → ℝ, IsFinslerIsoparametricOn I ρ
        (fun x ↦ fiberDualNorm (manifoldGenAlphaBetaMetric I B Φ x))
        (manifoldFinslerGrad I (manifoldGenAlphaBetaMetric I B Φ)) U f aF bF) ↔
      ∀ t, ∀ x ∈ U, ∀ y ∈ U, f x = t → f y = t → weightedMeanCurvature I ρ
        (manifoldFinslerUnitNormal I (manifoldGenAlphaBetaMetric I B Φ) f) x =
        weightedMeanCurvature I ρ
          (manifoldFinslerUnitNormal I (manifoldGenAlphaBetaMetric I B Φ) f) y) ∧
    (∀ (χ : ℝ → ℝ) (x : M), x ∈ U → (∀ y ∈ U, DifferentiableAt ℝ χ (f y)) →
      (∀ y ∈ U, 0 ≤ deriv χ (f y)) → DifferentiableAt ℝ (deriv χ) (f x) →
      finslerLaplacian I ρ (manifoldFinslerGrad I (manifoldGenAlphaBetaMetric I B Φ)) (χ ∘ f) x =
        deriv (deriv χ) (f x) * aF (f x) ^ 2 + deriv χ (f x) *
          finslerLaplacian I ρ (manifoldFinslerGrad I (manifoldGenAlphaBetaMetric I B Φ)) f x) := by
  obtain ⟨hF, hf_md, hgrad⟩ := mdiffAt_grad_on_open_of_transnormal hU hf hB hΦ htrans
  have htrans' := (isFinslerTransnormalOn_iff _ U f aF).mp htrans
  obtain ⟨hlap, hiso_iff⟩ := manifold_transnormal_cmc_characterization ρ hU hF htrans hf_md ha hgrad
  refine ⟨hlap, fun x hx ↦ by rw [hlap x hx]; field_simp [(htrans' x hx).1.ne']; ring, hiso_iff,
    fun χ x hx hχ1 hχ_nn hχ2 ↦ finslerLaplacian_comp (ρ := ρ) (hf_md x hx) hχ2 (hgrad x hx)
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦
        manifoldFinslerGrad_comp (hF y hy) (hχ_nn y hy) (hχ1 y hy) (hf_md y hy))
      (by rw [mvfderiv_apply_manifoldFinslerGrad (hF x hx), (htrans' x hx).2])⟩

/-- **Manifold Generalized `(α, β)` Isoparametric Reparametrization Invariance.** -/
theorem manifold_genAlphaBeta_isFinslerIsoparametricOn_reparametrization (ρ : M → ℝ)
    {U : Set M} {aF bF χ : ℝ → ℝ} (hU : IsOpen U) (hf : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hB : ∀ x ∈ U, MDiffAt (T% B) x) (hΦ : ∀ x ∈ U, IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hiso : IsFinslerIsoparametricOn I ρ
      (fun x ↦ fiberDualNorm (manifoldGenAlphaBetaMetric I B Φ x))
      (manifoldFinslerGrad I (manifoldGenAlphaBetaMetric I B Φ)) U f aF bF)
    (hχ1 : ∀ x ∈ U, DifferentiableAt ℝ χ (f x)) (hχ2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv χ) (f x))
    (hχ_pos : ∀ x ∈ U, 0 < deriv χ (f x)) (hχ_inj : Set.InjOn χ (f '' U)) :
    ∃ aF' bF' : ℝ → ℝ, IsFinslerIsoparametricOn I ρ
        (fun x ↦ fiberDualNorm (manifoldGenAlphaBetaMetric I B Φ x))
        (manifoldFinslerGrad I (manifoldGenAlphaBetaMetric I B Φ)) U (χ ∘ f) aF' bF' ∧
      (∀ x ∈ U, aF' (χ (f x)) = deriv χ (f x) * aF (f x)) ∧
      (∀ x ∈ U, bF' (χ (f x)) = deriv (deriv χ) (f x) * aF (f x) ^ 2 + deriv χ (f x) * bF (f x)) :=
  have ⟨hF, hf_md, hgrad⟩ := mdiffAt_grad_on_open_of_transnormal hU hf hB hΦ
    ((isFinslerIsoparametricOn_iff _ _ _ U f aF bF).mp hiso).1
  manifold_isFinslerIsoparametricOn_reparametrization ρ hU hF hiso hf_md hgrad hχ1 hχ2 hχ_pos
    hχ_inj

/-- **Zermelo Randers Navigation Mean-Curvature Formula (`H_F = H_g - div W`).** -/
theorem weightedMeanCurvature_manifoldRandersNavMetric (hn : 1 ≤ Module.finrank ℝ E)
    (hnBar : MDiffAt (T% nBar) x) (hW : MDiffAt (T% W) x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖nBar y‖ = 1) (hW_lt : ∀ᶠ y in 𝓝 x, ‖W y‖ ^ 2 < 1) :
    weightedMeanCurvature I
        (manifoldAmbientDensity .busemannHausdorff (manifoldRandersNavMetric I W))
        (manifoldGenAlphaBetaUnitNormal I W randersNavProfile nBar) x =
      riemannianMeanCurvature I nBar x - divergence I W x := by
  have hnF_ev : ∀ᶠ y in 𝓝 x,
      (nBar + W) y = manifoldGenAlphaBetaUnitNormal I W randersNavProfile nBar y := by
    filter_upwards [hW_lt, hunit] with y hyW hyu
    exact (manifoldGenAlphaBetaUnitNormal_randersNavProfile hyW hyu).symm
  have hlog_ev : (fun y ↦ Real.log
      (manifoldAmbientDensity .busemannHausdorff (manifoldRandersNavMetric I W) y)) =ᶠ[𝓝 x]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hW_lt] with y hyW
    rw [manifoldAmbientDensity_manifoldRandersNavMetric hn hyW, Real.log_one]
  rw [weightedMeanCurvature_apply,
    ← densityDivergence_congr_of_eventuallyEq (mdifferentiableAt_add_section hnBar hW) hnF_ev,
    densityDivergence_apply, hlog_ev.mvfderiv_eq, mvfderiv_const, zero_apply, add_zero,
    divergence_add I nBar W x hnBar hW, riemannianMeanCurvature_apply]; ring
end SecondOrderManifold
section HomotheticNavigation
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
/-- **Homothetic Zermelo Navigation Mean-Curvature Shift (`H_F = H_g + 2 n k₀`).** -/
theorem weightedMeanCurvature_manifoldRandersNavMetric_of_homothetic (hn : 1 ≤ Module.finrank ℝ E)
    {k₀ : ℝ} (hzhom : IsHomotheticFieldWith I (-2 * k₀) W) (hnBar : MDiffAt (T% nBar) x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖nBar y‖ = 1) (hW_lt : ∀ᶠ y in 𝓝 x, ‖W y‖ ^ 2 < 1) :
    weightedMeanCurvature I
        (manifoldAmbientDensity .busemannHausdorff (manifoldRandersNavMetric I W))
        (manifoldGenAlphaBetaUnitNormal I W randersNavProfile nBar) x =
      riemannianMeanCurvature I nBar x + 2 * (Module.finrank ℝ E : ℝ) * k₀ := by
  rw [weightedMeanCurvature_manifoldRandersNavMetric hn hnBar
      ((hzhom.contMDiff x).mdifferentiableAt (by simp)) hunit hW_lt,
    hzhom.isConformalKillingFieldWith.divergence_eq x]; ring
end HomotheticNavigation
end BundleBase
end ManifoldBase
/-! ### 6. Domain-Authentic Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/
section Witnesses
local notation3 "E2" => EuclideanSpace ℝ (Fin 2)
local notation3 "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
private lemma radial_unitNormal_euclideanTwo :
    let x₀ : E2 := EuclideanSpace.single 0 1
    let nBar : Π x : E2, TangentSpace I2 x := fun x ↦ (tangentSpaceCastModel I2 x).symm (‖x‖⁻¹ • x)
    ‖x₀‖ = 1 ∧ MDiffAt (T% nBar) x₀ ∧ (∀ᶠ y in 𝓝 x₀, ‖nBar y‖ = 1) ∧
      riemannianMeanCurvature I2 nBar x₀ = -1 := by
  intro x₀ nBar
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀, PiLp.norm_single]
  have hx₀_ne : x₀ ≠ 0 := by rw [← norm_ne_zero_iff, hx₀_norm]; exact one_ne_zero
  have hnBar_md : MDiffAt (T% nBar) x₀ := by
    rw [mdifferentiableAt_vectorSpace_iff_differentiableAt]
    change DifferentiableAt ℝ (fun y : E2 ↦ ‖y‖⁻¹ • y) x₀
    have hnorm_d : DifferentiableAt ℝ (fun y : E2 ↦ ‖y‖) x₀ := by
      simpa only [Function.comp_def, id_eq, Real.sqrt_sq (norm_nonneg _)] using
        (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀_ne))).differentiableAt.comp
          x₀ (hasFDerivAt_id x₀).norm_sq.differentiableAt
    exact (hnorm_d.inv (norm_ne_zero_iff.mpr hx₀_ne)).smul differentiableAt_id
  have hunit_x₀ : ∀ᶠ y in 𝓝 x₀, ‖nBar y‖ = 1 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hx₀_ne)]
      with y hy
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hy)
    rw [norm_tangentSpace_vectorSpace]; change ‖(‖y‖⁻¹ • y : E2)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  exact ⟨hx₀_norm, hnBar_md, hunit_x₀, by
    rw [(riemannianMeanCurvature_and_geodesicNormal_radial_euclideanTwo hx₀_ne).1, hx₀_norm,
      inv_one]⟩

/-- **Witness 1 (Non-Randers Generalized `(α, β)`-Metric Across `{B x = 0}` on `ℝ²`).** -/
theorem manifold_genAlphaBeta_one_add_sq_euclideanTwo_witness :
    let Φ : ℝ → ℝ → ℝ := fun _ s ↦ 1 + s ^ 2
    let B : Π x : E2, TangentSpace I2 x := fun x ↦
      (tangentSpaceCastModel I2 x).symm ((1 / 2 : ℝ) • x)
    let x₀ : E2 := EuclideanSpace.single 0 1
    let nBar : Π x : E2, TangentSpace I2 x := fun x ↦ (tangentSpaceCastModel I2 x).symm (‖x‖⁻¹ • x)
    B 0 = 0 ∧ ‖B x₀‖ ^ 2 = 1 / 4 ∧ riemannianMeanCurvature I2 nBar x₀ = -1 ∧
      ContMDiffAt I2 𝓘(ℝ) ∞
        (manifoldAmbientDensity .busemannHausdorff (manifoldGenAlphaBetaMetric I2 B Φ)) 0 ∧
      ContMDiffAt I2 𝓘(ℝ) ∞
        (manifoldAmbientDensity .holmesThompson (manifoldGenAlphaBetaMetric I2 B Φ)) 0 ∧
      manifoldAmbientDensity .busemannHausdorff (manifoldGenAlphaBetaMetric I2 B Φ) x₀ *
          weightedMeanCurvature I2
            (manifoldAmbientDensity .busemannHausdorff (manifoldGenAlphaBetaMetric I2 B Φ))
            (manifoldGenAlphaBetaUnitNormal I2 B Φ nBar) x₀ =
        manifoldGenAlphaBetaLambda .busemannHausdorff I2 B Φ nBar x₀ *
          riemannianMeanCurvature I2 nBar x₀ -
        generalMeanCurvatureCorrection I2 (fun y ↦ ‖B y‖ ^ 2) B nBar
          (manifoldGenAlphaBetaLambdaQ .busemannHausdorff I2 B Φ nBar)
          (manifoldGenAlphaBetaLambdaR .busemannHausdorff I2 B Φ nBar) x₀ := by
  intro Φ B x₀ nBar
  obtain ⟨hx₀_norm, hnBar_md, hunit_x₀, hH_x₀⟩ := radial_unitNormal_euclideanTwo
  have hn2 : 2 ≤ Module.finrank ℝ E2 := by rw [finrank_euclideanSpace_fin]
  have hB_sm : CMDiff ∞ (T% B) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const.smul contDiff_id)
  have hB_norm_sq : ∀ y : E2, ‖B y‖ ^ 2 = (1 / 4 : ℝ) * ‖y‖ ^ 2 := fun y ↦ by
    rw [norm_tangentSpace_vectorSpace]; change ‖((1 / 2 : ℝ) • y : E2)‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
  have hreg_ball : ∀ y ∈ Metric.ball (0 : E2) 2, IsSmoothGenAlphaBetaProfile Φ (‖B y‖ ^ 2) :=
    fun y hy ↦ isSmoothGenAlphaBetaProfile_one_add_sq (sq_nonneg _) <| by
      rw [Metric.mem_ball, dist_zero_right] at hy; rw [hB_norm_sq y]; nlinarith [norm_nonneg y]
  have hx₀_ball : x₀ ∈ Metric.ball (0 : E2) 2 := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]; norm_num
  have hnhds0 : ∀ᶠ y in 𝓝 (0 : E2), IsRegularGenAlphaBetaProfile Φ (‖B y‖ ^ 2) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 two_pos) fun y hy ↦
      (hreg_ball y hy).toIsRegularGenAlphaBetaProfile
  have h0 := hreg_ball 0 (Metric.mem_ball_self two_pos)
  refine ⟨by simp [B], by rw [hB_norm_sq x₀, hx₀_norm]; norm_num, hH_x₀,
    contMDiffAt_manifoldAmbientDensity_manifoldGenAlphaBetaMetric .busemannHausdorff hn2 (hB_sm 0)
      h0 hnhds0,
    contMDiffAt_manifoldAmbientDensity_manifoldGenAlphaBetaMetric .holmesThompson hn2 (hB_sm 0)
      h0 hnhds0,
    manifold_genAlphaBeta_general_meanCurvature_comparison .busemannHausdorff hn2
      ((hB_sm x₀).mdifferentiableAt (by simp)) hnBar_md hunit_x₀ (hreg_ball x₀ hx₀_ball)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx₀_ball) fun y hy ↦
        (hreg_ball y hy).toIsRegularGenAlphaBetaProfile)⟩

/-- **Witness 2 (Zermelo Randers Navigation in Homothetic Radial Wind on `ℝ²`).** -/
theorem manifold_randersNav_homothetic_euclideanTwo_witness :
    let W : ℝ → Π x : E2, TangentSpace I2 x := fun k₀ x ↦
      (tangentSpaceCastModel I2 x).symm ((-2 * k₀) • x)
    let x₀ : E2 := EuclideanSpace.single 0 1
    let nBar : Π x : E2, TangentSpace I2 x := fun x ↦ (tangentSpaceCastModel I2 x).symm (‖x‖⁻¹ • x)
    (∀ k₀ : ℝ, IsHomotheticFieldWith I2 (-2 * k₀) (W k₀)) ∧
      (∀ (k₀ : ℝ) {x : E2}, MDiffAt (T% nBar) x → (∀ᶠ y in 𝓝 x, ‖nBar y‖ = 1) →
        4 * k₀ ^ 2 * ‖x‖ ^ 2 < 1 → weightedMeanCurvature I2
          (manifoldAmbientDensity .busemannHausdorff (manifoldRandersNavMetric I2 (W k₀)))
          (manifoldGenAlphaBetaUnitNormal I2 (W k₀) randersNavProfile nBar) x =
          riemannianMeanCurvature I2 nBar x + 4 * k₀) ∧ weightedMeanCurvature I2
        (manifoldAmbientDensity .busemannHausdorff (manifoldRandersNavMetric I2 (W (1 / 4))))
        (manifoldGenAlphaBetaUnitNormal I2 (W (1 / 4)) randersNavProfile nBar) x₀ = 0 := by
  intro W x₀ nBar
  obtain ⟨hx₀_norm, hnBar_md, hunit_x₀, hH_x₀⟩ := radial_unitNormal_euclideanTwo
  have hhom : ∀ k₀ : ℝ, IsHomotheticFieldWith I2 (-2 * k₀) (W k₀) := fun k₀ ↦ by
    have h1 := isHomotheticFieldWith_euclideanRadial.const_smul (-2 * k₀); rw [mul_one] at h1
    rwa [show (-2 * k₀) • (fun x : E2 ↦ (tangentSpaceCastModel I2 x).symm x) = W k₀ from
      funext fun x ↦ by dsimp only [W, Pi.smul_apply]; rw [map_smul]] at h1
  have hn1 : 1 ≤ Module.finrank ℝ E2 := by rw [finrank_euclideanSpace_fin]; omega
  have hW_sq : ∀ (k₀ : ℝ) (y : E2), ‖W k₀ y‖ ^ 2 = 4 * k₀ ^ 2 * ‖y‖ ^ 2 := fun k₀ y ↦ by
    rw [norm_tangentSpace_vectorSpace]; change ‖((-2 * k₀) • y : E2)‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hshift : ∀ (k₀ : ℝ) {x : E2}, MDiffAt (T% nBar) x → (∀ᶠ y in 𝓝 x, ‖nBar y‖ = 1) →
      4 * k₀ ^ 2 * ‖x‖ ^ 2 < 1 → weightedMeanCurvature I2
        (manifoldAmbientDensity .busemannHausdorff (manifoldRandersNavMetric I2 (W k₀)))
        (manifoldGenAlphaBetaUnitNormal I2 (W k₀) randersNavProfile nBar) x =
        riemannianMeanCurvature I2 nBar x + 4 * k₀ := fun k₀ {x} hnBar_x hunit hlt ↦ by
    let g : E2 → ℝ := fun y ↦ 4 * k₀ ^ 2 * ‖y‖ ^ 2
    have hW_lt : ∀ᶠ y in 𝓝 x, ‖W k₀ y‖ ^ 2 < 1 := by
      filter_upwards [((continuous_const.mul (continuous_norm.pow 2) :
        Continuous g).continuousAt.eventually (gt_mem_nhds (show g x < 1 from hlt)))] with y hy
      rwa [hW_sq]
    rw [weightedMeanCurvature_manifoldRandersNavMetric_of_homothetic hn1 (hhom k₀) hnBar_x hunit
      hW_lt, finrank_euclideanSpace_fin]; ring
  exact ⟨hhom, hshift, by
    rw [hshift (1 / 4) hnBar_md hunit_x₀ (by rw [hx₀_norm]; norm_num), hH_x₀]; norm_num⟩
end Witnesses
end ManifoldAlphaBetaCalculus
end FinslerGeometry
