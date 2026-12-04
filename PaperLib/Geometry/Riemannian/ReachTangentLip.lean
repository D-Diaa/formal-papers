module

public import PaperLib.Geometry.Riemannian.ReachCurvature

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Inner

/-!
# Tangent-Space Lipschitz Continuity under Positive Federer Reach

Under standard Lean axioms, this module proves quantitative Lipschitz continuity of the embedded
tangent subspace along a compact boundaryless $C^2$ isometric embedding $f \colon M \to F$ with
positive Federer reach $\mathrm{reach}_{\mathrm{e}}(\mathrm{range}(f)) \ge \tau > 0$:
whenever $\|f(y) - f(x)\| \le \tau / 4$, the normal component of any embedded tangent vector at
$y$ relative to $x$ satisfies
$\|P_x^\perp(df_y(u))\| \le (3 / \tau) \|f(y) - f(x)\| \|u\|$.

## References

- H. Federer, *Curvature measures*, Trans. Amer. Math. Soc. 93 (1959), 418–491 (Theorem 4.18).
- P. Niyogi, S. Smale, and S. Weinberger, *Finding the homology of submanifolds with high
  confidence from random samples*, Discrete Comput. Geom. 39 (2008), 419–441 (Lemmas 5.3–5.4).
- E. Aamari and C. Levrard, *Nonasymptotic rates for manifold, tangent space and curvature
  estimation*, Ann. Statist. 47(1) (2019), 177–204 (Lemma 2).

## Main declarations

- `Manifold.tangentProjectionMap`, `Manifold.tangentProjectionMap_def`,
  `Manifold.tangentProjectionMap_self`, `Manifold.contMDiff_tangentProjectionMap`,
  `Manifold.coe_mvfderiv_tangentProjectionMap`,
  `Manifold.isLocalDiffeomorphAt_tangentProjectionMap_of_injective`,
  `Manifold.reachGraphDifferential`, `Manifold.reachGraphDifferential_apply`,
  `Manifold.localGraphCurvatureBounds`.
- `Manifold.norm_orthogonalProjection_embeddedTangentSubspace_le_of_reach`,
  `Manifold.norm_orthogonalProjection_embeddedTangentSubspace_le_of_federerReach_pos`.
-/

public section

open Bundle Filter Function MeasureTheory Metric Set Topology
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal
open scoped RealInnerProductSpace Topology
noncomputable section

namespace Manifold

/-! ### 1. Local graph second-derivative bounds and tangent-space Lipschitz continuity -/

section TangentLipschitz

private lemma opNorm_le_of_symm_diag {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (B : V →L[ℝ] V →L[ℝ] W)
    (hsymm : ∀ u v, B u v = B v u) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ u : V, ‖B u u‖ ≤ C * ‖u‖ ^ 2) : ‖B‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound B hC fun u ↦
    ContinuousLinearMap.opNorm_le_bound (B u) (mul_nonneg hC (norm_nonneg u)) fun v ↦ ?_
  by_cases hu : u = 0; · subst hu; simp
  by_cases hv : v = 0; · subst hv; simp
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u₀ : V := ‖u‖⁻¹ • u; set v₀ : V := ‖v‖⁻¹ • v
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hun.le), inv_mul_cancel₀ hun.ne']
  have hv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
  have hpol : B (u₀ + v₀) (u₀ + v₀) - B (u₀ - v₀) (u₀ - v₀) = (4 : ℝ) • B u₀ v₀ := by
    simp only [map_add, map_sub, add_apply, sub_apply, hsymm v₀ u₀]; module
  have hpara : ‖u₀ + v₀‖ ^ 2 + ‖u₀ - v₀‖ ^ 2 = 4 := by
    have hp := parallelogram_law_with_norm ℝ u₀ v₀; rw [hu₀, hv₀] at hp; nlinarith
  have h4 : 4 * ‖B u₀ v₀‖ ≤ 4 * C := calc
    4 * ‖B u₀ v₀‖ = ‖(4 : ℝ) • B u₀ v₀‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ = ‖B (u₀ + v₀) (u₀ + v₀) - B (u₀ - v₀) (u₀ - v₀)‖ := by rw [← hpol]
    _ ≤ ‖B (u₀ + v₀) (u₀ + v₀)‖ + ‖B (u₀ - v₀) (u₀ - v₀)‖ := norm_sub_le _ _
    _ ≤ C * ‖u₀ + v₀‖ ^ 2 + C * ‖u₀ - v₀‖ ^ 2 := add_le_add (hdiag _) (hdiag _)
    _ = 4 * C := by linear_combination C * hpara
  have hunit : ‖B u₀ v₀‖ ≤ C := by linarith
  have hscale : B u₀ v₀ = (‖u‖⁻¹ * ‖v‖⁻¹) • B u v := by
    dsimp [u₀, v₀]; rw [map_smul, map_smul, smul_apply, smul_smul, mul_comm]
  rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity)] at hunit
  have hmul := mul_le_mul_of_nonneg_left hunit (mul_nonneg hun.le hvn.le)
  have hlhs : ‖u‖ * ‖v‖ * (‖u‖⁻¹ * ‖v‖⁻¹ * ‖B u v‖) = ‖B u v‖ := by
    field_simp [hun.ne', hvn.ne']
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Orthogonal projection `z ↦ P_{T_x} (f z - f x)` from `M` onto the embedded tangent subspace
`embeddedTangentSubspace I f x`. -/
def tangentProjectionMap (I : ModelWithCorners ℝ E H) (f : M → F) (x z : M) :
    embeddedTangentSubspace I f x :=
  (embeddedTangentSubspace I f x).orthogonalProjectionOnto (f z - f x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Unfolding of `tangentProjectionMap I f x z`. -/
theorem tangentProjectionMap_def (I : ModelWithCorners ℝ E H) (f : M → F) (x z : M) :
    tangentProjectionMap I f x z =
      (embeddedTangentSubspace I f x).orthogonalProjectionOnto (f z - f x) := by
  rw [tangentProjectionMap]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- `tangentProjectionMap I f x` vanishes at the base point `x`. -/
@[simp]
theorem tangentProjectionMap_self (I : ModelWithCorners ℝ E H) (f : M → F) (x : M) :
    tangentProjectionMap I f x x = 0 := by
  rw [tangentProjectionMap_def, sub_self, map_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Smoothness of `tangentProjectionMap I f x` whenever `f` is `C²`. -/
theorem contMDiff_tangentProjectionMap {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f) (x : M) :
    ContMDiff I 𝓘(ℝ, embeddedTangentSubspace I f x) 2 (tangentProjectionMap I f x) :=
  ((embeddedTangentSubspace I f x).orthogonalProjectionOnto.contDiff.contMDiff).comp
    (hf.sub contMDiff_const)

omit [FiniteDimensional ℝ F] in
private lemma starProjection_eq_zero_of_mem_orthogonal {K : Submodule ℝ F}
    [K.HasOrthogonalProjection] {v : F} (hv : v ∈ Kᗮ) : K.starProjection v = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff K).mpr hv

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Differential of `tangentProjectionMap I f x` in ambient coordinates equals orthogonal projection
onto `embeddedTangentSubspace I f x`. -/
theorem coe_mvfderiv_tangentProjectionMap {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f) (x z : M)
    (v : TangentSpace I z) :
    (mvfderiv I (tangentProjectionMap I f x) z v : F) =
      (embeddedTangentSubspace I f x).starProjection (mvfderiv I f z v) := by
  let L := (embeddedTangentSubspace I f x).orthogonalProjectionOnto
  have hsub_fd : HasFDerivAt (fun w : F ↦ w - f x) (ContinuousLinearMap.id ℝ F) (f z) := by
    simpa using (hasFDerivAt_id (f z)).sub_const (f x)
  have hL_fd : HasFDerivAt (fun w : F ↦ L (w - f x)) L (f z) := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
      L.hasFDerivAt.comp (f z) hsub_fd
  change (mvfderiv I ((fun w : F ↦ L (w - f x)) ∘ f) z v : F) = _
  rw [mvfderiv_comp_hasFDerivAt hL_fd ((hf z).mdifferentiableAt two_ne_zero) v,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- A point `z : M` where `mvfderiv I (tangentProjectionMap I f x) z` is injective yields a `C²`
local diffeomorphism from `M` to `embeddedTangentSubspace I f x` at `z`. -/
theorem isLocalDiffeomorphAt_tangentProjectionMap_of_injective {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) (x z : M)
    (hinj : Injective (mvfderiv I (tangentProjectionMap I f x) z)) :
    IsLocalDiffeomorphAt I 𝓘(ℝ, embeddedTangentSubspace I f x) 2
      (tangentProjectionMap I f x) z :=
  TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
    (s := Set.univ) (contMDiff_tangentProjectionMap hf.contMDiff x).contMDiffOn isOpen_univ
    (mem_univ z) BoundarylessManifold.isInteriorPoint one_le_two
    (TauCeti.injective_mvfderiv_iff.mp hinj)
    (finrank_embeddedTangentSubspace_of_isIsometricImmersion hf.isIsometricImmersion x).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M] [FiniteDimensional ℝ F] in
private lemma norm_mvfderiv_eq_of_isometric {f : M → F}
    (hf : IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) (z : M) (u : TangentSpace I z) :
    ‖mvfderiv I f z u‖ = ‖u‖ := by
  have hsq : ‖mvfderiv I f z u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
  nlinarith [norm_nonneg (mvfderiv I f z u), norm_nonneg u]

/-- Differential of a section `Φ : K → M` viewed as a continuous linear map
`K →L[ℝ] TangentSpace I (Φ v)`. -/
def reachGraphDifferential {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (I : ModelWithCorners ℝ E H) (Φ : K → M) (v : K) : K →L[ℝ] TangentSpace I (Φ v) :=
  (mfderiv 𝓘(ℝ, K) I Φ v).comp (NormedSpace.fromTangentSpace v).symm.toContinuousLinearMap

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F] in
/-- Action of `reachGraphDifferential I Φ v` on `w : K` agrees with `mfderiv 𝓘(ℝ, K) I Φ v w`. -/
theorem reachGraphDifferential_apply {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (I : ModelWithCorners ℝ E H) (Φ : K → M) (v w : K) :
    reachGraphDifferential I Φ v w = mfderiv 𝓘(ℝ, K) I Φ v w := by
  rw [reachGraphDifferential]
  rfl

omit [IsManifold I 2 M] in
/-- Local tangent-graph decomposition, isometric Jacobian identity, surjectivity of the graph
differential, and sharp second-derivative bound `‖D²g(v)‖ ≤ 2 τ⁻¹` wherever `‖Dg(v)‖ ≤ 3 / 5`. -/
theorem localGraphCurvatureBounds {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f))
    (x : M) {K : Submodule ℝ F} (hK_dim : Module.finrank ℝ K = Module.finrank ℝ E)
    {V : Set K} (hV : IsOpen V) {Φ : K → M} (hΦ : ContMDiffOn 𝓘(ℝ, K) I 2 Φ V)
    (hsec : ∀ v ∈ V, K.orthogonalProjectionOnto (f (Φ v) - f x) = v) :
    let g : K → F := fun v ↦ Kᗮ.starProjection (f (Φ v) - f x)
    ContDiffOn ℝ 2 g V ∧
      (∀ v ∈ V, g v ∈ Kᗮ ∧ f (Φ v) = f x + (v : F) + g v) ∧
      (∀ v ∈ V, ∀ w : K, fderiv ℝ g v w ∈ Kᗮ ∧
        mvfderiv I f (Φ v) (reachGraphDifferential I Φ v w) = (w : F) + fderiv ℝ g v w ∧
        ‖reachGraphDifferential I Φ v w‖ ^ 2 = ‖w‖ ^ 2 + ‖fderiv ℝ g v w‖ ^ 2) ∧
      (∀ v ∈ V, Surjective (reachGraphDifferential I Φ v)) ∧
      (∀ v ∈ V, (∀ w : K, ‖fderiv ℝ g v w‖ ≤ 3 / 5 * ‖w‖) →
        ∀ w₁ w₂ : K, ‖fderiv ℝ (fderiv ℝ g) v w₁ w₂‖ ≤ 2 * τ⁻¹ * ‖w₁‖ * ‖w₂‖) := by
  let g : K → F := fun v ↦ Kᗮ.starProjection (f (Φ v) - f x)
  have hfΦ_cd : ContDiffOn ℝ 2 (f ∘ Φ) V :=
    contMDiffOn_iff_contDiffOn.mp (hf.contMDiff.comp_contMDiffOn hΦ)
  have hg_cd : ContDiffOn ℝ 2 g V :=
    Kᗮ.starProjection.contDiff.comp_contDiffOn (hfΦ_cd.sub contDiffOn_const)
  have hdecomp : ∀ v ∈ V, g v ∈ Kᗮ ∧ f (Φ v) = f x + (v : F) + g v := fun v hv ↦ by
    refine ⟨Submodule.starProjection_apply_mem _ _, ?_⟩
    have hv_proj : (v : F) = K.starProjection (f (Φ v) - f x) :=
      (congrArg (Subtype.val : K → F) (hsec v hv).symm).trans
        (Submodule.coe_orthogonalProjectionOnto_apply K (f (Φ v) - f x))
    rw [hv_proj, add_assoc, Submodule.starProjection_add_starProjection_orthogonal (K := K),
      add_sub_cancel]
  have hDg_orth : ∀ v w : K, fderiv ℝ g v w ∈ Kᗮ := fun v w ↦ by
    by_cases hdiff : DifferentiableAt ℝ g v
    · have hfd := (Kᗮ.starProjection.hasFDerivAt.comp v hdiff.hasFDerivAt).fderiv
      have hcomp : Kᗮ.starProjection ∘ g = g := funext fun u ↦
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
      rw [hcomp] at hfd
      rw [congrArg (fun L : K →L[ℝ] F ↦ L w) hfd]; exact Submodule.starProjection_apply_mem _ _
    · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply]; exact Kᗮ.zero_mem
  have hdfΦ : ∀ v ∈ V, HasFDerivAt (f ∘ Φ) (K.subtypeL + fderiv ℝ g v) v := fun v hv ↦ by
    have hg_at : HasFDerivAt g (fderiv ℝ g v) v :=
      ((hg_cd.contDiffAt (hV.mem_nhds hv)).differentiableAt two_ne_zero).hasFDerivAt
    have hrhs : HasFDerivAt (fun u : K ↦ f x + (u : F) + g u) (K.subtypeL + fderiv ℝ g v) v := by
      simpa [zero_add] using
        (((hasFDerivAt_const (f x) v).fun_add K.subtypeL.hasFDerivAt).fun_add hg_at)
    exact hrhs.congr_of_eventuallyEq
      (by filter_upwards [hV.mem_nhds hv] with u hu using (hdecomp u hu).2)
  have hjet : ∀ v ∈ V, ∀ w : K, fderiv ℝ g v w ∈ Kᗮ ∧
      mvfderiv I f (Φ v) (reachGraphDifferential I Φ v w) = (w : F) + fderiv ℝ g v w ∧
      ‖reachGraphDifferential I Φ v w‖ ^ 2 = ‖w‖ ^ 2 + ‖fderiv ℝ g v w‖ ^ 2 := fun v hv w ↦ by
    have hΦ_md := (hΦ.contMDiffAt (hV.mem_nhds hv)).mdifferentiableAt two_ne_zero
    have hf_md := (hf.contMDiff (Φ v)).mdifferentiableAt two_ne_zero
    have hmvf : mvfderiv I f (Φ v) (reachGraphDifferential I Φ v w) = (w : F) + fderiv ℝ g v w := by
      dsimp [reachGraphDifferential, mvfderiv]
      have happ := congrArg (fun L ↦ NormedSpace.fromTangentSpace (f (Φ v))
        (L ((NormedSpace.fromTangentSpace v).symm w))) (mfderiv_comp v hf_md hΦ_md).symm
      rw [mfderiv_eq_fderiv, (hdfΦ v hv).fderiv] at happ; simpa using happ
    have horth_w : ⟪(w : F), fderiv ℝ g v w⟫ = 0 :=
      (Submodule.mem_orthogonal K _).mp (hDg_orth v w) w w.2
    refine ⟨hDg_orth v w, hmvf, ?_⟩
    rw [← norm_mvfderiv_eq_of_isometric hf (Φ v), hmvf, sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_w, Submodule.norm_coe]
  have hsurj : ∀ v ∈ V, Surjective (reachGraphDifferential I Φ v) := fun v hv ↦ by
    let DΦ := reachGraphDifferential I Φ v
    have hinj : Injective DΦ := fun w₁ w₂ hw ↦ by
      have hn := (hjet v hv (w₁ - w₂)).2.2
      change ‖DΦ (w₁ - w₂)‖ ^ 2 = _ at hn
      rw [map_sub, hw, sub_self, norm_zero] at hn
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg ‖w₁ - w₂‖, sq_nonneg ‖fderiv ℝ g v (w₁ - w₂)‖])))
    have : FiniteDimensional ℝ (TangentSpace I (Φ v)) := inferInstanceAs (FiniteDimensional ℝ E)
    exact (LinearMap.linearEquivOfInjective DΦ.toLinearMap hinj hK_dim).surjective
  refine ⟨hg_cd, hdecomp, hjet, hsurj, fun v hv hDg_le ↦ ?_⟩
  have hDg_op : ‖fderiv ℝ g v‖ ≤ 3 / 5 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hDg_le
  have hg_cd_v : ContDiffAt ℝ 2 g v := hg_cd.contDiffAt (hV.mem_nhds hv)
  have hD2_op : ∀ w₁ w₂ : K, ‖fderiv ℝ (fderiv ℝ g) v w₁ w₂‖ ≤ 2 * τ⁻¹ * ‖w₁‖ * ‖w₂‖ := by
    let _ := Submodule.normedSpace (𝕜 := ℝ) K
    have hD2_op' : ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ 2 * τ⁻¹ := by
      refine opNorm_le_of_symm_diag (fderiv ℝ (fderiv ℝ g) v)
        (hg_cd_v.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]))
        (by positivity) fun w ↦ ?_
      set a : F := fderiv ℝ (fderiv ℝ g) v w w
      by_cases ha0 : a = 0; · rw [ha0, norm_zero]; positivity
      have han : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have ha_orth : a ∈ Kᗮ := by
        let ev : (K →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F w
        have hcomp : Kᗮ.starProjection ∘ (ev ∘ fderiv ℝ g) = ev ∘ fderiv ℝ g :=
          funext fun u ↦ Submodule.starProjection_eq_self_iff.mpr (hDg_orth u w)
        have hdiff1 := (hg_cd_v.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
        have h1 := ev.hasFDerivAt.comp v hdiff1.hasFDerivAt
        have h2 := Kᗮ.starProjection.hasFDerivAt.comp v h1
        rw [hcomp] at h2
        have ha_eq : a = Kᗮ.starProjection a := by
          simpa [ev, a] using congrArg (fun L : K →L[ℝ] F ↦ L w) (h1.unique h2)
        rw [ha_eq]; exact Submodule.starProjection_apply_mem _ _
      set z : M := Φ v
      let T_z := embeddedTangentSubspace I f z
      set ξ : F := T_z.starProjection a
      obtain ⟨u_z, hu_z⟩ :=
        mem_embeddedTangentSubspace_iff.mp (Submodule.starProjection_apply_mem T_z a)
      obtain ⟨w', hw'⟩ := hsurj v hv u_z
      have hξ_eq : ξ = (w' : F) + fderiv ℝ g v w' := by
        dsimp [ξ]; rw [← hu_z, ← hw']; exact (hjet v hv w').2.1
      have hw'_le : ‖w'‖ ≤ ‖ξ‖ := by
        have horth_w' : ⟪(w' : F), fderiv ℝ g v w'⟫ = 0 :=
          (Submodule.mem_orthogonal K _).mp (hDg_orth v w') w' w'.2
        have hsq : ‖ξ‖ ^ 2 = ‖w'‖ ^ 2 + ‖fderiv ℝ g v w'‖ ^ 2 := by
          rw [hξ_eq, sq, sq, sq,
            norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_w', Submodule.norm_coe]
        nlinarith [sq_nonneg ‖fderiv ℝ g v w'‖, norm_nonneg w', norm_nonneg ξ]
      have hξ_le : ‖ξ‖ ≤ (3 / 5 : ℝ) * ‖a‖ := by
        by_cases hξ0 : ξ = 0; · rw [hξ0, norm_zero]; positivity
        have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        have hinner_aξ : ⟪a, ξ⟫ = ‖ξ‖ ^ 2 := by
          dsimp [ξ]; rw [← real_inner_self_eq_norm_sq]
          conv_lhs => rw [← T_z.starProjection_eq_self_iff.mpr (T_z.starProjection_apply_mem a)]
          exact (Submodule.inner_starProjection_left_eq_right T_z a (T_z.starProjection a)).symm
        have horth_aw' : ⟪a, (w' : F)⟫ = 0 := by
          rw [real_inner_comm]; exact (Submodule.mem_orthogonal K a).mp ha_orth w' w'.2
        have hcs : ‖ξ‖ ^ 2 ≤ (3 / 5 : ℝ) * ‖a‖ * ‖ξ‖ := by
          rw [← hinner_aξ, hξ_eq, inner_add_right, horth_aw', zero_add]
          have h1 : ⟪a, fderiv ℝ g v w'⟫ ≤ ‖a‖ * ‖fderiv ℝ g v w'‖ := real_inner_le_norm _ _
          have h2 : ‖fderiv ℝ g v w'‖ ≤ (3 / 5 : ℝ) * ‖ξ‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hDg_op hw'_le (norm_nonneg _) (by positivity))
          exact h1.trans
            ((mul_le_mul_of_nonneg_left h2 (norm_nonneg a)).trans_eq (by rw [hξ_eq]; ring))
        nlinarith
      set ν₀ : F := T_zᗮ.starProjection a
      have hpyth : ‖ξ‖ ^ 2 + ‖ν₀‖ ^ 2 = ‖a‖ ^ 2 := by
        have horth_z : ⟪ξ, ν₀⟫ = 0 :=
          (Submodule.mem_orthogonal T_z ν₀).mp (T_zᗮ.starProjection_apply_mem a) ξ
            (T_z.starProjection_apply_mem a)
        rw [sq, sq, sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_z]
        dsimp [ξ, ν₀]; rw [Submodule.starProjection_add_starProjection_orthogonal (K := T_z) a]
      have hν₀_ge : (4 / 5 : ℝ) * ‖a‖ ≤ ‖ν₀‖ := by
        have hξ_sq : ‖ξ‖ ^ 2 ≤ ((3 / 5 : ℝ) * ‖a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ_le 2
        nlinarith [norm_nonneg ν₀]
      have hν₀_pos : 0 < ‖ν₀‖ := by linarith
      set ν : F := ‖ν₀‖⁻¹ • ν₀
      have hν_norm : ‖ν‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hν₀_pos.le), inv_mul_cancel₀ hν₀_pos.ne']
      have hν_cone : ν ∈ Metric.federerNormalCone (Set.range f) (f z) := by
        rw [federerNormalCone_range_of_isIsometricEmbedding one_le_two hf z]
        exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
      let k : ℝ → F := fun t ↦ t • (w : F) + (g (v + t • w) - g v)
      let q₂ : ℝ → ℝ := fun t ↦ (2 * τ)⁻¹ * ⟪k t, k t⟫ - ⟪ν, k t⟫
      have hev_V : ∀ᶠ t : ℝ in 𝓝 0, v + t • w ∈ V :=
        (by fun_prop : Continuous fun t : ℝ ↦ v + t • w).continuousAt.preimage_mem_nhds
          (hV.mem_nhds (by simpa using hv))
      have hmin_q₂ : IsLocalMin q₂ 0 := by
        have hq₂0 : q₂ 0 = 0 := by simp [q₂, k]
        filter_upwards [hev_V] with t ht
        have hkt : k t = f (Φ (v + t • w)) - f z := by
          dsimp [k, z]
          rw [(hdecomp (v + t • w) ht).2, (hdecomp v hv).2, Submodule.coe_add,
            Submodule.coe_smul_of_tower]; abel
        rw [hq₂0]; dsimp [q₂]; rw [hkt, real_inner_self_eq_norm_sq]
        have hineq := (Metric.ofReal_le_federerReachEdist_iff_inner_le hτ).mp hreach
          (f z) ⟨z, rfl⟩ (f (Φ (v + t • w))) ⟨Φ (v + t • w), rfl⟩ ν hν_cone
        rw [hν_norm] at hineq
        have hdiv : (2 * τ)⁻¹ * ‖f (Φ (v + t • w)) - f z‖ ^ 2 =
            (1 / τ * ‖f (Φ (v + t • w)) - f z‖ ^ 2) / 2 := by field_simp [hτ.ne']
        linarith
      let k' : ℝ → F := fun t ↦ (w : F) + fderiv ℝ g (v + t • w) w
      have hk_deriv : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt k (k' t) t := by
        filter_upwards [hev_V] with t ht
        have hg_diff := (hg_cd.contDiffAt (hV.mem_nhds ht)).differentiableAt two_ne_zero
        have hline_d : HasDerivAt (fun s : ℝ ↦ v + s • w) w t := by
          simpa using ((hasDerivAt_id t).smul_const w).const_add v
        have hg_d : HasDerivAt (fun s : ℝ ↦ g (v + s • w) - g v) (fderiv ℝ g (v + t • w) w) t := by
          simpa [Function.comp_def] using
            (hg_diff.hasFDerivAt.comp_hasDerivAt t hline_d).sub_const (g v)
        simpa [k, k', one_smul] using ((hasDerivAt_id t).smul_const (w : F)).fun_add hg_d
      have hq₂_deriv_ev : deriv q₂ =ᶠ[𝓝 0] fun t ↦ τ⁻¹ * ⟪k t, k' t⟫ - ⟪ν, k' t⟫ := by
        filter_upwards [hk_deriv] with t ht
        have hd := ((ht.inner ℝ ht).const_mul (2 * τ)⁻¹).fun_sub ((hasDerivAt_const t ν).inner ℝ ht)
        change HasDerivAt q₂ _ t at hd
        rw [hd.deriv, real_inner_comm (k' t) (k t), inner_zero_left, add_zero]
        field_simp [hτ.ne']; ring
      have hk'_deriv0 : HasDerivAt k' a 0 := by
        let ev : (K →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F w
        have hline_d0 : HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
        have hdiff1 : DifferentiableAt ℝ (fderiv ℝ g) (v + (0 : ℝ) • w) := by
          simpa using (hg_cd_v.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
        have h1 := (ev.hasFDerivAt.comp (v + (0 : ℝ) • w) hdiff1.hasFDerivAt).comp_hasDerivAt
          0 hline_d0
        rw [zero_smul, add_zero] at h1
        simpa [k', ev, a, Function.comp_def, zero_add] using
          (hasDerivAt_const (0 : ℝ) (w : F)).fun_add h1
      have hk_deriv0 : HasDerivAt k (k' 0) 0 := hk_deriv.self_of_nhds
      have hq₂_dd0 : HasDerivAt (deriv q₂)
          (τ⁻¹ * (⟪k 0, a⟫ + ⟪k' 0, k' 0⟫) - (⟪ν, a⟫ + ⟪0, k' 0⟫)) 0 :=
        ((((hk_deriv0.inner ℝ hk'_deriv0).const_mul τ⁻¹).fun_sub
          ((hasDerivAt_const (0 : ℝ) ν).inner ℝ hk'_deriv0))).congr_of_eventuallyEq hq₂_deriv_ev
      have hq₂_cont : ContinuousAt q₂ 0 :=
        ((((hk_deriv0.inner ℝ hk_deriv0).const_mul (2 * τ)⁻¹).fun_sub
          ((hasDerivAt_const (0 : ℝ) ν).inner ℝ hk_deriv0))).continuousAt
      have hnonneg : 0 ≤ deriv (deriv q₂) 0 :=
        TauCeti.deriv_deriv_nonneg_of_isLocalMin hq₂_cont hmin_q₂
      rw [hq₂_dd0.deriv, show k 0 = 0 by simp [k], inner_zero_left, inner_zero_left, zero_add,
        add_zero, real_inner_self_eq_norm_sq, show k' 0 = (w : F) + fderiv ℝ g v w by simp [k']]
        at hnonneg
      have horth_w : ⟪(w : F), fderiv ℝ g v w⟫ = 0 :=
        (Submodule.mem_orthogonal K _).mp (hDg_orth v w) w w.2
      have hk'0_sq : ‖(w : F) + fderiv ℝ g v w‖ ^ 2 ≤ (34 / 25 : ℝ) * ‖w‖ ^ 2 := by
        rw [sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_w,
          Submodule.norm_coe, ← sq, ← sq]
        have h1 : ‖fderiv ℝ g v w‖ ≤ (3 / 5 : ℝ) * ‖w‖ := hDg_le w
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
      have hνa : ⟪ν, a⟫ = ‖ν₀‖ := by
        have h1 : ⟪ν₀, a⟫ = ‖ν₀‖ ^ 2 := by
          dsimp [ν₀]; rw [← real_inner_self_eq_norm_sq]
          conv_lhs => rw [← T_zᗮ.starProjection_eq_self_iff.mpr (T_zᗮ.starProjection_apply_mem a)]
          exact Submodule.inner_starProjection_left_eq_right T_zᗮ (T_zᗮ.starProjection a) a
        dsimp [ν]; rw [real_inner_smul_left, h1]; field_simp [hν₀_pos.ne']
      rw [hνa] at hnonneg
      nlinarith [inv_pos.mpr hτ]
    exact fun w₁ w₂ ↦ (ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ g) v) w₁ w₂).trans
      (by gcongr)
  exact hD2_op

section CompactRay

variable [CompactSpace M]

private lemma exists_ray_lift_of_reach {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f))
    (y : M) {w : embeddedTangentSubspace I f y} (hw : ‖w‖ = 1)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) (τ / 4)) :
    ∃ z : M, tangentProjectionMap I f y z = s₀ • w ∧
      ‖(embeddedTangentSubspace I f y)ᗮ.starProjection (f z - f y)‖ ≤ τ⁻¹ * s₀ ^ 2 := by
  have : Nonempty M := ⟨y⟩
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let T_y := embeddedTangentSubspace I f y
  have hTy_dim : Module.finrank ℝ T_y = Module.finrank ℝ E :=
    finrank_embeddedTangentSubspace_of_isIsometricImmersion hf.isIsometricImmersion y
  let A : Set ℝ := {t | t ∈ Set.Icc 0 s₀ ∧ ∃ z : M, tangentProjectionMap I f y z = t • w ∧
    ‖T_yᗮ.starProjection (f z - f y)‖ ≤ τ⁻¹ * t ^ 2 ∧
    ∀ v : TangentSpace I z, ‖T_yᗮ.starProjection (mvfderiv I f z v)‖ ≤
      2 * τ⁻¹ * t * ‖T_y.starProjection (mvfderiv I f z v)‖}
  have h0_mem : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, hs₀.1⟩, y, by simp [tangentProjectionMap], by simp, fun v ↦ ?_⟩
    rw [starProjection_eq_zero_of_mem_orthogonal
      (Submodule.le_orthogonal_orthogonal T_y (mvfderiv_mem_embeddedTangentSubspace I f y v)),
      norm_zero, mul_zero, zero_mul]
  have hA_bdd : BddAbove A := ⟨s₀, fun _ ht ↦ ht.1.2⟩
  set R : ℝ := sSup A
  have hR_nonneg : 0 ≤ R := le_csSup hA_bdd h0_mem
  have hR_le : R ≤ s₀ := csSup_le ⟨0, h0_mem⟩ fun _ ht ↦ ht.1.2
  have hR_mem : R ∈ A := by
    have hex : ∀ n : ℕ, ∃ t ∈ A, R - 1 / ((n : ℝ) + 1) < t := fun n ↦
      exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (sub_lt_self R (by positivity))
    let tseq : ℕ → ℝ := fun n ↦ (hex n).choose
    let zseq : ℕ → M := fun n ↦ (hex n).choose_spec.1.2.choose
    have hz_spec : ∀ n, tangentProjectionMap I f y (zseq n) = tseq n • w ∧
        ‖T_yᗮ.starProjection (f (zseq n) - f y)‖ ≤ τ⁻¹ * (tseq n) ^ 2 ∧
        ∀ v : TangentSpace I (zseq n), ‖T_yᗮ.starProjection (mvfderiv I f (zseq n) v)‖ ≤
          2 * τ⁻¹ * tseq n * ‖T_y.starProjection (mvfderiv I f (zseq n) v)‖ :=
      fun n ↦ (hex n).choose_spec.1.2.choose_spec
    have htseq_lim : Tendsto tseq atTop (𝓝 R) := by
      have hlow : Tendsto (fun n : ℕ ↦ R - 1 / ((n : ℝ) + 1)) atTop (𝓝 (R - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hlow
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n ↦ (hex n).choose_spec.2.le) (fun n ↦ le_csSup hA_bdd (hex n).choose_spec.1)
    obtain ⟨_, ⟨z_R, rfl⟩, φ, hφ_mono, hfz_lim⟩ :=
      (isCompact_range hf.contMDiff.continuous).tendsto_subseq fun n ↦ ⟨zseq n, rfl⟩
    have hz_lim : Tendsto (zseq ∘ φ) atTop (𝓝 z_R) :=
      hf.isSmoothEmbedding.isEmbedding.tendsto_nhds_iff.mpr hfz_lim
    have ht_lim : Tendsto (tseq ∘ φ) atTop (𝓝 R) := htseq_lim.comp hφ_mono.tendsto_atTop
    refine ⟨⟨hR_nonneg, hR_le⟩, z_R, ?_, ?_, fun v ↦ ?_⟩
    · exact tendsto_nhds_unique
        (((contMDiff_tangentProjectionMap hf.contMDiff y).continuous.tendsto z_R).comp hz_lim)
        ((ht_lim.smul_const w).congr fun k ↦ (hz_spec (φ k)).1.symm)
    · have hcont_g : Continuous (fun z : M ↦ ‖T_yᗮ.starProjection (f z - f y)‖) :=
        ((T_yᗮ : Submodule ℝ F).starProjection.continuous.comp
          (hf.contMDiff.continuous.sub continuous_const)).norm
      exact le_of_tendsto_of_tendsto ((hcont_g.tendsto z_R).comp hz_lim)
        ((ht_lim.pow 2).const_mul τ⁻¹) (Eventually.of_forall fun k ↦ (hz_spec (φ k)).2.1)
    · let V_ext : Π z : M, TangentSpace I z := FiberBundle.extend E v
      have hdfV_cont : ContinuousAt (fun z ↦ mvfderiv I f z (V_ext z)) z_R :=
        (TauCeti.mdifferentiableAt_mvfderiv_apply (hf.contMDiff z_R) (by simp)
          (FiberBundle.mdifferentiableAt_extend I E v)).continuousAt
      have hlim_mvf : Tendsto (fun k ↦ mvfderiv I f (zseq (φ k)) (V_ext (zseq (φ k)))) atTop
          (𝓝 (mvfderiv I f z_R v)) := by
        rw [← FiberBundle.extend_apply_self E v (x := z_R)]; exact hdfV_cont.tendsto.comp hz_lim
      exact le_of_tendsto_of_tendsto
        ((T_yᗮ.starProjection.continuous.norm.tendsto _).comp hlim_mvf)
        ((ht_lim.const_mul (2 * τ⁻¹)).mul
          ((T_y.starProjection.continuous.norm.tendsto _).comp hlim_mvf))
        (Eventually.of_forall fun k ↦ (hz_spec (φ k)).2.2 (V_ext (zseq (φ k))))
  have hR_eq : R = s₀ := by
    by_contra hne
    have hR_lt : R < s₀ := lt_of_le_of_ne hR_le hne
    obtain ⟨z, hz_p, hz_g, hz_d⟩ := hR_mem.2
    have hR_half : 2 * τ⁻¹ * R ≤ 1 / 2 := by
      have h1 : 2 * τ⁻¹ * R ≤ 2 * τ⁻¹ * (τ / 4) := by gcongr; exact hR_le.trans hs₀.2
      have h2 : 2 * τ⁻¹ * (τ / 4) = 1 / 2 := by field_simp [hτ.ne']; norm_num
      linarith
    have hinj_z : Injective (mvfderiv I (tangentProjectionMap I f y) z) := fun v₁ v₂ hv ↦ by
      have hproj0 : T_y.starProjection (mvfderiv I f z (v₁ - v₂)) = 0 := by
        rw [← coe_mvfderiv_tangentProjectionMap hf.contMDiff y z (v₁ - v₂), map_sub, hv,
          sub_self, Submodule.coe_zero]
      have hb := hz_d (v₁ - v₂); rw [hproj0, norm_zero, mul_zero] at hb
      have hmvf0 : mvfderiv I f z (v₁ - v₂) = 0 := by
        rw [← Submodule.starProjection_add_starProjection_orthogonal (K := T_y)
          (mvfderiv I f z (v₁ - v₂)), hproj0, norm_le_zero_iff.mp hb, add_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp
        (by rw [← norm_mvfderiv_eq_of_isometric hf z, hmvf0, norm_zero]))
    have hld := isLocalDiffeomorphAt_tangentProjectionMap_of_injective hf y z hinj_z
    let Φ_loc := hld.localInverse
    let V : Set T_y := Φ_loc.source
    have hV_open : IsOpen V := hld.localInverse_open_source
    have hRw_mem : R • w ∈ V := hz_p ▸ hld.localInverse_mem_source
    have hΦ_z : Φ_loc (R • w) = z := by
      rw [← hz_p]; exact hld.localInverse_left_inv hld.localInverse_mem_target
    have hsec : ∀ v ∈ V, T_y.orthogonalProjectionOnto (f (Φ_loc v) - f y) = v :=
      fun v hv ↦ hld.localInverse_right_inv hv
    obtain ⟨hg_cd, -, hjet, hsurj, hD2g⟩ := localGraphCurvatureBounds hf hτ hreach y hTy_dim
      hV_open hld.contMDiffOn_localInverse hsec
    let g_loc : T_y → F := fun v ↦ T_yᗮ.starProjection (f (Φ_loc v) - f y)
    change ContDiffOn ℝ 2 g_loc V at hg_cd
    have hDg_R : ‖fderiv ℝ g_loc (R • w)‖ ≤ 2 * τ⁻¹ * R := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w' ↦ ?_
      have hj := hjet (R • w) hRw_mem w'
      have hb' : ‖T_yᗮ.starProjection (mvfderiv I f (Φ_loc (R • w))
          (reachGraphDifferential I Φ_loc (R • w) w'))‖ ≤
            2 * τ⁻¹ * R * ‖T_y.starProjection (mvfderiv I f (Φ_loc (R • w))
              (reachGraphDifferential I Φ_loc (R • w) w'))‖ := by rw [hΦ_z]; exact hz_d _
      rw [hj.2.1] at hb'
      have hp1 : T_yᗮ.starProjection ((w' : F) + fderiv ℝ g_loc (R • w) w') =
          fderiv ℝ g_loc (R • w) w' := by
        rw [map_add, starProjection_eq_zero_of_mem_orthogonal
          (Submodule.le_orthogonal_orthogonal T_y w'.2), zero_add,
          Submodule.starProjection_eq_self_iff.mpr hj.1]
      have hp2 : T_y.starProjection ((w' : F) + fderiv ℝ g_loc (R • w) w') = (w' : F) := by
        rw [map_add, Submodule.starProjection_eq_self_iff.mpr w'.2,
          starProjection_eq_zero_of_mem_orthogonal hj.1, add_zero]
      rwa [hp1, hp2, Submodule.norm_coe] at hb'
    let _ := Submodule.normedSpace (𝕜 := ℝ) T_y
    have hDg_cont : ContinuousAt (fderiv ℝ g_loc) (R • w) :=
      ((hg_cd.contDiffAt (hV_open.mem_nhds hRw_mem)).fderiv_right (m := 1) le_rfl).continuousAt
    have hDg_lt : ‖fderiv ℝ g_loc (R • w)‖ < (3 / 5 : ℝ) := by linarith
    have hev_lt : ∀ᶠ v in 𝓝 (R • w), ‖fderiv ℝ g_loc v‖ < (3 / 5 : ℝ) :=
      hDg_cont.norm.eventually (Iio_mem_nhds hDg_lt)
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hV_open.mem_nhds hRw_mem) hev_lt)
    set R' : ℝ := min s₀ (R + δ / 2)
    have hRR' : R < R' := lt_min hR_lt (by linarith)
    have hmem_ball : ∀ t ∈ Set.Icc R R', t • w ∈ Metric.ball (R • w) δ := fun t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, norm_smul, hw, mul_one,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_right s₀ (R + δ / 2)]
    have hDg_seg : ∀ t ∈ Set.Icc R R', ‖fderiv ℝ g_loc (t • w)‖ ≤ 2 * τ⁻¹ * t := fun t ht ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun v hv ↦ (((hg_cd.contDiffAt (hV_open.mem_nhds (hball_sub hv).1)).fderiv_right
          (m := 1) le_rfl).differentiableAt one_ne_zero))
        (fun v hv ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₁ ↦
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg w₁))
            fun w₂ ↦ hD2g v (hball_sub hv).1
              (fun w' ↦ (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hball_sub hv).2.le (norm_nonneg _))) w₁ w₂)
        (convex_ball (R • w) δ) (Metric.mem_ball_self hδ_pos) (hmem_ball t ht)
      rw [← sub_smul, norm_smul, hw, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr ht.1)] at hmvt
      linarith [norm_le_insert' (fderiv ℝ g_loc (t • w)) (fderiv ℝ g_loc (R • w))]
    have hg_R' : ‖g_loc (R' • w)‖ ≤ τ⁻¹ * R' ^ 2 := by
      have hgc : ContinuousOn (fun t : ℝ ↦ g_loc (t • w)) (Set.Icc R R') :=
        (hg_cd.continuousOn.mono fun v hv ↦ (hball_sub hv).1).comp
          (continuous_id.smul continuous_const).continuousOn hmem_ball
      have hgd : ∀ t ∈ Set.Ico R R', HasDerivWithinAt (fun s : ℝ ↦ g_loc (s • w))
          (fderiv ℝ g_loc (t • w) w) (Set.Ici t) t := fun t ht ↦ by
        have hdiff_t := (hg_cd.contDiffAt (hV_open.mem_nhds
          (hball_sub (hmem_ball t ⟨ht.1, ht.2.le⟩)).1)).differentiableAt two_ne_zero
        have hline_t : HasDerivAt (fun s : ℝ ↦ s • w) w t := by
          simpa using (hasDerivAt_id t).smul_const w
        exact (by simpa only [Function.comp_def] using
          hdiff_t.hasFDerivAt.comp_hasDerivAt t hline_t :
          HasDerivAt (fun s ↦ g_loc (s • w)) (fderiv ℝ g_loc (t • w) w) t).hasDerivWithinAt
      have hB_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ τ⁻¹ * s ^ 2) (2 * τ⁻¹ * t) t := fun t ↦ by
        simpa [pow_one, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 t).const_mul τ⁻¹
      have hbound : ∀ t ∈ Set.Ico R R', ‖fderiv ℝ g_loc (t • w) w‖ ≤ 2 * τ⁻¹ * t := fun t ht ↦ by
        simpa [hw] using (ContinuousLinearMap.le_opNorm (fderiv ℝ g_loc (t • w)) w).trans
          (mul_le_mul_of_nonneg_right (hDg_seg t ⟨ht.1, ht.2.le⟩) (norm_nonneg w))
      exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hgc hgd
        (by dsimp [g_loc]; rwa [hΦ_z]) hB_deriv hbound ⟨hRR'.le, le_rfl⟩
    have hR'V : R' • w ∈ V := (hball_sub (hmem_ball R' ⟨hRR'.le, le_rfl⟩)).1
    have hR'_mem : R' ∈ A := by
      refine ⟨⟨hR_nonneg.trans hRR'.le, min_le_left _ _⟩, Φ_loc (R' • w),
        hsec (R' • w) hR'V, hg_R', fun v ↦ ?_⟩
      obtain ⟨w', rfl⟩ := hsurj (R' • w) hR'V v
      have hj := hjet (R' • w) hR'V w'
      rw [hj.2.1, map_add, starProjection_eq_zero_of_mem_orthogonal
        (Submodule.le_orthogonal_orthogonal T_y w'.2), zero_add,
        Submodule.starProjection_eq_self_iff.mpr hj.1, map_add,
        Submodule.starProjection_eq_self_iff.mpr w'.2,
        starProjection_eq_zero_of_mem_orthogonal hj.1, add_zero, Submodule.norm_coe]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hDg_seg R' ⟨hRR'.le, le_rfl⟩) (norm_nonneg w'))
    exact hRR'.not_ge (le_csSup hA_bdd hR'_mem)
  rw [hR_eq] at hR_mem
  exact ⟨hR_mem.2.choose, hR_mem.2.choose_spec.1, hR_mem.2.choose_spec.2.1⟩

/-- **Tangent-space projector Lipschitz continuity**: for any $C^2$ isometric embedding
$f \colon M \to F$ of a compact boundaryless Riemannian manifold with
$\mathrm{ENNReal.ofReal}(\tau) \le \mathrm{reach}_{\mathrm{e}}(\mathrm{range}(f))$ ($\tau > 0$),
whenever $\|f(y) - f(x)\| \le \tau / 4$ and $u \in T_y M$, the normal component of $df_y(u)$
relative to $T_x^{\mathrm{emb}} f$ satisfies
$\|P_x^\perp(df_y(u))\| \le (3 / \tau) \|f(y) - f(x)\| \|u\|$. -/
theorem norm_orthogonalProjection_embeddedTangentSubspace_le_of_reach {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f))
    {x y : M} (hxy : ‖f y - f x‖ ≤ τ / 4) (u : TangentSpace I y) :
    ‖(embeddedTangentSubspace I f x)ᗮ.starProjection (mvfderiv I f y u)‖ ≤
      (3 / τ) * ‖f y - f x‖ * ‖u‖ := by
  let T_x := embeddedTangentSubspace I f x
  let T_y := embeddedTangentSubspace I f y
  by_cases hu0 : u = 0
  · subst hu0; rw [map_zero, map_zero, norm_zero, norm_zero, mul_zero]
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set s₀ : ℝ := ‖f y - f x‖
  by_cases hs0 : s₀ = 0
  · have hyx : y = x := hf.injective (sub_eq_zero.mp (norm_eq_zero.mp hs0))
    subst hyx
    rw [starProjection_eq_zero_of_mem_orthogonal
      (Submodule.le_orthogonal_orthogonal T_x (mvfderiv_mem_embeddedTangentSubspace I f y u)),
      norm_zero, hs0, mul_zero, zero_mul]
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
  have hunit_bound : ∀ v : TangentSpace I y, ‖v‖ = 1 → ⟪mvfderiv I f y v, f y - f x⟫ ≤ 0 →
      ‖T_xᗮ.starProjection (mvfderiv I f y v)‖ ≤ (3 / τ) * s₀ := fun v hv_norm hinner_le ↦ by
    set w₀ : F := mvfderiv I f y v
    have hw₀_norm : ‖w₀‖ = 1 := by rw [norm_mvfderiv_eq_of_isometric hf y v, hv_norm]
    let w : T_y := ⟨w₀, mvfderiv_mem_embeddedTangentSubspace I f y v⟩
    have hw_norm : ‖w‖ = 1 := by rw [← Submodule.norm_coe]; exact hw₀_norm
    obtain ⟨z, hz_proj, hz_orth⟩ :=
      exists_ray_lift_of_reach hf hτ hreach y hw_norm ⟨hs₀_pos.le, hxy⟩
    set g_s : F := T_yᗮ.starProjection (f z - f y)
    have hfz_eq : f z - f y = s₀ • w₀ + g_s := by
      have hp : T_y.starProjection (f z - f y) = s₀ • w₀ := by
        have h1 := congrArg (Subtype.val : T_y → F) hz_proj
        rwa [tangentProjectionMap, Submodule.coe_orthogonalProjectionOnto_apply] at h1
      rw [← Submodule.starProjection_add_starProjection_orthogonal (K := T_y) (f z - f y), hp]
    set q : F := T_xᗮ.starProjection w₀
    by_cases hq0 : q = 0; · rw [hq0, norm_zero]; positivity
    have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    set ν : F := ‖q‖⁻¹ • q
    have hν_orth : ν ∈ T_xᗮ := Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le), inv_mul_cancel₀ hqn.ne']
    have hν_cone : ν ∈ Metric.federerNormalCone (Set.range f) (f x) := by
      rw [federerNormalCone_range_of_isIsometricEmbedding one_le_two hf x]; exact hν_orth
    have hnν_cone : -ν ∈ Metric.federerNormalCone (Set.range f) (f x) := by
      rw [federerNormalCone_range_of_isIsometricEmbedding one_le_two hf x]
      exact T_xᗮ.neg_mem hν_orth
    have hineq_z := (Metric.ofReal_le_federerReachEdist_iff_inner_le hτ).mp hreach
      (f x) ⟨x, rfl⟩ (f z) ⟨z, rfl⟩ ν hν_cone
    have hineq_y := (Metric.ofReal_le_federerReachEdist_iff_inner_le hτ).mp hreach
      (f x) ⟨x, rfl⟩ (f y) ⟨y, rfl⟩ (-ν) hnν_cone
    rw [hν_norm] at hineq_z; rw [norm_neg, hν_norm, inner_neg_left] at hineq_y
    have hchord_sq : ‖s₀ • w₀ + (f y - f x)‖ ≤ (29 / 20 : ℝ) * s₀ := by
      have hexp : ‖s₀ • w₀ + (f y - f x)‖ ^ 2 ≤ 2 * s₀ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs₀_pos.le, hw₀_norm, mul_one,
          real_inner_smul_left]
        change s₀ ^ 2 + 2 * (s₀ * ⟪w₀, f y - f x⟫) + s₀ ^ 2 ≤ 2 * s₀ ^ 2; nlinarith
      nlinarith [norm_nonneg (s₀ • w₀ + (f y - f x))]
    have hgs_lin : ‖g_s‖ ≤ (1 / 4 : ℝ) * s₀ := by
      have h1 : τ⁻¹ * s₀ ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hτ.le)
        have hc : τ⁻¹ * (τ / 4) = 1 / 4 := by field_simp [hτ.ne']
        linarith
      calc ‖g_s‖ ≤ τ⁻¹ * s₀ ^ 2 := hz_orth
        _ = (τ⁻¹ * s₀) * s₀ := by ring
        _ ≤ (1 / 4 : ℝ) * s₀ := mul_le_mul_of_nonneg_right h1 hs₀_pos.le
    have hfz_norm : ‖f z - f x‖ ≤ (17 / 10 : ℝ) * s₀ := by
      rw [show f z - f x = (s₀ • w₀ + (f y - f x)) + g_s by
        rw [show f z - f x = (f z - f y) + (f y - f x) by abel, hfz_eq]; abel]
      linarith [norm_add_le (s₀ • w₀ + (f y - f x)) g_s]
    have hfz_sq : ‖f z - f x‖ ^ 2 ≤ (289 / 100 : ℝ) * s₀ ^ 2 :=
      by nlinarith [pow_le_pow_left₀ (norm_nonneg (f z - f x)) hfz_norm 2]
    have hνw₀ : ⟪ν, w₀⟫ = ‖q‖ := by
      have hqq : ⟪q, w₀⟫ = ‖q‖ ^ 2 := by
        dsimp [q]; rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rw [← T_xᗮ.starProjection_eq_self_iff.mpr (T_xᗮ.starProjection_apply_mem w₀)]
        exact Submodule.inner_starProjection_left_eq_right T_xᗮ (T_xᗮ.starProjection w₀) w₀
      dsimp [ν]; rw [real_inner_smul_left, hqq]; field_simp [hqn.ne']
    have hνg : -‖g_s‖ ≤ ⟪ν, g_s⟫ := by
      have h := abs_real_inner_le_norm ν g_s; rw [hν_norm, one_mul] at h; exact (abs_le.mp h).1
    have hdiff_inner : ⟪ν, f z - f x⟫ - ⟪ν, f y - f x⟫ = s₀ * ‖q‖ + ⟪ν, g_s⟫ := by
      rw [← inner_sub_right, show (f z - f x) - (f y - f x) = f z - f y by abel, hfz_eq,
        inner_add_right, real_inner_smul_right, hνw₀]
    have hsum_ineq : 2 * (s₀ * ‖q‖) ≤ 2 * ‖g_s‖ + τ⁻¹ * ‖f z - f x‖ ^ 2 + τ⁻¹ * s₀ ^ 2 := by
      rw [one_div] at hineq_z hineq_y; linarith
    have hfinal : 2 * s₀ * ‖q‖ ≤ 6 * τ⁻¹ * s₀ ^ 2 := by nlinarith [hz_orth, hfz_sq, inv_pos.mpr hτ]
    rw [div_eq_mul_inv 3 τ]; nlinarith
  set u₀ : TangentSpace I y := ‖u‖⁻¹ • u
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hun.le), inv_mul_cancel₀ hun.ne']
  have hu₀_bound : ‖T_xᗮ.starProjection (mvfderiv I f y u₀)‖ ≤ (3 / τ) * s₀ := by
    rcases le_total ⟪mvfderiv I f y u₀, f y - f x⟫ 0 with hle | hge
    · exact hunit_bound u₀ hu₀_norm hle
    · have hneg := hunit_bound (-u₀) (by rw [norm_neg, hu₀_norm])
        (by rw [map_neg, inner_neg_left]; linarith)
      rwa [map_neg, map_neg, norm_neg] at hneg
  have hscale : T_xᗮ.starProjection (mvfderiv I f y u₀) =
      ‖u‖⁻¹ • T_xᗮ.starProjection (mvfderiv I f y u) := by dsimp [u₀]; rw [map_smul, map_smul]
  rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hun.le)] at hu₀_bound
  have hmul := mul_le_mul_of_nonneg_right hu₀_bound hun.le
  have hlhs : ‖u‖⁻¹ * ‖T_xᗮ.starProjection (mvfderiv I f y u)‖ * ‖u‖ =
      ‖T_xᗮ.starProjection (mvfderiv I f y u)‖ := by field_simp [hun.ne']
  linarith

/-- Real-reach specialization of
`Manifold.norm_orthogonalProjection_embeddedTangentSubspace_le_of_reach` when
$0 < \mathrm{reach}(\mathrm{range}(f))$. -/
theorem norm_orthogonalProjection_embeddedTangentSubspace_le_of_federerReach_pos {f : M → F}
    (hf : PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, F) 2 f)
    (hreach : 0 < Metric.federerReach (Set.range f))
    {x y : M} (hxy : ‖f y - f x‖ ≤ Metric.federerReach (Set.range f) / 4)
    (u : TangentSpace I y) :
    ‖(embeddedTangentSubspace I f x)ᗮ.starProjection (mvfderiv I f y u)‖ ≤
      (3 / Metric.federerReach (Set.range f)) * ‖f y - f x‖ * ‖u‖ := by
  have hne_top : Metric.federerReachEdist (Set.range f) ≠ ⊤ := fun htop ↦ by
    rw [Metric.federerReach_def, htop, ENNReal.toReal_top] at hreach; exact lt_irrefl 0 hreach
  exact norm_orthogonalProjection_embeddedTangentSubspace_le_of_reach hf hreach
    (Metric.ofReal_federerReach hne_top).le hxy u

end CompactRay

end TangentLipschitz

end Manifold

end
