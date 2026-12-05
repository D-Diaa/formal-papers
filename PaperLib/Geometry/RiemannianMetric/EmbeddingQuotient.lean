module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Banach
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology

import PaperLib.Geometry.Euclidean.Tetrahedron
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.ContMDiffMap.WeakWhitney.Open

/-!
# Induced Metrics from Ambient Chord Distances and Rigid-Motion Embedding Quotients

This module develops induced-metric rigidity from ambient chord distances and the rigid-motion
quotient topology and metric on smooth embeddings of a manifold into a real inner product space:

* **Induced metric & chord-distance rigidity**: every `C^(n + 1)` smooth embedding `ι : M → F`
  induces `TauCeti.SmoothEmbedding.inducedMetric ι`; on a boundaryless manifold, equal pairwise
  chord distances force equal pullback inner products and induced metrics, and in finite dimensions
  characterize equivalence up to `F ≃ᵃⁱ[ℝ] F`.
* **Weak Whitney topology, rigid-motion quotient & quotient metric**: smooth embeddings carry
  `TauCeti.SmoothEmbedding.weakWhitneyTopology` with a continuous `F ≃ᵃⁱ[ℝ] F` action, an open
  quotient projection onto `TauCeti.SmoothEmbedding.RigidMotionQuotient`, and—for any finite
  compact chart cover and finite-dimensional `F`—
  `TauCeti.SmoothEmbedding.rigidMotionQuotientMetricSpace` inducing the quotient topology.
* **Descent, continuity & nontrivial witness**: chord distances and `inducedMetric` descend
  continuously to `RigidMotionQuotient`, and circle embeddings witness nontriviality.

## Main declarations

* `AffineIsometryEquiv.toContMDiffMap`, `AffineIsometryEquiv.toDiffeomorph`,
  `LinearIsometryEquiv.toContMDiffMap`, `TauCeti.SmoothEmbedding.inducedMetric`,
  `TauCeti.norm_mvfderiv_eq_of_dist_eq`, `TauCeti.inner_mvfderiv_eq_of_dist_eq`,
  `TauCeti.SmoothEmbedding.inducedMetric_eq_of_dist_eq`,
  `TauCeti.forall_dist_eq_iff_exists_affineIsometryEquiv`,
  `TauCeti.forall_dist_eq_iff_exists_linearIsometryEquiv_add`
* `TauCeti.SmoothEmbedding.weakWhitneyTopology`, `TauCeti.SmoothEmbedding.rigidMotionSetoid`,
  `TauCeti.SmoothEmbedding.RigidMotionQuotient`,
  `TauCeti.SmoothEmbedding.rigidMotionQuotientTopology`,
  `TauCeti.SmoothEmbedding.isOpenQuotientMap_rigidMotionQuotient_mk`,
  `ContMDiffMap.finiteAtlasSeminorm_linearIsometryEquiv_comp`,
  `ContMDiffMap.finiteAtlasSeminorm_smul_sub_smul`, `ContMDiffMap.rigidMotionOrbitalDist`,
  `ContMDiffMap.exists_rigidMotionOrbitalDist_eq`,
  `TauCeti.SmoothEmbedding.rigidMotionQuotientDist`,
  `TauCeti.SmoothEmbedding.rigidMotionQuotientMetricSpace`
* `TauCeti.SmoothEmbedding.RigidMotionQuotient.chordDist`,
  `TauCeti.SmoothEmbedding.RigidMotionQuotient.tendstoUniformly_chordDist`,
  `TauCeti.SmoothEmbedding.RigidMotionQuotient.inducedMetric`,
  `TauCeti.SmoothEmbedding.continuous_inducedMetric`,
  `TauCeti.SmoothEmbedding.RigidMotionQuotient.continuous_inducedMetric`,
  `TauCeti.SmoothEmbedding.nontrivial_rigidMotionQuotient_circle`
-/

public section
noncomputable section

open Bundle Filter Manifold Set Topology TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace TauCeti.ManifoldWeakWhitney

section IsometrySmooth
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem affineIsometryEquiv_apply_eq (φ : F ≃ᵃⁱ[ℝ] F) (v : F) :
    φ v = φ.linearIsometryEquiv v + φ 0 := by
  simpa only [vadd_eq_add, add_zero] using φ.map_vadd (0 : F) v

/-- Every affine isometry equivalence of a real normed space is analytic (`C^ω`). -/
theorem AffineIsometryEquiv.contDiff (φ : F ≃ᵃⁱ[ℝ] F) : ContDiff ℝ ω (φ : F → F) := by
  rw [show (φ : F → F) = fun v ↦ (φ.linearIsometryEquiv : F →L[ℝ] F) v + φ 0 from
    funext (affineIsometryEquiv_apply_eq φ)]
  exact (ContinuousLinearMap.contDiff (φ.linearIsometryEquiv : F →L[ℝ] F)).add contDiff_const

/-- View an affine isometry equivalence of a real normed space as a bundled `C^n` map. -/
def AffineIsometryEquiv.toContMDiffMap (φ : F ≃ᵃⁱ[ℝ] F) (n : ℕ∞ω) :
    C^n⟮𝓘(ℝ, F), F; 𝓘(ℝ, F), F⟯ := ⟨φ, φ.contDiff.contMDiff.of_le le_top⟩

@[simp] theorem AffineIsometryEquiv.toContMDiffMap_apply (φ : F ≃ᵃⁱ[ℝ] F) (n : ℕ∞ω) (v : F) :
    φ.toContMDiffMap n v = φ v := by rw [toContMDiffMap]; rfl

/-- View an affine isometry equivalence of a real normed space as a `C^n` self-diffeomorphism. -/
def AffineIsometryEquiv.toDiffeomorph (φ : F ≃ᵃⁱ[ℝ] F) (n : ℕ∞ω) : F ≃ₘ^n⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F :=
  ⟨φ.toEquiv, φ.contDiff.contMDiff.of_le le_top, φ.symm.contDiff.contMDiff.of_le le_top⟩

@[simp] theorem AffineIsometryEquiv.toDiffeomorph_apply (φ : F ≃ᵃⁱ[ℝ] F) (n : ℕ∞ω) (v : F) :
    φ.toDiffeomorph n v = φ v := by rw [toDiffeomorph]; rfl

/-- View a linear isometry equivalence of a real normed space as a bundled `C^n` map. -/
def LinearIsometryEquiv.toContMDiffMap (A : F ≃ₗᵢ[ℝ] F) (n : ℕ∞ω) :
    C^n⟮𝓘(ℝ, F), F; 𝓘(ℝ, F), F⟯ :=
  ⟨A, (ContinuousLinearMap.contDiff (A : F →L[ℝ] F)).contMDiff.of_le le_top⟩

@[simp] theorem LinearIsometryEquiv.toContMDiffMap_apply (A : F ≃ₗᵢ[ℝ] F) (n : ℕ∞ω) (v : F) :
    A.toContMDiffMap n v = A v := by rw [toContMDiffMap]; rfl
end IsometrySmooth

namespace TauCeti
section InducedMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The differential `mvfderiv` of a `C^m` smooth embedding (`m ≠ 0`) is injective everywhere. -/
theorem SmoothEmbedding.injective_mvfderiv {m : ℕ∞ω}
    (ι : SmoothEmbedding I 𝓘(ℝ, F) m M F) (hm : m ≠ 0) (x : M) :
    Function.Injective (mvfderiv I ι x) := fun _ _ hvw ↦
  ι.isImmersion.mfderiv_injective hm x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι x)).injective hvw)

/-- The `C^n` Riemannian metric induced on `M` by a `C^(n + 1)` smooth embedding into `F`. -/
def SmoothEmbedding.inducedMetric [FiniteDimensional ℝ E] [IsManifold I 1 M] {n : ℕ∞ω}
    (ι : SmoothEmbedding I 𝓘(ℝ, F) (n + 1) M F) :
    ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) :=
  TauCeti.inducedRiemannianMetric ι ι.contMDiff (ι.injective_mvfderiv (by simp))

/-- The induced inner product on tangent vectors is the ambient inner product of their images. -/
@[simp] theorem SmoothEmbedding.inducedMetric_inner [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {n : ℕ∞ω} (ι : SmoothEmbedding I 𝓘(ℝ, F) (n + 1) M F) (x : M) (v w : TangentSpace I x) :
    ι.inducedMetric.inner x v w = ⟪mvfderiv I ι x v, mvfderiv I ι x w⟫ :=
  TauCeti.inducedRiemannianMetric_inner _ _ _ x v w

/-- **Chord-distance determination of differential norms** on a boundaryless manifold. -/
theorem norm_mvfderiv_eq_of_dist_eq [I.Boundaryless]
    {f₁ f₂ : M → F} (hf₁ : ContMDiff I 𝓘(ℝ, F) 1 f₁) (hf₂ : ContMDiff I 𝓘(ℝ, F) 1 f₂)
    (hdist : ∀ x y : M, dist (f₁ x) (f₁ y) = dist (f₂ x) (f₂ y))
    (x : M) (v : TangentSpace I x) : ‖mvfderiv I f₁ x v‖ = ‖mvfderiv I f₂ x v‖ := by
  let e := extChartAt I x; let u : E := tangentSpaceCastModel I x v
  have hlim (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) 1 f) :
      Tendsto (fun s : ℝ ↦ s⁻¹ * dist (f (e.symm (e x + s • u))) (f x))
        (𝓝[>] (0 : ℝ)) (𝓝 ‖mvfderiv I f x v‖) := by
    have h1 := ((hf x).mdifferentiableAt one_ne_zero).hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h1
    have hfd : HasFDerivAt (f ∘ e.symm)
        (mvfderiv I f x ∘L (tangentSpaceCastModel I x).symm.toContinuousLinearMap)
        (e x + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]; simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, Function.id_comp, mvfderiv, NormedSpace.fromTangentSpace,
        ContinuousLinearMap.comp_assoc] using h1
    have hd_line : HasDerivAt (fun s : ℝ ↦ e x + s • u) u 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (e x)
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (e.symm (e x + s • u))) (mvfderiv I f x v) 0 := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        u, ContinuousLinearEquiv.symm_apply_apply] using hfd.comp_hasDerivAt (0 : ℝ) hd_line
    have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • (f (e.symm (e x + s • u)) - f x))
        (𝓝[>] (0 : ℝ)) (𝓝 (mvfderiv I f x v)) := by
      simpa only [zero_add, zero_smul, add_zero, e, extChartAt_to_inv] using
        hcomp.tendsto_slope_zero_right
    refine ((continuous_norm.tendsto _).comp hslope).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
      dist_eq_norm]
  have h1 := hlim f₁ hf₁
  rw [show (fun s : ℝ ↦ s⁻¹ * dist (f₁ (e.symm (e x + s • u))) (f₁ x)) =
      fun s : ℝ ↦ s⁻¹ * dist (f₂ (e.symm (e x + s • u))) (f₂ x) from
    funext fun _ ↦ by rw [hdist]] at h1
  exact tendsto_nhds_unique h1 (hlim f₂ hf₂)

/-- **Chord-distance determination of pullback inner products** on a boundaryless manifold. -/
theorem inner_mvfderiv_eq_of_dist_eq [I.Boundaryless]
    {f₁ f₂ : M → F} (hf₁ : ContMDiff I 𝓘(ℝ, F) 1 f₁) (hf₂ : ContMDiff I 𝓘(ℝ, F) 1 f₂)
    (hdist : ∀ x y : M, dist (f₁ x) (f₁ y) = dist (f₂ x) (f₂ y))
    (x : M) (v w : TangentSpace I x) :
    ⟪mvfderiv I f₁ x v, mvfderiv I f₁ x w⟫ = ⟪mvfderiv I f₂ x v, mvfderiv I f₂ x w⟫ := by
  have hnorm := norm_mvfderiv_eq_of_dist_eq hf₁ hf₂ hdist x
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, ← map_add, hnorm (v + w), hnorm v, hnorm w]

/-- Smooth embeddings of a boundaryless manifold with equal chord distances induce equal metrics. -/
theorem SmoothEmbedding.inducedMetric_eq_of_dist_eq [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I 1 M] {n : ℕ∞ω} {ι₁ ι₂ : SmoothEmbedding I 𝓘(ℝ, F) (n + 1) M F}
    (hdist : ∀ x y : M, dist (ι₁ x) (ι₁ y) = dist (ι₂ x) (ι₂ y)) :
    ι₁.inducedMetric = ι₂.inducedMetric := by
  ext x v w; exact (SmoothEmbedding.inducedMetric_inner _ x v w).trans
    ((inner_mvfderiv_eq_of_dist_eq (ι₁.contMDiff.of_le (by simp))
      (ι₂.contMDiff.of_le (by simp)) hdist x v w).trans
      (SmoothEmbedding.inducedMetric_inner _ x v w).symm)

/-- **Ambient chord-distance rigidity** in a finite-dimensional real inner product space `F`. -/
theorem forall_dist_eq_iff_exists_affineIsometryEquiv {α : Type*} [FiniteDimensional ℝ F]
    (f₁ f₂ : α → F) : (∀ x y : α, dist (f₁ x) (f₁ y) = dist (f₂ x) (f₂ y)) ↔
      ∃ φ : F ≃ᵃⁱ[ℝ] F, ∀ x : α, f₂ x = φ (f₁ x) := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ x y ↦ by rw [hφ x, hφ y, φ.dist_map]⟩
  by_cases hα : Nonempty α
  · exact (EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq f₁ f₂ h).imp
      fun _ hφ x ↦ (hφ x).symm
  · exact ⟨AffineIsometryEquiv.refl ℝ F, fun x ↦ (hα ⟨x⟩).elim⟩

/-- Linear-plus-translation form of ambient chord-distance rigidity in finite dimensions. -/
theorem forall_dist_eq_iff_exists_linearIsometryEquiv_add {α : Type*} [FiniteDimensional ℝ F]
    (f₁ f₂ : α → F) : (∀ x y : α, dist (f₁ x) (f₁ y) = dist (f₂ x) (f₂ y)) ↔
      ∃ (A : F ≃ₗᵢ[ℝ] F) (b : F), ∀ x : α, f₂ x = A (f₁ x) + b := by
  rw [forall_dist_eq_iff_exists_affineIsometryEquiv]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.linearIsometryEquiv, φ 0, fun x ↦
      (hφ x).trans (affineIsometryEquiv_apply_eq φ _)⟩,
    fun ⟨A, b, h⟩ ↦ ⟨A.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ b), fun x ↦ ?_⟩⟩
  simpa [vadd_eq_add, add_comm] using h x
end InducedMetric
end TauCeti

namespace ContMDiffMap
section RigidMotionAndAtlas
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[simp] private theorem const_apply' {n : ℕ∞ω} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (y : G) (x : M) : (ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, G)) (M := M) (n := n) y) x = y :=
  rfl

private def clmComp {n : ℕ∞ω} (T : F →L[ℝ] F) (f : C^n⟮I, M; 𝓘(ℝ, F), F⟯) :
    C^n⟮I, M; 𝓘(ℝ, F), F⟯ :=
  ContMDiffMap.comp ⟨T, (ContinuousLinearMap.contDiff T).contMDiff.of_le le_top⟩ f

@[simp] private theorem clmComp_apply {n : ℕ∞ω} (T : F →L[ℝ] F) (f : C^n⟮I, M; 𝓘(ℝ, F), F⟯)
    (x : M) : clmComp T f x = T (f x) := rfl

/-- Left action of `F ≃ᵃⁱ[ℝ] F` on vector-valued `C^n` maps by postcomposition. -/
instance instMulActionAffineIsometryEquiv {n : ℕ∞ω} :
    MulAction (F ≃ᵃⁱ[ℝ] F) C^n⟮I, M; 𝓘(ℝ, F), F⟯ where
  smul φ f := (φ.toContMDiffMap n).comp f
  one_smul f := by ext x; simp [HSMul.hSMul, SMul.smul]
  mul_smul φ₁ φ₂ f := by ext x; simp [HSMul.hSMul, SMul.smul]

@[simp] theorem smul_affineIsometryEquiv_apply {n : ℕ∞ω} (φ : F ≃ᵃⁱ[ℝ] F)
    (f : C^n⟮I, M; 𝓘(ℝ, F), F⟯) (x : M) : (φ • f) x = φ (f x) := by
  change (φ.toContMDiffMap n).comp f x = φ (f x); simp

/-- Every fixed affine isometry acts continuously on `C^n⟮I, M; 𝓘(ℝ, F), F⟯`. -/
theorem continuousConstSMul_affineIsometryEquiv {n : ℕ∞ω} [IsManifold I n M] :
    ContinuousConstSMul (F ≃ᵃⁱ[ℝ] F) C^n⟮I, M; 𝓘(ℝ, F), F⟯ where
  continuous_const_smul φ := by
    rw [show (fun f : C^n⟮I, M; 𝓘(ℝ, F), F⟯ ↦ φ • f) = fun f ↦
        clmApplyLinearMap (ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, F →L[ℝ] F)) (M := M) (n := n)
          (φ.linearIsometryEquiv : F →L[ℝ] F)) f +
        ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, F)) (M := M) (n := n) (φ 0) by
      funext f; ext x; simp [affineIsometryEquiv_apply_eq φ (f x)]]
    exact (continuous_clmApplyLinearMap _).add continuous_const

/-- Subtracting two affine-isometry translates factors through the linear isometry part. -/
theorem smul_sub_smul_affineIsometryEquiv {n : ℕ∞ω} (φ : F ≃ᵃⁱ[ℝ] F)
    (f g : C^n⟮I, M; 𝓘(ℝ, F), F⟯) :
    φ • f - φ • g = (φ.linearIsometryEquiv.toContMDiffMap n).comp (f - g) := by
  ext x; simpa only [coe_sub, Pi.sub_apply, smul_affineIsometryEquiv_apply, comp_apply,
    LinearIsometryEquiv.toContMDiffMap_apply, vsub_eq_sub] using (φ.map_vsub (f x) (g x)).symm

section FiniteAtlas
variable {ι_cov : Type*} [Fintype ι_cov]
  (c : ι_cov → M) (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)

private theorem norm_chartIteratedFDeriv_clmComp_le {n : ℕ∞ω} [IsManifold I n M]
    (T : F →L[ℝ] F) (f : C^n⟮I, M; 𝓘(ℝ, F), F⟯) (x : M) (m : ℕ) (hm : m ≤ n)
    (z : (extChartAt I x).target) :
    ‖chartIteratedFDeriv (clmComp T f) x m hm z‖ ≤ ‖T‖ * ‖chartIteratedFDeriv f x m hm z‖ := by
  rw [chartIteratedFDeriv_self_target_apply, chartIteratedFDeriv_self_target_apply]
  have hf := (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have heq : (clmComp T f : M → F) ∘ (extChartAt I x).symm = T ∘ (f ∘ (extChartAt I x).symm) := rfl
  rw [heq, T.iteratedFDerivWithin_comp_left (hf z z.2) (uniqueDiffOn_extChartAt_target x) z.2 hm]
  exact T.norm_compContinuousMultilinearMap_le _

/-- Every finite-atlas `C^k` seminorm is invariant under postcomposition by `A : F ≃ₗᵢ[ℝ] F`. -/
theorem finiteAtlasSeminorm_linearIsometryEquiv_comp {n : ℕ∞ω} [IsManifold I n M]
    (k : ℕ) (hk : k ≤ n) (A : F ≃ₗᵢ[ℝ] F) (f : C^n⟮I, M; 𝓘(ℝ, F), F⟯) :
    finiteAtlasSeminorm c K k hk ((A.toContMDiffMap n).comp f) =
      finiteAtlasSeminorm c K k hk f := by
  have hpt (i : ι_cov) (m : ℕ) (hm : m ≤ k) (z : (extChartAt I (c i)).target) :
      ‖chartIteratedFDeriv ((A.toContMDiffMap n).comp f) (c i) m
          ((Nat.cast_le.mpr hm).trans hk) z‖ =
        ‖chartIteratedFDeriv f (c i) m ((Nat.cast_le.mpr hm).trans hk) z‖ := by
    rw [chartIteratedFDeriv_self_target_apply, chartIteratedFDeriv_self_target_apply,
      show ((A.toContMDiffMap n).comp f : M → F) ∘ (extChartAt I (c i)).symm =
        A ∘ (f ∘ (extChartAt I (c i)).symm) from funext fun y ↦ by simp]
    exact A.norm_iteratedFDerivWithin_comp_left _ (uniqueDiffOn_extChartAt_target (c i)) z.2 m
  refine le_antisymm
    ((finiteAtlasSeminorm_le_iff c K k hk _ (apply_nonneg _ _)).mpr fun i m hm z hz ↦ by
      rw [hpt i m hm z]
      exact (finiteAtlasSeminorm_le_iff c K k hk f (apply_nonneg _ _)).mp le_rfl i m hm z hz)
    ((finiteAtlasSeminorm_le_iff c K k hk f (apply_nonneg _ _)).mpr fun i m hm z hz ↦ by
      rw [← hpt i m hm z]
      exact (finiteAtlasSeminorm_le_iff c K k hk _ (apply_nonneg _ _)).mp le_rfl i m hm z hz)

/-- Every finite-atlas `C^k` seminorm is invariant on differences under affine isometries. -/
theorem finiteAtlasSeminorm_smul_sub_smul {n : ℕ∞ω} [IsManifold I n M]
    (k : ℕ) (hk : k ≤ n) (φ : F ≃ᵃⁱ[ℝ] F) (f g : C^n⟮I, M; 𝓘(ℝ, F), F⟯) :
    finiteAtlasSeminorm c K k hk (φ • f - φ • g) = finiteAtlasSeminorm c K k hk (f - g) := by
  rw [smul_sub_smul_affineIsometryEquiv, finiteAtlasSeminorm_linearIsometryEquiv_comp]

private theorem finiteAtlasSeminorm_const_le {n : ℕ∞ω} [IsManifold I n M]
    (k : ℕ) (hk : k ≤ n) (b : F) : finiteAtlasSeminorm (I := I) c K k hk
      (ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, F)) (M := M) (n := n) b) ≤ ‖b‖ := by
  refine (finiteAtlasSeminorm_le_iff c K k hk _ (norm_nonneg b)).mpr fun i m _ z _ ↦ ?_
  rw [chartIteratedFDeriv_self_target_apply]
  change ‖iteratedFDerivWithin ℝ m (fun _ : E ↦ b) (extChartAt I (c i)).target z‖ ≤ ‖b‖
  cases m with
  | zero => rw [norm_iteratedFDerivWithin_zero]
  | succ m =>
    rw [iteratedFDerivWithin_succ_const m b, Pi.zero_apply, norm_zero]
    exact norm_nonneg b

variable (k : ℕ) [IsManifold I k M]

/-- The rigid-motion orbital `C^k` distance $\inf_{\varphi} \|g - \varphi \circ f\|_{C^k}$. -/
def rigidMotionOrbitalDist (f g : C^k⟮I, M; 𝓘(ℝ, F), F⟯) : ℝ :=
  ⨅ φ : F ≃ᵃⁱ[ℝ] F, finiteAtlasSeminorm (F := F) c K k le_rfl (g - φ • f)

theorem rigidMotionOrbitalDist_def (f g : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
    rigidMotionOrbitalDist c K k f g =
      ⨅ φ : F ≃ᵃⁱ[ℝ] F, finiteAtlasSeminorm (F := F) c K k le_rfl (g - φ • f) := by
  rw [rigidMotionOrbitalDist]

/-- The rigid-motion orbital distance is nonnegative. -/
theorem rigidMotionOrbitalDist_nonneg (f g : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
    0 ≤ rigidMotionOrbitalDist c K k f g := Real.iInf_nonneg fun _ ↦ apply_nonneg _ _

/-- Upper bound on `rigidMotionOrbitalDist` by any single rigid-motion translate. -/
theorem rigidMotionOrbitalDist_le (f g : C^k⟮I, M; 𝓘(ℝ, F), F⟯) (φ : F ≃ᵃⁱ[ℝ] F) :
    rigidMotionOrbitalDist c K k f g ≤ finiteAtlasSeminorm (F := F) c K k le_rfl (g - φ • f) :=
  ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact apply_nonneg _ _⟩ φ

@[simp] theorem rigidMotionOrbitalDist_self (f : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
    rigidMotionOrbitalDist c K k f f = 0 :=
  le_antisymm
    ((rigidMotionOrbitalDist_le c K k f f 1).trans_eq (by rw [one_smul, sub_self, map_zero]))
    (rigidMotionOrbitalDist_nonneg c K k f f)

@[simp] theorem rigidMotionOrbitalDist_smul_left (ψ : F ≃ᵃⁱ[ℝ] F) (f g : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
    rigidMotionOrbitalDist c K k (ψ • f) g = rigidMotionOrbitalDist c K k f g :=
  have h (ψ' : F ≃ᵃⁱ[ℝ] F) (f' : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
      rigidMotionOrbitalDist c K k f' g ≤ rigidMotionOrbitalDist c K k (ψ' • f') g :=
    le_ciInf fun φ ↦ by rw [← mul_smul]; exact rigidMotionOrbitalDist_le c K k f' g (φ * ψ')
  le_antisymm (by simpa [inv_smul_smul] using h ψ⁻¹ (ψ • f)) (h ψ f)

@[simp] theorem rigidMotionOrbitalDist_smul_right (ψ : F ≃ᵃⁱ[ℝ] F) (f g : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
    rigidMotionOrbitalDist c K k f (ψ • g) = rigidMotionOrbitalDist c K k f g :=
  have h (ψ' : F ≃ᵃⁱ[ℝ] F) (g' : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
      rigidMotionOrbitalDist c K k f g' ≤ rigidMotionOrbitalDist c K k f (ψ' • g') :=
    le_ciInf fun φ ↦ (rigidMotionOrbitalDist_le c K k f g' (ψ'⁻¹ * φ)).trans_eq <| by
      rw [← finiteAtlasSeminorm_smul_sub_smul c K k le_rfl ψ' g' ((ψ'⁻¹ * φ) • f), ← mul_smul,
        mul_inv_cancel_left]
  le_antisymm (by simpa [inv_smul_smul] using h ψ⁻¹ (ψ • g)) (h ψ g)

/-- Symmetry of `rigidMotionOrbitalDist`. -/
theorem rigidMotionOrbitalDist_comm (f g : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
    rigidMotionOrbitalDist c K k f g = rigidMotionOrbitalDist c K k g f :=
  have h (f' g' : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
      rigidMotionOrbitalDist c K k f' g' ≤ rigidMotionOrbitalDist c K k g' f' :=
    le_ciInf fun φ ↦ (rigidMotionOrbitalDist_le c K k f' g' φ⁻¹).trans_eq <| by
      rw [← finiteAtlasSeminorm_smul_sub_smul c K k le_rfl φ g' (φ⁻¹ • f'), smul_inv_smul,
        ← neg_sub, map_neg_eq_map]
  le_antisymm (h f g) (h g f)

/-- Triangle inequality for `rigidMotionOrbitalDist`. -/
theorem rigidMotionOrbitalDist_triangle (f g h : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
    rigidMotionOrbitalDist c K k f h ≤
      rigidMotionOrbitalDist c K k f g + rigidMotionOrbitalDist c K k g h := by
  have hstep (φ₁ φ₂ : F ≃ᵃⁱ[ℝ] F) : rigidMotionOrbitalDist c K k f h ≤
      finiteAtlasSeminorm (F := F) c K k le_rfl (g - φ₁ • f) +
        finiteAtlasSeminorm (F := F) c K k le_rfl (h - φ₂ • g) :=
    (rigidMotionOrbitalDist_le c K k f h (φ₂ * φ₁)).trans <| by
      rw [mul_smul, show h - φ₂ • (φ₁ • f) = (φ₂ • g - φ₂ • (φ₁ • f)) + (h - φ₂ • g) by abel]
      exact (map_add_le_add _ _ _).trans_eq (by rw [finiteAtlasSeminorm_smul_sub_smul])
  have h1 (φ₁ : F ≃ᵃⁱ[ℝ] F) : rigidMotionOrbitalDist c K k f h -
      finiteAtlasSeminorm (F := F) c K k le_rfl (g - φ₁ • f) ≤ rigidMotionOrbitalDist c K k g h :=
    le_ciInf fun φ₂ ↦ sub_le_iff_le_add'.mpr (hstep φ₁ φ₂)
  linarith [show rigidMotionOrbitalDist c K k f h - rigidMotionOrbitalDist c K k g h ≤
    rigidMotionOrbitalDist c K k f g from le_ciInf fun φ₁ ↦ sub_le_comm.mp (h1 φ₁)]

/-- **Attainment of the rigid-motion orbital infimum** when `F` is finite-dimensional and `(c, K)`
covers `M`. -/
theorem exists_rigidMotionOrbitalDist_eq [FiniteDimensional ℝ F]
    (hK : ∀ y, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨_, (extChartAt I (c i)).map_source hy⟩ : (extChartAt I (c i)).target) ∈ K i)
    (f g : C^k⟮I, M; 𝓘(ℝ, F), F⟯) : ∃ φ : F ≃ᵃⁱ[ℝ] F,
      rigidMotionOrbitalDist c K k f g = finiteAtlasSeminorm (F := F) c K k le_rfl (g - φ • f) := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM; let p := finiteAtlasSeminorm (I := I) (F := F) c K k le_rfl
    let aff (q : (F →L[ℝ] F) × F) : C^k⟮I, M; 𝓘(ℝ, F), F⟯ :=
      clmComp q.1 f + ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, F)) (M := M) (n := k) q.2
    let Φ : (F →L[ℝ] F) × F → ℝ := fun q ↦ p (g - aff q)
    have hΦ : Continuous Φ := Metric.continuous_iff.mpr fun q₀ ε hε ↦ by
      have hCp : 0 < p f + 1 := by linarith [apply_nonneg p f]
      refine ⟨ε / (p f + 1), div_pos hε hCp, fun q hq ↦ ?_⟩
      have hdiff : (g - aff q) - (g - aff q₀) = clmComp (q₀.1 - q.1) f +
          ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, F)) (M := M) (n := k) (q₀.2 - q.2) := by
        ext y; simp only [aff, coe_sub, coe_add, Pi.sub_apply, Pi.add_apply, clmComp_apply,
          const_apply', FunLike.coe_sub]; abel
      have hlin : p (clmComp (q₀.1 - q.1) f) ≤ ‖q₀.1 - q.1‖ * p f :=
        (finiteAtlasSeminorm_le_iff c K k le_rfl _ (mul_nonneg (norm_nonneg _)
          (apply_nonneg _ _))).mpr fun i m hm z hz ↦
          (norm_chartIteratedFDeriv_clmComp_le (q₀.1 - q.1) f (c i) m _ z).trans
            (mul_le_mul_of_nonneg_left ((finiteAtlasSeminorm_le_iff c K k le_rfl f
              (apply_nonneg _ _)).mp le_rfl i m hm z hz) (norm_nonneg _))
      have h1 : ‖q₀.1 - q.1‖ < ε / (p f + 1) := by
        rw [← dist_eq_norm, dist_comm]; exact (le_max_left _ _).trans_lt hq
      have h2 : ‖q₀.2 - q.2‖ < ε / (p f + 1) := by
        rw [← dist_eq_norm, dist_comm]; exact (le_max_right _ _).trans_lt hq
      have habs : |Φ q - Φ q₀| ≤ p ((g - aff q) - (g - aff q₀)) := by
        rw [abs_sub_le_iff]
        have ha := map_add_le_add p ((g - aff q) - (g - aff q₀)) (g - aff q₀)
        have hb := map_add_le_add p ((g - aff q₀) - (g - aff q)) (g - aff q)
        rw [sub_add_cancel] at ha; rw [sub_add_cancel, ← neg_sub (g - aff q), map_neg_eq_map] at hb
        exact ⟨by linarith, by linarith⟩
      rw [Real.dist_eq]
      exact (habs.trans <| by
          rw [hdiff]; exact (map_add_le_add p _ _).trans
            (add_le_add hlin (finiteAtlasSeminorm_const_le c K k le_rfl (q₀.2 - q.2)))).trans_lt <|
        (by nlinarith [apply_nonneg p f] : ‖q₀.1 - q.1‖ * p f + ‖q₀.2 - q.2‖ <
          (ε / (p f + 1)) * (p f + 1)).trans_eq (div_mul_cancel₀ _ hCp.ne')
    let S : Set (F →L[ℝ] F) := {L | ∀ v : F, ‖L v‖ = ‖v‖}
    have hS : IsCompact S := (isCompact_closedBall (0 : F →L[ℝ] F) 1).of_isClosed_subset
      (by rw [show S = ⋂ v : F, {L : F →L[ℝ] F | ‖L v‖ = ‖v‖} by ext L; simp [S]]
          exact isClosed_iInter fun v ↦ isClosed_eq
            (continuous_norm.comp (ContinuousLinearMap.apply ℝ F v).continuous) continuous_const)
      fun L hL ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v ↦ by rw [hL v, one_mul]
    let d₀ : ℝ := p (g - f); let R : ℝ := ‖g x₀‖ + ‖f x₀‖ + d₀ + 1
    have h10 : ((ContinuousLinearMap.id ℝ F, (0 : F)) : (F →L[ℝ] F) × F) ∈
        S ×ˢ Metric.closedBall (0 : F) R := ⟨fun _ ↦ rfl, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
      have : 0 ≤ d₀ := apply_nonneg p (g - f); positivity⟩
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
      (hS.prod (isCompact_closedBall (0 : F) R)).exists_isMinOn ⟨_, h10⟩ hΦ.continuousOn
    let A₀ : F ≃ₗᵢ[ℝ] F := (⟨q₀.1.toLinearMap, hq₀_mem.1⟩ : F →ₗᵢ[ℝ] F).toLinearIsometryEquiv rfl
    let φ₀ : F ≃ᵃⁱ[ℝ] F := A₀.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ q₀.2)
    refine ⟨φ₀, le_antisymm (rigidMotionOrbitalDist_le c K k f g φ₀) ?_⟩
    rw [show φ₀ • f = aff q₀ by
      ext y; simp only [smul_affineIsometryEquiv_apply, φ₀, AffineIsometryEquiv.coe_trans,
        Function.comp_apply, AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, A₀,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv, LinearIsometry.toLinearIsometryEquiv_apply,
        LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, aff, coe_add, Pi.add_apply,
        clmComp_apply, const_apply', add_comm]]
    refine le_ciInf fun φ ↦ ?_
    let q : (F →L[ℝ] F) × F := ((φ.linearIsometryEquiv : F →L[ℝ] F), φ 0)
    rw [show φ • f = aff q by ext y; simp [aff, q, affineIsometryEquiv_apply_eq φ (f y)]]
    by_cases hqB : q.2 ∈ Metric.closedBall (0 : F) R
    · exact hq₀_min ⟨fun v ↦ φ.linearIsometryEquiv.norm_map v, hqB⟩
    · have hgt : R < ‖q.2‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hqB
      have heval := norm_apply_le_finiteAtlasSeminorm hK k le_rfl (g - aff q) x₀
      have hdecomp : q.2 = (g x₀ - q.1 (f x₀)) - (g - aff q) x₀ := by
        simp only [aff, coe_sub, coe_add, Pi.sub_apply, Pi.add_apply, clmComp_apply,
          const_apply']; abel
      have htri : ‖q.2‖ ≤ ‖g x₀‖ + ‖f x₀‖ + ‖(g - aff q) x₀‖ := by
        have h1 := norm_sub_le (g x₀) (q.1 (f x₀))
        rw [show ‖q.1 (f x₀)‖ = ‖f x₀‖ from φ.linearIsometryEquiv.norm_map (f x₀)] at h1
        linarith [hdecomp ▸ norm_sub_le (g x₀ - q.1 (f x₀)) ((g - aff q) x₀)]
      have hmin : Φ q₀ ≤ d₀ := (hq₀_min h10).trans_eq <| by
        dsimp only [Φ, d₀]
        rw [show aff (ContinuousLinearMap.id ℝ F, (0 : F)) = f by ext y; simp [aff]]
      dsimp only [R] at hgt; linarith
  · refine ⟨1, ?_⟩
    have h1 : finiteAtlasSeminorm (F := F) c K k le_rfl (g - (1 : F ≃ᵃⁱ[ℝ] F) • f) = 0 := by
      rw [show g - (1 : F ≃ᵃⁱ[ℝ] F) • f = 0 by ext y; exact (hM ⟨y⟩).elim, map_zero]
    exact le_antisymm (rigidMotionOrbitalDist_le c K k f g 1)
      (h1.symm ▸ rigidMotionOrbitalDist_nonneg c K k f g)

/-- When `F` is finite-dimensional and `(c, K)` covers `M`, `rigidMotionOrbitalDist` vanishes iff
`g = φ • f` for some `φ : F ≃ᵃⁱ[ℝ] F`. -/
theorem rigidMotionOrbitalDist_eq_zero_iff [FiniteDimensional ℝ F]
    (hK : ∀ y, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨_, (extChartAt I (c i)).map_source hy⟩ : (extChartAt I (c i)).target) ∈ K i)
    (f g : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
    rigidMotionOrbitalDist c K k f g = 0 ↔ ∃ φ : F ≃ᵃⁱ[ℝ] F, g = φ • f := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ ↦ by
    rw [hφ, rigidMotionOrbitalDist_smul_right, rigidMotionOrbitalDist_self]⟩
  obtain ⟨φ, hφ⟩ := exists_rigidMotionOrbitalDist_eq c K k hK f g
  exact ⟨φ, sub_eq_zero.mp ((finiteAtlasSeminorm_eq_zero_iff hK k le_rfl _).mp (h ▸ hφ).symm)⟩
end FiniteAtlas
end RigidMotionAndAtlas
end ContMDiffMap

namespace TauCeti.SmoothEmbedding
section WeakWhitney
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}

/-- A smooth embedding is determined by its underlying `C^n` map. -/
theorem toContMDiffMap_injective :
    Function.Injective (toContMDiffMap : SmoothEmbedding I J n M N → C^n⟮I, M; J, N⟯) :=
  fun _ _ h ↦ SmoothEmbedding.ext fun x ↦ congrFun (congrArg DFunLike.coe h) x

variable [IsManifold I n M] [IsManifold J n N]

/-- The weak Whitney `C^n` subspace topology on `TauCeti.SmoothEmbedding`. -/
@[instance_reducible] def weakWhitneyTopology : TopologicalSpace (SmoothEmbedding I J n M N) :=
  TopologicalSpace.induced toContMDiffMap ContMDiffMap.manifoldWeakWhitneyTopology

/-- `toContMDiffMap` embeds `SmoothEmbedding` into `ContMDiffMap`. -/
theorem isEmbedding_toContMDiffMap :
    let _ := weakWhitneyTopology (I := I) (J := J) (n := n) (M := M) (N := N)
    IsEmbedding (toContMDiffMap : SmoothEmbedding I J n M N → C^n⟮I, M; J, N⟯) := by
  let _ := weakWhitneyTopology (I := I) (J := J) (n := n) (M := M) (N := N)
  exact toContMDiffMap_injective.isEmbedding_induced

/-- `toContMDiffMap` is continuous for `weakWhitneyTopology`. -/
theorem continuous_toContMDiffMap :
    let _ := weakWhitneyTopology (I := I) (J := J) (n := n) (M := M) (N := N)
    Continuous (toContMDiffMap : SmoothEmbedding I J n M N → C^n⟮I, M; J, N⟯) := by
  let _ := weakWhitneyTopology (I := I) (J := J) (n := n) (M := M) (N := N)
  exact (isEmbedding_toContMDiffMap (I := I) (J := J) (n := n) (M := M) (N := N)).continuous

/-- Continuity into `weakWhitneyTopology` is continuity of the underlying `ContMDiffMap` family. -/
theorem continuous_weakWhitney_iff {P : Type*} [TopologicalSpace P]
    {f : P → SmoothEmbedding I J n M N} :
    let _ := weakWhitneyTopology (I := I) (J := J) (n := n) (M := M) (N := N)
    Continuous f ↔ Continuous (fun p ↦ (f p).toContMDiffMap) := by
  let _ := weakWhitneyTopology (I := I) (J := J) (n := n) (M := M) (N := N)
  exact (isEmbedding_toContMDiffMap (I := I) (J := J) (n := n) (M := M) (N := N)).continuous_iff
end WeakWhitney

section RigidMotionQuotientSection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Left action of `F ≃ᵃⁱ[ℝ] F` on bundled smooth embeddings into `F` by postcomposition. -/
instance instMulActionAffineIsometryEquiv :
    MulAction (F ≃ᵃⁱ[ℝ] F) (SmoothEmbedding I 𝓘(ℝ, F) n M F) where
  smul φ ι :=
    { toContMDiffMap := φ • ι.toContMDiffMap
      isSmoothEmbedding_toFun := by
        rw [show ⇑(φ • ι.toContMDiffMap) = ⇑(φ.toDiffeomorph n) ∘ ⇑ι from
          funext fun x ↦ by simp [Function.comp_apply]]
        exact TauCeti.isSmoothEmbedding_diffeomorph_comp ι.isSmoothEmbedding (φ.toDiffeomorph n) }
  one_smul ι := toContMDiffMap_injective (one_smul _ ι.toContMDiffMap)
  mul_smul φ₁ φ₂ ι := toContMDiffMap_injective (mul_smul φ₁ φ₂ ι.toContMDiffMap)

@[simp] theorem smul_affineIsometryEquiv_apply (φ : F ≃ᵃⁱ[ℝ] F)
    (ι : SmoothEmbedding I 𝓘(ℝ, F) n M F) (x : M) : (φ • ι) x = φ (ι x) := by
  change (φ • ι.toContMDiffMap) x = φ (ι x); simp

@[simp] theorem toContMDiffMap_smul_affineIsometryEquiv (φ : F ≃ᵃⁱ[ℝ] F)
    (ι : SmoothEmbedding I 𝓘(ℝ, F) n M F) : (φ • ι).toContMDiffMap = φ • ι.toContMDiffMap := rfl

/-- Every fixed affine isometry acts continuously on `SmoothEmbedding` in `weakWhitneyTopology`. -/
theorem continuousConstSMul_affineIsometryEquiv [IsManifold I n M] :
    let _ := weakWhitneyTopology (I := I) (J := 𝓘(ℝ, F)) (n := n) (M := M) (N := F)
    ContinuousConstSMul (F ≃ᵃⁱ[ℝ] F) (SmoothEmbedding I 𝓘(ℝ, F) n M F) := by
  let _ := weakWhitneyTopology (I := I) (J := 𝓘(ℝ, F)) (n := n) (M := M) (N := F)
  let _ := ContMDiffMap.continuousConstSMul_affineIsometryEquiv (I := I) (M := M) (F := F) (n := n)
  exact ⟨fun φ ↦ (continuous_weakWhitney_iff (I := I) (J := 𝓘(ℝ, F)) (n := n)).mpr
    ((continuous_const_smul φ).comp
      (continuous_toContMDiffMap (I := I) (J := 𝓘(ℝ, F)) (n := n) (M := M) (N := F)))⟩

variable (I n M F) in
/-- Rigid-motion equivalence relation on `C^n` smooth embeddings `M → F`. -/
def rigidMotionSetoid : Setoid (SmoothEmbedding I 𝓘(ℝ, F) n M F) where
  r ι₁ ι₂ := ∃ φ : F ≃ᵃⁱ[ℝ] F, ι₂ = φ • ι₁
  iseqv :=
    { refl := fun ι ↦ ⟨1, (one_smul _ ι).symm⟩
      symm := by rintro ι₁ ι₂ ⟨φ, rfl⟩; exact ⟨φ⁻¹, (inv_smul_smul φ ι₁).symm⟩
      trans := by rintro ι₁ ι₂ ι₃ ⟨φ₁, rfl⟩ ⟨φ₂, rfl⟩; exact ⟨φ₂ * φ₁, (mul_smul φ₂ φ₁ ι₁).symm⟩ }

theorem rigidMotionSetoid_def (ι₁ ι₂ : SmoothEmbedding I 𝓘(ℝ, F) n M F) :
    (rigidMotionSetoid I n M F).r ι₁ ι₂ ↔ ∃ φ : F ≃ᵃⁱ[ℝ] F, ι₂ = φ • ι₁ := by
  change @HasEquiv.Equiv _ (@instHasEquivOfSetoid _ (rigidMotionSetoid I n M F)) ι₁ ι₂ ↔ _
  rw [rigidMotionSetoid]; rfl

@[simp] theorem rigidMotionSetoid_iff (ι₁ ι₂ : SmoothEmbedding I 𝓘(ℝ, F) n M F) :
    (rigidMotionSetoid I n M F).r ι₁ ι₂ ↔ ∃ φ : F ≃ᵃⁱ[ℝ] F, ∀ x : M, ι₂ x = φ (ι₁ x) := by
  rw [rigidMotionSetoid_def]
  exact ⟨fun ⟨φ, h⟩ ↦ ⟨φ, fun x ↦ by rw [h, smul_affineIsometryEquiv_apply]⟩,
    fun ⟨φ, h⟩ ↦ ⟨φ, SmoothEmbedding.ext h⟩⟩

/-- Linear-plus-translation characterization of rigid-motion equivalence of smooth embeddings. -/
theorem rigidMotionSetoid_iff_linearIsometryEquiv (ι₁ ι₂ : SmoothEmbedding I 𝓘(ℝ, F) n M F) :
    (rigidMotionSetoid I n M F).r ι₁ ι₂ ↔
      ∃ (A : F ≃ₗᵢ[ℝ] F) (b : F), ∀ x : M, ι₂ x = A (ι₁ x) + b := by
  rw [rigidMotionSetoid_iff]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.linearIsometryEquiv, φ 0, fun x ↦
      (hφ x).trans (affineIsometryEquiv_apply_eq φ _)⟩,
    fun ⟨A, b, h⟩ ↦ ⟨A.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ b), fun x ↦ ?_⟩⟩
  simpa [vadd_eq_add, add_comm] using h x

variable (I n M F) in
/-- The quotient of `C^n` smooth embeddings `M → F` modulo ambient rigid motions `F ≃ᵃⁱ[ℝ] F`. -/
abbrev RigidMotionQuotient : Type _ := Quotient (rigidMotionSetoid I n M F)

theorem rigidMotionQuotient_mk_eq_iff (ι₁ ι₂ : SmoothEmbedding I 𝓘(ℝ, F) n M F) :
    (Quotient.mk (rigidMotionSetoid I n M F) ι₁ : RigidMotionQuotient I n M F) =
        Quotient.mk (rigidMotionSetoid I n M F) ι₂ ↔
      ∃ φ : F ≃ᵃⁱ[ℝ] F, ∀ x : M, ι₂ x = φ (ι₁ x) := by rw [Quotient.eq, rigidMotionSetoid_iff]

@[simp] theorem rigidMotionQuotient_mk_smul (φ : F ≃ᵃⁱ[ℝ] F) (ι : SmoothEmbedding I 𝓘(ℝ, F) n M F) :
    (Quotient.mk (rigidMotionSetoid I n M F) (φ • ι) : RigidMotionQuotient I n M F) =
      Quotient.mk (rigidMotionSetoid I n M F) ι :=
  (Quotient.sound ((rigidMotionSetoid_def ι (φ • ι)).mpr ⟨φ, rfl⟩)).symm

variable (I n M F) in
/-- The quotient topology on `RigidMotionQuotient` induced from `weakWhitneyTopology`. -/
@[instance_reducible] def rigidMotionQuotientTopology [IsManifold I n M] :
    TopologicalSpace (RigidMotionQuotient I n M F) :=
  @instTopologicalSpaceQuotient _ (rigidMotionSetoid I n M F)
    (weakWhitneyTopology (I := I) (J := 𝓘(ℝ, F)) (n := n) (M := M) (N := F))

/-- The quotient projection `SmoothEmbedding → RigidMotionQuotient` is an open quotient map. -/
theorem isOpenQuotientMap_rigidMotionQuotient_mk [IsManifold I n M] :
    let _ := weakWhitneyTopology (I := I) (J := 𝓘(ℝ, F)) (n := n) (M := M) (N := F)
    let _ := rigidMotionQuotientTopology I n M F
    IsOpenQuotientMap (Quotient.mk (rigidMotionSetoid I n M F)) := by
  let _ := weakWhitneyTopology (I := I) (J := 𝓘(ℝ, F)) (n := n) (M := M) (N := F)
  let _ : Setoid (SmoothEmbedding I 𝓘(ℝ, F) n M F) := rigidMotionSetoid I n M F
  let _ := rigidMotionQuotientTopology I n M F
  let _ := continuousConstSMul_affineIsometryEquiv (I := I) (M := M) (F := F) (n := n)
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, fun U hU ↦ ?_⟩
  rw [isOpen_coinduced, show Quotient.mk' ⁻¹' (Quotient.mk (rigidMotionSetoid I n M F) '' U) =
      ⋃ φ : F ≃ᵃⁱ[ℝ] F, (fun ι : SmoothEmbedding I 𝓘(ℝ, F) n M F ↦ φ⁻¹ • ι) ⁻¹' U by
    ext ι
    change Quotient.mk (rigidMotionSetoid I n M F) ι ∈
      Quotient.mk (rigidMotionSetoid I n M F) '' U ↔ _
    simp only [mem_image, mem_iUnion, mem_preimage, rigidMotionQuotient_mk_eq_iff]
    exact ⟨fun ⟨κ, hκ, φ, hφ⟩ ↦
        ⟨φ, by rwa [show φ⁻¹ • ι = κ from SmoothEmbedding.ext fun x ↦ by simp [hφ x]]⟩,
      fun ⟨φ, hφ⟩ ↦ ⟨φ⁻¹ • ι, hφ, φ, fun x ↦ by simp⟩⟩]
  exact isOpen_iUnion fun φ ↦ hU.preimage (continuous_const_smul φ⁻¹)

section RigidMotionMetric
variable {ι_cov : Type*} [Fintype ι_cov]
  (c : ι_cov → M) (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)
  (k : ℕ) [IsManifold I k M]

/-- Quotient `C^k` distance on `RigidMotionQuotient I k M F` from a finite chart atlas `(c, K)`. -/
def rigidMotionQuotientDist : RigidMotionQuotient I k M F → RigidMotionQuotient I k M F → ℝ :=
  Quotient.lift₂
    (fun ι₁ ι₂ ↦ ContMDiffMap.rigidMotionOrbitalDist c K k ι₁.toContMDiffMap ι₂.toContMDiffMap)
    fun ι₁ ι₂ _ _ h₁ h₂ ↦ by
      obtain ⟨φ₁, rfl⟩ := (rigidMotionSetoid_def ι₁ _).mp h₁
      obtain ⟨φ₂, rfl⟩ := (rigidMotionSetoid_def ι₂ _).mp h₂; simp

@[simp] theorem rigidMotionQuotientDist_mk (ι₁ ι₂ : SmoothEmbedding I 𝓘(ℝ, F) k M F) :
    rigidMotionQuotientDist c K k (Quotient.mk (rigidMotionSetoid I k M F) ι₁)
        (Quotient.mk (rigidMotionSetoid I k M F) ι₂) =
      ContMDiffMap.rigidMotionOrbitalDist c K k ι₁.toContMDiffMap ι₂.toContMDiffMap := by
  rw [rigidMotionQuotientDist]; rfl

/-- Nonnegativity of `rigidMotionQuotientDist`. -/
theorem rigidMotionQuotientDist_nonneg (q₁ q₂ : RigidMotionQuotient I k M F) :
    0 ≤ rigidMotionQuotientDist c K k q₁ q₂ :=
  Quotient.inductionOn₂ q₁ q₂ fun ι₁ ι₂ ↦
    ContMDiffMap.rigidMotionOrbitalDist_nonneg c K k ι₁.toContMDiffMap ι₂.toContMDiffMap

@[simp] theorem rigidMotionQuotientDist_self (q : RigidMotionQuotient I k M F) :
    rigidMotionQuotientDist c K k q q = 0 :=
  Quotient.inductionOn q fun ι ↦ ContMDiffMap.rigidMotionOrbitalDist_self c K k ι.toContMDiffMap

/-- Symmetry of `rigidMotionQuotientDist`. -/
theorem rigidMotionQuotientDist_comm (q₁ q₂ : RigidMotionQuotient I k M F) :
    rigidMotionQuotientDist c K k q₁ q₂ = rigidMotionQuotientDist c K k q₂ q₁ :=
  Quotient.inductionOn₂ q₁ q₂ fun ι₁ ι₂ ↦
    ContMDiffMap.rigidMotionOrbitalDist_comm c K k ι₁.toContMDiffMap ι₂.toContMDiffMap

/-- Triangle inequality for `rigidMotionQuotientDist`. -/
theorem rigidMotionQuotientDist_triangle (q₁ q₂ q₃ : RigidMotionQuotient I k M F) :
    rigidMotionQuotientDist c K k q₁ q₃ ≤
      rigidMotionQuotientDist c K k q₁ q₂ + rigidMotionQuotientDist c K k q₂ q₃ :=
  Quotient.inductionOn₃ q₁ q₂ q₃ fun ι₁ ι₂ ι₃ ↦ ContMDiffMap.rigidMotionOrbitalDist_triangle c K k
    ι₁.toContMDiffMap ι₂.toContMDiffMap ι₃.toContMDiffMap

/-- When `F` is finite-dimensional and `(c, K)` covers `M`, `rigidMotionQuotientDist` separates
points of `RigidMotionQuotient`. -/
theorem rigidMotionQuotientDist_eq_zero_iff [FiniteDimensional ℝ F]
    (hK : ∀ y, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨_, (extChartAt I (c i)).map_source hy⟩ : (extChartAt I (c i)).target) ∈ K i)
    {q₁ q₂ : RigidMotionQuotient I k M F} : rigidMotionQuotientDist c K k q₁ q₂ = 0 ↔ q₁ = q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun ι₁ ι₂ ↦ ?_
  rw [rigidMotionQuotientDist_mk, ContMDiffMap.rigidMotionOrbitalDist_eq_zero_iff c K k hK,
    rigidMotionQuotient_mk_eq_iff]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, fun x ↦ congrFun (congrArg DFunLike.coe hφ) x⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨φ, ContMDiffMap.ext hφ⟩⟩

private theorem rigidMotionQuotientTopology_eq_metricTopology
    (hK : ∀ y, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨_, (extChartAt I (c i)).map_source hy⟩ : (extChartAt I (c i)).target) ∈
        interior (K i : Set _))
    (m : MetricSpace (RigidMotionQuotient I k M F))
    (hdist : ∀ q₁ q₂, @dist _ m.toDist q₁ q₂ = rigidMotionQuotientDist c K k q₁ q₂) :
    rigidMotionQuotientTopology I k M F = m.toUniformSpace.toTopologicalSpace := by
  let _ := ContMDiffMap.finiteAtlasNormedAddCommGroup (I := I) (M := M) (F := F) (c := c) (K := K)
    k hK
  let _ := weakWhitneyTopology (I := I) (J := 𝓘(ℝ, F)) (n := k) (M := M) (N := F)
  let _ : Setoid (SmoothEmbedding I 𝓘(ℝ, F) k M F) := rigidMotionSetoid I k M F
  let _ := rigidMotionQuotientTopology I k M F
  let proj := Quotient.mk (rigidMotionSetoid I k M F)
  have hisInd : IsInducing
      (toContMDiffMap : SmoothEmbedding I 𝓘(ℝ, F) k M F → C^k⟮I, M; 𝓘(ℝ, F), F⟯) :=
    (isEmbedding_toContMDiffMap (I := I) (J := 𝓘(ℝ, F)) (n := k) (M := M) (N := F)).isInducing
  ext U
  have hmet_open : IsOpen[m.toUniformSpace.toTopologicalSpace] U ↔
      ∀ q ∈ U, ∃ ε > 0, ∀ q', rigidMotionQuotientDist c K k q q' < ε → q' ∈ U := by
    let _ := m; rw [Metric.isOpen_iff]
    refine forall₂_congr fun q _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
    simp only [Set.subset_def, Metric.mem_ball, hdist, rigidMotionQuotientDist_comm]
  rw [hmet_open]; change IsOpen (proj ⁻¹' U) ↔ _
  have hnorm_open : IsOpen (proj ⁻¹' U) ↔
      ∀ ι : SmoothEmbedding I 𝓘(ℝ, F) k M F, proj ι ∈ U → ∃ ε > 0,
        ∀ κ : SmoothEmbedding I 𝓘(ℝ, F) k M F,
          ContMDiffMap.finiteAtlasSeminorm (F := F) c K k le_rfl
            (κ.toContMDiffMap - ι.toContMDiffMap) < ε → proj κ ∈ U := by
    refine ⟨fun hV ι hι ↦ ?_, fun h ↦ isOpen_iff_mem_nhds.mpr fun ι hι ↦ ?_⟩
    · obtain ⟨W, hW, hpre⟩ := hisInd.isOpen_iff.mp hV
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW ι.toContMDiffMap
        (show ι ∈ toContMDiffMap ⁻¹' W from hpre.symm ▸ hι)
      refine ⟨ε, hε, fun κ hκ ↦ show κ ∈ proj ⁻¹' U from hpre ▸ hball ?_⟩
      rwa [Metric.mem_ball, dist_eq_norm, ContMDiffMap.norm_finiteAtlas]
    · obtain ⟨ε, hε, hball⟩ := h ι hι; rw [hisInd.nhds_eq_comap]
      refine Filter.mem_comap.mpr ⟨Metric.ball ι.toContMDiffMap ε, Metric.ball_mem_nhds _ hε,
        fun κ (hκ : dist κ.toContMDiffMap ι.toContMDiffMap < ε) ↦ ?_⟩
      rw [dist_eq_norm, ContMDiffMap.norm_finiteAtlas] at hκ; exact hball κ hκ
  rw [hnorm_open]; constructor
  · intro h q hq; refine Quotient.inductionOn q (fun ι hι ↦ ?_) hq
    obtain ⟨ε, hε, hball⟩ := h ι hι
    refine ⟨ε, hε, fun q' hq' ↦ Quotient.inductionOn q' (fun κ hκ ↦ ?_) hq'⟩
    rw [rigidMotionQuotientDist_mk, ContMDiffMap.rigidMotionOrbitalDist_def] at hκ
    obtain ⟨φ, hφ⟩ := (ciInf_lt_iff ⟨0, by rintro _ ⟨ψ, rfl⟩; exact apply_nonneg _ _⟩).mp hκ
    have hκ' : ContMDiffMap.finiteAtlasSeminorm (F := F) c K k le_rfl
        ((φ⁻¹ • κ).toContMDiffMap - ι.toContMDiffMap) < ε := by
      rwa [show (φ⁻¹ • κ).toContMDiffMap - ι.toContMDiffMap =
          φ⁻¹ • κ.toContMDiffMap - φ⁻¹ • (φ • ι.toContMDiffMap) by
            rw [toContMDiffMap_smul_affineIsometryEquiv, inv_smul_smul],
        ContMDiffMap.finiteAtlasSeminorm_smul_sub_smul]
    simpa only [proj, rigidMotionQuotient_mk_smul] using hball (φ⁻¹ • κ) hκ'
  · intro h ι hι; obtain ⟨ε, hε, hball⟩ := h (proj ι) hι
    refine ⟨ε, hε, fun κ hκ ↦ hball (proj κ) ?_⟩
    rw [rigidMotionQuotientDist_mk]
    exact (ContMDiffMap.rigidMotionOrbitalDist_le c K k _ _ 1).trans_lt (by rwa [one_smul])

/-- **Quotient metric on `RigidMotionQuotient`** inducing `rigidMotionQuotientTopology`. -/
@[instance_reducible] def rigidMotionQuotientMetricSpace [FiniteDimensional ℝ F]
    (hK : ∀ y, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨_, (extChartAt I (c i)).map_source hy⟩ : (extChartAt I (c i)).target) ∈
        interior (K i : Set _)) :
    MetricSpace (RigidMotionQuotient I k M F) :=
  let hK_mem : ∀ y, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨_, (extChartAt I (c i)).map_source hy⟩ : (extChartAt I (c i)).target) ∈ K i :=
    fun y ↦ (hK y).imp fun _ ⟨hy, hyK⟩ ↦ ⟨hy, interior_subset hyK⟩
  let m : MetricSpace (RigidMotionQuotient I k M F) :=
    { dist := rigidMotionQuotientDist c K k
      dist_self := rigidMotionQuotientDist_self c K k
      dist_comm := rigidMotionQuotientDist_comm c K k
      dist_triangle := rigidMotionQuotientDist_triangle c K k
      eq_of_dist_eq_zero := fun h ↦ (rigidMotionQuotientDist_eq_zero_iff c K k hK_mem).mp h }
  let _ := rigidMotionQuotientTopology I k M F
  m.replaceTopology (rigidMotionQuotientTopology_eq_metricTopology c K k hK m fun _ _ ↦ rfl)

@[simp] theorem rigidMotionQuotientMetricSpace_dist [FiniteDimensional ℝ F]
    (hK : ∀ y, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨_, (extChartAt I (c i)).map_source hy⟩ : (extChartAt I (c i)).target) ∈
        interior (K i : Set _))
    (q₁ q₂ : RigidMotionQuotient I k M F) :
    @dist _ (rigidMotionQuotientMetricSpace c K k hK).toDist q₁ q₂ =
      rigidMotionQuotientDist c K k q₁ q₂ := by rw [rigidMotionQuotientMetricSpace]; rfl

/-- The quotient metric induces `rigidMotionQuotientTopology`. -/
theorem rigidMotionQuotientMetricSpace_toTopologicalSpace [FiniteDimensional ℝ F]
    (hK : ∀ y, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨_, (extChartAt I (c i)).map_source hy⟩ : (extChartAt I (c i)).target) ∈
        interior (K i : Set _)) :
    (rigidMotionQuotientMetricSpace c K k hK).toUniformSpace.toTopologicalSpace =
      rigidMotionQuotientTopology I k M F := by rw [rigidMotionQuotientMetricSpace]; rfl
end RigidMotionMetric

/-- Pairwise ambient chord distance on `M`, well-defined on `RigidMotionQuotient`. -/
def RigidMotionQuotient.chordDist (q : RigidMotionQuotient I n M F) (x y : M) : ℝ :=
  Quotient.liftOn q (fun ι ↦ dist (ι x) (ι y)) fun ι₁ ι₂ h ↦ by
    obtain ⟨φ, rfl⟩ := (rigidMotionSetoid_def ι₁ ι₂).mp h; exact (φ.dist_map (ι₁ x) (ι₁ y)).symm

@[simp] theorem RigidMotionQuotient.chordDist_mk (ι : SmoothEmbedding I 𝓘(ℝ, F) n M F) (x y : M) :
    RigidMotionQuotient.chordDist (Quotient.mk (rigidMotionSetoid I n M F) ι) x y =
      dist (ι x) (ι y) := by rw [RigidMotionQuotient.chordDist]; rfl

/-- In a finite-dimensional real inner product space, chord distances separate quotient classes. -/
theorem RigidMotionQuotient.chordDist_eq_iff {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] (q₁ q₂ : RigidMotionQuotient I n M F') :
    q₁.chordDist = q₂.chordDist ↔ q₁ = q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun ι₁ ι₂ ↦ ?_
  rw [rigidMotionQuotient_mk_eq_iff, ← TauCeti.forall_dist_eq_iff_exists_affineIsometryEquiv]
  exact ⟨fun h x y ↦ congrFun (congrFun h x) y, fun h ↦ funext fun x ↦ funext fun y ↦ h x y⟩

/-- Pairwise chord distances are 2-Lipschitz in the finite-atlas quotient `C^k` distance. -/
theorem RigidMotionQuotient.abs_chordDist_sub_le {ι_cov : Type*} [Fintype ι_cov]
    (c : ι_cov → M) (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)
    (hK : ∀ y, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨_, (extChartAt I (c i)).map_source hy⟩ : (extChartAt I (c i)).target) ∈ K i)
    (k : ℕ) [IsManifold I k M] (q₁ q₂ : RigidMotionQuotient I k M F) (x y : M) :
    |q₂.chordDist x y - q₁.chordDist x y| ≤ 2 * rigidMotionQuotientDist c K k q₁ q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun ι₁ ι₂ ↦ ?_
  rw [chordDist_mk, chordDist_mk, rigidMotionQuotientDist_mk,
    ContMDiffMap.rigidMotionOrbitalDist_def]
  have hle (φ : F ≃ᵃⁱ[ℝ] F) : |dist (ι₂ x) (ι₂ y) - dist (ι₁ x) (ι₁ y)| / 2 ≤
      ContMDiffMap.finiteAtlasSeminorm (F := F) c K k le_rfl
        (ι₂.toContMDiffMap - φ • ι₁.toContMDiffMap) := by
    have htri : |dist (ι₂ x) (ι₂ y) - dist (φ (ι₁ x)) (φ (ι₁ y))| ≤
        dist (ι₂ x) (φ (ι₁ x)) + dist (ι₂ y) (φ (ι₁ y)) := by
      rw [abs_sub_le_iff]
      have h1 := dist_triangle4 (ι₂ x) (φ (ι₁ x)) (φ (ι₁ y)) (ι₂ y)
      have h2 := dist_triangle4 (φ (ι₁ x)) (ι₂ x) (ι₂ y) (φ (ι₁ y))
      rw [dist_comm (φ (ι₁ y)) (ι₂ y)] at h1; rw [dist_comm (φ (ι₁ x)) (ι₂ x)] at h2
      exact ⟨by linarith, by linarith⟩
    rw [φ.dist_map] at htri
    have hx := ContMDiffMap.norm_apply_le_finiteAtlasSeminorm hK k le_rfl
      (ι₂.toContMDiffMap - φ • ι₁.toContMDiffMap) x
    have hy := ContMDiffMap.norm_apply_le_finiteAtlasSeminorm hK k le_rfl
      (ι₂.toContMDiffMap - φ • ι₁.toContMDiffMap) y
    simp only [ContMDiffMap.coe_sub, Pi.sub_apply, coe_toContMDiffMap,
      ContMDiffMap.smul_affineIsometryEquiv_apply, ← dist_eq_norm] at hx hy; linarith
  linarith [le_ciInf hle]

/-- On a compact manifold modelled on a locally compact space, convergence in `RigidMotionQuotient`
implies uniform convergence of pairwise ambient chord distances on `M × M`. -/
theorem RigidMotionQuotient.tendstoUniformly_chordDist
    [CompactSpace M] [LocallyCompactSpace H] {k : ℕ} [IsManifold I k M]
    {α : Type*} {l : Filter α}
    {q : α → RigidMotionQuotient I k M F} {q₀ : RigidMotionQuotient I k M F}
    (hq : let _ := rigidMotionQuotientTopology I k M F; Tendsto q l (𝓝 q₀)) :
    TendstoUniformly (fun a (p : M × M) ↦ (q a).chordDist p.1 p.2)
      (fun p : M × M ↦ q₀.chordDist p.1 p.2) l := by
  let _ := weakWhitneyTopology (I := I) (J := 𝓘(ℝ, F)) (n := k) (M := M) (N := F)
  let _ : Setoid (SmoothEmbedding I 𝓘(ℝ, F) k M F) := rigidMotionSetoid I k M F
  let _ := rigidMotionQuotientTopology I k M F
  obtain ⟨N, c, K, hK⟩ := TauCeti.exists_finite_compact_chart_cover (I := I) (M := M)
  have hK_mem : ∀ y, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨_, (extChartAt I (c i)).map_source hy⟩ : (extChartAt I (c i)).target) ∈ K i :=
    fun y ↦ (hK y).imp fun _ ⟨hy, hyK⟩ ↦ ⟨hy, interior_subset hyK⟩
  let _ := ContMDiffMap.finiteAtlasNormedAddCommGroup (I := I) (M := M) (F := F) (c := c) (K := K)
    k hK
  rw [Metric.tendstoUniformly_iff]; intro ε hε; obtain ⟨ι₀, rfl⟩ := Quotient.exists_rep q₀
  let proj := Quotient.mk (rigidMotionSetoid I k M F)
  let U : Set (RigidMotionQuotient I k M F) :=
    {q' | rigidMotionQuotientDist c K k (proj ι₀) q' < ε / 2}
  have hU_open : IsOpen U := by
    rw [isOpen_coinduced, show Quotient.mk' ⁻¹' U =
        ⋃ φ : F ≃ᵃⁱ[ℝ] F, toContMDiffMap ⁻¹' Metric.ball (φ • ι₀.toContMDiffMap) (ε / 2) by
      ext κ; change rigidMotionQuotientDist c K k (proj ι₀) (proj κ) < ε / 2 ↔ _
      simp only [proj, rigidMotionQuotientDist_mk, ContMDiffMap.rigidMotionOrbitalDist_def,
        mem_iUnion, mem_preimage, Metric.mem_ball, dist_eq_norm]
      exact ciInf_lt_iff ⟨0, by rintro _ ⟨φ, rfl⟩; exact apply_nonneg _ _⟩]
    exact isOpen_iUnion fun φ ↦ Metric.isOpen_ball.preimage
      (continuous_toContMDiffMap (I := I) (J := 𝓘(ℝ, F)) (n := k) (M := M) (N := F))
  filter_upwards [hq (hU_open.mem_nhds (by simp [U, proj, hε]))] with a ha p
  rw [Real.dist_eq, abs_sub_comm]
  have hbound := RigidMotionQuotient.abs_chordDist_sub_le c K hK_mem k (proj ι₀) (q a) p.1 p.2
  have ha' : rigidMotionQuotientDist c K k (proj ι₀) (q a) < ε / 2 := ha; linarith
end RigidMotionQuotientSection

section InducedMetricContinuity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Rigid motions preserve the induced Riemannian metric of a smooth embedding. -/
@[simp] theorem inducedMetric_smul [FiniteDimensional ℝ E] [IsManifold I 1 M] {n : ℕ∞ω}
    (φ : F ≃ᵃⁱ[ℝ] F) (ι : SmoothEmbedding I 𝓘(ℝ, F) (n + 1) M F) :
    (φ • ι).inducedMetric = ι.inducedMetric := by
  ext x v w; simp only [inducedMetric_inner]
  let L : F →L[ℝ] F := φ.linearIsometryEquiv
  have hmd : MDifferentiableAt I 𝓘(ℝ, F) (ι : M → F) x :=
    (ι.contMDiff x).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) L (ι x) :=
    ((ContinuousLinearMap.contDiff (n := ω) L).contMDiff.mdifferentiable (by simp)) (ι x)
  have hmv : mvfderiv I (⇑(φ • ι)) x = L.comp (mvfderiv I (ι : M → F) x) := by
    rw [show (⇑(φ • ι) : M → F) = fun y ↦ (L ∘ (ι : M → F)) y + φ 0 from
        funext fun y ↦ affineIsometryEquiv_apply_eq φ (ι y),
      mvfderiv_fun_add (hL.comp x hmd) mdifferentiableAt_const, mvfderiv_const, add_zero,
      mvfderiv_comp x hL hmd, mvfderiv_eq_fderiv, L.fderiv]; rfl
  rw [hmv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact φ.linearIsometryEquiv.inner_map_map _ _

/-- The `C^n` Riemannian metric induced by a class in `RigidMotionQuotient I (n + 1) M F`. -/
def RigidMotionQuotient.inducedMetric [FiniteDimensional ℝ E] [IsManifold I 1 M] {n : ℕ∞ω}
    (q : RigidMotionQuotient I (n + 1) M F) :
    ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) :=
  Quotient.liftOn q (fun ι ↦ ι.inducedMetric) fun ι₁ ι₂ h ↦ by
    obtain ⟨φ, rfl⟩ := (rigidMotionSetoid_def ι₁ ι₂).mp h; exact (inducedMetric_smul φ ι₁).symm

@[simp] theorem RigidMotionQuotient.inducedMetric_mk [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {n : ℕ∞ω} (ι : SmoothEmbedding I 𝓘(ℝ, F) (n + 1) M F) :
    RigidMotionQuotient.inducedMetric (Quotient.mk (rigidMotionSetoid I (n + 1) M F) ι) =
      ι.inducedMetric := by rw [RigidMotionQuotient.inducedMetric]; rfl

private def innerBilinearPullback :
    (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun A₁ ↦
        { toFun := fun A₂ ↦ (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).bilinearComp A₁ A₂
          map_add' := fun _ _ ↦ by ext u w; simp [inner_add_right]
          map_smul' := fun _ _ ↦ by ext u w; simp }
      map_add' := fun _ _ ↦ by ext A₂ u w; simp
      map_smul' := fun _ _ ↦ by ext A₂ u w; simp }
    1 fun A₁ A₂ ↦ by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      exact (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul (A₁.le_opNorm u) (A₂.le_opNorm w) (norm_nonneg _) (by positivity)).trans_eq
          (by ring)

private def chartGramMap [I.Boundaryless] {n : ℕ} [IsManifold I ((n : ℕ∞ω) + 1) M] (x₀ : M)
    (f : C^((n : ℕ∞ω) + 1)⟮I, M; 𝓘(ℝ, F), F⟯) :
    C^(n : ℕ∞ω)⟮𝓘(ℝ, E), extChartTargetOpens I x₀;
      𝓘(ℝ, TauCeti.symmetricBilinearMaps ℝ E ℝ), TauCeti.symmetricBilinearMaps ℝ E ℝ⟯ := by
  let s := (extChartAt I x₀).target
  let Df : E → E →L[ℝ] F := fderivWithin ℝ (f ∘ (extChartAt I x₀).symm) s
  have hDf : ContDiffOn ℝ (n : ℕ∞ω) Df s :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn.fderivWithin
      (uniqueDiffOn_extChartAt_target x₀) le_rfl
  have hbil : ContDiffOn ℝ (n : ℕ∞ω) (fun z ↦ innerBilinearPullback (Df z) (Df z)) s :=
    ((ContinuousLinearMap.contDiff (innerBilinearPullback (E := E) (F := F))).comp_contDiffOn
      hDf).clm_apply hDf
  have hsym : ContDiffOn ℝ (n : ℕ∞ω) (fun y : E ↦ (⟨innerBilinearPullback (Df y) (Df y),
        (TauCeti.mem_symmetricBilinearMaps ℝ E ℝ _).mpr fun _ _ ↦ real_inner_comm _ _⟩ :
      TauCeti.symmetricBilinearMaps ℝ E ℝ)) s :=
    ((ContinuousLinearMap.symmetrizeBilinear (𝕜 := ℝ) (V := E)
      (G := ℝ)).contDiff.comp_contDiffOn hbil).congr fun y _ ↦
        (ContinuousLinearMap.symmetrizeBilinear_coe _).symm
  exact ⟨fun z ↦ ⟨innerBilinearPullback (Df z) (Df z),
      (TauCeti.mem_symmetricBilinearMaps ℝ E ℝ _).mpr fun _ _ ↦ real_inner_comm _ _⟩,
    hsym.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun z ↦
      TauCeti.mem_extChartTargetOpens.mp z.2⟩

private theorem norm_iteratedFDerivWithin_bilinear_le_two_pow
    {n m : ℕ} {s : Set E} {z : E} (hs : UniqueDiffOn ℝ s) (hz : z ∈ s) (hm : (m : ℕ∞ω) ≤ n)
    {g₁ g₂ : E → E →L[ℝ] F} (hg₁ : ContDiffOn ℝ (n : ℕ∞ω) g₁ s)
    (hg₂ : ContDiffOn ℝ (n : ℕ∞ω) g₂ s) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (h1 : ∀ j ≤ m, ‖iteratedFDerivWithin ℝ j g₁ s z‖ ≤ C₁)
    (h2 : ∀ j ≤ m, ‖iteratedFDerivWithin ℝ j g₂ s z‖ ≤ C₂) :
    ‖iteratedFDerivWithin ℝ m (fun y ↦ innerBilinearPullback (g₁ y) (g₂ y)) s z‖ ≤
      ‖innerBilinearPullback (E := E) (F := F)‖ * ((2 : ℝ) ^ m * (C₁ * C₂)) := by
  refine ((innerBilinearPullback (E := E) (F := F)).norm_iteratedFDerivWithin_le_of_bilinear
    hg₁ hg₂ hs hz hm).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (Finset.sum_le_sum (g := fun i ↦ (m.choose i : ℝ) * (C₁ * C₂)) fun i hi ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; simp)
  have him : i ≤ m := Finset.mem_range_succ_iff.mp hi; rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (h1 i him) (h2 (m - i) (Nat.sub_le m i)) (norm_nonneg _) hC₁) (Nat.cast_nonneg _)

private theorem continuous_chartGramMap [I.Boundaryless] {n : ℕ}
    [IsManifold I ((n : ℕ∞ω) + 1) M] (x₀ : M) :
    Continuous (chartGramMap (I := I) (F := F) (n := n) x₀) := by
  let U := extChartTargetOpens I x₀; let s := (extChartAt I x₀).target
  have hsU : (U : Set E) = s := by ext y; exact TauCeti.mem_extChartTargetOpens
  let B := innerBilinearPullback (E := E) (F := F)
  apply (ContMDiffMap.isInducing_openWeakWhitneyJet U).continuous_iff.mpr
  refine continuous_pi fun ⟨m, hm⟩ ↦ continuous_iff_continuousAt.mpr fun f₀ ↦ ?_
  have hmn : m ≤ n := by exact_mod_cast hm
  rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let toS : U → s := fun z ↦ ⟨(z : E), TauCeti.mem_extChartTargetOpens.mp z.2⟩
  let K' : TopologicalSpace.Compacts s := ⟨toS '' K, hK.image (continuous_subtype_val.subtype_mk _)⟩
  let hk1 : ((m + 1 : ℕ) : ℕ∞ω) ≤ (n : ℕ∞ω) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
  let q := ContMDiffMap.chartCkSeminorm (I := I) (F := F) (n := ((n : ℕ∞ω) + 1)) x₀ K' (m + 1) hk1
  let C : ℝ := 2 ^ m * ‖B‖ * (2 * q f₀ + 1) + 1
  have hC_pos : 0 < C := by have := apply_nonneg q f₀; positivity
  have hnhds : {f | q (f - f₀) < min 1 (ε / C)} ∈ 𝓝 f₀ :=
    (isOpen_lt ((ContMDiffMap.continuous_chartCkSeminorm x₀ K' (m + 1) hk1).comp
        (continuous_id.sub continuous_const)) continuous_const).mem_nhds <| by
      change q (f₀ - f₀) < min 1 (ε / C)
      rw [sub_self, map_zero]
      exact lt_min zero_lt_one (div_pos hε hC_pos)
  filter_upwards [hnhds] with f (hf : q (f - f₀) < min 1 (ε / C)) z hz
  rw [dist_comm, dist_eq_norm]; simp only [Function.comp_apply]
  have hzt : (z : E) ∈ s := TauCeti.mem_extChartTargetOpens.mp z.2
  have hfc := ((f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) (f ∘ (extChartAt I x₀).symm) s)
  have hf0c := ((f₀.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) (f₀ ∘ (extChartAt I x₀).symm) s)
  let Df := fderivWithin ℝ (f ∘ (extChartAt I x₀).symm) s
  let Df₀ := fderivWithin ℝ (f₀ ∘ (extChartAt I x₀).symm) s
  let Ddiff := fderivWithin ℝ ((f - f₀) ∘ (extChartAt I x₀).symm) s
  have hDf := hfc.fderivWithin (uniqueDiffOn_extChartAt_target x₀) le_rfl
  have hDf₀ := hf0c.fderivWithin (uniqueDiffOn_extChartAt_target x₀) le_rfl
  have hDdiff_eq : EqOn Ddiff (fun y ↦ Df y - Df₀ y) s := fun y hy ↦
    fderivWithin_sub ((uniqueDiffOn_extChartAt_target x₀) y hy)
      ((hfc.differentiableOn (by simp)) y hy) ((hf0c.differentiableOn (by simp)) y hy)
  have hDdiff : ContDiffOn ℝ (n : ℕ∞ω) Ddiff s := (hDf.sub hDf₀).congr hDdiff_eq
  have hjet : ‖ContMDiffMap.openWeakWhitneyJet U (chartGramMap x₀ f) ⟨m, hm⟩ z -
        ContMDiffMap.openWeakWhitneyJet U (chartGramMap x₀ f₀) ⟨m, hm⟩ z‖ =
      ‖iteratedFDerivWithin ℝ m (fun y ↦ B (Ddiff y) (Df y) + B (Df₀ y) (Ddiff y)) s z‖ := by
    simp only [ContMDiffMap.openWeakWhitneyJet_apply,
      ContMDiffMap.openIteratedFDerivContinuousMap_apply]
    let ext₁ := Function.extend Subtype.val (chartGramMap x₀ f) (fun _ ↦ 0)
    let ext₀ := Function.extend Subtype.val (chartGramMap x₀ f₀) (fun _ ↦ 0)
    have hcd1 : ContDiffOn ℝ (n : ℕ∞ω) ext₁ s :=
      hsU ▸ (ContMDiffMap.contMDiffOn_extend U (chartGramMap x₀ f) (fun _ ↦ 0)).contDiffOn
    have hcd0 : ContDiffOn ℝ (n : ℕ∞ω) ext₀ s :=
      hsU ▸ (ContMDiffMap.contMDiffOn_extend U (chartGramMap x₀ f₀) (fun _ ↦ 0)).contDiffOn
    rw [hsU]; change ‖iteratedFDerivWithin ℝ m ext₁ s z - iteratedFDerivWithin ℝ m ext₀ s z‖ = _
    rw [← iteratedFDerivWithin_sub_apply ((hcd1 z hzt).of_le hm) ((hcd0 z hzt).of_le hm)
      (uniqueDiffOn_extChartAt_target x₀) hzt]
    exact (((TauCeti.symmetricBilinearMaps ℝ E ℝ).subtypeₗᵢ.norm_iteratedFDerivWithin_comp_left
        (f := ext₁ - ext₀) (((hcd1 z hzt).sub (hcd0 z hzt)).of_le hm)
        (uniqueDiffOn_extChartAt_target x₀) hzt le_rfl).symm).trans
      (congrArg norm (iteratedFDerivWithin_congr (fun y hy ↦ by
        have hyU : y ∈ U := TauCeti.mem_extChartTargetOpens.mpr hy
        change ((ext₁ y - ext₀ y : TauCeti.symmetricBilinearMaps ℝ E ℝ) : E →L[ℝ] E →L[ℝ] ℝ) =
          B (Ddiff y) (Df y) + B (Df₀ y) (Ddiff y)
        rw [Submodule.coe_sub]; dsimp only [ext₁, ext₀]
        rw [Subtype.val_injective.extend_apply (chartGramMap x₀ f) (fun _ ↦ 0) ⟨y, hyU⟩,
          Subtype.val_injective.extend_apply (chartGramMap x₀ f₀) (fun _ ↦ 0) ⟨y, hyU⟩]
        simp only [chartGramMap, ContMDiffMap.coeFn_mk]
        change B (Df y) (Df y) - B (Df₀ y) (Df₀ y) = B (Ddiff y) (Df y) + B (Df₀ y) (Ddiff y)
        simp only [hDdiff_eq hy, map_sub, FunLike.coe_sub, Pi.sub_apply]; abel) hzt m))
  have hadd := iteratedFDerivWithin_add_apply (f := fun y ↦ B (Ddiff y) (Df y))
    (g := fun y ↦ B (Df₀ y) (Ddiff y))
    (((((ContinuousLinearMap.contDiff B).comp_contDiffOn hDdiff).clm_apply hDf) z hzt).of_le hm)
    (((((ContinuousLinearMap.contDiff B).comp_contDiffOn hDf₀).clm_apply hDdiff) z hzt).of_le hm)
    (uniqueDiffOn_extChartAt_target x₀) hzt
  change iteratedFDerivWithin ℝ m (fun y ↦ B (Ddiff y) (Df y) + B (Df₀ y) (Ddiff y)) s z = _ at hadd
  rw [hjet, hadd]
  have hD_bound (h : C^((n : ℕ∞ω) + 1)⟮I, M; 𝓘(ℝ, F), F⟯) (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDerivWithin ℝ j (fderivWithin ℝ (h ∘ (extChartAt I x₀).symm) s) s z‖ ≤ q h := by
    rw [norm_iteratedFDerivWithin_fderivWithin (uniqueDiffOn_extChartAt_target x₀) hzt]
    have hqle := (ContMDiffMap.chartCkSeminorm_le_iff x₀ K' (m + 1) hk1 h
      (apply_nonneg q h)).mp le_rfl (j + 1) (Nat.succ_le_succ hj) (toS z) ⟨z, hz, rfl⟩
    rwa [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at hqle
  have hb1 := norm_iteratedFDerivWithin_bilinear_le_two_pow (uniqueDiffOn_extChartAt_target x₀)
    hzt hm hDdiff hDf (apply_nonneg q (f - f₀)) (hD_bound (f - f₀)) (hD_bound f)
  have hb2 := norm_iteratedFDerivWithin_bilinear_le_two_pow (uniqueDiffOn_extChartAt_target x₀)
    hzt hm hDf₀ hDdiff (apply_nonneg q f₀) (hD_bound f₀) (hD_bound (f - f₀))
  have hqf_le : q f ≤ q f₀ + q (f - f₀) := by
    have := map_add_le_add q f₀ (f - f₀); rwa [add_sub_cancel] at this
  have hbound : ‖iteratedFDerivWithin ℝ m (fun y ↦ B (Ddiff y) (Df y)) s z +
      iteratedFDerivWithin ℝ m (fun y ↦ B (Df₀ y) (Ddiff y)) s z‖ ≤
      2 ^ m * ‖B‖ * q (f - f₀) * (2 * q f₀ + q (f - f₀)) :=
    ((norm_add_le _ _).trans (add_le_add hb1 hb2)).trans <| by
      rw [show ‖B‖ * ((2 : ℝ) ^ m * (q (f - f₀) * q f)) +
          ‖B‖ * ((2 : ℝ) ^ m * (q f₀ * q (f - f₀))) =
        2 ^ m * ‖B‖ * q (f - f₀) * (q f + q f₀) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by have := apply_nonneg q (f - f₀); positivity)
  have hqf1 : q (f - f₀) < 1 := lt_of_lt_of_le hf (min_le_left _ _)
  have hqfC : q (f - f₀) < ε / C := lt_of_lt_of_le hf (min_le_right _ _)
  have h1 : 2 ^ m * ‖B‖ * (2 * q f₀ + q (f - f₀)) ≤ C := by
    have : 0 ≤ 2 ^ m * ‖B‖ := by positivity
    dsimp [C]; nlinarith
  exact hbound.trans_lt <| (by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h1 (apply_nonneg q (f - f₀)) :
        2 ^ m * ‖B‖ * q (f - f₀) * (2 * q f₀ + q (f - f₀)) ≤ C * q (f - f₀)).trans_lt
    ((mul_lt_mul_of_pos_left hqfC hC_pos).trans_eq (mul_div_cancel₀ _ hC_pos.ne'))

/-- **Continuity of the induced Riemannian metric** from `weakWhitneyTopology` to
`Bundle.ContMDiffRiemannianMetric.frameTopology`. -/
theorem continuous_inducedMetric [FiniteDimensional ℝ E] [I.Boundaryless] {n : ℕ}
    [IsManifold I ((n : ℕ∞ω) + 1) M] :
    let _ : IsManifold I 1 M := .of_le (n := (n : ℕ∞ω) + 1) le_add_self
    let _ : IsManifold I (n : ℕ∞ω) M := .of_le (n := (n : ℕ∞ω) + 1) le_self_add
    let _ : ContMDiffVectorBundle (n : ℕ∞ω) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    ∀ {ι_fr : Type*}
      (e : ι_fr → Trivialization (TauCeti.symmetricBilinearMaps ℝ E ℝ)
        (π (TauCeti.symmetricBilinearMaps ℝ E ℝ)
          (fun x : M ↦ TauCeti.symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
      [∀ i, MemTrivializationAtlas (e i)]
      (U : ι_fr → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet),
      let _ := weakWhitneyTopology (I := I) (J := 𝓘(ℝ, F))
        (n := ((n : ℕ∞ω) + 1)) (M := M) (N := F)
      let _ := Bundle.ContMDiffRiemannianMetric.frameTopology I (n : ℕ∞ω) e U hU
      Continuous (fun ι : SmoothEmbedding I 𝓘(ℝ, F) ((n : ℕ∞ω) + 1) M F ↦ ι.inducedMetric) := by
  intro _ _ _ ι_fr e _ U hU
  let tDom := weakWhitneyTopology (I := I) (J := 𝓘(ℝ, F)) (n := ((n : ℕ∞ω) + 1)) (M := M) (N := F)
  let symTriv (x₀ : M) := trivializationAt (TauCeti.symmetricBilinearMaps ℝ E ℝ)
    (fun x : M ↦ TauCeti.symmetricBilinearMaps ℝ (TangentSpace I x) ℝ) x₀
  let U₀ (x₀ : M) : Opens M := chartSourceOpens H x₀
  have hU₀ : ∀ x₀ : M, (U₀ x₀ : Set M) ⊆ (symTriv x₀).baseSet := fun x₀ x hx ↦ by
    simpa [U₀, symTriv] using hx
  have hle := ContMDiffSection.frameTopology_le_of_cover (I := I) (n := (n : ℕ∞ω))
    symTriv U₀ hU₀ (fun x ↦ ⟨x, TauCeti.mem_chartSourceOpens.mpr (mem_chart_source H x)⟩) e U hU
  have hsec : @Continuous _ _ tDom
      (ContMDiffSection.frameTopology (I := I) (n := (n : ℕ∞ω)) symTriv U₀ hU₀)
      (fun ι : SmoothEmbedding I 𝓘(ℝ, F) ((n : ℕ∞ω) + 1) M F ↦
        ι.inducedMetric.toSymmetricSection) := by
    have hcoord_iff : @Continuous _ _ tDom
        (ContMDiffSection.frameTopology (I := I) (n := (n : ℕ∞ω)) symTriv U₀ hU₀)
        (fun ι : SmoothEmbedding I 𝓘(ℝ, F) ((n : ℕ∞ω) + 1) M F ↦
          ι.inducedMetric.toSymmetricSection) ↔
      ∀ x₀, @Continuous _ _ tDom ContMDiffMap.manifoldWeakWhitneyTopology
        (fun ι : SmoothEmbedding I 𝓘(ℝ, F) ((n : ℕ∞ω) + 1) M F ↦
          (symTriv x₀).frameCoordinates (hU₀ x₀) ι.inducedMetric.toSymmetricSection) :=
      ContMDiffSection.continuous_frameTopology_iff_frameCoordinates (I := I) (n := (n : ℕ∞ω))
        symTriv U₀ hU₀
    refine hcoord_iff.mpr fun x₀ ↦ ?_
    let φ₀ : C^(n : ℕ∞ω)⟮I, U₀ x₀; 𝓘(ℝ, E), extChartTargetOpens I x₀⟯ :=
      (extChartAtDiffeomorph (I := I) (n : ℕ∞ω) x₀).toContMDiffMap
    have hcomp_cont : Continuous (fun ι : SmoothEmbedding I 𝓘(ℝ, F) ((n : ℕ∞ω) + 1) M F ↦
        (chartGramMap x₀ ι.toContMDiffMap).comp φ₀) :=
      ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        (((continuous_chartGramMap x₀).comp (continuous_toContMDiffMap (I := I) (J := 𝓘(ℝ, F))
          (n := ((n : ℕ∞ω) + 1)) (M := M) (N := F))).prodMk continuous_const)
    refine hcomp_cont.congr fun ι ↦ ?_
    ext x : 1; apply Subtype.ext; ext u w
    have hx_src : (x : M) ∈ (chartAt H x₀).source := TauCeti.mem_chartSourceOpens.mp x.2
    have hx_ext : (x : M) ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    have hx_base : (x : M) ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
      simpa using hx_src
    have hfd_app (z : E) :
        fderivWithin ℝ (ι ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target
          (extChartAt I x₀ (x : M)) z =
        mvfderiv I ι (x : M) ((trivializationAt E (TangentSpace I) x₀).symm (x : M) z) := by
      have hz := (extChartAt I x₀).map_source hx_ext
      have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm
          (extChartAt I x₀ (x : M)) := by
        have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hz
        rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
      have hleft := (extChartAt I x₀).left_inv hx_ext
      have hι : MDifferentiableAt I 𝓘(ℝ, F) (ι : M → F) (x : M) :=
        (ι.contMDiff (x : M)).mdifferentiableAt (by simp)
      have h := mvfderiv_comp_apply_of_eq (g := (ι : M → F)) (extChartAt I x₀ (x : M))
        (hleft.symm ▸ hι) hsymm hleft z
      rw [mvfderiv_eq_fderiv] at h
      rwa [fderivWithin_of_isOpen (isOpen_extChartAt_target x₀) hz,
        ← Trivialization.symmL_apply (R := ℝ) _ hx_base,
        TangentBundle.symmL_trivializationAt hx_src, I.range_eq_univ, mfderivWithin_univ]
    have hlhs : (((chartGramMap x₀ ι.toContMDiffMap).comp φ₀) x : E →L[ℝ] E →L[ℝ] ℝ) u w =
        ⟪fderivWithin ℝ (ι ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target
            (extChartAt I x₀ (x : M)) u,
          fderivWithin ℝ (ι ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target
            (extChartAt I x₀ (x : M)) w⟫ := by
      rw [ContMDiffMap.comp_apply]
      have hφ : (φ₀ x : E) = extChartAt I x₀ (x : M) := by
        dsimp only [φ₀]; rw [Diffeomorph.coe_coe, coe_extChartAtDiffeomorph_apply]
      dsimp only [chartGramMap]; rw [ContMDiffMap.coeFn_mk]; simp only [hφ, coe_toContMDiffMap]; rfl
    rw [hlhs, hfd_app u, hfd_app w]
    simp only [Bundle.Trivialization.frameCoordinates_apply, symTriv,
      TauCeti.trivializationAt_symmetricBilinearMaps_apply,
      ContinuousLinearMap.symmetricBilinearMapsComp_apply,
      Bundle.ContMDiffRiemannianMetric.coe_toSymmetricSection_apply, inducedMetric_inner,
      Trivialization.symmL_apply _ hx_base]
  have hiff : @Continuous _ _ tDom
      (Bundle.ContMDiffRiemannianMetric.frameTopology I (n : ℕ∞ω) e U hU)
      (fun ι : SmoothEmbedding I 𝓘(ℝ, F) ((n : ℕ∞ω) + 1) M F ↦ ι.inducedMetric) ↔
    @Continuous _ _ tDom (ContMDiffSection.frameTopology (I := I) (n := (n : ℕ∞ω)) e U hU)
      (fun ι : SmoothEmbedding I 𝓘(ℝ, F) ((n : ℕ∞ω) + 1) M F ↦
        ι.inducedMetric.toSymmetricSection) :=
    Bundle.ContMDiffRiemannianMetric.continuous_frameTopology_iff (IB := I) (n := (n : ℕ∞ω)) e U hU
  exact hiff.mpr (@Continuous.comp _ _ _ tDom
    (ContMDiffSection.frameTopology (I := I) (n := (n : ℕ∞ω)) symTriv U₀ hU₀)
    (ContMDiffSection.frameTopology (I := I) (n := (n : ℕ∞ω)) e U hU) _ _
    (continuous_id_of_le hle) hsec)

/-- **Continuity of the induced Riemannian metric on `RigidMotionQuotient`**. -/
theorem RigidMotionQuotient.continuous_inducedMetric [FiniteDimensional ℝ E] [I.Boundaryless]
    {n : ℕ} [IsManifold I ((n : ℕ∞ω) + 1) M] :
    let _ : IsManifold I 1 M := .of_le (n := (n : ℕ∞ω) + 1) le_add_self
    let _ : IsManifold I (n : ℕ∞ω) M := .of_le (n := (n : ℕ∞ω) + 1) le_self_add
    let _ : ContMDiffVectorBundle (n : ℕ∞ω) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    ∀ {ι_fr : Type*}
      (e : ι_fr → Trivialization (TauCeti.symmetricBilinearMaps ℝ E ℝ)
        (π (TauCeti.symmetricBilinearMaps ℝ E ℝ)
          (fun x : M ↦ TauCeti.symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
      [∀ i, MemTrivializationAtlas (e i)]
      (U : ι_fr → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet),
      let _ := rigidMotionQuotientTopology I ((n : ℕ∞ω) + 1) M F
      let _ := Bundle.ContMDiffRiemannianMetric.frameTopology I (n : ℕ∞ω) e U hU
      Continuous
        (RigidMotionQuotient.inducedMetric (I := I) (M := M) (F := F) (n := (n : ℕ∞ω))) := by
  intro _ _ _ ι_fr e _ U hU
  let _ := weakWhitneyTopology (I := I) (J := 𝓘(ℝ, F)) (n := ((n : ℕ∞ω) + 1)) (M := M) (N := F)
  let _ : Setoid (SmoothEmbedding I 𝓘(ℝ, F) ((n : ℕ∞ω) + 1) M F) :=
    rigidMotionSetoid I ((n : ℕ∞ω) + 1) M F
  let _ := rigidMotionQuotientTopology I ((n : ℕ∞ω) + 1) M F
  let _ := Bundle.ContMDiffRiemannianMetric.frameTopology I (n : ℕ∞ω) e U hU
  exact continuous_quot_lift _
    (TauCeti.SmoothEmbedding.continuous_inducedMetric (I := I) (M := M) (F := F) (n := n) e U hU)
end InducedMetricContinuity

section CircleWitness
private local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by norm_num [Complex.finrank_real_complex]⟩

private local instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

/-- The standard unit circle inclusion `S¹ ↪ ℂ` as a bundled `C²` smooth embedding. -/
def circleInclusion : SmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) 2 Circle ℂ :=
  ofIsSmoothEmbedding (fun z : Circle ↦ (z : ℂ)) <| by
    refine ⟨((contMDiff_coe_sphere (E := ℂ) (n := 1)).of_le le_top).isImmersion_of_injective_mfderiv
      (by simp) fun z _ _ hvw ↦ ?_, IsEmbedding.subtypeVal⟩
    exact injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) z
      (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : ℂ)) hvw)

@[simp] theorem circleInclusion_apply (z : Circle) : circleInclusion z = (z : ℂ) := by
  rw [circleInclusion, ofIsSmoothEmbedding_apply]

/-- The radius-`2` circle embedding `z ↦ 2 • (z : ℂ)` as a bundled `C²` smooth embedding. -/
def circleScaledInclusion : SmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) 2 Circle ℂ :=
  let Φ : ℂ ≃ₘ^2⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toEquiv := { toFun := fun w ↦ (2 : ℝ) • w, invFun := fun w ↦ (2⁻¹ : ℝ) • w
                   left_inv := fun w ↦ by simp, right_inv := fun w ↦ by simp }
      contMDiff_toFun := (contDiff_const.smul contDiff_id).contMDiff.of_le le_top
      contMDiff_invFun := (contDiff_const.smul contDiff_id).contMDiff.of_le le_top }
  ofIsSmoothEmbedding (fun z : Circle ↦ (2 : ℝ) • (z : ℂ)) <| by
    rw [show (fun z : Circle ↦ (2 : ℝ) • (z : ℂ)) = Φ ∘ circleInclusion from
      funext fun z ↦ by rw [Function.comp_apply, circleInclusion_apply]; rfl]
    exact TauCeti.isSmoothEmbedding_diffeomorph_comp circleInclusion.isSmoothEmbedding Φ

@[simp] theorem circleScaledInclusion_apply (z : Circle) :
    circleScaledInclusion z = (2 : ℝ) • (z : ℂ) := by
  rw [circleScaledInclusion, ofIsSmoothEmbedding_apply]

/-- The unit-translated circle embedding `z ↦ (z : ℂ) + 1` as a bundled `C²` smooth embedding. -/
def circleTranslatedInclusion : SmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) 2 Circle ℂ :=
  AffineIsometryEquiv.vaddConst ℝ (1 : ℂ) • circleInclusion

@[simp] theorem circleTranslatedInclusion_apply (z : Circle) :
    circleTranslatedInclusion z = (z : ℂ) + 1 := by simp [circleTranslatedInclusion, vadd_eq_add]

/-- The translated circle embedding lies in the same rigid-motion class as `circleInclusion`. -/
theorem rigidMotionQuotient_circleTranslatedInclusion_eq :
    (Quotient.mk (rigidMotionSetoid (𝓡 1) 2 Circle ℂ) circleTranslatedInclusion :
        RigidMotionQuotient (𝓡 1) 2 Circle ℂ) =
      Quotient.mk (rigidMotionSetoid (𝓡 1) 2 Circle ℂ) circleInclusion :=
  rigidMotionQuotient_mk_smul (AffineIsometryEquiv.vaddConst ℝ (1 : ℂ)) circleInclusion

/-- `circleScaledInclusion` is not rigid-motion equivalent to `circleInclusion`. -/
theorem rigidMotionQuotient_circleInclusion_ne_scaled :
    (Quotient.mk (rigidMotionSetoid (𝓡 1) 2 Circle ℂ) circleInclusion :
        RigidMotionQuotient (𝓡 1) 2 Circle ℂ) ≠
      Quotient.mk (rigidMotionSetoid (𝓡 1) 2 Circle ℂ) circleScaledInclusion := by
  intro h; have hdist := congrFun (congrFun (congrArg RigidMotionQuotient.chordDist h) 1) (-1)
  simp only [RigidMotionQuotient.chordDist_mk, circleInclusion_apply, circleScaledInclusion_apply,
    Circle.coe_one, Circle.coe_neg, dist_eq_norm, smul_neg, sub_neg_eq_add] at hdist
  have h1 : ‖(1 : ℂ) + 1‖ = 2 := by
    rw [show (1 : ℂ) + 1 = (2 : ℝ) by norm_num, Complex.norm_real]; norm_num
  have h2 : ‖(2 : ℝ) • (1 : ℂ) + (2 : ℝ) • (1 : ℂ)‖ = 4 := by
    rw [show (2 : ℝ) • (1 : ℂ) + (2 : ℝ) • (1 : ℂ) = (4 : ℝ) by
      simp only [Complex.real_smul]; norm_num, Complex.norm_real]; norm_num
  rw [h1, h2] at hdist; norm_num at hdist

/-- `RigidMotionQuotient (𝓡 1) 2 Circle ℂ` is nontrivial. -/
theorem nontrivial_rigidMotionQuotient_circle : Nontrivial (RigidMotionQuotient (𝓡 1) 2 Circle ℂ) :=
  ⟨⟨Quotient.mk _ circleInclusion, Quotient.mk _ circleScaledInclusion,
    rigidMotionQuotient_circleInclusion_ne_scaled⟩⟩
end CircleWitness
end TauCeti.SmoothEmbedding
