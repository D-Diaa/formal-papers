module

public import PaperLib.Geometry.Lie.BiInvariantClassification
public import PaperLib.Geometry.Lie.HomogeneousSpace.ReductiveComplement
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic

import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.Section

/-!
# Normal Homogeneous Riemannian Metrics, Isometric Actions, and Riemannian Submersions on `G ⧸ K`

Let `G` be a finite-dimensional smooth real Lie group (`[LieGroup I ∞ G] [T2Space G]`),
`K : Subgroup G` a closed subgroup, and `B` a symmetric, positive-definite, `Ad(G)`-invariant
continuous bilinear form on `GroupLieAlgebra I G`.

1. **Normal homogeneous smooth Riemannian metric and isometric action**: On `G ⧸ K` with
   `LieGroup.homogeneousChartedSpace` modeled on `q := normalDerivComplement B K`, we construct
   `LieGroup.normalHomogeneousMetric`, prove formulas at `QuotientGroup.mk g` and `1`, and package
   left translations into isometries (`normalHomogeneousIsometry`, `normalHomogeneousIsomHom`).
2. **Riemannian submersion and compact existence**: `QuotientGroup.mk : G → G ⧸ K` is a Riemannian
   submersion (`isRiemannianSubmersion_quotientMk`) from `TauCeti.leftInvariantMetric`, and every
   compact Lie group modulo a closed subgroup carries a normal homogeneous metric.
3. **Bridge from smooth bi-invariant Riemannian metrics**: For `gG` satisfying
   `TauCeti.IsBiInvariantRiemannianMetric gG`, `biInvariantOriginForm` induces
   `normalHomogeneousMetricOfBiInvariant` making `QuotientGroup.mk` a Riemannian submersion.

## Main declarations

* `LieGroup.normalHomogeneousMetric`, `LieGroup.normalHomogeneousMetric_inner_mk`,
  `LieGroup.normalHomogeneousMetric_inner_one`, `LieGroup.normalHomogeneousMetric_inner_smul`,
  `LieGroup.normalHomogeneousIsometry`, `LieGroup.normalHomogeneousIsomHom`
* `LieGroup.isRiemannianSubmersion_quotientMk`, `LieGroup.biInvariantOriginForm`,
  `LieGroup.exists_normalHomogeneousMetric_of_compactSpace`,
  `LieGroup.normalHomogeneousMetricOfBiInvariant`,
  `LieGroup.isRiemannianSubmersion_quotientMk_of_biInvariant`
-/

public section
noncomputable section

open Bundle Function Manifold Set Topology TauCeti TauCeti.Lie
open scoped ContDiff InnerProductSpace Manifold Topology

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Horizontal lift at the base coset and coset-representative independence -/

section InvariantMetric
variable [FiniteDimensional ℝ E] [T2Space G]
  (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
  (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v)

private def baseHorizontalLiftCLM {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    TangentSpace 𝓘(ℝ, q) (QuotientGroup.mk (1 : G) : G ⧸ K) →L[ℝ] GroupLieAlgebra I G := by
  dsimp only; let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let _ : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  exact ((tangentComplement (I := I) q).subtype.comp
    (mfderivQuotientMkOneEquiv hK q hq).symm.toLinearMap).toContinuousLinearMap

private lemma baseHorizontalLiftCLM_injective {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    Injective (baseHorizontalLiftCLM B hsymm hpos hK) := by
  dsimp only; intro u v huv
  exact (mfderivQuotientMkOneEquiv hK _ _).symm.injective (Subtype.ext huv)

private lemma baseHorizontalLiftCLM_mfderiv_one {K : Subgroup G} (hK : IsClosed (K : Set G))
    (X : GroupLieAlgebra I G) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    baseHorizontalLiftCLM B hsymm hpos hK
        (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) X) =
      projHorizontal B hsymm hpos K X := by
  dsimp only; let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  change ((mfderivQuotientMkOneEquiv hK q hq).symm
    (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) X) : GroupLieAlgebra I G) =
    projHorizontal B hsymm hpos K X
  have hmem : projHorizontal B hsymm hpos K X ∈ tangentComplement (I := I) q := by
    rw [tangentComplement_normalDerivComplement]; exact projHorizontal_mem B hsymm hpos K X
  have hker := ker_mfderiv_quotientMk_one hK q hq; dsimp only at hker
  have hv_ker : mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G)
      (projVertical B hsymm hpos K X) = 0 :=
    LinearMap.mem_ker.mp (hker ▸ projVertical_mem B hsymm hpos K X)
  have hdX : mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) X =
      mfderivQuotientMkOneEquiv hK q hq ⟨projHorizontal B hsymm hpos K X, hmem⟩ := by
    conv_lhs => rw [← projVertical_add_projHorizontal B hsymm hpos K X]
    rw [map_add, hv_ker, zero_add]
    exact (mfderivQuotientMkOneEquiv_apply hK q hq ⟨_, hmem⟩).symm
  rw [hdX, LinearEquiv.symm_apply_apply]

private def normalCosetSmulDiffeomorph {K : Subgroup G} (hK : IsClosed (K : Set G)) (g : G) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    Diffeomorph 𝓘(ℝ, q) 𝓘(ℝ, q) (G ⧸ K) (G ⧸ K) ∞ :=
  let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  let _ : ContMDiffSMul I 𝓘(ℝ, q) ∞ G (G ⧸ K) := contMDiffSMul_homogeneousSpace hK q hq
  Diffeomorph.smul I 𝓘(ℝ, q) ∞ g

private lemma injective_mfderiv_smul_normalCoset {K : Subgroup G} (hK : IsClosed (K : Set G))
    (g : G) (y : G ⧸ K) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    Injective (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g • ·) y) := by
  dsimp only; let _ : ChartedSpace (normalDerivComplement B K) (G ⧸ K) :=
    homogeneousChartedSpace hK _
      (isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K)
  exact ((normalCosetSmulDiffeomorph B hsymm hpos hK g).isLocalDiffeomorph y).isInvertible_mfderiv
    (by simp) |>.injective

private def normalHomogeneousBilinearForm {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    ∀ y : G ⧸ K, TangentSpace 𝓘(ℝ, q) y →L[ℝ] TangentSpace 𝓘(ℝ, q) y →L[ℝ] ℝ := by
  dsimp only; let q := normalDerivComplement B K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q
    (isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K)
  intro y
  let Λ : TangentSpace 𝓘(ℝ, q) y →L[ℝ] GroupLieAlgebra I G :=
    (baseHorizontalLiftCLM B hsymm hpos hK).comp
      (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) ((Quotient.out y)⁻¹ • ·) y)
  exact (ContinuousLinearMap.precomp ℝ Λ).comp (B.comp Λ)

private lemma bilinForm_baseHorizontalLift_smul_inv_eq
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) {g₁ g₂ : G} {y : G ⧸ K}
    (hg₁ : (QuotientGroup.mk g₁ : G ⧸ K) = y) (hg₂ : (QuotientGroup.mk g₂ : G ⧸ K) = y) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    ∀ V W : TangentSpace 𝓘(ℝ, q) y,
      B (baseHorizontalLiftCLM B hsymm hpos hK (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g₁⁻¹ • ·) y V))
          (baseHorizontalLiftCLM B hsymm hpos hK (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g₁⁻¹ • ·) y W)) =
        B (baseHorizontalLiftCLM B hsymm hpos hK (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g₂⁻¹ • ·) y V))
          (baseHorizontalLiftCLM B hsymm hpos hK (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g₂⁻¹ • ·) y W)) := by
  dsimp only; let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  intro V W; have hk_mem : g₁⁻¹ * g₂ ∈ K := QuotientGroup.eq.mp (hg₁.trans hg₂.symm)
  let k : G := g₁⁻¹ * g₂
  have hg₂_inv : g₂⁻¹ = k⁻¹ * g₁⁻¹ := by simp [k]
  have hy₁ : g₁⁻¹ • y = (QuotientGroup.mk (1 : G) : G ⧸ K) := by
    rw [← hg₁]; change QuotientGroup.mk (g₁⁻¹ * g₁) = QuotientGroup.mk 1; rw [inv_mul_cancel]
  have hlift (U : TangentSpace 𝓘(ℝ, q) y) :
      baseHorizontalLiftCLM B hsymm hpos hK (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g₂⁻¹ • ·) y U) =
        adjointContinuousLinearMap (I := I) k⁻¹
          (baseHorizontalLiftCLM B hsymm hpos hK (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g₁⁻¹ • ·) y U)) := by
    have hsmul_comp : (fun z : G ⧸ K ↦ g₂⁻¹ • z) = (k⁻¹ • ·) ∘ (g₁⁻¹ • ·) := by
      funext z; rw [hg₂_inv, mul_smul]; rfl
    have hmd₁ := (normalCosetSmulDiffeomorph B hsymm hpos hK g₁⁻¹).mdifferentiable (by simp) y
    have hmd₂ := (normalCosetSmulDiffeomorph B hsymm hpos hK k⁻¹).mdifferentiable
      (by simp) (g₁⁻¹ • y)
    have hd_comp : mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g₂⁻¹ • ·) y U =
        mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (k⁻¹ • ·) (QuotientGroup.mk (1 : G) : G ⧸ K)
          (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g₁⁻¹ • ·) y U) := by
      have hc := ContinuousLinearMap.ext_iff.mp
        ((mfderiv_congr (x := y) hsmul_comp).trans (mfderiv_comp y hmd₂ hmd₁)) U
      have hpt : mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (k⁻¹ • ·) (g₁⁻¹ • y) =
          mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (k⁻¹ • ·) (QuotientGroup.mk (1 : G) : G ⧸ K) := by rw [hy₁]
      exact hc.trans (ContinuousLinearMap.ext_iff.mp hpt _)
    let X₁ := baseHorizontalLiftCLM B hsymm hpos hK (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g₁⁻¹ • ·) y U)
    have hX₁_mem : X₁ ∈ normalComplement B K := by
      rw [← tangentComplement_normalDerivComplement]
      exact ((mfderivQuotientMkOneEquiv hK q hq).symm _).property
    have hdπX₁ : mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) X₁ =
        mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g₁⁻¹ • ·) y U :=
      mfderiv_quotientMk_one_apply_equiv_symm hK q hq _
    have hconj_pi : ((k⁻¹ • ·) ∘ (QuotientGroup.mk : G → G ⧸ K)) =
        ((QuotientGroup.mk : G → G ⧸ K) ∘ conjDiffeomorph (I := I) (n := 1) k⁻¹) := by
      funext x; simp only [Function.comp_apply, conjDiffeomorph_apply, inv_inv]
      exact (QuotientGroup.mk_mul_of_mem (k⁻¹ * x) hk_mem).symm
    have hπ_md1 := (contMDiff_quotientMk hK q hq 1).mdifferentiableAt (by simp)
    have hπ_mdc := (contMDiff_quotientMk hK q hq
      (conjDiffeomorph (I := I) (n := 1) k⁻¹ 1)).mdifferentiableAt (by simp)
    have hconj_md := (conjDiffeomorph (I := I) (n := 1) k⁻¹).mdifferentiable (by simp) 1
    have hk_md := (normalCosetSmulDiffeomorph B hsymm hpos hK k⁻¹).mdifferentiable (by simp)
      (QuotientGroup.mk (1 : G) : G ⧸ K)
    have hchain_X₁ : mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (k⁻¹ • ·) (QuotientGroup.mk (1 : G) : G ⧸ K)
          (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) X₁) =
        mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (conjDiffeomorph (I := I) (n := 1) k⁻¹ 1)
          (mfderiv I I (conjDiffeomorph (I := I) (n := 1) k⁻¹) (1 : G) X₁) :=
      ContinuousLinearMap.ext_iff.mp ((mfderiv_comp (1 : G) hk_md hπ_md1).symm.trans
        ((mfderiv_congr (x := (1 : G)) hconj_pi).trans (mfderiv_comp (1 : G) hπ_mdc hconj_md))) X₁
    have hconj1 : conjDiffeomorph (I := I) (n := 1) k⁻¹ 1 = (1 : G) := by simp
    have hpt_π : mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K)
        (conjDiffeomorph (I := I) (n := 1) k⁻¹ 1) =
        mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) := by rw [hconj1]
    have hd_ad : mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (k⁻¹ • ·) (QuotientGroup.mk (1 : G) : G ⧸ K)
          (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g₁⁻¹ • ·) y U) =
        mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G)
          (adjointContinuousLinearMap (I := I) k⁻¹ X₁) :=
      (congrArg (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (k⁻¹ • ·) (QuotientGroup.mk (1 : G) : G ⧸ K))
        hdπX₁.symm).trans <| hchain_X₁.trans <| (ContinuousLinearMap.ext_iff.mp hpt_π _).trans <|
          congrArg (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G))
            (adjointContinuousLinearMap_apply (I := I) k⁻¹ X₁).symm
    rw [hd_comp, hd_ad, baseHorizontalLiftCLM_mfderiv_one]
    exact projHorizontal_of_mem_normalComplement B hsymm hpos
      (adjoint_mem_normalComplement hAd (K.inv_mem hk_mem) hX₁_mem)
  rw [hlift V, hlift W, hAd]

private lemma normalHomogeneousBilinearForm_of_mk_eq
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) {g : G} {y : G ⧸ K}
    (hgy : (QuotientGroup.mk g : G ⧸ K) = y) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    ∀ V W : TangentSpace 𝓘(ℝ, q) y,
      normalHomogeneousBilinearForm B hsymm hpos hK y V W =
        B (baseHorizontalLiftCLM B hsymm hpos hK (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g⁻¹ • ·) y V))
          (baseHorizontalLiftCLM B hsymm hpos hK (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g⁻¹ • ·) y W)) := by
  dsimp only; intro V W
  exact bilinForm_baseHorizontalLift_smul_inv_eq B hsymm hpos hAd hK (Quotient.out_eq y) hgy V W

private lemma contMDiff_normalHomogeneousBilinearForm
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    ContMDiff 𝓘(ℝ, q) (𝓘(ℝ, q).prod 𝓘(ℝ, q →L[ℝ] q →L[ℝ] ℝ)) ∞
      (fun y : G ⧸ K ↦ TotalSpace.mk' (q →L[ℝ] q →L[ℝ] ℝ)
        (E := fun z : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) z →L[ℝ] TangentSpace 𝓘(ℝ, q) z →L[ℝ] ℝ) y
        (normalHomogeneousBilinearForm B hsymm hpos hK y)) := by
  dsimp only; let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  let _ : ContMDiffSMul I 𝓘(ℝ, q) ∞ G (G ⧸ K) := contMDiffSMul_homogeneousSpace hK q hq
  intro y₀; obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective y₀
  obtain ⟨U, hU, hg₀U, s, hs, _, hs_eq⟩ := exists_localSection_quotientMk hK q hq g₀
  let B₀ : q →L[ℝ] q →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ (baseHorizontalLiftCLM B hsymm hpos hK)).comp
      (B.comp (baseHorizontalLiftCLM B hsymm hpos hK))
  let f : G ⧸ K → G ⧸ K := fun y ↦ (s y)⁻¹ • y
  have hf_eq : ∀ y ∈ U, f y = (QuotientGroup.mk (1 : G) : G ⧸ K) := fun y hy ↦
    calc (s y)⁻¹ • y = (s y)⁻¹ • (QuotientGroup.mk (s y) : G ⧸ K) := by rw [hs_eq y hy]
      _ = QuotientGroup.mk ((s y)⁻¹ * s y) := rfl
      _ = QuotientGroup.mk 1 := by rw [inv_mul_cancel]
  have hb_const : ContMDiffAt 𝓘(ℝ, q) (𝓘(ℝ, q).prod 𝓘(ℝ, q →L[ℝ] q →L[ℝ] ℝ)) ∞
      (fun y : G ⧸ K ↦ TotalSpace.mk' (q →L[ℝ] q →L[ℝ] ℝ)
        (E := fun z : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) z →L[ℝ] TangentSpace 𝓘(ℝ, q) z →L[ℝ] ℝ) (f y)
        B₀) (QuotientGroup.mk g₀) := by
    refine (contMDiffAt_const (c := TotalSpace.mk' (q →L[ℝ] q →L[ℝ] ℝ)
      (E := fun z : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) z →L[ℝ] TangentSpace 𝓘(ℝ, q) z →L[ℝ] ℝ)
      (QuotientGroup.mk (1 : G) : G ⧸ K) B₀)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hg₀U] with y hy
    exact congrArg (fun z : G ⧸ K ↦ TotalSpace.mk' (q →L[ℝ] q →L[ℝ] ℝ)
      (E := fun w : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) w →L[ℝ] TangentSpace 𝓘(ℝ, q) w →L[ℝ] ℝ) z B₀)
      (hf_eq y hy)
  let p₀ : (G ⧸ K) × (G ⧸ K) := (QuotientGroup.mk g₀, QuotientGroup.mk g₀)
  have hF_at : ContMDiffAt (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, q) ∞
      (fun p : (G ⧸ K) × (G ⧸ K) ↦ (s p.1)⁻¹ • p.2) p₀ := by
    have hs_fst : ContMDiffAt (𝓘(ℝ, q).prod 𝓘(ℝ, q)) I ∞
        (fun p : (G ⧸ K) × (G ⧸ K) ↦ (s p.1)⁻¹) p₀ :=
      (_root_.contMDiff_inv I ∞).contMDiffAt.comp p₀
        ((hs.contMDiffAt (hU.mem_nhds hg₀U)).comp p₀ contMDiff_fst.contMDiffAt)
    exact ContMDiffSMul.contMDiff_smul.contMDiffAt.comp p₀ (hs_fst.prodMk contMDiff_snd.contMDiffAt)
  have hL_coord : ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q →L[ℝ] q) ∞
      (inTangentCoordinates 𝓘(ℝ, q) 𝓘(ℝ, q) id f
        (fun y ↦ mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) ((s y)⁻¹ • ·) y) (QuotientGroup.mk g₀))
      (QuotientGroup.mk g₀) :=
    ContMDiffAt.mfderiv (fun y z : G ⧸ K ↦ (s y)⁻¹ • z) id hF_at contMDiffAt_id (by simp)
  refine (Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
    hb_const hL_coord).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hg₀U] with y hy
  congr 1; ext V W
  exact normalHomogeneousBilinearForm_of_mk_eq B hsymm hpos hAd hK (hs_eq y hy) V W

/-! ### 2. Normal homogeneous smooth Riemannian metric, isometries, and Riemannian submersion -/

/-- The **normal homogeneous smooth Riemannian metric** on `G ⧸ K` induced by a symmetric
positive-definite `Ad(G)`-invariant bilinear form `B`, modeled on `normalDerivComplement B K`. -/
def normalHomogeneousMetric
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    ContMDiffRiemannianMetric 𝓘(ℝ, q) ∞ q (fun y : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) y) :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    ⟨normalHomogeneousBilinearForm B hsymm hpos hK,
      contMDiff_normalHomogeneousBilinearForm B hsymm hpos hAd hK⟩
    (by
      rw [Manifold.mem_positiveDefiniteBilinearSections]
      refine ⟨(Manifold.mem_symmetricBilinearSections _).mpr fun _ _ _ ↦ hsymm _ _, fun y V hV ↦ ?_⟩
      have hsmul_inj := injective_mfderiv_smul_normalCoset B hsymm hpos hK (Quotient.out y)⁻¹ y
      have hdV_ne : mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) ((Quotient.out y)⁻¹ • ·) y V ≠ 0 :=
        fun h0 ↦ hV (hsmul_inj (h0.trans (map_zero _).symm))
      exact hpos _ fun h0 ↦
        hdV_ne (baseHorizontalLiftCLM_injective B hsymm hpos hK (h0.trans (map_zero _).symm)))

private lemma normalHomogeneousMetric_inner_eq
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    ∀ (y : G ⧸ K) (V W : TangentSpace 𝓘(ℝ, q) y),
      (normalHomogeneousMetric B hsymm hpos hAd hK).inner y V W =
        normalHomogeneousBilinearForm B hsymm hpos hK y V W := by
  dsimp only; intro y V W
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  exact ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ y V W

/-- Explicit formula for `normalHomogeneousMetric` at any coset `QuotientGroup.mk g`. -/
theorem normalHomogeneousMetric_inner_mk
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) (g : G) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    ∀ V W : TangentSpace 𝓘(ℝ, q) (QuotientGroup.mk g : G ⧸ K),
      (normalHomogeneousMetric B hsymm hpos hAd hK).inner (QuotientGroup.mk g : G ⧸ K) V W =
        B (((mfderivQuotientMkOneEquiv hK q hq).symm
            (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g⁻¹ • ·) (QuotientGroup.mk g : G ⧸ K) V) :
              GroupLieAlgebra I G))
          (((mfderivQuotientMkOneEquiv hK q hq).symm
            (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g⁻¹ • ·) (QuotientGroup.mk g : G ⧸ K) W) :
              GroupLieAlgebra I G)) := by
  dsimp only; intro V W
  exact (normalHomogeneousMetric_inner_eq B hsymm hpos hAd hK _ V W).trans
    (normalHomogeneousBilinearForm_of_mk_eq B hsymm hpos hAd hK rfl V W)

/-- At `QuotientGroup.mk 1`, `normalHomogeneousMetric` evaluates `B` on `projHorizontal`. -/
@[simp] theorem normalHomogeneousMetric_inner_one
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) (X Y : GroupLieAlgebra I G) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    (normalHomogeneousMetric B hsymm hpos hAd hK).inner (QuotientGroup.mk (1 : G) : G ⧸ K)
        (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) X)
        (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) Y) =
      B (projHorizontal B hsymm hpos K X) (projHorizontal B hsymm hpos K Y) := by
  dsimp only; let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  have hid : ((1 : G)⁻¹ • · : G ⧸ K → G ⧸ K) = id := by funext z; simp
  have hl (Z : GroupLieAlgebra I G) :
      ((mfderivQuotientMkOneEquiv hK q hq).symm
        (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) ((1 : G)⁻¹ • ·) (QuotientGroup.mk (1 : G) : G ⧸ K)
          (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) Z)) :
        GroupLieAlgebra I G) = projHorizontal B hsymm hpos K Z := by
    have hU := ContinuousLinearMap.ext_iff.mp
      ((mfderiv_congr (x := (QuotientGroup.mk (1 : G) : G ⧸ K)) hid).trans mfderiv_id)
      (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) Z)
    exact (congrArg (baseHorizontalLiftCLM B hsymm hpos hK) hU).trans
      (baseHorizontalLiftCLM_mfderiv_one B hsymm hpos hK Z)
  rw [normalHomogeneousMetric_inner_mk B hsymm hpos hAd hK (1 : G), hl X, hl Y]

/-- Every left translation `g • ·` on `G ⧸ K` preserves `normalHomogeneousMetric`. -/
theorem normalHomogeneousMetric_inner_smul
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) (g : G) (y : G ⧸ K) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    ∀ V W : TangentSpace 𝓘(ℝ, q) y,
      (normalHomogeneousMetric B hsymm hpos hAd hK).inner (g • y)
          (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g • ·) y V)
          (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g • ·) y W) =
        (normalHomogeneousMetric B hsymm hpos hAd hK).inner y V W := by
  dsimp only; let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  intro V W; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  have hsmul_mk : g • (QuotientGroup.mk h : G ⧸ K) = QuotientGroup.mk (g * h) := rfl
  rw [normalHomogeneousMetric_inner_eq B hsymm hpos hAd hK,
    normalHomogeneousBilinearForm_of_mk_eq B hsymm hpos hAd hK hsmul_mk.symm,
    normalHomogeneousMetric_inner_mk B hsymm hpos hAd hK h]
  have hcomp_fun : (((g * h)⁻¹ • ·) ∘ (g • ·) : G ⧸ K → G ⧸ K) = (h⁻¹ • ·) := by
    funext z; rw [Function.comp_apply, mul_inv_rev, mul_smul, inv_smul_smul]
  have hmd_g : MDifferentiableAt 𝓘(ℝ, q) 𝓘(ℝ, q) (g • ·) (QuotientGroup.mk h : G ⧸ K) :=
    (normalCosetSmulDiffeomorph B hsymm hpos hK g).mdifferentiable (by simp) _
  have hmd_gh : MDifferentiableAt 𝓘(ℝ, q) 𝓘(ℝ, q) ((g * h)⁻¹ • ·)
      (g • (QuotientGroup.mk h : G ⧸ K)) :=
    (normalCosetSmulDiffeomorph B hsymm hpos hK (g * h)⁻¹).mdifferentiable (by simp) _
  have hl (U : TangentSpace 𝓘(ℝ, q) (QuotientGroup.mk h : G ⧸ K)) :
      baseHorizontalLiftCLM B hsymm hpos hK
        (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) ((g * h)⁻¹ • ·) (g • (QuotientGroup.mk h : G ⧸ K))
          (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (g • ·) (QuotientGroup.mk h : G ⧸ K) U)) =
        ((mfderivQuotientMkOneEquiv hK q hq).symm
          (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (h⁻¹ • ·) (QuotientGroup.mk h : G ⧸ K) U) :
          GroupLieAlgebra I G) :=
    congrArg (baseHorizontalLiftCLM B hsymm hpos hK) <| ContinuousLinearMap.ext_iff.mp
      ((mfderiv_congr (I := 𝓘(ℝ, q)) (I' := 𝓘(ℝ, q)) (x := (QuotientGroup.mk h : G ⧸ K))
        hcomp_fun.symm).trans (mfderiv_comp (QuotientGroup.mk h : G ⧸ K) hmd_gh hmd_g)).symm U
  rw [hl V, hl W]

/-- Left translation by `g : G` on `(G ⧸ K, normalHomogeneousMetric)` as a smooth isometry. -/
def normalHomogeneousIsometry
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) (g : G) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    let _ : RiemannianBundle (fun y : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) y) :=
      ⟨(normalHomogeneousMetric B hsymm hpos hAd hK).toRiemannianMetric⟩
    Isom 𝓘(ℝ, q) (G ⧸ K) := by
  dsimp only; let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  let _ : RiemannianBundle (fun y : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) y) :=
    ⟨(normalHomogeneousMetric B hsymm hpos hAd hK).toRiemannianMetric⟩
  exact { toDiffeomorph := normalCosetSmulDiffeomorph B hsymm hpos hK g
          inner_mfderiv' :=
            fun y V W ↦ normalHomogeneousMetric_inner_smul B hsymm hpos hAd hK g y V W }

/-- Evaluating `normalHomogeneousIsometry` at `y` performs left coset translation `g • y`. -/
@[simp] theorem normalHomogeneousIsometry_apply
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) (g : G) (y : G ⧸ K) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    let _ : RiemannianBundle (fun z : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) z) :=
      ⟨(normalHomogeneousMetric B hsymm hpos hAd hK).toRiemannianMetric⟩
    normalHomogeneousIsometry B hsymm hpos hAd hK g y = g • y := by dsimp only; rfl

/-- Group homomorphism `G →* TauCeti.Isom 𝓘(ℝ, q) (G ⧸ K)` for the isometric left action of `G`. -/
def normalHomogeneousIsomHom
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    let _ : RiemannianBundle (fun z : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) z) :=
      ⟨(normalHomogeneousMetric B hsymm hpos hAd hK).toRiemannianMetric⟩
    G →* Isom 𝓘(ℝ, q) (G ⧸ K) := by
  dsimp only; let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  let _ : RiemannianBundle (fun z : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) z) :=
    ⟨(normalHomogeneousMetric B hsymm hpos hAd hK).toRiemannianMetric⟩
  exact { toFun := normalHomogeneousIsometry B hsymm hpos hAd hK
          map_one' := by ext y; simp
          map_mul' := fun g₁ g₂ ↦ by ext y; simp [mul_smul] }

/-- Evaluating `normalHomogeneousIsomHom` at `g` yields `normalHomogeneousIsometry`. -/
@[simp] theorem normalHomogeneousIsomHom_apply
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) (g : G) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    let _ : RiemannianBundle (fun z : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) z) :=
      ⟨(normalHomogeneousMetric B hsymm hpos hAd hK).toRiemannianMetric⟩
    normalHomogeneousIsomHom B hsymm hpos hAd hK g =
      normalHomogeneousIsometry B hsymm hpos hAd hK g := by dsimp only; rfl

/-- `QuotientGroup.mk : G → G ⧸ K` is a Riemannian submersion onto `normalHomogeneousMetric`. -/
theorem isRiemannianSubmersion_quotientMk
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let q := normalDerivComplement B K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) :=
      ⟨(leftInvariantMetric (I := I) (m := ∞) (n := ∞) (by simp) B hsymm hpos).toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) y) :=
      ⟨(normalHomogeneousMetric B hsymm hpos hAd hK).toRiemannianMetric⟩
    IsRiemannianSubmersion I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) := by
  dsimp only; let q := normalDerivComplement B K
  let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
  let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
  let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
  let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) :=
    ⟨(leftInvariantMetric (I := I) (m := ∞) (n := ∞) (by simp) B hsymm hpos).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) y) :=
    ⟨(normalHomogeneousMetric B hsymm hpos hAd hK).toRiemannianMetric⟩
  refine ⟨isSubmersion_quotientMk hK q hq, fun x v hv ↦ ?_⟩
  obtain ⟨X, rfl⟩ := exists_mulInvariantVectorField_eq v
  have hd_left (Y : GroupLieAlgebra I G) :
      mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (x⁻¹ • ·) (QuotientGroup.mk x : G ⧸ K)
          (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) x (mulInvariantVectorField Y x)) =
        mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) Y := by
    have heq := mfderiv_smul_comp_mfderiv_quotientMk hK q hq x⁻¹ x; dsimp only at heq
    have happ : mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (x⁻¹ • ·) (QuotientGroup.mk x : G ⧸ K)
          (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) x (mulInvariantVectorField Y x)) =
        mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (x⁻¹ * x)
          (mfderiv I I (x⁻¹ * ·) x (mulInvariantVectorField Y x)) :=
      ContinuousLinearMap.ext_iff.mp heq (mulInvariantVectorField Y x)
    have hinv_Y := congrArg (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (x⁻¹ * x))
      (mfderiv_inv_mul_mulInvariantVectorField Y x)
    have hpt : mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (x⁻¹ * x) =
        mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G) := by rw [inv_mul_cancel]
    exact happ.trans (hinv_Y.trans (ContinuousLinearMap.ext_iff.mp hpt Y))
  let Xv := projVertical B hsymm hpos K X
  have hw_ker : mulInvariantVectorField Xv x ∈
      (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) x).ker := by
    rw [LinearMap.mem_ker]
    change mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) x (mulInvariantVectorField Xv x) = 0
    apply injective_mfderiv_smul_normalCoset B hsymm hpos hK x⁻¹ (QuotientGroup.mk x : G ⧸ K)
    have hker := ker_mfderiv_quotientMk_one hK q hq; dsimp only at hker
    have hmem : Xv ∈ LinearMap.ker
        (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) (1 : G)).toLinearMap := by
      rw [hker]; exact projVertical_mem B hsymm hpos K X
    exact (hd_left Xv).trans (hmem.trans (map_zero _).symm)
  have hBXv : B Xv X = 0 := by
    simpa only [ContMDiffRiemannianMetric.inner_riemannianBundle,
      leftInvariantMetric_inner_mulInvariantVectorField] using hv _ hw_ker
  have hBXv_self : B Xv Xv = 0 :=
    calc B Xv Xv = B Xv Xv + B Xv (projHorizontal B hsymm hpos K X) := by
          rw [bilinForm_projVertical_projHorizontal B hsymm hpos K X X, add_zero]
      _ = B Xv (Xv + projHorizontal B hsymm hpos K X) := (map_add (B Xv) _ _).symm
      _ = B Xv X := by rw [projVertical_add_projHorizontal B hsymm hpos K X]
      _ = 0 := hBXv
  have hXv_zero : projVertical B hsymm hpos K X = 0 := by
    by_contra hne; exact (hpos Xv hne).ne' hBXv_self
  have hX_eq : projHorizontal B hsymm hpos K X = X := by
    have hsum := projVertical_add_projHorizontal B hsymm hpos K X
    rwa [hXv_zero, zero_add] at hsum
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; apply congrArg Real.sqrt
  have hup : inner ℝ (mulInvariantVectorField X x) (mulInvariantVectorField X x) = B X X :=
    leftInvariantMetric_inner_mulInvariantVectorField (by simp) B hsymm hpos x X X
  have hlX : ((mfderivQuotientMkOneEquiv hK q hq).symm
      (mfderiv 𝓘(ℝ, q) 𝓘(ℝ, q) (x⁻¹ • ·) (QuotientGroup.mk x : G ⧸ K)
        (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) x (mulInvariantVectorField X x))) :
        GroupLieAlgebra I G) = X :=
    (congrArg (baseHorizontalLiftCLM B hsymm hpos hK) (hd_left X)).trans
      ((baseHorizontalLiftCLM_mfderiv_one B hsymm hpos hK X).trans hX_eq)
  have hdown : inner ℝ
      (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) x (mulInvariantVectorField X x))
      (mfderiv I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) x (mulInvariantVectorField X x)) =
      B X X := by
    change (normalHomogeneousMetric B hsymm hpos hAd hK).inner (QuotientGroup.mk x : G ⧸ K) _ _ =
      B X X
    rw [normalHomogeneousMetric_inner_mk B hsymm hpos hAd hK x, hlX]
  rw [hdown, hup]

end InvariantMetric

/-- Every compact smooth real Lie group `[CompactSpace G]` modulo a closed subgroup `K` carries an
`Ad(G)`-invariant form `B` inducing a normal homogeneous metric and Riemannian submersion. -/
theorem exists_normalHomogeneousMetric_of_compactSpace
    [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    ∃ (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
      (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
      (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w),
      let q := normalDerivComplement B K
      let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K
      let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
      let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
      let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) :=
        ⟨(leftInvariantMetric (I := I) (m := ∞) (n := ∞) (by simp) B hsymm hpos).toRiemannianMetric⟩
      let _ : RiemannianBundle (fun y : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) y) :=
        ⟨(normalHomogeneousMetric B hsymm hpos hAd hK).toRiemannianMetric⟩
      IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) ∧
        IsRiemannianSubmersion I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) := by
  obtain ⟨B, hsymm, hpos, hAd⟩ :=
    exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := I) (G := G)
  exact ⟨B, hsymm, hpos, hAd, isManifold_homogeneousSpace hK _ _,
    isRiemannianSubmersion_quotientMk B hsymm hpos hAd hK⟩

/-! ### 3. Bridge from smooth bi-invariant Riemannian metrics -/

section BiInvariantOrigin
variable (gG : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x))

/-- Continuous bilinear form on `GroupLieAlgebra I G` given by `gG.inner 1`. -/
def biInvariantOriginForm : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ :=
  gG.inner (1 : G)

/-- Defining equation for `biInvariantOriginForm`. -/
theorem biInvariantOriginForm_def : biInvariantOriginForm gG = gG.inner (1 : G) := by rfl

/-- Evaluating `biInvariantOriginForm gG` on `u, v` gives `gG.inner 1 u v`. -/
@[simp] theorem biInvariantOriginForm_apply (u v : GroupLieAlgebra I G) :
    biInvariantOriginForm gG u v = gG.inner (1 : G) u v := by rfl

/-- Symmetry of `biInvariantOriginForm gG`. -/
theorem biInvariantOriginForm_symm (u v : GroupLieAlgebra I G) :
    biInvariantOriginForm gG u v = biInvariantOriginForm gG v u := gG.symm (1 : G) u v

/-- Positive definiteness of `biInvariantOriginForm gG`. -/
theorem biInvariantOriginForm_pos {u : GroupLieAlgebra I G} (hu : u ≠ 0) :
    0 < biInvariantOriginForm gG u u := gG.pos (1 : G) u hu
end BiInvariantOrigin

/-- `Ad(G)`-invariance of `biInvariantOriginForm gG` for any smooth bi-invariant metric `gG`. -/
theorem biInvariantOriginForm_adjoint_invariant
    {gG : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hgG : IsBiInvariantRiemannianMetric gG) (a : G) (u v : GroupLieAlgebra I G) :
    biInvariantOriginForm gG (adjointContinuousLinearMap (I := I) a u)
      (adjointContinuousLinearMap (I := I) a v) = biInvariantOriginForm gG u v :=
  hgG.adjoint_invariant a u v

section BiInvariantBridge
variable [FiniteDimensional ℝ E] [T2Space G]

/-- Normal homogeneous smooth Riemannian metric on `G ⧸ K` induced by a bi-invariant metric `gG`,
modeled on `normalDerivComplement (biInvariantOriginForm gG) K`. -/
def normalHomogeneousMetricOfBiInvariant
    (gG : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x))
    (hgG : IsBiInvariantRiemannianMetric gG) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let q := normalDerivComplement (biInvariantOriginForm gG) K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement
      (biInvariantOriginForm gG) (biInvariantOriginForm_symm gG)
      (fun _ ↦ biInvariantOriginForm_pos gG) K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    ContMDiffRiemannianMetric 𝓘(ℝ, q) ∞ q (fun y : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) y) :=
  normalHomogeneousMetric (biInvariantOriginForm gG) (biInvariantOriginForm_symm gG)
    (fun _ ↦ biInvariantOriginForm_pos gG) (biInvariantOriginForm_adjoint_invariant hgG) hK

/-- Defining equation for `normalHomogeneousMetricOfBiInvariant`. -/
theorem normalHomogeneousMetricOfBiInvariant_def
    (gG : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x))
    (hgG : IsBiInvariantRiemannianMetric gG) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    normalHomogeneousMetricOfBiInvariant gG hgG hK =
      normalHomogeneousMetric (biInvariantOriginForm gG) (biInvariantOriginForm_symm gG)
        (fun _ ↦ biInvariantOriginForm_pos gG)
        (biInvariantOriginForm_adjoint_invariant hgG) hK := by rfl

/-- For any bi-invariant metric `gG` on `G` and closed subgroup `K`, `QuotientGroup.mk : G → G ⧸ K`
is a Riemannian submersion from `(G, gG)` onto `normalHomogeneousMetricOfBiInvariant gG hgG hK`. -/
theorem isRiemannianSubmersion_quotientMk_of_biInvariant
    (gG : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x))
    (hgG : IsBiInvariantRiemannianMetric gG) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    let q := normalDerivComplement (biInvariantOriginForm gG) K
    let hq := isCompl_lieSubalgebraOfSubgroup_normalDerivComplement
      (biInvariantOriginForm gG) (biInvariantOriginForm_symm gG)
      (fun _ ↦ biInvariantOriginForm_pos gG) K
    let _ : ChartedSpace q (G ⧸ K) := homogeneousChartedSpace hK q hq
    let _ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) := isManifold_homogeneousSpace hK q hq
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨gG.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : G ⧸ K ↦ TangentSpace 𝓘(ℝ, q) y) :=
      ⟨(normalHomogeneousMetricOfBiInvariant gG hgG hK).toRiemannianMetric⟩
    IsRiemannianSubmersion I 𝓘(ℝ, q) (QuotientGroup.mk : G → G ⧸ K) := by
  dsimp only; have hsub := isRiemannianSubmersion_quotientMk (biInvariantOriginForm gG)
    (biInvariantOriginForm_symm gG) (fun _ ↦ biInvariantOriginForm_pos gG)
    (biInvariantOriginForm_adjoint_invariant hgG) hK
  dsimp only at hsub
  have hg_eq : gG = leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) (by simp)
      (biInvariantOriginForm gG) (biInvariantOriginForm_symm gG)
      (fun _ ↦ biInvariantOriginForm_pos gG) := hgG.eq_leftInvariantMetric
  convert hsub using 1 <;> [rw [← hg_eq]; rw [normalHomogeneousMetricOfBiInvariant_def]]

end BiInvariantBridge

end LieGroup

end
