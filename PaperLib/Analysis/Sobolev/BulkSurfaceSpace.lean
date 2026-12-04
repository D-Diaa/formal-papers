/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.Holder.CkDomainNormal
public import PaperLib.Analysis.Sobolev.SurfaceSobolevH1
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Bulk–Surface Sobolev Hilbert Scales, Weak Laplace–Beltrami Operator, and Gelfand Triples

Under standard Lean axioms, this module builds on `SurfaceSobolevH1` to construct the weak
Laplace–Beltrami operator $\Delta_\Gamma : H^2(\Gamma) \to L^2(\Gamma)$ and higher-order boundary
spaces $H^2(\Gamma)$ and $H^3(\Gamma)$ on the boundary $\Gamma = \partial\Omega$ of a bounded
$C^{2,0}$ Euclidean domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$), together with the
bulk–surface product Hilbert scale $\mathcal{H}^k(\Omega, \Gamma) = H^k(\Omega) \times H^k(\Gamma)$
($k = 0, 1, 2, 3$), the bulk–surface Gelfand triple
$\mathbb{V} \hookrightarrow \mathbb{H} \hookrightarrow \mathbb{V}'$, the product dual
identification $\mathbb{V}' \cong H^1(\Omega)' \times H^1(\Gamma)'$, and compatible bulk and
surface mean functionals.

## Main declarations

* `BulkSurfaceSobolev.HasWeakSurfaceLaplacian`, `BulkSurfaceSobolev.surfaceH2Submodule`,
  `BulkSurfaceSobolev.SurfaceH2`, `BulkSurfaceSobolev.surfaceH2ToH1L`,
  `BulkSurfaceSobolev.surfaceLaplacianL`, `BulkSurfaceSobolev.inner_surfaceH2`,
  `BulkSurfaceSobolev.constSurfaceH2`, `BulkSurfaceSobolev.surfaceH3Submodule`,
  `BulkSurfaceSobolev.SurfaceH3`, `BulkSurfaceSobolev.surfaceH3ToH2L`,
  `BulkSurfaceSobolev.surfaceH3LaplacianH1L`, `BulkSurfaceSobolev.inner_surfaceH3`,
  `BulkSurfaceSobolev.norm_surfaceH3_sq`, `BulkSurfaceSobolev.constSurfaceH3`:
  the weak Laplace–Beltrami operator and nominal higher-order surface Sobolev Hilbert spaces.
* `BulkSurfaceSobolev.BulkL2`, `BulkSurfaceSobolev.BulkH1`, `BulkSurfaceSobolev.BulkH2`,
  `BulkSurfaceSobolev.BulkH3`, `BulkSurfaceSobolev.BulkSurfaceL2`,
  `BulkSurfaceSobolev.BulkSurfaceH1`, `BulkSurfaceSobolev.BulkSurfaceH2`,
  `BulkSurfaceSobolev.BulkSurfaceH3`, `BulkSurfaceSobolev.bulkSurfaceH1ToL2L`,
  `BulkSurfaceSobolev.bulkSurfaceDualEquiv`, `BulkSurfaceSobolev.bulkMeanL`,
  `BulkSurfaceSobolev.bulkDualMeanL`, `BulkSurfaceSobolev.surfaceMeanL`,
  `BulkSurfaceSobolev.surfaceDualMeanL`, `BulkSurfaceSobolev.separableSpace_bulkSurfaceL2`,
  `BulkSurfaceSobolev.separableSpace_bulkSurfaceH1`:
  the bulk–surface product Hilbert scale, Gelfand triple, dual splitting, and compatible means.
* `BulkSurfaceSobolev.bulkSurfaceGelfand_unitBall_witness`,
  `BulkSurfaceSobolev.constSurfaceH2_and_means_unitBall_witness`,
  `BulkSurfaceSobolev.constSurfaceH3_unitBall_witness`:
  non-degenerate witnesses on the planar unit disk.
-/

public section

noncomputable section

namespace BulkSurfaceSobolev

open HolderPotential (isC1Domain_of_isBoundedCkHolderDomain)
open MeasureTheory Metric Set PaperLib.Analysis.Sobolev TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Private Polymorphic `WithLp 2` Product Helpers -/

section WithLpHelpers

variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private lemma norm_withLpFstL_le (p : WithLp 2 (E × F)) : ‖(WithLp.ofLp p).1‖ ≤ ‖p‖ :=
  le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg _)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private lemma norm_withLpSndL_le (p : WithLp 2 (E × F)) : ‖(WithLp.ofLp p).2‖ ≤ ‖p‖ :=
  le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _))
    (norm_nonneg _)

private def withLpFstL : WithLp 2 (E × F) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (WithLp.ofLp p).1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun p ↦ by rw [one_mul]; exact norm_withLpFstL_le p)

private def withLpSndL : WithLp 2 (E × F) →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (WithLp.ofLp p).2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun p ↦ by rw [one_mul]; exact norm_withLpSndL_le p)

private def withLpInlL : E →L[ℝ] WithLp 2 (E × F) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 <;> simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 <;> simp }
    1 (fun x ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (x, (0 : F))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      exact le_of_sq_le_sq hsq (norm_nonneg _))

private def withLpInrL : F →L[ℝ] WithLp 2 (E × F) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (0, y)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 <;> simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 <;> simp }
    1 (fun y ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 ((0 : E), y)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      exact le_of_sq_le_sq hsq (norm_nonneg _))

private def withLpToLpL : E × F →L[ℝ] WithLp 2 (E × F) :=
  withLpInlL.comp (ContinuousLinearMap.fst ℝ E F) +
    withLpInrL.comp (ContinuousLinearMap.snd ℝ E F)

private lemma withLpToLpL_apply (p : E × F) :
    withLpToLpL p = WithLp.toLp 2 p := by
  apply WithLp.ofLp_injective 2
  ext1 <;> simp [withLpToLpL, withLpInlL, withLpInrL]

private lemma withLpToLpL_surjective :
    Function.Surjective (withLpToLpL (E := E) (F := F)) := fun z ↦
  ⟨WithLp.ofLp z, by rw [withLpToLpL_apply]⟩

private def withLpContractionProdL (T₁ : E →L[ℝ] E') (T₂ : F →L[ℝ] F')
    (h₁ : ∀ x, ‖T₁ x‖ ≤ ‖x‖) (h₂ : ∀ y, ‖T₂ y‖ ≤ ‖y‖) :
    WithLp 2 (E × F) →L[ℝ] WithLp 2 (E' × F') :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ WithLp.toLp 2 (T₁ (WithLp.ofLp p).1, T₂ (WithLp.ofLp p).2)
      map_add' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2; exact Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2; exact Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
    1 (fun p ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (T₁ (WithLp.ofLp p).1, T₂ (WithLp.ofLp p).2)‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        have ha : ‖T₁ (WithLp.ofLp p).1‖ ^ 2 ≤ ‖(WithLp.ofLp p).1‖ ^ 2 := by gcongr; exact h₁ _
        have hb : ‖T₂ (WithLp.ofLp p).2‖ ^ 2 ≤ ‖(WithLp.ofLp p).2‖ ^ 2 := by gcongr; exact h₂ _
        exact add_le_add ha hb
      exact le_of_sq_le_sq hsq (norm_nonneg _))

private lemma norm_withLpContractionProdL_le (T₁ : E →L[ℝ] E') (T₂ : F →L[ℝ] F')
    (h₁ : ∀ x, ‖T₁ x‖ ≤ ‖x‖) (h₂ : ∀ y, ‖T₂ y‖ ≤ ‖y‖) (p : WithLp 2 (E × F)) :
    ‖withLpContractionProdL T₁ T₂ h₁ h₂ p‖ ≤ ‖p‖ := by
  have hsq : ‖withLpContractionProdL T₁ T₂ h₁ h₂ p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    change ‖WithLp.toLp 2 (T₁ (WithLp.ofLp p).1, T₂ (WithLp.ofLp p).2)‖ ^ 2 ≤ ‖p‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have ha : ‖T₁ (WithLp.ofLp p).1‖ ^ 2 ≤ ‖(WithLp.ofLp p).1‖ ^ 2 := by gcongr; exact h₁ _
    have hb : ‖T₂ (WithLp.ofLp p).2‖ ^ 2 ≤ ‖(WithLp.ofLp p).2‖ ^ 2 := by gcongr; exact h₂ _
    exact add_le_add ha hb
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private def withLpDualEquiv :
    (StrongDual ℝ E × StrongDual ℝ F) ≃L[ℝ] StrongDual ℝ (WithLp 2 (E × F)) where
  toFun p := p.1.comp withLpFstL + p.2.comp withLpSndL
  invFun G := (G.comp withLpInlL, G.comp withLpInrL)
  map_add' p q := by ext v; simp [ContinuousLinearMap.comp_apply]; ring
  map_smul' c p := by ext v; simp [ContinuousLinearMap.comp_apply]
  left_inv p := by
    ext1
    · ext v₁; simp [withLpFstL, withLpSndL, withLpInlL]
    · ext v₂; simp [withLpFstL, withLpSndL, withLpInrL]
  right_inv G := by
    ext v
    have hsplit : v = withLpInlL (WithLp.ofLp v).1 + withLpInrL (WithLp.ofLp v).2 := by
      apply WithLp.ofLp_injective 2; ext1 <;> simp [withLpInlL, withLpInrL]
    conv_rhs => rw [hsplit]
    rw [map_add]
    rfl
  continuous_toFun := by
    have h1 : Continuous (fun p : StrongDual ℝ E × StrongDual ℝ F ↦
        p.1.comp (withLpFstL (E := E) (F := F))) :=
      ((ContinuousLinearMap.compL ℝ (WithLp 2 (E × F)) E ℝ).flip withLpFstL).continuous.comp
        continuous_fst
    have h2 : Continuous (fun p : StrongDual ℝ E × StrongDual ℝ F ↦
        p.2.comp (withLpSndL (E := E) (F := F))) :=
      ((ContinuousLinearMap.compL ℝ (WithLp 2 (E × F)) F ℝ).flip withLpSndL).continuous.comp
        continuous_snd
    exact h1.add h2
  continuous_invFun := by
    have h1 : Continuous (fun G : StrongDual ℝ (WithLp 2 (E × F)) ↦
        G.comp (withLpInlL (E := E) (F := F))) :=
      ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × F)) ℝ).flip withLpInlL).continuous
    have h2 : Continuous (fun G : StrongDual ℝ (WithLp 2 (E × F)) ↦
        G.comp (withLpInrL (E := E) (F := F))) :=
      ((ContinuousLinearMap.compL ℝ F (WithLp 2 (E × F)) ℝ).flip withLpInrL).continuous
    exact h1.prodMk h2

private lemma separableSpace_withLp_prod [SeparableSpace E] [SeparableSpace F] :
    SeparableSpace (WithLp 2 (E × F)) :=
  withLpToLpL_surjective.denseRange.separableSpace withLpToLpL.continuous

private lemma separableSpace_submodule_of_separable [SeparableSpace E] (S : Submodule ℝ E) :
    SeparableSpace S := by
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  exact Topology.IsEmbedding.subtypeVal.separableSpace

end WithLpHelpers

/-! ### 1. Weak Laplace–Beltrami Operator and Higher Surface Spaces $H^2(\Gamma), H^3(\Gamma)$ -/

section SurfaceH2H3

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Variational characterization of the weak Laplace–Beltrami operator $\Delta_\Gamma u = w$:
for all $v \in H^1(\Gamma)$, $\langle \nabla_\Gamma u, \nabla_\Gamma v \rangle_{L^2(\Gamma)} =
-\langle w, v \rangle_{L^2(\Gamma)}$. -/
def HasWeakSurfaceLaplacian (u : SurfaceH1
  (isC1Domain_of_isBoundedCkHolderDomain hΩ)) (w : SurfaceL2 Ω) : Prop :=
  ∀ v : SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ),
    ⟪surfaceGradL (isC1Domain_of_isBoundedCkHolderDomain hΩ) u,
      surfaceGradL (isC1Domain_of_isBoundedCkHolderDomain hΩ) v⟫_ℝ = -⟪w,
      surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) v⟫_ℝ

/-- Unfolding equality for `HasWeakSurfaceLaplacian`. -/
theorem hasWeakSurfaceLaplacian_def (u : SurfaceH1
  (isC1Domain_of_isBoundedCkHolderDomain hΩ)) (w : SurfaceL2 Ω) :
    HasWeakSurfaceLaplacian hΩ u w =
      (∀ v : SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ),
        ⟪surfaceGradL (isC1Domain_of_isBoundedCkHolderDomain hΩ) u,
          surfaceGradL (isC1Domain_of_isBoundedCkHolderDomain hΩ) v⟫_ℝ = -⟪w,
          surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) v⟫_ℝ) := by
  rfl

@[simp]
theorem hasWeakSurfaceLaplacian_iff (u : SurfaceH1
  (isC1Domain_of_isBoundedCkHolderDomain hΩ)) (w : SurfaceL2 Ω) :
    HasWeakSurfaceLaplacian hΩ u w ↔
      ∀ v : SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ),
        ⟪surfaceGradL (isC1Domain_of_isBoundedCkHolderDomain hΩ) u,
          surfaceGradL (isC1Domain_of_isBoundedCkHolderDomain hΩ) v⟫_ℝ = -⟪w,
          surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) v⟫_ℝ :=
  Iff.rfl

/-- Uniqueness of the weak Laplace–Beltrami image $\Delta_\Gamma u \in L^2(\Gamma)$. -/
theorem HasWeakSurfaceLaplacian.unique
    {hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {u : SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ)} {w₁ w₂ : SurfaceL2 Ω}
    (h₁ : HasWeakSurfaceLaplacian hΩ u w₁) (h₂ : HasWeakSurfaceLaplacian hΩ u w₂) :
    w₁ = w₂ := by
  have horth : (fun z : SurfaceL2 Ω ↦ ⟪w₁ - w₂, z⟫_ℝ) ∘
      surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) =
      (fun _ : SurfaceL2 Ω ↦ (0 : ℝ)) ∘
        surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) := by
    funext v
    simp only [Function.comp_apply, inner_sub_left]
    linarith [h₁ v, h₂ v]
  have hconst : (fun z : SurfaceL2 Ω ↦ ⟪w₁ - w₂, z⟫_ℝ) = fun _ ↦ 0 :=
    (denseRange_surfaceValueL
      (isC1Domain_of_isBoundedCkHolderDomain hΩ)).equalizer (continuous_const.inner continuous_id)
      continuous_const horth
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (congrFun hconst (w₁ - w₂)))

/-- Constants have zero weak surface Laplacian. -/
theorem hasWeakSurfaceLaplacian_constSurfaceH1 (c : ℝ) :
    HasWeakSurfaceLaplacian hΩ (constSurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) c) 0 := by
  rw [hasWeakSurfaceLaplacian_iff]
  intro v
  rw [surfaceGradL_constSurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ), inner_zero_left,
    inner_zero_left, neg_zero]

/-- The closed graph submodule $H^2(\Gamma) \subseteq H^1(\Gamma) \times L^2(\Gamma)$ of the weak
Laplace–Beltrami operator. -/
def surfaceH2Submodule : Submodule ℝ (WithLp 2 (SurfaceH1
  (isC1Domain_of_isBoundedCkHolderDomain hΩ) × SurfaceL2 Ω)) where
  carrier := { p | HasWeakSurfaceLaplacian hΩ (WithLp.ofLp p).1 (WithLp.ofLp p).2 }
  zero_mem' := fun v ↦ by
    simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, map_zero, inner_zero_left, neg_zero]
  add_mem' := fun {p q} hp hq v ↦ by
    simp only [Set.mem_ofPred_eq, hasWeakSurfaceLaplacian_iff] at hp hq ⊢
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add, inner_add_left, hp v, hq v]
    ring
  smul_mem' := fun c {p} hp v ↦ by
    simp only [Set.mem_ofPred_eq, hasWeakSurfaceLaplacian_iff] at hp ⊢
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, map_smul, real_inner_smul_left, hp v]
    ring

/-- Unfolding equality for `surfaceH2Submodule`. -/
theorem surfaceH2Submodule_def :
    (surfaceH2Submodule hΩ : Set (WithLp 2 (SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) ×
      SurfaceL2 Ω))) =
      { p | HasWeakSurfaceLaplacian hΩ (WithLp.ofLp p).1 (WithLp.ofLp p).2 } := by
  rfl

/-- Unfolding membership in `surfaceH2Submodule`. -/
@[simp]
theorem mem_surfaceH2Submodule_iff (p : WithLp 2 (SurfaceH1
  (isC1Domain_of_isBoundedCkHolderDomain hΩ) × SurfaceL2 Ω)) :
    p ∈ surfaceH2Submodule hΩ ↔
      HasWeakSurfaceLaplacian hΩ (WithLp.ofLp p).1 (WithLp.ofLp p).2 :=
  Iff.rfl

/-- `surfaceH2Submodule hΩ` is closed in $H^1(\Gamma) \times L^2(\Gamma)$. -/
theorem isClosed_surfaceH2Submodule :
    IsClosed (surfaceH2Submodule hΩ : Set (WithLp 2 (SurfaceH1
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) × SurfaceL2 Ω))) := by
  have heq : (surfaceH2Submodule hΩ : Set (WithLp 2 (SurfaceH1
    (isC1Domain_of_isBoundedCkHolderDomain hΩ) × SurfaceL2 Ω))) =
      ⋂ v : SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ),
        { p : WithLp 2 (SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) × SurfaceL2 Ω) |
        ⟪surfaceGradL (isC1Domain_of_isBoundedCkHolderDomain hΩ) (withLpFstL p),
          surfaceGradL (isC1Domain_of_isBoundedCkHolderDomain hΩ) v⟫_ℝ =
          -⟪withLpSndL p, surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) v⟫_ℝ } := by
    ext p; simp [mem_surfaceH2Submodule_iff, hasWeakSurfaceLaplacian_iff, withLpFstL, withLpSndL]
  rw [heq]
  refine isClosed_iInter fun v ↦ isClosed_eq ?_ ?_
  · exact ((surfaceGradL (isC1Domain_of_isBoundedCkHolderDomain hΩ)).continuous.comp
      withLpFstL.continuous).inner continuous_const
  · exact (withLpSndL.continuous.inner continuous_const).neg

/-- Second-order boundary Sobolev Hilbert space $H^2(\Gamma)$ equipped with the graph inner
product of $\Delta_\Gamma$, packaged as a nominal structure to avoid nested-submodule typeclass
diamonds. -/
@[ext]
structure SurfaceH2
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin d)))) : Type where
  /-- The underlying closed-graph element in `surfaceH2Submodule hΩ`. -/
  toSubmodule : surfaceH2Submodule hΩ

/-- Normed additive commutative group structure on `SurfaceH2 hΩ` induced by the ambient
$\ell^2$ graph norm on $H^1(\Gamma) \times L^2(\Gamma)$. -/
instance instNormedAddCommGroupSurfaceH2 : NormedAddCommGroup (SurfaceH2 hΩ) := by
  let _ : Zero (SurfaceH2 hΩ) := ⟨⟨⟨0, (surfaceH2Submodule hΩ).zero_mem⟩⟩⟩
  let _ : Add (SurfaceH2 hΩ) :=
    ⟨fun u v ↦ ⟨⟨u.toSubmodule.1 + v.toSubmodule.1,
      (surfaceH2Submodule hΩ).add_mem u.toSubmodule.2 v.toSubmodule.2⟩⟩⟩
  let _ : Neg (SurfaceH2 hΩ) :=
    ⟨fun u ↦ ⟨⟨-u.toSubmodule.1, (surfaceH2Submodule hΩ).neg_mem u.toSubmodule.2⟩⟩⟩
  let _ : Sub (SurfaceH2 hΩ) :=
    ⟨fun u v ↦ ⟨⟨u.toSubmodule.1 - v.toSubmodule.1,
      (surfaceH2Submodule hΩ).sub_mem u.toSubmodule.2 v.toSubmodule.2⟩⟩⟩
  let _ : SMul ℕ (SurfaceH2 hΩ) :=
    ⟨fun n u ↦ ⟨⟨n • u.toSubmodule.1,
      (surfaceH2Submodule hΩ).toAddSubgroup.nsmul_mem u.toSubmodule.2 n⟩⟩⟩
  let _ : SMul ℤ (SurfaceH2 hΩ) :=
    ⟨fun n u ↦ ⟨⟨n • u.toSubmodule.1,
      (surfaceH2Submodule hΩ).toAddSubgroup.zsmul_mem u.toSubmodule.2 n⟩⟩⟩
  let _ : AddCommGroup (SurfaceH2 hΩ) :=
    Function.Injective.addCommGroup (fun u : SurfaceH2 hΩ ↦ u.toSubmodule.1)
      (fun _ _ h ↦ SurfaceH2.ext (Subtype.ext h))
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let toAmb : SurfaceH2 hΩ →+ WithLp 2 (SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) ×
    SurfaceL2 Ω) :=
    ⟨⟨fun u ↦ u.toSubmodule.1, rfl⟩, fun _ _ ↦ rfl⟩
  exact NormedAddCommGroup.induced (SurfaceH2 hΩ) (WithLp 2 (SurfaceH1
    (isC1Domain_of_isBoundedCkHolderDomain hΩ) × SurfaceL2 Ω))
    toAmb (fun _ _ h ↦ SurfaceH2.ext (Subtype.ext h))

/-- Real inner product space structure on `SurfaceH2 hΩ` induced by the $\ell^2$ product inner
product on $H^1(\Gamma) \times L^2(\Gamma)$. -/
instance instInnerProductSpaceSurfaceH2 : InnerProductSpace ℝ (SurfaceH2 hΩ) where
  smul c u := ⟨⟨c • u.toSubmodule.1, (surfaceH2Submodule hΩ).smul_mem c u.toSubmodule.2⟩⟩
  mul_smul a b u := SurfaceH2.ext (Subtype.ext (mul_smul a b u.toSubmodule.1))
  one_smul u := SurfaceH2.ext (Subtype.ext (one_smul ℝ u.toSubmodule.1))
  smul_zero a := SurfaceH2.ext (Subtype.ext (smul_zero a))
  smul_add a u v := SurfaceH2.ext (Subtype.ext (smul_add a u.toSubmodule.1 v.toSubmodule.1))
  add_smul a b u := SurfaceH2.ext (Subtype.ext (add_smul a b u.toSubmodule.1))
  zero_smul u := SurfaceH2.ext (Subtype.ext (zero_smul ℝ u.toSubmodule.1))
  norm_smul_le a u := norm_smul_le a u.toSubmodule.1
  inner u v := ⟪u.toSubmodule.1, v.toSubmodule.1⟫_ℝ
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) u.toSubmodule.1
  conj_inner_symm u v := inner_conj_symm u.toSubmodule.1 v.toSubmodule.1
  add_left u v w := inner_add_left u.toSubmodule.1 v.toSubmodule.1 w.toSubmodule.1
  smul_left u v r := inner_smul_left u.toSubmodule.1 v.toSubmodule.1 r

private def surfaceH2IsoSubmodule : SurfaceH2 hΩ ≃ᵢ surfaceH2Submodule hΩ where
  toFun := SurfaceH2.toSubmodule
  invFun := SurfaceH2.mk
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

/-- Completeness of `SurfaceH2 hΩ`. -/
instance instCompleteSpaceSurfaceH2 : CompleteSpace (SurfaceH2 hΩ) :=
  (surfaceH2IsoSubmodule hΩ).completeSpace_iff.mpr
    (isClosed_surfaceH2Submodule hΩ).completeSpace_coe

/-- Separability of `SurfaceH2 hΩ`. -/
instance instSeparableSpaceSurfaceH2 : SeparableSpace (SurfaceH2 hΩ) := by
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ.isBoundedLipschitzDomain
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have _ : SeparableSpace (WithLp 2 (SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) ×
    SurfaceL2 Ω)) := separableSpace_withLp_prod
  have _ : SeparableSpace (surfaceH2Submodule hΩ) :=
    separableSpace_submodule_of_separable (surfaceH2Submodule hΩ)
  exact (surfaceH2IsoSubmodule hΩ).toHomeomorph.symm.surjective.denseRange.separableSpace
    (surfaceH2IsoSubmodule hΩ).toHomeomorph.symm.continuous

/-- Continuous inclusion $H^2(\Gamma) \hookrightarrow H^1(\Gamma)$. -/
def surfaceH2ToH1L : SurfaceH2 hΩ →L[ℝ] SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (WithLp.ofLp u.toSubmodule.1).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by rw [one_mul]; exact norm_withLpFstL_le u.toSubmodule.1)

/-- Unfolding equality for `surfaceH2ToH1L`. -/
theorem surfaceH2ToH1L_def :
    (surfaceH2ToH1L hΩ : SurfaceH2 hΩ → SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ)) =
      fun u ↦ (WithLp.ofLp u.toSubmodule.1).1 := by
  rfl

@[simp]
theorem surfaceH2ToH1L_apply (u : SurfaceH2 hΩ) :
    surfaceH2ToH1L hΩ u = (WithLp.ofLp u.toSubmodule.1).1 := by
  rfl

/-- Contraction bound for `surfaceH2ToH1L`. -/
theorem norm_surfaceH2ToH1L_le (u : SurfaceH2 hΩ) : ‖surfaceH2ToH1L hΩ u‖ ≤ ‖u‖ :=
  norm_withLpFstL_le u.toSubmodule.1

/-- Operator-norm contraction bound for `surfaceH2ToH1L`. -/
theorem opNorm_surfaceH2ToH1L_le_one : ‖surfaceH2ToH1L hΩ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_surfaceH2ToH1L_le hΩ u

/-- The weak Laplace–Beltrami operator $\Delta_\Gamma : H^2(\Gamma) \to L^2(\Gamma)$. -/
def surfaceLaplacianL : SurfaceH2 hΩ →L[ℝ] SurfaceL2 Ω :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (WithLp.ofLp u.toSubmodule.1).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by rw [one_mul]; exact norm_withLpSndL_le u.toSubmodule.1)

/-- Unfolding equality for `surfaceLaplacianL`. -/
theorem surfaceLaplacianL_def :
    (surfaceLaplacianL hΩ : SurfaceH2 hΩ → SurfaceL2 Ω) =
      fun u ↦ (WithLp.ofLp u.toSubmodule.1).2 := by
  rfl

@[simp]
theorem surfaceLaplacianL_apply (u : SurfaceH2 hΩ) :
    surfaceLaplacianL hΩ u = (WithLp.ofLp u.toSubmodule.1).2 := by
  rfl

/-- Contraction bound for `surfaceLaplacianL`. -/
theorem norm_surfaceLaplacianL_le (u : SurfaceH2 hΩ) : ‖surfaceLaplacianL hΩ u‖ ≤ ‖u‖ :=
  norm_withLpSndL_le u.toSubmodule.1

/-- Injectivity of `surfaceH2ToH1L` (follows from uniqueness of the weak surface Laplacian). -/
theorem surfaceH2ToH1L_injective : Function.Injective (surfaceH2ToH1L hΩ) := by
  intro u v huv
  apply SurfaceH2.ext
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  refine Prod.ext huv ?_
  have hu : HasWeakSurfaceLaplacian hΩ (surfaceH2ToH1L hΩ u) (surfaceLaplacianL hΩ u) :=
    (mem_surfaceH2Submodule_iff hΩ u.toSubmodule.1).mp u.toSubmodule.2
  have hv : HasWeakSurfaceLaplacian hΩ (surfaceH2ToH1L hΩ v) (surfaceLaplacianL hΩ v) :=
    (mem_surfaceH2Submodule_iff hΩ v.toSubmodule.1).mp v.toSubmodule.2
  rw [huv] at hu
  exact hu.unique hv

/-- Exact Hilbert inner product on `SurfaceH2 hΩ`. -/
theorem inner_surfaceH2 (u v : SurfaceH2 hΩ) :
    ⟪u, v⟫_ℝ = ⟪surfaceH2ToH1L hΩ u, surfaceH2ToH1L hΩ v⟫_ℝ +
      ⟪surfaceLaplacianL hΩ u, surfaceLaplacianL hΩ v⟫_ℝ :=
  WithLp.prod_inner_apply u.toSubmodule.1 v.toSubmodule.1

/-- Exact Hilbert norm-squared formula on `SurfaceH2 hΩ`. -/
theorem norm_surfaceH2_sq (u : SurfaceH2 hΩ) :
    ‖u‖ ^ 2 = ‖surfaceH2ToH1L hΩ u‖ ^ 2 + ‖surfaceLaplacianL hΩ u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.toSubmodule.1

/-- Integration by parts for the weak Laplace–Beltrami operator $\Delta_\Gamma$. -/
theorem inner_surfaceLaplacianL (u : SurfaceH2 hΩ) (v : SurfaceH1
  (isC1Domain_of_isBoundedCkHolderDomain hΩ)) :
    ⟪surfaceLaplacianL hΩ u, surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) v⟫_ℝ =
      -⟪surfaceGradL (isC1Domain_of_isBoundedCkHolderDomain hΩ) (surfaceH2ToH1L hΩ u),
        surfaceGradL (isC1Domain_of_isBoundedCkHolderDomain hΩ) v⟫_ℝ := by
  have hu : HasWeakSurfaceLaplacian hΩ (surfaceH2ToH1L hΩ u) (surfaceLaplacianL hΩ u) :=
    (mem_surfaceH2Submodule_iff hΩ u.toSubmodule.1).mp u.toSubmodule.2
  linarith [(hasWeakSurfaceLaplacian_iff hΩ _ _).mp hu v]

/-- Nonnegativity of $-\Delta_\Gamma$: $0 \le -\langle \Delta_\Gamma u, u \rangle_{L^2(\Gamma)}$. -/
theorem inner_neg_surfaceLaplacianL_self (u : SurfaceH2 hΩ) :
    0 ≤ -⟪surfaceLaplacianL hΩ u,
      surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) (surfaceH2ToH1L hΩ u)⟫_ℝ := by
  rw [inner_surfaceLaplacianL, neg_neg, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Constant-function embedding $\mathbb{R} \to H^2(\Gamma)$. -/
def constSurfaceH2 (c : ℝ) : SurfaceH2 hΩ :=
  ⟨⟨WithLp.toLp 2 (constSurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) c, 0),
    (mem_surfaceH2Submodule_iff hΩ _).mpr (hasWeakSurfaceLaplacian_constSurfaceH1 hΩ c)⟩⟩

/-- Unfolding equality for `constSurfaceH2`. -/
theorem constSurfaceH2_def (c : ℝ) :
    constSurfaceH2 hΩ c =
      ⟨⟨WithLp.toLp 2 (constSurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) c, 0),
        (mem_surfaceH2Submodule_iff hΩ _).mpr (hasWeakSurfaceLaplacian_constSurfaceH1 hΩ c)⟩⟩ := by
  rfl

theorem surfaceH2ToH1L_constSurfaceH2 (c : ℝ) :
    surfaceH2ToH1L hΩ (constSurfaceH2 hΩ c) =
      constSurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) c := by
  rfl

theorem surfaceLaplacianL_constSurfaceH2 (c : ℝ) :
    surfaceLaplacianL hΩ (constSurfaceH2 hΩ c) = 0 := by
  rfl

/-- The third-order boundary Sobolev submodule
$H^3(\Gamma) \subseteq H^2(\Gamma) \times H^1(\Gamma)$ consisting of pairs $(u, w)$ with
$\Delta_\Gamma u = w$ in $L^2(\Gamma)$. -/
def surfaceH3Submodule : Submodule ℝ (WithLp 2 (SurfaceH2 hΩ ×
  SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ))) where
  carrier :=
    { p | surfaceLaplacianL hΩ (WithLp.ofLp p).1 =
    surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) (WithLp.ofLp p).2 }
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, map_zero]
  add_mem' := fun {p q} hp hq ↦ by
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add, hp, hq]
  smul_mem' := fun c {p} hp ↦ by
    simp only [Set.mem_ofPred_eq] at hp ⊢
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, map_smul, hp]

/-- Unfolding equality for `surfaceH3Submodule`. -/
theorem surfaceH3Submodule_def :
    (surfaceH3Submodule hΩ : Set (WithLp 2 (SurfaceH2 hΩ ×
      SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ)))) =
      { p | surfaceLaplacianL hΩ (WithLp.ofLp p).1 =
        surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) (WithLp.ofLp p).2 } := by
  rfl

@[simp]
theorem mem_surfaceH3Submodule_iff (p : WithLp 2 (SurfaceH2 hΩ ×
  SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ))) :
    p ∈ surfaceH3Submodule hΩ ↔
      surfaceLaplacianL hΩ (WithLp.ofLp p).1 =
        surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) (WithLp.ofLp p).2 :=
  Iff.rfl

/-- `surfaceH3Submodule hΩ` is closed in $H^2(\Gamma) \times H^1(\Gamma)$. -/
theorem isClosed_surfaceH3Submodule :
    IsClosed (surfaceH3Submodule hΩ : Set (WithLp 2 (SurfaceH2 hΩ ×
      SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ)))) := by
  have heq : (surfaceH3Submodule hΩ : Set (WithLp 2 (SurfaceH2 hΩ ×
    SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ)))) =
      { p | surfaceLaplacianL hΩ (withLpFstL p) =
        surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) (withLpSndL p) } := rfl
  rw [heq]
  exact isClosed_eq ((surfaceLaplacianL hΩ).continuous.comp withLpFstL.continuous)
    ((surfaceValueL
      (isC1Domain_of_isBoundedCkHolderDomain hΩ)).continuous.comp withLpSndL.continuous)

/-- Third-order boundary Sobolev Hilbert space $H^3(\Gamma)$, packaged as a nominal structure
with direct Hilbert-space instances to avoid nested-submodule typeclass timeouts and diamonds. -/
@[ext]
structure SurfaceH3
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin d)))) : Type where
  /-- The underlying closed-graph element in `surfaceH3Submodule hΩ`. -/
  toSubmodule : surfaceH3Submodule hΩ

/-- Normed additive commutative group structure on `SurfaceH3 hΩ` induced by the ambient
$\ell^2$ graph norm on $H^2(\Gamma) \times H^1(\Gamma)$. -/
instance instNormedAddCommGroupSurfaceH3 : NormedAddCommGroup (SurfaceH3 hΩ) := by
  let _ : Zero (SurfaceH3 hΩ) := ⟨⟨⟨0, (surfaceH3Submodule hΩ).zero_mem⟩⟩⟩
  let _ : Add (SurfaceH3 hΩ) :=
    ⟨fun u v ↦ ⟨⟨u.toSubmodule.1 + v.toSubmodule.1,
      (surfaceH3Submodule hΩ).add_mem u.toSubmodule.2 v.toSubmodule.2⟩⟩⟩
  let _ : Neg (SurfaceH3 hΩ) :=
    ⟨fun u ↦ ⟨⟨-u.toSubmodule.1, (surfaceH3Submodule hΩ).neg_mem u.toSubmodule.2⟩⟩⟩
  let _ : Sub (SurfaceH3 hΩ) :=
    ⟨fun u v ↦ ⟨⟨u.toSubmodule.1 - v.toSubmodule.1,
      (surfaceH3Submodule hΩ).sub_mem u.toSubmodule.2 v.toSubmodule.2⟩⟩⟩
  let _ : SMul ℕ (SurfaceH3 hΩ) :=
    ⟨fun n u ↦ ⟨⟨n • u.toSubmodule.1,
      (surfaceH3Submodule hΩ).toAddSubgroup.nsmul_mem u.toSubmodule.2 n⟩⟩⟩
  let _ : SMul ℤ (SurfaceH3 hΩ) :=
    ⟨fun n u ↦ ⟨⟨n • u.toSubmodule.1,
      (surfaceH3Submodule hΩ).toAddSubgroup.zsmul_mem u.toSubmodule.2 n⟩⟩⟩
  let _ : AddCommGroup (SurfaceH3 hΩ) :=
    Function.Injective.addCommGroup (fun u : SurfaceH3 hΩ ↦ u.toSubmodule.1)
      (fun _ _ h ↦ SurfaceH3.ext (Subtype.ext h))
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let toAmb : SurfaceH3 hΩ →+ WithLp 2 (SurfaceH2 hΩ ×
    SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ)) :=
    ⟨⟨fun u ↦ u.toSubmodule.1, rfl⟩, fun _ _ ↦ rfl⟩
  exact NormedAddCommGroup.induced (SurfaceH3 hΩ) (WithLp 2 (SurfaceH2 hΩ ×
    SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ)))
    toAmb (fun _ _ h ↦ SurfaceH3.ext (Subtype.ext h))

/-- Real inner product space structure on `SurfaceH3 hΩ` induced by the $\ell^2$ product inner
product on $H^2(\Gamma) \times H^1(\Gamma)$. -/
instance instInnerProductSpaceSurfaceH3 : InnerProductSpace ℝ (SurfaceH3 hΩ) where
  smul c u := ⟨⟨c • u.toSubmodule.1, (surfaceH3Submodule hΩ).smul_mem c u.toSubmodule.2⟩⟩
  mul_smul a b u := SurfaceH3.ext (Subtype.ext (mul_smul a b u.toSubmodule.1))
  one_smul u := SurfaceH3.ext (Subtype.ext (one_smul ℝ u.toSubmodule.1))
  smul_zero a := SurfaceH3.ext (Subtype.ext (smul_zero a))
  smul_add a u v := SurfaceH3.ext (Subtype.ext (smul_add a u.toSubmodule.1 v.toSubmodule.1))
  add_smul a b u := SurfaceH3.ext (Subtype.ext (add_smul a b u.toSubmodule.1))
  zero_smul u := SurfaceH3.ext (Subtype.ext (zero_smul ℝ u.toSubmodule.1))
  norm_smul_le a u := norm_smul_le a u.toSubmodule.1
  inner u v := ⟪u.toSubmodule.1, v.toSubmodule.1⟫_ℝ
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) u.toSubmodule.1
  conj_inner_symm u v := inner_conj_symm u.toSubmodule.1 v.toSubmodule.1
  add_left u v w := inner_add_left u.toSubmodule.1 v.toSubmodule.1 w.toSubmodule.1
  smul_left u v r := inner_smul_left u.toSubmodule.1 v.toSubmodule.1 r

private def surfaceH3IsoSubmodule : SurfaceH3 hΩ ≃ᵢ surfaceH3Submodule hΩ where
  toFun := SurfaceH3.toSubmodule
  invFun := SurfaceH3.mk
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

/-- Completeness of `SurfaceH3 hΩ`. -/
instance instCompleteSpaceSurfaceH3 : CompleteSpace (SurfaceH3 hΩ) :=
  (surfaceH3IsoSubmodule hΩ).completeSpace_iff.mpr
    (isClosed_surfaceH3Submodule hΩ).completeSpace_coe

/-- Separability of `SurfaceH3 hΩ`. -/
instance instSeparableSpaceSurfaceH3 : SeparableSpace (SurfaceH3 hΩ) := by
  have _ : SeparableSpace (WithLp 2 (SurfaceH2 hΩ ×
    SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ))) := separableSpace_withLp_prod
  have _ : SeparableSpace (surfaceH3Submodule hΩ) :=
    separableSpace_submodule_of_separable (surfaceH3Submodule hΩ)
  exact (surfaceH3IsoSubmodule hΩ).toHomeomorph.symm.surjective.denseRange.separableSpace
    (surfaceH3IsoSubmodule hΩ).toHomeomorph.symm.continuous

/-- Continuous inclusion $H^3(\Gamma) \hookrightarrow H^2(\Gamma)$. -/
def surfaceH3ToH2L : SurfaceH3 hΩ →L[ℝ] SurfaceH2 hΩ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (WithLp.ofLp u.toSubmodule.1).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by rw [one_mul]; exact norm_withLpFstL_le u.toSubmodule.1)

/-- Unfolding equality for `surfaceH3ToH2L`. -/
theorem surfaceH3ToH2L_def :
    (surfaceH3ToH2L hΩ : SurfaceH3 hΩ → SurfaceH2 hΩ) =
      fun u ↦ (WithLp.ofLp u.toSubmodule.1).1 := by
  rfl

@[simp]
theorem surfaceH3ToH2L_apply (u : SurfaceH3 hΩ) :
    surfaceH3ToH2L hΩ u = (WithLp.ofLp u.toSubmodule.1).1 := by
  rfl

/-- Contraction bound for `surfaceH3ToH2L`. -/
theorem norm_surfaceH3ToH2L_le (u : SurfaceH3 hΩ) : ‖surfaceH3ToH2L hΩ u‖ ≤ ‖u‖ :=
  norm_withLpFstL_le u.toSubmodule.1

/-- Operator-norm contraction bound for `surfaceH3ToH2L`. -/
theorem opNorm_surfaceH3ToH2L_le_one : ‖surfaceH3ToH2L hΩ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_surfaceH3ToH2L_le hΩ u

/-- The Laplace–Beltrami operator viewed as a bounded map $H^3(\Gamma) \to H^1(\Gamma)$. -/
def surfaceH3LaplacianH1L : SurfaceH3 hΩ →L[ℝ] SurfaceH1
  (isC1Domain_of_isBoundedCkHolderDomain hΩ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (WithLp.ofLp u.toSubmodule.1).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by rw [one_mul]; exact norm_withLpSndL_le u.toSubmodule.1)

/-- Unfolding equality for `surfaceH3LaplacianH1L`. -/
theorem surfaceH3LaplacianH1L_def :
    (surfaceH3LaplacianH1L hΩ : SurfaceH3 hΩ →
      SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ)) =
      fun u ↦ (WithLp.ofLp u.toSubmodule.1).2 := by
  rfl

@[simp]
theorem surfaceH3LaplacianH1L_apply (u : SurfaceH3 hΩ) :
    surfaceH3LaplacianH1L hΩ u = (WithLp.ofLp u.toSubmodule.1).2 := by
  rfl

/-- Contraction bound for `surfaceH3LaplacianH1L`. -/
theorem norm_surfaceH3LaplacianH1L_le (u : SurfaceH3 hΩ) :
    ‖surfaceH3LaplacianH1L hΩ u‖ ≤ ‖u‖ :=
  norm_withLpSndL_le u.toSubmodule.1

/-- Operator-norm contraction bound for `surfaceH3LaplacianH1L`. -/
theorem opNorm_surfaceH3LaplacianH1L_le_one : ‖surfaceH3LaplacianH1L hΩ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_surfaceH3LaplacianH1L_le hΩ u

/-- Extensionality on `SurfaceH3 hΩ` via its $H^2(\Gamma)$ and $H^1(\Gamma)$ components. -/
theorem surfaceH3_ext {hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {u v : SurfaceH3 hΩ} (h2 : surfaceH3ToH2L hΩ u = surfaceH3ToH2L hΩ v)
    (h1 : surfaceH3LaplacianH1L hΩ u = surfaceH3LaplacianH1L hΩ v) : u = v := by
  apply SurfaceH3.ext
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext h2 h1

/-- Compatibility between `surfaceH3LaplacianH1L` and `surfaceLaplacianL`. -/
theorem surfaceValueL_surfaceH3LaplacianH1L (u : SurfaceH3 hΩ) :
    surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) (surfaceH3LaplacianH1L hΩ u) =
      surfaceLaplacianL hΩ (surfaceH3ToH2L hΩ u) :=
  ((mem_surfaceH3Submodule_iff hΩ u.toSubmodule.1).mp u.toSubmodule.2).symm

/-- Exact Hilbert inner product on `SurfaceH3 hΩ`. -/
theorem inner_surfaceH3 (u v : SurfaceH3 hΩ) :
    ⟪u, v⟫_ℝ = ⟪surfaceH3ToH2L hΩ u, surfaceH3ToH2L hΩ v⟫_ℝ +
      ⟪surfaceH3LaplacianH1L hΩ u, surfaceH3LaplacianH1L hΩ v⟫_ℝ :=
  WithLp.prod_inner_apply u.toSubmodule.1 v.toSubmodule.1

/-- Exact Hilbert norm-squared formula on `SurfaceH3 hΩ`. -/
theorem norm_surfaceH3_sq (u : SurfaceH3 hΩ) :
    ‖u‖ ^ 2 = ‖surfaceH3ToH2L hΩ u‖ ^ 2 + ‖surfaceH3LaplacianH1L hΩ u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.toSubmodule.1

/-- Constant-function embedding $\mathbb{R} \to H^3(\Gamma)$. -/
def constSurfaceH3 (c : ℝ) : SurfaceH3 hΩ :=
  ⟨⟨WithLp.toLp 2 (constSurfaceH2 hΩ c, 0),
    (mem_surfaceH3Submodule_iff hΩ _).mpr (by
      simp only [surfaceLaplacianL_constSurfaceH2, map_zero])⟩⟩

/-- Unfolding equality for `constSurfaceH3`. -/
theorem constSurfaceH3_def (c : ℝ) :
    constSurfaceH3 hΩ c =
      ⟨⟨WithLp.toLp 2 (constSurfaceH2 hΩ c, 0),
        (mem_surfaceH3Submodule_iff hΩ _).mpr (by
          simp only [surfaceLaplacianL_constSurfaceH2, map_zero])⟩⟩ := by
  rfl

theorem surfaceH3ToH2L_constSurfaceH3 (c : ℝ) :
    surfaceH3ToH2L hΩ (constSurfaceH3 hΩ c) = constSurfaceH2 hΩ c := by
  rfl

theorem surfaceH3LaplacianH1L_constSurfaceH3 (c : ℝ) :
    surfaceH3LaplacianH1L hΩ (constSurfaceH3 hΩ c) = 0 := by
  rfl

end SurfaceH2H3

/-! ### 2. Bulk–Surface Product Hilbert Scale, Gelfand Triple, Dual Pairing, and Averages -/

section BulkSurfaceScale

variable {d : ℕ}

/-- Bulk square-integrable space $L^2(\Omega)$. -/
abbrev BulkL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
    (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Bulk first-order Sobolev Hilbert space $H^1(\Omega) = W^{1,2}(\Omega)$. -/
abbrev BulkH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2

/-- Bulk second-order Sobolev space $H^2(\Omega) = W^{2,2}(\Omega)$. -/
abbrev BulkH2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 2

/-- Bulk third-order Sobolev space $H^3(\Omega) = W^{3,2}(\Omega)$. -/
abbrev BulkH3 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 3

/-- Bulk–surface pivot Hilbert space
$\mathbb{H} = \mathcal{H}^0 = L^2(\Omega) \times L^2(\Gamma)$. -/
abbrev BulkSurfaceL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  WithLp 2 (BulkL2 Ω × SurfaceL2 Ω)

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Bulk–surface energy Hilbert space
$\mathbb{V} = \mathcal{H}^1 = H^1(\Omega) \times H^1(\Gamma)$. -/
abbrev BulkSurfaceH1 := WithLp 2 (BulkH1 Ω × SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ))

/-- Second-order bulk–surface product space
$\mathcal{H}^2 = H^2(\Omega) \times H^2(\Gamma)$. -/
abbrev BulkSurfaceH2 := WithLp 2 (BulkH2 Ω × SurfaceH2 hΩ)

/-- Third-order bulk–surface product space
$\mathcal{H}^3 = H^3(\Omega) \times H^3(\Gamma)$. -/
abbrev BulkSurfaceH3 := WithLp 2 (BulkH3 Ω × SurfaceH3 hΩ)

/-- Exact Hilbert inner product on $\mathbb{H} = L^2(\Omega) \times L^2(\Gamma)$. -/
theorem inner_bulkSurfaceL2 (u v : BulkSurfaceL2 Ω) :
    ⟪u, v⟫_ℝ = ⟪(WithLp.ofLp u).1, (WithLp.ofLp v).1⟫_ℝ +
      ⟪(WithLp.ofLp u).2, (WithLp.ofLp v).2⟫_ℝ :=
  WithLp.prod_inner_apply u v

/-- Exact Hilbert norm-squared on $\mathbb{H} = L^2(\Omega) \times L^2(\Gamma)$. -/
theorem norm_bulkSurfaceL2_sq (u : BulkSurfaceL2 Ω) :
    ‖u‖ ^ 2 = ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u

/-- Exact Hilbert inner product on $\mathbb{V} = H^1(\Omega) \times H^1(\Gamma)$. -/
theorem inner_bulkSurfaceH1
    {hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    (u v : BulkSurfaceH1 hΩ) :
    ⟪u, v⟫_ℝ = ⟪(WithLp.ofLp u).1, (WithLp.ofLp v).1⟫_ℝ +
      ⟪(WithLp.ofLp u).2, (WithLp.ofLp v).2⟫_ℝ :=
  WithLp.prod_inner_apply u v

/-- Exact Hilbert norm-squared on $\mathbb{V} = H^1(\Omega) \times H^1(\Gamma)$. -/
theorem norm_bulkSurfaceH1_sq
    {hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    (u : BulkSurfaceH1 hΩ) :
    ‖u‖ ^ 2 = ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u

/-- Exact norm-squared formula on $\mathcal{H}^2 = H^2(\Omega) \times H^2(\Gamma)$. -/
theorem norm_bulkSurfaceH2_sq
    {hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    (u : BulkSurfaceH2 hΩ) :
    ‖u‖ ^ 2 = ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u

/-- Exact norm-squared formula on $\mathcal{H}^3 = H^3(\Omega) \times H^3(\Gamma)$. -/
theorem norm_bulkSurfaceH3_sq
    {hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    (u : BulkSurfaceH3 hΩ) :
    ‖u‖ ^ 2 = ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u

/-- Continuous embedding $\iota : \mathbb{V} \hookrightarrow \mathbb{H}$ of
$H^1(\Omega) \times H^1(\Gamma)$ into $L^2(\Omega) \times L^2(\Gamma)$. -/
def bulkSurfaceH1ToL2L : BulkSurfaceH1 hΩ →L[ℝ] BulkSurfaceL2 Ω :=
  withLpContractionProdL
    (W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := Ω) (p := 2))
    (surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ))
    (fun u ↦ by rw [W1p.valueL_apply]; exact W1p.norm_value_le u)
    (norm_surfaceValueL_le (isC1Domain_of_isBoundedCkHolderDomain hΩ))

/-- Unfolding equality for `bulkSurfaceH1ToL2L`. -/
theorem bulkSurfaceH1ToL2L_def :
    (bulkSurfaceH1ToL2L hΩ : BulkSurfaceH1 hΩ → BulkSurfaceL2 Ω) =
      fun u ↦ WithLp.toLp 2 (W1p.valueL (WithLp.ofLp u).1,
        surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) (WithLp.ofLp u).2) := by
  rfl

@[simp]
theorem bulkSurfaceH1ToL2L_apply (u : BulkSurfaceH1 hΩ) :
    bulkSurfaceH1ToL2L hΩ u =
      WithLp.toLp 2 (W1p.valueL (WithLp.ofLp u).1,
        surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) (WithLp.ofLp u).2) := by
  rfl

/-- Contraction bound for `bulkSurfaceH1ToL2L`. -/
theorem norm_bulkSurfaceH1ToL2L_le (u : BulkSurfaceH1 hΩ) :
    ‖bulkSurfaceH1ToL2L hΩ u‖ ≤ ‖u‖ :=
  norm_withLpContractionProdL_le
    (W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := Ω) (p := 2))
    (surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ))
    (fun v ↦ by rw [W1p.valueL_apply]; exact W1p.norm_value_le v)
    (norm_surfaceValueL_le (isC1Domain_of_isBoundedCkHolderDomain hΩ)) u

/-- Density of `W1p.valueL : BulkH1 Ω →L[ℝ] BulkL2 Ω` in $L^2(\Omega)$. -/
theorem denseRange_bulkH1ValueL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    DenseRange (W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Omega := Ω) (p := 2)) := by
  refine (W1p0.denseRange_valueL_two
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := Ω)).mono ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨(u : W1p volume Ω 2), by simp [W1p0.valueL_apply, W1p.valueL_apply]⟩

/-- Density of the bulk–surface embedding $\mathbb{V} \hookrightarrow \mathbb{H}$. -/
theorem denseRange_bulkSurfaceH1ToL2L : DenseRange (bulkSurfaceH1ToL2L hΩ) := by
  have hprod : DenseRange (Prod.map
      (W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := Ω) (p := 2))
      (surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ))) :=
    (denseRange_bulkH1ValueL Ω).prodMap (denseRange_surfaceValueL
      (isC1Domain_of_isBoundedCkHolderDomain hΩ))
  have hcomp : DenseRange (withLpToLpL ∘ Prod.map
      (W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := Ω) (p := 2))
      (surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ))) :=
    withLpToLpL_surjective.denseRange.comp hprod withLpToLpL.continuous
  refine hcomp.mono ?_
  rintro _ ⟨⟨u₁, u₂⟩, rfl⟩
  exact ⟨WithLp.toLp 2 (u₁, u₂), by simp [withLpToLpL_apply]⟩

/-- Injectivity of the Gelfand dual embedding $\mathbb{H} \hookrightarrow \mathbb{V}'$. -/
theorem gelfandDual_bulkSurfaceH1ToL2L_injective :
    Function.Injective (bulkSurfaceH1ToL2L hΩ).gelfandDual :=
  (bulkSurfaceH1ToL2L hΩ).gelfandDual_injective (denseRange_bulkSurfaceH1ToL2L hΩ)

/-- Evaluation formula for the Gelfand dual embedding $\mathbb{H} \hookrightarrow \mathbb{V}'$. -/
theorem gelfandDual_bulkSurfaceH1ToL2L_apply (h : BulkSurfaceL2 Ω) (v : BulkSurfaceH1 hΩ) :
    (bulkSurfaceH1ToL2L hΩ).gelfandDual h v =
      ⟪(WithLp.ofLp h).1, W1p.value (WithLp.ofLp v).1⟫_ℝ +
        ⟪(WithLp.ofLp h).2,
          surfaceValueL (isC1Domain_of_isBoundedCkHolderDomain hΩ) (WithLp.ofLp v).2⟫_ℝ := by
  rw [ContinuousLinearMap.gelfandDual_apply, bulkSurfaceH1ToL2L_apply, WithLp.prod_inner_apply,
    W1p.valueL_apply]

/-- Topological linear isomorphism identifying the product dual $H^1(\Omega)' \times H^1(\Gamma)'$
with the dual $\mathbb{V}' = (H^1(\Omega) \times H^1(\Gamma))'$. -/
def bulkSurfaceDualEquiv :
    (StrongDual ℝ (BulkH1 Ω) ×
      StrongDual ℝ (SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ))) ≃L[ℝ]
      StrongDual ℝ (BulkSurfaceH1 hΩ) :=
  withLpDualEquiv

/-- Unfolding equality for `bulkSurfaceDualEquiv`. -/
theorem bulkSurfaceDualEquiv_def (f₁ : StrongDual ℝ (BulkH1 Ω)) (f₂ : StrongDual ℝ (SurfaceH1
  (isC1Domain_of_isBoundedCkHolderDomain hΩ))) :
    (bulkSurfaceDualEquiv hΩ (f₁, f₂) : BulkSurfaceH1 hΩ → ℝ) =
      fun v ↦ f₁ (WithLp.ofLp v).1 + f₂ (WithLp.ofLp v).2 := by
  rfl

/-- Exact duality pairing formula for `bulkSurfaceDualEquiv`. -/
@[simp]
theorem bulkSurfaceDualEquiv_apply (f₁ : StrongDual ℝ (BulkH1 Ω))
    (f₂ : StrongDual ℝ (SurfaceH1
      (isC1Domain_of_isBoundedCkHolderDomain hΩ))) (v : BulkSurfaceH1 hΩ) :
    bulkSurfaceDualEquiv hΩ (f₁, f₂) v = f₁ (WithLp.ofLp v).1 + f₂ (WithLp.ofLp v).2 := by
  rfl

@[simp]
theorem bulkSurfaceDualEquiv_symm_fst_apply (F : StrongDual ℝ (BulkSurfaceH1 hΩ)) (v₁ : BulkH1 Ω) :
    ((bulkSurfaceDualEquiv hΩ).symm F).1 v₁ = F (WithLp.toLp 2 (v₁, 0)) := by
  rfl

@[simp]
theorem bulkSurfaceDualEquiv_symm_snd_apply (F : StrongDual ℝ (BulkSurfaceH1 hΩ))
    (v₂ : SurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ)) :
    ((bulkSurfaceDualEquiv hΩ).symm F).2 v₂ = F (WithLp.toLp 2 (0, v₂)) := by
  rfl

/-- Bulk mean functional $\langle u \rangle_\Omega = \fint_\Omega u\,\mathrm{d}x$ on
$L^2(\Omega)$. -/
def bulkMeanL : BulkL2 Ω →L[ℝ] ℝ :=
  ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)⁻¹ •
    innerSL ℝ (W1p.value (constW1p (Ω := Ω) hΩ.volume_lt_top 1))

/-- Unfolding equality for `bulkMeanL`. -/
theorem bulkMeanL_def :
    bulkMeanL hΩ =
      ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)⁻¹ •
        innerSL ℝ (W1p.value (constW1p (Ω := Ω) hΩ.volume_lt_top 1)) := by
  rfl

/-- Integral formula for the bulk mean functional `bulkMeanL`. -/
theorem bulkMeanL_apply (u : BulkL2 Ω) :
    bulkMeanL hΩ u =
      ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)⁻¹ *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (u : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  rw [bulkMeanL_def, smul_apply, smul_eq_mul,
    innerSL_apply_apply, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [value_constW1p_ae (Ω := Ω) hΩ.volume_lt_top 1] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_one]

/-- `bulkMeanL` reproduces constant functions on $\Omega$. -/
theorem bulkMeanL_constW1p (c : ℝ) :
    bulkMeanL hΩ (W1p.value (constW1p (Ω := Ω) hΩ.volume_lt_top c)) = c := by
  rw [bulkMeanL_apply]
  have hcongr :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (W1p.value (constW1p (Ω := Ω) hΩ.volume_lt_top c) :
          EuclideanSpace ℝ (Fin d) → ℝ) x) =
        (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * c := by
    rw [integral_congr_ae (value_constW1p_ae (Ω := Ω) hΩ.volume_lt_top c),
      setIntegral_const, smul_eq_mul, Measure.real_def]
  rw [hcongr]
  have hvol_pos : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
    ENNReal.toReal_pos hΩ.volume_pos.ne' hΩ.volume_lt_top.ne
  field_simp [hvol_pos.ne']

/-- Dual bulk mean functional $\langle f \rangle_\Omega = |\Omega|^{-1} \langle f, 1 \rangle$ on
$H^1(\Omega)'$. -/
def bulkDualMeanL : StrongDual ℝ (BulkH1 Ω) →L[ℝ] ℝ :=
  ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)⁻¹ •
    ContinuousLinearMap.apply ℝ ℝ (constW1p (Ω := Ω) hΩ.volume_lt_top 1)

/-- Unfolding equality for `bulkDualMeanL`. -/
theorem bulkDualMeanL_def :
    bulkDualMeanL hΩ =
      ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)⁻¹ •
        ContinuousLinearMap.apply ℝ ℝ (constW1p (Ω := Ω) hΩ.volume_lt_top 1) := by
  rfl

@[simp]
theorem bulkDualMeanL_apply (f : StrongDual ℝ (BulkH1 Ω)) :
    bulkDualMeanL hΩ f =
      ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)⁻¹ *
        f (constW1p (Ω := Ω) hΩ.volume_lt_top 1) := by
  rfl

/-- Compatibility of `bulkDualMeanL` with `bulkMeanL` under the bulk Gelfand embedding. -/
theorem bulkDualMeanL_gelfandDual (u : BulkL2 Ω) :
    bulkDualMeanL hΩ
      ((W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (Omega := Ω) (p := 2)).gelfandDual u) = bulkMeanL hΩ u := by
  rw [bulkDualMeanL_apply, ContinuousLinearMap.gelfandDual_apply, W1p.valueL_apply,
    bulkMeanL_def, smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_comm]

/-- Surface mean functional $\langle v \rangle_\Gamma = \fint_\Gamma v\,\mathrm{d}S$ on
$L^2(\Gamma)$. -/
def surfaceMeanL : SurfaceL2 Ω →L[ℝ] ℝ :=
  ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Set.univ).toReal)⁻¹ •
    innerSL ℝ (surfaceValueL
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) (constSurfaceH1
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) 1))

/-- Unfolding equality for `surfaceMeanL`. -/
theorem surfaceMeanL_def :
    surfaceMeanL hΩ =
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Set.univ).toReal)⁻¹ •
        innerSL ℝ (surfaceValueL
          (isC1Domain_of_isBoundedCkHolderDomain hΩ) (constSurfaceH1
          (isC1Domain_of_isBoundedCkHolderDomain hΩ) 1)) := by
  rfl

/-- Integral formula for the surface mean functional `surfaceMeanL`. -/
theorem surfaceMeanL_apply (v : SurfaceL2 Ω) :
    surfaceMeanL hΩ v =
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Set.univ).toReal)⁻¹ *
        ∫ x, (v : EuclideanSpace ℝ (Fin d) → ℝ) x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [surfaceMeanL_def, smul_apply, smul_eq_mul,
    innerSL_apply_apply, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [surfaceValueL_constSurfaceH1_ae
    (isC1Domain_of_isBoundedCkHolderDomain hΩ) 1] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_one]

/-- `surfaceMeanL` reproduces constant functions on $\Gamma$. -/
theorem surfaceMeanL_constSurfaceH1 (c : ℝ) :
    surfaceMeanL hΩ (surfaceValueL
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) (constSurfaceH1
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) c)) = c := by
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ.isBoundedLipschitzDomain
  rw [surfaceMeanL_apply]
  have hcongr :
      (∫ x,
        (surfaceValueL
        (isC1Domain_of_isBoundedCkHolderDomain hΩ) (constSurfaceH1
        (isC1Domain_of_isBoundedCkHolderDomain hΩ) c) : EuclideanSpace ℝ (Fin d) → ℝ) x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Set.univ).toReal * c := by
    rw [integral_congr_ae (surfaceValueL_constSurfaceH1_ae
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) c), integral_const, smul_eq_mul,
      Measure.real_def]
  rw [hcongr]
  have harea_pos :
      0 < (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Set.univ).toReal :=
    ENNReal.toReal_pos (surfaceMeasure_univ_pos
      (isC1Domain_of_isBoundedCkHolderDomain hΩ)).ne' (measure_ne_top _ _)
  field_simp [harea_pos.ne']

/-- Dual surface mean functional $\langle g \rangle_\Gamma = |\Gamma|^{-1} \langle g, 1 \rangle$
on $H^1(\Gamma)'$. -/
def surfaceDualMeanL : StrongDual ℝ (SurfaceH1
  (isC1Domain_of_isBoundedCkHolderDomain hΩ)) →L[ℝ] ℝ :=
  ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Set.univ).toReal)⁻¹ •
    ContinuousLinearMap.apply ℝ ℝ (constSurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) 1)

/-- Unfolding equality for `surfaceDualMeanL`. -/
theorem surfaceDualMeanL_def :
    surfaceDualMeanL hΩ =
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Set.univ).toReal)⁻¹ •
        ContinuousLinearMap.apply ℝ ℝ (constSurfaceH1
          (isC1Domain_of_isBoundedCkHolderDomain hΩ) 1) := by
  rfl

@[simp]
theorem surfaceDualMeanL_apply (g : StrongDual ℝ (SurfaceH1
  (isC1Domain_of_isBoundedCkHolderDomain hΩ))) :
    surfaceDualMeanL hΩ g =
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Set.univ).toReal)⁻¹ *
        g (constSurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) 1) := by
  rfl

/-- Compatibility of `surfaceDualMeanL` with `surfaceMeanL` under the surface Gelfand embedding. -/
theorem surfaceDualMeanL_gelfandDual (v : SurfaceL2 Ω) :
    surfaceDualMeanL hΩ ((surfaceValueL
      (isC1Domain_of_isBoundedCkHolderDomain hΩ)).gelfandDual v) = surfaceMeanL hΩ v := by
  rw [surfaceDualMeanL_apply, ContinuousLinearMap.gelfandDual_apply, surfaceMeanL_def,
    smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_comm]

include hΩ in
/-- Separability of the bulk–surface pivot Hilbert space $\mathbb{H} = L^2(\Omega) \times
L^2(\Gamma)$ on a bounded $C^{2,0}$ domain. -/
theorem separableSpace_bulkSurfaceL2 : SeparableSpace (BulkSurfaceL2 Ω) := by
  have _ : IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.volume_lt_top⟩
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ.isBoundedLipschitzDomain
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact separableSpace_withLp_prod

/-- Separability of the bulk–surface energy Hilbert space $\mathbb{V} = H^1(\Omega) \times
H^1(\Gamma)$ on a bounded $C^{2,0}$ domain. -/
theorem separableSpace_bulkSurfaceH1 : SeparableSpace (BulkSurfaceH1 hΩ) := by
  have _ : IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.volume_lt_top⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let jet : BulkH1 Ω →
      WithLp 2 (BulkL2 Ω × Lp (EuclideanSpace ℝ (Fin d)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    fun u ↦ WithLp.toLp 2 (W1p.value u, W1p.gradient u)
  have hiso : Isometry jet := by
    rw [isometry_iff_dist_eq]
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖jet u - jet v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      have hsub : jet u - jet v = WithLp.toLp 2 (W1p.value (u - v), W1p.gradient (u - v)) := by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · change W1p.value u - W1p.value v = W1p.value (u - v)
          simp only [← W1p.valueL_apply, map_sub]
        · change W1p.gradient u - W1p.gradient v = W1p.gradient (u - v)
          simp only [← W1p.gradientL_apply, map_sub]
      rw [hsub, WithLp.prod_norm_sq_eq_of_L2, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      rfl
    nlinarith [norm_nonneg (jet u - jet v), norm_nonneg (u - v)]
  have _ : SeparableSpace (WithLp 2 (BulkL2 Ω × Lp (EuclideanSpace ℝ (Fin d)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
    separableSpace_withLp_prod
  have _ : SecondCountableTopology (WithLp 2 (BulkL2 Ω × Lp (EuclideanSpace ℝ (Fin d)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
    UniformSpace.secondCountable_of_separable _
  have _ : SeparableSpace (BulkH1 Ω) := hiso.isEmbedding.separableSpace
  exact separableSpace_withLp_prod

end BulkSurfaceScale

/-! ### 3. Non-degenerate Witnesses on the Planar Unit Disk -/

section UnitBallWitnesses

/-- Non-degenerate witness on the planar unit disk: the bulk–surface embedding
`bulkSurfaceH1ToL2L` and its Gelfand dual are strictly positive on $(1, 1) \in \mathbb{V}$. -/
theorem bulkSurfaceGelfand_unitBall_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      isBoundedCkHolderDomain_ball (le_refl 2) (by decide) le_rfl zero_le_one zero_lt_one 0
    let w : BulkSurfaceH1 hΩ :=
      WithLp.toLp 2 (constW1p (Ω :=
        Ω) hΩ.volume_lt_top 1, constSurfaceH1 (isC1Domain_of_isBoundedCkHolderDomain hΩ) 1)
    bulkSurfaceH1ToL2L hΩ w ≠ 0 ∧
      0 < (bulkSurfaceH1ToL2L hΩ).gelfandDual (bulkSurfaceH1ToL2L hΩ w) w := by
  intro Ω hΩ w
  have hpos : 0 < (bulkSurfaceH1ToL2L hΩ).gelfandDual (bulkSurfaceH1ToL2L hΩ w) w := by
    rw [ContinuousLinearMap.gelfandDual_apply, real_inner_self_eq_norm_sq,
      bulkSurfaceH1ToL2L_apply, WithLp.prod_norm_sq_eq_of_L2]
    have h1 : 0 < ‖W1p.valueL (constW1p (Ω := Ω) hΩ.volume_lt_top 1)‖ ^ 2 := by
      have hnorm : ‖constW1p (Ω := Ω) hΩ.volume_lt_top 1‖ ^ 2 =
          ‖W1p.valueL (constW1p (Ω := Ω) hΩ.volume_lt_top 1)‖ ^ 2 := by
        rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, gradient_constW1p, norm_zero,
          zero_pow two_ne_zero, add_zero, W1p.valueL_apply]
      rw [← hnorm, norm_constW1p_sq, one_pow, one_mul]
      exact ENNReal.toReal_pos hΩ.volume_pos.ne' hΩ.volume_lt_top.ne
    have h2 : 0 ≤ ‖surfaceValueL
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) (constSurfaceH1
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) 1)‖ ^ 2 := sq_nonneg _
    exact add_pos_of_pos_of_nonneg h1 h2
  refine ⟨fun h0 ↦ ?_, hpos⟩
  rw [h0, map_zero, zero_apply] at hpos
  exact lt_irrefl 0 hpos

/-- Non-degenerate witness on the planar unit disk: the constant function $1 \in H^2(\mathbb{S}^1)$
has zero weak Laplace–Beltrami image and strictly positive norm, and both dual mean functionals
reproduce $1$ on the Gelfand-embedded constant functions. -/
theorem constSurfaceH2_and_means_unitBall_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      isBoundedCkHolderDomain_ball (le_refl 2) (by decide) le_rfl zero_le_one zero_lt_one 0
    surfaceLaplacianL hΩ (constSurfaceH2 hΩ 1) = 0 ∧
      0 < ‖constSurfaceH2 hΩ 1‖ ∧
      bulkDualMeanL hΩ
        ((W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
          (Omega := Ω) (p := 2)).gelfandDual
            (W1p.value (constW1p (Ω := Ω) hΩ.volume_lt_top 1))) = 1 ∧
      surfaceDualMeanL hΩ
        ((surfaceValueL
          (isC1Domain_of_isBoundedCkHolderDomain hΩ)).gelfandDual (surfaceValueL
          (isC1Domain_of_isBoundedCkHolderDomain hΩ) (constSurfaceH1
          (isC1Domain_of_isBoundedCkHolderDomain hΩ) 1))) = 1 := by
  intro Ω hΩ
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ.isBoundedLipschitzDomain
  refine ⟨surfaceLaplacianL_constSurfaceH2 hΩ 1, ?_, ?_, ?_⟩
  · have hsq : 0 < ‖constSurfaceH2 hΩ 1‖ ^ 2 := by
      rw [norm_surfaceH2_sq, surfaceH2ToH1L_constSurfaceH2, surfaceLaplacianL_constSurfaceH2,
        norm_zero, zero_pow two_ne_zero, add_zero, norm_constSurfaceH1_sq, one_pow, one_mul]
      exact ENNReal.toReal_pos (surfaceMeasure_univ_pos
        (isC1Domain_of_isBoundedCkHolderDomain hΩ)).ne' (measure_ne_top _ _)
    nlinarith [norm_nonneg (constSurfaceH2 hΩ 1)]
  · rw [bulkDualMeanL_gelfandDual, bulkMeanL_constW1p]
  · rw [surfaceDualMeanL_gelfandDual, surfaceMeanL_constSurfaceH1]

/-- Non-degenerate witness on the planar unit disk for `SurfaceH3` and `BulkSurfaceH3`:
the constant function $1 \in H^3(\mathbb{S}^1)$ has zero $H^1$ Laplacian, strictly positive inner
product and norm, `surfaceH3ToH2L` has operator norm at most $1$, and scalar multiplication on
`BulkSurfaceH3` satisfies the exact normed-space homogeneity identity. -/
theorem constSurfaceH3_unitBall_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      isBoundedCkHolderDomain_ball (le_refl 2) (by decide) le_rfl zero_le_one zero_lt_one 0
    let u3 : SurfaceH3 hΩ := constSurfaceH3 hΩ 1
    let z : BulkSurfaceH3 hΩ := WithLp.toLp 2 (0, u3)
    surfaceH3LaplacianH1L hΩ u3 = 0 ∧
      0 < ⟪constSurfaceH2 hΩ 1, constSurfaceH2 hΩ 1⟫_ℝ ∧
      0 < ⟪u3, u3⟫_ℝ ∧
      ‖surfaceH3ToH2L hΩ‖ ≤ 1 ∧
      ‖(2 : ℝ) • z‖ = 2 * ‖z‖ := by
  intro Ω hΩ u3 z
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ.isBoundedLipschitzDomain
  have h2pos : 0 < ⟪constSurfaceH2 hΩ 1, constSurfaceH2 hΩ 1⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, norm_surfaceH2_sq, surfaceH2ToH1L_constSurfaceH2,
      surfaceLaplacianL_constSurfaceH2, norm_zero, zero_pow two_ne_zero, add_zero,
      norm_constSurfaceH1_sq, one_pow, one_mul]
    exact ENNReal.toReal_pos (surfaceMeasure_univ_pos
      (isC1Domain_of_isBoundedCkHolderDomain hΩ)).ne' (measure_ne_top _ _)
  have h3pos : 0 < ⟪u3, u3⟫_ℝ := by
    rw [inner_surfaceH3, surfaceH3ToH2L_constSurfaceH3, surfaceH3LaplacianH1L_constSurfaceH3,
      inner_zero_left, add_zero]
    exact h2pos
  refine ⟨surfaceH3LaplacianH1L_constSurfaceH3 hΩ 1, h2pos, h3pos,
    opNorm_surfaceH3ToH2L_le_one hΩ, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]

end UnitBallWitnesses

end BulkSurfaceSobolev
