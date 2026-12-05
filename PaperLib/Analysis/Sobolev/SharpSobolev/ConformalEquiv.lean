/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.StereoPullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Conformal Orthogonal Action, Bubble Pullbacks, and Competing-Symmetry Rigidity

Building on `PaperLib.Analysis.Sobolev.SharpSobolev.StereoPullback`, this module develops the
conformal `O(d + 1)` action on `H¹(Sᵈ)`, `D^{1,2}_0(ℝᵈ)`, and `L^{p_d}(ℝᵈ)`, the stereographic
correspondence between Euclidean and spherical bubbles, and the competing-symmetry involution `U`
together with its radial-invariance rigidity theorem.

## Main declarations

* `TauCeti.Yamabe.sphereIsoH1`, `TauCeti.Yamabe.toLp_sphereIsoH1_ae`,
  `TauCeti.Yamabe.dirichletForm_sphereIsoH1`: isometric `O(d + 1)` action on `SobolevH1 (𝓡 d) Sᵈ`.
* `TauCeti.Yamabe.conformalD1p0`, `TauCeti.Yamabe.conformalLp`,
  `TauCeti.Yamabe.sobolevEmbeddingL_conformalD1p0_ae`: conformal `O(d + 1)` isometries on
  `D1p0 volume ⊤ 2` and `L^{p_d}(ℝᵈ)` intertwined by `D1p0.sobolevEmbeddingL`.
* `TauCeti.Yamabe.sphereBubble`, `TauCeti.Yamabe.stereoToD1p0_symm_bubbleD1p0`,
  `TauCeti.Yamabe.stereoToD1p0_ofSmooth_sphereBubble`, `TauCeti.Yamabe.conformalD1p0_bubbleD1p0`,
  `TauCeti.Yamabe.bijOn_conformalD1p0_bubbleFamily`: sphere-bubble pullbacks and `O(d + 1)`
  bijectivity on the Aubin–Talenti bubble family.
* `TauCeti.Yamabe.competingSwapQ`, `TauCeti.Yamabe.conformalU`, `TauCeti.Yamabe.conformalULp`,
  `TauCeti.Yamabe.eq_smul_ofSmooth_one_of_invariant_orth_axes`,
  `TauCeti.Yamabe.eq_smul_bubbleD1p0_of_radial_and_conformal_radial`,
  `TauCeti.Yamabe.eq_smul_bubbleD1p0_of_radial_and_conformalU_radial`: the competing-symmetry
  involution `U` and radiality rigidity (`f` and `U f` both radial implies `f = c • U_{1, 0}`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

namespace TauCeti.Yamabe

open TauCeti.Manifold

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev E1 (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

private abbrev Sph (d : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

private abbrev D12 (d : ℕ) := D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2

private abbrev LpSph (d : ℕ) :=
  Lp ℝ (ENNReal.ofReal (criticalExponent d)) (riemannianVolume (𝓡 d) (Sph d))

private abbrev LpEuc (d : ℕ) :=
  Lp ℝ (ENNReal.ofReal (criticalExponent d)) (volume : Measure (Euc d))

/-! ### 1. Orthogonal action on `H¹(Sᵈ)` -/

section SphereAction

private def spherePullbackSmooth {d : ℕ} (Q : E1 d ≃ₗᵢ[ℝ] E1 d) (u : C^∞⟮𝓡 d, Sph d; ℝ⟯) :
    C^∞⟮𝓡 d, Sph d; ℝ⟯ :=
  ⟨u ∘ (Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)), u.contMDiff.comp
    (Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)).toDiffeomorph.contMDiff⟩

private theorem spherePullbackSmooth_apply {d : ℕ} (Q : E1 d ≃ₗᵢ[ℝ] E1 d)
    (u : C^∞⟮𝓡 d, Sph d; ℝ⟯) (x : Sph d) : spherePullbackSmooth Q u x = u (Q.symm • x) := by
  change u (Q.symm.unitSphereRiemannianIsometry (n := d) (k := d) x) = u (Q.symm • x)
  rw [LinearIsometryEquiv.unitSphereRiemannianIsometry_apply]

private def spherePullbackSmoothₗ {d : ℕ} (Q : E1 d ≃ₗᵢ[ℝ] E1 d) :
    C^∞⟮𝓡 d, Sph d; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓡 d, Sph d; ℝ⟯ where
  toFun := spherePullbackSmooth Q
  map_add' _ _ := by ext x; simp [spherePullbackSmooth_apply]
  map_smul' _ _ := by ext x; simp [spherePullbackSmooth_apply]

private def preSphereIso {d : ℕ} (Q : E1 d ≃ₗᵢ[ℝ] E1 d) :
    PreSobolevH1 (𝓡 d) (Sph d) →ₗᵢ[ℝ] PreSobolevH1 (𝓡 d) (Sph d) where
  toLinearMap := PreSobolevH1.toPreSobolevH1.toLinearMap.comp
    ((spherePullbackSmoothₗ Q).comp PreSobolevH1.ofPreSobolevH1.toLinearMap)
  norm_map' u := by
    obtain ⟨u, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective u
    change ‖PreSobolevH1.toPreSobolevH1
      (spherePullbackSmooth Q (PreSobolevH1.ofPreSobolevH1 (PreSobolevH1.toPreSobolevH1 u)))‖ = _
    rw [PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]
    let τ := Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)
    have hmp := τ.measurePreserving_riemannianVolume
    have hme : MeasurableEmbedding (τ : Sph d → Sph d) :=
      τ.toDiffeomorph.toHomeomorph.measurableEmbedding
    have hpt (x : Sph d) : ⟪mgradient (𝓡 d) (u ∘ τ) x, mgradient (𝓡 d) (u ∘ τ) x⟫_ℝ =
        ⟪mgradient (𝓡 d) u (τ x), mgradient (𝓡 d) u (τ x)⟫_ℝ := by
      rw [← τ.inner_mfderiv x, τ.isLocalRiemannianIsometry.mfderiv_mgradient_comp
        ((u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero (τ x))]
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, PreSobolevH1.inner_toPreSobolevH1,
      PreSobolevH1.inner_toPreSobolevH1]; congr 1
    change ∫ x, u (τ x) * u (τ x) ∂_ +
        ∫ x, ⟪mgradient (𝓡 d) (u ∘ τ) x, mgradient (𝓡 d) (u ∘ τ) x⟫_ℝ ∂_ = _
    simp_rw [hpt]
    rw [hmp.integral_comp hme (fun x ↦ u x * u x),
      hmp.integral_comp hme (fun x ↦ ⟪mgradient (𝓡 d) u x, mgradient (𝓡 d) u x⟫_ℝ)]

private def sphereIsoH1LI {d : ℕ} (Q : E1 d ≃ₗᵢ[ℝ] E1 d) :
    SobolevH1 (𝓡 d) (Sph d) →ₗᵢ[ℝ] SobolevH1 (𝓡 d) (Sph d) :=
  ((UniformSpace.Completion.toComplₗᵢ (E := PreSobolevH1 (𝓡 d) (Sph d))).comp
    (preSphereIso Q)).fromCompletion

private theorem sphereIsoH1LI_ofSmooth {d : ℕ} (Q : E1 d ≃ₗᵢ[ℝ] E1 d) (u : C^∞⟮𝓡 d, Sph d; ℝ⟯) :
    sphereIsoH1LI Q (SobolevH1.ofSmooth u) = SobolevH1.ofSmooth (spherePullbackSmooth Q u) := by
  rw [sphereIsoH1LI, SobolevH1.ofSmooth_apply, LinearIsometry.fromCompletion_apply_coe,
    SobolevH1.ofSmooth_apply]
  change ((preSphereIso Q (PreSobolevH1.toPreSobolevH1 u) : PreSobolevH1 (𝓡 d) (Sph d)) :
    SobolevH1 (𝓡 d) (Sph d)) = _
  congr 1
  change PreSobolevH1.toPreSobolevH1
      (spherePullbackSmooth Q (PreSobolevH1.ofPreSobolevH1 (PreSobolevH1.toPreSobolevH1 u))) = _
  rw [PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]

private theorem sphereIsoH1LI_comp {d : ℕ} (Q₁ Q₂ : E1 d ≃ₗᵢ[ℝ] E1 d)
    (F : SobolevH1 (𝓡 d) (Sph d)) :
    sphereIsoH1LI Q₂ (sphereIsoH1LI Q₁ F) = sphereIsoH1LI (Q₁.trans Q₂) F := by
  refine SobolevH1.induction_on F
    (isClosed_eq ((sphereIsoH1LI Q₂).continuous.comp (sphereIsoH1LI Q₁).continuous)
      (sphereIsoH1LI (Q₁.trans Q₂)).continuous) fun u ↦ ?_
  rw [sphereIsoH1LI_ofSmooth, sphereIsoH1LI_ofSmooth, sphereIsoH1LI_ofSmooth]; congr 1; ext x
  rw [spherePullbackSmooth_apply, spherePullbackSmooth_apply, spherePullbackSmooth_apply]
  exact congrArg u (Subtype.ext (by simp))

private theorem sphereIsoH1LI_refl {d : ℕ} (F : SobolevH1 (𝓡 d) (Sph d)) :
    sphereIsoH1LI (LinearIsometryEquiv.refl ℝ (E1 d)) F = F := by
  refine SobolevH1.induction_on F
    (isClosed_eq (sphereIsoH1LI _).continuous continuous_id) fun u ↦ ?_
  rw [sphereIsoH1LI_ofSmooth]; congr 1; ext x; rw [spherePullbackSmooth_apply]
  exact congrArg u (Subtype.ext (by rw [LinearIsometryEquiv.coe_smul_unitSphere]; rfl))

/-- **Orthogonal action on `H¹(Sᵈ)`**: for `Q ∈ O(d + 1)`, the linear isometric equivalence
`F ↦ F ∘ Q⁻¹` on `SobolevH1 (𝓡 d) Sᵈ`. -/
def sphereIsoH1 {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≃ₗᵢ[ℝ]
      SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) where
  toLinearMap := (sphereIsoH1LI Q).toLinearMap
  invFun := sphereIsoH1LI Q.symm
  left_inv F := by
    change sphereIsoH1LI Q.symm (sphereIsoH1LI Q F) = F
    rw [sphereIsoH1LI_comp, LinearIsometryEquiv.self_trans_symm, sphereIsoH1LI_refl]
  right_inv F := by
    change sphereIsoH1LI Q (sphereIsoH1LI Q.symm F) = F
    rw [sphereIsoH1LI_comp, LinearIsometryEquiv.symm_trans_self, sphereIsoH1LI_refl]
  norm_map' := (sphereIsoH1LI Q).norm_map

/-- On smooth functions, `sphereIsoH1 Q` pulls back by `Q⁻¹`. -/
theorem sphereIsoH1_ofSmooth {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (u : C^∞⟮𝓡 d, sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯) :
    sphereIsoH1 Q (SobolevH1.ofSmooth u) =
      SobolevH1.ofSmooth (⟨fun x ↦ u (Q.symm • x), u.contMDiff.comp
        ((Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)).toDiffeomorph.contMDiff.congr
          fun x ↦ Subtype.ext (by simp))⟩ :
        C^∞⟮𝓡 d, sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯) := by
  change sphereIsoH1LI Q (SobolevH1.ofSmooth u) = _
  rw [sphereIsoH1LI_ofSmooth]; congr 1; ext x; exact spherePullbackSmooth_apply Q u x

/-- `(sphereIsoH1 Q).symm = sphereIsoH1 Q.symm`. -/
@[simp] theorem sphereIsoH1_symm {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (sphereIsoH1 Q).symm = sphereIsoH1 Q.symm := LinearIsometryEquiv.ext fun _ ↦ rfl

/-- `sphereIsoH1 (refl) = refl`. -/
@[simp] theorem sphereIsoH1_refl {d : ℕ} :
    sphereIsoH1 (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (d + 1)))) =
      LinearIsometryEquiv.refl ℝ _ := LinearIsometryEquiv.ext sphereIsoH1LI_refl

/-- `(sphereIsoH1 Q₁).trans (sphereIsoH1 Q₂) = sphereIsoH1 (Q₁.trans Q₂)`. -/
theorem sphereIsoH1_trans {d : ℕ}
    (Q₁ Q₂ : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (sphereIsoH1 Q₁).trans (sphereIsoH1 Q₂) = sphereIsoH1 (Q₁.trans Q₂) :=
  LinearIsometryEquiv.ext (sphereIsoH1LI_comp Q₁ Q₂)

/-- `sphereIsoH1 Q` fixes the constant smooth function `1`. -/
@[simp] theorem sphereIsoH1_ofSmooth_const_one {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    sphereIsoH1 Q (SobolevH1.ofSmooth (1 : C^∞⟮𝓡 d,
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯)) = SobolevH1.ofSmooth 1 := by
  change sphereIsoH1LI Q (SobolevH1.ofSmooth 1) = _; rw [sphereIsoH1LI_ofSmooth]; congr 1

/-- Pointwise a.e. action of `sphereIsoH1 Q` on `toLp F`. -/
theorem toLp_sphereIsoH1_ae {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (F : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    (SobolevH1.toLp (sphereIsoH1 Q F) : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
        =ᵐ[riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)]
      fun x ↦ SobolevH1.toLp F (Q.symm • x) := by
  let τ := Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)
  have hmp := τ.measurePreserving_riemannianVolume
  let T := Lp.compMeasurePreservingₗᵢ ℝ τ hmp (E := ℝ) (p := 2)
  have heq : SobolevH1.toLp (sphereIsoH1 Q F) = T (SobolevH1.toLp F) := by
    refine SobolevH1.induction_on F
      (isClosed_eq (SobolevH1.toLp.continuous.comp (sphereIsoH1 Q).continuous)
        (T.continuous.comp SobolevH1.toLp.continuous)) fun u ↦ Lp.ext ?_
    change SobolevH1.toLp (sphereIsoH1LI Q (SobolevH1.ofSmooth u)) =ᵐ[_]
      Lp.compMeasurePreserving τ hmp (SobolevH1.toLp (SobolevH1.ofSmooth u))
    rw [sphereIsoH1LI_ofSmooth]
    filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq (spherePullbackSmooth Q u),
      Lp.coeFn_compMeasurePreserving (SobolevH1.toLp (SobolevH1.ofSmooth u)) hmp,
      hmp.quasiMeasurePreserving.ae (SobolevH1.toLp_ofSmooth_ae_eq u)] with x h1 h2 h3
    have htau : u (τ x) = u (Q.symm • x) := by
      simp only [τ, LinearIsometryEquiv.unitSphereRiemannianIsometry_apply]
    rw [h1, spherePullbackSmooth_apply, h2, Function.comp_apply, h3, htau]
  rw [heq]; change (Lp.compMeasurePreserving τ hmp (SobolevH1.toLp F) : Sph d → ℝ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_compMeasurePreserving (SobolevH1.toLp F) hmp] with x hx
  simpa only [Function.comp_apply, τ, LinearIsometryEquiv.unitSphereRiemannianIsometry_apply]
    using hx

/-- `sphereIsoH1 Q` preserves the `L²` inner product. -/
theorem inner_toLp_sphereIsoH1 {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (F G : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    ⟪SobolevH1.toLp (sphereIsoH1 Q F), SobolevH1.toLp (sphereIsoH1 Q G)⟫_ℝ =
      ⟪SobolevH1.toLp F, SobolevH1.toLp G⟫_ℝ := by
  refine SobolevH1.induction_on F
    (isClosed_eq ((SobolevH1.toLp.continuous.comp (sphereIsoH1 Q).continuous).inner
      continuous_const) (SobolevH1.toLp.continuous.inner continuous_const)) fun u ↦ ?_
  refine SobolevH1.induction_on G
    (isClosed_eq (continuous_const.inner
      (SobolevH1.toLp.continuous.comp (sphereIsoH1 Q).continuous))
      (continuous_const.inner SobolevH1.toLp.continuous)) fun v ↦ ?_
  let τ := Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)
  change ⟪SobolevH1.toLp (sphereIsoH1LI Q (SobolevH1.ofSmooth u)),
      SobolevH1.toLp (sphereIsoH1LI Q (SobolevH1.ofSmooth v))⟫_ℝ = _
  rw [sphereIsoH1LI_ofSmooth, sphereIsoH1LI_ofSmooth,
    SobolevH1.inner_toLp_ofSmooth, SobolevH1.inner_toLp_ofSmooth]
  have hcongr : (fun x : Sph d ↦ spherePullbackSmooth Q u x * spherePullbackSmooth Q v x) =
      fun x : Sph d ↦ u (τ x) * v (τ x) := by
    ext x; simp only [spherePullbackSmooth_apply, τ,
      LinearIsometryEquiv.unitSphereRiemannianIsometry_apply]
  change ∫ x, spherePullbackSmooth Q u x * spherePullbackSmooth Q v x ∂_ = _; rw [hcongr]
  exact τ.measurePreserving_riemannianVolume.integral_comp
    τ.toDiffeomorph.toHomeomorph.measurableEmbedding (fun x ↦ u x * v x)

/-- `sphereIsoH1 Q` preserves the Dirichlet form. -/
theorem dirichletForm_sphereIsoH1 {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (F G : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    SobolevH1.dirichletForm (sphereIsoH1 Q F) (sphereIsoH1 Q G) = SobolevH1.dirichletForm F G := by
  rw [SobolevH1.dirichletForm_apply, SobolevH1.dirichletForm_apply,
    (sphereIsoH1 Q).inner_map_map, inner_toLp_sphereIsoH1]

/-- `sphereIsoH1 Q` preserves a.e. nonnegativity of `toLp`. -/
theorem nonneg_toLp_sphereIsoH1_iff {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (F : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    (0 : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
        ≤ᵐ[riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)]
        SobolevH1.toLp (sphereIsoH1 Q F) ↔
      (0 : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
        ≤ᵐ[riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)]
        SobolevH1.toLp F := by
  let τ := Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)
  let μ := riemannianVolume (𝓡 d) (Sph d)
  have hme : MeasurableEmbedding (τ : Sph d → Sph d) :=
    τ.toDiffeomorph.toHomeomorph.measurableEmbedding
  have hiff : (∀ᵐ x ∂μ, (0 : ℝ) ≤ SobolevH1.toLp F (Q.symm • x)) ↔
      ∀ᵐ x ∂μ, (0 : ℝ) ≤ SobolevH1.toLp F x := by
    have h1 := hme.ae_map_iff (μ := μ) (p := fun x ↦ (0 : ℝ) ≤ SobolevH1.toLp F x)
    rw [τ.measurePreserving_riemannianVolume.map_eq] at h1
    simpa only [τ, LinearIsometryEquiv.unitSphereRiemannianIsometry_apply] using h1.symm
  change (∀ᵐ x ∂μ, (0 : ℝ) ≤ SobolevH1.toLp (sphereIsoH1 Q F) x) ↔
    ∀ᵐ x ∂μ, (0 : ℝ) ≤ SobolevH1.toLp F x; rw [← hiff]
  exact ⟨fun h ↦ by filter_upwards [h, toLp_sphereIsoH1_ae Q F] with _ hx heq; rwa [← heq],
    fun h ↦ by filter_upwards [h, toLp_sphereIsoH1_ae Q F] with _ hx heq; rwa [heq]⟩

end SphereAction

/-! ### 2. Conformal `O(d + 1)` action on `D1p0` and `L^{p_d}(ℝᵈ)` -/

section ConformalAction

/-- **Conformal `O(d + 1)` action on `D^{1,2}_0(ℝᵈ)`**: conjugation of `sphereIsoH1 Q` by
`stereoToD1p0 d hd v`, as a linear isometric equivalence of `D1p0 volume ⊤ 2`. -/
def conformalD1p0 (d : ℕ) (hd : 2 < d) (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 ≃ₗᵢ[ℝ]
      D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 where
  toLinearEquiv :=
    ((stereoToD1p0 d hd v).symm.trans (sphereIsoH1 Q).toLinearEquiv).trans (stereoToD1p0 d hd v)
  norm_map' f := by
    let F := (stereoToD1p0 d hd v).symm f
    have hF : stereoToD1p0 d hd v F = f := (stereoToD1p0 d hd v).apply_symm_apply f
    change ‖stereoToD1p0 d hd v (sphereIsoH1 Q F)‖ = ‖f‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_stereoToD1p0_sq,
      dirichletForm_sphereIsoH1, ← real_inner_self_eq_norm_sq, inner_toLp_sphereIsoH1,
      real_inner_self_eq_norm_sq, ← norm_stereoToD1p0_sq hd v F, hF]

/-- Unfolding lemma for `TauCeti.Yamabe.conformalD1p0`. -/
theorem conformalD1p0_apply {d : ℕ} (hd : 2 < d) (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    conformalD1p0 d hd v Q f =
      stereoToD1p0 d hd v (sphereIsoH1 Q ((stereoToD1p0 d hd v).symm f)) := (rfl)

/-- `(conformalD1p0 d hd v Q).symm = conformalD1p0 d hd v Q.symm`. -/
@[simp] theorem conformalD1p0_symm {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (conformalD1p0 d hd v Q).symm = conformalD1p0 d hd v Q.symm :=
  LinearIsometryEquiv.ext fun f ↦ by
    change stereoToD1p0 d hd v ((sphereIsoH1 Q).symm ((stereoToD1p0 d hd v).symm f)) = _
    rw [sphereIsoH1_symm]; rfl

/-- `conformalD1p0 d hd v (refl) = refl`. -/
@[simp] theorem conformalD1p0_refl {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    conformalD1p0 d hd v (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (d + 1)))) =
      LinearIsometryEquiv.refl ℝ _ := LinearIsometryEquiv.ext fun f ↦ by
  rw [conformalD1p0_apply, sphereIsoH1_refl]; exact (stereoToD1p0 d hd v).apply_symm_apply f

/-- `(conformalD1p0 d hd v Q₁).trans (conformalD1p0 d hd v Q₂) =`
`conformalD1p0 d hd v (Q₁.trans Q₂)`. -/
theorem conformalD1p0_trans {d : ℕ} (hd : 2 < d) (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q₁ Q₂ : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (conformalD1p0 d hd v Q₁).trans (conformalD1p0 d hd v Q₂) =
      conformalD1p0 d hd v (Q₁.trans Q₂) := LinearIsometryEquiv.ext fun f ↦ by
  simp only [LinearIsometryEquiv.trans_apply, conformalD1p0_apply, LinearEquiv.symm_apply_apply]
  rw [← LinearIsometryEquiv.trans_apply, sphereIsoH1_trans]

/-- Every conformal orthogonal transformation fixes the standard bubble `U_{1, 0}`. -/
theorem conformalD1p0_bubbleD1p0_one_zero {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    conformalD1p0 d hd v Q (bubbleD1p0 d hd 1 one_pos 0) = bubbleD1p0 d hd 1 one_pos 0 := by
  rw [conformalD1p0_apply, ← stereoToD1p0_ofSmooth_const_one hd v, LinearEquiv.symm_apply_apply,
    sphereIsoH1_ofSmooth_const_one, stereoToD1p0_ofSmooth_const_one]

/-- `conformalD1p0 d hd v Q` preserves a.e. nonnegativity. -/
theorem nonneg_sobolevEmbeddingL_conformalD1p0_iff {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
          (conformalD1p0 d hd v Q f) ↔
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f := by
  let F := (stereoToD1p0 d hd v).symm f
  have hF : stereoToD1p0 d hd v F = f := (stereoToD1p0 d hd v).apply_symm_apply f
  rw [conformalD1p0_apply, nonneg_sobolevEmbeddingL_stereoToD1p0_iff,
    nonneg_toLp_sphereIsoH1_iff, ← nonneg_sobolevEmbeddingL_stereoToD1p0_iff hd v F, hF]

private theorem aestronglyMeasurable_stereoPullbackDivBubble {d : ℕ} (hd : 0 < d) (v : Sph d)
    {h : Euc d → ℝ} (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (stereoPullbackDivBubble v h) (riemannianVolume (𝓡 d) (Sph d)) := by
  obtain ⟨h', hh'm, hhh'⟩ := hh
  let ext_fn : Sph d → ℝ :=
    Function.extend (equatorialStereoInv v) (fun y ↦ h' y / bubble 1 0 y) (fun _ ↦ 0)
  have hext_meas : Measurable ext_fn :=
    (measurableEmbedding_equatorialStereoInv v).measurable_extend
      (hh'm.measurable.div (contDiff_bubble (m := 0) 1 0).continuous.measurable)
      measurable_const
  refine hext_meas.stronglyMeasurable.aestronglyMeasurable.congr ?_
  change ∀ᵐ x ∂riemannianVolume (𝓡 d) (Sph d), ext_fn x = stereoPullbackDivBubble v h x
  rw [← ae_comp_equatorialStereoInv_iff hd v]; filter_upwards [hhh'.symm] with y hy
  dsimp only [ext_fn]
  rw [(equatorialStereoInv_injective v).extend_apply _ _ y,
    stereoPullbackDivBubble_equatorialStereoInv, hy]

private theorem memLp_stereoLpFwd {d : ℕ} (hd : 2 < d) (v : Sph d) (g : LpSph d) :
    MemLp (fun y : Euc d ↦ bubble 1 0 y * g (equatorialStereoInv v y))
      (ENNReal.ofReal (criticalExponent d)) volume := memLp_iff.2 <| by
  rw [eLpNorm_bubble_mul_comp_stereo hd v (Lp.aestronglyMeasurable g)]; exact Lp.eLpNorm_lt_top g

private theorem memLp_stereoLpInv {d : ℕ} (hd : 2 < d) (v : Sph d) (h : LpEuc d) :
    MemLp (stereoPullbackDivBubble v h) (ENNReal.ofReal (criticalExponent d))
      (riemannianVolume (𝓡 d) (Sph d)) := memLp_iff.2 <| by
  have hm := aestronglyMeasurable_stereoPullbackDivBubble (by omega) v (Lp.aestronglyMeasurable h)
  rw [← eLpNorm_bubble_mul_comp_stereo hd v hm]
  have heq : (fun y ↦ bubble 1 0 y * stereoPullbackDivBubble v h (equatorialStereoInv v y)) = h :=
    funext fun y ↦ by
      rw [stereoPullbackDivBubble_equatorialStereoInv,
        mul_div_cancel₀ _ (bubble_pos one_pos 0 y).ne']
  rw [heq]; exact Lp.eLpNorm_lt_top h

private def stereoLpFwd (d : ℕ) (hd : 2 < d) (v : Sph d) (g : LpSph d) : LpEuc d :=
  (memLp_stereoLpFwd hd v g).toLp _

private def stereoLpInv (d : ℕ) (hd : 2 < d) (v : Sph d) (h : LpEuc d) : LpSph d :=
  (memLp_stereoLpInv hd v h).toLp _

private theorem stereoLpFwd_left_inv {d : ℕ} (hd : 2 < d) (v : Sph d) (g : LpSph d) :
    stereoLpInv d hd v (stereoLpFwd d hd v g) = g := Lp.ext <|
  (memLp_stereoLpInv hd v (stereoLpFwd d hd v g)).coeFn_toLp.trans <| by
    change ∀ᵐ x ∂riemannianVolume (𝓡 d) (Sph d),
      stereoPullbackDivBubble v (stereoLpFwd d hd v g) x = g x
    rw [← ae_comp_equatorialStereoInv_iff (by omega) v]
    filter_upwards [(memLp_stereoLpFwd hd v g).coeFn_toLp] with y hy
    rw [stereoPullbackDivBubble_equatorialStereoInv, stereoLpFwd, hy,
      mul_div_cancel_left₀ _ (bubble_pos one_pos 0 y).ne']

private theorem stereoLpFwd_right_inv {d : ℕ} (hd : 2 < d) (v : Sph d) (h : LpEuc d) :
    stereoLpFwd d hd v (stereoLpInv d hd v h) = h := Lp.ext <| by
  filter_upwards [(memLp_stereoLpFwd hd v (stereoLpInv d hd v h)).coeFn_toLp,
    (ae_comp_equatorialStereoInv_iff (by omega) v).2 (memLp_stereoLpInv hd v h).coeFn_toLp]
    with y hy1 hy2
  rw [stereoLpFwd, hy1, stereoLpInv, hy2, stereoPullbackDivBubble_equatorialStereoInv,
    mul_div_cancel₀ _ (bubble_pos one_pos 0 y).ne']

private theorem stereoLpFwd_add {d : ℕ} (hd : 2 < d) (v : Sph d) (g₁ g₂ : LpSph d) :
    stereoLpFwd d hd v (g₁ + g₂) = stereoLpFwd d hd v g₁ + stereoLpFwd d hd v g₂ := Lp.ext <| by
  filter_upwards [(memLp_stereoLpFwd hd v (g₁ + g₂)).coeFn_toLp,
    Lp.coeFn_add (stereoLpFwd d hd v g₁) (stereoLpFwd d hd v g₂),
    (memLp_stereoLpFwd hd v g₁).coeFn_toLp, (memLp_stereoLpFwd hd v g₂).coeFn_toLp,
    (ae_comp_equatorialStereoInv_iff (by omega) v).2 (Lp.coeFn_add g₁ g₂)] with y h12 ha h1 h2 hS
  rw [stereoLpFwd, h12, ha, Pi.add_apply, stereoLpFwd, h1, stereoLpFwd, h2, hS, Pi.add_apply,
    mul_add]

private theorem stereoLpFwd_smul {d : ℕ} (hd : 2 < d) (v : Sph d) (c : ℝ) (g : LpSph d) :
    stereoLpFwd d hd v (c • g) = c • stereoLpFwd d hd v g := Lp.ext <| by
  filter_upwards [(memLp_stereoLpFwd hd v (c • g)).coeFn_toLp,
    Lp.coeFn_smul c (stereoLpFwd d hd v g), (memLp_stereoLpFwd hd v g).coeFn_toLp,
    (ae_comp_equatorialStereoInv_iff (by omega) v).2 (Lp.coeFn_smul c g)] with y hcg hs hg hS
  rw [stereoLpFwd, hcg, hs, Pi.smul_apply, stereoLpFwd, hg, hS, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]; ring

private theorem stereoLpFwd_norm {d : ℕ} (hd : 2 < d) (v : Sph d) (g : LpSph d) :
    ‖stereoLpFwd d hd v g‖ = ‖g‖ := by
  rw [stereoLpFwd, Lp.norm_toLp, eLpNorm_bubble_mul_comp_stereo hd v (Lp.aestronglyMeasurable g),
    ← Lp.norm_def]

private def stereoLpEquiv (d : ℕ) (hd : 2 < d) (v : Sph d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] : LpSph d ≃ₗᵢ[ℝ] LpEuc d where
  toFun := stereoLpFwd d hd v
  invFun := stereoLpInv d hd v
  left_inv := stereoLpFwd_left_inv hd v
  right_inv := stereoLpFwd_right_inv hd v
  map_add' := stereoLpFwd_add hd v
  map_smul' c g := by rw [RingHom.id_apply, stereoLpFwd_smul]
  norm_map' := stereoLpFwd_norm hd v

private theorem coeFn_stereoLpEquiv_ae {d : ℕ} (hd : 2 < d) (v : Sph d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] (g : LpSph d) :
    (stereoLpEquiv d hd v g : Euc d → ℝ) =ᵐ[volume]
      fun y ↦ bubble 1 0 y * g (equatorialStereoInv v y) := (memLp_stereoLpFwd hd v g).coeFn_toLp

private theorem coeFn_stereoLpEquiv_symm_ae {d : ℕ} (hd : 2 < d) (v : Sph d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] (h : LpEuc d) :
    ((stereoLpEquiv d hd v).symm h : Sph d → ℝ)
      =ᵐ[riemannianVolume (𝓡 d) (Sph d)] stereoPullbackDivBubble v h :=
  (memLp_stereoLpInv hd v h).coeFn_toLp

private def sphereIsoLpFwd {d : ℕ} (Q : E1 d ≃ₗᵢ[ℝ] E1 d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] : LpSph d →ₗᵢ[ℝ] LpSph d :=
  Lp.compMeasurePreservingₗᵢ ℝ (Q.symm.unitSphereRiemannianIsometry (n := d) (k := d))
    (Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)).measurePreserving_riemannianVolume

private theorem sphereIsoLpFwd_comp_inv {d : ℕ} (Q₁ Q₂ : E1 d ≃ₗᵢ[ℝ] E1 d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] (hQ : ∀ x : E1 d, Q₁.symm (Q₂.symm x) = x)
    (g : LpSph d) : sphereIsoLpFwd Q₂ (sphereIsoLpFwd Q₁ g) = g := Lp.ext <| by
  let τ := Q₁.symm.unitSphereRiemannianIsometry (n := d) (k := d)
  let σ := Q₂.symm.unitSphereRiemannianIsometry (n := d) (k := d)
  have hmp := τ.measurePreserving_riemannianVolume
  have hmp' := σ.measurePreserving_riemannianVolume
  change Lp.compMeasurePreserving σ hmp' (Lp.compMeasurePreserving τ hmp g) =ᵐ[_] g
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving τ hmp g) hmp',
    hmp'.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g hmp)] with x h1 h2
  rw [h1, Function.comp_apply, h2, Function.comp_apply]
  refine congrArg g (Subtype.ext ?_)
  simpa only [τ, σ, LinearIsometryEquiv.unitSphereRiemannianIsometry_apply,
    LinearIsometryEquiv.coe_smul_unitSphere] using hQ (x : E1 d)

private def sphereIsoLp {d : ℕ} (Q : E1 d ≃ₗᵢ[ℝ] E1 d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] : LpSph d ≃ₗᵢ[ℝ] LpSph d where
  toLinearMap := (sphereIsoLpFwd Q).toLinearMap
  invFun := sphereIsoLpFwd Q.symm
  left_inv := sphereIsoLpFwd_comp_inv Q Q.symm fun x ↦ by simp
  right_inv := sphereIsoLpFwd_comp_inv Q.symm Q fun x ↦ by simp
  norm_map' := (sphereIsoLpFwd Q).norm_map

private theorem coeFn_sphereIsoLp_ae {d : ℕ} (Q : E1 d ≃ₗᵢ[ℝ] E1 d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] (g : LpSph d) :
    (sphereIsoLp Q g : Sph d → ℝ) =ᵐ[riemannianVolume (𝓡 d) (Sph d)] fun x ↦ g (Q.symm • x) := by
  change (Lp.compMeasurePreserving (Q.symm.unitSphereRiemannianIsometry (n := d) (k := d))
    (Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)).measurePreserving_riemannianVolume g :
    Sph d → ℝ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_compMeasurePreserving g
    (Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)).measurePreserving_riemannianVolume]
    with x hx
  simpa only [Function.comp_apply, LinearIsometryEquiv.unitSphereRiemannianIsometry_apply] using hx

private theorem sphereIsoLp_symm {d : ℕ} (Q : E1 d ≃ₗᵢ[ℝ] E1 d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] :
    (sphereIsoLp Q).symm = sphereIsoLp Q.symm := LinearIsometryEquiv.ext fun _ ↦ rfl

private theorem sphereIsoLp_refl {d : ℕ} [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] :
    sphereIsoLp (LinearIsometryEquiv.refl ℝ (E1 d)) = LinearIsometryEquiv.refl ℝ _ :=
  LinearIsometryEquiv.ext fun g ↦ Lp.ext <| by
    filter_upwards [coeFn_sphereIsoLp_ae (LinearIsometryEquiv.refl ℝ (E1 d)) g] with x hx
    exact hx.trans (congrArg g (Subtype.ext (by rw [LinearIsometryEquiv.coe_smul_unitSphere]; rfl)))

private theorem sphereIsoLp_trans {d : ℕ} (Q₁ Q₂ : E1 d ≃ₗᵢ[ℝ] E1 d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] :
    (sphereIsoLp Q₁).trans (sphereIsoLp Q₂) = sphereIsoLp (Q₁.trans Q₂) :=
  LinearIsometryEquiv.ext fun g ↦ Lp.ext <| by
    have hmp2 :=
      (Q₂.symm.unitSphereRiemannianIsometry (n := d) (k := d)).measurePreserving_riemannianVolume
    filter_upwards [coeFn_sphereIsoLp_ae Q₂ (sphereIsoLp Q₁ g),
      hmp2.quasiMeasurePreserving.ae (coeFn_sphereIsoLp_ae Q₁ g),
      coeFn_sphereIsoLp_ae (Q₁.trans Q₂) g] with x hx1 hx2 hx3
    have hx2' : (sphereIsoLp Q₁ g) (Q₂.symm • x) = g (Q₁.symm • (Q₂.symm • x)) := by
      simpa only [LinearIsometryEquiv.unitSphereRiemannianIsometry_apply] using hx2
    rw [LinearIsometryEquiv.trans_apply, hx1, hx2', hx3]; exact congrArg g (Subtype.ext (by simp))

/-- **Conformal `O(d + 1)` action on `L^{p_d}(ℝᵈ)`**: linear isometric equivalence of
`Lp ℝ (ENNReal.ofReal (criticalExponent d)) volume` intertwined with `conformalD1p0` by
`D1p0.sobolevEmbeddingL`. -/
def conformalLp (d : ℕ) (hd : 2 < d) [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    Lp ℝ (ENNReal.ofReal (criticalExponent d)) (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℝ]
      Lp ℝ (ENNReal.ofReal (criticalExponent d)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ((stereoLpEquiv d hd v).symm.trans (sphereIsoLp Q)).trans (stereoLpEquiv d hd v)

/-- `(conformalLp d hd v Q).symm = conformalLp d hd v Q.symm`. -/
@[simp] theorem conformalLp_symm {d : ℕ} (hd : 2 < d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (conformalLp d hd v Q).symm = conformalLp d hd v Q.symm := LinearIsometryEquiv.ext fun h ↦ by
  change stereoLpEquiv d hd v ((sphereIsoLp Q).symm ((stereoLpEquiv d hd v).symm h)) = _
  rw [sphereIsoLp_symm]; rfl

/-- `conformalLp d hd v (refl) = refl`. -/
@[simp] theorem conformalLp_refl {d : ℕ} (hd : 2 < d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    conformalLp d hd v (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (d + 1)))) =
      LinearIsometryEquiv.refl ℝ _ :=
  LinearIsometryEquiv.ext fun h ↦ by simp [conformalLp, sphereIsoLp_refl]

/-- `(conformalLp d hd v Q₁).trans (conformalLp d hd v Q₂) = conformalLp d hd v (Q₁.trans Q₂)`. -/
theorem conformalLp_trans {d : ℕ} (hd : 2 < d) [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q₁ Q₂ : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (conformalLp d hd v Q₁).trans (conformalLp d hd v Q₂) = conformalLp d hd v (Q₁.trans Q₂) :=
  LinearIsometryEquiv.ext fun h ↦ by
    have hcomp := congr_arg (fun T ↦ stereoLpEquiv d hd v (T ((stereoLpEquiv d hd v).symm h)))
      (sphereIsoLp_trans Q₁ Q₂)
    simpa only [conformalLp, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply] using hcomp

/-- `conformalLp d hd v Q` preserves a.e. nonnegativity. -/
theorem nonneg_conformalLp_iff {d : ℕ} (hd : 2 < d) [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (h : Lp ℝ (ENNReal.ofReal (criticalExponent d)) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] conformalLp d hd v Q h ↔
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] h := by
  let μS := riemannianVolume (𝓡 d) (Sph d)
  let τ := Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)
  have hme : MeasurableEmbedding (τ : Sph d → Sph d) :=
    τ.toDiffeomorph.toHomeomorph.measurableEmbedding
  have hst (g : LpSph d) :
      ((0 : Euc d → ℝ) ≤ᵐ[volume] stereoLpEquiv d hd v g) ↔ ((0 : Sph d → ℝ) ≤ᵐ[μS] g) := by
    change (∀ᵐ y : Euc d, (0 : ℝ) ≤ stereoLpEquiv d hd v g y) ↔ ∀ᵐ x ∂μS, (0 : ℝ) ≤ g x
    rw [← ae_comp_equatorialStereoInv_iff (by omega) v]
    exact ⟨fun h0 ↦ by filter_upwards [h0, coeFn_stereoLpEquiv_ae hd v g] with y hy heq
                       rw [heq] at hy; exact nonneg_of_mul_nonneg_right hy (bubble_pos one_pos 0 y),
      fun h0 ↦ by filter_upwards [h0, coeFn_stereoLpEquiv_ae hd v g] with y hy heq
                  rw [heq]; exact mul_nonneg (bubble_pos one_pos 0 y).le hy⟩
  have hrot (g : LpSph d) :
      ((0 : Sph d → ℝ) ≤ᵐ[μS] sphereIsoLp Q g) ↔ ((0 : Sph d → ℝ) ≤ᵐ[μS] g) := by
    have hiff : (∀ᵐ x ∂μS, (0 : ℝ) ≤ g (Q.symm • x)) ↔ ∀ᵐ x ∂μS, (0 : ℝ) ≤ g x := by
      have h1 := hme.ae_map_iff (μ := μS) (p := fun x ↦ (0 : ℝ) ≤ g x)
      rw [τ.measurePreserving_riemannianVolume.map_eq] at h1
      simpa only [τ, LinearIsometryEquiv.unitSphereRiemannianIsometry_apply] using h1.symm
    change (∀ᵐ x ∂μS, (0 : ℝ) ≤ sphereIsoLp Q g x) ↔ ∀ᵐ x ∂μS, (0 : ℝ) ≤ g x; rw [← hiff]
    exact ⟨fun h0 ↦ by filter_upwards [h0, coeFn_sphereIsoLp_ae Q g] with _ hx heq; rwa [← heq],
      fun h0 ↦ by filter_upwards [h0, coeFn_sphereIsoLp_ae Q g] with _ hx heq; rwa [heq]⟩
  have hsymm := hst ((stereoLpEquiv d hd v).symm h)
  rw [LinearIsometryEquiv.apply_symm_apply] at hsymm
  change (0 ≤ᵐ[volume] stereoLpEquiv d hd v (sphereIsoLp Q ((stereoLpEquiv d hd v).symm h))) ↔ _
  rw [hst, hrot, ← hsymm]

/-- **Intertwining of `conformalD1p0` and `conformalLp` via `D1p0.sobolevEmbeddingL`**:
`sobolevEmbeddingL (conformalD1p0 d hd v Q f)` agrees a.e. with
`conformalLp d hd v Q (castLpₗᵢ _ (sobolevEmbeddingL f))`. -/
theorem sobolevEmbeddingL_conformalD1p0_ae {d : ℕ} (hd : 2 < d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (conformalD1p0 d hd v Q f) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      conformalLp d hd v Q
        (castLpₗᵢ (𝕜 := ℝ)
          (Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))))
          (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f)) := by
  let F := (stereoToD1p0 d hd v).symm f
  have hF : stereoToD1p0 d hd v F = f := (stereoToD1p0 d hd v).apply_symm_apply f
  let g := castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := (volume : Measure (Euc d))))
    (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f)
  have hg_symm : ((stereoLpEquiv d hd v).symm g : Sph d → ℝ)
      =ᵐ[riemannianVolume (𝓡 d) (Sph d)] SobolevH1.toLp F := by
    change ∀ᵐ x ∂riemannianVolume (𝓡 d) (Sph d),
      (stereoLpEquiv d hd v).symm g x = SobolevH1.toLp F x
    rw [← ae_comp_equatorialStereoInv_iff (by omega) v]
    have h1 := (ae_comp_equatorialStereoInv_iff (by omega) v).2 (coeFn_stereoLpEquiv_symm_ae hd v g)
    have h2 := sobolevEmbeddingL_stereoToD1p0_ae hd v F; rw [hF] at h2
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, stereoPullbackDivBubble_equatorialStereoInv, coeFn_castLpₗᵢ, hy2,
      mul_div_cancel_left₀ _ (bubble_pos one_pos 0 y).ne']
  let τ := Q.symm.unitSphereRiemannianIsometry (n := d) (k := d)
  have hrot : (sphereIsoLp Q ((stereoLpEquiv d hd v).symm g) : Sph d → ℝ)
      =ᵐ[riemannianVolume (𝓡 d) (Sph d)] SobolevH1.toLp (sphereIsoH1 Q F) := by
    filter_upwards [coeFn_sphereIsoLp_ae Q ((stereoLpEquiv d hd v).symm g),
      τ.measurePreserving_riemannianVolume.quasiMeasurePreserving.ae hg_symm,
      toLp_sphereIsoH1_ae Q F] with x h1 h2 h3
    rw [h1, h3]; simpa only [τ, LinearIsometryEquiv.unitSphereRiemannianIsometry_apply] using h2
  filter_upwards [sobolevEmbeddingL_stereoToD1p0_ae hd v (sphereIsoH1 Q F),
    coeFn_stereoLpEquiv_ae hd v (sphereIsoLp Q ((stereoLpEquiv d hd v).symm g)),
    (ae_comp_equatorialStereoInv_iff (by omega) v).2 hrot] with y hl hr hm
  change D1p0.sobolevEmbeddingL _ (stereoToD1p0 d hd v (sphereIsoH1 Q F)) y =
    (stereoLpEquiv d hd v (sphereIsoLp Q ((stereoLpEquiv d hd v).symm g))) y
  rw [hl, hr, hm]

end ConformalAction

/-! ### 3. Explicit sphere-bubble pullback formula and bubble-family bijectivity -/

section SphereBubbles

/-- The smooth spherical bubble profile `x ↦ (α + ⟪β, x⟫) ^ (-(d - 2) / 2)` on `Sᵈ` for
`‖β‖ < α`. -/
def sphereBubble (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin (d + 1))) (h : ‖β‖ < α) :
    C^∞⟮𝓡 d, sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯ :=
  ⟨fun x ↦ (α + ⟪β, (x : E1 d)⟫_ℝ) ^ (-(((d : ℝ) - 2) / 2)), by
    have hpos : ∀ x : Sph d, 0 < α + ⟪β, (x : E1 d)⟫_ℝ := fun x ↦ by
      have hcs : |⟪β, (x : E1 d)⟫_ℝ| ≤ ‖β‖ := by
        simpa [norm_eq_of_mem_sphere x] using abs_real_inner_le_norm β (x : E1 d)
      linarith [(abs_le.1 hcs).1]
    have hlin : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (fun x : Sph d ↦ α + ⟪β, (x : E1 d)⟫_ℝ) :=
      contMDiff_const.add ((innerSL ℝ β).contDiff.contMDiff.comp (contMDiff_coe_sphere (n := d)))
    exact fun x ↦ (Real.contDiffAt_rpow_const_of_ne (hpos x).ne').contMDiffAt.comp x (hlin x)⟩

/-- Evaluation lemma for `TauCeti.Yamabe.sphereBubble`. -/
@[simp, grind =]
theorem sphereBubble_apply (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin (d + 1))) (h : ‖β‖ < α)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphereBubble d α β h x =
      (α + ⟪β, (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ) ^ (-(((d : ℝ) - 2) / 2)) := (rfl)

private theorem coe_equatorialStereoInv {d : ℕ} (v : Sph d) (y : Euc d) :
    (equatorialStereoInv v y : E1 d) = (2 / (1 + ‖y‖ ^ 2)) •
        (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
          (ne_zero_of_mem_unit_sphere v)).repr.symm y +
      ((‖y‖ ^ 2 - 1) / (1 + ‖y‖ ^ 2)) • (v : E1 d) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
    (ne_zero_of_mem_unit_sphere v)).repr
  let w : E1 d := (U.symm y : E1 d)
  have hfun := congr_fun (coe_comp_stereographic'_symm (n := d) v) ((2 : ℝ) • y)
  have h2y : ((U.symm ((2 : ℝ) • y) : (ℝ ∙ (v : E1 d))ᗮ) : E1 d) = (2 : ℝ) • w := by
    rw [map_smul, Submodule.coe_smul_of_tower]
  have hw_norm : ‖w‖ = ‖y‖ := (Submodule.norm_coe _).trans (U.symm.norm_map y)
  have hden : 0 < 1 + ‖y‖ ^ 2 := by positivity
  simp only [equatorialStereoInv_apply, Function.comp_apply] at hfun ⊢
  rw [hfun, h2y, stereoInvFunAux, norm_smul, Real.norm_of_nonneg zero_le_two, hw_norm,
    smul_add, smul_smul, smul_smul, smul_smul]
  congr 1 <;> (congr 1; field_simp; ring)

private theorem bubble_mul_sphereBubble_eq_bubble {d : ℕ} {a : ℝ} (ha : 0 < a)
    (v : Sph d) (b y : Euc d) :
    let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
      (ne_zero_of_mem_unit_sphere v)).repr
    let Jb : E1 d := (U.symm b : E1 d)
    let α : ℝ := (a ^ 2 + ‖b‖ ^ 2 + 1) / (2 * a)
    let β : E1 d := ((1 - a ^ 2 - ‖b‖ ^ 2) / (2 * a)) • (v : E1 d) - a⁻¹ • Jb
    bubble 1 0 y * (α + ⟪β, (equatorialStereoInv v y : E1 d)⟫_ℝ) ^ (-(((d : ℝ) - 2) / 2)) =
      bubble a b y := by
  intro U Jb α β
  let Jy : E1 d := (U.symm y : E1 d)
  have hv1 : ‖(v : E1 d)‖ = 1 := norm_eq_of_mem_sphere v
  have hJb_orth : ⟪Jb, (v : E1 d)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 (U.symm b).2
  have hJy_orth : ⟪(v : E1 d), Jy⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (U.symm y).2
  have hJbJy : ⟪Jb, Jy⟫_ℝ = ⟪b, y⟫_ℝ := by
    dsimp only [Jb, Jy]; rw [← Submodule.coe_inner, LinearIsometryEquiv.inner_map_map]
  have hden : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hden_ab : 0 < a ^ 2 + ‖y - b‖ ^ 2 := by positivity
  have hinner : α + ⟪β, (equatorialStereoInv v y : E1 d)⟫_ℝ =
      (a ^ 2 + ‖y - b‖ ^ 2) / (a * (1 + ‖y‖ ^ 2)) := by
    rw [coe_equatorialStereoInv v y]
    change α + ⟪((1 - a ^ 2 - ‖b‖ ^ 2) / (2 * a)) • (v : E1 d) - a⁻¹ • Jb,
      (2 / (1 + ‖y‖ ^ 2)) • Jy + ((‖y‖ ^ 2 - 1) / (1 + ‖y‖ ^ 2)) • (v : E1 d)⟫_ℝ = _
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hJy_orth, hJb_orth,
      hJbJy, real_inner_self_eq_norm_sq, hv1, norm_sub_sq_real, real_inner_comm y b]
    dsimp only [α]; field_simp [ha.ne', hden.ne']; ring
  rw [hinner, bubble_apply, bubble_apply, finrank_euclideanSpace_fin, sub_zero, one_pow, mul_one,
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1; field_simp [ha.ne', hden.ne', hden_ab.ne']

/-- **Forward sphere-bubble pullback**: for every `a > 0` and `b ∈ ℝᵈ`,
`(stereoToD1p0 d hd v).symm (bubbleD1p0 d hd a ha b)` is a smooth spherical bubble
`ofSmooth (sphereBubble d α β h)` with `α² - ‖β‖² = 1` (hence `‖β‖ < α`). -/
theorem stereoToD1p0_symm_bubbleD1p0 {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin d)) :
    ∃ (α : ℝ) (β : EuclideanSpace ℝ (Fin (d + 1))) (h : ‖β‖ < α), α ^ 2 - ‖β‖ ^ 2 = 1 ∧
      (stereoToD1p0 d hd v).symm (bubbleD1p0 d hd a ha b) =
        SobolevH1.ofSmooth (sphereBubble d α β h) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
    (ne_zero_of_mem_unit_sphere v)).repr
  let Jb : E1 d := (U.symm b : E1 d)
  let α : ℝ := (a ^ 2 + ‖b‖ ^ 2 + 1) / (2 * a)
  let β : E1 d := ((1 - a ^ 2 - ‖b‖ ^ 2) / (2 * a)) • (v : E1 d) - a⁻¹ • Jb
  have hv1 : ‖(v : E1 d)‖ = 1 := norm_eq_of_mem_sphere v
  have hJb_orth : ⟪(v : E1 d), Jb⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (U.symm b).2
  have hJb_norm : ‖Jb‖ = ‖b‖ := (Submodule.norm_coe _).trans (U.symm.norm_map b)
  have hhyp : α ^ 2 - ‖β‖ ^ 2 = 1 := by
    have hβ_sq : ‖β‖ ^ 2 = ((1 - a ^ 2 - ‖b‖ ^ 2) / (2 * a)) ^ 2 + (a⁻¹ * ‖b‖) ^ 2 := by
      dsimp only [β]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hv1, hJb_norm, real_inner_smul_left, real_inner_smul_right, hJb_orth, mul_zero, mul_zero,
        mul_zero, sub_zero, mul_one, mul_pow, sq_abs, sq_abs, mul_pow]
    rw [hβ_sq]; dsimp only [α]; field_simp [ha.ne']; ring
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hlt : ‖β‖ < α := by nlinarith [norm_nonneg β]
  refine ⟨α, β, hlt, hhyp, ?_⟩
  apply (stereoToD1p0 d hd v).injective; rw [LinearEquiv.apply_symm_apply]
  apply D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top
    (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
  refine Lp.ext ?_
  filter_upwards [ae_restrict_of_ae (sobolevEmbeddingL_bubbleD1p0_ae hd ha b),
    ae_restrict_of_ae
      (sobolevEmbeddingL_stereoToD1p0_ofSmooth_ae hd v (sphereBubble d α β hlt))] with y h1 h2
  rw [h1, h2, sphereBubble_apply]; exact (bubble_mul_sphereBubble_eq_bubble ha v b y).symm

private theorem stereoToD1p0_ofSmooth_sphereBubble_unit {d : ℕ} (hd : 2 < d) (v : Sph d)
    {α : ℝ} {β : E1 d} (h : ‖β‖ < α) (hhyp : α ^ 2 - ‖β‖ ^ 2 = 1) :
    ∃ (a : ℝ) (ha : 0 < a) (b : Euc d),
      stereoToD1p0 d hd v (SobolevH1.ofSmooth (sphereBubble d α β h)) =
        bubbleD1p0 d hd a ha b := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
    (ne_zero_of_mem_unit_sphere v)).repr
  have hv1 : ‖(v : E1 d)‖ = 1 := norm_eq_of_mem_sphere v
  let s : ℝ := ⟪β, (v : E1 d)⟫_ℝ
  let β_perp : E1 d := β - s • (v : E1 d)
  have hperp_mem : β_perp ∈ (ℝ ∙ (v : E1 d))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; dsimp only [β_perp, s]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv1, one_pow, mul_one,
      sub_self]
  let w : Euc d := U ⟨β_perp, hperp_mem⟩
  have hw_coe : ((U.symm w : (ℝ ∙ (v : E1 d))ᗮ) : E1 d) = β_perp := by
    simp only [w, LinearIsometryEquiv.symm_apply_apply]
  have hw_norm : ‖w‖ = ‖β_perp‖ := U.norm_map ⟨β_perp, hperp_mem⟩
  have hβ_sq : ‖β‖ ^ 2 = s ^ 2 + ‖w‖ ^ 2 := by
    have hβ_eq : β = s • (v : E1 d) + β_perp := by dsimp only [β_perp]; abel
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hperp_mem
    conv_lhs => rw [hβ_eq]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hv1, mul_one, sq_abs,
      real_inner_smul_left, horth, mul_zero, mul_zero, add_zero, hw_norm]
  have hαs_pos : 0 < α + s := by
    have hs_le : |s| ≤ ‖β‖ := by simpa [hv1] using abs_real_inner_le_norm β (v : E1 d)
    linarith [(abs_le.1 hs_le).1]
  let a : ℝ := (α + s)⁻¹
  have ha : 0 < a := inv_pos.2 hαs_pos
  let b : Euc d := (-a) • w
  refine ⟨a, ha, b, ?_⟩
  have hb_sq : a ^ 2 + ‖b‖ ^ 2 = (α - s) / (α + s) := by
    have h1 : 1 + ‖w‖ ^ 2 = α ^ 2 - s ^ 2 := by linarith
    dsimp only [b]; rw [norm_smul, norm_neg, Real.norm_of_nonneg ha.le, mul_pow,
      show a ^ 2 + a ^ 2 * ‖w‖ ^ 2 = a ^ 2 * (1 + ‖w‖ ^ 2) by ring, h1]
    dsimp only [a]; field_simp [hαs_pos.ne']; ring
  have hα_eq : (a ^ 2 + ‖b‖ ^ 2 + 1) / (2 * a) = α := by
    rw [hb_sq]; dsimp only [a]; field_simp [hαs_pos.ne']; ring
  have hs_eq : (1 - a ^ 2 - ‖b‖ ^ 2) / (2 * a) = s := by
    rw [show 1 - a ^ 2 - ‖b‖ ^ 2 = 1 - (a ^ 2 + ‖b‖ ^ 2) by ring, hb_sq]
    dsimp only [a]; field_simp [hαs_pos.ne']; ring
  have hβ_eq : ((1 - a ^ 2 - ‖b‖ ^ 2) / (2 * a)) • (v : E1 d) -
      a⁻¹ • ((U.symm b : (ℝ ∙ (v : E1 d))ᗮ) : E1 d) = β := by
    rw [hs_eq]
    have hJb : ((U.symm b : (ℝ ∙ (v : E1 d))ᗮ) : E1 d) = (-a) • β_perp := by
      dsimp only [b]; rw [map_smul, Submodule.coe_smul_of_tower, hw_coe]
    rw [hJb, smul_smul, mul_neg, inv_mul_cancel₀ ha.ne', neg_one_smul, sub_neg_eq_add]
    dsimp only [β_perp]; abel
  apply D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top
    (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
  refine Lp.ext ?_
  filter_upwards [ae_restrict_of_ae
      (sobolevEmbeddingL_stereoToD1p0_ofSmooth_ae hd v (sphereBubble d α β h)),
    ae_restrict_of_ae (sobolevEmbeddingL_bubbleD1p0_ae hd ha b)] with y h1 h2
  rw [h1, h2, sphereBubble_apply]
  have hkey := bubble_mul_sphereBubble_eq_bubble (d := d) ha v b y
  dsimp only at hkey; rwa [hα_eq, hβ_eq] at hkey

/-- **Converse sphere-bubble pullback (general case)**: for any `α ∈ ℝ` and `β ∈ ℝᵈ⁺¹` with
`‖β‖ < α`, `stereoToD1p0 d hd v (ofSmooth (sphereBubble d α β h))` is a positive scalar multiple
`c • bubbleD1p0 d hd a ha b`. -/
theorem stereoToD1p0_ofSmooth_sphereBubble {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {α : ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))} (h : ‖β‖ < α) :
    ∃ (c a : ℝ) (_ : 0 < c) (ha : 0 < a) (b : EuclideanSpace ℝ (Fin d)),
      stereoToD1p0 d hd v (SobolevH1.ofSmooth (sphereBubble d α β h)) =
        c • bubbleD1p0 d hd a ha b := by
  have hdiff_pos : 0 < α ^ 2 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  let r : ℝ := Real.sqrt (α ^ 2 - ‖β‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 hdiff_pos
  let α' : ℝ := α / r
  let β' : E1 d := r⁻¹ • β
  have hlt' : ‖β'‖ < α' := by
    dsimp only [α', β']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div]
    exact div_lt_div_of_pos_right h hr
  have hhyp' : α' ^ 2 - ‖β'‖ ^ 2 = 1 := by
    dsimp only [α', β']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), div_pow, mul_pow, inv_pow,
      Real.sq_sqrt hdiff_pos.le]; field_simp [hdiff_pos.ne']
  obtain ⟨a, ha, b, hab⟩ := stereoToD1p0_ofSmooth_sphereBubble_unit hd v hlt' hhyp'
  refine ⟨r ^ (-(((d : ℝ) - 2) / 2)), a, Real.rpow_pos_of_pos hr _, ha, b, ?_⟩
  rw [← hab, ← map_smul, ← map_smul]; congr 2; ext x
  simp only [sphereBubble_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  have harg_pos : 0 < α' + ⟪β', (x : E1 d)⟫_ℝ := by
    have hcs : |⟪β', (x : E1 d)⟫_ℝ| ≤ ‖β'‖ := by
      simpa [norm_eq_of_mem_sphere x] using abs_real_inner_le_norm β' (x : E1 d)
    linarith [(abs_le.1 hcs).1]
  have harg : α + ⟪β, (x : E1 d)⟫_ℝ = r * (α' + ⟪β', (x : E1 d)⟫_ℝ) := by
    dsimp only [α', β']; rw [real_inner_smul_left]; field_simp [hr.ne']
  rw [harg, Real.mul_rpow hr.le harg_pos.le]

/-- Every conformal orthogonal transformation maps every unit Aubin–Talenti bubble to a unit
Aubin–Talenti bubble. -/
theorem conformalD1p0_bubbleD1p0 {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin d)) :
    ∃ (a' : ℝ) (ha' : 0 < a') (b' : EuclideanSpace ℝ (Fin d)),
      conformalD1p0 d hd v Q (bubbleD1p0 d hd a ha b) = bubbleD1p0 d hd a' ha' b' := by
  obtain ⟨α, β, hlt, hhyp, hsymm⟩ := stereoToD1p0_symm_bubbleD1p0 hd v ha b
  have hltQ : ‖Q β‖ < α := by rwa [Q.norm_map]
  have hhypQ : α ^ 2 - ‖Q β‖ ^ 2 = 1 := by rwa [Q.norm_map]
  obtain ⟨a', ha', b', hmap⟩ := stereoToD1p0_ofSmooth_sphereBubble_unit hd v hltQ hhypQ
  refine ⟨a', ha', b', ?_⟩
  rw [conformalD1p0_apply, hsymm, sphereIsoH1_ofSmooth, ← hmap]
  apply congrArg (stereoToD1p0 d hd v); apply congrArg SobolevH1.ofSmooth; ext x
  change sphereBubble d α β hlt (Q.symm • x) = sphereBubble d α (Q β) hltQ x
  rw [sphereBubble_apply, sphereBubble_apply, LinearIsometryEquiv.coe_smul_unitSphere,
    ← Q.inner_map_map β (Q.symm (x : E1 d)), Q.apply_symm_apply]

/-- Every conformal orthogonal transformation `conformalD1p0 d hd v Q` maps the full bubble family
`{c • bubbleD1p0 d hd a ha b}` bijectively onto itself. -/
theorem bijOn_conformalD1p0_bubbleFamily {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    Set.BijOn (conformalD1p0 d hd v Q)
      {f | ∃ (c a : ℝ) (ha : 0 < a) (b : EuclideanSpace ℝ (Fin d)),
        f = c • bubbleD1p0 d hd a ha b}
      {f | ∃ (c a : ℝ) (ha : 0 < a) (b : EuclideanSpace ℝ (Fin d)),
        f = c • bubbleD1p0 d hd a ha b} := by
  let B : Set (D12 d) := {f | ∃ (c a : ℝ) (ha : 0 < a) (b : Euc d), f = c • bubbleD1p0 d hd a ha b}
  have hmaps (R : E1 d ≃ₗᵢ[ℝ] E1 d) : MapsTo (conformalD1p0 d hd v R) B B := by
    rintro _ ⟨c, a, ha, b, rfl⟩
    obtain ⟨a', ha', b', h'⟩ := conformalD1p0_bubbleD1p0 hd v R ha b
    exact ⟨c, a', ha', b', by rw [map_smul, h']⟩
  refine ⟨hmaps Q, (conformalD1p0 d hd v Q).injective.injOn, fun f hf ↦
    ⟨conformalD1p0 d hd v Q.symm f, hmaps Q.symm hf, ?_⟩⟩
  rw [← conformalD1p0_symm, LinearIsometryEquiv.apply_symm_apply]

end SphereBubbles

/-! ### 4. Competing-symmetry involution `U` and radial-invariance rigidity -/

section CompetingSymmetry

/-- The canonical coordinate-swap orthogonal involution on `EuclideanSpace ℝ (Fin (d + 1))`
swapping coordinate `0` (the north pole `canonicalPole d`) with coordinate `1`. -/
def competingSwapQ (d : ℕ) (hd : 0 < d) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin (d + 1)) ⟨1, by omega⟩)

/-- `competingSwapQ d hd` is self-inverse (`U⁻¹ = U`). -/
@[simp] theorem competingSwapQ_symm (d : ℕ) (hd : 0 < d) :
    (competingSwapQ d hd).symm = competingSwapQ d hd := by
  rw [competingSwapQ, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_swap]

/-- `competingSwapQ d hd` is an involution (`Q ∘ Q = refl`). -/
@[simp] theorem competingSwapQ_trans_self (d : ℕ) (hd : 0 < d) :
    (competingSwapQ d hd).trans (competingSwapQ d hd) = LinearIsometryEquiv.refl ℝ _ := by
  simpa only [competingSwapQ_symm] using LinearIsometryEquiv.self_trans_symm (competingSwapQ d hd)

/-- `competingSwapQ d hd` maps the north pole `canonicalPole d` onto the orthogonal axis `e₁`. -/
theorem inner_competingSwapQ_canonicalPole {d : ℕ} (hd : 0 < d) :
    ⟪(competingSwapQ d hd).symm (canonicalPole d : EuclideanSpace ℝ (Fin (d + 1))),
      (canonicalPole d : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 := by
  rw [competingSwapQ_symm, coe_canonicalPole, competingSwapQ, EuclideanSpace.piLpCongrLeft_single,
    Equiv.swap_apply_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
    EuclideanSpace.single, PiLp.single_apply, ite_eq_right_iff]
  intro h; exact absurd (congrArg Fin.val h) one_ne_zero

/-- **The competing-symmetry conformal involution `U` on `D^{1,2}_0(ℝᵈ)`**, obtained by
conjugating the coordinate-swap reflection `competingSwapQ` via stereographic projection from
`canonicalPole d`. -/
def conformalU (d : ℕ) (hd : 2 < d) :
    D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 ≃ₗᵢ[ℝ]
      D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2 :=
  conformalD1p0 d hd (canonicalPole d) (competingSwapQ d (by omega))

/-- **The competing-symmetry conformal involution `U` on `L^{p_d}(ℝᵈ)`**. -/
def conformalULp (d : ℕ) (hd : 2 < d) [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] :
    Lp ℝ (ENNReal.ofReal (criticalExponent d)) (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℝ]
      Lp ℝ (ENNReal.ofReal (criticalExponent d)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  conformalLp d hd (canonicalPole d) (competingSwapQ d (by omega))

/-- `(conformalU d hd).symm = conformalU d hd`. -/
@[simp] theorem conformalU_symm {d : ℕ} (hd : 2 < d) :
    (conformalU d hd).symm = conformalU d hd := by
  rw [conformalU, conformalD1p0_symm, competingSwapQ_symm]

/-- `conformalU d hd` is involutive (`U (U f) = f`). -/
theorem conformalU_conformalU {d : ℕ} (hd : 2 < d)
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    conformalU d hd (conformalU d hd f) = f := by
  simpa only [conformalU_symm hd] using (conformalU d hd).symm_apply_apply f

/-- `(conformalULp d hd).symm = conformalULp d hd`. -/
@[simp] theorem conformalULp_symm {d : ℕ} (hd : 2 < d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))] :
    (conformalULp d hd).symm = conformalULp d hd := by
  rw [conformalULp, conformalLp_symm, competingSwapQ_symm]

/-- `conformalULp d hd` is involutive (`U (U h) = h`). -/
@[simp] theorem conformalULp_conformalULp {d : ℕ} (hd : 2 < d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))]
    (h : Lp ℝ (ENNReal.ofReal (criticalExponent d)) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    conformalULp d hd (conformalULp d hd h) = h := by
  simpa only [conformalULp_symm hd] using (conformalULp d hd).symm_apply_apply h

/-- `conformalU d hd` fixes the standard bubble `U_{1, 0}`. -/
theorem conformalU_bubbleD1p0_one_zero {d : ℕ} (hd : 2 < d) :
    conformalU d hd (bubbleD1p0 d hd 1 one_pos 0) = bubbleD1p0 d hd 1 one_pos 0 :=
  conformalD1p0_bubbleD1p0_one_zero hd _ _

/-- `conformalU d hd` maps every unit bubble to a unit bubble. -/
theorem conformalU_bubbleD1p0 {d : ℕ} (hd : 2 < d) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin d)) :
    ∃ (a' : ℝ) (ha' : 0 < a') (b' : EuclideanSpace ℝ (Fin d)),
      conformalU d hd (bubbleD1p0 d hd a ha b) = bubbleD1p0 d hd a' ha' b' :=
  conformalD1p0_bubbleD1p0 hd _ _ ha b

/-- `D1p0.sobolevEmbeddingL` intertwines `conformalU` with `conformalULp`. -/
theorem sobolevEmbeddingL_conformalU_ae {d : ℕ} (hd : 2 < d)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent d))]
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2) :
    (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (conformalU d hd f) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      conformalULp d hd (castLpₗᵢ (𝕜 := ℝ)
        (Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))))
        (D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f)) :=
  sobolevEmbeddingL_conformalD1p0_ae hd _ _ f

private theorem exists_orth_stabilizers_to_unit {d : ℕ} {v₁ v₂ : Sph d}
    (horth : ⟪(v₁ : E1 d), (v₂ : E1 d)⟫_ℝ = 0) {u : E1 d} (hu_norm : ‖u‖ = 1)
    (hu_v₁ : ⟪(v₁ : E1 d), u⟫_ℝ = 0) (hu_v₂ : ⟪(v₂ : E1 d), u⟫_ℝ = 0) (x : Sph d) :
    ∃ R₁ R₂ : E1 d ≃ₗᵢ[ℝ] E1 d, R₁ • v₁ = v₁ ∧ R₂ • v₂ = v₂ ∧ R₂ (R₁ (x : E1 d)) = u := by
  have hv₁_norm : ‖(v₁ : E1 d)‖ = 1 := norm_eq_of_mem_sphere v₁
  let s₁ : ℝ := ⟪(v₁ : E1 d), (x : E1 d)⟫_ℝ
  have hs₁_sq : s₁ ^ 2 ≤ 1 := by
    have hcs : |s₁| ≤ 1 := by
      simpa [hv₁_norm, norm_eq_of_mem_sphere x] using abs_real_inner_le_norm (v₁ : E1 d) (x : E1 d)
    nlinarith [abs_le.1 hcs]
  let z₁ : E1 d := s₁ • (v₁ : E1 d) + Real.sqrt (1 - s₁ ^ 2) • u
  have hz₁_sq : ‖z₁‖ ^ 2 = 1 := by
    dsimp only [z₁]; rw [norm_add_sq_real, norm_smul, norm_smul, hv₁_norm, hu_norm, mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), sq_abs,
      Real.sq_sqrt (by linarith), real_inner_smul_left, real_inner_smul_right, hu_v₁]; ring
  have hz₁_norm_one : ‖z₁‖ = 1 := by nlinarith [norm_nonneg z₁]
  let R₁ : E1 d ≃ₗᵢ[ℝ] E1 d := Submodule.reflection (ℝ ∙ ((x : E1 d) - z₁))ᗮ
  have hR₁_x : R₁ (x : E1 d) = z₁ :=
    Submodule.reflection_sub ((norm_eq_of_mem_sphere x).trans hz₁_norm_one.symm)
  have hR₁_v₁ : R₁ • v₁ = v₁ := Subtype.ext <| by
    have huv₁' : ⟪u, (v₁ : E1 d)⟫_ℝ = 0 := by rwa [real_inner_comm]
    have hxv₁ : ⟪(x : E1 d), (v₁ : E1 d)⟫_ℝ = s₁ := real_inner_comm _ _
    rw [LinearIsometryEquiv.coe_smul_unitSphere]; apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left]; dsimp only [z₁]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv₁_norm, huv₁', hxv₁]; ring
  let R₂ : E1 d ≃ₗᵢ[ℝ] E1 d := Submodule.reflection (ℝ ∙ (z₁ - u))ᗮ
  have hR₂_z₁ : R₂ z₁ = u := Submodule.reflection_sub (hz₁_norm_one.trans hu_norm.symm)
  have hR₂_v₂ : R₂ • v₂ = v₂ := Subtype.ext <| by
    have huv₂' : ⟪u, (v₂ : E1 d)⟫_ℝ = 0 := by rwa [real_inner_comm]
    rw [LinearIsometryEquiv.coe_smul_unitSphere]; apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left]; dsimp only [z₁]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, huv₂']; ring
  exact ⟨R₁, R₂, hR₁_v₁, hR₂_v₂, by rw [hR₁_x, hR₂_z₁]⟩

private theorem symm_smul_unitSphere_eq_self {d : ℕ} (R : E1 d ≃ₗᵢ[ℝ] E1 d) {v : Sph d}
    (h : R • v = v) : R.symm • v = v := Subtype.ext <| by
  rw [LinearIsometryEquiv.coe_smul_unitSphere]; apply R.injective; rw [R.apply_symm_apply]
  simpa only [LinearIsometryEquiv.coe_smul_unitSphere] using (congr_arg Subtype.val h).symm

private theorem exists_orth_stabilizers_trans {d : ℕ} (hd : 2 ≤ d) {v₁ v₂ : Sph d}
    (horth : ⟪(v₁ : E1 d), (v₂ : E1 d)⟫_ℝ = 0) (x y : Sph d) :
    ∃ R₁ T₂ R₃ : E1 d ≃ₗᵢ[ℝ] E1 d,
      R₁ • v₁ = v₁ ∧ T₂ • v₂ = v₂ ∧ R₃ • v₁ = v₁ ∧ R₃ • (T₂ • (R₁ • x)) = y := by
  classical
  let K : Submodule ℝ (E1 d) :=
    Submodule.span ℝ (({(v₁ : E1 d), (v₂ : E1 d)} : Finset (E1 d)) : Set (E1 d))
  have hfin : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_finset_le_card {(v₁ : E1 d), (v₂ : E1 d)}).trans Finset.card_le_two
  have hpos : 0 < Module.finrank ℝ Kᗮ := by
    have hsum := K.finrank_add_finrank_orthogonal; rw [finrank_euclideanSpace_fin] at hsum; omega
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) hpos
  obtain ⟨u_sub, hu_sub_ne⟩ := exists_ne (0 : Kᗮ)
  let u : E1 d := ‖(u_sub : E1 d)‖⁻¹ • (u_sub : E1 d)
  have hu_mem : u ∈ Kᗮ := Submodule.smul_mem Kᗮ _ u_sub.2
  have hu_norm : ‖u‖ = 1 := by
    have hne : ‖(u_sub : E1 d)‖ ≠ 0 := norm_ne_zero_iff.2 (Submodule.coe_eq_zero.not.2 hu_sub_ne)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne]
  have hu_v₁ : ⟪(v₁ : E1 d), u⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hu_mem
  have hu_v₂ : ⟪(v₂ : E1 d), u⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hu_mem
  obtain ⟨R₁, R₂, hR₁, hR₂, hRx⟩ := exists_orth_stabilizers_to_unit horth hu_norm hu_v₁ hu_v₂ x
  obtain ⟨S₁, S₂, hS₁, hS₂, hSy⟩ := exists_orth_stabilizers_to_unit horth hu_norm hu_v₁ hu_v₂ y
  have hS₂' := symm_smul_unitSphere_eq_self S₂ hS₂
  refine ⟨R₁, R₂.trans S₂.symm, S₁.symm, hR₁, Subtype.ext ?_,
    symm_smul_unitSphere_eq_self S₁ hS₁, Subtype.ext ?_⟩
  · have hR₂' : R₂ (v₂ : E1 d) = v₂ := by
      simpa only [LinearIsometryEquiv.coe_smul_unitSphere] using congr_arg Subtype.val hR₂
    rw [LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.trans_apply, hR₂']
    simpa only [LinearIsometryEquiv.coe_smul_unitSphere] using congr_arg Subtype.val hS₂'
  · simp only [LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.trans_apply]; rw [hRx]
    rw [S₂.injective (by rw [S₂.apply_symm_apply, hSy] : S₂ (S₂.symm u) = S₂ (S₁ (y : E1 d))),
      S₁.symm_apply_apply]

private def sphereTentKernel (n : ℕ) (t : ℝ) : ℝ := max (1 - ((n : ℝ) + 1) * (1 - t)) 0

private theorem continuous_sphereTentKernel (n : ℕ) : Continuous (sphereTentKernel n) :=
  (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).max
    continuous_const

private theorem sphereTentKernel_eq_zero_of_lt {n : ℕ} {t : ℝ} (ht : 1 - t ≥ ((n : ℝ) + 1)⁻¹) :
    sphereTentKernel n t = 0 := by
  rw [sphereTentKernel, max_eq_right_iff]; have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := mul_le_mul_of_nonneg_left ht hn.le; rw [mul_inv_cancel₀ hn.ne'] at h1; linarith

private def spherePairKernel (d n : ℕ) (x y : Sph d) : ℝ :=
  sphereTentKernel n ⟪(x : E1 d), (y : E1 d)⟫_ℝ

private theorem continuous_uncurry_spherePairKernel (d n : ℕ) :
    Continuous (Function.uncurry (spherePairKernel d n)) :=
  (continuous_sphereTentKernel n).comp <| continuous_inner.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

private theorem continuous_spherePairKernel_right (d n : ℕ) (x : Sph d) :
    Continuous (spherePairKernel d n x) :=
  (continuous_sphereTentKernel n).comp
    (continuous_const.inner (continuous_subtype_val : Continuous (Subtype.val : Sph d → E1 d)))

private theorem spherePairKernel_nonneg (d n : ℕ) (x y : Sph d) : 0 ≤ spherePairKernel d n x y :=
  le_max_right _ _

private theorem spherePairKernel_symm (d n : ℕ) (x y : Sph d) :
    spherePairKernel d n x y = spherePairKernel d n y x := by
  simp only [spherePairKernel, real_inner_comm]

private theorem exists_const_integral_mul_of_sphere_trans {d : ℕ} (v₁ : Sph d)
    (g : Sph d → ℝ) (hg_int : Integrable g (riemannianVolume (𝓡 d) (Sph d)))
    (htrans : ∀ y : Sph d, ∃ Q : E1 d ≃ₗᵢ[ℝ] E1 d,
      Q • v₁ = y ∧ (∀ᵐ z ∂riemannianVolume (𝓡 d) (Sph d), g (Q • z) = g z)) :
    ∃ c : ℝ, ∀ φ : Sph d → ℝ, Continuous φ →
      ∫ x, g x * φ x ∂riemannianVolume (𝓡 d) (Sph d) =
        c * ∫ y, φ y ∂riemannianVolume (𝓡 d) (Sph d) := by
  let ν := riemannianVolume (𝓡 d) (Sph d)
  let c_n : ℕ → ℝ := fun n ↦ ∫ z, spherePairKernel d n v₁ z ∂ν
  have hc_pos (n : ℕ) : 0 < c_n n :=
    integral_pos_of_integrable_nonneg_ne_zero (x := v₁) (continuous_spherePairKernel_right d n v₁)
      (continuous_spherePairKernel_right d n v₁).integrable_of_compactSpace
      (spherePairKernel_nonneg d n v₁)
      (by simp [spherePairKernel, sphereTentKernel, norm_eq_of_mem_sphere v₁])
  have hint_Kmul (n : ℕ) (x : Sph d) {ψ : Sph d → ℝ} (hψ : Continuous ψ) :
      Integrable (fun y ↦ spherePairKernel d n x y * ψ y) ν :=
    ((continuous_spherePairKernel_right d n x).mul hψ).integrable_of_compactSpace
  have hint_K (n : ℕ) (y : Sph d) : ∫ z, spherePairKernel d n y z ∂ν = c_n n := by
    obtain ⟨Q, rfl, -⟩ := htrans y
    let τ := Q.unitSphereRiemannianIsometry (n := d) (k := d)
    rw [← τ.measurePreserving_riemannianVolume.integral_comp
      τ.toDiffeomorph.toHomeomorph.measurableEmbedding (fun z ↦ spherePairKernel d n (Q • v₁) z)]
    exact integral_congr_ae (.of_forall fun z ↦ by
      simp only [τ, spherePairKernel, LinearIsometryEquiv.unitSphereRiemannianIsometry_apply,
        LinearIsometryEquiv.coe_smul_unitSphere, Q.inner_map_map])
  let a_n : ℕ → ℝ := fun n ↦ ∫ z, spherePairKernel d n v₁ z * g z ∂ν
  have hint_Kg (n : ℕ) (y : Sph d) : ∫ x, spherePairKernel d n y x * g x ∂ν = a_n n := by
    obtain ⟨Q, rfl, hae_g⟩ := htrans y
    let τ := Q.unitSphereRiemannianIsometry (n := d) (k := d)
    rw [← τ.measurePreserving_riemannianVolume.integral_comp
      τ.toDiffeomorph.toHomeomorph.measurableEmbedding
      (fun x ↦ spherePairKernel d n (Q • v₁) x * g x)]
    refine integral_congr_ae ?_; filter_upwards [hae_g] with z hz
    simp only [τ, spherePairKernel, LinearIsometryEquiv.unitSphereRiemannianIsometry_apply, hz,
      LinearIsometryEquiv.coe_smul_unitSphere, Q.inner_map_map]
  have hfubini (n : ℕ) (φ : Sph d → ℝ) (hφ : Continuous φ) :
      ((c_n n)⁻¹ * a_n n) * ∫ y, φ y ∂ν =
        ∫ x, g x * ((c_n n)⁻¹ * ∫ y, spherePairKernel d n x y * φ y ∂ν) ∂ν := by
    have hprod_int : Integrable
        (fun p : Sph d × Sph d ↦ g p.1 * (spherePairKernel d n p.1 p.2 * φ p.2)) (ν.prod ν) :=
      (hg_int.comp_fst _).mul_continuous_of_compactSpace
        ((continuous_uncurry_spherePairKernel d n).mul (hφ.comp continuous_snd))
    have hswap := integral_integral_swap
      (f := fun x y ↦ g x * (spherePairKernel d n x y * φ y)) hprod_int
    have hlhs : ∫ y, (∫ x, g x * (spherePairKernel d n x y * φ y) ∂ν) ∂ν =
        a_n n * ∫ y, φ y ∂ν := by
      have hstep (y : Sph d) : ∫ x, g x * (spherePairKernel d n x y * φ y) ∂ν = a_n n * φ y := by
        have heq : (fun x ↦ g x * (spherePairKernel d n x y * φ y)) =
            fun x ↦ (spherePairKernel d n y x * g x) * φ y := by
          ext x; rw [spherePairKernel_symm d n x y]; ring
        rw [heq, integral_mul_const, hint_Kg n y]
      simp_rw [hstep, integral_const_mul]
    calc ((c_n n)⁻¹ * a_n n) * ∫ y, φ y ∂ν
        = (c_n n)⁻¹ * (a_n n * ∫ y, φ y ∂ν) := by ring
      _ = (c_n n)⁻¹ * ∫ y, (∫ x, g x * (spherePairKernel d n x y * φ y) ∂ν) ∂ν := by rw [hlhs]
      _ = (c_n n)⁻¹ * ∫ x, (∫ y, g x * (spherePairKernel d n x y * φ y) ∂ν) ∂ν := by rw [hswap]
      _ = ∫ x, g x * ((c_n n)⁻¹ * ∫ y, spherePairKernel d n x y * φ y ∂ν) ∂ν := by
        rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp_rw [integral_const_mul]; ring
  have hμ_pos : 0 < ν.real univ := ENNReal.toReal_pos
    (IsOpen.measure_ne_zero _ isOpen_univ
      (nonempty_iff_univ_nonempty.1 (nonempty_unitSphere d (E1 d)))) (measure_ne_top _ univ)
  let c : ℝ := (ν.real univ)⁻¹ * ∫ x, g x ∂ν
  have hratio (n : ℕ) : (c_n n)⁻¹ * a_n n = c := by
    have h1 := hfubini n (fun _ ↦ 1) continuous_const
    simp only [mul_one, integral_const, smul_eq_mul] at h1
    have hinner (x : Sph d) : (c_n n)⁻¹ * ∫ y, spherePairKernel d n x y ∂ν = 1 := by
      rw [hint_K n x, inv_mul_cancel₀ (hc_pos n).ne']
    simp_rw [hinner, mul_one] at h1; dsimp only [c]; rw [← h1]; field_simp [hμ_pos.ne']
  refine ⟨c, fun φ hφ ↦ ?_⟩
  obtain ⟨x_max, -, hx_max⟩ := isCompact_univ.exists_isMaxOn
    (nonempty_iff_univ_nonempty.1 (nonempty_unitSphere d (E1 d))) hφ.norm.continuousOn
  let M : ℝ := ‖φ x_max‖
  have hM_bound (y : Sph d) : |φ y| ≤ M := by
    have hm : ‖φ y‖ ≤ ‖φ x_max‖ := hx_max (mem_univ y); rwa [Real.norm_eq_abs] at hm
  let T_n : ℕ → Sph d → ℝ := fun n x ↦ (c_n n)⁻¹ * ∫ y, spherePairKernel d n x y * φ y ∂ν
  have hT_meas (n : ℕ) : AEStronglyMeasurable (T_n n) ν :=
    (((continuous_uncurry_spherePairKernel d n).mul
      (hφ.comp continuous_snd)).integrable_of_compactSpace
      (μ := ν.prod ν)).aestronglyMeasurable.integral_prod_right'.const_smul (c_n n)⁻¹
  have hT_bound (n : ℕ) (x : Sph d) : ‖T_n n x‖ ≤ M := by
    dsimp only [T_n]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (hc_pos n)),
      ← Real.norm_eq_abs (∫ y, spherePairKernel d n x y * φ y ∂ν)]
    have h1 : ‖∫ y, spherePairKernel d n x y * φ y ∂ν‖ ≤ ∫ y, spherePairKernel d n x y * M ∂ν :=
      (norm_integral_le_integral_norm _).trans <|
        integral_mono (hint_Kmul n x hφ).norm (hint_Kmul n x continuous_const) fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spherePairKernel_nonneg d n x y)]
          exact mul_le_mul_of_nonneg_left (hM_bound y) (spherePairKernel_nonneg d n x y)
    calc (c_n n)⁻¹ * ‖∫ y, spherePairKernel d n x y * φ y ∂ν‖
        ≤ (c_n n)⁻¹ * ∫ y, spherePairKernel d n x y * M ∂ν :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (hc_pos n).le)
      _ = M := by rw [integral_mul_const, hint_K n x, inv_mul_cancel_left₀ (hc_pos n).ne']
  have hT_lim (x : Sph d) : Tendsto (fun n ↦ T_n n x) atTop (𝓝 (φ x)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hφ) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ ^ 2); refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff_eq : T_n n x - φ x = (c_n n)⁻¹ * ∫ y, spherePairKernel d n x y * (φ y - φ x) ∂ν := by
      have hsub : (fun y ↦ spherePairKernel d n x y * (φ y - φ x)) =
          fun y ↦ spherePairKernel d n x y * φ y - spherePairKernel d n x y * φ x := by ext y; ring
      rw [hsub, integral_sub (hint_Kmul n x hφ) (hint_Kmul n x continuous_const),
        integral_mul_const, hint_K n x]; dsimp only [T_n]; field_simp [(hc_pos n).ne']
    have hpt (y : Sph d) :
        ‖spherePairKernel d n x y * (φ y - φ x)‖ ≤ spherePairKernel d n x y * (ε / 2) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spherePairKernel_nonneg d n x y)]
      by_cases hclose : 1 - ⟪(x : E1 d), (y : E1 d)⟫_ℝ < ((n : ℝ) + 1)⁻¹
      · have hd_eq : dist y x ^ 2 = 2 * (1 - ⟪(x : E1 d), (y : E1 d)⟫_ℝ) := by
          rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere y,
            norm_eq_of_mem_sphere x, real_inner_comm (y : E1 d)]; ring
        have hn_gt : 2 / δ ^ 2 < (n : ℝ) + 1 := by
          have hle : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hinv_lt : ((n : ℝ) + 1)⁻¹ < δ ^ 2 / 2 := by
          have h1 : 2 < δ ^ 2 * ((n : ℝ) + 1) := (div_lt_iff₀' (sq_pos_of_pos hδ_pos)).1 hn_gt
          rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
        have hdist_lt : dist y x < δ := by nlinarith [dist_nonneg (x := y) (y := x)]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using (hδ hdist_lt).le)
          (spherePairKernel_nonneg d n x y)
      · rw [spherePairKernel, sphereTentKernel_eq_zero_of_lt (le_of_not_gt hclose), zero_mul,
          zero_mul]
    have hnorm_le : ‖T_n n x - φ x‖ ≤ ε / 2 := by
      rw [hdiff_eq, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (hc_pos n).le)]
      calc (c_n n)⁻¹ * ‖∫ y, spherePairKernel d n x y * (φ y - φ x) ∂ν‖
          ≤ (c_n n)⁻¹ * ∫ y, ‖spherePairKernel d n x y * (φ y - φ x)‖ ∂ν :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.2 (hc_pos n).le)
        _ ≤ (c_n n)⁻¹ * ∫ y, spherePairKernel d n x y * (ε / 2) ∂ν :=
            mul_le_mul_of_nonneg_left
              (integral_mono (hint_Kmul n x (hφ.sub continuous_const)).norm
                (hint_Kmul n x continuous_const) hpt) (inv_nonneg.2 (hc_pos n).le)
        _ = ε / 2 := by rw [integral_mul_const, hint_K n x, inv_mul_cancel_left₀ (hc_pos n).ne']
    rw [dist_eq_norm]; linarith
  have hdct := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n x ↦ g x * T_n n x) (f := fun x ↦ g x * φ x) (bound := fun x ↦ ‖g x‖ * M)
    (fun n ↦ hg_int.aestronglyMeasurable.mul (hT_meas n)) (hg_int.norm.mul_const M)
    (fun n ↦ .of_forall fun x ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hT_bound n x) (norm_nonneg _))
    (.of_forall fun x ↦ (hT_lim x).const_mul (g x))
  have hseq_eq : (fun n ↦ ∫ x, g x * T_n n x ∂ν) = fun _ ↦ c * ∫ y, φ y ∂ν :=
    funext fun n ↦ by have hf := hfubini n φ hφ; rw [hratio n] at hf; exact hf.symm
  exact tendsto_nhds_unique hdct (by rw [hseq_eq]; exact tendsto_const_nhds)

private theorem eq_smul_ofSmooth_one_of_inner_ofSmooth {d : ℕ} (F : SobolevH1 (𝓡 d) (Sph d))
    (c : ℝ) (hinner : ∀ u : C^∞⟮𝓡 d, Sph d; ℝ⟯,
      ⟪SobolevH1.toLp F, SobolevH1.toLp (SobolevH1.ofSmooth u)⟫_ℝ =
        c * ∫ y, u y ∂riemannianVolume (𝓡 d) (Sph d)) :
    F = c • SobolevH1.ofSmooth 1 := by
  rw [← sub_eq_zero]; apply SobolevH1.toLp_injective; rw [ContinuousLinearMap.map_zero]
  let D : SobolevH1 (𝓡 d) (Sph d) := F - c • SobolevH1.ofSmooth 1
  have hD_orth (u : C^∞⟮𝓡 d, Sph d; ℝ⟯) :
      ⟪SobolevH1.toLp D, SobolevH1.toLp (SobolevH1.ofSmooth u)⟫_ℝ = 0 := by
    have h2 : ⟪SobolevH1.toLp (SobolevH1.ofSmooth (1 : C^∞⟮𝓡 d, Sph d; ℝ⟯)),
        SobolevH1.toLp (SobolevH1.ofSmooth u)⟫_ℝ = ∫ y, u y ∂riemannianVolume (𝓡 d) (Sph d) := by
      rw [SobolevH1.inner_toLp_ofSmooth]; exact integral_congr_ae (.of_forall fun y ↦ one_mul (u y))
    dsimp only [D]
    rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, hinner u, h2, sub_self]
  have hD_all (G : SobolevH1 (𝓡 d) (Sph d)) : ⟪SobolevH1.toLp D, SobolevH1.toLp G⟫_ℝ = 0 :=
    SobolevH1.induction_on G
      (isClosed_eq (continuous_const.inner SobolevH1.toLp.continuous) continuous_const) hD_orth
  exact inner_self_eq_zero.1 (hD_all D)

/-- **Spherical constancy from two orthogonal-axis stabilizers**: if `d ≥ 2`, `v₁, v₂ ∈ Sᵈ` are
orthogonal, and `F ∈ H¹(Sᵈ)` is invariant under every `R ∈ O(d + 1)` fixing `v₁` and under every
`R ∈ O(d + 1)` fixing `v₂`, then `F` is a constant multiple of `SobolevH1.ofSmooth 1`. -/
theorem eq_smul_ofSmooth_one_of_invariant_orth_axes {d : ℕ} (hd : 2 ≤ d)
    {v₁ v₂ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (horth : ⟪(v₁ : EuclideanSpace ℝ (Fin (d + 1))), (v₂ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0)
    (F : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (h₁ : ∀ R : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      R • v₁ = v₁ → sphereIsoH1 R F = F)
    (h₂ : ∀ R : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      R • v₂ = v₂ → sphereIsoH1 R F = F) :
    ∃ c : ℝ, F = c • SobolevH1.ofSmooth 1 := by
  have htrans (y : Sph d) : ∃ Q : E1 d ≃ₗᵢ[ℝ] E1 d, Q • v₁ = y ∧
      (∀ᵐ z ∂riemannianVolume (𝓡 d) (Sph d), SobolevH1.toLp F (Q • z) = SobolevH1.toLp F z) := by
    obtain ⟨R₁, T₂, R₃, hR₁, hT₂, hR₃, hmap⟩ := exists_orth_stabilizers_trans hd horth v₁ y
    let Q : E1 d ≃ₗᵢ[ℝ] E1 d := (R₁.trans T₂).trans R₃
    have hQv : Q • v₁ = y := (Subtype.ext (by simp [Q])).trans hmap
    have hQinv : sphereIsoH1 Q.symm F = F := by
      change sphereIsoH1 ((R₃.symm.trans T₂.symm).trans R₁.symm) F = F
      rw [← sphereIsoH1_trans, ← sphereIsoH1_trans, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.trans_apply, h₁ R₃.symm (symm_smul_unitSphere_eq_self R₃ hR₃),
        h₂ T₂.symm (symm_smul_unitSphere_eq_self T₂ hT₂),
        h₁ R₁.symm (symm_smul_unitSphere_eq_self R₁ hR₁)]
    refine ⟨Q, hQv, ?_⟩
    have h1 := toLp_sphereIsoH1_ae Q.symm F; rw [hQinv] at h1
    filter_upwards [h1] with z hz; simpa only [LinearIsometryEquiv.symm_symm] using hz.symm
  have hg_int : Integrable (SobolevH1.toLp F) (riemannianVolume (𝓡 d) (Sph d)) :=
    memLp_one_iff_integrable.1 ((Lp.memLp (SobolevH1.toLp F)).mono_exponent one_le_two)
  obtain ⟨c, hc⟩ := exists_const_integral_mul_of_sphere_trans v₁ (SobolevH1.toLp F) hg_int htrans
  refine ⟨c, eq_smul_ofSmooth_one_of_inner_ofSmooth F c fun u ↦ ?_⟩
  rw [SobolevH1.inner_toLp_ofSmooth_right]; exact hc u (map_continuous u)

private theorem sphereIsoH1_symm_stereoToD1p0_eq_of_radial {d : ℕ} (hd : 2 < d) (v : Sph d)
    {f : D12 d} (hf_rad : ∀ R₀ : Euc d ≃ₗᵢ[ℝ] Euc d,
      (fun y ↦ D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        f (R₀ y)) =ᵐ[volume]
      D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f)
    (R : E1 d ≃ₗᵢ[ℝ] E1 d) (hRv : R • v = v) :
    sphereIsoH1 R ((stereoToD1p0 d hd v).symm f) = (stereoToD1p0 d hd v).symm f := by
  let F := (stereoToD1p0 d hd v).symm f
  have hF : stereoToD1p0 d hd v F = f := (stereoToD1p0 d hd v).apply_symm_apply f
  have hRv_val : R (v : E1 d) = v := by
    simpa only [LinearIsometryEquiv.coe_smul_unitSphere] using congr_arg Subtype.val hRv
  have hRsymm_v : R.symm (v : E1 d) = v := R.injective (by rw [R.apply_symm_apply, hRv_val])
  have hmem_orth {Q : E1 d ≃ₗᵢ[ℝ] E1 d} (hQv : Q (v : E1 d) = v) (w : (ℝ ∙ (v : E1 d))ᗮ) :
      Q (w : E1 d) ∈ (ℝ ∙ (v : E1 d))ᗮ := by
    have hw := Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact (congrArg (⟪Q (w : E1 d), ·⟫_ℝ) hQv.symm).trans ((Q.inner_map_map _ _).trans hw)
  let R_perp : (ℝ ∙ (v : E1 d))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (v : E1 d))ᗮ :=
    { toFun w := ⟨R.symm (w : E1 d), hmem_orth hRsymm_v w⟩
      invFun w := ⟨R (w : E1 d), hmem_orth hRv_val w⟩
      left_inv w := Subtype.ext (R.apply_symm_apply (w : E1 d))
      right_inv w := Subtype.ext (R.symm_apply_apply (w : E1 d))
      map_add' w₁ w₂ := Subtype.ext (map_add R.symm (w₁ : E1 d) (w₂ : E1 d))
      map_smul' c w := Subtype.ext (map_smul R.symm c (w : E1 d))
      norm_map' w := R.symm.norm_map (w : E1 d) }
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
    (ne_zero_of_mem_unit_sphere v)).repr
  let R₀ : Euc d ≃ₗᵢ[ℝ] Euc d := (U.symm.trans R_perp).trans U
  have hequiv (y : Euc d) : equatorialStereoInv v (R₀ y) = R.symm • equatorialStereoInv v y := by
    apply Subtype.ext
    rw [LinearIsometryEquiv.coe_smul_unitSphere, coe_equatorialStereoInv v (R₀ y),
      coe_equatorialStereoInv v y, R₀.norm_map y, map_add, map_smul, map_smul, hRsymm_v]
    congr 2; have hU : U.symm (R₀ y) = R_perp (U.symm y) := by simp [R₀]
    rw [hU]; rfl
  apply (stereoToD1p0 d hd v).injective; rw [hF]
  apply D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top
    (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
  refine Lp.ext ?_
  have h3 := (LinearIsometryEquiv.measurePreserving R₀).quasiMeasurePreserving.ae
    (sobolevEmbeddingL_stereoToD1p0_ae hd v F); rw [hF] at h3
  filter_upwards [ae_restrict_of_ae (sobolevEmbeddingL_stereoToD1p0_ae hd v (sphereIsoH1 R F)),
    ae_restrict_of_ae ((ae_comp_equatorialStereoInv_iff (by omega) v).2 (toLp_sphereIsoH1_ae R F)),
    ae_restrict_of_ae h3, ae_restrict_of_ae (hf_rad R₀)] with y hy1 hy2 hy3 hy4
  have hb_rot : bubble 1 0 (R₀ y) = bubble 1 0 y := by
    simp only [bubble_apply, sub_zero, R₀.norm_map]
  rw [hy1, hy2, ← hequiv y, ← hb_rot, ← hy3, hy4]

/-- **Competing-symmetry radiality rigidity (general orthogonal-axis form)**: if `d > 2`,
`v ∈ Sᵈ`, `Q ∈ O(d + 1)` maps `v` to an orthogonal vector (`⟪Q⁻¹ v, v⟫ = 0`), and both `f` and
`conformalD1p0 d hd v Q f` are `O(d)`-radial a.e. on `ℝᵈ`, then
`f = c • bubbleD1p0 d hd 1 one_pos 0` for some `c : ℝ`. -/
theorem eq_smul_bubbleD1p0_of_radial_and_conformal_radial {d : ℕ} (hd : 2 < d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (horth : ⟪Q.symm (v : EuclideanSpace ℝ (Fin (d + 1))),
      (v : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0)
    {f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2}
    (hf_rad : ∀ R₀ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (fun y ↦ D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        f (R₀ y)) =ᵐ[volume]
      D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f)
    (hQf_rad : ∀ R₀ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (fun y ↦ D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (conformalD1p0 d hd v Q f) (R₀ y)) =ᵐ[volume]
      D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (conformalD1p0 d hd v Q f)) :
    ∃ c : ℝ, f = c • bubbleD1p0 d hd 1 one_pos 0 := by
  let F := (stereoToD1p0 d hd v).symm f
  have hF : stereoToD1p0 d hd v F = f := (stereoToD1p0 d hd v).apply_symm_apply f
  let v₂ : Sph d := Q.symm • v
  have horth' : ⟪(v : E1 d), (v₂ : E1 d)⟫_ℝ = 0 := by
    rw [real_inner_comm]; simpa only [v₂, LinearIsometryEquiv.coe_smul_unitSphere] using horth
  have h₂ : ∀ R : E1 d ≃ₗᵢ[ℝ] E1 d, R • v₂ = v₂ → sphereIsoH1 R F = F := fun R hRv₂ ↦ by
    let R' : E1 d ≃ₗᵢ[ℝ] E1 d := (Q.symm.trans R).trans Q
    have hR'v : R' • v = v := Subtype.ext <| by
      simp only [R', LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.trans_apply]
      have hRv₂_val : R (Q.symm (v : E1 d)) = Q.symm (v : E1 d) := by
        simpa only [v₂, LinearIsometryEquiv.coe_smul_unitSphere] using congr_arg Subtype.val hRv₂
      rw [hRv₂_val, Q.apply_symm_apply]
    have hstep := sphereIsoH1_symm_stereoToD1p0_eq_of_radial hd v hQf_rad R' hR'v
    rw [conformalD1p0_apply, LinearEquiv.symm_apply_apply] at hstep
    apply (sphereIsoH1 Q).injective; have heq : Q.trans R' = R.trans Q := by ext x; simp [R']
    rw [← LinearIsometryEquiv.trans_apply, sphereIsoH1_trans, ← heq, ← sphereIsoH1_trans,
      LinearIsometryEquiv.trans_apply, hstep]
  obtain ⟨c, hc⟩ := eq_smul_ofSmooth_one_of_invariant_orth_axes (by omega) horth' F
    (sphereIsoH1_symm_stereoToD1p0_eq_of_radial hd v hf_rad) h₂
  exact ⟨c, by rw [← hF, hc, map_smul, stereoToD1p0_ofSmooth_const_one]⟩

/-- **Competing-symmetry radiality rigidity for `conformalU`**: if `d > 2` and both `f` and
`conformalU d hd f` are `O(d)`-radial a.e. on `ℝᵈ`, then `f = c • bubbleD1p0 d hd 1 one_pos 0`
for some `c : ℝ`. -/
theorem eq_smul_bubbleD1p0_of_radial_and_conformalU_radial {d : ℕ} (hd : 2 < d)
    {f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) (⊤ : Opens _) 2}
    (hf_rad : ∀ R₀ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (fun y ↦ D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        f (R₀ y)) =ᵐ[volume]
      D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f)
    (hUf_rad : ∀ R₀ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (fun y ↦ D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (conformalU d hd f) (R₀ y)) =ᵐ[volume]
      D1p0.sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
        (conformalU d hd f)) :
    ∃ c : ℝ, f = c • bubbleD1p0 d hd 1 one_pos 0 :=
  eq_smul_bubbleD1p0_of_radial_and_conformal_radial hd (canonicalPole d)
    (competingSwapQ d (by omega)) (inner_competingSwapQ_canonicalPole (by omega)) hf_rad hUf_rad

end CompetingSymmetry

end TauCeti.Yamabe
