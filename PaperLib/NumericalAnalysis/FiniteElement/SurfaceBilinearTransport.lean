/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.SurfaceLiftPerturbation

/-!
# Measure-Parametric Evolving Surface Bilinear Transport Identities

This module establishes measure-parametric evolving bilinear transport identities for mass,
Lagrange-multiplier saddle-point, covariant vector-gradient, and Boussinesq–Scriven rate-of-strain
variational forms along an `EvolvingSurfaceFlow`, unifying continuous, discrete triangulated, and
closest-point lifted evolving-surface transport formulas.

## Main declarations

* `FiniteElement.SurfaceLift.covGradTransportDensity`,
  `FiniteElement.SurfaceLift.strainTransportDensity`: pointwise transport densities for covariant
  vector gradients and symmetric surface rate-of-strain tensors.
* `FiniteElement.SurfaceLift.hasDerivAt_measureScalarMass`,
  `FiniteElement.SurfaceLift.hasDerivAt_measureVecMass`: scalar and vector mass bilinear transport
  identities.
* `FiniteElement.SurfaceLift.hasDerivAt_measureLagrangePairing`: saddle-point Lagrange bilinear
  transport identity.
* `FiniteElement.SurfaceLift.hasDerivAt_measureCovGradInner`,
  `FiniteElement.SurfaceLift.hasDerivAt_measureStrainInner`: covariant-gradient and rate-of-strain
  bilinear transport identities.
-/

public section

open Filter Function Matrix MeasureTheory Measure Set TangentialCalculus
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace FiniteElement.SurfaceLift

/-! ### 4. Measure-parametric evolving bilinear transport identities -/

section MeasureBilinearTransport

private lemma setIntegral_add3 {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    {f₁ f₂ f₃ : X → ℝ} (h₁ : IntegrableOn f₁ S μ) (h₂ : IntegrableOn f₂ S μ)
    (h₃ : IntegrableOn f₃ S μ) :
    (∫ x in S, (f₁ x + f₂ x + f₃ x) ∂μ) =
      (∫ x in S, f₁ x ∂μ) + (∫ x in S, f₂ x ∂μ) + ∫ x in S, f₃ x ∂μ := by
  have h12 : IntegrableOn (fun x ↦ f₁ x + f₂ x) S μ := h₁.add h₂
  rw [integral_add h12 h₃, integral_add h₁ h₂]

private lemma setIntegral_add4 {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    {f₁ f₂ f₃ f₄ : X → ℝ} (h₁ : IntegrableOn f₁ S μ) (h₂ : IntegrableOn f₂ S μ)
    (h₃ : IntegrableOn f₃ S μ) (h₄ : IntegrableOn f₄ S μ) :
    (∫ x in S, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ) =
      (∫ x in S, f₁ x ∂μ) + (∫ x in S, f₂ x ∂μ) + (∫ x in S, f₃ x ∂μ) + ∫ x in S, f₄ x ∂μ := by
  have h12 : IntegrableOn (fun x ↦ f₁ x + f₂ x) S μ := h₁.add h₂
  have h123 : IntegrableOn (fun x ↦ f₁ x + f₂ x + f₃ x) S μ := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-- Pointwise density of the covariant-gradient transport residual `d(t; V; w, v)`. -/
def covGradTransportDensity (n : Fin 3 → ℝ) (V w v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : ℝ :=
  ⟪projectorMaterialDerivMatrix n V x * dirVecSurfaceGrad n w x, covVecSurfaceGrad n v x⟫_ℝ +
    ⟪covVecSurfaceGrad n w x, projectorMaterialDerivMatrix n V x * dirVecSurfaceGrad n v x⟫_ℝ +
    vecSurfaceDiv n V x * ⟪covVecSurfaceGrad n w x, covVecSurfaceGrad n v x⟫_ℝ -
    (2 : ℝ) * ⟪covVecSurfaceGrad n w x * surfaceRateOfStrain n V x, covVecSurfaceGrad n v x⟫_ℝ

theorem covGradTransportDensity_def (n : Fin 3 → ℝ) (V w v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    covGradTransportDensity n V w v x =
      ⟪projectorMaterialDerivMatrix n V x * dirVecSurfaceGrad n w x, covVecSurfaceGrad n v x⟫_ℝ +
        ⟪covVecSurfaceGrad n w x, projectorMaterialDerivMatrix n V x * dirVecSurfaceGrad n v x⟫_ℝ +
        vecSurfaceDiv n V x * ⟪covVecSurfaceGrad n w x, covVecSurfaceGrad n v x⟫_ℝ -
        (2 : ℝ) * ⟪covVecSurfaceGrad n w x * surfaceRateOfStrain n V x,
          covVecSurfaceGrad n v x⟫_ℝ := by rfl

/-- Pointwise density of the Boussinesq–Scriven rate-of-strain transport residual
`bfd(t; V; w, v)`. -/
def strainTransportDensity (n : Fin 3 → ℝ) (V w v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : ℝ :=
  let Pdot := projectorMaterialDerivMatrix n V x
  let D := surfaceDeformationTensor n V x
  let Gw := dirVecSurfaceGrad n w x
  let Gv := dirVecSurfaceGrad n v x
  let Ew := surfaceRateOfStrain n w x
  let Ev := surfaceRateOfStrain n v x
  let Rw := (2 : ℝ)⁻¹ • (Pdot * Gw - tangentProj n * Gw * Dᵀ +
    (Pdot * Gw - tangentProj n * Gw * Dᵀ)ᵀ)
  let Rv := (2 : ℝ)⁻¹ • (Pdot * Gv - tangentProj n * Gv * Dᵀ +
    (Pdot * Gv - tangentProj n * Gv * Dᵀ)ᵀ)
  ⟪Rw, Ev⟫_ℝ + ⟪Ew, Rv⟫_ℝ + vecSurfaceDiv n V x * ⟪Ew, Ev⟫_ℝ

theorem strainTransportDensity_def (n : Fin 3 → ℝ) (V w v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    strainTransportDensity n V w v x =
      (let Pdot := projectorMaterialDerivMatrix n V x
       let D := surfaceDeformationTensor n V x
       let Gw := dirVecSurfaceGrad n w x
       let Gv := dirVecSurfaceGrad n v x
       let Ew := surfaceRateOfStrain n w x
       let Ev := surfaceRateOfStrain n v x
       let Rw := (2 : ℝ)⁻¹ • (Pdot * Gw - tangentProj n * Gw * Dᵀ +
         (Pdot * Gw - tangentProj n * Gw * Dᵀ)ᵀ)
       let Rv := (2 : ℝ)⁻¹ • (Pdot * Gv - tangentProj n * Gv * Dᵀ +
         (Pdot * Gv - tangentProj n * Gv * Dᵀ)ᵀ)
       ⟪Rw, Ev⟫_ℝ + ⟪Ew, Rv⟫_ℝ + vecSurfaceDiv n V x * ⟪Ew, Ev⟫_ℝ) := by rfl

/-- **Measure-parametric scalar mass transport identity**: differentiates
`s ↦ ∫ x in Φ.surface s, f s x * g s x ∂(μ s)` from scalar Reynolds transport on `(Φ, μ)`. -/
theorem hasDerivAt_measureScalarMass (Φ : EvolvingSurfaceFlow)
    (μ : ℝ → Measure (Fin 3 → ℝ)) (nField : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {f g : ℝ → (Fin 3 → ℝ) → ℝ} {t : ℝ}
    (hMeas : MeasurableSet (Φ.surface t))
    (hReynolds : HasDerivAt (fun s ↦ ∫ x in Φ.surface s, f s x * g s x ∂(μ s))
      (∫ x in Φ.surface t,
        (scalarMaterialDeriv Φ (fun s y ↦ f s y * g s y) t x +
          vecSurfaceDiv (nField t x) (Φ.vel t) x * (f t x * g t x)) ∂(μ t)) t)
    (hf_diff : ∀ x ∈ Φ.surface t, DifferentiableAt ℝ (fun s ↦ f s (Φ.toFun s (Φ.invFun t x))) t)
    (hg_diff : ∀ x ∈ Φ.surface t, DifferentiableAt ℝ (fun s ↦ g s (Φ.toFun s (Φ.invFun t x))) t)
    (hint1 : IntegrableOn (fun x ↦ scalarMaterialDeriv Φ f t x * g t x) (Φ.surface t) (μ t))
    (hint2 : IntegrableOn (fun x ↦ f t x * scalarMaterialDeriv Φ g t x) (Φ.surface t) (μ t))
    (hint3 : IntegrableOn (fun x ↦ vecSurfaceDiv (nField t x) (Φ.vel t) x * f t x * g t x)
      (Φ.surface t) (μ t)) :
    HasDerivAt (fun s ↦ ∫ x in Φ.surface s, f s x * g s x ∂(μ s))
      ((∫ x in Φ.surface t, scalarMaterialDeriv Φ f t x * g t x ∂(μ t)) +
        (∫ x in Φ.surface t, f t x * scalarMaterialDeriv Φ g t x ∂(μ t)) +
        ∫ x in Φ.surface t, vecSurfaceDiv (nField t x) (Φ.vel t) x * f t x * g t x ∂(μ t)) t := by
  refine hReynolds.congr_deriv ?_
  rw [← setIntegral_add3 hint1 hint2 hint3]
  refine setIntegral_congr_fun hMeas fun x hx ↦ ?_
  rw [scalarMaterialDeriv_mul Φ (hf_diff x hx) (hg_diff x hx), Φ.right_inv t hx]
  ring

/-- **Measure-parametric vector mass transport identity**: differentiates
`s ↦ ∫ x in Φ.surface s, dotProduct (w s x) (v s x) ∂(μ s)`. -/
theorem hasDerivAt_measureVecMass (Φ : EvolvingSurfaceFlow)
    (μ : ℝ → Measure (Fin 3 → ℝ)) (nField : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {w v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t : ℝ}
    (hMeas : MeasurableSet (Φ.surface t))
    (hReynolds : HasDerivAt (fun s ↦ ∫ x in Φ.surface s, dotProduct (w s x) (v s x) ∂(μ s))
      (∫ x in Φ.surface t,
        (scalarMaterialDeriv Φ (fun s y ↦ dotProduct (w s y) (v s y)) t x +
          vecSurfaceDiv (nField t x) (Φ.vel t) x * dotProduct (w t x) (v t x)) ∂(μ t)) t)
    (hw_diff : ∀ x ∈ Φ.surface t, ∀ i,
      DifferentiableAt ℝ (fun s ↦ w s (Φ.toFun s (Φ.invFun t x)) i) t)
    (hv_diff : ∀ x ∈ Φ.surface t, ∀ i,
      DifferentiableAt ℝ (fun s ↦ v s (Φ.toFun s (Φ.invFun t x)) i) t)
    (hint1 : IntegrableOn (fun x ↦ dotProduct (vecMaterialDeriv Φ w t x) (v t x))
      (Φ.surface t) (μ t))
    (hint2 : IntegrableOn (fun x ↦ dotProduct (w t x) (vecMaterialDeriv Φ v t x))
      (Φ.surface t) (μ t))
    (hint3 : IntegrableOn (fun x ↦ vecSurfaceDiv (nField t x) (Φ.vel t) x *
      dotProduct (w t x) (v t x)) (Φ.surface t) (μ t)) :
    HasDerivAt (fun s ↦ ∫ x in Φ.surface s, dotProduct (w s x) (v s x) ∂(μ s))
      ((∫ x in Φ.surface t, dotProduct (vecMaterialDeriv Φ w t x) (v t x) ∂(μ t)) +
        (∫ x in Φ.surface t, dotProduct (w t x) (vecMaterialDeriv Φ v t x) ∂(μ t)) +
        ∫ x in Φ.surface t,
          vecSurfaceDiv (nField t x) (Φ.vel t) x * dotProduct (w t x) (v t x) ∂(μ t)) t := by
  refine hReynolds.congr_deriv ?_
  rw [← setIntegral_add3 hint1 hint2 hint3]
  refine setIntegral_congr_fun hMeas fun x hx ↦ ?_
  rw [scalarMaterialDeriv_dotProduct Φ hx (hw_diff x hx) (hv_diff x hx)]

/-- **Measure-parametric saddle-point Lagrange bilinear transport identity**: differentiates
`b^L(s; w, {q, ξ})` into `b^L(∂^∘ w, {q, ξ}) + b^L(w, {q_dot, ξ_dot}) + b̃(V; w, {q, ξ})`. -/
theorem hasDerivAt_measureLagrangePairing (Φ : EvolvingSurfaceFlow)
    (μ : ℝ → Measure (Fin 3 → ℝ)) (nField : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {w : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {q xi : ℝ → (Fin 3 → ℝ) → ℝ}
    {q_dot : (Fin 3 → ℝ) → ℝ} {t : ℝ}
    (hMeas : MeasurableSet (Φ.surface t))
    (hReyGrad : HasDerivAt
      (fun s ↦ ∫ x in Φ.surface s,
        dotProduct (w s x) (scalarTangentialGrad (nField s x) (q s) x) ∂(μ s))
      (∫ x in Φ.surface t,
        (scalarMaterialDeriv Φ
          (fun s y ↦ dotProduct (w s y) (scalarTangentialGrad (nField s y) (q s) y)) t x +
          vecSurfaceDiv (nField t x) (Φ.vel t) x *
            dotProduct (w t x) (scalarTangentialGrad (nField t x) (q t) x)) ∂(μ t)) t)
    (hReyNorm : HasDerivAt
      (fun s ↦ ∫ x in Φ.surface s, xi s x * dotProduct (w s x) (nField s x) ∂(μ s))
      (∫ x in Φ.surface t,
        (scalarMaterialDeriv Φ (fun s y ↦ xi s y * dotProduct (w s y) (nField s y)) t x +
          vecSurfaceDiv (nField t x) (Φ.vel t) x *
            (xi t x * dotProduct (w t x) (nField t x))) ∂(μ t)) t)
    (hw_diff : ∀ x ∈ Φ.surface t, ∀ i,
      DifferentiableAt ℝ (fun s ↦ w s (Φ.toFun s (Φ.invFun t x)) i) t)
    (hn_diff : ∀ x ∈ Φ.surface t, ∀ i,
      DifferentiableAt ℝ (fun s ↦ nField s (Φ.toFun s (Φ.invFun t x)) i) t)
    (hxi_diff : ∀ x ∈ Φ.surface t,
      DifferentiableAt ℝ (fun s ↦ xi s (Φ.toFun s (Φ.invFun t x))) t)
    (hqg_diff : ∀ x ∈ Φ.surface t, ∀ i, DifferentiableAt ℝ
      (fun s ↦ scalarTangentialGrad (nField s (Φ.toFun s (Φ.invFun t x))) (q s)
        (Φ.toFun s (Φ.invFun t x)) i) t)
    (hq_comm : ∀ x ∈ Φ.surface t,
      vecMaterialDeriv Φ (fun s y ↦ scalarTangentialGrad (nField s y) (q s) y) t x =
        scalarTangentialGrad (nField t x) q_dot x -
          surfaceDeformationTensor (nField t x) (Φ.vel t) x *ᵥ
            scalarTangentialGrad (nField t x) (q t) x)
    (hi_wg : IntegrableOn
      (fun x ↦ dotProduct (vecMaterialDeriv Φ w t x) (scalarTangentialGrad (nField t x) (q t) x))
      (Φ.surface t) (μ t))
    (hi_qg : IntegrableOn
      (fun x ↦ dotProduct (w t x) (scalarTangentialGrad (nField t x) q_dot x))
      (Φ.surface t) (μ t))
    (hi_divB : IntegrableOn
      (fun x ↦ dotProduct (w t x)
        (divTransportTensor (nField t x) (Φ.vel t) x *ᵥ
          scalarTangentialGrad (nField t x) (q t) x))
      (Φ.surface t) (μ t))
    (hi_wn : IntegrableOn
      (fun x ↦ xi t x * dotProduct (vecMaterialDeriv Φ w t x) (nField t x))
      (Φ.surface t) (μ t))
    (hi_xin : IntegrableOn
      (fun x ↦ scalarMaterialDeriv Φ xi t x * dotProduct (w t x) (nField t x))
      (Φ.surface t) (μ t))
    (hi_ndot : IntegrableOn
      (fun x ↦ xi t x * dotProduct (w t x) (vecMaterialDeriv Φ nField t x))
      (Φ.surface t) (μ t))
    (hi_divxi : IntegrableOn
      (fun x ↦ vecSurfaceDiv (nField t x) (Φ.vel t) x * xi t x *
        dotProduct (w t x) (nField t x))
      (Φ.surface t) (μ t)) :
    HasDerivAt
      (fun s ↦ (∫ x in Φ.surface s,
          dotProduct (w s x) (scalarTangentialGrad (nField s x) (q s) x) ∂(μ s)) +
        ∫ x in Φ.surface s, xi s x * dotProduct (w s x) (nField s x) ∂(μ s))
      (((∫ x in Φ.surface t,
            dotProduct (vecMaterialDeriv Φ w t x)
              (scalarTangentialGrad (nField t x) (q t) x) ∂(μ t)) +
          ∫ x in Φ.surface t,
            xi t x * dotProduct (vecMaterialDeriv Φ w t x) (nField t x) ∂(μ t)) +
        ((∫ x in Φ.surface t,
            dotProduct (w t x) (scalarTangentialGrad (nField t x) q_dot x) ∂(μ t)) +
          ∫ x in Φ.surface t,
            scalarMaterialDeriv Φ xi t x * dotProduct (w t x) (nField t x) ∂(μ t)) +
        ((∫ x in Φ.surface t,
            xi t x * dotProduct (w t x) (vecMaterialDeriv Φ nField t x) ∂(μ t)) +
          (∫ x in Φ.surface t,
            vecSurfaceDiv (nField t x) (Φ.vel t) x * xi t x *
              dotProduct (w t x) (nField t x) ∂(μ t)) +
          ∫ x in Φ.surface t,
            dotProduct (w t x) (divTransportTensor (nField t x) (Φ.vel t) x *ᵥ
              scalarTangentialGrad (nField t x) (q t) x) ∂(μ t))) t := by
  refine (hReyGrad.add hReyNorm).congr_deriv ?_
  have hpart1 :
      (∫ x in Φ.surface t,
        (scalarMaterialDeriv Φ
          (fun s y ↦ dotProduct (w s y) (scalarTangentialGrad (nField s y) (q s) y)) t x +
          vecSurfaceDiv (nField t x) (Φ.vel t) x *
            dotProduct (w t x) (scalarTangentialGrad (nField t x) (q t) x)) ∂(μ t)) =
      (∫ x in Φ.surface t,
          dotProduct (vecMaterialDeriv Φ w t x)
            (scalarTangentialGrad (nField t x) (q t) x) ∂(μ t)) +
        (∫ x in Φ.surface t,
          dotProduct (w t x) (scalarTangentialGrad (nField t x) q_dot x) ∂(μ t)) +
        ∫ x in Φ.surface t,
          dotProduct (w t x) (divTransportTensor (nField t x) (Φ.vel t) x *ᵥ
            scalarTangentialGrad (nField t x) (q t) x) ∂(μ t) := by
    rw [← setIntegral_add3 hi_wg hi_qg hi_divB]
    refine setIntegral_congr_fun hMeas fun x hx ↦ ?_
    rw [scalarMaterialDeriv_dotProduct Φ (v := fun s y ↦ scalarTangentialGrad (nField s y) (q s) y)
      hx (hw_diff x hx) (hqg_diff x hx), hq_comm x hx,
      divTransportTensor_def, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    ring
  have hpart2 :
      (∫ x in Φ.surface t,
        (scalarMaterialDeriv Φ (fun s y ↦ xi s y * dotProduct (w s y) (nField s y)) t x +
          vecSurfaceDiv (nField t x) (Φ.vel t) x *
            (xi t x * dotProduct (w t x) (nField t x))) ∂(μ t)) =
      (∫ x in Φ.surface t,
          xi t x * dotProduct (vecMaterialDeriv Φ w t x) (nField t x) ∂(μ t)) +
        (∫ x in Φ.surface t,
          scalarMaterialDeriv Φ xi t x * dotProduct (w t x) (nField t x) ∂(μ t)) +
        (∫ x in Φ.surface t,
          xi t x * dotProduct (w t x) (vecMaterialDeriv Φ nField t x) ∂(μ t)) +
        ∫ x in Φ.surface t,
          vecSurfaceDiv (nField t x) (Φ.vel t) x * xi t x *
            dotProduct (w t x) (nField t x) ∂(μ t) := by
    rw [← setIntegral_add4 hi_wn hi_xin hi_ndot hi_divxi]
    refine setIntegral_congr_fun hMeas fun x hx ↦ ?_
    have hwn_d : DifferentiableAt ℝ
        (fun s ↦ dotProduct (w s (Φ.toFun s (Φ.invFun t x)))
          (nField s (Φ.toFun s (Φ.invFun t x)))) t := by
      have hfn : (fun s ↦ dotProduct (w s (Φ.toFun s (Φ.invFun t x)))
          (nField s (Φ.toFun s (Φ.invFun t x)))) =
          fun s ↦ ∑ i : Fin 3, w s (Φ.toFun s (Φ.invFun t x)) i *
            nField s (Φ.toFun s (Φ.invFun t x)) i := rfl
      rw [hfn]
      exact DifferentiableAt.fun_sum fun i _ ↦ (hw_diff x hx i).mul (hn_diff x hx i)
    rw [scalarMaterialDeriv_mul Φ (hxi_diff x hx) hwn_d, Φ.right_inv t hx,
      scalarMaterialDeriv_dotProduct Φ hx (hw_diff x hx) (hn_diff x hx)]
    ring
  rw [hpart1, hpart2]
  ring

private lemma frobenius_covGrad_deformation_sum {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (V w v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ⟪covVecSurfaceGrad n w x * (surfaceDeformationTensor n V x)ᵀ, covVecSurfaceGrad n v x⟫_ℝ +
      ⟪covVecSurfaceGrad n w x, covVecSurfaceGrad n v x * (surfaceDeformationTensor n V x)ᵀ⟫_ℝ =
      (2 : ℝ) * ⟪covVecSurfaceGrad n w x * surfaceRateOfStrain n V x,
        covVecSurfaceGrad n v x⟫_ℝ := by
  let P := tangentProj n
  let Q := normalProj n
  let L := dirVecSurfaceGrad n V x
  let Cw := covVecSurfaceGrad n w x
  let Cv := covVecSurfaceGrad n v x
  let M := (surfaceDeformationTensor n V x)ᵀ
  have hCw_P : Cw * P = Cw := (isInPlaneTensor_covVecSurfaceGrad hn w x).mul_tangentProj_eq_self
  have hCv_P : Cv * P = Cv := (isInPlaneTensor_covVecSurfaceGrad hn v x).mul_tangentProj_eq_self
  have hPCwT : P * Cwᵀ = Cwᵀ := by
    have h1 := congrArg Matrix.transpose hCw_P
    rwa [transpose_mul, transpose_tangentProj] at h1
  have hPM_sum : P * (Mᵀ + M) * P = (2 : ℝ) • surfaceRateOfStrain n V x := by
    have hM : M = L - Lᵀ * Q := by
      dsimp only [M, L, Q]
      rw [surfaceDeformationTensor_def, transpose_sub, transpose_transpose, transpose_mul,
        transpose_normalProj]
    have hMT : Mᵀ = Lᵀ - Q * L := by
      rw [hM, transpose_sub, transpose_mul, transpose_transpose, transpose_normalProj]
    have hPQ : P * Q = 0 := tangentProj_mul_normalProj hn
    have hQP : Q * P = 0 := normalProj_mul_tangentProj hn
    have hPQLP : P * (Q * L) * P = 0 := by
      rw [← Matrix.mul_assoc P Q L, hPQ, Matrix.zero_mul, Matrix.zero_mul]
    have hPLtQP : P * (Lᵀ * Q) * P = 0 := by
      rw [Matrix.mul_assoc P (Lᵀ * Q) P, Matrix.mul_assoc Lᵀ Q P, hQP, Matrix.mul_zero,
        Matrix.mul_zero]
    have hPLP : P * L * P = covVecSurfaceGrad n V x := by
      dsimp only [P, L]
      rw [covVecSurfaceGrad_def, dirVecSurfaceGrad_def, Matrix.mul_assoc (tangentProj n),
        Matrix.mul_assoc (ambientJacobian V x), tangentProj_mul_tangentProj hn]
    have hPLtP : P * Lᵀ * P = (covVecSurfaceGrad n V x)ᵀ := by
      have ht := congrArg Matrix.transpose hPLP
      rwa [transpose_mul, transpose_mul, transpose_tangentProj, ← Matrix.mul_assoc] at ht
    have h2 : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := by norm_num
    rw [hMT, hM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.sub_mul, hPQLP, hPLtQP, sub_zero, sub_zero, hPLtP, hPLP,
      add_comm, surfaceRateOfStrain_def, smul_smul, h2, one_smul]
  have hlhs : ⟪Cw * M, Cv⟫_ℝ + ⟪Cw, Cv * M⟫_ℝ = (Cwᵀ * Cv * (P * (Mᵀ + M) * P)).trace := by
    rw [frobenius_inner_eq_trace_transpose_mul, frobenius_inner_eq_trace_transpose_mul,
      transpose_mul]
    have ht1 : (Mᵀ * Cwᵀ * Cv).trace = (Cwᵀ * Cv * Mᵀ).trace := by
      rw [Matrix.mul_assoc Mᵀ Cwᵀ Cv, Matrix.trace_mul_comm Mᵀ (Cwᵀ * Cv)]
    have ht2 : (Cwᵀ * (Cv * M)).trace = (Cwᵀ * Cv * M).trace := by
      rw [Matrix.mul_assoc Cwᵀ Cv M]
    rw [ht1, ht2, ← Matrix.trace_add, ← Matrix.mul_add]
    conv_lhs => rw [← hPCwT, ← hCv_P]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm P]
    simp only [Matrix.mul_assoc]
  have hrhs : (2 : ℝ) * ⟪Cw * surfaceRateOfStrain n V x, Cv⟫_ℝ =
      (Cwᵀ * Cv * ((2 : ℝ) • surfaceRateOfStrain n V x)).trace := by
    rw [frobenius_inner_eq_trace_transpose_mul, transpose_mul, transpose_surfaceRateOfStrain,
      mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_assoc (surfaceRateOfStrain n V x) Cwᵀ Cv,
      Matrix.trace_mul_comm (surfaceRateOfStrain n V x) (Cwᵀ * Cv)]
  rw [hlhs, hPM_sum, hrhs]

private lemma hasDerivAt_covVecSurfaceGrad_trajectory (Φ : EvolvingSurfaceFlow)
    {nField w : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {w_dot : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {t : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ Φ.surface t)
    (hn_diff : ∀ i, DifferentiableAt ℝ (fun s ↦ nField s (Φ.toFun s (Φ.invFun t x)) i) t)
    (hn_mat : vecMaterialDeriv Φ nField t x =
      -(dirVecSurfaceGrad (nField t x) (Φ.vel t) x)ᵀ *ᵥ nField t x)
    (hGw_diff : ∀ i j, DifferentiableAt ℝ
      (fun s ↦ dirVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
        (Φ.toFun s (Φ.invFun t x)) i j) t)
    (hGw_comm : tensorMaterialDeriv Φ (fun s y ↦ dirVecSurfaceGrad (nField s y) (w s) y) t x =
      dirVecSurfaceGrad (nField t x) w_dot x -
        dirVecSurfaceGrad (nField t x) (w t) x *
          (surfaceDeformationTensor (nField t x) (Φ.vel t) x)ᵀ) :
    let n := nField t x
    HasDerivAt
      (fun s ↦ covVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
        (Φ.toFun s (Φ.invFun t x)))
      (covVecSurfaceGrad n w_dot x +
        (projectorMaterialDerivMatrix n (Φ.vel t) x * dirVecSurfaceGrad n (w t) x -
          covVecSurfaceGrad n (w t) x * (surfaceDeformationTensor n (Φ.vel t) x)ᵀ)) t := by
  intro n
  have hright : Φ.toFun t (Φ.invFun t x) = x := Φ.right_inv t hx
  have hP_mat := tensorMaterialDeriv_tangentProj_of_vecMaterialDeriv_normal Φ hx hn_diff hn_mat
  have hP_hd : HasDerivAt
      (fun s ↦ tangentProj (nField s (Φ.toFun s (Φ.invFun t x))))
      (projectorMaterialDerivMatrix n (Φ.vel t) x) t := by
    rw [← hP_mat]
    refine hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦ ?_
    have hfn : (fun s ↦ tangentProj (nField s (Φ.toFun s (Φ.invFun t x))) i j) =
        fun s ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
          nField s (Φ.toFun s (Φ.invFun t x)) i * nField s (Φ.toFun s (Φ.invFun t x)) j :=
      funext fun s ↦ tangentProj_apply _ i j
    have hd : DifferentiableAt ℝ
        (fun s ↦ tangentProj (nField s (Φ.toFun s (Φ.invFun t x))) i j) t := by
      rw [hfn]; exact (differentiableAt_const _).sub ((hn_diff i).mul (hn_diff j))
    simpa [tensorMaterialDeriv_apply, scalarMaterialDeriv_def] using hd.hasDerivAt
  have hGw_hd : HasDerivAt
      (fun s ↦ dirVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
        (Φ.toFun s (Φ.invFun t x)))
      (dirVecSurfaceGrad n w_dot x -
        dirVecSurfaceGrad n (w t) x * (surfaceDeformationTensor n (Φ.vel t) x)ᵀ) t := by
    rw [← hGw_comm]
    exact hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦ by
      simpa [tensorMaterialDeriv_apply, scalarMaterialDeriv_def] using (hGw_diff i j).hasDerivAt
  refine hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦ ?_
  have hP_ij := hasDerivAt_matrix_iff_entrywise.mp hP_hd
  have hG_ij := hasDerivAt_matrix_iff_entrywise.mp hGw_hd
  have hfn : (fun s ↦ covVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
      (Φ.toFun s (Φ.invFun t x)) i j) =
      fun s ↦ ∑ k : Fin 3, tangentProj (nField s (Φ.toFun s (Φ.invFun t x))) i k *
        dirVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
          (Φ.toFun s (Φ.invFun t x)) k j := by
    funext s; simp [covVecSurfaceGrad_def, Matrix.mul_apply]
  rw [hfn]
  have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (hP_ij i k).mul (hG_ij k j)
  refine (hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])).congr_deriv ?_
  dsimp only [n]
  simp only [hright, covVecSurfaceGrad_def, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_three]
  ring

/-- **Measure-parametric covariant-gradient bilinear transport identity**: differentiates
`s ↦ ∫ x in Φ.surface s, ⟪∇_Γ^{cov}(w s), ∇_Γ^{cov}(v s)⟫_ℝ ∂(μ s)`. -/
theorem hasDerivAt_measureCovGradInner (Φ : EvolvingSurfaceFlow)
    (μ : ℝ → Measure (Fin 3 → ℝ)) (nField : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {w v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {w_dot v_dot : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t : ℝ}
    (hMeas : MeasurableSet (Φ.surface t))
    (hn_unit : ∀ x ∈ Φ.surface t, IsUnitNormal (nField t x))
    (hReynolds : HasDerivAt
      (fun s ↦ ∫ x in Φ.surface s,
        ⟪covVecSurfaceGrad (nField s x) (w s) x, covVecSurfaceGrad (nField s x) (v s) x⟫_ℝ ∂(μ s))
      (∫ x in Φ.surface t,
        (scalarMaterialDeriv Φ
          (fun s y ↦ ⟪covVecSurfaceGrad (nField s y) (w s) y,
            covVecSurfaceGrad (nField s y) (v s) y⟫_ℝ) t x +
          vecSurfaceDiv (nField t x) (Φ.vel t) x *
            ⟪covVecSurfaceGrad (nField t x) (w t) x,
              covVecSurfaceGrad (nField t x) (v t) x⟫_ℝ) ∂(μ t)) t)
    (hn_diff : ∀ x ∈ Φ.surface t, ∀ i,
      DifferentiableAt ℝ (fun s ↦ nField s (Φ.toFun s (Φ.invFun t x)) i) t)
    (hn_mat : ∀ x ∈ Φ.surface t, vecMaterialDeriv Φ nField t x =
      -(dirVecSurfaceGrad (nField t x) (Φ.vel t) x)ᵀ *ᵥ nField t x)
    (hGw_diff : ∀ x ∈ Φ.surface t, ∀ i j, DifferentiableAt ℝ
      (fun s ↦ dirVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
        (Φ.toFun s (Φ.invFun t x)) i j) t)
    (hGv_diff : ∀ x ∈ Φ.surface t, ∀ i j, DifferentiableAt ℝ
      (fun s ↦ dirVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (v s)
        (Φ.toFun s (Φ.invFun t x)) i j) t)
    (hGw_comm : ∀ x ∈ Φ.surface t,
      tensorMaterialDeriv Φ (fun s y ↦ dirVecSurfaceGrad (nField s y) (w s) y) t x =
        dirVecSurfaceGrad (nField t x) w_dot x -
          dirVecSurfaceGrad (nField t x) (w t) x *
            (surfaceDeformationTensor (nField t x) (Φ.vel t) x)ᵀ)
    (hGv_comm : ∀ x ∈ Φ.surface t,
      tensorMaterialDeriv Φ (fun s y ↦ dirVecSurfaceGrad (nField s y) (v s) y) t x =
        dirVecSurfaceGrad (nField t x) v_dot x -
          dirVecSurfaceGrad (nField t x) (v t) x *
            (surfaceDeformationTensor (nField t x) (Φ.vel t) x)ᵀ)
    (hint1 : IntegrableOn
      (fun x ↦ ⟪covVecSurfaceGrad (nField t x) w_dot x, covVecSurfaceGrad (nField t x) (v t) x⟫_ℝ)
      (Φ.surface t) (μ t))
    (hint2 : IntegrableOn
      (fun x ↦ ⟪covVecSurfaceGrad (nField t x) (w t) x, covVecSurfaceGrad (nField t x) v_dot x⟫_ℝ)
      (Φ.surface t) (μ t))
    (hint3 : IntegrableOn
      (fun x ↦ covGradTransportDensity (nField t x) (Φ.vel t) (w t) (v t) x)
      (Φ.surface t) (μ t)) :
    HasDerivAt
      (fun s ↦ ∫ x in Φ.surface s,
        ⟪covVecSurfaceGrad (nField s x) (w s) x, covVecSurfaceGrad (nField s x) (v s) x⟫_ℝ ∂(μ s))
      ((∫ x in Φ.surface t,
          ⟪covVecSurfaceGrad (nField t x) w_dot x,
            covVecSurfaceGrad (nField t x) (v t) x⟫_ℝ ∂(μ t)) +
        (∫ x in Φ.surface t,
          ⟪covVecSurfaceGrad (nField t x) (w t) x,
            covVecSurfaceGrad (nField t x) v_dot x⟫_ℝ ∂(μ t)) +
        ∫ x in Φ.surface t,
          covGradTransportDensity (nField t x) (Φ.vel t) (w t) (v t) x ∂(μ t)) t := by
  refine hReynolds.congr_deriv ?_
  rw [← setIntegral_add3 hint1 hint2 hint3]
  refine setIntegral_congr_fun hMeas fun x hx ↦ ?_
  have hright : Φ.toFun t (Φ.invFun t x) = x := Φ.right_inv t hx
  have hCw := hasDerivAt_matrix_iff_entrywise.mp (hasDerivAt_covVecSurfaceGrad_trajectory Φ hx
    (hn_diff x hx) (hn_mat x hx) (hGw_diff x hx) (hGw_comm x hx))
  have hCv := hasDerivAt_matrix_iff_entrywise.mp (hasDerivAt_covVecSurfaceGrad_trajectory Φ hx
    (hn_diff x hx) (hn_mat x hx) (hGv_diff x hx) (hGv_comm x hx))
  have hfrob_hd : HasDerivAt
      (fun s ↦ ⟪covVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
          (Φ.toFun s (Φ.invFun t x)),
        covVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (v s)
          (Φ.toFun s (Φ.invFun t x))⟫_ℝ)
      (⟪covVecSurfaceGrad (nField t x) w_dot x +
          (projectorMaterialDerivMatrix (nField t x) (Φ.vel t) x *
            dirVecSurfaceGrad (nField t x) (w t) x -
            covVecSurfaceGrad (nField t x) (w t) x *
              (surfaceDeformationTensor (nField t x) (Φ.vel t) x)ᵀ),
        covVecSurfaceGrad (nField t x) (v t) x⟫_ℝ +
       ⟪covVecSurfaceGrad (nField t x) (w t) x,
        covVecSurfaceGrad (nField t x) v_dot x +
          (projectorMaterialDerivMatrix (nField t x) (Φ.vel t) x *
            dirVecSurfaceGrad (nField t x) (v t) x -
            covVecSurfaceGrad (nField t x) (v t) x *
              (surfaceDeformationTensor (nField t x) (Φ.vel t) x)ᵀ)⟫_ℝ) t := by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul]
    have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hCw i j).mul (hCv i j)
    refine (hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])).congr_deriv ?_
    simp [hright, Finset.sum_add_distrib]
  rw [scalarMaterialDeriv_def, hfrob_hd.deriv, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, covGradTransportDensity_def]
  linarith [frobenius_covGrad_deformation_sum (hn_unit x hx) (Φ.vel t) (w t) (v t) x]

/-- **Measure-parametric Boussinesq–Scriven rate-of-strain bilinear transport identity**:
differentiates `s ↦ ∫ x in Φ.surface s, ⟪E_Γ(w s), E_Γ(v s)⟫_ℝ ∂(μ s)` into
`a_S(w_dot, v) + a_S(w, v_dot) + bfd(V; w, v)`. -/
theorem hasDerivAt_measureStrainInner (Φ : EvolvingSurfaceFlow)
    (μ : ℝ → Measure (Fin 3 → ℝ)) (nField : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {w v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {w_dot v_dot : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t : ℝ}
    (hMeas : MeasurableSet (Φ.surface t))
    (hReynolds : HasDerivAt
      (fun s ↦ ∫ x in Φ.surface s,
        ⟪surfaceRateOfStrain (nField s x) (w s) x,
          surfaceRateOfStrain (nField s x) (v s) x⟫_ℝ ∂(μ s))
      (∫ x in Φ.surface t,
        (scalarMaterialDeriv Φ
          (fun s y ↦ ⟪surfaceRateOfStrain (nField s y) (w s) y,
            surfaceRateOfStrain (nField s y) (v s) y⟫_ℝ) t x +
          vecSurfaceDiv (nField t x) (Φ.vel t) x *
            ⟪surfaceRateOfStrain (nField t x) (w t) x,
              surfaceRateOfStrain (nField t x) (v t) x⟫_ℝ) ∂(μ t)) t)
    (hn_diff : ∀ x ∈ Φ.surface t, ∀ i,
      DifferentiableAt ℝ (fun s ↦ nField s (Φ.toFun s (Φ.invFun t x)) i) t)
    (hn_mat : ∀ x ∈ Φ.surface t, vecMaterialDeriv Φ nField t x =
      -(dirVecSurfaceGrad (nField t x) (Φ.vel t) x)ᵀ *ᵥ nField t x)
    (hGw_diff : ∀ x ∈ Φ.surface t, ∀ i j, DifferentiableAt ℝ
      (fun s ↦ dirVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
        (Φ.toFun s (Φ.invFun t x)) i j) t)
    (hGv_diff : ∀ x ∈ Φ.surface t, ∀ i j, DifferentiableAt ℝ
      (fun s ↦ dirVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (v s)
        (Φ.toFun s (Φ.invFun t x)) i j) t)
    (hGw_comm : ∀ x ∈ Φ.surface t,
      tensorMaterialDeriv Φ (fun s y ↦ dirVecSurfaceGrad (nField s y) (w s) y) t x =
        dirVecSurfaceGrad (nField t x) w_dot x -
          dirVecSurfaceGrad (nField t x) (w t) x *
            (surfaceDeformationTensor (nField t x) (Φ.vel t) x)ᵀ)
    (hGv_comm : ∀ x ∈ Φ.surface t,
      tensorMaterialDeriv Φ (fun s y ↦ dirVecSurfaceGrad (nField s y) (v s) y) t x =
        dirVecSurfaceGrad (nField t x) v_dot x -
          dirVecSurfaceGrad (nField t x) (v t) x *
            (surfaceDeformationTensor (nField t x) (Φ.vel t) x)ᵀ)
    (hint1 : IntegrableOn
      (fun x ↦ ⟪surfaceRateOfStrain (nField t x) w_dot x,
        surfaceRateOfStrain (nField t x) (v t) x⟫_ℝ)
      (Φ.surface t) (μ t))
    (hint2 : IntegrableOn
      (fun x ↦ ⟪surfaceRateOfStrain (nField t x) (w t) x,
        surfaceRateOfStrain (nField t x) v_dot x⟫_ℝ)
      (Φ.surface t) (μ t))
    (hint3 : IntegrableOn
      (fun x ↦ strainTransportDensity (nField t x) (Φ.vel t) (w t) (v t) x)
      (Φ.surface t) (μ t)) :
    HasDerivAt
      (fun s ↦ ∫ x in Φ.surface s,
        ⟪surfaceRateOfStrain (nField s x) (w s) x,
          surfaceRateOfStrain (nField s x) (v s) x⟫_ℝ ∂(μ s))
      ((∫ x in Φ.surface t,
          ⟪surfaceRateOfStrain (nField t x) w_dot x,
            surfaceRateOfStrain (nField t x) (v t) x⟫_ℝ ∂(μ t)) +
        (∫ x in Φ.surface t,
          ⟪surfaceRateOfStrain (nField t x) (w t) x,
            surfaceRateOfStrain (nField t x) v_dot x⟫_ℝ ∂(μ t)) +
        ∫ x in Φ.surface t,
          strainTransportDensity (nField t x) (Φ.vel t) (w t) (v t) x ∂(μ t)) t := by
  refine hReynolds.congr_deriv ?_
  rw [← setIntegral_add3 hint1 hint2 hint3]
  refine setIntegral_congr_fun hMeas fun x hx ↦ ?_
  have hright : Φ.toFun t (Φ.invFun t x) = x := Φ.right_inv t hx
  have hCw := hasDerivAt_matrix_iff_entrywise.mp (hasDerivAt_covVecSurfaceGrad_trajectory Φ hx
    (hn_diff x hx) (hn_mat x hx) (hGw_diff x hx) (hGw_comm x hx))
  have hCv := hasDerivAt_matrix_iff_entrywise.mp (hasDerivAt_covVecSurfaceGrad_trajectory Φ hx
    (hn_diff x hx) (hn_mat x hx) (hGv_diff x hx) (hGv_comm x hx))
  let n := nField t x
  let Rw := (2 : ℝ)⁻¹ • (projectorMaterialDerivMatrix n (Φ.vel t) x *
      dirVecSurfaceGrad n (w t) x -
    tangentProj n * dirVecSurfaceGrad n (w t) x *
      (surfaceDeformationTensor n (Φ.vel t) x)ᵀ +
    (projectorMaterialDerivMatrix n (Φ.vel t) x * dirVecSurfaceGrad n (w t) x -
      tangentProj n * dirVecSurfaceGrad n (w t) x *
        (surfaceDeformationTensor n (Φ.vel t) x)ᵀ)ᵀ)
  let Rv := (2 : ℝ)⁻¹ • (projectorMaterialDerivMatrix n (Φ.vel t) x *
      dirVecSurfaceGrad n (v t) x -
    tangentProj n * dirVecSurfaceGrad n (v t) x *
      (surfaceDeformationTensor n (Φ.vel t) x)ᵀ +
    (projectorMaterialDerivMatrix n (Φ.vel t) x * dirVecSurfaceGrad n (v t) x -
      tangentProj n * dirVecSurfaceGrad n (v t) x *
        (surfaceDeformationTensor n (Φ.vel t) x)ᵀ)ᵀ)
  have hEw : ∀ i j, HasDerivAt
      (fun s ↦ surfaceRateOfStrain (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
        (Φ.toFun s (Φ.invFun t x)) i j)
      ((surfaceRateOfStrain n w_dot x + Rw) i j) t := by
    intro i j
    have hfn : (fun s ↦ surfaceRateOfStrain (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
        (Φ.toFun s (Φ.invFun t x)) i j) =
        fun s ↦ (2 : ℝ)⁻¹ * (covVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
          (Φ.toFun s (Φ.invFun t x)) i j +
          covVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
            (Φ.toFun s (Φ.invFun t x)) j i) := by
      funext s; simp
    rw [hfn]
    refine (((hCw i j).add (hCw j i)).const_mul (2 : ℝ)⁻¹).congr_deriv ?_
    dsimp only [Rw, n]
    rw [← covVecSurfaceGrad_def (nField t x) (w t) x]
    simp only [surfaceRateOfStrain_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  have hEv : ∀ i j, HasDerivAt
      (fun s ↦ surfaceRateOfStrain (nField s (Φ.toFun s (Φ.invFun t x))) (v s)
        (Φ.toFun s (Φ.invFun t x)) i j)
      ((surfaceRateOfStrain n v_dot x + Rv) i j) t := by
    intro i j
    have hfn : (fun s ↦ surfaceRateOfStrain (nField s (Φ.toFun s (Φ.invFun t x))) (v s)
        (Φ.toFun s (Φ.invFun t x)) i j) =
        fun s ↦ (2 : ℝ)⁻¹ * (covVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (v s)
          (Φ.toFun s (Φ.invFun t x)) i j +
          covVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (v s)
            (Φ.toFun s (Φ.invFun t x)) j i) := by
      funext s; simp
    rw [hfn]
    refine (((hCv i j).add (hCv j i)).const_mul (2 : ℝ)⁻¹).congr_deriv ?_
    dsimp only [Rv, n]
    rw [← covVecSurfaceGrad_def (nField t x) (v t) x]
    simp only [surfaceRateOfStrain_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  have hfrob_hd : HasDerivAt
      (fun s ↦ ⟪surfaceRateOfStrain (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
          (Φ.toFun s (Φ.invFun t x)),
        surfaceRateOfStrain (nField s (Φ.toFun s (Φ.invFun t x))) (v s)
          (Φ.toFun s (Φ.invFun t x))⟫_ℝ)
      (⟪surfaceRateOfStrain n w_dot x + Rw, surfaceRateOfStrain n (v t) x⟫_ℝ +
        ⟪surfaceRateOfStrain n (w t) x, surfaceRateOfStrain n v_dot x + Rv⟫_ℝ) t := by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul]
    have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hEw i j).mul (hEv i j)
    refine (hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])).congr_deriv ?_
    dsimp only [n]
    simp [hright, Finset.sum_add_distrib]
  rw [scalarMaterialDeriv_def, hfrob_hd.deriv, inner_add_left, inner_add_right,
    strainTransportDensity_def]
  dsimp only [Rw, Rv, n]
  ring

end MeasureBilinearTransport

end FiniteElement.SurfaceLift

end
