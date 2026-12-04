module

public import PaperLib.Geometry.RobertsonWalker.Ricci
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Hessian and Torse-Forming Identities on Generalized Robertson–Walker Spacetimes

This module complements `PaperLib.Geometry.RobertsonWalker.Spacetime` and
`PaperLib.Geometry.RobertsonWalker.Ricci` with reusable formulas for the canonical generalized
Robertson–Walker (`GRW`) Lorentzian warped-product metric `grwWarpedMetric U f hf hf_pos gF` on
`U × F`:

- `grwWarpedMetric_grwUnitTimeField_apply`: metric pairing with the unit timelike field
  `grwUnitTimeField U F` ($\partial_t$).
- `leviCivitaConnection_grwUnitTimeField_torseForming`: index-free torse-forming identity
  $\nabla_u \partial_t = (f'/f)\,(u + \bar{g}(u, \partial_t)\,\partial_t)$.
- `ricciTensor_grwUnitTimeField_apply`: Ricci-eigenvector identity
  $\overline{\mathrm{Ric}}(u, \partial_t) = (\dim F)(f''/f)\,\bar{g}(u, \partial_t)$.
- `timeDeriv_div_add_sq`: Riccati identity $(f'/f)' + (f'/f)^2 = f''/f$ for `timeDeriv`.
- `hessian_grwWarpedMetric_time_time`, `hessian_grwWarpedMetric_time_vertical`,
  `hessian_grwWarpedMetric_vertical_vertical`, and `hessian_grwWarpedMetric_const_one_snd`:
  time-time, time-vertical, vertical-vertical, and unwarped-product Hessian decompositions of a
  smooth scalar field $\varphi : U \times F \to \mathbb{R}$.
- Concrete evaluation witnesses on 4-dimensional flat de Sitter spacetime `flatDeSitterMetric 3 1`.
-/

namespace RobertsonWalker

open Bundle CovariantDerivative FiberBundle Filter Manifold TopologicalSpace Topology
open TauCeti TauCeti.Manifold
open scoped Manifold ContDiff

public section

section BasicIdentities

variable
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

/-- Metric pairing of any tangent vector with the canonical unit timelike field `grwUnitTimeField`:
$\bar{g}_p(u, \partial_t) = -u_1$. -/
theorem grwWarpedMetric_grwUnitTimeField_apply (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    grwWarpedMetric U f hf hf_pos gF p u (grwUnitTimeField (JF := JF) U F p) =
      -NormedSpace.fromTangentSpace p.1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) := by
  rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
    fromTangentSpace_openRealUnitField]
  simp

/-- **Index-free torse-forming identity for `grwUnitTimeField`**:
$\nabla_u \partial_t = (f'(t) / f(t))\,(u + \bar{g}(u, \partial_t)\,\partial_t)$. -/
theorem leviCivitaConnection_grwUnitTimeField_torseForming [FiniteDimensional ℝ EF] (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (grwUnitTimeField (JF := JF) U F) p u =
      (timeDeriv U f p.1 / f p.1) •
        (u + grwWarpedMetric U f hf hf_pos gF p u (grwUnitTimeField (JF := JF) U F p) •
          grwUnitTimeField (JF := JF) U F p) := by
  apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).injective
  rw [leviCivitaConnection_grwUnitTimeField, map_smul, map_add, map_smul,
    tangentSpaceProdEquiv_grwUnitTimeField, grwWarpedMetric_grwUnitTimeField_apply]
  apply Prod.ext
  · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_neg, neg_smul]
    have hu1 := eq_smul_openRealUnitField U p.1 (tangentSpaceProdEquiv p u).1
    have hsum : (tangentSpaceProdEquiv p u).1 +
        -(NormedSpace.fromTangentSpace p.1.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) •
          openRealUnitField U p.1) = 0 := by
      nth_rw 1 [hu1]
      exact add_neg_cancel _
    rw [hsum, smul_zero]
  · simp only [Prod.smul_snd, Prod.snd_add, smul_zero, add_zero]

/-- **Ricci-eigenvector identity for `grwUnitTimeField`**:
$\overline{\mathrm{Ric}}_p(u, \partial_t) = (\dim F)(f''(t) / f(t))\,\bar{g}_p(u, \partial_t)$. -/
theorem ricciTensor_grwUnitTimeField_apply [FiniteDimensional ℝ EF] [T2Space F] (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p u
        (grwUnitTimeField (JF := JF) U F p) =
      (Module.finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) *
        grwWarpedMetric U f hf hf_pos gF p u (grwUnitTimeField (JF := JF) U F p) := by
  rw [ricciTensor_grwWarpedMetric, tangentSpaceProdEquiv_grwUnitTimeField,
    fromTangentSpace_openRealUnitField, grwWarpedMetric_grwUnitTimeField_apply]
  simp only [map_zero, mul_zero, add_zero, mul_one]
  ring

/-- **Riccati identity for the warping Hubble function**:
$(f' / f)' + (f' / f)^2 = f'' / f$ along `timeDeriv U`. -/
theorem timeDeriv_div_add_sq {U : Opens ℝ} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf₀ : ∀ t : U, f t ≠ 0) (t : U) :
    timeDeriv U (fun s : U ↦ timeDeriv U f s / f s) t + (timeDeriv U f t / f t) ^ 2 =
      timeDeriv U (timeDeriv U f) t / f t := by
  have hf' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (timeDeriv U f) := contMDiff_timeDeriv hf
  have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (timeDeriv U f) t :=
    (hf' t).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ) f t := (hf t).mdifferentiableAt (by simp)
  have hinv : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun s : U ↦ (f s)⁻¹) t := hmd2.inv (hf₀ t)
  have hfun : (fun s : U ↦ timeDeriv U f s / f s) = (timeDeriv U f) * (fun s : U ↦ (f s)⁻¹) :=
    funext fun s ↦ div_eq_mul_inv (timeDeriv U f s) (f s)
  rw [timeDeriv_def, hfun]
  have hmul := congr($(mvfderiv_mul hmd1 hinv) (openRealUnitField U t))
  have hprod : f * (fun s : U ↦ (f s)⁻¹) = fun _ : U ↦ (1 : ℝ) :=
    funext fun s ↦ mul_inv_cancel₀ (hf₀ s)
  have hprod_d := congr($(mvfderiv_mul hmd2 hinv) (openRealUnitField U t))
  rw [hprod, mvfderiv_const, _root_.zero_apply] at hprod_d
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at hmul hprod_d
  have hinv_d : mvfderiv 𝓘(ℝ, ℝ) (fun s : U ↦ (f s)⁻¹) t (openRealUnitField U t) =
      -(timeDeriv U f t) / (f t) ^ 2 := by
    rw [timeDeriv_def, eq_div_iff (pow_ne_zero 2 (hf₀ t))]
    have hmul_inv : f t * (f t)⁻¹ = 1 := mul_inv_cancel₀ (hf₀ t)
    linear_combination -f t * hprod_d - mvfderiv 𝓘(ℝ, ℝ) f t (openRealUnitField U t) * hmul_inv
  rw [hmul, hinv_d, ← timeDeriv_def]
  field_simp [hf₀ t]
  ring

end BasicIdentities

section Hessian

variable
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]

private theorem mvfderiv_apply_grwUnitTimeField {U : Opens ℝ} {φ : U × F → ℝ} {p : U × F}
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) φ p) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) φ p (grwUnitTimeField (JF := JF) U F p) =
      timeDeriv U (fun t : U ↦ φ (t, p.2)) p.1 := by
  have hmk : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod JF) (fun t : U ↦ (t, p.2)) p.1 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hmf : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod JF) (fun t : U ↦ (t, p.2)) p.1
      (openRealUnitField U p.1) = grwUnitTimeField (JF := JF) U F p := by
    have h := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.1).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := JF) p.2 p.1)
    change mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod JF) (fun y : U ↦ (id y, p.2)) p.1
      (openRealUnitField U p.1) = _
    rw [h.mfderiv]
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).injective
    rw [tangentSpaceProdEquiv_grwUnitTimeField, tangentSpaceProdEquiv_apply]
    rfl
  rw [timeDeriv_def]
  change mvfderiv (𝓘(ℝ, ℝ).prod JF) φ p (grwUnitTimeField (JF := JF) U F p) =
    mvfderiv 𝓘(ℝ, ℝ) (φ ∘ fun t : U ↦ (t, p.2)) p.1 (openRealUnitField U p.1)
  rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp p.1 hφ hmk, ContinuousLinearMap.comp_apply, hmf]

private theorem mvfderiv_apply_vertical {U : Opens ℝ} {φ : U × F → ℝ} {p : U × F}
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) φ p) (u : TangentSpace JF p.2) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) φ p
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, u)) =
      mvfderiv JF (fun y : F ↦ φ (p.1, y)) p.2 u := by
  rcases p with ⟨t, x⟩
  rw [tangentSpaceProdEquiv_symm_apply]
  exact (DFunLike.congr_fun (TauCeti.mvfderiv_curry_right t x hφ) u).symm

variable [IsManifold JF ∞ F] [FiniteDimensional ℝ EF]

/-- **Time-time Hessian on `grwWarpedMetric`**:
$\mathrm{Hess}_{\bar{g}}\,\varphi(\partial_t, \partial_t) = \partial_t^2 \varphi$. -/
theorem hessian_grwWarpedMetric_time_time (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {φ : U × F → ℝ} (hφ : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ φ) (p : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).hessian φ p
        (grwUnitTimeField (JF := JF) U F p) (grwUnitTimeField (JF := JF) U F p) =
      timeDeriv U (timeDeriv U (fun t : U ↦ φ (t, p.2))) p.1 := by
  let g := grwWarpedMetric U f hf hf_pos gF
  let ρ : Π r : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) r := grwUnitTimeField (JF := JF) U F
  have hself : g.leviCivitaConnection ρ p (ρ p) = 0 := by
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).injective
    rw [leviCivitaConnection_grwUnitTimeField, tangentSpaceProdEquiv_grwUnitTimeField, map_zero]
    simp
  rw [g.hessian_apply_eq_mvfderiv_sub hφ ρ
    ((contMDiff_grwUnitTimeField (JF := JF) U).mdifferentiable (by simp) p),
    hself, map_zero, sub_zero]
  have hdφ : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞
      (fun r ↦ mvfderiv (𝓘(ℝ, ℝ).prod JF) φ r (ρ r)) :=
    (hφ.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp
      (contMDiff_grwUnitTimeField (JF := JF) U)
  rw [mvfderiv_apply_grwUnitTimeField (hdφ.mdifferentiable (by simp) p)]
  congr 1
  funext t
  exact mvfderiv_apply_grwUnitTimeField (hφ.mdifferentiable (by simp) (t, p.2))

/-- **Time-vertical Hessian on `grwWarpedMetric`**:
$\mathrm{Hess}_{\bar{g}}\,\varphi(\partial_t, (0, u)) =
\partial_t(u\varphi) - (f'/f)\,(u\varphi)$. -/
theorem hessian_grwWarpedMetric_time_vertical (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {φ : U × F → ℝ} (hφ : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ φ)
    (p : U × F) (u : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).hessian φ p (grwUnitTimeField (JF := JF) U F p)
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, u)) =
      timeDeriv U (fun t : U ↦ mvfderiv JF (fun y : F ↦ φ (t, y)) p.2 u) p.1 -
        (timeDeriv U f p.1 / f p.1) * mvfderiv JF (fun y : F ↦ φ (p.1, y)) p.2 u := by
  let g := grwWarpedMetric U f hf hf_pos gF
  let W : Π r : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) r :=
    prodVectorField (I := 𝓘(ℝ, ℝ)) (J := JF) 0 (extend EF u)
  have h0U : MDiffAt (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
  have hu : MDiffAt (T% (extend EF u : Π x : F, TangentSpace JF x)) p.2 :=
    mdifferentiableAt_extend JF EF u
  have hWp : W p = (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, u) := by
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]
    simp [extend_apply_self]
  have hW : MDiffAt (T% W) p := mdifferentiableAt_prodVectorField h0U hu
  have hcov : g.leviCivitaConnection W p (grwUnitTimeField (JF := JF) U F p) =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm
        (0, (timeDeriv U f p.1 / f p.1) • u) := by
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,
      leviCivitaConnection_grwWarpedMetric_prodVectorField U f hf hf_pos gF h0U hu,
      tangentSpaceProdEquiv_grwUnitTimeField, extend_apply_self]
    simp only [Pi.zero_apply, map_zero, zero_add,
      mvfderiv_openReal_eq_mul_timeDeriv, fromTangentSpace_openRealUnitField, one_mul,
      (negTimeMetric U).leviCivitaConnection.isCovariantDerivativeOnUniv.zero]
    ext
    · simp
    · simp
  have hdφW : MDifferentiableAt (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ)
      (fun r ↦ mvfderiv (𝓘(ℝ, ℝ).prod JF) φ r (W r)) p :=
    ((hφ.contMDiff_mvfderiv_apply (m := 1) (by simp)).mdifferentiableAt one_ne_zero).comp p hW
  rw [← hWp, g.hessian_apply_eq_mvfderiv_sub hφ (grwUnitTimeField (JF := JF) U F) hW, hcov,
    mvfderiv_apply_grwUnitTimeField hdφW, mvfderiv_apply_vertical (hφ.mdifferentiable (by simp) p),
    map_smul, smul_eq_mul]
  congr 1
  congr 1
  funext t
  have hWt : W (t, p.2) =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) (t, p.2)).symm (0, u) := by
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) (t, p.2)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]
    simp [extend_apply_self]
  rw [hWt]
  exact mvfderiv_apply_vertical (hφ.mdifferentiable (by simp) (t, p.2)) u

/-- **Vertical-vertical Hessian on `grwWarpedMetric`**:
$\mathrm{Hess}_{\bar{g}}\,\varphi((0, u), (0, v)) = \mathrm{Hess}_{g_F}\,\varphi_t(u, v) -
f(t) f'(t) (\partial_t \varphi)\, g_F(u, v)$. -/
theorem hessian_grwWarpedMetric_vertical_vertical (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {φ : U × F → ℝ} (hφ : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ φ)
    (p : U × F) (u v : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).hessian φ p
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, u))
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, v)) =
      gF.toNondegenerateMetric.hessian (fun y : F ↦ φ (p.1, y)) p.2 u v -
        f p.1 * timeDeriv U f p.1 * timeDeriv U (fun t : U ↦ φ (t, p.2)) p.1 *
          gF.inner p.2 u v := by
  let g := grwWarpedMetric U f hf hf_pos gF
  let V : Π r : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) r :=
    prodVectorField (I := 𝓘(ℝ, ℝ)) (J := JF) 0 (extend EF u)
  let W : Π r : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) r :=
    prodVectorField (I := 𝓘(ℝ, ℝ)) (J := JF) 0 (extend EF v)
  have h0U : MDiffAt (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
  have hv : MDiffAt (T% (extend EF v : Π x : F, TangentSpace JF x)) p.2 :=
    mdifferentiableAt_extend JF EF v
  have hVp : V p = (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, u) := by
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]
    simp [extend_apply_self]
  have hWp : W p = (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, v) := by
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]
    simp [extend_apply_self]
  have hW : MDiffAt (T% W) p := mdifferentiableAt_prodVectorField h0U hv
  have hφ_slice : ContMDiff JF 𝓘(ℝ) ∞ (fun y : F ↦ φ (p.1, y)) :=
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hdφW : MDifferentiableAt (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ)
      (fun r ↦ mvfderiv (𝓘(ℝ, ℝ).prod JF) φ r (W r)) p :=
    ((hφ.contMDiff_mvfderiv_apply (m := 1) (by simp)).mdifferentiableAt one_ne_zero).comp p hW
  have hcov : g.leviCivitaConnection W p (V p) =
      (f p.1 * timeDeriv U f p.1 * gF.inner p.2 u v) • grwUnitTimeField (JF := JF) U F p +
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm
          (0, gF.toNondegenerateMetric.leviCivitaConnection (extend EF v) p.2 u) := by
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).injective
    rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceProdEquiv_grwUnitTimeField,
      leviCivitaConnection_grwWarpedMetric_vertical U f hf hf_pos gF (extend EF u) hv]
    ext <;> simp [extend_apply_self]
  have hfiber := gF.toNondegenerateMetric.hessian_apply_eq_mvfderiv_sub hφ_slice (extend EF u) hv
  rw [extend_apply_self, extend_apply_self] at hfiber
  rw [← hVp, ← hWp, g.hessian_apply_eq_mvfderiv_sub hφ V hW, hVp,
    mvfderiv_apply_vertical hdφW u, ← hVp, hcov, map_add, map_smul, smul_eq_mul,
    mvfderiv_apply_grwUnitTimeField (hφ.mdifferentiable (by simp) p),
    mvfderiv_apply_vertical (hφ.mdifferentiable (by simp) p), hfiber]
  have hfun : (fun y : F ↦ mvfderiv (𝓘(ℝ, ℝ).prod JF) φ (p.1, y) (W (p.1, y))) =
      fun y : F ↦ mvfderiv JF (fun z : F ↦ φ (p.1, z)) y (extend EF v y) := by
    funext y
    have hWy : W (p.1, y) =
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) (p.1, y)).symm (0, extend EF v y) := by
      apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) (p.1, y)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]
      simp
    rw [hWy, mvfderiv_apply_vertical (hφ.mdifferentiable (by simp) (p.1, y))]
  rw [hfun]
  ring

/-- **Hessian of a fiber-only function on an unwarped product (`f ≡ 1`)**:
$\mathrm{Hess}_{\bar{g}}(\varphi_0 \circ \pi_2)_p(u, v) =
\mathrm{Hess}_{g_F}\,\varphi_0(p_2)(u_2, v_2)$. -/
theorem hessian_grwWarpedMetric_const_one_snd (U : Opens ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun _ : U ↦ (1 : ℝ)))
    (hf_pos : ∀ t : U, 0 < (fun _ : U ↦ (1 : ℝ)) t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {φ₀ : F → ℝ} (hφ₀ : ContMDiff JF 𝓘(ℝ) ∞ φ₀) (p : U × F)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U (fun _ : U ↦ (1 : ℝ)) hf hf_pos gF).hessian (fun r : U × F ↦ φ₀ r.2) p u v =
      gF.toNondegenerateMetric.hessian φ₀ p.2
        (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  let g := grwWarpedMetric U (fun _ : U ↦ (1 : ℝ)) hf hf_pos gF
  let φ : U × F → ℝ := fun r ↦ φ₀ r.2
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ φ := hφ₀.comp contMDiff_snd
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  let a : ℝ := NormedSpace.fromTangentSpace p.1.1 (tangentSpaceOpenEquiv p.1 (e u).1)
  let b : ℝ := NormedSpace.fromTangentSpace p.1.1 (tangentSpaceOpenEquiv p.1 (e v).1)
  have hu_split : u = a • grwUnitTimeField (JF := JF) U F p + e.symm (0, (e u).2) := by
    apply e.injective
    rw [map_add, map_smul, e.apply_symm_apply, tangentSpaceProdEquiv_grwUnitTimeField]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, add_zero, a]
      exact eq_smul_openRealUnitField U p.1 (e u).1
    · simp
  have hv_split : v = b • grwUnitTimeField (JF := JF) U F p + e.symm (0, (e v).2) := by
    apply e.injective
    rw [map_add, map_smul, e.apply_symm_apply, tangentSpaceProdEquiv_grwUnitTimeField]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, add_zero, b]
      exact eq_smul_openRealUnitField U p.1 (e v).1
    · simp
  have hd1 : timeDeriv U (fun _ : U ↦ (1 : ℝ)) p.1 = 0 := by
    rw [timeDeriv_def, mvfderiv_const, _root_.zero_apply]
  have hdφ_const (c : ℝ) : timeDeriv U (fun _ : U ↦ c) p.1 = 0 := by
    rw [timeDeriv_def, mvfderiv_const, _root_.zero_apply]
  have htt : g.hessian φ p (grwUnitTimeField (JF := JF) U F p)
      (grwUnitTimeField (JF := JF) U F p) = 0 := by
    rw [hessian_grwWarpedMetric_time_time U _ hf hf_pos gF hφ p]
    have h1 : timeDeriv U (fun _ : U ↦ φ₀ p.2) = fun _ ↦ 0 := funext fun t ↦ by
      rw [timeDeriv_def, mvfderiv_const, _root_.zero_apply]
    change timeDeriv U (timeDeriv U (fun _ : U ↦ φ₀ p.2)) p.1 = 0
    rw [h1, hdφ_const]
  have htv (w : TangentSpace JF p.2) :
      g.hessian φ p (grwUnitTimeField (JF := JF) U F p) (e.symm (0, w)) = 0 := by
    rw [hessian_grwWarpedMetric_time_vertical U _ hf hf_pos gF hφ p w, hd1]
    change timeDeriv U (fun _ : U ↦ mvfderiv JF φ₀ p.2 w) p.1 - (0 / 1) * _ = 0
    rw [hdφ_const]; ring
  have hvt (w : TangentSpace JF p.2) :
      g.hessian φ p (e.symm (0, w)) (grwUnitTimeField (JF := JF) U F p) = 0 := by
    rw [g.hessian_comm hφ p, htv w]
  have hvv : g.hessian φ p (e.symm (0, (e u).2)) (e.symm (0, (e v).2)) =
      gF.toNondegenerateMetric.hessian φ₀ p.2 (e u).2 (e v).2 := by
    rw [hessian_grwWarpedMetric_vertical_vertical U _ hf hf_pos gF hφ p (e u).2 (e v).2, hd1]
    change gF.toNondegenerateMetric.hessian φ₀ p.2 (e u).2 (e v).2 - _ = _
    ring
  change g.hessian φ p u v = _
  conv_lhs => rw [hu_split, hv_split]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    htt, htv, hvt, hvv, mul_zero, add_zero, zero_add]
  rfl

end Hessian

section DeSitterExamples

/-- Concrete witness on 4D flat de Sitter spacetime `flatDeSitterMetric 3 1`: the time-time
Hessian of `φ(t, x) = t²` equals `2`. -/
theorem hessian_flatDeSitterMetric_three_one_time_sq
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    (flatDeSitterMetric 3 1).hessian (fun r ↦ r.1.1 ^ 2) p
        (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)) p)
        (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)) p) = 2 := by
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞
      (fun r : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ r.1.1 ^ 2) := by
    have hval : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (Subtype.val : ↥(⊤ : Opens ℝ) → ℝ) :=
      contMDiff_subtype_val
    exact (hval.comp contMDiff_fst).pow 2
  rw [flatDeSitterMetric_def, hessian_grwWarpedMetric_time_time _ _ _ _ _ hφ p]
  have h1 : timeDeriv (⊤ : Opens ℝ) (fun t : ↥(⊤ : Opens ℝ) ↦ t.1 ^ 2) =
      fun t : ↥(⊤ : Opens ℝ) ↦ 2 * t.1 := funext fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t.1) t.1 := by
      simpa using (hasDerivAt_pow 2 t.1)
    change timeDeriv (⊤ : Opens ℝ) ((fun s : ℝ ↦ s ^ 2) ∘ Subtype.val) t = _
    rw [timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hd.differentiableAt, hd.deriv]
  rw [h1]
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 p.1.1 := by
    simpa using (hasDerivAt_id p.1.1).const_mul 2
  change timeDeriv (⊤ : Opens ℝ) ((fun s : ℝ ↦ 2 * s) ∘ Subtype.val) p.1 = 2
  rw [timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hd.differentiableAt, hd.deriv]

end DeSitterExamples

end

end RobertsonWalker
