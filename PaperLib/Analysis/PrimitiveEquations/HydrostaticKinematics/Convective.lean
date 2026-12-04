module

public import PaperLib.Analysis.PrimitiveEquations.HydrostaticKinematics.Defs

import PaperLib.Analysis.PrimitiveEquations.HydrostaticKinematics.Diagnostic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.FDeriv.Integral

/-!
# Hydrostatic Pressure–Buoyancy Work Duality and Convective Skew-Symmetry

This module establishes the global Haar-measure energetic identities of the three-dimensional
hydrostatic primitive equations on a cylindrical slab $\Omega_h \times [a, b]$ over a
finite-dimensional real inner product space $E_h$:

* orthogonality of horizontal surface-pressure gradients $\nabla_h p_s$ against rigid-lid velocity
  fields;
* exact work duality between horizontal hydrostatic pressure gradients and vertical buoyancy flux
  $\int_{\Omega_h} \int_{[a, b]} \rho\,W_a[v]$;
* skew-symmetry and self-advection vanishing of the total three-dimensional hydrostatic convective
  trilinear form $\mathcal{B}_{\mathrm{PE}} = \mathcal{B}_h + \mathcal{B}_z$;
* an explicit smooth baroclinic witness proving that neither $\mathcal{B}_h$ nor $\mathcal{B}_z$
  is skew-symmetric on its own.

## Main declarations

* `TauCeti.PDE.setIntegral_inner_gradient_surfacePressure_eq_zero`: surface-pressure gradient
  orthogonality against rigid-lid velocity fields.
* `TauCeti.PDE.setIntegral_inner_gradient_hydrostaticPressure_eq`: exact pressure–buoyancy work
  duality under rigid-lid boundary conditions.
* `TauCeti.PDE.hydrostaticConvectiveForm_add_swap_eq_zero`,
  `TauCeti.PDE.hydrostaticConvectiveForm_self_eq_zero`: three-dimensional hydrostatic convective
  skew-symmetry and self-advection vanishing.
* `TauCeti.PDE.exists_vertConvectiveForm_pos_and_horizConvectiveForm_neg`: smooth baroclinic
  witness with $\mathcal{B}_z(v, f, f) > 0$ and $\mathcal{B}_h(v, f, f) = -\mathcal{B}_z(v, f, f)
  < 0$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open InnerProductSpace _root_.MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Interval Topology

/-! ### Pressure–buoyancy work duality and hydrostatic convective skew-symmetry -/

private lemma integrableOn_slab_horiz {Eₕ : Type*} [NormedAddCommGroup Eₕ] [MeasurableSpace Eₕ]
    [OpensMeasurableSpace Eₕ] {μₕ : Measure Eₕ} [IsFiniteMeasureOnCompacts μₕ] [SFinite μₕ]
    {Ωₕ K : Set Eₕ} {a b : ℝ} (H : Eₕ → ℝ → ℝ)
    (hK : IsCompact K) (hKΩ : K ⊆ Ωₕ)
    (hH_cont : Continuous H.uncurry)
    (hH_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, H x z = 0) :
    IntegrableOn (fun z ↦ ∫ x in Ωₕ, H x z ∂μₕ) (Icc a b) := by
  have hint_prod : IntegrableOn H.uncurry (K ×ˢ Icc a b) (μₕ.prod volume) :=
    hH_cont.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
  have hint_K : IntegrableOn (fun z ↦ ∫ x in K, H x z ∂μₕ) (Icc a b) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
    exact hint_prod.integral_prod_right
  refine hint_K.congr_fun (fun z hz ↦ ?_) measurableSet_Icc
  change (∫ x in K, H x z ∂μₕ) = ∫ x in Ωₕ, H x z ∂μₕ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hxK ↦ hH_supp x hxK z hz),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hxΩ ↦ hH_supp x (fun hxK ↦ hxΩ (hKΩ hxK)) z hz)]

private lemma continuous_pointwiseDiv_uncurry {Eₕ : Type*} [NormedAddCommGroup Eₕ]
    [InnerProductSpace ℝ Eₕ] [FiniteDimensional ℝ Eₕ]
    {v : Eₕ → ℝ → Eₕ} (hv : ContDiff ℝ 1 v.uncurry) :
    Continuous fun p : Eₕ × ℝ ↦ pointwiseDiv (fun y ↦ v y p.2) p.1 := by
  simpa only [Function.comp_def, TauCeti.traceCLM_apply, pointwiseDiv_apply] using
    (TauCeti.traceCLM ℝ Eₕ).continuous.comp (continuous_fderiv_horiz hv)

section HaarSlabIdentities

variable {Eₕ F : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]
  [FiniteDimensional ℝ Eₕ] [MeasurableSpace Eₕ] [BorelSpace Eₕ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma integral_inner_gradient_add_mul_pointwiseDiv_eq_zero
    {μₕ : Measure Eₕ} [μₕ.IsAddHaarMeasure]
    {φ : Eₕ → ℝ} {u : Eₕ → Eₕ} {K : Set Eₕ}
    (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u)
    (hK : IsCompact K) (hsupp : (∀ x ∉ K, φ x = 0) ∨ (∀ x ∉ K, u x = 0)) :
    ∫ x, (⟪∇ φ x, u x⟫_ℝ + φ x * pointwiseDiv u x) ∂μₕ = 0 := by
  set b := stdOrthonormalBasis ℝ Eₕ
  have hvan : ∀ i, ∀ x ∉ K,
      fderiv ℝ φ x (b i) * ⟪b i, u x⟫_ℝ + φ x * ⟪b i, fderiv ℝ u x (b i)⟫_ℝ = 0 := by
    intro i x hxK
    have hmem : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hxK
    rcases hsupp with hφ0 | hu0
    · have hev : φ =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hmem fun y hy ↦ hφ0 y hy
      rw [hφ0 x hxK, hev.fderiv_eq, fderiv_zero]
      simp
    · have hev : u =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hmem fun y hy ↦ hu0 y hy
      rw [hu0 x hxK, hev.fderiv_eq, fderiv_zero]
      simp
  have hterm : ∀ i, ∫ x,
      (fderiv ℝ φ x (b i) * ⟪b i, u x⟫_ℝ + φ x * ⟪b i, fderiv ℝ u x (b i)⟫_ℝ) ∂μₕ = 0 := by
    intro i
    let G : Eₕ → Eₕ →L[ℝ] ℝ := fun x ↦
      φ x • ((innerSL ℝ (b i)).comp (fderiv ℝ u x)) + ⟪b i, u x⟫_ℝ • fderiv ℝ φ x
    have hg_cont : Continuous (φ * fun y ↦ ⟪b i, u y⟫_ℝ) :=
      hφ.continuous.mul (continuous_const.inner hu.continuous)
    have hg_cs : HasCompactSupport (φ * fun y ↦ ⟪b i, u y⟫_ℝ) := by
      refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
      by_contra hxK
      rcases hsupp with hφ0 | hu0
      · exact hx (by simp [hφ0 x hxK])
      · exact hx (by simp [hu0 x hxK])
    have hg_diff : ∀ x ∉ (∅ : Set Eₕ), HasFDerivAt (φ * fun y ↦ ⟪b i, u y⟫_ℝ) (G x) x := by
      intro x _
      have hd1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable one_ne_zero x).hasFDerivAt
      have hd2 : HasFDerivAt (fun y ↦ ⟪b i, u y⟫_ℝ)
          ((innerSL ℝ (b i)).comp (fderiv ℝ u x)) x :=
        (innerSL ℝ (b i)).hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt
      exact hd1.mul hd2
    have hz := TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable (μ := μₕ)
      countable_empty hg_cont hg_cs hg_diff (b i)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans hz
    simp only [G, add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul]
    ring
  have hint_i : ∀ i, Integrable (fun x ↦
      fderiv ℝ φ x (b i) * ⟪b i, u x⟫_ℝ + φ x * ⟪b i, fderiv ℝ u x (b i)⟫_ℝ) μₕ := by
    intro i
    have hc : Continuous fun x ↦
        fderiv ℝ φ x (b i) * ⟪b i, u x⟫_ℝ + φ x * ⟪b i, fderiv ℝ u x (b i)⟫_ℝ := by
      have hc1 : Continuous fun x ↦ fderiv ℝ φ x (b i) :=
        (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hc2 : Continuous fun x ↦ fderiv ℝ u x (b i) :=
        (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact (hc1.mul (continuous_const.inner hu.continuous)).add
        (hφ.continuous.mul (continuous_const.inner hc2))
    have hcs : HasCompactSupport fun x ↦
        fderiv ℝ φ x (b i) * ⟪b i, u x⟫_ℝ + φ x * ⟪b i, fderiv ℝ u x (b i)⟫_ℝ :=
      HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
        by_contra hxK
        exact hx (hvan i x hxK)
    exact hc.integrable_of_hasCompactSupport hcs
  have hsum_eq : ∀ x,
      ⟪∇ φ x, u x⟫_ℝ + φ x * pointwiseDiv u x =
        ∑ i, (fderiv ℝ φ x (b i) * ⟪b i, u x⟫_ℝ + φ x * ⟪b i, fderiv ℝ u x (b i)⟫_ℝ) := by
    intro x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, pointwiseDiv_apply,
      LinearMap.trace_eq_sum_inner _ b, ← b.sum_inner_mul_inner (∇ φ x) (u x)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left]
  simp_rw [hsum_eq]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp [hterm]

private lemma setIntegral_inner_gradient_eq_neg_setIntegral_mul_pointwiseDiv
    {μₕ : Measure Eₕ} [μₕ.IsAddHaarMeasure]
    {Ωₕ K : Set Eₕ} {φ : Eₕ → ℝ} {u : Eₕ → Eₕ}
    (hK : IsCompact K) (hKΩ : K ⊆ Ωₕ)
    (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u)
    (hsupp : (∀ x ∉ K, φ x = 0) ∨ (∀ x ∉ K, u x = 0)) :
    ∫ x in Ωₕ, ⟪∇ φ x, u x⟫_ℝ ∂μₕ = -∫ x in Ωₕ, φ x * pointwiseDiv u x ∂μₕ := by
  have hvan1 : ∀ x ∉ K, ⟪∇ φ x, u x⟫_ℝ = 0 := fun x hxK ↦ by
    have hmem : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hxK
    rcases hsupp with hφ0 | hu0
    · have hev : φ =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hmem fun y hy ↦ hφ0 y hy
      rw [inner_gradient_left, hev.fderiv_eq, fderiv_zero]
      simp
    · simp [hu0 x hxK]
  have hvan2 : ∀ x ∉ K, φ x * pointwiseDiv u x = 0 := fun x hxK ↦ by
    have hmem : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hxK
    rcases hsupp with hφ0 | hu0
    · simp [hφ0 x hxK]
    · have hev : u =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hmem fun y hy ↦ hu0 y hy
      rw [pointwiseDiv_apply, hev.fderiv_eq, fderiv_zero]
      simp
  have hint1 : Integrable (fun x ↦ ⟪∇ φ x, u x⟫_ℝ) μₕ := by
    have hc : Continuous fun x ↦ ⟪∇ φ x, u x⟫_ℝ :=
      ((toDual ℝ Eₕ).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)).inner hu.continuous
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_)
    by_contra hxK
    exact hx (hvan1 x hxK)
  have hint2 : Integrable (fun x ↦ φ x * pointwiseDiv u x) μₕ := by
    have hc_div : Continuous (fun x ↦ pointwiseDiv u x) := by
      simpa only [Function.comp_def, TauCeti.traceCLM_apply, pointwiseDiv_apply] using
        (TauCeti.traceCLM ℝ Eₕ).continuous.comp (hu.continuous_fderiv one_ne_zero)
    refine (hφ.continuous.mul hc_div).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_)
    by_contra hxK
    exact hx (hvan2 x hxK)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hxΩ ↦ hvan1 x fun hxK ↦ hxΩ (hKΩ hxK)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hxΩ ↦ hvan2 x fun hxK ↦ hxΩ (hKΩ hxK))]
  have hsum := integral_inner_gradient_add_mul_pointwiseDiv_eq_zero (μₕ := μₕ) hφ hu hK hsupp
  rw [integral_add hint1 hint2] at hsum
  linarith

/-- Surface-pressure orthogonality: for $a < b$, a $C^1$ surface pressure
$p_s : E_h \to \mathbb{R}$, and a $C^1$ velocity field $v : E_h \to \mathbb{R} \to E_h$ vanishing
horizontally outside a compact set $K \subseteq \Omega_h$ and satisfying $W_a[v](x, b) = 0$ on
$\Omega_h$,
$\int_{\Omega_h} \bigl(\int_{[a, b]} \langle \nabla_h p_s(x), v(x, z) \rangle\,dz\bigr)\,d\mu_h(x)
= 0$. -/
theorem setIntegral_inner_gradient_surfacePressure_eq_zero
    {μₕ : Measure Eₕ} [μₕ.IsAddHaarMeasure]
    {Ωₕ K : Set Eₕ} {a b : ℝ} (hab : a < b)
    {v : Eₕ → ℝ → Eₕ} {pₛ : Eₕ → ℝ}
    (hpₛ : ContDiff ℝ 1 pₛ) (hv : ContDiff ℝ 1 v.uncurry)
    (hK : IsCompact K) (hKΩ : K ⊆ Ωₕ)
    (hvK : ∀ x ∉ K, ∀ z ∈ Icc a b, v x z = 0)
    (hlid : ∀ x ∈ Ωₕ, diagnosticVertVel a v x b = 0) :
    ∫ x in Ωₕ, (∫ z in Icc a b, ⟪∇ pₛ x, v x z⟫_ℝ) ∂μₕ = 0 := by
  have hH_cont : Continuous (fun x z ↦ ⟪∇ pₛ x, v x z⟫_ℝ).uncurry :=
    (((toDual ℝ Eₕ).symm.continuous.comp (hpₛ.continuous_fderiv one_ne_zero)).comp
      continuous_fst).inner hv.continuous
  have hH_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, ⟪∇ pₛ x, v x z⟫_ℝ = 0 := fun x hxK z hz ↦ by
    simp [hvK x hxK z hz]
  rw [setIntegral_swap_slab (fun x z ↦ ⟪∇ pₛ x, v x z⟫_ℝ) hK hKΩ hH_cont hH_supp]
  have hibp : ∀ z ∈ Icc a b,
      ∫ x in Ωₕ, ⟪∇ pₛ x, v x z⟫_ℝ ∂μₕ =
        -∫ x in Ωₕ, pₛ x * pointwiseDiv (fun y ↦ v y z) x ∂μₕ := by
    intro z hz
    have hvz : ContDiff ℝ 1 (fun y ↦ v y z) := hv.comp (contDiff_id.prodMk contDiff_const)
    exact setIntegral_inner_gradient_eq_neg_setIntegral_mul_pointwiseDiv hK hKΩ hpₛ hvz
      (Or.inr fun x hxK ↦ hvK x hxK z hz)
  rw [setIntegral_congr_fun measurableSet_Icc hibp, integral_neg]
  have hG_cont : Continuous (fun x z ↦ pₛ x * pointwiseDiv (fun y ↦ v y z) x).uncurry :=
    (hpₛ.continuous.comp continuous_fst).mul (continuous_pointwiseDiv_uncurry hv)
  have hG_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, pₛ x * pointwiseDiv (fun y ↦ v y z) x = 0 := by
    intro x hxK z hz
    have hmem : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hxK
    have hev : (fun y ↦ v y z) =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem hmem fun y hy ↦ hvK y hy z hz
    rw [pointwiseDiv_apply, hev.fderiv_eq, fderiv_zero]
    simp
  rw [← setIntegral_swap_slab (fun x z ↦ pₛ x * pointwiseDiv (fun y ↦ v y z) x)
    hK hKΩ hG_cont hG_supp, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hxΩ ↦ ?_
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hlid_x := hlid x hxΩ
  rw [diagnosticVertVel_def, neg_eq_zero] at hlid_x
  rw [hlid_x, mul_zero]

/-- Hydrostatic pressure–buoyancy work duality: under $C^1$ regularity of $p_s$, $v$, and $\rho$,
compact horizontal support of $v$ inside $K \subseteq \Omega_h$ ($\Omega_h$ open), and the
rigid-lid condition $W_a[v](x, b) = 0$ on $\Omega_h$,
$\int_{\Omega_h} \bigl(\int_{[a, b]} \langle \nabla_h(P_b[p_s, \rho](\cdot, z))(x), v(x, z) \rangle
\,dz\bigr)\,d\mu_h(x) = \int_{\Omega_h} \bigl(\int_{[a, b]} \rho(x, z)\,W_a[v](x, z)\,dz\bigr)\,
d\mu_h(x)$. -/
theorem setIntegral_inner_gradient_hydrostaticPressure_eq
    {μₕ : Measure Eₕ} [μₕ.IsAddHaarMeasure]
    {Ωₕ K : Set Eₕ} {a b : ℝ} (hab : a < b) (hΩ : IsOpen Ωₕ)
    {v : Eₕ → ℝ → Eₕ} {pₛ : Eₕ → ℝ} {ρ : Eₕ → ℝ → ℝ}
    (hpₛ : ContDiff ℝ 1 pₛ) (hv : ContDiff ℝ 1 v.uncurry) (hρ : ContDiff ℝ 1 ρ.uncurry)
    (hK : IsCompact K) (hKΩ : K ⊆ Ωₕ)
    (hvK : ∀ x ∉ K, ∀ z ∈ Icc a b, v x z = 0)
    (hlid : ∀ x ∈ Ωₕ, diagnosticVertVel a v x b = 0) :
    ∫ x in Ωₕ,
        (∫ z in Icc a b, ⟪∇ (fun y ↦ hydrostaticPressure b pₛ ρ y z) x, v x z⟫_ℝ) ∂μₕ =
      ∫ x in Ωₕ, (∫ z in Icc a b, ρ x z * diagnosticVertVel a v x z) ∂μₕ := by
  let p_bc : Eₕ → ℝ → ℝ := fun x z ↦ ∫ ζ in z..b, ρ x ζ
  have hgrad_bc : ∀ x z,
      ∇ (fun y ↦ hydrostaticPressure b pₛ ρ y z) x = ∇ pₛ x + ∇ (fun y ↦ p_bc y z) x := by
    intro x z
    have hp_bc_z : ContDiff ℝ 1 (fun y ↦ p_bc y z) := hρ.parametric_intervalIntegral
    have hd1 : HasFDerivAt pₛ (fderiv ℝ pₛ x) x := (hpₛ.differentiable one_ne_zero x).hasFDerivAt
    have hd2 : HasFDerivAt (fun y ↦ p_bc y z) (fderiv ℝ (fun y ↦ p_bc y z) x) x :=
      (hp_bc_z.differentiable one_ne_zero x).hasFDerivAt
    have hd_tot : HasFDerivAt (fun y ↦ hydrostaticPressure b pₛ ρ y z)
        (fderiv ℝ pₛ x + fderiv ℝ (fun y ↦ p_bc y z) x) x := hd1.fun_add hd2
    rw [gradient, hd_tot.fderiv, map_add, ← gradient, ← gradient]
  have h1_cont : Continuous (fun x z ↦ ⟪∇ pₛ x, v x z⟫_ℝ).uncurry :=
    (((toDual ℝ Eₕ).symm.continuous.comp (hpₛ.continuous_fderiv one_ne_zero)).comp
      continuous_fst).inner hv.continuous
  have h2_cont : Continuous (fun x z ↦ ⟪∇ (fun y ↦ p_bc y z) x, v x z⟫_ℝ).uncurry := by
    have hgrad_p_cont : Continuous fun p : Eₕ × ℝ ↦ ∇ (fun y ↦ p_bc y p.2) p.1 := by
      let Q : (Eₕ × ℝ) → ℝ → Eₕ := fun p ζ ↦ ∇ (fun y ↦ ρ y ζ) p.1
      have hQ : Continuous Q.uncurry :=
        ((toDual ℝ Eₕ).symm.continuous.comp (continuous_fderiv_horiz hρ)).comp
          (continuous_fst.fst.prodMk continuous_snd)
      have hf : Continuous fun p : Eₕ × ℝ ↦ -(∫ ζ in b..p.2, Q p ζ) :=
        continuous_neg.comp
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hQ continuous_snd)
      refine hf.congr fun p ↦ ?_
      have hg := gradient_hydrostaticPressure_eq (b := b) hpₛ hρ p.1 p.2
      rw [hgrad_bc, intervalIntegral.integral_symm b p.2] at hg
      exact (add_left_cancel hg).symm
    exact hgrad_p_cont.inner hv.continuous
  have h1_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, ⟪∇ pₛ x, v x z⟫_ℝ = 0 := fun x hxK z hz ↦ by
    simp [hvK x hxK z hz]
  have h2_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, ⟪∇ (fun y ↦ p_bc y z) x, v x z⟫_ℝ = 0 :=
    fun x hxK z hz ↦ by simp [hvK x hxK z hz]
  have hsplit : ∫ x in Ωₕ,
      (∫ z in Icc a b, ⟪∇ (fun y ↦ hydrostaticPressure b pₛ ρ y z) x, v x z⟫_ℝ) ∂μₕ =
        (∫ x in Ωₕ, (∫ z in Icc a b, ⟪∇ pₛ x, v x z⟫_ℝ) ∂μₕ) +
          ∫ x in Ωₕ, (∫ z in Icc a b, ⟪∇ (fun y ↦ p_bc y z) x, v x z⟫_ℝ) ∂μₕ := by
    have hin_add : ∀ x,
        ∫ z in Icc a b, ⟪∇ (fun y ↦ hydrostaticPressure b pₛ ρ y z) x, v x z⟫_ℝ =
          (∫ z in Icc a b, ⟪∇ pₛ x, v x z⟫_ℝ) +
            ∫ z in Icc a b, ⟪∇ (fun y ↦ p_bc y z) x, v x z⟫_ℝ := by
      intro x
      simp_rw [hgrad_bc, inner_add_left]
      exact integral_add
        ((h1_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc)
        ((h2_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc)
    simp_rw [hin_add]
    exact integral_add
      (integrableOn_slab_vert (fun x z ↦ ⟪∇ pₛ x, v x z⟫_ℝ) hK h1_cont h1_supp)
      (integrableOn_slab_vert (fun x z ↦ ⟪∇ (fun y ↦ p_bc y z) x, v x z⟫_ℝ) hK h2_cont h2_supp)
  rw [hsplit, setIntegral_inner_gradient_surfacePressure_eq_zero hab hpₛ hv hK hKΩ hvK hlid,
    zero_add, setIntegral_swap_slab (fun x z ↦ ⟪∇ (fun y ↦ p_bc y z) x, v x z⟫_ℝ) hK hKΩ h2_cont
      h2_supp]
  have hibp_h : ∀ z ∈ Icc a b,
      ∫ x in Ωₕ, ⟪∇ (fun y ↦ p_bc y z) x, v x z⟫_ℝ ∂μₕ =
        ∫ x in Ωₕ, p_bc x z * (-pointwiseDiv (fun y ↦ v y z) x) ∂μₕ := by
    intro z hz
    have hp_z : ContDiff ℝ 1 (fun y ↦ p_bc y z) := hρ.parametric_intervalIntegral
    have hv_z : ContDiff ℝ 1 (fun y ↦ v y z) := hv.comp (contDiff_id.prodMk contDiff_const)
    rw [setIntegral_inner_gradient_eq_neg_setIntegral_mul_pointwiseDiv hK hKΩ hp_z hv_z
      (Or.inr fun x hxK ↦ hvK x hxK z hz), ← integral_neg]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by ring
  rw [setIntegral_congr_fun measurableSet_Icc hibp_h]
  have h3_cont : Continuous
      (fun x z ↦ p_bc x z * (-pointwiseDiv (fun y ↦ v y z) x)).uncurry := by
    have hp_bc_cont : Continuous p_bc.uncurry := by
      let R : (Eₕ × ℝ) → ℝ → ℝ := fun p ζ ↦ ρ p.1 ζ
      have hR : Continuous R.uncurry :=
        hρ.continuous.comp (continuous_fst.fst.prodMk continuous_snd)
      have hsymm : p_bc.uncurry = fun p : Eₕ × ℝ ↦ -(∫ ζ in b..p.2, R p ζ) := by
        ext p
        change (∫ ζ in p.2..b, ρ p.1 ζ) = -∫ ζ in b..p.2, ρ p.1 ζ
        rw [intervalIntegral.integral_symm p.2 b, neg_neg]
      rw [hsymm]
      exact continuous_neg.comp
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hR continuous_snd)
    exact hp_bc_cont.mul (continuous_neg.comp (continuous_pointwiseDiv_uncurry hv))
  have h3_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, p_bc x z * (-pointwiseDiv (fun y ↦ v y z) x) = 0 := by
    intro x hxK z hz
    have hmem : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hxK
    have hev : (fun y ↦ v y z) =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem hmem fun y hy ↦ hvK y hy z hz
    rw [pointwiseDiv_apply, hev.fderiv_eq, fderiv_zero]
    simp
  rw [← setIntegral_swap_slab (fun x z ↦ p_bc x z * (-pointwiseDiv (fun y ↦ v y z) x))
    hK hKΩ h3_cont h3_supp]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hu_deriv : ∀ z ∈ uIcc a b, HasDerivAt (p_bc x) (-ρ x z) z := by
    intro z _
    have hρx : Continuous (ρ x) := hρ.continuous.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_hasStrictDerivAt_left (hρx.intervalIntegrable _ _)
      (hρx.stronglyMeasurableAtFilter _ _) hρx.continuousAt).hasDerivAt
  have hv_deriv : ∀ z ∈ uIcc a b,
      HasDerivAt (diagnosticVertVel a v x) (-pointwiseDiv (fun y ↦ v y z) x) z := by
    intro z _
    have hdivx : Continuous fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x :=
      (continuous_pointwiseDiv_uncurry hv).comp (continuous_const.prodMk continuous_id)
    exact hasDerivAt_diagnosticVertVel hdivx z
  have hu'_int : IntervalIntegrable (fun z ↦ -ρ x z) volume a b :=
    ((hρ.continuous.comp (continuous_const.prodMk continuous_id)).neg).intervalIntegrable a b
  have hv'_int : IntervalIntegrable (fun z ↦ -pointwiseDiv (fun y ↦ v y z) x) volume a b :=
    (((continuous_pointwiseDiv_uncurry hv).comp
      (continuous_const.prodMk continuous_id)).neg).intervalIntegrable a b
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int]
  have hp_top : p_bc x b = 0 := by simp [p_bc]
  rw [hp_top, diagnosticVertVel_self, mul_zero, zero_mul, sub_zero, zero_sub,
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun z _ ↦ by ring

/-- Three-dimensional hydrostatic convective skew-symmetry: for $a < b$, $C^1$ fields $v, f, g$
with $f$ and $g$ vanishing horizontally outside a compact set $K \subseteq \Omega_h$ across
$z \in [a, b]$, and $W_a[v](x, b) = 0$ on $\Omega_h$,
$\mathcal{B}_{\mathrm{PE}}(v, f, g) + \mathcal{B}_{\mathrm{PE}}(v, g, f) = 0$. -/
theorem hydrostaticConvectiveForm_add_swap_eq_zero
    {μₕ : Measure Eₕ} [μₕ.IsAddHaarMeasure]
    {Ωₕ K : Set Eₕ} {a b : ℝ} (hab : a < b) (hΩ : IsOpen Ωₕ)
    {v : Eₕ → ℝ → Eₕ} {f g : Eₕ → ℝ → F}
    (hv : ContDiff ℝ 1 v.uncurry) (hf : ContDiff ℝ 1 f.uncurry) (hg : ContDiff ℝ 1 g.uncurry)
    (hK : IsCompact K) (hKΩ : K ⊆ Ωₕ)
    (hfK : ∀ x ∉ K, ∀ z ∈ Icc a b, f x z = 0)
    (hgK : ∀ x ∉ K, ∀ z ∈ Icc a b, g x z = 0)
    (hlid : ∀ x ∈ Ωₕ, diagnosticVertVel a v x b = 0) :
    hydrostaticConvectiveForm μₕ Ωₕ a b v f g +
      hydrostaticConvectiveForm μₕ Ωₕ a b v g f = 0 := by
  let ψ : Eₕ → ℝ → ℝ := fun x z ↦ ⟪f x z, g x z⟫_ℝ
  have hψ : ContDiff ℝ 1 ψ.uncurry := hf.inner ℝ hg
  have hψK : ∀ x ∉ K, ∀ z ∈ Icc a b, ψ x z = 0 := fun x hxK z hz ↦ by
    simp [ψ, hfK x hxK z hz]
  -- 1. Horizontal sum equals -∬ ψ * div_h v
  let H₁ : Eₕ → ℝ → ℝ := fun x z ↦ ⟪horizAdvection (fun y ↦ v y z) (fun y ↦ f y z) x, g x z⟫_ℝ
  let H₂ : Eₕ → ℝ → ℝ := fun x z ↦ ⟪horizAdvection (fun y ↦ v y z) (fun y ↦ g y z) x, f x z⟫_ℝ
  let D : Eₕ → ℝ → ℝ := fun x z ↦ ψ x z * pointwiseDiv (fun y ↦ v y z) x
  have hH₁_cont : Continuous H₁.uncurry :=
    ((continuous_fderiv_horiz hf).clm_apply hv.continuous).inner hg.continuous
  have hH₂_cont : Continuous H₂.uncurry :=
    ((continuous_fderiv_horiz hg).clm_apply hv.continuous).inner hf.continuous
  have hD_cont : Continuous D.uncurry :=
    hψ.continuous.mul (continuous_pointwiseDiv_uncurry hv)
  have hH₁_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, H₁ x z = 0 :=
    fun x hxK z hz ↦ by simp [H₁, hgK x hxK z hz]
  have hH₂_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, H₂ x z = 0 :=
    fun x hxK z hz ↦ by simp [H₂, hfK x hxK z hz]
  have hD_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, D x z = 0 :=
    fun x hxK z hz ↦ by simp [D, hψK x hxK z hz]
  have hhoriz_eq :
      horizConvectiveForm μₕ Ωₕ a b v f g + horizConvectiveForm μₕ Ωₕ a b v g f =
        -∫ x in Ωₕ, (∫ z in Icc a b, D x z) ∂μₕ := by
    rw [horizConvectiveForm_def, horizConvectiveForm_def,
      setIntegral_swap_slab H₁ hK hKΩ hH₁_cont hH₁_supp,
      setIntegral_swap_slab H₂ hK hKΩ hH₂_cont hH₂_supp,
      ← integral_add (integrableOn_slab_horiz H₁ hK hKΩ hH₁_cont hH₁_supp)
        (integrableOn_slab_horiz H₂ hK hKΩ hH₂_cont hH₂_supp)]
    have hslice_h : ∀ z ∈ Icc a b,
        (∫ x in Ωₕ, H₁ x z ∂μₕ) + ∫ x in Ωₕ, H₂ x z ∂μₕ = -∫ x in Ωₕ, D x z ∂μₕ := by
      intro z hz
      have h1x : IntegrableOn (fun x ↦ H₁ x z) Ωₕ μₕ := by
        have hc : Continuous fun x ↦ H₁ x z := hH₁_cont.comp (continuous_id.prodMk continuous_const)
        refine (hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_)).integrableOn
        by_contra hxK
        exact hx (hH₁_supp x hxK z hz)
      have h2x : IntegrableOn (fun x ↦ H₂ x z) Ωₕ μₕ := by
        have hc : Continuous fun x ↦ H₂ x z := hH₂_cont.comp (continuous_id.prodMk continuous_const)
        refine (hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_)).integrableOn
        by_contra hxK
        exact hx (hH₂_supp x hxK z hz)
      rw [← integral_add h1x h2x]
      have hprod_rule : ∀ x, H₁ x z + H₂ x z = ⟪∇ (fun y ↦ ψ y z) x, v x z⟫_ℝ := by
        intro x
        have hfx : DifferentiableAt ℝ (fun y ↦ f y z) x :=
          ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero) x
        have hgx : DifferentiableAt ℝ (fun y ↦ g y z) x :=
          ((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero) x
        rw [inner_gradient_left]
        change H₁ x z + H₂ x z = fderiv ℝ (fun y ↦ ⟪f y z, g y z⟫_ℝ) x (v x z)
        rw [fderiv_inner_apply ℝ hfx hgx, real_inner_comm _ (f x z), add_comm]
        rfl
      simp_rw [hprod_rule]
      have hψz : ContDiff ℝ 1 (fun y ↦ ψ y z) := hψ.comp (contDiff_id.prodMk contDiff_const)
      have hvz : ContDiff ℝ 1 (fun y ↦ v y z) := hv.comp (contDiff_id.prodMk contDiff_const)
      exact setIntegral_inner_gradient_eq_neg_setIntegral_mul_pointwiseDiv hK hKΩ hψz hvz
        (Or.inl fun x hxK ↦ hψK x hxK z hz)
    rw [setIntegral_congr_fun measurableSet_Icc hslice_h, integral_neg,
      ← setIntegral_swap_slab D hK hKΩ hD_cont hD_supp]
  -- 2. Vertical sum equals +∬ ψ * div_h v
  let V₁ : Eₕ → ℝ → ℝ := fun x z ↦ diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ
  let V₂ : Eₕ → ℝ → ℝ := fun x z ↦ diagnosticVertVel a v x z * ⟪deriv (g x) z, f x z⟫_ℝ
  have hV₁_cont : Continuous V₁.uncurry :=
    (continuous_diagnosticVertVel_uncurry a hv).mul
      ((continuous_deriv_vert hf).inner hg.continuous)
  have hV₂_cont : Continuous V₂.uncurry :=
    (continuous_diagnosticVertVel_uncurry a hv).mul
      ((continuous_deriv_vert hg).inner hf.continuous)
  have hV₁_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, V₁ x z = 0 :=
    fun x hxK z hz ↦ by simp [V₁, hgK x hxK z hz]
  have hV₂_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, V₂ x z = 0 :=
    fun x hxK z hz ↦ by simp [V₂, hfK x hxK z hz]
  have hvert_eq :
      vertConvectiveForm μₕ Ωₕ a b v f g + vertConvectiveForm μₕ Ωₕ a b v g f =
        ∫ x in Ωₕ, (∫ z in Icc a b, D x z) ∂μₕ := by
    rw [vertConvectiveForm_def, vertConvectiveForm_def,
      ← integral_add (integrableOn_slab_vert V₁ hK hV₁_cont hV₁_supp)
        (integrableOn_slab_vert V₂ hK hV₂_cont hV₂_supp)]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
    have hiV₁ : IntegrableOn (V₁ x) (Icc a b) :=
      (hV₁_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc
    have hiV₂ : IntegrableOn (V₂ x) (Icc a b) :=
      (hV₂_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc
    rw [← integral_add hiV₁ hiV₂,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    have hfx_cd : ContDiff ℝ 1 (f x) := hf.comp (contDiff_const.prodMk contDiff_id)
    have hgx_cd : ContDiff ℝ 1 (g x) := hg.comp (contDiff_const.prodMk contDiff_id)
    have hψ_deriv : ∀ z ∈ uIcc a b,
        HasDerivAt (ψ x) (⟪deriv (f x) z, g x z⟫_ℝ + ⟪deriv (g x) z, f x z⟫_ℝ) z := by
      intro z _
      have hdf := (hfx_cd.differentiable one_ne_zero z).hasDerivAt
      have hdg := (hgx_cd.differentiable one_ne_zero z).hasDerivAt
      simpa only [real_inner_comm (f x z), add_comm] using hdf.inner ℝ hdg
    have hW_deriv : ∀ z ∈ uIcc a b,
        HasDerivAt (diagnosticVertVel a v x) (-pointwiseDiv (fun y ↦ v y z) x) z := by
      intro z _
      have hdivx : Continuous fun ζ ↦ pointwiseDiv (fun y ↦ v y ζ) x :=
        (continuous_pointwiseDiv_uncurry hv).comp (continuous_const.prodMk continuous_id)
      exact hasDerivAt_diagnosticVertVel hdivx z
    have hW'_int : IntervalIntegrable (fun z ↦ -pointwiseDiv (fun y ↦ v y z) x) volume a b :=
      (((continuous_pointwiseDiv_uncurry hv).comp
        (continuous_const.prodMk continuous_id)).neg).intervalIntegrable a b
    have hψ'_int : IntervalIntegrable
        (fun z ↦ ⟪deriv (f x) z, g x z⟫_ℝ + ⟪deriv (g x) z, f x z⟫_ℝ) volume a b := by
      have hc_fg : Continuous fun z ↦
          ⟪deriv (f x) z, g x z⟫_ℝ + ⟪deriv (g x) z, f x z⟫_ℝ :=
        (((continuous_deriv_vert hf).comp (continuous_const.prodMk continuous_id)).inner
          hgx_cd.continuous).add
          (((continuous_deriv_vert hg).comp (continuous_const.prodMk continuous_id)).inner
            hfx_cd.continuous)
      exact hc_fg.intervalIntegrable a b
    have hcongr_v : ∫ z in a..b, (V₁ x z + V₂ x z) =
        ∫ z in a..b,
          diagnosticVertVel a v x z * (⟪deriv (f x) z, g x z⟫_ℝ + ⟪deriv (g x) z, f x z⟫_ℝ) :=
      intervalIntegral.integral_congr fun z _ ↦ by dsimp only [V₁, V₂]; ring
    rw [hcongr_v,
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hW_deriv hψ_deriv hW'_int hψ'_int,
      hlid x hxΩ, diagnosticVertVel_self, zero_mul, zero_mul, sub_zero, zero_sub,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun z _ ↦ by dsimp only [D]; ring
  rw [hydrostaticConvectiveForm_def, hydrostaticConvectiveForm_def]
  linarith

/-- Self-advection vanishing of the 3D hydrostatic convective form: under the hypotheses of
`hydrostaticConvectiveForm_add_swap_eq_zero`, $\mathcal{B}_{\mathrm{PE}}(v, f, f) = 0$. -/
theorem hydrostaticConvectiveForm_self_eq_zero
    {μₕ : Measure Eₕ} [μₕ.IsAddHaarMeasure]
    {Ωₕ K : Set Eₕ} {a b : ℝ} (hab : a < b) (hΩ : IsOpen Ωₕ)
    {v : Eₕ → ℝ → Eₕ} {f : Eₕ → ℝ → F}
    (hv : ContDiff ℝ 1 v.uncurry) (hf : ContDiff ℝ 1 f.uncurry)
    (hK : IsCompact K) (hKΩ : K ⊆ Ωₕ)
    (hfK : ∀ x ∉ K, ∀ z ∈ Icc a b, f x z = 0)
    (hlid : ∀ x ∈ Ωₕ, diagnosticVertVel a v x b = 0) :
    hydrostaticConvectiveForm μₕ Ωₕ a b v f f = 0 := by
  have h := hydrostaticConvectiveForm_add_swap_eq_zero (μₕ := μₕ) hab hΩ hv hf hf hK hKΩ hfK
    hfK hlid
  linarith

/-- Failure of one-directional convective skew-symmetry: whenever $\dim_{\mathbb{R}} E_h \ge 1$
(`Nontrivial Eₕ`) and $F$ is nontrivial, on $E_h \times [0, 1]$ there exist smooth fields
$v : E_h \to \mathbb{R} \to E_h$ and $f : E_h \to \mathbb{R} \to F$ satisfying the rigid-lid
condition $W_0[v](\cdot, 1) \equiv 0$ and uniform compact horizontal support such that
$\mathcal{B}_z(v, f, f) > 0$ and $\mathcal{B}_h(v, f, f) = -\mathcal{B}_z(v, f, f) < 0$. -/
theorem exists_vertConvectiveForm_pos_and_horizConvectiveForm_neg
    (μₕ : Measure Eₕ) [μₕ.IsAddHaarMeasure] [Nontrivial Eₕ] [Nontrivial F] :
    ∃ (v : Eₕ → ℝ → Eₕ) (f : Eₕ → ℝ → F),
      ContDiff ℝ ∞ v.uncurry ∧
      ContDiff ℝ ∞ f.uncurry ∧
      (∀ x, diagnosticVertVel 0 v x 1 = 0) ∧
      (∃ K : Set Eₕ, IsCompact K ∧ ∀ x ∉ K, ∀ z ∈ Icc (0 : ℝ) 1, f x z = 0) ∧
      0 < vertConvectiveForm μₕ univ 0 1 v f f ∧
      horizConvectiveForm μₕ univ 0 1 v f f = -vertConvectiveForm μₕ univ 0 1 v f f ∧
      horizConvectiveForm μₕ univ 0 1 v f f < 0 := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : F)
  let χ : ContDiffBump (0 : Eₕ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let v : Eₕ → ℝ → Eₕ := fun x z ↦ (2 * z - 1) • x
  let f : Eₕ → ℝ → F := fun x z ↦ (z * χ x) • e₀
  have hv_cd : ContDiff ℝ ∞ v.uncurry := by
    change ContDiff ℝ ∞ (fun p : Eₕ × ℝ ↦ (2 * p.2 - 1) • p.1)
    exact ((contDiff_const.mul contDiff_snd).sub contDiff_const).smul contDiff_fst
  have hf_cd : ContDiff ℝ ∞ f.uncurry := by
    change ContDiff ℝ ∞ (fun p : Eₕ × ℝ ↦ (p.2 * χ p.1) • e₀)
    exact (contDiff_snd.mul (χ.contDiff.comp contDiff_fst)).smul contDiff_const
  have hdiv_v : ∀ x z,
      pointwiseDiv (fun y ↦ v y z) x = (2 * z - 1) * (Module.finrank ℝ Eₕ : ℝ) := by
    intro x z
    have hfd : fderiv ℝ (fun y : Eₕ ↦ (2 * z - 1) • y) x =
        (2 * z - 1) • ContinuousLinearMap.id ℝ Eₕ :=
      ((hasFDerivAt_id x).const_smul (2 * z - 1)).fderiv
    rw [pointwiseDiv_apply, hfd, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      map_smul, LinearMap.trace_id, smul_eq_mul]
  have hW : ∀ x z, diagnosticVertVel 0 v x z = (Module.finrank ℝ Eₕ : ℝ) * (z - z ^ 2) := by
    intro x z
    rw [diagnosticVertVel_def]
    simp_rw [hdiv_v]
    let G : ℝ → ℝ := fun ζ ↦ (ζ ^ 2 - ζ) * (Module.finrank ℝ Eₕ : ℝ)
    have hG : ∀ ζ ∈ uIcc 0 z, HasDerivAt G ((2 * ζ - 1) * (Module.finrank ℝ Eₕ : ℝ)) ζ := by
      intro ζ _
      have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 - r) (2 * ζ ^ (2 - 1) - 1) ζ :=
        (hasDerivAt_pow 2 ζ).fun_sub (hasDerivAt_id ζ)
      simp only [Nat.reduceSub, pow_one] at hd1
      exact hd1.mul_const _
    have hint : IntervalIntegrable (fun ζ ↦ (2 * ζ - 1) * (Module.finrank ℝ Eₕ : ℝ)) volume 0 z :=
      Continuous.intervalIntegrable (by fun_prop) 0 z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    dsimp only [G]
    ring
  have hW1 : ∀ x, diagnosticVertVel 0 v x 1 = 0 := fun x ↦ by
    rw [hW]
    ring
  have hf_supp : ∀ x ∉ Metric.closedBall (0 : Eₕ) 2, ∀ z ∈ Icc (0 : ℝ) 1, f x z = 0 := by
    intro x hx z _
    have hx' : x ∉ Function.support χ := by
      rw [χ.support_eq]
      exact fun h ↦ hx (Metric.ball_subset_closedBall h)
    have hχ0 : χ x = 0 := Function.notMem_support.mp hx'
    simp [f, hχ0]
  have hdf : ∀ x z, deriv (f x) z = χ x • e₀ := by
    intro x z
    have hd : HasDerivAt (f x) ((1 * χ x) • e₀) z :=
      (((hasDerivAt_id z).mul_const (χ x)).smul_const e₀)
    rw [one_mul] at hd
    exact hd.deriv
  have hinner_f : ∀ x z, ⟪deriv (f x) z, f x z⟫_ℝ = z * (χ x) ^ 2 * ‖e₀‖ ^ 2 := by
    intro x z
    rw [hdf, show f x z = (z * χ x) • e₀ from rfl, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hint_z : ∀ x, ∫ z in Icc (0 : ℝ) 1,
      diagnosticVertVel 0 v x z * ⟪deriv (f x) z, f x z⟫_ℝ =
        ((Module.finrank ℝ Eₕ : ℝ) / 12 * ‖e₀‖ ^ 2) * (χ x) ^ 2 := by
    intro x
    simp_rw [hW, hinner_f]
    have hpt : ∀ z : ℝ,
        (Module.finrank ℝ Eₕ : ℝ) * (z - z ^ 2) * (z * χ x ^ 2 * ‖e₀‖ ^ 2) =
          (z ^ 2 - z ^ 3) * ((Module.finrank ℝ Eₕ : ℝ) * ‖e₀‖ ^ 2 * χ x ^ 2) := fun _ ↦ by ring
    simp_rw [hpt]
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    let H : ℝ → ℝ := fun z ↦ z ^ 3 / 3 - z ^ 4 / 4
    have hH : ∀ z ∈ uIcc (0 : ℝ) 1, HasDerivAt H (z ^ 2 - z ^ 3) z := by
      intro z _
      have hd3 : HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3) (3 * z ^ (3 - 1) / 3) z :=
        (hasDerivAt_pow 3 z).div_const 3
      have hd4 : HasDerivAt (fun r : ℝ ↦ r ^ 4 / 4) (4 * z ^ (4 - 1) / 4) z :=
        (hasDerivAt_pow 4 z).div_const 4
      have hd34 := hd3.fun_sub hd4
      exact hd34.congr_deriv (by ring)
    have hintH : IntervalIntegrable (fun z : ℝ ↦ z ^ 2 - z ^ 3) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH hintH]
    dsimp only [H]
    ring
  have hv_pos : 0 < vertConvectiveForm μₕ univ 0 1 v f f := by
    rw [vertConvectiveForm_def, setIntegral_univ]
    simp_rw [hint_z]
    rw [integral_const_mul]
    have hdim_pos : (0 : ℝ) < (Module.finrank ℝ Eₕ : ℝ) :=
      Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := Eₕ))
    have he₀_pos : 0 < ‖e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he₀)
    have hχ_cont : Continuous fun x ↦ (χ x) ^ 2 := χ.continuous.pow 2
    have hχ_cs : HasCompactSupport fun x ↦ (χ x) ^ 2 := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Eₕ) 2)
        fun x hx ↦ ?_
      by_contra hxB
      have hx' : x ∉ Function.support χ := by
        rw [χ.support_eq]
        exact fun h ↦ hxB (Metric.ball_subset_closedBall h)
      exact hx (by simp [Function.notMem_support.mp hx'])
    have hχ_int : Integrable (fun x ↦ (χ x) ^ 2) μₕ :=
      hχ_cont.integrable_of_hasCompactSupport hχ_cs
    have hχ_pos : 0 < ∫ x, (χ x) ^ 2 ∂μₕ := by
      refine (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hχ_int).mpr ?_
      have hball_sub : Metric.ball (0 : Eₕ) 1 ⊆ Function.support (fun x ↦ (χ x) ^ 2) := by
        intro x hx
        rw [Function.mem_support]
        have h1 : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        simp [h1]
      exact (Metric.isOpen_ball.measure_pos μₕ (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
        (measure_mono hball_sub)
    positivity
  have hpe_zero : hydrostaticConvectiveForm μₕ univ 0 1 v f f = 0 :=
    hydrostaticConvectiveForm_self_eq_zero (μₕ := μₕ) zero_lt_one isOpen_univ
      (hv_cd.of_le (by simp)) (hf_cd.of_le (by simp))
      (isCompact_closedBall (0 : Eₕ) 2) (subset_univ _) hf_supp (fun x _ ↦ hW1 x)
  rw [hydrostaticConvectiveForm_def] at hpe_zero
  refine ⟨v, f, hv_cd, hf_cd, hW1,
    ⟨Metric.closedBall (0 : Eₕ) 2, isCompact_closedBall 0 2, hf_supp⟩,
    hv_pos, by linarith, by linarith⟩

end HaarSlabIdentities

end TauCeti.PDE
