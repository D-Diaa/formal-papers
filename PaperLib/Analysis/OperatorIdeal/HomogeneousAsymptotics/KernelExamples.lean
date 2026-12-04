/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.IntegralBridge
public import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.PowerSymbols
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.GlobalWeyl

/-!
# Weyl Asymptotics for Homogeneous Integral Operators, Power Kernels, and Bessel Multipliers

Completes the Birman–Solomyak weak-Schatten Weyl asymptotics for homogeneous integral operators,
rank-one vector-valued kernels, scalar and gradient power kernels, and Bessel-bordered Fourier
multipliers on $L^2(\mathbb{R}^d; H)$ ($d \ge 1$, $\alpha > -d$, $p = d / (d + \alpha) > 0$). All
results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Analysis.OperatorIdeal.homogVecContractedCLM`: contracted rank-one vector-valued
  homogeneous integral operator on $L^2(\mathbb{R}^d; \mathbb{C})$.
- `PaperLib.Analysis.OperatorIdeal.homogVecOutputCLM`: vector-output rank-one homogeneous integral
  operator $L^2(\mathbb{R}^d; \mathbb{C}) \to L^2(\mathbb{R}^d; \mathbb{C}^m)$.
- `PaperLib.Analysis.OperatorIdeal.scalarPowerKernelCLM`: scalar power kernel integral operator
  with kernel $b(x) \|x - y\|^\alpha a(y)$.
- `PaperLib.Analysis.OperatorIdeal.gradPowerKernelCLM`: gradient power kernel integral operator
  with kernel $a(y) \langle b(x), \nabla \|x - y\|^{\alpha + 1} \rangle$.

## Main results

- `PaperLib.Analysis.OperatorIdeal.homogKernelIntegralCLM_weylAsymptotics`: general Birman–Solomyak
  weak-Schatten Weyl asymptotics for matrix-valued homogeneous integral operators.
- `PaperLib.Analysis.OperatorIdeal.coeFn_homogVecContractedCLM`,
  `PaperLib.Analysis.OperatorIdeal.homogVecContractedCLM_zero_left`,
  `PaperLib.Analysis.OperatorIdeal.homogVecContractedCLM_weylAsymptotics`: integral action,
  vanishing, and Weyl asymptotics for contracted rank-one vector-valued operators.
- `PaperLib.Analysis.OperatorIdeal.coeFn_homogVecOutputCLM`,
  `PaperLib.Analysis.OperatorIdeal.homogVecOutputCLM_zero_left`,
  `PaperLib.Analysis.OperatorIdeal.homogVecOutputCLM_weylAsymptotics`: integral action, vanishing,
  and Weyl asymptotics for vector-output rank-one homogeneous operators.
- `PaperLib.Analysis.OperatorIdeal.coeFn_scalarPowerKernelCLM`,
  `PaperLib.Analysis.OperatorIdeal.scalarPowerKernelCLM_zero_left`,
  `PaperLib.Analysis.OperatorIdeal.scalarPowerKernelCLM_weylAsymptotics`: integral action,
  vanishing, and Weyl asymptotics for scalar power kernels with constant $\mu_{\alpha, d}$.
- `PaperLib.Analysis.OperatorIdeal.coeFn_gradPowerKernelCLM`,
  `PaperLib.Analysis.OperatorIdeal.gradPowerKernelCLM_zero_left`,
  `PaperLib.Analysis.OperatorIdeal.gradPowerKernelCLM_weylAsymptotics`,
  `PaperLib.Analysis.OperatorIdeal.gradPowerKernelCLM_weylAsymptotics_real`: integral action,
  vanishing, and complex/real Weyl asymptotics for gradient power kernels with $\nu_{\alpha, d}$.
- `PaperLib.Analysis.OperatorIdeal.memLp_besselOpSymbol`,
  `PaperLib.Analysis.OperatorIdeal.besselMultiplier_weylAsymptotics`: boundedness of the Bessel
  multiplier symbol and strict positivity of its weak-Schatten Weyl limit in
  $\mathcal{S}_{p, \infty} \setminus \mathcal{S}_{p, \infty}^0$.

## References

* [W. McLean, *Strongly Elliptic Systems and Boundary Integral Equations*][mclean2000] (2000),
  Cambridge University Press, Cambridge, Ch. 3 & Ch. 6, ISBN 0-521-66332-6, MR1742312.
* [L. Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and
  Fourier Analysis*][hormander2003] (2003), Classics in Mathematics, Ch. III, §3.2 & Ch. VII, §7.1,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* [M. E. Taylor, *Partial Differential Equations I: Basic Theory*][taylorPDE1] (2011), Applied
  Mathematical Sciences 115, Ch. 3 & Appendix A, doi:10.1007/978-1-4419-7055-8, ISBN
  978-1-4419-7054-1, MR2744150.

## Tags

operator ideal, weak Schatten class, Weyl asymptotics, homogeneous kernel, Bessel multiplier
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory MeasureTheory.Lp Metric Set Topology
open scoped BigOperators BoundedContinuousFunction ComplexInnerProductSpace ContDiff ENNReal
  InnerProductSpace RealInnerProductSpace

namespace PaperLib.Analysis.OperatorIdeal

section KernelWeylExamples

/-- Birman–Solomyak weak-Schatten Weyl asymptotics for homogeneous integral operators: for
$d \ge 1$, $\alpha > -d$ ($p = d / (d + \alpha)$), compactly supported continuous matrix weights
$A, B$, and smooth $\alpha$-homogeneous $\Phi$, the operator `homogKernelIntegralCLM` is compact,
lies in $\mathcal{S}_{p, \infty}$, and satisfies both the superlevel-volume and spherical-integral
Weyl asymptotic formulas in terms of `homogPrincipalSymbol Φ`. -/
theorem homogKernelIntegralCLM_weylAsymptotics {d : ℕ} [NeZero d] {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [FiniteDimensional ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [FiniteDimensional ℂ M₂]
    {α : ℝ} (hα : -(d : ℝ) < α)
    {A : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁}
    (hA_cont : Continuous A) (hA_supp : HasCompactSupport A)
    {B : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂}
    (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {Φ : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hΦ_cd : ContDiffOn ℝ ∞ Φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hΦ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, Φ (t • z) = (t ^ α) • Φ z) :
    let T := homogKernelIntegralCLM hα hA_cont hA_supp hB_cont hB_supp hΦ_cd.continuousOn hΦ_hom
    let p := (d : ℝ) / ((d : ℝ) + α)
    let X_inf := homogPrincipalSymbol Φ
    let L_vol := (2 * Real.pi) ^ (-d : ℤ) * ∫ x : EuclideanSpace ℝ (Fin d),
      ∑ j : Fin (Module.finrank ℂ H₁), volume.real {ξ : EuclideanSpace ℝ (Fin d) |
        ((B x ∘L X_inf ξ ∘L A x :
          H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1}
    let L_sph := ((d : ℝ) * (2 * Real.pi) ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∑ j : Fin (Module.finrank ℂ H₁),
          (((B x ∘L X_inf u.1 ∘L A x :
            H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^ p
            ∂volume.toSphere
    IsCompactOperator T ∧ T.MemWeakSchatten p ∧
      T.limsupWeakSchatten p ^ p = L_vol ∧
      T.liminfWeakSchatten p ^ p = L_vol ∧
      L_vol = L_sph := by
  intro T p X_inf L_vol L_sph
  have hτ : 0 < (d : ℝ) + α := by linarith
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr (NeZero.pos d)) hτ
  have hX_cd := contDiffOn_homogPrincipalSymbol hα hΦ_cd hΦ_hom
  have hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0,
      X_inf (t • ξ) = t ^ (-((d : ℝ) + α)) • X_inf ξ := fun _ ht _ hξ ↦ by
    simpa [X_inf, show -((d : ℝ) + α) = -(d : ℝ) - α by ring] using
      homogPrincipalSymbol_smul hα hΦ_cd hΦ_hom ht hξ
  let hb_lp := memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom
  let T_hom := (compactSupportToBCF hB_cont hB_supp).mulLp volume 2 ENNReal.ofNat_ne_top ∘L
    operatorFourierMultiplierCLM (hb_lp.toLp _) ∘L
    (compactSupportToBCF hA_cont hA_supp).mulLp volume 2 ENNReal.ofNat_ne_top
  obtain ⟨hws_hom, hsup_hom, hinf_hom, hvol_sph⟩ :=
    weylAsymptotics_cutoffHomog hτ hA_cont hA_supp hB_cont hB_supp X_inf hX_cd hX_hom
  have hrem : (T - T_hom).MemWeakSchattenZero p :=
    homogKernelIntegralCLM_sub_cutoffHomogFreq_memWeakSchattenZero hα hA_cont hA_supp hB_cont
      hB_supp (compactSupportToBCF_apply hA_cont hA_supp)
      (compactSupportToBCF_apply hB_cont hB_supp) hΦ_cd hΦ_hom
  have hT_eq : T = T_hom + (T - T_hom) := by abel
  have hws : T.MemWeakSchatten p := hT_eq ▸ hws_hom.add hrem.memWeakSchatten
  refine ⟨hws.isCompactOperator hp_pos, hws, ?_, ?_, hvol_sph⟩
  · rw [hT_eq, limsupWeakSchatten_add_of_memWeakSchattenZero T_hom hrem, hsup_hom]
  · rw [hT_eq, liminfWeakSchatten_add_of_memWeakSchattenZero T_hom hrem, hinf_hom]

private lemma smul_id_clm_props {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Continuous (fun x ↦ f x • ContinuousLinearMap.id ℂ V) ∧
    HasCompactSupport (fun x ↦ f x • ContinuousLinearMap.id ℂ V) :=
  ⟨hf_cont.smul continuous_const,
    HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact fun x hx ↦
      subset_tsupport f fun hfx0 ↦ hx (by dsimp only; rw [hfx0, zero_smul])⟩

private lemma sum_proj_smul_clm_props {d m : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ ℓ : Fin m, b x ℓ • (EuclideanSpace.proj ℓ : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ)) ∧
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ ℓ : Fin m, b x ℓ • (EuclideanSpace.proj ℓ : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ)) :=
  ⟨by fun_prop,
    HasCompactSupport.of_support_subset_isCompact hb_supp.isCompact fun x hx ↦
      subset_tsupport b fun hbx0 ↦ hx (by
        dsimp only; rw [hbx0]; simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero])⟩

private lemma toSpanSingleton_homog_props {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {α : ℝ} {φ : EuclideanSpace ℝ (Fin d) → V}
    (hφ_cont : ContinuousOn φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z) :
    ContinuousOn (fun z ↦ ContinuousLinearMap.toSpanSingleton ℂ (φ z))
      {(0 : EuclideanSpace ℝ (Fin d))}ᶜ ∧
    ∀ (t : ℝ), 0 < t → ∀ z ≠ 0,
      ContinuousLinearMap.toSpanSingleton ℂ (φ (t • z)) =
        (t ^ α) • ContinuousLinearMap.toSpanSingleton ℂ (φ z) := by
  refine ⟨(ContinuousLinearMap.smulRightL ℂ ℂ V
    (ContinuousLinearMap.id ℂ ℂ)).continuous.comp_continuousOn hφ_cont, fun t ht z hz ↦ ?_⟩
  ext
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_apply, one_smul, hφ_hom t ht z hz]

private lemma contDiffOn_toSpanSingleton_homog {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : EuclideanSpace ℝ (Fin d) → V}
    (hφ_cd : ContDiffOn ℝ ∞ φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ) :
    ContDiffOn ℝ ∞ (fun z ↦ ContinuousLinearMap.toSpanSingleton ℂ (φ z))
      {(0 : EuclideanSpace ℝ (Fin d))}ᶜ :=
  ((ContinuousLinearMap.smulRightL ℂ ℂ V
    (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ).contDiff.comp_contDiffOn hφ_cd

private lemma homogPrincipalSymbol_toSpanSingleton_apply_one {d : ℕ} [NeZero d] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {α : ℝ} (hα : -(d : ℝ) < α)
    {φ : EuclideanSpace ℝ (Fin d) → V}
    (hφ_cd : ContDiffOn ℝ ∞ φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    homogPrincipalSymbol (fun z ↦ ContinuousLinearMap.toSpanSingleton ℂ (φ z)) ξ 1 =
      homogPrincipalSymbol φ ξ := by
  let ev1 : (ℂ →L[ℂ] V) →L[ℂ] V := ContinuousLinearMap.apply ℂ V 1
  simpa [ev1] using ev1.map_homogPrincipalSymbol hα
    (contDiffOn_toSpanSingleton_homog hφ_cd)
    (toSpanSingleton_homog_props hφ_cd.continuousOn hφ_hom).2 ξ

private lemma homogPrincipalSymbol_toSpanSingleton_apply {d : ℕ} [NeZero d] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {α : ℝ} (hα : -(d : ℝ) < α)
    {φ : EuclideanSpace ℝ (Fin d) → V}
    (hφ_cd : ContDiffOn ℝ ∞ φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z)
    (ξ : EuclideanSpace ℝ (Fin d)) (c : ℂ) :
    homogPrincipalSymbol (fun z ↦ ContinuousLinearMap.toSpanSingleton ℂ (φ z)) ξ c =
      c • homogPrincipalSymbol φ ξ := by
  have h1 : c = c • (1 : ℂ) := (smul_eq_mul c 1 ▸ mul_one c).symm
  conv_lhs => rw [h1]
  rw [map_smul, homogPrincipalSymbol_toSpanSingleton_apply_one hα hφ_cd hφ_hom]

/-- Contracted rank-one vector-valued homogeneous integral operator on $L^2$. -/
def homogVecContractedCLM {d m : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hφ_cont : ContinuousOn φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  homogKernelIntegralCLM hα
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).1
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).2
    (sum_proj_smul_clm_props hb_cont hb_supp).1
    (sum_proj_smul_clm_props hb_cont hb_supp).2
    (toSpanSingleton_homog_props hφ_cont hφ_hom).1
    (toSpanSingleton_homog_props hφ_cont hφ_hom).2

/-- Almost-everywhere integral action of `homogVecContractedCLM`. -/
theorem coeFn_homogVecContractedCLM {d m : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hφ_cont : ContinuousOn φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    homogVecContractedCLM hα ha_cont ha_supp hb_cont hb_supp hφ_cont hφ_hom u =ᵐ[volume]
      fun x ↦ ∫ y, a y * (∑ ℓ : Fin m, b x ℓ * φ (x - y) ℓ) * u y := by
  rw [homogVecContractedCLM]
  refine (coeFn_homogKernelIntegralCLM hα _ _ _ _ _ _ u).mono fun x hx ↦ hx.trans ?_
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hproj : ∀ (ℓ : Fin m) (v : EuclideanSpace ℂ (Fin m)),
      (EuclideanSpace.proj ℓ : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ) v = v ℓ :=
    fun _ _ ↦ rfl
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply, sum_apply, hproj, PiLp.smul_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- `homogVecContractedCLM` vanishes when the scalar left weight $a$ is identically zero. -/
@[simp]
theorem homogVecContractedCLM_zero_left {d m : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hφ_cont : ContinuousOn φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z) :
    homogVecContractedCLM hα (a := 0) continuous_zero HasCompactSupport.zero
      hb_cont hb_supp hφ_cont hφ_hom = 0 := by
  ext1 u; refine Lp.ext ?_
  filter_upwards [coeFn_homogVecContractedCLM hα continuous_zero HasCompactSupport.zero
    hb_cont hb_supp hφ_cont hφ_hom u, Lp.coeFn_zero ℂ 2 volume] with x hx h0
  simpa [h0] using hx

/-- Weak-Schatten Weyl asymptotics for contracted rank-one vector-valued homogeneous kernels. -/
theorem homogVecContractedCLM_weylAsymptotics {d m : ℕ} [NeZero d] {α : ℝ}
    (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hφ_cd : ContDiffOn ℝ ∞ φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z) :
    let T := homogVecContractedCLM hα ha_cont ha_supp hb_cont hb_supp hφ_cd.continuousOn hφ_hom
    let p := (d : ℝ) / ((d : ℝ) + α)
    let L := ((d : ℝ) * (2 * Real.pi) ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
      ‖a x‖ ^ p * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖∑ ℓ : Fin m, b x ℓ * homogPrincipalSymbol (fun z ↦ φ z ℓ) u.1‖ ^ p
          ∂volume.toSphere
    IsCompactOperator T ∧ T.MemWeakSchatten p ∧
      T.limsupWeakSchatten p ^ p = L ∧ T.liminfWeakSchatten p ^ p = L := by
  intro T p L
  obtain ⟨hcomp, hws, hsup, hinf, hvol_sph⟩ := homogKernelIntegralCLM_weylAsymptotics hα
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).1
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).2
    (sum_proj_smul_clm_props hb_cont hb_supp).1
    (sum_proj_smul_clm_props hb_cont hb_supp).2
    (contDiffOn_toSpanSingleton_homog hφ_cd)
    (toSpanSingleton_homog_props hφ_cd.continuousOn hφ_hom).2
  have hproj_sym : ∀ (ℓ : Fin m) (ξ : EuclideanSpace ℝ (Fin d)),
      homogPrincipalSymbol φ ξ ℓ = homogPrincipalSymbol (fun z ↦ φ z ℓ) ξ :=
    fun ℓ ξ ↦ by
      let pr : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ := EuclideanSpace.proj ℓ
      simpa [pr] using pr.map_homogPrincipalSymbol hα hφ_cd hφ_hom ξ
  let S_φ : EuclideanSpace ℝ (Fin d) → ℂ →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    fun z ↦ ContinuousLinearMap.toSpanSingleton ℂ (φ z)
  have hsph_eq : ((d : ℝ) * (2 * Real.pi) ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∑ j : Fin (Module.finrank ℂ ℂ),
          ((((∑ ℓ : Fin m, b x ℓ •
              (EuclideanSpace.proj ℓ : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ)) ∘L
            homogPrincipalSymbol S_φ u.1 ∘L
            (a x • ContinuousLinearMap.id ℂ ℂ) : ℂ →L[ℂ] ℂ) :
              ℂ →ₗ[ℂ] ℂ).singularValues j) ^ p ∂volume.toSphere) = L := by
    dsimp only [L]; congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [sum_singularValues_rpow_domain_complex]
    have hproj : ∀ (ℓ : Fin m) (v : EuclideanSpace ℂ (Fin m)),
        (EuclideanSpace.proj ℓ : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ) v = v ℓ :=
      fun _ _ ↦ rfl
    simp only [S_φ, comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_one, homogPrincipalSymbol_toSpanSingleton_apply hα hφ_cd hφ_hom u.1,
      sum_apply, hproj, PiLp.smul_apply, hproj_sym]
    have hsum_eq :
        (∑ ℓ : Fin m, b x ℓ * (a x * homogPrincipalSymbol (fun z ↦ φ z ℓ) u.1)) =
        a x * ∑ ℓ : Fin m, b x ℓ * homogPrincipalSymbol (fun z ↦ φ z ℓ) u.1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hsum_eq, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact ⟨hcomp, hws, (hsup.trans hvol_sph).trans hsph_eq, (hinf.trans hvol_sph).trans hsph_eq⟩

/-- Vector-output rank-one homogeneous integral operator
$L^2(\mathbb{R}^d; \mathbb{C}) \to L^2(\mathbb{R}^d; \mathbb{C}^m)$. -/
def homogVecOutputCLM {d m : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hφ_cont : ContinuousOn φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  homogKernelIntegralCLM hα
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).1
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).2
    (smul_id_clm_props (V := EuclideanSpace ℂ (Fin m)) hb_cont hb_supp).1
    (smul_id_clm_props (V := EuclideanSpace ℂ (Fin m)) hb_cont hb_supp).2
    (toSpanSingleton_homog_props hφ_cont hφ_hom).1
    (toSpanSingleton_homog_props hφ_cont hφ_hom).2

/-- Almost-everywhere integral action of `homogVecOutputCLM`. -/
theorem coeFn_homogVecOutputCLM {d m : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hφ_cont : ContinuousOn φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    homogVecOutputCLM hα ha_cont ha_supp hb_cont hb_supp hφ_cont hφ_hom u =ᵐ[volume]
      fun x ↦ ∫ y, (b x * a y * u y) • φ (x - y) := by
  rw [homogVecOutputCLM]
  refine (coeFn_homogKernelIntegralCLM hα _ _ _ _ _ _ u).mono fun x hx ↦ hx.trans ?_
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply, smul_smul, mul_assoc]

/-- `homogVecOutputCLM` vanishes when the scalar left weight $a$ is identically zero. -/
@[simp]
theorem homogVecOutputCLM_zero_left {d m : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hφ_cont : ContinuousOn φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z) :
    homogVecOutputCLM hα (a := 0) continuous_zero HasCompactSupport.zero
      hb_cont hb_supp hφ_cont hφ_hom = 0 := by
  ext1 u; refine Lp.ext ?_
  filter_upwards [coeFn_homogVecOutputCLM hα continuous_zero HasCompactSupport.zero
    hb_cont hb_supp hφ_cont hφ_hom u,
    Lp.coeFn_zero (EuclideanSpace ℂ (Fin m)) 2 volume] with x hx h0
  simpa [h0] using hx

/-- Weak-Schatten Weyl asymptotics for vector-output rank-one homogeneous kernels
$L^2(\mathbb{R}^d; \mathbb{C}) \to L^2(\mathbb{R}^d; \mathbb{C}^m)$ with scalar weights $a, b$. -/
theorem homogVecOutputCLM_weylAsymptotics {d m : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)}
    (hφ_cd : ContDiffOn ℝ ∞ φ {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z) :
    let T := homogVecOutputCLM hα ha_cont ha_supp hb_cont hb_supp hφ_cd.continuousOn hφ_hom
    let p := (d : ℝ) / ((d : ℝ) + α)
    let L := ((d : ℝ) * (2 * Real.pi) ^ d)⁻¹ *
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖homogPrincipalSymbol φ u.1‖ ^ p ∂volume.toSphere) *
      ∫ x : EuclideanSpace ℝ (Fin d), ‖a x * b x‖ ^ p
    IsCompactOperator T ∧ T.MemWeakSchatten p ∧
      T.limsupWeakSchatten p ^ p = L ∧ T.liminfWeakSchatten p ^ p = L := by
  intro T p L
  obtain ⟨hcomp, hws, hsup, hinf, hvol_sph⟩ := homogKernelIntegralCLM_weylAsymptotics hα
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).1
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).2
    (smul_id_clm_props (V := EuclideanSpace ℂ (Fin m)) hb_cont hb_supp).1
    (smul_id_clm_props (V := EuclideanSpace ℂ (Fin m)) hb_cont hb_supp).2
    (contDiffOn_toSpanSingleton_homog hφ_cd)
    (toSpanSingleton_homog_props hφ_cd.continuousOn hφ_hom).2
  let S_φ : EuclideanSpace ℝ (Fin d) → ℂ →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    fun z ↦ ContinuousLinearMap.toSpanSingleton ℂ (φ z)
  have hsph_eq : ((d : ℝ) * (2 * Real.pi) ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∑ j : Fin (Module.finrank ℂ ℂ),
          ((((b x • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m))) ∘L
            homogPrincipalSymbol S_φ u.1 ∘L
            (a x • ContinuousLinearMap.id ℂ ℂ) :
              ℂ →L[ℂ] EuclideanSpace ℂ (Fin m)) :
                ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin m)).singularValues j) ^ p
                  ∂volume.toSphere) = L := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ∑ j : Fin (Module.finrank ℂ ℂ),
            ((((b x • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m))) ∘L
              homogPrincipalSymbol S_φ u.1 ∘L
              (a x • ContinuousLinearMap.id ℂ ℂ) :
                ℂ →L[ℂ] EuclideanSpace ℂ (Fin m)) :
                  ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin m)).singularValues j) ^ p
                    ∂volume.toSphere) =
        ‖a x * b x‖ ^ p * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖homogPrincipalSymbol φ u.1‖ ^ p ∂volume.toSphere := fun x ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [sum_singularValues_rpow_domain_complex]
      simp only [S_φ, comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        mul_one, homogPrincipalSymbol_toSpanSingleton_apply hα hφ_cd hφ_hom u.1]
      rw [norm_smul, norm_smul, Real.mul_rpow (norm_nonneg _) (by positivity),
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      ring
    simp_rw [hpt, integral_mul_const]; dsimp only [L]; ring
  exact ⟨hcomp, hws, (hsup.trans hvol_sph).trans hsph_eq, (hinf.trans hvol_sph).trans hsph_eq⟩

/-- Scalar power kernel integral operator
$(T_{\alpha, a, b} u)(x) = \int_{\mathbb{R}^d} b(x) \|x - y\|^\alpha a(y) u(y)\,dy$. -/
def scalarPowerKernelCLM {d : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  homogKernelIntegralCLM hα
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).1
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).2
    (smul_id_clm_props (V := ℂ) hb_cont hb_supp).1
    (smul_id_clm_props (V := ℂ) hb_cont hb_supp).2
    (toSpanSingleton_homog_props (contDiffOn_norm_rpow_complex α).continuousOn
      (fun _ ht _ hz ↦ norm_rpow_complex_smul α ht hz)).1
    (toSpanSingleton_homog_props (contDiffOn_norm_rpow_complex α).continuousOn
      (fun _ ht _ hz ↦ norm_rpow_complex_smul α ht hz)).2

/-- Almost-everywhere integral action of `scalarPowerKernelCLM`. -/
theorem coeFn_scalarPowerKernelCLM {d : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    scalarPowerKernelCLM hα ha_cont ha_supp hb_cont hb_supp u =ᵐ[volume]
      fun x ↦ ∫ y, b x * ((‖x - y‖ ^ α : ℝ) : ℂ) * a y * u y := by
  rw [scalarPowerKernelCLM]
  refine (coeFn_homogKernelIntegralCLM hα _ _ _ _ _ _ u).mono fun x hx ↦ hx.trans ?_
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply]
  ring

/-- `scalarPowerKernelCLM` vanishes when the scalar left weight $a$ is identically zero. -/
@[simp]
theorem scalarPowerKernelCLM_zero_left {d : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b) :
    scalarPowerKernelCLM hα (a := 0) continuous_zero HasCompactSupport.zero
      hb_cont hb_supp = 0 := by
  ext1 u; refine Lp.ext ?_
  filter_upwards [coeFn_scalarPowerKernelCLM hα continuous_zero HasCompactSupport.zero
    hb_cont hb_supp u, Lp.coeFn_zero ℂ 2 volume] with x hx h0
  simpa [h0] using hx

/-- Explicit weak-Schatten Weyl asymptotics for the scalar power kernel $\|x - y\|^\alpha$
with constant `scalarHomogConst d α`. -/
theorem scalarPowerKernelCLM_weylAsymptotics {d : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b) :
    let T := scalarPowerKernelCLM hα ha_cont ha_supp hb_cont hb_supp
    let p := (d : ℝ) / ((d : ℝ) + α)
    let L := scalarHomogConst d α *
      ∫ x : EuclideanSpace ℝ (Fin d), ‖a x‖ ^ p * ‖b x‖ ^ p
    IsCompactOperator T ∧ T.MemWeakSchatten p ∧
      T.limsupWeakSchatten p ^ p = L ∧ T.liminfWeakSchatten p ^ p = L := by
  intro T p L
  -- Step 1: apply general homogeneous Weyl asymptotics to the scalar kernel `z ↦ ‖z‖ ^ α`.
  have hτ : 0 < (d : ℝ) + α := by linarith
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr (NeZero.pos d)) hτ
  let φ : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ ((‖z‖ ^ α : ℝ) : ℂ)
  have hφ_cd := contDiffOn_norm_rpow_complex (d := d) α
  have hφ_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ 0, φ (t • z) = (t ^ α) • φ z :=
    fun _ ht _ hz ↦ norm_rpow_complex_smul α ht hz
  obtain ⟨hcomp, hws, hsup, hinf, _⟩ := homogKernelIntegralCLM_weylAsymptotics hα
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).1
    (smul_id_clm_props (V := ℂ) ha_cont ha_supp).2
    (smul_id_clm_props (V := ℂ) hb_cont hb_supp).1
    (smul_id_clm_props (V := ℂ) hb_cont hb_supp).2
    (contDiffOn_toSpanSingleton_homog hφ_cd)
    (toSpanSingleton_homog_props hφ_cd.continuousOn hφ_hom).2
  -- Step 2: evaluate the pointwise superlevel volume in `ξ` and match `scalarHomogConst d α`.
  let S_φ : EuclideanSpace ℝ (Fin d) → ℂ →L[ℂ] ℂ :=
    fun z ↦ ContinuousLinearMap.toSpanSingleton ℂ (φ z)
  have hvol_eq : (2 * Real.pi) ^ (-d : ℤ) * ∫ x : EuclideanSpace ℝ (Fin d),
      (∑ j : Fin (Module.finrank ℂ ℂ), volume.real {ξ : EuclideanSpace ℝ (Fin d) |
        (((b x • ContinuousLinearMap.id ℂ ℂ) ∘L homogPrincipalSymbol S_φ ξ ∘L
          (a x • ContinuousLinearMap.id ℂ ℂ) : ℂ →L[ℂ] ℂ) :
            ℂ →ₗ[ℂ] ℂ).singularValues j > 1}) = L := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        (∑ j : Fin (Module.finrank ℂ ℂ), volume.real {ξ : EuclideanSpace ℝ (Fin d) |
          (((b x • ContinuousLinearMap.id ℂ ℂ) ∘L homogPrincipalSymbol S_φ ξ ∘L
            (a x • ContinuousLinearMap.id ℂ ℂ) : ℂ →L[ℂ] ℂ) :
              ℂ →ₗ[ℂ] ℂ).singularValues j > 1}) =
        (volume {ξ : EuclideanSpace ℝ (Fin d) |
          |homogFourierConst d α| * ‖ξ‖ ^ (-(d : ℝ) - α) > 1}).toReal *
          (‖a x‖ ^ p * ‖b x‖ ^ p) := fun x ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ volume.real {ξ : EuclideanSpace ℝ (Fin d) |
        (((b x • ContinuousLinearMap.id ℂ ℂ) ∘L homogPrincipalSymbol S_φ ξ ∘L
          (a x • ContinuousLinearMap.id ℂ ℂ) : ℂ →L[ℂ] ℂ) :
            ℂ →ₗ[ℂ] ℂ).singularValues k > 1}) (Module.finrank ℂ ℂ),
        Module.finrank_self, Finset.sum_range_one]
      have h0 : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) = 0 := measure_singleton 0
      let c₀ := |homogFourierConst d α|
      let w := ‖a x‖ * ‖b x‖
      have hset : ({ξ : EuclideanSpace ℝ (Fin d) |
            (((b x • ContinuousLinearMap.id ℂ ℂ) ∘L homogPrincipalSymbol S_φ ξ ∘L
              (a x • ContinuousLinearMap.id ℂ ℂ) : ℂ →L[ℂ] ℂ) :
                ℂ →ₗ[ℂ] ℂ).singularValues 0 > 1} \ {0}) =
          ({ξ : EuclideanSpace ℝ (Fin d) |
            (w * c₀) * ‖ξ‖ ^ (-(d : ℝ) - α) > 1} \ {0}) := by
        ext ξ; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, gt_iff_lt]
        refine and_congr_left fun hξ ↦ ?_
        rw [singularValues_zero_domain_complex]
        simp only [S_φ, comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          mul_one, homogPrincipalSymbol_toSpanSingleton_apply hα hφ_cd hφ_hom ξ,
          φ, homogPrincipalSymbol_norm_rpow hα hξ, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        dsimp only [w, c₀]; ring_nf
      rw [measureReal_def, ← measure_sdiff_null h0, hset, measure_sdiff_null h0]
      have hw_rpow : w ^ p = ‖a x‖ ^ p * ‖b x‖ ^ p :=
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
      by_cases hw0 : w = 0
      · have hempty : {ξ : EuclideanSpace ℝ (Fin d) |
            (w * c₀) * ‖ξ‖ ^ (-(d : ℝ) - α) > 1} = ∅ := by
          ext ξ; simp [hw0]
        rw [hempty, measure_empty, ENNReal.toReal_zero, ← hw_rpow, hw0,
          Real.zero_rpow hp_pos.ne', mul_zero]
      · by_cases hc0 : c₀ = 0
        · have hempty : {ξ : EuclideanSpace ℝ (Fin d) |
              (w * c₀) * ‖ξ‖ ^ (-(d : ℝ) - α) > 1} = ∅ := by
            ext ξ; simp [hc0]
          have hempty0 : {ξ : EuclideanSpace ℝ (Fin d) |
              c₀ * ‖ξ‖ ^ (-(d : ℝ) - α) > 1} = ∅ := by
            ext ξ; simp [hc0]
          rw [hempty, hempty0, measure_empty, ENNReal.toReal_zero, zero_mul]
        · have hw_pos : 0 < w := lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (Ne.symm hw0)
          have hc_pos : 0 < c₀ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hc0)
          have hwc_pos : 0 < w * c₀ := mul_pos hw_pos hc_pos
          rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring,
            volume_rpow_neg_gt_one hwc_pos hτ, volume_rpow_neg_gt_one hc_pos hτ]
          have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
          rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
            show (d : ℝ) / ((d : ℝ) + α) = p from rfl,
            Real.mul_rpow hw_pos.le hc_pos.le, hw_rpow]
          ring
    simp_rw [hpt, integral_const_mul, zpow_neg, zpow_natCast]
    rw [← mul_assoc, ← div_eq_inv_mul, ← scalarHomogConst_eq_volume_div_two_pi_pow hα]
  exact ⟨hcomp, hws, hsup.trans hvol_eq, hinf.trans hvol_eq⟩

private lemma conj_euclideanSpace_props {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b) :
    Continuous (fun x ↦ (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).symm
      fun j ↦ starRingEnd ℂ (b x j)) ∧
    HasCompactSupport (fun x ↦ (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).symm
      fun j ↦ starRingEnd ℂ (b x j)) :=
  ⟨(PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).symm.continuous.comp
      (continuous_pi fun j ↦ Complex.continuous_conj.comp
        ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).continuous.comp hb_cont)),
    HasCompactSupport.of_support_subset_isCompact hb_supp.isCompact fun x hx ↦
      subset_tsupport b fun hbx0 ↦ hx (by
        dsimp only [Function.comp_apply]; rw [hbx0]; ext j; simp)⟩

/-- Gradient power kernel integral operator corresponding to
$\langle b(x), \nabla_z \|z\|^{\alpha+1}\rangle$ on $L^2(\mathbb{R}^d; \mathbb{C})$. -/
def gradPowerKernelCLM {d : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  homogVecContractedCLM hα ha_cont ha_supp
    (conj_euclideanSpace_props hb_cont hb_supp).1
    (conj_euclideanSpace_props hb_cont hb_supp).2
    (contDiffOn_gradNormRpowKernel d α).continuousOn
    (fun _ ht _ hz ↦ gradNormRpowKernel_smul α ht hz)

/-- Almost-everywhere integral action of `gradPowerKernelCLM`. -/
theorem coeFn_gradPowerKernelCLM {d : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    gradPowerKernelCLM hα ha_cont ha_supp hb_cont hb_supp u =ᵐ[volume]
      fun x ↦ ∫ y, a y * inner ℂ (b x) (gradNormRpowKernel d α (x - y)) * u y := by
  rw [gradPowerKernelCLM]
  refine (coeFn_homogVecContractedCLM hα _ _ _ _ _ _ u).mono fun x hx ↦ hx.trans ?_
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  have hinner :
      (∑ ℓ : Fin d, starRingEnd ℂ (b x ℓ) * gradNormRpowKernel d α (x - y) ℓ) =
      inner ℂ (b x) (gradNormRpowKernel d α (x - y)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _
  simpa [PiLp.continuousLinearEquiv_symm_apply] using
    congrArg (fun s : ℂ ↦ a y * s * u y) hinner

/-- `gradPowerKernelCLM` vanishes when the scalar left weight $a$ is identically zero. -/
@[simp]
theorem gradPowerKernelCLM_zero_left {d : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b) :
    gradPowerKernelCLM hα (a := 0) continuous_zero HasCompactSupport.zero
      hb_cont hb_supp = 0 := by
  ext1 u; refine Lp.ext ?_
  filter_upwards [coeFn_gradPowerKernelCLM hα continuous_zero HasCompactSupport.zero
    hb_cont hb_supp u, Lp.coeFn_zero ℂ 2 volume] with x hx h0
  simpa [h0] using hx

/-- Explicit weak-Schatten Weyl asymptotics for the gradient power kernel
$\langle b(x), \nabla_z \|z\|^{\alpha+1}\rangle$ for general complex vector weights $b$. -/
theorem gradPowerKernelCLM_weylAsymptotics {d : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)}
    (hb_cont : Continuous b) (hb_supp : HasCompactSupport b) :
    let T := gradPowerKernelCLM hα ha_cont ha_supp hb_cont hb_supp
    let p := (d : ℝ) / ((d : ℝ) + α)
    let u_c : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℂ (Fin d) :=
      fun u ↦ WithLp.toLp 2 fun j : Fin d ↦ (u.1 j : ℂ)
    let L := gradHomogConst d α *
      (Real.Gamma ((d : ℝ) / 2 + 1) / (Real.pi ^ ((d : ℝ) / 2) * (d : ℝ))) *
      ∫ x : EuclideanSpace ℝ (Fin d), ‖a x‖ ^ p *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖inner ℂ (b x) (u_c u)‖ ^ p ∂volume.toSphere
    IsCompactOperator T ∧ T.MemWeakSchatten p ∧
      T.limsupWeakSchatten p ^ p = L ∧ T.liminfWeakSchatten p ^ p = L := by
  intro T p u_c L
  -- Step 1: apply the contracted vector-valued Weyl asymptotics to `b̄` and `gradNormRpowKernel`.
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hτ : 0 < (d : ℝ) + α := by linarith
  have hp_pos : 0 < p := div_pos hd_pos hτ
  obtain ⟨hcomp, hws, hsup, hinf⟩ := homogVecContractedCLM_weylAsymptotics hα ha_cont ha_supp
    (conj_euclideanSpace_props hb_cont hb_supp).1
    (conj_euclideanSpace_props hb_cont hb_supp).2
    (contDiffOn_gradNormRpowKernel d α)
    (fun _ ht _ hz ↦ gradNormRpowKernel_smul α ht hz)
  -- Step 2: rewrite `((2π)^d)⁻¹ |gradHomogFourierConst d α|^p` via `gradHomogConst d α`.
  have hcp : ((2 * Real.pi) ^ d)⁻¹ * |gradHomogFourierConst d α| ^ p =
      gradHomogConst d α *
        (Real.Gamma ((d : ℝ) / 2 + 1) / Real.pi ^ ((d : ℝ) / 2)) := by
    have hvol := gradHomogConst_eq_volume_div_two_pi_pow (d := d) hα
    let c := |gradHomogFourierConst d α|
    rcases eq_or_lt_of_le (abs_nonneg (gradHomogFourierConst d α)) with hc0 | hc_pos
    · have h0_set :
          {ξ : EuclideanSpace ℝ (Fin d) | c * ‖ξ‖ ^ (-(d : ℝ) - α) > 1} = ∅ := by
        ext ξ; simp [c, ← hc0]
      rw [hvol, h0_set, measure_empty, ENNReal.toReal_zero, zero_div, ← hc0,
        Real.zero_rpow hp_pos.ne', mul_zero, zero_mul]
    · rw [hvol, show -(d : ℝ) - α = -((d : ℝ) + α) by ring,
        volume_rpow_neg_gt_one hc_pos hτ]
      have hG1 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      rw [ENNReal.toReal_ofReal (by positivity)]; dsimp only [p, c]
      field_simp [hG1.ne', (Real.rpow_pos_of_pos Real.pi_pos ((d : ℝ) / 2)).ne',
        pow_ne_zero d Real.two_pi_pos.ne']
  -- Step 3: contract coordinate principal symbols into `inner ℂ (b x) (u_c u)`.
  have hcoord_sym : ∀ (ℓ : Fin d) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      homogPrincipalSymbol (fun z ↦ gradNormRpowKernel d α z ℓ) u.1 =
        -Complex.I * (gradHomogFourierConst d α : ℂ) * (u.1 ℓ : ℂ) := fun ℓ u ↦ by
    have hu_ne : u.1 ≠ 0 := by
      intro h0; have := norm_eq_of_mem_sphere u; simp [h0] at this
    let pr : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ := EuclideanSpace.proj ℓ
    have hpr := (pr.map_homogPrincipalSymbol hα (contDiffOn_gradNormRpowKernel d α)
      (fun _ ht _ hz ↦ gradNormRpowKernel_smul α ht hz) u.1).symm
    change homogPrincipalSymbol (fun z ↦ gradNormRpowKernel d α z ℓ) u.1 =
      homogPrincipalSymbol (gradNormRpowKernel d α) u.1 ℓ at hpr
    rw [hpr, homogPrincipalSymbol_gradNormRpowKernel_apply hα hu_ne ℓ,
      norm_eq_of_mem_sphere u, Real.one_rpow, one_mul]
  have hL_eq : ((d : ℝ) * (2 * Real.pi) ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
      ‖a x‖ ^ p * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖∑ ℓ : Fin d, ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).symm
          (fun j ↦ starRingEnd ℂ (b x j))) ℓ *
          homogPrincipalSymbol (fun z ↦ gradNormRpowKernel d α z ℓ) u.1‖ ^ p
            ∂volume.toSphere = L := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖∑ ℓ : Fin d, ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).symm
            (fun j ↦ starRingEnd ℂ (b x j))) ℓ *
            homogPrincipalSymbol (fun z ↦ gradNormRpowKernel d α z ℓ) u.1‖ ^ p
              ∂volume.toSphere) =
        |gradHomogFourierConst d α| ^ p *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ‖inner ℂ (b x) (u_c u)‖ ^ p ∂volume.toSphere := fun x ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      have hsum_eq : (∑ ℓ : Fin d,
          ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).symm
            (fun j ↦ starRingEnd ℂ (b x j))) ℓ *
            homogPrincipalSymbol (fun z ↦ gradNormRpowKernel d α z ℓ) u.1) =
          (-Complex.I * (gradHomogFourierConst d α : ℂ)) * inner ℂ (b x) (u_c u) := by
        simp only [PiLp.continuousLinearEquiv_symm_apply, hcoord_sym, u_c,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simp only [starRingEnd_apply, Pi.star_apply]
        ring
      rw [hsum_eq, norm_mul, norm_mul, show ‖(-Complex.I : ℂ)‖ = 1 by simp, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    simp_rw [hpt, ← mul_assoc (‖a _‖ ^ p), mul_comm (‖a _‖ ^ p) (|_| ^ p), mul_assoc,
      integral_const_mul]
    dsimp only [L]
    rw [mul_inv, mul_assoc ((d : ℝ))⁻¹, ← mul_assoc (((2 * Real.pi) ^ d)⁻¹), hcp]
    field_simp [hd_pos.ne', (Real.rpow_pos_of_pos Real.pi_pos ((d : ℝ) / 2)).ne']
  exact ⟨hcomp, hws, hsup.trans hL_eq, hinf.trans hL_eq⟩

/-- Closed-form Weyl asymptotics for `gradPowerKernelCLM` when the vector amplitude $b_{\mathbb{R}}$
is real-valued, reducing the spherical integral via the spherical slice Beta formula. -/
theorem gradPowerKernelCLM_weylAsymptotics_real {d : ℕ} [NeZero d] {α : ℝ}
    (hα : -(d : ℝ) < α)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    {b_real : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_cont : Continuous b_real) (hb_supp : HasCompactSupport b_real) :
    let b_c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d) :=
      fun x ↦ WithLp.toLp 2 fun j : Fin d ↦ (b_real x j : ℂ)
    let hb_c_cont : Continuous b_c :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).symm.continuous.comp
        (continuous_pi fun j ↦ Complex.ofRealCLM.continuous.comp
          ((EuclideanSpace.proj j :
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp hb_cont))
    let hb_c_supp : HasCompactSupport b_c :=
      HasCompactSupport.of_support_subset_isCompact hb_supp.isCompact fun x hx ↦
        subset_tsupport b_real fun hbx0 ↦ hx (by dsimp only [b_c]; rw [hbx0]; ext; simp)
    let T := gradPowerKernelCLM hα ha_cont ha_supp hb_c_cont hb_c_supp
    let p := (d : ℝ) / ((d : ℝ) + α)
    let L := gradHomogConst d α *
      (Real.Gamma ((p + 1) / 2) * Real.Gamma ((d : ℝ) / 2) /
        (√Real.pi * Real.Gamma (((d : ℝ) + p) / 2))) *
      ∫ x : EuclideanSpace ℝ (Fin d), ‖a x‖ ^ p * ‖b_real x‖ ^ p
    IsCompactOperator T ∧ T.MemWeakSchatten p ∧
      T.limsupWeakSchatten p ^ p = L ∧ T.liminfWeakSchatten p ^ p = L := by
  intro b_c hb_c_cont hb_c_supp T p L
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : 0 < p := div_pos hd_pos (by linarith)
  obtain ⟨hcomp, hws, hsup, hinf⟩ :=
    gradPowerKernelCLM_weylAsymptotics hα ha_cont ha_supp hb_c_cont hb_c_supp
  have hinner_norm : ∀ (x : EuclideanSpace ℝ (Fin d))
      (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      ‖inner ℂ (b_c x) (WithLp.toLp 2 fun j : Fin d ↦ (u.1 j : ℂ))‖ =
        |inner ℝ (b_real x) u.1| := fun x u ↦ by
    have hc : inner ℂ (b_c x) (WithLp.toLp 2 fun j : Fin d ↦ (u.1 j : ℂ)) =
        ((inner ℝ (b_real x) u.1 : ℝ) : ℂ) := by
      simp only [b_c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      push_cast
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hc, Complex.norm_real, Real.norm_eq_abs]
  have hsph : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖inner ℂ (b_c x) (WithLp.toLp 2 fun j : Fin d ↦ (u.1 j : ℂ))‖ ^ p ∂volume.toSphere) =
      (2 * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma ((p + 1) / 2) /
        Real.Gamma (((d : ℝ) + p) / 2)) * ‖b_real x‖ ^ p := fun x ↦ by
    simp_rw [hinner_norm]
    exact integral_toSphere_abs_inner_rpow hp_pos (b_real x)
  have hL_eq : gradHomogConst d α *
      (Real.Gamma ((d : ℝ) / 2 + 1) / (Real.pi ^ ((d : ℝ) / 2) * (d : ℝ))) *
      (∫ x : EuclideanSpace ℝ (Fin d), ‖a x‖ ^ p *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖inner ℂ (b_c x) (WithLp.toLp 2 fun j : Fin d ↦ (u.1 j : ℂ))‖ ^ p
            ∂volume.toSphere) = L := by
    simp_rw [hsph, ← mul_assoc (‖a _‖ ^ p), mul_comm (‖a _‖ ^ p), mul_assoc, integral_const_mul]
    dsimp only [L]
    rw [Real.Gamma_add_one (by positivity : (d : ℝ) / 2 ≠ 0),
      show Real.pi ^ ((d : ℝ) / 2) = Real.pi ^ (((d : ℝ) - 1) / 2) * √Real.pi by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring]
    field_simp [hd_pos.ne', (Real.rpow_pos_of_pos Real.pi_pos (((d : ℝ) - 1) / 2)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < ((d : ℝ) + p) / 2)).ne']
  exact ⟨hcomp, hws, hsup.trans hL_eq, hinf.trans hL_eq⟩

end KernelWeylExamples

section BesselMultiplier

/-- The Bessel multiplier symbol $\eta \mapsto (1 + 4\pi^2\|\eta\|^2)^{-\tau/2} I$ lies in
$L^\infty$. -/
theorem memLp_besselOpSymbol (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦
      (((1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2) ^ (-τ / 2) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ))
      ∞ volume :=
  memLp_top_of_bound
    (((Complex.ofRealCLM.continuous.comp
        ((continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).rpow_const
          fun η ↦ Or.inl (by
            simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
            have h0 : (0 : ℝ) ≤ 4 * Real.pi ^ 2 * ‖η‖ ^ 2 := by positivity
            linarith))).smul
        continuous_const).aestronglyMeasurable)
    1 (.of_forall fun η ↦ by
      rw [norm_smul, show (1 : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.id ℂ ℂ from rfl,
        ContinuousLinearMap.norm_id, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hge1 : 1 ≤ 1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2 := by
        have h0 : 0 ≤ 4 * Real.pi ^ 2 * ‖η‖ ^ 2 := by positivity
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith))

private lemma tendsto_besselOpSymbol_asymp (d : ℕ) (τ : ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let X : E → ℂ →L[ℂ] ℂ :=
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-τ / 2) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)
    let X_inf : E → ℂ →L[ℂ] ℂ :=
      fun ξ ↦ ((‖ξ‖ ^ (-τ) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)
    Tendsto (fun ξ : E ↦ ‖X ξ - X_inf ξ‖ * ‖ξ‖ ^ τ) (Bornology.cobounded _) (𝓝 0) := by
  intro E X X_inf
  have hinv_sq :
      Tendsto (fun ξ : E ↦ (‖ξ‖ ^ 2)⁻¹) (Bornology.cobounded _) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cobounded_atTop (E := E)))
  have ht_lim : Tendsto (fun ξ : E ↦ |(1 + (‖ξ‖ ^ 2)⁻¹) ^ (-τ / 2) - 1|)
      (Bornology.cobounded _) (𝓝 0) := by
    have hbase : Tendsto (fun ξ : E ↦ 1 + (‖ξ‖ ^ 2)⁻¹) (Bornology.cobounded _) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv_sq
    rw [add_zero] at hbase
    have hrpow := ((Real.continuousAt_rpow_const 1 (-τ / 2) (Or.inl one_ne_zero)).tendsto.comp
      hbase).sub_const 1
    rw [Real.one_rpow, sub_self] at hrpow
    have habs := continuous_abs.continuousAt.tendsto.comp hrpow
    rw [abs_zero] at habs
    exact habs
  refine ht_lim.congr' ?_
  filter_upwards [Filter.hasBasis_cobounded_norm.eventually_iff.mpr
    ⟨1, trivial, fun ξ (hξ : 1 ≤ ‖ξ‖) ↦ hξ⟩] with ξ hξ
  have hξ_pos : 0 < ‖ξ‖ := zero_lt_one.trans_le hξ
  have hsq_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hξ_pos
  have hdiff : X ξ - X_inf ξ =
      ((((1 + ‖ξ‖ ^ 2) ^ (-τ / 2) - ‖ξ‖ ^ (-τ)) : ℝ) : ℂ) •
        (1 : ℂ →L[ℂ] ℂ) := by
    ext1; simp [X, X_inf, sub_smul]
  rw [hdiff, norm_smul, show (1 : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.id ℂ ℂ from rfl,
    ContinuousLinearMap.norm_id, mul_one,
    Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos (Real.rpow_pos_of_pos hξ_pos τ),
    ← abs_mul, sub_mul, ← Real.rpow_add hξ_pos, neg_add_cancel, Real.rpow_zero]
  congr 2; symm
  calc (1 + ‖ξ‖ ^ 2) ^ (-τ / 2) * ‖ξ‖ ^ τ
      = (1 + ‖ξ‖ ^ 2) ^ (-τ / 2) * ((‖ξ‖ ^ 2) ^ (τ / 2)) := by
        congr 1
        rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hξ_pos.le]
        congr 1; push_cast; ring
    _ = (1 + ‖ξ‖ ^ 2) ^ (-τ / 2) * ((‖ξ‖ ^ 2)⁻¹) ^ (-τ / 2) := by
        congr 1
        rw [Real.inv_rpow hsq_pos.le, neg_div, ← Real.rpow_neg hsq_pos.le, neg_neg]
    _ = ((1 + ‖ξ‖ ^ 2) * (‖ξ‖ ^ 2)⁻¹) ^ (-τ / 2) :=
        (Real.mul_rpow (by positivity) (by positivity)).symm
    _ = (1 + (‖ξ‖ ^ 2)⁻¹) ^ (-τ / 2) := by
        congr 1; field_simp [hξ_pos.ne']; ring

/-- Weak-Schatten Weyl asymptotics for Bessel-bordered multipliers: for every $d \ge 1$,
$\tau > 0$ ($p = d / \tau$), and continuous compactly supported $a \neq 0$, the Bessel-bordered
multiplier $M_a \circ T_{(1 + 4\pi^2\|\cdot\|^2)^{-\tau/2}} \circ M_a$ belongs to
$\mathcal{S}_{p, \infty} \setminus \mathcal{S}_{p, \infty}^0$ with strictly positive asymptotic
weak Schatten functional. -/
theorem besselMultiplier_weylAsymptotics {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    {a : EuclideanSpace ℝ (Fin d) → ℂ} (ha_cont : Continuous a)
    (ha_supp : HasCompactSupport a) (ha_ne : a ≠ 0) :
    let E := EuclideanSpace ℝ (Fin d)
    let bA := CompactlySupportedContinuousMap.toBoundedContinuousFunction
      ⟨⟨fun x : E ↦ a x • (1 : ℂ →L[ℂ] ℂ), ha_cont.smul continuous_const⟩,
        HasCompactSupport.comp_left (f := a) (g := fun c : ℂ ↦ c • (1 : ℂ →L[ℂ] ℂ))
          ha_supp (zero_smul ℂ (1 : ℂ →L[ℂ] ℂ))⟩
    let M_a := bA.mulLp volume 2 ENNReal.ofNat_ne_top
    let T := M_a ∘L operatorFourierMultiplierCLM ((memLp_besselOpSymbol d hτ).toLp _) ∘L M_a
    let p := (d : ℝ) / τ
    T.MemWeakSchatten p ∧ ¬ T.MemWeakSchattenZero p ∧
      T.limsupWeakSchatten p ^ p =
        (Real.pi ^ ((d : ℝ) / 2) / ((2 * Real.pi) ^ d * Real.Gamma ((d : ℝ) / 2 + 1))) *
          ∫ x : E, ‖a x‖ ^ (2 * p) ∧
      T.liminfWeakSchatten p ^ p =
        (Real.pi ^ ((d : ℝ) / 2) / ((2 * Real.pi) ^ d * Real.Gamma ((d : ℝ) / 2 + 1))) *
          ∫ x : E, ‖a x‖ ^ (2 * p) ∧
      0 < T.limsupWeakSchatten p ^ p := by
  intro E bA M_a T p
  -- Step 1: verify smoothness, homogeneity, and cobounded asymptotics of the Bessel symbol.
  let A : E → ℂ →L[ℂ] ℂ := fun x ↦ a x • (1 : ℂ →L[ℂ] ℂ)
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr (NeZero.pos d)) hτ
  have hA_cont : Continuous A := ha_cont.smul continuous_const
  have hA_supp : HasCompactSupport A :=
    HasCompactSupport.comp_left (f := a) (g := fun c : ℂ ↦ c • (1 : ℂ →L[ℂ] ℂ))
      ha_supp (zero_smul ℂ (1 : ℂ →L[ℂ] ℂ))
  let X : E → ℂ →L[ℂ] ℂ :=
    fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-τ / 2) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  let X_inf : E → ℂ →L[ℂ] ℂ :=
    fun ξ ↦ ((‖ξ‖ ^ (-τ) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  have hm_eq :
      (fun η : E ↦
        (((1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2) ^ (-τ / 2) : ℝ) : ℂ) •
          (1 : ℂ →L[ℂ] ℂ)) =
      fun η ↦ X ((2 * Real.pi) • η) := by
    ext1 η
    have hsq : ‖(2 * Real.pi) • η‖ ^ 2 = 4 * Real.pi ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, mul_pow]; ring
    simp [X, hsq]
  have hX_lp : MemLp (fun η ↦ X ((2 * Real.pi) • η)) ∞ volume :=
    hm_eq ▸ memLp_besselOpSymbol d hτ
  have hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : E)}ᶜ :=
    (contDiffOn_norm_rpow_complex (d := d) (-τ)).smul contDiffOn_const
  have hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ :=
    fun t ht ξ _ ↦ by
      ext1; simp only [X_inf, smul_apply, norm_smul,
        Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _), Complex.ofReal_mul,
        Complex.real_smul, smul_eq_mul]; ring
  have hX_asymp := tendsto_besselOpSymbol_asymp d τ
  -- Step 2: match `T` with `weylAsymptotics_operatorHomog` using `hbA_eq`.
  have hbA_eq : bA = compactSupportToBCF hA_cont hA_supp := by
    ext x
    simp [bA, A, compactSupportToBCF_apply]
  have hT_eq : T =
      (compactSupportToBCF hA_cont hA_supp).mulLp volume 2 ENNReal.ofNat_ne_top ∘L
        operatorFourierMultiplierCLM (hX_lp.toLp (fun η ↦ X ((2 * Real.pi) • η))) ∘L
        (compactSupportToBCF hA_cont hA_supp).mulLp volume 2 ENNReal.ofNat_ne_top := by
    dsimp only [T, M_a]
    have hLp : (memLp_besselOpSymbol d hτ).toLp _ =
        hX_lp.toLp (fun η ↦ X ((2 * Real.pi) • η)) := by
      refine Lp.ext (Filter.EventuallyEq.trans (memLp_besselOpSymbol d hτ).coeFn_toLp ?_)
      filter_upwards [hX_lp.coeFn_toLp] with η hη
      rw [hη, congrFun hm_eq η]
    rw [hbA_eq, hLp]
  obtain ⟨hmem, hsup, hinf, _⟩ :=
    weylAsymptotics_operatorHomog hτ hA_cont hA_supp hA_cont hA_supp X X_inf hX_lp hX_cd hX_hom
      hX_asymp
  rw [← hT_eq] at hmem hsup hinf
  -- Step 3: evaluate the superlevel volume integral for the principal symbol `X_inf`.
  let Q_inf : E → E → ℂ →ₗ[ℂ] ℂ :=
    fun x ξ ↦ ((A x ∘L X_inf ξ ∘L A x : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ)
  have hvol_x : ∀ x : E, (∑ j : Fin (Module.finrank ℂ ℂ),
      volume.real {ξ : E | (Q_inf x ξ).singularValues j > 1}) =
      (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) *
        ‖a x‖ ^ (2 * p) := fun x ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ volume.real {ξ : E |
      (Q_inf x ξ).singularValues k > 1}) (Module.finrank ℂ ℂ),
      Module.finrank_self, Finset.sum_range_one]
    have hsv_eq : ∀ {ξ : E}, ξ ≠ 0 →
        (Q_inf x ξ).singularValues 0 = ‖a x‖ ^ 2 * ‖ξ‖ ^ (-τ) := fun {ξ} _ ↦ by
      dsimp only [Q_inf]
      rw [singularValues_zero_domain_complex]
      simp only [comp_apply, A, X_inf, smul_apply,
        show (1 : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.id ℂ ℂ from rfl,
        ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_one]
      ring
    have h0_null : volume ({(0 : E)} : Set E) = 0 := measure_singleton 0
    have hset_eq : ({ξ : E | (Q_inf x ξ).singularValues 0 > 1} \ {0}) =
        ({ξ : E | ‖a x‖ ^ 2 * ‖ξ‖ ^ (-τ) > 1} \ {0}) := by
      ext ξ; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, gt_iff_lt]
      exact and_congr_left fun hξ ↦ by rw [hsv_eq hξ]
    rw [measureReal_def, ← measure_sdiff_null h0_null, hset_eq, measure_sdiff_null h0_null]
    by_cases hax : a x = 0
    · simp [hax, not_lt_of_gt zero_lt_one, Real.zero_rpow (by positivity : 2 * p ≠ 0)]
    · rw [volume_rpow_neg_gt_one (sq_pos_of_pos (norm_pos_iff.mpr hax)) hτ,
        ENNReal.toReal_ofReal (by
          have := Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2 + 1); positivity),
        ← Real.rpow_natCast ‖a x‖ 2, ← Real.rpow_mul (norm_nonneg _),
        Nat.cast_ofNat, mul_comm]
  have hint_eq : (2 * Real.pi) ^ (-d : ℤ) * ∫ x : E, ∑ j : Fin (Module.finrank ℂ ℂ),
      volume.real {ξ : E | (Q_inf x ξ).singularValues j > 1} =
      (Real.pi ^ ((d : ℝ) / 2) / ((2 * Real.pi) ^ d * Real.Gamma ((d : ℝ) / 2 + 1))) *
        ∫ x : E, ‖a x‖ ^ (2 * p) := by
    simp_rw [hvol_x, integral_const_mul, zpow_neg, zpow_natCast]; ring
  have hsup' : T.limsupWeakSchatten p ^ p =
      (Real.pi ^ ((d : ℝ) / 2) / ((2 * Real.pi) ^ d * Real.Gamma ((d : ℝ) / 2 + 1))) *
        ∫ x : E, ‖a x‖ ^ (2 * p) := hsup.trans hint_eq
  have hinf' : T.liminfWeakSchatten p ^ p =
      (Real.pi ^ ((d : ℝ) / 2) / ((2 * Real.pi) ^ d * Real.Gamma ((d : ℝ) / 2 + 1))) *
        ∫ x : E, ‖a x‖ ^ (2 * p) := hinf.trans hint_eq
  -- Step 4: deduce strict positivity of the Weyl limit and exclude `MemWeakSchattenZero`.
  have hpos_int : 0 < ∫ x : E, ‖a x‖ ^ (2 * p) := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, a x₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact ha_ne (funext h0)
    have hf_cont : Continuous (fun x : E ↦ ‖a x‖ ^ (2 * p)) :=
      (continuous_norm.comp ha_cont).rpow_const fun _ ↦ Or.inr (by positivity)
    exact integral_pos_of_integrable_nonneg_ne_zero hf_cont
      (hf_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (f := a) (g := fun z : ℂ ↦ ‖z‖ ^ (2 * p))
          ha_supp (by simp [Real.zero_rpow (by positivity : 2 * p ≠ 0)])))
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx₀) _).ne'
  have hpos_lim : 0 < T.limsupWeakSchatten p ^ p := by
    rw [hsup']
    have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hnot_zero : ¬ T.MemWeakSchattenZero p := fun hz ↦ by
    have h0 : T.limsupWeakSchatten p ^ p = 0 := by
      rw [ContinuousLinearMap.limsupWeakSchatten_def, hz.limsupWeakSchattenENorm_eq_zero,
        ENNReal.toReal_zero, Real.zero_rpow hp_pos.ne']
    linarith
  exact ⟨hmem, hnot_zero, hsup', hinf', hpos_lim⟩

end BesselMultiplier

end PaperLib.Analysis.OperatorIdeal

end
