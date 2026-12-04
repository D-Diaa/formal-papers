module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesMorrey
public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
import TauCeti.Analysis.Complex.Pompeiu.Holder.Gain
import TauCeti.Analysis.Calculus.BumpFunction.HolderApproximation
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Beurling Operator on `W^{1,2}(ℂ)` and Scale-Invariant Hölder Bounds

This module establishes the two global Beurling-transform tools needed for localized Whitney-square
Beltrami estimates:

1. **`beurlingL2` on `W^{1,2}(ℂ)`**: using density of test functions in `W^{1,2}(ℂ)`
   (`TauCeti.W1p.denseRange_ofTestFunctionₗ_top`) and `B bar∂ = ∂` on Schwartz functions, every
   complex-valued function `w ∈ W^{1,2}(ℂ)` satisfies `beurlingL2 ℂ (bar∂ w) = ∂ w` in `L²(ℂ)`.
2. **Scale-invariant `L^∞` bound for `beurlingL2` on compactly supported Hölder functions**:
   rescaling the Cauchy transform by `z = z₀ + r • u`, applying the fixed unit-disc Schauder gain
   (`TauCeti.exists_contDiffOn_holderOnWith_fderiv_pi_inv_smul_integral_sub_inv_smul`) to smooth
   Hölder approximations, and passing to the `L²` limit yields a scale-invariant `L^∞` bound on
   `closedBall z₀ (2 * r)`.
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace ComplexConjugate
open scoped ENNReal NNReal Topology Distributions ContDiff InnerProductSpace

namespace Complex

/-! ### 1. Weak Product Rule and the Beurling Operator on `W^{1,2}(ℂ)` -/

section BeurlingW12

/-- Multiplying a weakly differentiable complex-valued function on `ℂ` by a smooth real-valued
function yields a weakly differentiable function with the Leibniz-rule weak derivative. -/
theorem hasWeakFDerivOn_smul_of_contDiff {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {u : ℂ → ℂ} {Du : ℂ → ℂ →L[ℝ] ℂ}
    (hu : TauCeti.HasWeakFDerivOn volume ⊤ u Du) :
    TauCeti.HasWeakFDerivOn volume ⊤ (fun z ↦ χ z • u z)
      (fun z ↦ (fderiv ℝ χ z).smulRight (u z) + χ z • Du z) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hχ_cont : Continuous χ := hχ.continuous
  have hχ_diff : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hχ_fderiv_cont : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hu_loc : LocallyIntegrableOn u ((⊤ : Opens ℂ) : Set ℂ) volume := hu.locallyIntegrableOn
  have hDu_loc : LocallyIntegrableOn (fun z ↦ Du z v) ((⊤ : Opens ℂ) : Set ℂ) volume :=
    (hu.hasWeakLineDerivOn v).locallyIntegrableOn_deriv
  have h1_loc : LocallyIntegrableOn (fun z ↦ χ z • u z) ((⊤ : Opens ℂ) : Set ℂ) volume := by
    rw [Opens.coe_top, locallyIntegrableOn_univ] at hu_loc ⊢
    exact hu_loc.continuous_smul hχ_cont
  have h2_loc : LocallyIntegrableOn
      (fun z ↦ ((fderiv ℝ χ z).smulRight (u z) + χ z • Du z) v)
      ((⊤ : Opens ℂ) : Set ℂ) volume := by
    rw [Opens.coe_top, locallyIntegrableOn_univ] at hu_loc hDu_loc ⊢
    have ha : LocallyIntegrable (fun z ↦ (fderiv ℝ χ z v) • u z) volume :=
      hu_loc.continuous_smul ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hχ_fderiv_cont)
    have hb : LocallyIntegrable (fun z ↦ χ z • Du z v) volume :=
      hDu_loc.continuous_smul hχ_cont
    exact (ha.add hb).congr (Eventually.of_forall fun z ↦ by
      simp [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply])
  rw [TauCeti.hasWeakLineDerivOn_iff h1_loc h2_loc]
  intro φ hφ hφc _
  have hψ_smooth : ContDiff ℝ ∞ (fun z ↦ χ z * φ z) := hχ.mul hφ
  have hψ_cpt : HasCompactSupport (fun z ↦ χ z * φ z) := hφc.mul_left
  let ψ : 𝓓((⊤ : Opens ℂ), ℝ) := ⟨fun z ↦ χ z * φ z, hψ_smooth, hψ_cpt, subset_univ _⟩
  let φ_tf : 𝓓((⊤ : Opens ℂ), ℝ) := ⟨φ, hφ, hφc, subset_univ _⟩
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hprod_ld : ∀ z : ℂ,
      lineDeriv ℝ (ψ : ℂ → ℝ) z v =
        lineDeriv ℝ χ z v * φ z + χ z * lineDeriv ℝ φ z v := by
    intro z
    have h1 : HasFDerivAt χ (fderiv ℝ χ z) z := (hχ_diff z).hasFDerivAt
    have h2 : HasFDerivAt φ (fderiv ℝ φ z) z := (hφ_diff z).hasFDerivAt
    have hm : HasFDerivAt (fun w ↦ χ w * φ w) (χ z • fderiv ℝ φ z + φ z • fderiv ℝ χ z) z :=
      h1.mul h2
    have hldψ : lineDeriv ℝ (ψ : ℂ → ℝ) z v = (χ z • fderiv ℝ φ z + φ z • fderiv ℝ χ z) v :=
      (hm.hasLineDerivAt v).lineDeriv
    have hldχ : lineDeriv ℝ χ z v = fderiv ℝ χ z v := (h1.hasLineDerivAt v).lineDeriv
    have hldφ : lineDeriv ℝ φ z v = fderiv ℝ φ z v := (h2.hasLineDerivAt v).lineDeriv
    rw [hldψ, hldχ, hldφ, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hweak_ψ : ∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z v • u z = -∫ z, (ψ : ℂ → ℝ) z • Du z v :=
    (hu.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hint_a : Integrable (fun z ↦ (lineDeriv ℝ χ z v * φ z) • u z) volume := by
    have hloc_a : LocallyIntegrableOn (fun z ↦ lineDeriv ℝ χ z v • u z)
        ((⊤ : Opens ℂ) : Set ℂ) volume := by
      rw [Opens.coe_top, locallyIntegrableOn_univ] at hu_loc ⊢
      have hld_eq : ∀ z, lineDeriv ℝ χ z v = fderiv ℝ χ z v :=
        fun z ↦ ((hχ_diff z).hasFDerivAt.hasLineDerivAt v).lineDeriv
      simp_rw [hld_eq]
      exact hu_loc.continuous_smul
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hχ_fderiv_cont)
    have hsmul := φ_tf.integrable_smul hloc_a
    refine hsmul.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [φ_tf]
    rw [mul_comm, mul_smul]
    rfl
  have hint_b : Integrable (fun z ↦ (χ z * lineDeriv ℝ φ z v) • u z) volume := by
    have hsmul := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn h1_loc φ_tf v
    refine hsmul.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [φ_tf]
    rw [mul_comm, mul_smul]
    rfl
  have hint_c : Integrable (fun z ↦ (ψ : ℂ → ℝ) z • Du z v) volume :=
    ψ.integrable_smul hDu_loc
  have hsplit : ∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z v • u z =
      (∫ z, (lineDeriv ℝ χ z v * φ z) • u z) +
        ∫ z, (χ z * lineDeriv ℝ φ z v) • u z := by
    rw [← integral_add hint_a hint_b]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [hprod_ld z, add_smul]
  have hgoal_eq : ∫ z, lineDeriv ℝ φ z v • (χ z • u z) =
      ∫ z, (χ z * lineDeriv ℝ φ z v) • u z :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [mul_comm, mul_smul])
  have hrhs_eq : ∫ z, φ z • ((fderiv ℝ χ z).smulRight (u z) + χ z • Du z) v =
      (∫ z, (lineDeriv ℝ χ z v * φ z) • u z) + ∫ z, (ψ : ℂ → ℝ) z • Du z v := by
    rw [← integral_add hint_a hint_c]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hldχ : lineDeriv ℝ χ z v = fderiv ℝ χ z v :=
      ((hχ_diff z).hasFDerivAt.hasLineDerivAt v).lineDeriv
    simp only [ψ, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_add, hldχ]
    congr 1
    · rw [mul_comm, mul_smul]
    · change φ z • χ z • Du z v = (χ z * φ z) • Du z v
      rw [mul_comm, mul_smul]
  rw [hgoal_eq, hrhs_eq]
  have hsub : ∫ z, (χ z * lineDeriv ℝ φ z v) • u z =
      (∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z v • u z) - ∫ z, (lineDeriv ℝ χ z v * φ z) • u z :=
    eq_sub_of_add_eq' hsplit.symm
  rw [hsub, hweak_ψ]
  abel

private noncomputable def lpEquivOfMeasureEq {μ ν : Measure ℂ} (h : μ = ν) :
    Lp ℂ 2 μ ≃ₗᵢ[ℝ] Lp ℂ 2 ν :=
  h ▸ LinearIsometryEquiv.refl ℝ (Lp ℂ 2 μ)

private lemma coeFn_lpEquivOfMeasureEq {μ ν : Measure ℂ} (h : μ = ν) (f : Lp ℂ 2 μ) :
    (lpEquivOfMeasureEq h f : ℂ → ℂ) =ᵐ[ν] (f : ℂ → ℂ) := by
  cases h
  exact EventuallyEq.rfl

private noncomputable def lpTopToVol :
    Lp ℂ 2 (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) →L[ℝ] Lp ℂ 2 (volume : Measure ℂ) :=
  (lpEquivOfMeasureEq
    (by rw [Opens.coe_top, Measure.restrict_univ])).toLinearIsometry.toContinuousLinearMap

private lemma coeFn_lpTopToVol (f : Lp ℂ 2 (volume.restrict ((⊤ : Opens ℂ) : Set ℂ))) :
    (lpTopToVol f : ℂ → ℂ) =ᵐ[volume] (f : ℂ → ℂ) :=
  coeFn_lpEquivOfMeasureEq (by rw [Opens.coe_top, Measure.restrict_univ]) f

private lemma gradient_of_real_eq_two_mul_bar {φ : ℂ → ℝ} (hφ : Differentiable ℝ φ) (z : ℂ) :
    _root_.gradient φ z = 2 * planarWirtingerDerivBar (fun w ↦ (φ w : ℂ)) z := by
  have h1 : fderiv ℝ (fun w ↦ (φ w : ℂ)) z =
      Complex.ofRealCLM.comp (fderiv ℝ φ z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z (hφ z).hasFDerivAt).fderiv
  have hre : (_root_.gradient φ z).re = fderiv ℝ φ z 1 := by
    rw [← inner_gradient_left (f := φ) (x := z) (y := (1 : ℂ)), Complex.inner]
    simp
  have him : (_root_.gradient φ z).im = fderiv ℝ φ z I := by
    rw [← inner_gradient_left (f := φ) (x := z) (y := I), Complex.inner]
    simp
  rw [planarWirtingerDerivBar_eq_fderiv, h1]
  apply Complex.ext
  · simp [hre]
  · simp [him]

private lemma conj_gradient_of_real_eq_two_mul_dz {φ : ℂ → ℝ} (hφ : Differentiable ℝ φ) (z : ℂ) :
    conj (_root_.gradient φ z) = 2 * planarWirtingerDeriv (fun w ↦ (φ w : ℂ)) z := by
  have h1 : fderiv ℝ (fun w ↦ (φ w : ℂ)) z =
      Complex.ofRealCLM.comp (fderiv ℝ φ z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z (hφ z).hasFDerivAt).fderiv
  have hre : (_root_.gradient φ z).re = fderiv ℝ φ z 1 := by
    rw [← inner_gradient_left (f := φ) (x := z) (y := (1 : ℂ)), Complex.inner]
    simp
  have him : (_root_.gradient φ z).im = fderiv ℝ φ z I := by
    rw [← inner_gradient_left (f := φ) (x := z) (y := I), Complex.inner]
    simp
  rw [planarWirtingerDeriv_eq_fderiv, h1]
  apply Complex.ext
  · simp [hre]
  · simp [him]

/-- On the real-valued Sobolev space `W^{1,2}(ℂ)`, the `L²` Beurling operator sends the weak
gradient `∇ u` to its pointwise complex conjugate `conj (∇ u)`. -/
private theorem beurlingL2_gradient_eq_conj (u : TauCeti.W1p (volume : Measure ℂ) ⊤ 2) :
    TauCeti.beurlingL2 ℂ (lpTopToVol (TauCeti.W1p.gradient u)) =
      (Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℂ))
        (lpTopToVol (TauCeti.W1p.gradient u)) := by
  let L₁ : TauCeti.W1p (volume : Measure ℂ) ⊤ 2 →L[ℝ] Lp ℂ 2 (volume : Measure ℂ) :=
    ((TauCeti.beurlingL2 ℂ).restrictScalars ℝ).comp (lpTopToVol.comp TauCeti.W1p.gradientL)
  let L₂ : TauCeti.W1p (volume : Measure ℂ) ⊤ 2 →L[ℝ] Lp ℂ 2 (volume : Measure ℂ) :=
    (Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℂ)).comp
      (lpTopToVol.comp TauCeti.W1p.gradientL)
  suffices h : (L₁ : TauCeti.W1p (volume : Measure ℂ) ⊤ 2 → Lp ℂ 2 (volume : Measure ℂ)) = L₂ by
    have hu := congrFun h u
    simpa only [L₁, L₂, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', TauCeti.W1p.gradientL_apply] using hu
  refine (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℂ)) (p := 2)
    ENNReal.ofNat_ne_top).equalizer L₁.continuous L₂.continuous ?_
  funext φ
  have hφ_diff : Differentiable ℝ (φ : ℂ → ℝ) := φ.contDiff.differentiable (by simp)
  let Φ : SchwartzMap ℂ ℂ :=
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hΦ_coe : (Φ : ℂ → ℂ) = fun w ↦ (φ w : ℂ) :=
    funext fun w ↦ HasCompactSupport.toSchwartzMap_toFun _ _ w
  have hgrad_ae :
      (lpTopToVol (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) : ℂ → ℂ)
        =ᵐ[volume] _root_.gradient (φ : ℂ → ℝ) :=
    (coeFn_lpTopToVol _).trans (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae φ)
  have hbar_eq :
      lpTopToVol (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =
        (2 : ℂ) • (SchwartzMap.conjWirtingerDerivCLM ℂ Φ).toLp 2 (volume : Measure ℂ) := by
    apply Lp.ext
    filter_upwards [hgrad_ae,
      Lp.coeFn_smul (2 : ℂ) ((SchwartzMap.conjWirtingerDerivCLM ℂ Φ).toLp 2 volume),
      (SchwartzMap.conjWirtingerDerivCLM ℂ Φ).coeFn_toLp 2 volume] with z h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, SchwartzMap.conjWirtingerDerivCLM_apply, hΦ_coe, smul_eq_mul]
    exact gradient_of_real_eq_two_mul_bar hφ_diff z
  have hdz_eq :
      (Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℂ))
        (lpTopToVol (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ))) =
        (2 : ℂ) • (SchwartzMap.wirtingerDerivCLM ℂ Φ).toLp 2 (volume : Measure ℂ) := by
    apply Lp.ext
    filter_upwards [
      ContinuousLinearMap.coeFn_compLpL Complex.conjCLE.toContinuousLinearMap
        (lpTopToVol (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ))),
      hgrad_ae,
      Lp.coeFn_smul (2 : ℂ) ((SchwartzMap.wirtingerDerivCLM ℂ Φ).toLp 2 volume),
      (SchwartzMap.wirtingerDerivCLM ℂ Φ).coeFn_toLp 2 volume] with z h0 h1 h2 h3
    rw [h0, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, h1, h2,
      Pi.smul_apply, h3, SchwartzMap.wirtingerDerivCLM_apply, hΦ_coe, smul_eq_mul]
    exact conj_gradient_of_real_eq_two_mul_dz hφ_diff z
  simp only [Function.comp_apply, L₁, L₂, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', TauCeti.W1p.gradientL_apply]
  rw [hdz_eq, hbar_eq, map_smul, TauCeti.beurlingL2_toLp_conjWirtingerDerivCLM]

/-- **Beurling identity `B (bar∂ w) = ∂ w` on `W^{1,2}(ℂ)`**: if `w : ℂ → ℂ` and `fderiv ℝ w` lie
in `L²(ℂ)` and `w` has weak Fréchet derivative `fderiv ℝ w` on `ℂ`, then `beurlingL2 ℂ` maps the
`L²` class of `planarWirtingerDerivBar w` to the `L²` class of `planarWirtingerDeriv w`. -/
theorem beurlingL2_planarWirtingerDerivBar_eq_planarWirtingerDeriv {w : ℂ → ℂ}
    (hw : MemLp w 2 volume) (hDw : MemLp (fderiv ℝ w) 2 volume)
    (hwk : TauCeti.HasWeakFDerivOn volume ⊤ w (fderiv ℝ w))
    (hbar : MemLp (planarWirtingerDerivBar w) 2 volume)
    (hdz : MemLp (planarWirtingerDeriv w) 2 volume) :
    TauCeti.beurlingL2 ℂ (hbar.toLp (planarWirtingerDerivBar w)) =
      hdz.toLp (planarWirtingerDeriv w) := by
  have hμ : volume.restrict ((⊤ : Opens ℂ) : Set ℂ) = (volume : Measure ℂ) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hw_re : MemLp (fun z ↦ (w z).re) 2 (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) := by
    rw [hμ]
    exact Complex.reCLM.comp_memLp' hw
  have hw_im : MemLp (fun z ↦ (w z).im) 2 (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) := by
    rw [hμ]
    exact Complex.imCLM.comp_memLp' hw
  have hD_re : MemLp (fun z ↦ Complex.reCLM.comp (fderiv ℝ w z)) 2
      (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) := by
    rw [hμ]
    exact (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp_memLp' hDw
  have hD_im : MemLp (fun z ↦ Complex.imCLM.comp (fderiv ℝ w z)) 2
      (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) := by
    rw [hμ]
    exact (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp_memLp' hDw
  obtain ⟨U, _, hU_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hw_re hD_re (hwk.clm_comp Complex.reCLM)
  obtain ⟨V, _, hV_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hw_im hD_im (hwk.clm_comp Complex.imCLM)
  have hμ_ae : ae (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) = ae (volume : Measure ℂ) := by
    rw [hμ]
  rw [Filter.EventuallyEq, hμ_ae] at hU_grad hV_grad
  set gU : Lp ℂ 2 (volume : Measure ℂ) := lpTopToVol (TauCeti.W1p.gradient U)
  set gV : Lp ℂ 2 (volume : Measure ℂ) := lpTopToVol (TauCeti.W1p.gradient V)
  have hgU_ae : (gU : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (Complex.reCLM.comp (fderiv ℝ w z)) :=
    (coeFn_lpTopToVol _).trans hU_grad
  have hgV_ae : (gV : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (Complex.imCLM.comp (fderiv ℝ w z)) :=
    (coeFn_lpTopToVol _).trans hV_grad
  have hbar_lp : hbar.toLp (planarWirtingerDerivBar w) = (2 : ℂ)⁻¹ • (gU + I • gV) := by
    apply Lp.ext
    filter_upwards [hbar.coeFn_toLp, Lp.coeFn_smul (2 : ℂ)⁻¹ (gU + I • gV),
      Lp.coeFn_add gU (I • gV), Lp.coeFn_smul I gV, hgU_ae, hgV_ae]
      with z hz hsmul hadd hI hU hV
    rw [hz, hsmul, Pi.smul_apply, hadd, Pi.add_apply, hI, Pi.smul_apply, hU, hV]
    set a := (InnerProductSpace.toDual ℝ ℂ).symm (Complex.reCLM.comp (fderiv ℝ w z))
    set b := (InnerProductSpace.toDual ℝ ℂ).symm (Complex.imCLM.comp (fderiv ℝ w z))
    have ha_re : a.re = (fderiv ℝ w z 1).re := by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℂ)
        (y := Complex.reCLM.comp (fderiv ℝ w z)) (x := (1 : ℂ))
      rw [Complex.inner] at h
      simpa [a] using h
    have ha_im : a.im = (fderiv ℝ w z I).re := by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℂ)
        (y := Complex.reCLM.comp (fderiv ℝ w z)) (x := I)
      rw [Complex.inner] at h
      simpa [a] using h
    have hb_re : b.re = (fderiv ℝ w z 1).im := by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℂ)
        (y := Complex.imCLM.comp (fderiv ℝ w z)) (x := (1 : ℂ))
      rw [Complex.inner] at h
      simpa [b] using h
    have hb_im : b.im = (fderiv ℝ w z I).im := by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℂ)
        (y := Complex.imCLM.comp (fderiv ℝ w z)) (x := I)
      rw [Complex.inner] at h
      simpa [b] using h
    rw [planarWirtingerDerivBar_eq_fderiv, smul_eq_mul, smul_eq_mul]
    congr 1
    apply Complex.ext <;> simp [ha_re, ha_im, hb_re, hb_im]; ring
  let conjLp := Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℂ)
  have hdz_lp : hdz.toLp (planarWirtingerDeriv w) =
      (2 : ℂ)⁻¹ • (conjLp gU + I • conjLp gV) := by
    apply Lp.ext
    filter_upwards [hdz.coeFn_toLp, Lp.coeFn_smul (2 : ℂ)⁻¹ (conjLp gU + I • conjLp gV),
      Lp.coeFn_add (conjLp gU) (I • conjLp gV), Lp.coeFn_smul I (conjLp gV),
      ContinuousLinearMap.coeFn_compLpL Complex.conjCLE.toContinuousLinearMap gU,
      ContinuousLinearMap.coeFn_compLpL Complex.conjCLE.toContinuousLinearMap gV,
      hgU_ae, hgV_ae] with z hz hsmul hadd hI hcU hcV hU hV
    rw [hz, hsmul, Pi.smul_apply, hadd, Pi.add_apply, hI, Pi.smul_apply, hcU, hcV,
      ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.conjCLE_apply, hU, hV]
    set a := (InnerProductSpace.toDual ℝ ℂ).symm (Complex.reCLM.comp (fderiv ℝ w z))
    set b := (InnerProductSpace.toDual ℝ ℂ).symm (Complex.imCLM.comp (fderiv ℝ w z))
    have ha_re : a.re = (fderiv ℝ w z 1).re := by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℂ)
        (y := Complex.reCLM.comp (fderiv ℝ w z)) (x := (1 : ℂ))
      rw [Complex.inner] at h
      simpa [a] using h
    have ha_im : a.im = (fderiv ℝ w z I).re := by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℂ)
        (y := Complex.reCLM.comp (fderiv ℝ w z)) (x := I)
      rw [Complex.inner] at h
      simpa [a] using h
    have hb_re : b.re = (fderiv ℝ w z 1).im := by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℂ)
        (y := Complex.imCLM.comp (fderiv ℝ w z)) (x := (1 : ℂ))
      rw [Complex.inner] at h
      simpa [b] using h
    have hb_im : b.im = (fderiv ℝ w z I).im := by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℂ)
        (y := Complex.imCLM.comp (fderiv ℝ w z)) (x := I)
      rw [Complex.inner] at h
      simpa [b] using h
    rw [planarWirtingerDeriv_eq_fderiv, smul_eq_mul, smul_eq_mul]
    congr 1
    apply Complex.ext <;> simp [ha_re, ha_im, hb_re, hb_im]; ring
  rw [hbar_lp, hdz_lp, map_smul, map_add, map_smul,
    beurlingL2_gradient_eq_conj U, beurlingL2_gradient_eq_conj V]

end BeurlingW12

/-! ### 2. Scale-Invariant `L^∞` Bound for `beurlingL2` on Compactly Supported Hölder Data -/

section ScaleInvariantBeurlingBound

/-- Rescaling identity for the planar Cauchy transform: if `g̃ u = g (z₀ + r * u)` with `r > 0`,
then `cauchyTransform g (z₀ + r * w) = r * cauchyTransform g̃ w`. -/
private lemma cauchyTransform_comp_affine {g : ℂ → ℂ} (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    TauCeti.cauchyTransform g (z₀ + (r : ℂ) * w) =
      (r : ℂ) * TauCeti.cauchyTransform (fun u ↦ g (z₀ + (r : ℂ) * u)) w := by
  rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply, smul_eq_mul, smul_eq_mul]
  have htr : ∫ z : ℂ, (z₀ + (r : ℂ) * w - z)⁻¹ • g z =
      ∫ y : ℂ, ((r : ℂ) * w - y)⁻¹ • g (z₀ + y) := by
    have h := integral_add_left_eq_self (μ := volume)
      (fun z : ℂ ↦ (z₀ + (r : ℂ) * w - z)⁻¹ • g z) z₀
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hsub : z₀ + (r : ℂ) * w - (z₀ + y) = (r : ℂ) * w - y := by ring
    rw [hsub]
  have hsc : ∫ y : ℂ, ((r : ℂ) * w - y)⁻¹ • g (z₀ + y) =
      (r ^ 2 : ℝ) • ∫ u : ℂ, ((r : ℂ) * w - r • u)⁻¹ • g (z₀ + r • u) := by
    have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℂ))
      (fun y : ℂ ↦ ((r : ℂ) * w - y)⁻¹ • g (z₀ + y)) r (hR := hr.le)
    rw [Complex.finrank_real_complex] at h
    rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
  rw [htr, hsc]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrewrite : ∫ u : ℂ, ((r : ℂ) * w - r • u)⁻¹ • g (z₀ + r • u) =
      (r : ℂ)⁻¹ * ∫ u : ℂ, (w - u)⁻¹ • g (z₀ + (r : ℂ) * u) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [Complex.real_smul, smul_eq_mul, smul_eq_mul]
    have hfac : (r : ℂ) * w - (r : ℂ) * u = (r : ℂ) * (w - u) := by ring
    rw [hfac, mul_inv]
    ring
  rw [hrewrite, Complex.real_smul]
  push_cast
  field_simp [hr_ne]

/-- Scale-invariant `L^∞` bound on `beurlingL2` for compactly supported Hölder functions: there is
a constant `C₀ > 0` depending only on `α ∈ (0, 1)` such that whenever `f : ℂ → ℂ` has support in
`closedBall z₀ r` (`r > 0`) and its rescaling `f̃ u = f (z₀ + r * u)` is `H`-Hölder with exponent
`α` and sup-norm `≤ M`, then `‖beurlingL2 ℂ f z‖ ≤ C₀ * (H + M)` for a.e.
`z ∈ closedBall z₀ (2 * r)`. -/
theorem exists_ae_norm_beurlingL2_le_of_rescaled_holder {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (z₀ : ℂ) {r : ℝ}, 0 < r → ∀ {f : ℂ → ℂ} {H M : ℝ≥0},
        Function.support f ⊆ closedBall z₀ r →
        HolderWith H α (fun u : ℂ ↦ f (z₀ + (r : ℂ) * u)) →
        (∀ u : ℂ, ‖f (z₀ + (r : ℂ) * u)‖ ≤ M) →
        ∀ (hf : MemLp f 2 volume),
          ∀ᵐ z ∂volume, z ∈ closedBall z₀ (2 * r) →
            ‖TauCeti.beurlingL2 ℂ (hf.toLp f) z‖ ≤ C₀ * ((H : ℝ) + M) := by
  obtain ⟨C_g, hC_g⟩ :=
    TauCeti.exists_contDiffOn_holderOnWith_fderiv_pi_inv_smul_integral_sub_inv_smul (F := ℂ)
      hα hα1 (0 : ℂ) (r := 2) (R := 2) (by norm_num) (by norm_num)
  refine ⟨(C_g : ℝ) + 1, by positivity, fun z₀ {r} hr {f H M} hsupp hHold hM hf ↦ ?_⟩
  let ftilde : ℂ → ℂ := fun u ↦ f (z₀ + (r : ℂ) * u)
  have hsupp_tilde : Function.support ftilde ⊆ closedBall 0 1 := by
    intro u hu
    have hmem : z₀ + (r : ℂ) * u ∈ closedBall z₀ r := hsupp hu
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_of_nonneg hr.le] at hmem
    rw [mem_closedBall, dist_zero_right]
    nlinarith
  obtain ⟨gtilde, hgt_smooth, hgt_supp, hgt_hold, hgt_M, hgt_unif⟩ :=
    TauCeti.exists_contDiff_support_subset_holderWith_tendstoUniformly hα hHold hM hsupp_tilde
  let g : ℕ → ℂ → ℂ := fun n z ↦ gtilde n ((z - z₀) / (r : ℂ))
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hg_comp : ∀ n u, g n (z₀ + (r : ℂ) * u) = gtilde n u := fun n u ↦ by
    simp only [g]
    congr 1
    field_simp [hr_ne]
    ring
  have hg_smooth : ∀ n, ContDiff ℝ ∞ (g n) := fun n ↦ by
    have haff : ContDiff ℝ ∞ (fun z : ℂ ↦ (z - z₀) / (r : ℂ)) :=
      (contDiff_id.sub contDiff_const).div_const (r : ℂ)
    exact (hgt_smooth n).comp haff
  have hg_supp : ∀ n, Function.support (g n) ⊆ closedBall z₀ (2 * r) := by
    intro n z hz
    have hmem : (z - z₀) / (r : ℂ) ∈ closedBall (0 : ℂ) (1 + 1) := hgt_supp n hz
    rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_of_nonneg hr.le] at hmem
    rw [mem_closedBall, dist_eq_norm]
    rw [div_le_iff₀ hr] at hmem
    linarith
  have hg_cpt : ∀ n, HasCompactSupport (g n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (2 * r)) (hg_supp n)
  have hg_memLp : ∀ n, MemLp (g n) 2 volume := fun n ↦
    (hg_smooth n).continuous.memLp_of_hasCompactSupport (hg_cpt n)
  have hg_bound : ∀ n, ∀ᵐ z ∂volume, z ∈ closedBall z₀ (2 * r) →
      ‖TauCeti.beurlingL2 ℂ ((hg_memLp n).toLp (g n)) z‖ ≤ C_g * ((H : ℝ) + M) := by
    intro n
    have hgain := hC_g (by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hgt_supp n)
      (hgt_hold n) (hgt_M n)
    have hae_B := (hg_cpt n).wirtingerDeriv_cauchyTransform_ae_eq_beurlingL2 (hg_smooth n)
    filter_upwards [hae_B] with z hBz hz
    rw [← hBz]
    set w : ℂ := (z - z₀) / (r : ℂ)
    have hw_eq : z₀ + (r : ℂ) * w = z := by
      simp only [w]; field_simp [hr_ne]; ring
    have hw_ball : w ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_closedBall, dist_zero_right]
      simp only [w, norm_div, Complex.norm_of_nonneg hr.le]
      rw [div_le_iff₀ hr]; linarith
    have hTg_eq : (fun u : ℂ ↦ TauCeti.cauchyTransform (g n) (z₀ + (r : ℂ) * u)) =
        fun u : ℂ ↦ (r : ℂ) * TauCeti.cauchyTransform (gtilde n) u := by
      funext u
      rw [cauchyTransform_comp_affine z₀ hr u]
      simp only [hg_comp n]
    have hTg_smooth : ContDiff ℝ ∞ (TauCeti.cauchyTransform (g n)) :=
      (hg_cpt n).contDiff_cauchyTransform (hg_smooth n)
    have hTgt_smooth : ContDiff ℝ ∞ (TauCeti.cauchyTransform (gtilde n)) :=
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 + 1))
        (hgt_supp n)).contDiff_cauchyTransform (hgt_smooth n)
    have hfd_lhs : HasFDerivAt (fun u : ℂ ↦ TauCeti.cauchyTransform (g n) (z₀ + (r : ℂ) * u))
        ((fderiv ℝ (TauCeti.cauchyTransform (g n)) z).comp (r • ContinuousLinearMap.id ℝ ℂ)) w := by
      have h1 : HasFDerivAt (fun u : ℂ ↦ z₀ + (r : ℂ) * u)
          (r • ContinuousLinearMap.id ℝ ℂ) w := by
        simpa [Complex.real_smul] using
          (((hasFDerivAt_id w).const_smul r).const_add z₀)
      have h2 : HasFDerivAt (TauCeti.cauchyTransform (g n))
          (fderiv ℝ (TauCeti.cauchyTransform (g n)) z) (z₀ + (r : ℂ) * w) := by
        rw [hw_eq]
        exact (hTg_smooth.differentiable (by simp) z).hasFDerivAt
      exact h2.comp w h1
    have hfd_rhs : HasFDerivAt (fun u : ℂ ↦ (r : ℂ) * TauCeti.cauchyTransform (gtilde n) u)
        (r • fderiv ℝ (TauCeti.cauchyTransform (gtilde n)) w) w := by
      have hfun : (fun u : ℂ ↦ (r : ℂ) * TauCeti.cauchyTransform (gtilde n) u) =
          r • TauCeti.cauchyTransform (gtilde n) :=
        funext fun u ↦ Complex.real_smul.symm
      rw [hfun]
      exact ((hTgt_smooth.differentiable (by simp) w).hasFDerivAt).const_smul r
    rw [hTg_eq] at hfd_lhs
    have hfd_eq : fderiv ℝ (TauCeti.cauchyTransform (g n)) z =
        fderiv ℝ (TauCeti.cauchyTransform (gtilde n)) w := by
      have huniq := hfd_lhs.unique hfd_rhs
      ext v
      have hv := DFunLike.congr_fun huniq v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul] at hv
      exact smul_right_injective ℂ hr.ne' hv
    have hnorm_wirt : ‖TauCeti.wirtingerDeriv (TauCeti.cauchyTransform (g n)) z 1‖ ≤
        ‖fderiv ℝ (TauCeti.cauchyTransform (g n)) z‖ := by
      simpa [norm_one, mul_one] using
        TauCeti.norm_wirtingerDeriv_apply_le (g := TauCeti.cauchyTransform (g n)) (x := z) (1 : ℂ)
    have hgain_w := hgain.2.2.1 w hw_ball
    have hT_eq : TauCeti.cauchyTransform (gtilde n) =
        fun u ↦ (Real.pi : ℂ)⁻¹ • ∫ y, (u - y)⁻¹ • gtilde n y :=
      funext fun u ↦ TauCeti.cauchyTransform_apply (gtilde n) u
    rw [hfd_eq, hT_eq] at hnorm_wirt
    exact hnorm_wirt.trans (by simpa [smul_eq_mul] using hgain_w)
  have hg_unif : TendstoUniformly g f atTop := by
    rw [Metric.tendstoUniformly_iff] at hgt_unif ⊢
    intro ε hε
    filter_upwards [hgt_unif ε hε] with n hn z
    have hz_eq : z₀ + (r : ℂ) * ((z - z₀) / (r : ℂ)) = z := by field_simp [hr_ne]; ring
    simpa [g, ftilde, hz_eq] using hn ((z - z₀) / (r : ℂ))
  have hg_L2 : Tendsto (fun n ↦ (hg_memLp n).toLp (g n)) atTop (𝓝 (hf.toLp f)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hvol_pos : 0 < (volume (closedBall z₀ (2 * r))).toReal ^ (1 / 2 : ℝ) + 1 := by positivity
    set δ : ℝ := ε / ((volume (closedBall z₀ (2 * r))).toReal ^ (1 / 2 : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε hvol_pos
    rw [Metric.tendstoUniformly_iff] at hg_unif
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hg_unif δ hδ)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub_ae : (⇑((hg_memLp n).toLp (g n) - hf.toLp f)) =ᵐ[volume] fun z ↦ g n z - f z := by
      filter_upwards [Lp.coeFn_sub ((hg_memLp n).toLp (g n)) (hf.toLp f),
        (hg_memLp n).coeFn_toLp, hf.coeFn_toLp] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hbound_pt : ∀ z : ℂ, ‖g n z - f z‖ ≤
        (closedBall z₀ (2 * r)).indicator (fun _ ↦ δ) z := by
      intro z
      by_cases hz : z ∈ closedBall z₀ (2 * r)
      · rw [indicator_of_mem hz]
        have h := hN n hn z
        rw [dist_comm, dist_eq_norm] at h
        exact h.le
      · rw [indicator_of_notMem hz]
        have hg0 : g n z = 0 := by
          by_contra hne
          exact hz (hg_supp n hne)
        have hf0 : f z = 0 := by
          by_contra hne
          exact hz (closedBall_subset_closedBall (by linarith) (hsupp hne))
        simp [hg0, hf0]
    have heLp : eLpNorm ((hg_memLp n).toLp (g n) - hf.toLp f) 2 volume ≤
        ENNReal.ofReal δ * (volume (closedBall z₀ (2 * r))) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_congr_ae hsub_ae]
      calc eLpNorm (fun z ↦ g n z - f z) 2 volume
          ≤ eLpNorm ((closedBall z₀ (2 * r)).indicator (fun _ ↦ δ)) 2 volume :=
            eLpNorm_mono_real ((hg_memLp n).aestronglyMeasurable.sub hf.aestronglyMeasurable)
              hbound_pt
        _ = ENNReal.ofReal δ * (volume (closedBall z₀ (2 * r))) ^ (1 / 2 : ℝ) := by
            rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet two_ne_zero
              ENNReal.ofNat_ne_top]
            simp [Real.eNorm_eq_ofReal hδ.le]
    have hvol_lt : volume (closedBall z₀ (2 * r)) < (⊤ : ℝ≥0∞) := measure_closedBall_lt_top
    have hrhs_ne :
        ENNReal.ofReal δ * (volume (closedBall z₀ (2 * r))) ^ (1 / 2 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol_lt.ne)
    rw [Lp.norm_def]
    calc (eLpNorm ((hg_memLp n).toLp (g n) - hf.toLp f) 2 volume).toReal
        ≤ (ENNReal.ofReal δ * (volume (closedBall z₀ (2 * r))) ^ (1 / 2 : ℝ)).toReal :=
          ENNReal.toReal_mono hrhs_ne heLp
      _ = δ * (volume (closedBall z₀ (2 * r))).toReal ^ (1 / 2 : ℝ) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_rpow]
      _ < δ * ((volume (closedBall z₀ (2 * r))).toReal ^ (1 / 2 : ℝ) + 1) := by
          exact mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε := div_mul_cancel₀ ε hvol_pos.ne'
  have hB_L2 : Tendsto (fun n ↦ TauCeti.beurlingL2 ℂ ((hg_memLp n).toLp (g n))) atTop
      (𝓝 (TauCeti.beurlingL2 ℂ (hf.toLp f))) :=
    ((TauCeti.beurlingL2 ℂ).continuous.tendsto _).comp hg_L2
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hB_L2).exists_seq_tendsto_ae
  have hall_bound : ∀ᵐ z ∂volume, ∀ n : ℕ, z ∈ closedBall z₀ (2 * r) →
      ‖TauCeti.beurlingL2 ℂ ((hg_memLp (ns n)).toLp (g (ns n))) z‖ ≤ C_g * ((H : ℝ) + M) :=
    ae_all_iff.mpr fun n ↦ hg_bound (ns n)
  filter_upwards [hns_ae, hall_bound] with z hz_lim hz_bd hz_mem
  have hlim_norm : Tendsto
      (fun n ↦ ‖TauCeti.beurlingL2 ℂ ((hg_memLp (ns n)).toLp (g (ns n))) z‖)
      atTop (𝓝 ‖TauCeti.beurlingL2 ℂ (hf.toLp f) z‖) := hz_lim.norm
  have hle_Cg : ‖TauCeti.beurlingL2 ℂ (hf.toLp f) z‖ ≤ C_g * ((H : ℝ) + M) :=
    le_of_tendsto hlim_norm (Eventually.of_forall fun n ↦ hz_bd n hz_mem)
  have hHM_nn : (0 : ℝ) ≤ (H : ℝ) + M := by positivity
  nlinarith

end ScaleInvariantBeurlingBound


end Complex
