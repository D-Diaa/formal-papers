/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicThetaHeight
public import PaperLib.NumberTheory.Automorphic.RankinSelbergConvolution.MirabolicEisenstein
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Geometry.Lie.Exponential.Units.Complex

/-!
# Adelic Epstein–Mirabolic Eisenstein Series: Continuation, Growth, and Residue

For a number field `F`, rank `n ≥ 1`, a factorizable test function `Φ : AdelicFactorizedVec F n`
vanishing at `0` (`Φ 0 = 0`), and a unitary Hecke character `χ : HeckeCharacter F`
(`χ.shift = 0`), this module constructs the meromorphic continuation of the $n$-variable adelic
Epstein–Mirabolic Eisenstein series $E(g, \Phi, \chi, s)$ on all of $\mathbb{C}$ via split
Tate–Mellin unfolding on $F^\times \backslash \mathbb{A}_F^\times \simeq C_F^1 \times
\mathbb{R}_{>0}$ and establishes:

1. **Upper Mellin rapid-decay integrability and Hecke character polar decomposition**:
   `integrableOn_and_upperIntegral_vecTheta_le`, `hasRapidNormDecay_vecTheta`, `heckeNormOneChar`,
   `heckeRadialIm`, `heckeChar_eq_normOne_mul_normPower`, and `heckeNormPow_im_components`.
2. **Split Tate–Mellin continuation and left $(\mathrm{GL}_n(F), \chi^{-1})$-equivariance**:
   `epsteinSeriesConv`, `epsteinSeries`, `epsteinSeries_eq_conv`,
   `epsteinSeries_mul_rationalGLHom`, and `epsteinSeries_mul_scalar`.
3. **Complete pole trichotomy, polynomial moderate growth, and $s = 1$ residue**:
   entirety when $\chi|_{C_F^1} \ne 1$, analyticity off $1 - i\tau / n$ (and on $\mathbb{R}$ when
   $\tau \ne 0$) for $\|\cdot\|^{i\tau}$, meromorphicity and constant residue
   $(\mu_1(C_F^1) / n)\,\widehat{\Phi}(0)$ at $s = 1$ for $\chi = 1$, uniform polynomial bounds in
   `automorphicQuotientHeight`, dominated-convergence cusp-form residue pairing, and non-vacuity.
-/

public noncomputable section

open AutomorphicForm

namespace PaperLib

open Complex Filter MeasureTheory Module _root_.NumberField _root_.NumberField.AdelicTheta.Global
open Set Topology
  TauCeti.GlobalNumberFields GodementJacquet.MellinContinuation
open scoped BigOperators ComplexConjugate ENNReal Matrix MatrixGroups NNReal Real
  _root_.NumberField.AdeleRing _root_.NumberField.AdelicTheta.Global

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.EpsteinSeries

/-! ### 1. Upper Mellin Rapid Decay and Unitary Hecke Character Polar Decomposition -/

section MellinDecayAndHeckePolar

/-- Uniform integrability and polynomial-in-`adelicGLNorm` bound for the upper Mellin integral of
`‖vecTheta Φ g c‖ * ‖c‖ ^ B` over `{c ∈ C_F | 1 ≤ ‖c‖}`. -/
theorem integrableOn_and_upperIntegral_vecTheta_le {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (Φ : AdelicFactorizedVec F n) (B : ℝ) :
    ∃ C > 0, ∃ K : ℕ, ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
      IntegrableOn
        (fun c ↦ ‖vecTheta Φ g c‖ * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ B)
        (upperRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))) (ideleClassHaar F μ₁) ∧
      (∫ c in upperRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)),
          ‖vecTheta Φ g c‖ * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ B ∂(ideleClassHaar F μ₁)) ≤
        C * (adelicGLNorm F n g) ^ K := by
  have : SigmaFinite mulHaarPos := expMeasEquiv.measurableEmbedding.sigmaFinite_map
  let N_nat : ℕ := Nat.ceil (max 0 B) + 1
  obtain ⟨C₀, hC₀_pos, K, hbound⟩ := exists_norm_vecTheta_le_adelicGLNorm_pow Φ N_nat
  let C_out : ℝ := ((μ₁ Set.univ).toReal + 1) * C₀
  refine ⟨C_out, by positivity, K, fun g ↦ ?_⟩
  have hmp_split := measurePreserving_ideleClassSplitEquiv F μ₁
  have hpre : ideleClassSplitEquiv F ⁻¹'
      upperRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)) =
      Set.univ ×ˢ upperRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) := by
    ext ⟨h, x⟩
    rw [Set.mem_preimage, mem_upperRegion_iff, ideleClassNorm_splitEquiv]
    simp
  let C₁ : ℝ := C₀ * (adelicGLNorm F n g) ^ K
  have hmp_exp : MeasurePreserving expMeasEquiv volume mulHaarPos :=
    ⟨expMeasEquiv.measurable, rfl⟩
  have hexp_val (u : ℝ) : (expMeasEquiv u).1 = Real.exp u := rfl
  have hpre_exp : expMeasEquiv ⁻¹' upperRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) =
      Set.Ici (0 : ℝ) := by
    ext u
    rw [Set.mem_preimage, mem_upperRegion_iff, hexp_val]
    simp
  have heq_exp : (fun u : ℝ ↦ ((expMeasEquiv u).1) ^ (-(1 : ℝ))) =
      fun u : ℝ ↦ Real.exp ((-1 : ℝ) * u) := funext fun u ↦ by
    rw [hexp_val, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm]
  have hdom_x : IntegrableOn (fun x : Set.Ioi (0 : ℝ) ↦ C₁ * (x.1) ^ (-(1 : ℝ)))
      (upperRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) mulHaarPos := by
    rw [← hmp_exp.integrableOn_comp_preimage expMeasEquiv.measurableEmbedding, hpre_exp]
    have hi0 : IntegrableOn (fun u : ℝ ↦ Real.exp ((-1 : ℝ) * u)) (Set.Ici 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (-1)).mono_set fun u hu ↦ by
        have h0 : (0 : ℝ) ≤ u := Set.mem_Ici.mp hu
        exact Set.mem_Ioi.mpr (by linarith)
    exact IntegrableOn.congr_fun (hi0.const_mul C₁)
      (fun u _ ↦ by rw [Function.comp_apply, congrFun heq_exp u]) measurableSet_Ici
  have hdom_prod : IntegrableOn
      (fun p : IdeleClassGroup.normOne F × Set.Ioi (0 : ℝ) ↦
        (1 : ℝ) * (C₁ * (p.2.1) ^ (-(1 : ℝ))))
      (Set.univ ×ˢ upperRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) (μ₁.prod mulHaarPos) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (integrable_const (1 : ℝ)).smul_prod hdom_x.integrable
  have hN_meas : Measurable (fun c : IdeleClassGroup (𝓞 F) F ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_ideleClassNorm)).measurable
  have hmeas_f : Measurable (fun p : IdeleClassGroup.normOne F × Set.Ioi (0 : ℝ) ↦
      ‖vecTheta Φ g (ideleClassSplitEquiv F p)‖ *
        ((ideleClassNorm (ideleClassSplitEquiv F p) : ℝ≥0) : ℝ) ^ B) :=
    (((continuous_vecTheta Φ g).norm.measurable.comp (ideleClassSplitEquiv F).measurable)).mul
      ((hN_meas.comp (ideleClassSplitEquiv F).measurable).pow_const B)
  have hexp_le : -(N_nat : ℝ) + B ≤ -1 := by
    have hc : B ≤ (Nat.ceil (max 0 B) : ℝ) := (le_max_right 0 B).trans (Nat.le_ceil _)
    push_cast [N_nat]
    linarith
  have hpt_le : ∀ p ∈ Set.univ ×ˢ upperRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ),
      ‖vecTheta Φ g (ideleClassSplitEquiv F p)‖ *
        ((ideleClassNorm (ideleClassSplitEquiv F p) : ℝ≥0) : ℝ) ^ B ≤
      (1 : ℝ) * (C₁ * (p.2.1) ^ (-(1 : ℝ))) := fun p hp ↦ by
    have hx_ge1 : 1 ≤ p.2.1 := mem_upperRegion_iff.mp hp.2
    have hx_pos : 0 < p.2.1 := p.2.2
    have hN_p := ideleClassNorm_splitEquiv F p
    rw [hN_p, one_mul]
    calc ‖vecTheta Φ g (ideleClassSplitEquiv F p)‖ * (p.2.1) ^ B
        ≤ (C₁ * (p.2.1) ^ (-(N_nat : ℝ))) * (p.2.1) ^ B := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le B)
          have hb := hbound g (ideleClassSplitEquiv F p) (by rwa [hN_p])
          rwa [hN_p] at hb
      _ = C₁ * (p.2.1) ^ (-(N_nat : ℝ) + B) := by rw [mul_assoc, ← Real.rpow_add hx_pos]
      _ ≤ C₁ * (p.2.1) ^ (-(1 : ℝ)) := by
          have := one_le_adelicGLNorm F n g
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx_ge1 hexp_le)
            (by positivity)
  have hi_pull : IntegrableOn (fun p ↦ ‖vecTheta Φ g (ideleClassSplitEquiv F p)‖ *
      ((ideleClassNorm (ideleClassSplitEquiv F p) : ℝ≥0) : ℝ) ^ B)
      (Set.univ ×ˢ upperRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) (μ₁.prod mulHaarPos) :=
    hdom_prod.mono' hmeas_f.aestronglyMeasurable <| by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod
        (measurableSet_upperRegion continuous_subtype_val.measurable))] with p hp
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (coe_ideleClassNorm_pos _).le B))]
      exact hpt_le p hp
  have hi_up : IntegrableOn (fun c ↦ ‖vecTheta Φ g c‖ * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ B)
      (upperRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))) (ideleClassHaar F μ₁) := by
    rw [← hmp_split.integrableOn_comp_preimage (ideleClassSplitEquiv F).measurableEmbedding, hpre]
    exact hi_pull
  refine ⟨hi_up, ?_⟩
  rw [← hmp_split.setIntegral_preimage_emb (ideleClassSplitEquiv F).measurableEmbedding, hpre]
  have hint_rpow :
      (∫ x in upperRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ), (x.1) ^ (-(1 : ℝ)) ∂mulHaarPos) =
        1 := by
    rw [← hmp_exp.setIntegral_preimage_emb expMeasEquiv.measurableEmbedding, hpre_exp,
      setIntegral_congr_fun measurableSet_Ici fun u _ ↦ congrFun heq_exp u,
      setIntegral_congr_set Ioi_ae_eq_Ici.symm,
      integral_exp_mul_Ioi (a := -1) (by norm_num) 0, mul_zero, Real.exp_zero]
    norm_num
  refine (setIntegral_mono_on hi_pull hdom_prod
    (MeasurableSet.univ.prod (measurableSet_upperRegion continuous_subtype_val.measurable))
    hpt_le).trans ?_
  rw [setIntegral_prod_mul (fun _ ↦ (1 : ℝ)) (fun x ↦ C₁ * (x.1) ^ (-(1 : ℝ)))
      Set.univ (upperRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)),
    Measure.restrict_univ, integral_const, smul_eq_mul, mul_one,
    integral_const_mul, hint_rpow, mul_one]
  have hv_eq : μ₁.real Set.univ = (μ₁ Set.univ).toReal := rfl
  rw [hv_eq]
  have hg1 := one_le_adelicGLNorm F n g
  have hC₁_nn : 0 ≤ C₁ := by positivity
  calc (μ₁ Set.univ).toReal * C₁ ≤ ((μ₁ Set.univ).toReal + 1) * C₁ :=
        mul_le_mul_of_nonneg_right (by linarith) hC₁_nn
    _ = C_out * (adelicGLNorm F n g) ^ K := by
        dsimp only [C_out, C₁]
        ring

/-- `vecTheta Φ g` satisfies `HasRapidNormDecay` on `(IdeleClassGroup (𝓞 F) F, ideleClassHaar F μ₁)`
with respect to `c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)`. -/
theorem hasRapidNormDecay_vecTheta {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (Φ : AdelicFactorizedVec F n) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    HasRapidNormDecay (ideleClassHaar F μ₁)
      (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)) (vecTheta Φ g) := by
  rw [hasRapidNormDecay_iff]
  refine ⟨(NNReal.continuous_coe.comp (Units.continuous_val.comp
      continuous_ideleClassNorm)).measurable,
    (continuous_vecTheta Φ g).measurable.aestronglyMeasurable, fun B ↦ ?_⟩
  obtain ⟨_, _, _, hB⟩ := integrableOn_and_upperIntegral_vecTheta_le μ₁ Φ B
  exact (hB g).1

/-- Restriction of a unitary Hecke character `χ` (`χ.shift = 0`) to `C_F¹` as a `Circle`-valued
continuous character `NormOneChar F`. -/
def heckeNormOneChar {F : Type*} [Field F] [NumberField F]
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) : NormOneChar F where
  toFun h := ⟨(χ h.1 : ℂ), mem_sphere_zero_iff_norm.mpr
    ((HeckeCharacter.shift_eq_zero_iff χ).mp hχ h.1)⟩
  map_one' := Circle.ext (by simp)
  map_mul' h₁ h₂ := Circle.ext <| by
    change (χ (h₁ * h₂).1 : ℂ) = (χ h₁.1 : ℂ) * (χ h₂.1 : ℂ)
    rw [Subgroup.coe_mul, map_mul, Units.val_mul]
  continuous_toFun :=
    (Units.continuous_val.comp (χ.continuous.comp continuous_subtype_val)).subtype_mk _

/-- Complex value of `heckeNormOneChar χ hχ h` equals `(χ h.1 : ℂ)`. -/
@[simp]
theorem coe_heckeNormOneChar {F : Type*} [Field F] [NumberField F]
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (h : IdeleClassGroup.normOne F) :
    (heckeNormOneChar χ hχ h : ℂ) = (χ h.1 : ℂ) := by
  unfold heckeNormOneChar
  rfl

private def radialRealChar {F : Type*} [Field F] [NumberField F]
    (χ : HeckeCharacter F) : Multiplicative ℝ →ₜ* ℂˣ where
  toFun u := χ (radialIdeleClassSection F (posRealExp (Multiplicative.toAdd u)))
  map_one' := by rw [toAdd_one, posRealExp_zero, map_one, map_one]
  map_mul' u₁ u₂ := by rw [toAdd_mul, posRealExp_add, map_mul, map_mul]
  continuous_toFun :=
    χ.continuous.comp ((radialIdeleClassSection F).continuous.comp
      (continuous_posRealExp.comp continuous_toAdd))

/-- Imaginary radial frequency `τ_χ : ℝ` of a Hecke character along `radialIdeleClassSection F`. -/
def heckeRadialIm {F : Type*} [Field F] [NumberField F] (χ : HeckeCharacter F) : ℝ :=
  ((TauCeti.existsUnique_eq_expUnitHom_complex (radialRealChar χ)).choose).im

/-- Polar decomposition of any unitary Hecke character `χ` (`χ.shift = 0`) on `C_F`:
`χ(c) = heckeNormOneChar(π₁(c)) · ‖c‖^{i · heckeRadialIm χ}`. -/
theorem heckeChar_eq_normOne_mul_normPower {F : Type*} [Field F] [NumberField F]
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (c : IdeleClassGroup (𝓞 F) F) :
    (χ c : ℂ) = (heckeNormOneChar χ hχ (ideleClassNormOneProj F c) : ℂ) *
      normPower ((ideleClassNorm c : ℝ≥0) : ℝ) (Complex.I * (heckeRadialIm χ : ℂ)) := by
  let z₀ : ℂ := (TauCeti.existsUnique_eq_expUnitHom_complex (radialRealChar χ)).choose
  have hz₀_spec := (TauCeti.existsUnique_eq_expUnitHom_complex (radialRealChar χ)).choose_spec.1
  have hz₀_eval (u : ℝ) :
      (χ (radialIdeleClassSection F (posRealExp u)) : ℂ) = Complex.exp ((u : ℂ) * z₀) := by
    have h := congrArg (fun φ : Multiplicative ℝ →ₜ* ℂˣ ↦ (φ (Multiplicative.ofAdd u) : ℂ)) hz₀_spec
    rw [TauCeti.coe_expUnitHom_complex] at h
    simpa [radialRealChar, z₀] using h
  have hz₀_re : z₀.re = 0 := by
    have hnorm1 : ‖(χ (radialIdeleClassSection F (posRealExp 1)) : ℂ)‖ = 1 :=
      (HeckeCharacter.shift_eq_zero_iff χ).mp hχ _
    rw [hz₀_eval 1, Complex.ofReal_one, one_mul, Complex.norm_exp] at hnorm1
    simpa using congrArg Real.log hnorm1
  have hz₀_eq : z₀ = Complex.I * (heckeRadialIm χ : ℂ) :=
    Complex.ext (by simp [hz₀_re]) (by simp [heckeRadialIm, z₀])
  have hc_decomp : c = (ideleClassNormOneProj F c).1 *
      radialIdeleClassSection F (posRealExp (Real.log ((ideleClassNorm c : ℝ≥0) : ℝ))) := by
    have hexp : posRealExp (Real.log ((ideleClassNorm c : ℝ≥0) : ℝ)) = ideleClassNorm c :=
      Units.ext (NNReal.eq (by rw [coe_posRealExp, Real.exp_log (coe_ideleClassNorm_pos c)]))
    rw [hexp, coe_ideleClassNormOneProj, ModulatedLCAGroup.coe_kerProdEquiv_fst,
      ideleClassModulated_norm, ideleClassModulated_sectionHom, inv_mul_cancel_right]
  conv_lhs => rw [hc_decomp]
  rw [map_mul, Units.val_mul, hz₀_eval, hz₀_eq, normPower_def, mul_comm (Complex.I * _)]
  rfl

/-- For `χ = HeckeCharacter.normPow F (I * τ)`, `heckeNormOneChar` is trivial and
`heckeRadialIm` equals `τ`. -/
theorem heckeNormPow_im_components (F : Type*) [Field F] [NumberField F] (τ : ℝ) :
    (HeckeCharacter.normPow F (Complex.I * (τ : ℂ))).shift = 0 ∧
    heckeNormOneChar (HeckeCharacter.normPow F (Complex.I * (τ : ℂ)))
      (by simp [HeckeCharacter.shift_normPow]) = 1 ∧
    heckeRadialIm (HeckeCharacter.normPow F (Complex.I * (τ : ℂ))) = τ := by
  refine ⟨by simp [HeckeCharacter.shift_normPow], ?_, ?_⟩
  · ext h
    change (HeckeCharacter.normPow F (Complex.I * (τ : ℂ)) h.1 : ℂ) = 1
    rw [HeckeCharacter.normPow_apply, IdeleClassGroup.mem_normOne_iff.mp h.2]
    simp
  · have huniq := (TauCeti.existsUnique_eq_expUnitHom_complex
      (radialRealChar (HeckeCharacter.normPow F (Complex.I * (τ : ℂ))))).choose_spec.2
    have heq : radialRealChar (HeckeCharacter.normPow F (Complex.I * (τ : ℂ))) =
        TauCeti.expUnitHom (Complex.I * (τ : ℂ)) := by
      ext u
      change (HeckeCharacter.normPow F (Complex.I * (τ : ℂ))
        (radialIdeleClassSection F (posRealExp (Multiplicative.toAdd u))) : ℂ) =
        (TauCeti.expUnitHom (Complex.I * (τ : ℂ)) u : ℂ)
      conv_rhs => rw [← ofAdd_toAdd u, TauCeti.coe_expUnitHom_complex]
      rw [HeckeCharacter.normPow_apply, ideleClassNorm_radialIdeleClassSection, coe_posRealExp,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_comm]
    rw [heckeRadialIm, (huniq (Complex.I * (τ : ℂ)) heq).symm]
    simp

end MellinDecayAndHeckePolar

/-! ### 2. Split Tate–Mellin Continuation, Equivariance, Pole Trichotomy, and Residue -/

section EpsteinContinuationAndResidue

/-- Convergent Mellin integral defining $E(g, \Phi, \chi, s)$ on `{s | 1 < s.re}`:
$$E_{\mathrm{conv}}(g, \Phi, \chi, s) = |\det g|_{\mathbb{A}_F}^s
  \int_{C_F} \Theta_\Phi(g, c)\,\chi(c)\,\|c\|^{n s}\,d^\times c.$$ -/
def epsteinSeriesConv {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) (Φ : AdelicFactorizedVec F n)
    (χ : HeckeCharacter F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (s : ℂ) : ℂ :=
  normPower (GodementJacquet.adelicDetNorm F g) s *
    globalZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
      (vecTheta Φ g) (fun c ↦ (χ c : ℂ)) ((n : ℂ) * s)

/-- Definitional formula for `epsteinSeriesConv`. -/
theorem epsteinSeriesConv_def {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) (Φ : AdelicFactorizedVec F n)
    (χ : HeckeCharacter F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (s : ℂ) :
    epsteinSeriesConv μ₁ Φ χ g s =
      normPower (GodementJacquet.adelicDetNorm F g) s *
        globalZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
          (vecTheta Φ g) (fun c ↦ (χ c : ℂ)) ((n : ℂ) * s) := by rfl

/-- Entire upper-Mellin holomorphic part of the adelic Epstein–Mirabolic Eisenstein series. -/
def epsteinHolomorphicPart {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) (Φ : AdelicFactorizedVec F n)
    (χ : HeckeCharacter F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (s : ℂ) : ℂ :=
  normPower (GodementJacquet.adelicDetNorm F g) s *
      upperZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
        (vecTheta Φ g) (fun c ↦ (χ c : ℂ)) ((n : ℂ) * s) +
    normPower (GodementJacquet.adelicDetNorm F g) (s - 1) *
      upperZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
        (vecTheta (vecAdelicFourier Φ) (transposeGL g⁻¹))
        (fun c ↦ (χ c : ℂ)⁻¹) ((n : ℂ) - (n : ℂ) * s)

private def epsteinSeriesRaw {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) (Φ : AdelicFactorizedVec F n)
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (s : ℂ) : ℂ :=
  epsteinHolomorphicPart μ₁ Φ χ g s +
    normPower (GodementJacquet.adelicDetNorm F g) (s - 1) *
      (((μ₁ Set.univ).toReal : ℂ) * vecAdelicFourier Φ 0 *
        normOneCharDelta (heckeNormOneChar χ hχ)) /
      ((n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ))

/-- **Meromorphic Continuation of the $n$-Variable Adelic Epstein–Mirabolic Eisenstein Series**
$E(g, \Phi, \chi, s)$ on all of $\mathbb{C}$ ($n \ge 1$, unitary $\chi$ with
$\chi.\mathrm{shift} = 0$). -/
def epsteinSeries {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) (_hn : 1 ≤ n) (Φ : AdelicFactorizedVec F n)
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (s : ℂ) : ℂ :=
  @ite ℂ ((n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ) = 0 ∧
      heckeNormOneChar χ hχ = 1)
    (Classical.propDecidable _) 0 (epsteinSeriesRaw μ₁ Φ χ hχ g s)

private lemma epsteinSeries_of_not_pole {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) (hn : 1 ≤ n) (Φ : AdelicFactorizedVec F n)
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    {s : ℂ} (h : ¬((n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ) = 0 ∧
      heckeNormOneChar χ hχ = 1)) :
    epsteinSeries μ₁ hn Φ χ hχ g s = epsteinSeriesRaw μ₁ Φ χ hχ g s := by
  unfold epsteinSeries
  split_ifs
  rfl

/-- Explicit polar decomposition of `epsteinSeries` away from its polar locus. -/
theorem epsteinSeries_eq_holomorphicPart_add_polar {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) (hn : 1 ≤ n) (Φ : AdelicFactorizedVec F n)
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    {s : ℂ} (h : ¬((n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ) = 0 ∧
      heckeNormOneChar χ hχ = 1)) :
    epsteinSeries μ₁ hn Φ χ hχ g s =
      epsteinHolomorphicPart μ₁ Φ χ g s +
        normPower (GodementJacquet.adelicDetNorm F g) (s - 1) *
          (((μ₁ Set.univ).toReal : ℂ) * vecAdelicFourier Φ 0 *
            normOneCharDelta (heckeNormOneChar χ hχ)) /
          ((n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ)) :=
  epsteinSeries_of_not_pole μ₁ hn Φ χ hχ g h

private lemma aestronglyMeasurable_heckeChar_inv {F : Type*} [Field F] [NumberField F]
    (μ₁ : Measure (IdeleClassGroup.normOne F)) (χ : HeckeCharacter F) :
    AEStronglyMeasurable (fun c ↦ (χ c : ℂ)⁻¹) (ideleClassHaar F μ₁) :=
  ((Units.continuous_val.comp χ⁻¹.continuous).measurable.aestronglyMeasurable).congr <|
    Eventually.of_forall fun c ↦ Units.val_inv_eq_inv_val (χ c)

/-- Entirety of `epsteinHolomorphicPart` on $\mathbb{C}$. -/
theorem differentiable_epsteinHolomorphicPart {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (Φ : AdelicFactorizedVec F n) (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    Differentiable ℂ (epsteinHolomorphicPart μ₁ Φ χ g) := by
  have hχ_meas : AEStronglyMeasurable (fun c ↦ (χ c : ℂ)) (ideleClassHaar F μ₁) :=
    (Units.continuous_val.comp χ.continuous).measurable.aestronglyMeasurable
  have hχ_inv_meas := aestronglyMeasurable_heckeChar_inv μ₁ χ
  have hχ_bdd (c : IdeleClassGroup (𝓞 F) F) : ‖(χ c : ℂ)‖ ≤ 1 :=
    ((HeckeCharacter.shift_eq_zero_iff χ).mp hχ c).le
  have hχ_inv_bdd (c : IdeleClassGroup (𝓞 F) F) : ‖(χ c : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, (HeckeCharacter.shift_eq_zero_iff χ).mp hχ c, inv_one]
  have hd_np : Differentiable ℂ (normPower (GodementJacquet.adelicDetNorm F g)) :=
    differentiable_normPower _
  have hu₁ : Differentiable ℂ (fun z ↦ normPower (GodementJacquet.adelicDetNorm F g) z *
      upperZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
        (vecTheta Φ g) (fun c ↦ (χ c : ℂ)) ((n : ℂ) * z)) :=
    hd_np.mul ((differentiable_upperZetaIntegral (hasRapidNormDecay_vecTheta μ₁ Φ g)
      hχ_meas hχ_bdd).comp ((differentiable_const (n : ℂ)).mul differentiable_id))
  have hu₂ : Differentiable ℂ (fun z ↦ normPower (GodementJacquet.adelicDetNorm F g) (z - 1) *
      upperZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
        (vecTheta (vecAdelicFourier Φ) (transposeGL g⁻¹))
        (fun c ↦ (χ c : ℂ)⁻¹) ((n : ℂ) - (n : ℂ) * z)) :=
    (hd_np.comp (differentiable_id.sub (differentiable_const 1))).mul
      ((differentiable_upperZetaIntegral
        (hasRapidNormDecay_vecTheta μ₁ (vecAdelicFourier Φ) (transposeGL g⁻¹))
        hχ_inv_meas hχ_inv_bdd).comp
        ((differentiable_const (n : ℂ)).sub
          ((differentiable_const (n : ℂ)).mul differentiable_id)))
  exact hu₁.add hu₂

private lemma analyticAt_epsteinSeriesRaw_of_denom_ne_zero {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (Φ : AdelicFactorizedVec F n) (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {s : ℂ}
    (hs : (n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ) ≠ 0) :
    AnalyticAt ℂ (epsteinSeriesRaw μ₁ Φ χ hχ g) s := by
  have hd_np : Differentiable ℂ (normPower (GodementJacquet.adelicDetNorm F g)) :=
    differentiable_normPower _
  have hpol : AnalyticAt ℂ (fun z ↦
      normPower (GodementJacquet.adelicDetNorm F g) (z - 1) *
        (((μ₁ Set.univ).toReal : ℂ) * vecAdelicFourier Φ 0 *
          normOneCharDelta (heckeNormOneChar χ hχ)) /
        ((n : ℂ) * (z - 1) + Complex.I * (heckeRadialIm χ : ℂ))) s :=
    (((hd_np.comp (differentiable_id.sub (differentiable_const 1))).analyticAt s).mul
      analyticAt_const).div
      ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).add analyticAt_const) hs
  exact ((differentiable_epsteinHolomorphicPart μ₁ Φ χ hχ g).analyticAt s).add hpol

/-- General analyticity away from the polar locus `n * (s - 1) + I * heckeRadialIm χ = 0`. -/
theorem analyticAt_epsteinSeries_of_denom_ne_zero {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (hn : 1 ≤ n) (Φ : AdelicFactorizedVec F n) (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {s : ℂ}
    (hs : (n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ) ≠ 0) :
    AnalyticAt ℂ (epsteinSeries μ₁ hn Φ χ hχ g) s := by
  let U : Set ℂ := {z : ℂ | (n : ℂ) * (z - 1) + Complex.I * (heckeRadialIm χ : ℂ) ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  refine (analyticAt_epsteinSeriesRaw_of_denom_ne_zero μ₁ Φ χ hχ g hs).congr ?_
  filter_upwards [hU_open.mem_nhds hs] with z hz
  exact (epsteinSeries_of_not_pole μ₁ hn Φ χ hχ g fun h ↦ hz h.1).symm

/-- **Agreement with the Convergent Mellin Integral on `1 < s.re`**: when $\Phi(0) = 0$ and
$1 < \mathrm{Re}(s)$, `epsteinSeries` equals `epsteinSeriesConv`. -/
theorem epsteinSeries_eq_conv {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (hn : 1 ≤ n) {Φ : AdelicFactorizedVec F n} (hΦ0 : Φ 0 = 0)
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    {s : ℂ} (hs : 1 < s.re) :
    epsteinSeries μ₁ hn Φ χ hχ g s = epsteinSeriesConv μ₁ Φ χ g s := by
  have : SigmaFinite mulHaarPos := expMeasEquiv.measurableEmbedding.sigmaFinite_map
  let ι_inv : IdeleClassGroup (𝓞 F) F ≃ᵐ IdeleClassGroup (𝓞 F) F :=
    (Homeomorph.inv (IdeleClassGroup (𝓞 F) F)).toMeasurableEquiv
  let w_exp : ℂ := (n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ)
  have hw_re : 0 < w_exp.re := by
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hre : w_exp.re = (n : ℝ) * (s.re - 1) := by simp [w_exp]
    rw [hre]
    exact mul_pos hn_pos (sub_pos.mpr hs)
  have hw_ne : w_exp ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hw_re
    exact lt_irrefl 0 hw_re
  have hχ_meas : AEStronglyMeasurable (fun c ↦ (χ c : ℂ)) (ideleClassHaar F μ₁) :=
    (Units.continuous_val.comp χ.continuous).measurable.aestronglyMeasurable
  have hχ_inv_meas := aestronglyMeasurable_heckeChar_inv μ₁ χ
  have hχ_bdd (c : IdeleClassGroup (𝓞 F) F) : ‖(χ c : ℂ)‖ ≤ 1 :=
    ((HeckeCharacter.shift_eq_zero_iff χ).mp hχ c).le
  have hχ_inv_bdd (c : IdeleClassGroup (𝓞 F) F) : ‖(χ c : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, (HeckeCharacter.shift_eq_zero_iff χ).mp hχ c, inv_one]
  let d_inv : ℂ := ((GodementJacquet.adelicDetNorm F g)⁻¹ : ℂ)
  let B_sing : IdeleClassGroup (𝓞 F) F → ℂ := fun c ↦
    d_inv * normPower ((ideleClassNorm c : ℝ≥0) : ℝ) (-(n : ℂ)) * vecAdelicFourier Φ 0 * (χ c : ℂ)
  have h_poisson (c : IdeleClassGroup (𝓞 F) F)
      (_ : c ∈ lowerRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))) :
      vecTheta Φ g c * (χ c : ℂ) =
        normPower ((ideleClassNorm c : ℝ≥0) : ℝ) (-(n : ℂ)) *
          ((d_inv * vecTheta (vecAdelicFourier Φ) (transposeGL g⁻¹) (ι_inv c)) *
            (χ (ι_inv c) : ℂ)⁻¹) + B_sing c := by
    have hfe := vecTheta_functional_eq_of_apply_zero hΦ0 g c
    have hpow_n : ((((ideleClassNorm c : ℝ≥0) : ℝ) ^ n)⁻¹ : ℂ) =
        normPower ((ideleClassNorm c : ℝ≥0) : ℝ) (-(n : ℂ)) := by
      have hp : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
      rw [normPower_def, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Real.rpow_natCast,
        ← Real.rpow_neg hp.le, Real.rpow_def_of_pos hp, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hι_c : ι_inv c = c⁻¹ := rfl
    have hχ_i : (χ (ι_inv c) : ℂ)⁻¹ = (χ c : ℂ) := by
      rw [hι_c, map_inv, Units.val_inv_eq_inv_val, inv_inv]
    rw [hfe, hpow_n, hχ_i, hι_c]
    dsimp only [B_sing, d_inv]
    ring
  have hmp_split := measurePreserving_ideleClassSplitEquiv F μ₁
  have hpre_low : ideleClassSplitEquiv F ⁻¹'
      lowerRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)) =
      Set.univ ×ˢ lowerRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) := by
    ext ⟨h, x⟩
    rw [Set.mem_preimage, mem_lowerRegion_iff, ideleClassNorm_splitEquiv]
    simp
  have hmp_exp : MeasurePreserving expMeasEquiv volume mulHaarPos := ⟨expMeasEquiv.measurable, rfl⟩
  have hexp_val (u : ℝ) : (expMeasEquiv u).1 = Real.exp u := rfl
  have hpre_exp_low : expMeasEquiv ⁻¹' lowerRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) =
      Set.Iio (0 : ℝ) := by
    ext u
    rw [Set.mem_preimage, mem_lowerRegion_iff, hexp_val]
    simp [Real.exp_pos]
  have hrad_int : IntegrableOn (fun x : Set.Ioi (0 : ℝ) ↦ normPower x.1 w_exp)
      (lowerRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) mulHaarPos ∧
      (∫ x in lowerRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ), normPower x.1 w_exp ∂mulHaarPos) =
        w_exp⁻¹ := by
    have heq_u (u : ℝ) : normPower (expMeasEquiv u).1 w_exp = Complex.exp (w_exp * (u : ℂ)) := by
      rw [normPower_def, hexp_val, Real.log_exp]
    have hi_Iio : IntegrableOn (fun u : ℝ ↦ Complex.exp (w_exp * (u : ℂ))) (Set.Iio 0) volume :=
      (integrableOn_exp_mul_complex_Iic hw_re 0).mono_set Set.Iio_subset_Iic_self
    have hint_pull : IntegrableOn (fun u : ℝ ↦ normPower (expMeasEquiv u).1 w_exp)
        (expMeasEquiv ⁻¹' lowerRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) volume := by
      rw [hpre_exp_low]
      exact hi_Iio.congr_fun (fun u _ ↦ (heq_u u).symm) measurableSet_Iio
    refine ⟨(hmp_exp.integrableOn_comp_preimage expMeasEquiv.measurableEmbedding).mp hint_pull, ?_⟩
    rw [← hmp_exp.setIntegral_preimage_emb expMeasEquiv.measurableEmbedding, hpre_exp_low,
      setIntegral_congr_fun measurableSet_Iio fun u _ ↦ heq_u u,
      setIntegral_congr_set Iio_ae_eq_Iic, integral_exp_mul_complex_Iic hw_re 0,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div]
  have hB_pull (p : IdeleClassGroup.normOne F × Set.Ioi (0 : ℝ)) :
      B_sing (ideleClassSplitEquiv F p) *
        normPower ((ideleClassNorm (ideleClassSplitEquiv F p) : ℝ≥0) : ℝ) ((n : ℂ) * s) =
      (d_inv * vecAdelicFourier Φ 0 * (heckeNormOneChar χ hχ p.1 : ℂ)) * normPower p.2.1 w_exp := by
    dsimp only [B_sing]
    rw [heckeChar_eq_normOne_mul_normPower χ hχ, ideleClassNormOneProj_splitEquiv F p,
      ideleClassNorm_splitEquiv F p]
    calc d_inv * normPower p.2.1 (-(n : ℂ)) * vecAdelicFourier Φ 0 *
          ((heckeNormOneChar χ hχ p.1 : ℂ) *
            normPower p.2.1 (Complex.I * (heckeRadialIm χ : ℂ))) *
          normPower p.2.1 ((n : ℂ) * s)
        = (d_inv * vecAdelicFourier Φ 0 * (heckeNormOneChar χ hχ p.1 : ℂ)) *
            (normPower p.2.1 (-(n : ℂ)) * normPower p.2.1 ((n : ℂ) * s) *
              normPower p.2.1 (Complex.I * (heckeRadialIm χ : ℂ))) := by ring
      _ = (d_inv * vecAdelicFourier Φ 0 * (heckeNormOneChar χ hχ p.1 : ℂ)) *
            normPower p.2.1 w_exp := by
          rw [← normPower_add, ← normPower_add]
          congr 2
          dsimp only [w_exp]
          ring
  have hω_int : IntegrableOn (fun h : IdeleClassGroup.normOne F ↦
      d_inv * vecAdelicFourier Φ 0 * (heckeNormOneChar χ hχ h : ℂ)) Set.univ μ₁ :=
    (continuous_const.mul (continuous_subtype_val.comp
      (heckeNormOneChar χ hχ).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.integrableOn
  have hms_low_prod : MeasurableSet
      (Set.univ ×ˢ lowerRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :
        Set (IdeleClassGroup.normOne F × Set.Ioi (0 : ℝ))) :=
    MeasurableSet.univ.prod (measurableSet_lowerRegion continuous_subtype_val.measurable)
  have hB_int : IntegrableOn
      (fun c ↦ B_sing c * normPower ((ideleClassNorm c : ℝ≥0) : ℝ) ((n : ℂ) * s))
      (lowerRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))) (ideleClassHaar F μ₁) := by
    refine (hmp_split.integrableOn_comp_preimage (ideleClassSplitEquiv F).measurableEmbedding).mp ?_
    rw [hpre_low]
    have hprod_i : IntegrableOn
        (fun p : IdeleClassGroup.normOne F × Set.Ioi (0 : ℝ) ↦
          (d_inv * vecAdelicFourier Φ 0 * (heckeNormOneChar χ hχ p.1 : ℂ)) *
            normPower p.2.1 w_exp)
        (Set.univ ×ˢ lowerRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) (μ₁.prod mulHaarPos) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact hω_int.integrable.smul_prod hrad_int.1.integrable
    exact hprod_i.congr_fun (fun p _ ↦ (hB_pull p).symm) hms_low_prod
  have hsplit := globalZetaIntegral_eq_completedZetaExt_add_boundary
    ι_inv (measurePreserving_inv_ideleClassHaar F μ₁)
    (fun c _ ↦ by simp [ι_inv])
    (fun c _ ↦ coe_ideleClassNorm_pos c)
    (ideleClassHaar_norm_eq_one_zero F μ₁)
    (hasRapidNormDecay_vecTheta μ₁ Φ g)
    ((hasRapidNormDecay_vecTheta μ₁ (vecAdelicFourier Φ) (transposeGL g⁻¹)).const_mul d_inv)
    hχ_meas hχ_bdd hχ_inv_meas hχ_inv_bdd h_poisson hB_int
  have hd_mul : normPower (GodementJacquet.adelicDetNorm F g) s * d_inv =
      normPower (GodementJacquet.adelicDetNorm F g) (s - 1) := by
    have hd_pos := GodementJacquet.adelicDetNorm_pos g
    have hd_m1 : d_inv = normPower (GodementJacquet.adelicDetNorm F g) (-1) := by
      dsimp only [d_inv]
      rw [normPower_def, neg_one_mul, Complex.exp_neg, ← Complex.ofReal_exp,
        Real.exp_log hd_pos]
    rw [hd_m1, ← normPower_add, ← sub_eq_add_neg]
  have hup_const : upperZetaIntegral (ideleClassHaar F μ₁)
      (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
      (fun c ↦ d_inv * vecTheta (vecAdelicFourier Φ) (transposeGL g⁻¹) c)
      (fun c ↦ (χ c : ℂ)⁻¹) ((n : ℂ) - (n : ℂ) * s) =
      d_inv * upperZetaIntegral (ideleClassHaar F μ₁)
        (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
        (vecTheta (vecAdelicFourier Φ) (transposeGL g⁻¹))
        (fun c ↦ (χ c : ℂ)⁻¹) ((n : ℂ) - (n : ℂ) * s) := by
    rw [upperZetaIntegral_def, upperZetaIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_upperRegion
      (show Measurable (fun c : IdeleClassGroup (𝓞 F) F ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)) from
        (NNReal.continuous_coe.comp (Units.continuous_val.comp
          continuous_ideleClassNorm)).measurable))
      fun _ _ ↦ by ring
  have hlow_eval : (∫ c in lowerRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)),
      B_sing c * normPower ((ideleClassNorm c : ℝ≥0) : ℝ) ((n : ℂ) * s)
      ∂(ideleClassHaar F μ₁)) =
      d_inv * (((μ₁ Set.univ).toReal : ℂ) * vecAdelicFourier Φ 0 *
        normOneCharDelta (heckeNormOneChar χ hχ)) / w_exp := by
    rw [← hmp_split.setIntegral_preimage_emb (ideleClassSplitEquiv F).measurableEmbedding,
      hpre_low, setIntegral_congr_fun hms_low_prod fun p _ ↦ hB_pull p,
      setIntegral_prod_mul
        (fun h : IdeleClassGroup.normOne F ↦
          d_inv * vecAdelicFourier Φ 0 * (heckeNormOneChar χ hχ h : ℂ))
        (fun x : Set.Ioi (0 : ℝ) ↦ normPower x.1 w_exp)
        Set.univ (lowerRegion (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)),
      Measure.restrict_univ, integral_const_mul,
      integral_normOneChar_eq μ₁ (heckeNormOneChar χ hχ), hrad_int.2, div_eq_mul_inv]
    ring
  rw [epsteinSeries_of_not_pole μ₁ hn Φ χ hχ g (fun h ↦ hw_ne h.1),
    epsteinSeriesRaw, epsteinHolomorphicPart, epsteinSeriesConv, hsplit, completedZetaExt_def,
    hup_const, hlow_eval]
  dsimp only [w_exp]
  rw [← hd_mul]
  ring

/-- Left $\mathrm{GL}_n(F)$-invariance of `epsteinSeries` on all of $\mathbb{C}$. -/
theorem epsteinSeries_mul_rationalGLHom {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) (hn : 1 ≤ n) (Φ : AdelicFactorizedVec F n)
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (γ : GL (Fin n) F)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (s : ℂ) :
    epsteinSeries μ₁ hn Φ χ hχ (AutomorphicForm.rationalGLHom (𝓞 F) F n γ * g) s =
      epsteinSeries μ₁ hn Φ χ hχ g s := by
  have hdet : GodementJacquet.adelicDetNorm F (AutomorphicForm.rationalGLHom (𝓞 F) F n γ * g) =
      GodementJacquet.adelicDetNorm F g := by
    rw [GodementJacquet.adelicDetNorm_mul, adelicDetNorm_rationalGLHom, one_mul]
  have hth₁ : vecTheta Φ (AutomorphicForm.rationalGLHom (𝓞 F) F n γ * g) = vecTheta Φ g :=
    funext (vecTheta_mul_rationalGLHom Φ γ g)
  have htr : transposeGL (AutomorphicForm.rationalGLHom (𝓞 F) F n γ * g)⁻¹ =
      AutomorphicForm.rationalGLHom (𝓞 F) F n (transposeGL γ⁻¹) * transposeGL g⁻¹ := by
    rw [mul_inv_rev, ← map_inv]
    apply Units.ext
    ext i j
    change (((g⁻¹).val * (AutomorphicForm.rationalGLHom (𝓞 F) F n γ⁻¹).val)ᵀ) i j =
      ((AutomorphicForm.rationalGLHom (𝓞 F) F n (transposeGL γ⁻¹)).val * (transposeGL g⁻¹).val) i j
    rw [Matrix.transpose_mul]
    rfl
  have hth₂ : vecTheta (vecAdelicFourier Φ)
      (transposeGL (AutomorphicForm.rationalGLHom (𝓞 F) F n γ * g)⁻¹) =
      vecTheta (vecAdelicFourier Φ) (transposeGL g⁻¹) := by
    funext c
    rw [htr, vecTheta_mul_rationalGLHom]
  simp only [epsteinSeries, epsteinSeriesRaw, epsteinHolomorphicPart, hdet, hth₁, hth₂]

/-- Central $\chi^{-1}$-equivariance of `epsteinSeries` on all of $\mathbb{C}$ when $\Phi(0) = 0$:
$E(\mathrm{diag}(z) g, \Phi, \chi, s) = \chi(z)^{-1} E(g, \Phi, \chi, s)$. -/
theorem epsteinSeries_mul_scalar {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (hn : 1 ≤ n) {Φ : AdelicFactorizedVec F n} (hΦ0 : Φ 0 = 0)
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (z : IdeleGroup (𝓞 F) F)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (s : ℂ) :
    epsteinSeries μ₁ hn Φ χ hχ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) s =
      (χ (z : IdeleClassGroup (𝓞 F) F) : ℂ)⁻¹ * epsteinSeries μ₁ hn Φ χ hχ g s := by
  have hconv_eq : ∀ w : ℂ, 1 < w.re →
      epsteinSeriesConv μ₁ Φ χ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) w =
        (χ (z : IdeleClassGroup (𝓞 F) F) : ℂ)⁻¹ * epsteinSeriesConv μ₁ Φ χ g w := fun w _ ↦ by
    let c_z : IdeleClassGroup (𝓞 F) F := (z : IdeleClassGroup (𝓞 F) F)
    let e_z : IdeleClassGroup (𝓞 F) F ≃ᵐ IdeleClassGroup (𝓞 F) F :=
      (Homeomorph.mulLeft c_z).toMeasurableEquiv
    have hmp : MeasurePreserving e_z (ideleClassHaar F μ₁) (ideleClassHaar F μ₁) :=
      measurePreserving_mul_left_ideleClassHaar F μ₁ c_z
    have hpre : e_z ⁻¹' posRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)) =
        posRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)) := by
      ext c
      simp only [Set.mem_preimage, mem_posRegion_iff]
      exact ⟨fun _ ↦ coe_ideleClassNorm_pos c, fun _ ↦ coe_ideleClassNorm_pos (e_z c)⟩
    have hdet : normPower (GodementJacquet.adelicDetNorm F
        (Matrix.GeneralLinearGroup.scalar (Fin n) z * g)) w =
        normPower (GodementJacquet.adelicDetNorm F g) w *
          normPower ((ideleNorm z : ℝ≥0) : ℝ) ((n : ℂ) * w) := by
      have hz_p : 0 < ((ideleNorm z : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.ne_zero _).bot_lt
      have hg_p := GodementJacquet.adelicDetNorm_pos g
      rw [GodementJacquet.adelicDetNorm_mul, adelicDetNorm_scalar, normPower_def, normPower_def,
        normPower_def, Real.log_mul (pow_ne_zero n hz_p.ne') hg_p.ne', Real.log_pow,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, mul_add, Complex.exp_add,
        mul_comm]
      exact congrArg
        (Complex.exp (w * (Real.log (GodementJacquet.adelicDetNorm F g) : ℂ)) * Complex.exp ·)
        (by ring)
    have hlhs : epsteinSeriesConv μ₁ Φ χ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) w =
        normPower (GodementJacquet.adelicDetNorm F g) w *
          ∫ c in posRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)),
            normPower ((ideleNorm z : ℝ≥0) : ℝ) ((n : ℂ) * w) *
              (vecTheta Φ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) c * (χ c : ℂ) *
                normPower ((ideleClassNorm c : ℝ≥0) : ℝ) ((n : ℂ) * w))
            ∂(ideleClassHaar F μ₁) := by
      rw [epsteinSeriesConv, globalZetaIntegral_def, hdet, mul_assoc, ← integral_const_mul]
    have hrhs : (χ c_z : ℂ)⁻¹ * epsteinSeriesConv μ₁ Φ χ g w =
        normPower (GodementJacquet.adelicDetNorm F g) w *
          ∫ c in posRegion (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)),
            (χ c_z : ℂ)⁻¹ * (vecTheta Φ g (e_z c) * (χ (e_z c) : ℂ) *
              normPower ((ideleClassNorm (e_z c) : ℝ≥0) : ℝ) ((n : ℂ) * w))
            ∂(ideleClassHaar F μ₁) := by
      rw [epsteinSeriesConv, globalZetaIntegral_def, ← mul_assoc, mul_comm ((χ c_z : ℂ)⁻¹),
        mul_assoc, ← hmp.setIntegral_preimage_emb e_z.measurableEmbedding, hpre,
        ← integral_const_mul]
    rw [hlhs, hrhs]
    congr 1
    refine setIntegral_congr_fun (measurableSet_posRegion
      (show Measurable (fun c : IdeleClassGroup (𝓞 F) F ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)) from
        (NNReal.continuous_coe.comp (Units.continuous_val.comp
          continuous_ideleClassNorm)).measurable))
      fun c _ ↦ ?_
    have hpow_c : normPower ((ideleClassNorm c : ℝ≥0) : ℝ) ((n : ℂ) * w) =
        normPower ((ideleNorm z : ℝ≥0) : ℝ) (-((n : ℂ) * w)) *
          normPower ((ideleClassNorm (c_z * c) : ℝ≥0) : ℝ) ((n : ℂ) * w) := by
      have hz_p : 0 < ((ideleNorm z : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.ne_zero _).bot_lt
      have hc_p := coe_ideleClassNorm_pos c
      rw [map_mul, ideleClassNorm_mk, Units.val_mul, NNReal.coe_mul, normPower_def,
        normPower_def, normPower_def, Real.log_mul hz_p.ne' hc_p.ne', Complex.ofReal_add, mul_add,
        Complex.exp_add, ← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel,
        Complex.exp_zero, one_mul]
    have hcanc : normPower ((ideleNorm z : ℝ≥0) : ℝ) ((n : ℂ) * w) *
        normPower ((ideleNorm z : ℝ≥0) : ℝ) (-((n : ℂ) * w)) = 1 := by
      rw [← normPower_add, add_neg_cancel, normPower_zero_right]
    have he_z : e_z c = c_z * c := rfl
    have hcz_eq : (z : IdeleClassGroup (𝓞 F) F) = c_z := rfl
    rw [he_z, vecTheta_mul_scalar Φ z g c, hcz_eq, hpow_c, map_mul χ c_z c, Units.val_mul]
    have hχ_canc : (χ c_z : ℂ)⁻¹ * (χ c_z : ℂ) = 1 := inv_mul_cancel₀ (χ c_z).ne_zero
    calc normPower ((ideleNorm z : ℝ≥0) : ℝ) ((n : ℂ) * w) *
          (vecTheta Φ g (c_z * c) * (χ c : ℂ) *
            (normPower ((ideleNorm z : ℝ≥0) : ℝ) (-((n : ℂ) * w)) *
              normPower ((ideleClassNorm (c_z * c) : ℝ≥0) : ℝ) ((n : ℂ) * w)))
        = (normPower ((ideleNorm z : ℝ≥0) : ℝ) ((n : ℂ) * w) *
            normPower ((ideleNorm z : ℝ≥0) : ℝ) (-((n : ℂ) * w))) *
            (vecTheta Φ g (c_z * c) * (χ c : ℂ) *
              normPower ((ideleClassNorm (c_z * c) : ℝ≥0) : ℝ) ((n : ℂ) * w)) := by ring
      _ = vecTheta Φ g (c_z * c) * (((χ c_z : ℂ)⁻¹ * (χ c_z : ℂ)) * (χ c : ℂ)) *
            normPower ((ideleClassNorm (c_z * c) : ℝ≥0) : ℝ) ((n : ℂ) * w) := by
          rw [hcanc, hχ_canc, one_mul, one_mul]
      _ = (χ c_z : ℂ)⁻¹ * (vecTheta Φ g (c_z * c) * ((χ c_z : ℂ) * (χ c : ℂ)) *
            normPower ((ideleClassNorm (c_z * c) : ℝ≥0) : ℝ) ((n : ℂ) * w)) := by ring
  let s₀ : ℂ := 1 - Complex.I * (heckeRadialIm χ : ℂ) / (n : ℂ)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdenom_iff (w : ℂ) :
      (n : ℂ) * (w - 1) + Complex.I * (heckeRadialIm χ : ℂ) = 0 ↔ w = s₀ := by
    constructor
    · intro h0
      have h1 : (n : ℂ) * (w - 1) = -(Complex.I * (heckeRadialIm χ : ℂ)) :=
        eq_neg_of_add_eq_zero_left h0
      dsimp only [s₀]
      calc w = 1 + (n : ℂ) * (w - 1) / (n : ℂ) := by
            rw [mul_div_cancel_left₀ _ hn_ne, add_sub_cancel]
        _ = 1 - Complex.I * (heckeRadialIm χ : ℂ) / (n : ℂ) := by
            rw [h1]
            ring
    · rintro rfl
      dsimp only [s₀]
      field_simp
      ring
  have hev_nhds : epsteinSeries μ₁ hn Φ χ hχ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g)
      =ᶠ[𝓝 (2 : ℂ)]
      fun w ↦ (χ (z : IdeleClassGroup (𝓞 F) F) : ℂ)⁻¹ * epsteinSeries μ₁ hn Φ χ hχ g w := by
    have hopen_hp : IsOpen {w : ℂ | 1 < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen_hp.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    rw [epsteinSeries_eq_conv μ₁ hn hΦ0 χ hχ _ hw,
      epsteinSeries_eq_conv μ₁ hn hΦ0 χ hχ g hw, hconv_eq w hw]
  by_cases hs_zero : (n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ) = 0
  · by_cases hω1 : heckeNormOneChar χ hχ = 1
    · simp [epsteinSeries, hs_zero, hω1]
    · have heq_hol (g' : GL (Fin n) (AdeleRing (𝓞 F) F)) :
          epsteinSeries μ₁ hn Φ χ hχ g' = epsteinHolomorphicPart μ₁ Φ χ g' := funext fun w ↦ by
        rw [epsteinSeries_of_not_pole μ₁ hn Φ χ hχ g' (fun h ↦ hω1 h.2), epsteinSeriesRaw,
          normOneCharDelta_of_ne_one hω1, mul_zero, mul_zero, zero_div, add_zero]
      have han₁ : AnalyticOnNhd ℂ
          (epsteinSeries μ₁ hn Φ χ hχ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g))
          Set.univ := by
        rw [heq_hol]
        exact fun w _ ↦ (differentiable_epsteinHolomorphicPart μ₁ Φ χ hχ _).analyticAt w
      have han₂ : AnalyticOnNhd ℂ
          (fun w ↦ (χ (z : IdeleClassGroup (𝓞 F) F) : ℂ)⁻¹ * epsteinSeries μ₁ hn Φ χ hχ g w)
          Set.univ := by
        simp_rw [heq_hol g]
        exact fun w _ ↦ ((differentiable_const _).mul
          (differentiable_epsteinHolomorphicPart μ₁ Φ χ hχ g)).analyticAt w
      exact han₁.eqOn_of_preconnected_of_eventuallyEq han₂ isPreconnected_univ
        (Set.mem_univ (2 : ℂ)) hev_nhds (Set.mem_univ s)
  · have hs_ne : s ∈ ({s₀}ᶜ : Set ℂ) := mt (hdenom_iff s).mpr hs_zero
    have h2_mem : (2 : ℂ) ∈ ({s₀}ᶜ : Set ℂ) := by
      intro h2
      have h0 := (hdenom_iff 2).mpr h2
      have hre := congrArg Complex.re h0
      have hn_p : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        Complex.sub_re, Complex.re_ofNat, Complex.one_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
      linarith
    have han₁ : AnalyticOnNhd ℂ
        (epsteinSeries μ₁ hn Φ χ hχ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g))
        ({s₀}ᶜ : Set ℂ) :=
      fun w hw ↦ analyticAt_epsteinSeries_of_denom_ne_zero μ₁ hn Φ χ hχ _
        (mt (hdenom_iff w).mp hw)
    have han₂ : AnalyticOnNhd ℂ
        (fun w ↦ (χ (z : IdeleClassGroup (𝓞 F) F) : ℂ)⁻¹ * epsteinSeries μ₁ hn Φ χ hχ g w)
        ({s₀}ᶜ : Set ℂ) :=
      fun w hw ↦ analyticAt_const.mul (analyticAt_epsteinSeries_of_denom_ne_zero μ₁ hn Φ χ hχ g
        (mt (hdenom_iff w).mp hw))
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [← Module.finrank_eq_rank ℝ ℂ, Complex.finrank_real_complex]
      norm_num
    have hconn := (isConnected_compl_singleton_of_one_lt_rank hrank s₀).isPreconnected
    exact han₁.eqOn_of_preconnected_of_eventuallyEq han₂ hconn h2_mem hev_nhds hs_ne

/-- **Pole Trichotomy I ($\chi|_{C_F^1} \ne 1$)**: when $\chi$ is nontrivial on the norm-one idele
class group $C_F^1$, `epsteinSeries` extends to an **entire** function on all of $\mathbb{C}$. -/
theorem differentiable_epsteinSeries_of_normOne_ne_one {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (hn : 1 ≤ n) (Φ : AdelicFactorizedVec F n) (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (h_ram : ∃ h : IdeleClassGroup.normOne F, (χ h.1 : ℂ) ≠ 1)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    Differentiable ℂ (epsteinSeries μ₁ hn Φ χ hχ g) ∧
      AnalyticOnNhd ℂ (epsteinSeries μ₁ hn Φ χ hχ g) Set.univ := by
  have hω_ne : heckeNormOneChar χ hχ ≠ 1 := by
    obtain ⟨h, hh⟩ := h_ram
    intro heq
    have hev : (heckeNormOneChar χ hχ h : ℂ) = 1 :=
      congrArg (fun ω : NormOneChar F ↦ (ω h : ℂ)) heq
    rw [coe_heckeNormOneChar] at hev
    exact hh hev
  have heq : epsteinSeries μ₁ hn Φ χ hχ g = epsteinHolomorphicPart μ₁ Φ χ g := funext fun w ↦ by
    rw [epsteinSeries_of_not_pole μ₁ hn Φ χ hχ g (fun h ↦ hω_ne h.2), epsteinSeriesRaw,
      normOneCharDelta_of_ne_one hω_ne, mul_zero, mul_zero, zero_div, add_zero]
  have hdiff : Differentiable ℂ (epsteinSeries μ₁ hn Φ χ hχ g) := by
    rw [heq]
    exact differentiable_epsteinHolomorphicPart μ₁ Φ χ hχ g
  exact ⟨hdiff, fun s _ ↦ hdiff.analyticAt s⟩

/-- **Pole Trichotomy II ($\chi = \|\cdot\|^{i\tau}$)**: for any $\tau \in \mathbb{R}$,
`epsteinSeries` for `HeckeCharacter.normPow F (I * τ)` is analytic at every
$s \ne 1 - i\tau / n$. -/
theorem analyticAt_epsteinSeries_normPow_of_ne {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (hn : 1 ≤ n) (Φ : AdelicFactorizedVec F n) (τ : ℝ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {s : ℂ}
    (hs : s ≠ 1 - Complex.I * (τ : ℂ) / (n : ℂ)) :
    AnalyticAt ℂ
      (epsteinSeries μ₁ hn Φ (HeckeCharacter.normPow F (Complex.I * (τ : ℂ)))
        (heckeNormPow_im_components F τ).1 g) s := by
  refine analyticAt_epsteinSeries_of_denom_ne_zero μ₁ hn Φ _ _ g ?_
  rw [(heckeNormPow_im_components F τ).2.2]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro h0
  apply hs
  have h1 : (n : ℂ) * (s - 1) = -(Complex.I * (τ : ℂ)) := eq_neg_of_add_eq_zero_left h0
  calc s = 1 + (n : ℂ) * (s - 1) / (n : ℂ) := by
        rw [mul_div_cancel_left₀ _ hn_ne, add_sub_cancel]
    _ = 1 - Complex.I * (τ : ℂ) / (n : ℂ) := by
        rw [h1]
        ring

/-- When $\tau \ne 0$, `epsteinSeries` for `HeckeCharacter.normPow F (I * τ)` is analytic at
**every** real point $x \in \mathbb{R}$ (in particular at $s = 1$ and on $[0, \infty)$). -/
theorem analyticAt_epsteinSeries_normPow_real {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (hn : 1 ≤ n) (Φ : AdelicFactorizedVec F n) {τ : ℝ} (hτ : τ ≠ 0)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (x : ℝ) :
    AnalyticAt ℂ
      (epsteinSeries μ₁ hn Φ (HeckeCharacter.normPow F (Complex.I * (τ : ℂ)))
        (heckeNormPow_im_components F τ).1 g) (x : ℂ) := by
  refine analyticAt_epsteinSeries_normPow_of_ne μ₁ hn Φ τ g fun heq ↦ ?_
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (x : ℂ) * (n : ℂ) = (n : ℂ) - Complex.I * (τ : ℂ) := by
    rw [heq, sub_mul, one_mul, div_mul_cancel₀ _ hn_ne]
  have him := congrArg Complex.im hmul
  simp at him
  exact hτ (by linarith)

/-- **Pole Trichotomy III ($\chi = 1$)**: `epsteinSeries` for the trivial character $\chi = 1$ is
analytic at every $s \in \mathbb{C} \setminus \{1\}$ (in particular on $[0, 1)$ and $(1, \infty)$)
and meromorphic on all of $\mathbb{C}$. -/
theorem analyticAt_and_meromorphic_epsteinSeries_one {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (hn : 1 ≤ n) (Φ : AdelicFactorizedVec F n)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    (∀ s : ℂ, s ≠ 1 →
      AnalyticAt ℂ (epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one g) s) ∧
    Meromorphic (epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one g) := by
  have him0 : heckeRadialIm (1 : HeckeCharacter F) = 0 := by
    simpa using (heckeNormPow_im_components F 0).2.2
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun s hs ↦ analyticAt_epsteinSeries_of_denom_ne_zero μ₁ hn Φ 1
    HeckeCharacter.shift_one g ?_, fun s ↦ ?_⟩
  · rw [him0, Complex.ofReal_zero, mul_zero, add_zero]
    exact mul_ne_zero hn_ne (sub_ne_zero.mpr hs)
  · by_cases hs1 : s = 1
    · subst hs1
      have hraw_mero : MeromorphicAt (epsteinSeriesRaw μ₁ Φ 1 HeckeCharacter.shift_one g) 1 := by
        have hhol : MeromorphicAt (epsteinHolomorphicPart μ₁ Φ 1 g) 1 :=
          ((differentiable_epsteinHolomorphicPart μ₁ Φ 1 HeckeCharacter.shift_one g).analyticAt
            1).meromorphicAt
        have hpol : MeromorphicAt (fun z ↦
            normPower (GodementJacquet.adelicDetNorm F g) (z - 1) *
              (((μ₁ Set.univ).toReal : ℂ) * vecAdelicFourier Φ 0 *
                normOneCharDelta (heckeNormOneChar (1 : HeckeCharacter F)
                  HeckeCharacter.shift_one)) /
              ((n : ℂ) * (z - 1) + Complex.I * (heckeRadialIm (1 : HeckeCharacter F) : ℂ))) 1 := by
          have hd_an : MeromorphicAt
              (fun z ↦ normPower (GodementJacquet.adelicDetNorm F g) (z - 1)) 1 :=
            (((differentiable_normPower _).comp
              (differentiable_id.sub (differentiable_const 1))).analyticAt 1).meromorphicAt
          exact (hd_an.mul (MeromorphicAt.const _ 1)).div
            (((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).add
              analyticAt_const).meromorphicAt)
        exact hhol.add hpol
      refine hraw_mero.congr (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun z hz ↦ ?_))
      refine (epsteinSeries_of_not_pole μ₁ hn Φ 1 HeckeCharacter.shift_one g ?_).symm
      rw [him0, Complex.ofReal_zero, mul_zero, add_zero]
      exact fun h ↦ mul_ne_zero hn_ne (sub_ne_zero.mpr hz) h.1
    · exact (analyticAt_epsteinSeries_of_denom_ne_zero μ₁ hn Φ 1 HeckeCharacter.shift_one g (by
        rw [him0, Complex.ofReal_zero, mul_zero, add_zero]
        exact mul_ne_zero hn_ne (sub_ne_zero.mpr hs1))).meromorphicAt

/-- **Constant Residue of $E(g, \Phi, 1, s)$ at $s = 1$**:
$$\lim_{s \to 1,\,s \ne 1} (s - 1)\,E(g, \Phi, 1, s) =
  \frac{\mu_1(C_F^1)}{n}\,\widehat{\Phi}(0),$$
independent of $g$, with exact meromorphic order $-1$ whenever $\widehat{\Phi}(0) \ne 0$. -/
theorem tendsto_and_meromorphicOrderAt_epsteinSeries_one {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (hn : 1 ≤ n) (Φ : AdelicFactorizedVec F n)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    Tendsto (fun s ↦ (s - 1) * epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one g s)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ)
      (nhds ((((μ₁ Set.univ).toReal / (n : ℝ) : ℝ) : ℂ) * vecAdelicFourier Φ 0)) ∧
    (vecAdelicFourier Φ 0 ≠ 0 →
      (((μ₁ Set.univ).toReal / (n : ℝ) : ℝ) : ℂ) * vecAdelicFourier Φ 0 ≠ 0 ∧
      meromorphicOrderAt (epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one g) 1 = (-1 : ℤ)) := by
  have him0 : heckeRadialIm (1 : HeckeCharacter F) = 0 := by
    simpa using (heckeNormPow_im_components F 0).2.2
  have hω1 : heckeNormOneChar (1 : HeckeCharacter F) HeckeCharacter.shift_one = 1 := by
    ext h
    rfl
  let κ : ℂ := (((μ₁ Set.univ).toReal / (n : ℝ) : ℝ) : ℂ) * vecAdelicFourier Φ 0
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∀ s ∈ ({(1 : ℂ)}ᶜ : Set ℂ),
      (s - 1) * epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one g s =
        (s - 1) * epsteinHolomorphicPart μ₁ Φ 1 g s +
          normPower (GodementJacquet.adelicDetNorm F g) (s - 1) * κ := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have hnz : ¬((n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm (1 : HeckeCharacter F) : ℂ) = 0 ∧
        heckeNormOneChar (1 : HeckeCharacter F) HeckeCharacter.shift_one = 1) := by
      rw [him0, Complex.ofReal_zero, mul_zero, add_zero]
      exact fun h ↦ mul_ne_zero hn_ne hs1 h.1
    rw [epsteinSeries_of_not_pole μ₁ hn Φ 1 HeckeCharacter.shift_one g hnz, epsteinSeriesRaw,
      hω1, normOneCharDelta_one, mul_one, him0, Complex.ofReal_zero, mul_zero, add_zero, mul_add]
    congr 1
    dsimp only [κ]
    push_cast
    field_simp
  have hE_diff := differentiable_epsteinHolomorphicPart μ₁ Φ 1 HeckeCharacter.shift_one g
  have htend0 : Tendsto (fun s ↦ (s - 1) * epsteinHolomorphicPart μ₁ Φ 1 g s)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 0) := by
    have hc : ContinuousAt (fun s ↦ (s - 1) * epsteinHolomorphicPart μ₁ Φ 1 g s) 1 :=
      (continuousAt_id.sub continuousAt_const).mul hE_diff.continuous.continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htend_pol : Tendsto
      (fun s ↦ normPower (GodementJacquet.adelicDetNorm F g) (s - 1) * κ)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds κ) := by
    have hc : ContinuousAt
        (fun s ↦ normPower (GodementJacquet.adelicDetNorm F g) (s - 1) * κ) 1 :=
      (((differentiable_normPower _).comp
        (differentiable_id.sub (differentiable_const 1))).continuous.continuousAt).mul
        continuousAt_const
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Tendsto (fun s ↦ (s - 1) * epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one g s)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds κ) := by
    have h := htend0.add htend_pol
    rw [zero_add] at h
    exact h.congr' (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun s hs ↦ (hrew s hs).symm))
  refine ⟨htend, fun hΦ_ne ↦ ?_⟩
  have hμ_pos : 0 < (μ₁ Set.univ).toReal :=
    ENNReal.toReal_pos
      (Measure.IsOpenPosMeasure.open_pos (μ := μ₁) Set.univ isOpen_univ Set.univ_nonempty)
      (measure_ne_top μ₁ Set.univ)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_ne : κ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hμ_pos hn_pos).ne') hΦ_ne
  have hm_ord :=
    open RankinSelbergConvolution.MirabolicEisenstein in
    meromorphicOrderAt_eq_neg_one_of_tendsto_sub_one_mul
      ((analyticAt_and_meromorphic_epsteinSeries_one μ₁ hn Φ g).2 1) hκ_ne htend
  exact ⟨hκ_ne, hm_ord⟩

private lemma norm_normPower_adelicDetNorm_le {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {w : ℂ} {M : ℕ} (hw : |w.re| ≤ (M : ℝ)) :
    ‖normPower (GodementJacquet.adelicDetNorm F g) w‖ ≤ (adelicGLNorm F n g) ^ M := by
  have hd_pos := GodementJacquet.adelicDetNorm_pos g
  have hd_le := adelicDetNorm_le_adelicGLNorm F n g
  have hg1 := one_le_adelicGLNorm F n g
  rw [norm_normPower hd_pos]
  by_cases hre : 0 ≤ w.re
  · have hle_M : w.re ≤ (M : ℝ) := (le_abs_self _).trans hw
    by_cases hd1 : 1 ≤ GodementJacquet.adelicDetNorm F g
    · calc (GodementJacquet.adelicDetNorm F g) ^ w.re
          ≤ (GodementJacquet.adelicDetNorm F g) ^ (M : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hd1 hle_M
        _ = (GodementJacquet.adelicDetNorm F g) ^ M := Real.rpow_natCast _ M
        _ ≤ (adelicGLNorm F n g) ^ M := pow_le_pow_left₀ hd_pos.le hd_le.1 M
    · push Not at hd1
      exact (Real.rpow_le_one hd_pos.le hd1.le hre).trans (one_le_pow₀ hg1)
  · push Not at hre
    have hneg_le : -w.re ≤ (M : ℝ) := (neg_le_abs _).trans hw
    have hinv_eq : (GodementJacquet.adelicDetNorm F g) ^ w.re =
        ((GodementJacquet.adelicDetNorm F g)⁻¹) ^ (-w.re) := by
      rw [Real.inv_rpow hd_pos.le, Real.rpow_neg hd_pos.le, inv_inv]
    rw [hinv_eq]
    by_cases hdi1 : 1 ≤ (GodementJacquet.adelicDetNorm F g)⁻¹
    · calc ((GodementJacquet.adelicDetNorm F g)⁻¹) ^ (-w.re)
          ≤ ((GodementJacquet.adelicDetNorm F g)⁻¹) ^ (M : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hdi1 hneg_le
        _ = ((GodementJacquet.adelicDetNorm F g)⁻¹) ^ M := Real.rpow_natCast _ M
        _ ≤ (adelicGLNorm F n g) ^ M := pow_le_pow_left₀ (by positivity) hd_le.2 M
    · push Not at hdi1
      exact (Real.rpow_le_one (by positivity) hdi1.le (by linarith)).trans (one_le_pow₀ hg1)

/-- **Uniform Polynomial Moderate Growth Away from Poles**: on any vertical strip `A ≤ s.re ≤ B`
with polar separation `δ ≤ ‖n * (s - 1) + I * heckeRadialIm χ‖` (`δ > 0`) and `Φ 0 = 0`,
`epsteinSeries` is bounded by `C * (automorphicQuotientHeight F n g) ^ K`. -/
theorem exists_norm_epsteinSeries_le_quotientHeight_pow {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (hn : 1 ≤ n) {Φ : AdelicFactorizedVec F n} (hΦ0 : Φ 0 = 0)
    (χ : HeckeCharacter F) (hχ : χ.shift = 0) (A B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ K : ℕ, ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {s : ℂ},
      A ≤ s.re → s.re ≤ B →
      δ ≤ ‖(n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ)‖ →
        ‖epsteinSeries μ₁ hn Φ χ hχ g s‖ ≤ C * (automorphicQuotientHeight F n g) ^ K ∧
        ‖epsteinSeries μ₁ hn Φ χ hχ g s‖ ≤ C * (adelicGLNorm F n g) ^ K := by
  obtain ⟨C₁, hC₁, K₁, hub₁⟩ := integrableOn_and_upperIntegral_vecTheta_le μ₁ Φ ((n : ℝ) * B)
  obtain ⟨C₂, hC₂, K₂, hub₂⟩ :=
    integrableOn_and_upperIntegral_vecTheta_le μ₁ (vecAdelicFourier Φ) ((n : ℝ) - (n : ℝ) * A)
  let M_det : ℕ := Nat.ceil (max (max |A| |B|) (max |A - 1| |B - 1|))
  let C_pol : ℝ := ‖((μ₁ Set.univ).toReal : ℂ) * vecAdelicFourier Φ 0 *
      normOneCharDelta (heckeNormOneChar χ hχ)‖ / δ
  let K : ℕ := M_det + max K₁ K₂ + 1
  let C_base : ℝ := C₁ + C₂ + C_pol + 1
  have hC_base_pos : 0 < C_base := by positivity
  let C_out : ℝ := 2 ^ K * C_base
  have hadelic (h : GL (Fin n) (AdeleRing (𝓞 F) F)) {s : ℂ}
      (hA : A ≤ s.re) (hB : s.re ≤ B)
      (hsep : δ ≤ ‖(n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ)‖) :
      ‖epsteinSeries μ₁ hn Φ χ hχ h s‖ ≤ C_base * (adelicGLNorm F n h) ^ K := by
    have hh1 := one_le_adelicGLNorm F n h
    have hnz : ¬((n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ) = 0 ∧
        heckeNormOneChar χ hχ = 1) := fun h0 ↦ by
      rw [h0.1, norm_zero] at hsep
      linarith
    rw [epsteinSeries_of_not_pole μ₁ hn Φ χ hχ h hnz, epsteinSeriesRaw, epsteinHolomorphicPart]
    have hχ_bdd (c : IdeleClassGroup (𝓞 F) F) : ‖(χ c : ℂ)‖ ≤ 1 :=
      ((HeckeCharacter.shift_eq_zero_iff χ).mp hχ c).le
    have hχ_ib (c : IdeleClassGroup (𝓞 F) F) : ‖(χ c : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, (HeckeCharacter.shift_eq_zero_iff χ).mp hχ c, inv_one]
    have hs_abs : |s.re| ≤ (M_det : ℝ) := by
      have h1 : |s.re| ≤ max |A| |B| := abs_le.mpr
        ⟨by linarith [neg_abs_le A, le_max_left |A| |B|],
          by linarith [le_abs_self B, le_max_right |A| |B|]⟩
      exact h1.trans ((le_max_left _ _).trans (Nat.le_ceil _))
    have hs1_abs : |(s - 1).re| ≤ (M_det : ℝ) := by
      simp only [Complex.sub_re, Complex.one_re]
      have h1 : |s.re - 1| ≤ max |A - 1| |B - 1| := abs_le.mpr
        ⟨by linarith [neg_abs_le (A - 1), le_max_left |A - 1| |B - 1|],
          by linarith [le_abs_self (B - 1), le_max_right |A - 1| |B - 1|]⟩
      exact h1.trans ((le_max_right _ _).trans (Nat.le_ceil _))
    have ht₁ : ‖normPower (GodementJacquet.adelicDetNorm F h) s *
        upperZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
          (vecTheta Φ h) (fun c ↦ (χ c : ℂ)) ((n : ℂ) * s)‖ ≤
        C₁ * (adelicGLNorm F n h) ^ K := by
      rw [norm_mul]
      have hu := (norm_upperZetaIntegral_le (hasRapidNormDecay_vecTheta μ₁ Φ h) zero_le_one hχ_bdd
        (s := (n : ℂ) * s) (B := (n : ℝ) * B) (by
          simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
          exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg n))).trans
        ((one_mul _).trans_le (hub₁ h).2)
      calc ‖normPower _ s‖ * ‖upperZetaIntegral _ _ _ _ _‖
          ≤ (adelicGLNorm F n h) ^ M_det * (C₁ * (adelicGLNorm F n h) ^ K₁) :=
            mul_le_mul (norm_normPower_adelicDetNorm_le n h hs_abs) hu (norm_nonneg _)
              (by positivity)
        _ = C₁ * (adelicGLNorm F n h) ^ (M_det + K₁) := by
            rw [pow_add]
            ring
        _ ≤ C₁ * (adelicGLNorm F n h) ^ K :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh1 (by omega)) hC₁.le
    have ht₂ : ‖normPower (GodementJacquet.adelicDetNorm F h) (s - 1) *
        upperZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
          (vecTheta (vecAdelicFourier Φ) (transposeGL h⁻¹))
          (fun c ↦ (χ c : ℂ)⁻¹) ((n : ℂ) - (n : ℂ) * s)‖ ≤
        C₂ * (adelicGLNorm F n h) ^ K := by
      rw [norm_mul]
      have hu := (norm_upperZetaIntegral_le
        (hasRapidNormDecay_vecTheta μ₁ (vecAdelicFourier Φ) (transposeGL h⁻¹)) zero_le_one hχ_ib
        (s := (n : ℂ) - (n : ℂ) * s) (B := (n : ℝ) - (n : ℝ) * A) (by
          simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
            zero_mul, sub_zero]
          linarith [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) n)])).trans
        ((one_mul _).trans_le
          ((hub₂ (transposeGL h⁻¹)).2.trans_eq (by rw [adelicGLNorm_transpose_inv])))
      calc ‖normPower _ (s - 1)‖ * ‖upperZetaIntegral _ _ _ _ _‖
          ≤ (adelicGLNorm F n h) ^ M_det * (C₂ * (adelicGLNorm F n h) ^ K₂) :=
            mul_le_mul (norm_normPower_adelicDetNorm_le n h hs1_abs) hu (norm_nonneg _)
              (by positivity)
        _ = C₂ * (adelicGLNorm F n h) ^ (M_det + K₂) := by
            rw [pow_add]
            ring
        _ ≤ C₂ * (adelicGLNorm F n h) ^ K :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh1 (by omega)) hC₂.le
    have ht₃ : ‖normPower (GodementJacquet.adelicDetNorm F h) (s - 1) *
        (((μ₁ Set.univ).toReal : ℂ) * vecAdelicFourier Φ 0 *
          normOneCharDelta (heckeNormOneChar χ hχ)) /
        ((n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ))‖ ≤
        C_pol * (adelicGLNorm F n h) ^ K := by
      rw [mul_div_assoc, norm_mul, norm_div]
      have hdiv : ‖((μ₁ Set.univ).toReal : ℂ) * vecAdelicFourier Φ 0 *
          normOneCharDelta (heckeNormOneChar χ hχ)‖ /
          ‖(n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm χ : ℂ)‖ ≤ C_pol :=
        div_le_div_of_nonneg_left (norm_nonneg _) hδ hsep
      calc ‖normPower _ (s - 1)‖ * _
          ≤ (adelicGLNorm F n h) ^ M_det * C_pol :=
            mul_le_mul (norm_normPower_adelicDetNorm_le n h hs1_abs) hdiv (by positivity)
              (by positivity)
        _ ≤ (adelicGLNorm F n h) ^ K * C_pol :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh1 (by omega)) (by positivity)
        _ = C_pol * (adelicGLNorm F n h) ^ K := mul_comm _ _
    have hpK : 0 ≤ (adelicGLNorm F n h) ^ K := by positivity
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    dsimp only [C_base]
    linarith
  refine ⟨C_out, by positivity, K, fun g {s} hA hB hsep ↦ ?_⟩
  have hqb := automorphicQuotientHeight_bounds F n g
  have hqp : 0 < automorphicQuotientHeight F n g := lt_of_lt_of_le zero_lt_one hqb.1
  obtain ⟨z₀, γ₀, hr_lt⟩ := hqb.2.2
  let h₀ := Matrix.GeneralLinearGroup.scalar (Fin n) z₀ *
    AutomorphicForm.rationalGLHom (𝓞 F) F n γ₀ * g
  have hnorm_eq : ‖epsteinSeries μ₁ hn Φ χ hχ g s‖ = ‖epsteinSeries μ₁ hn Φ χ hχ h₀ s‖ := by
    have heq : epsteinSeries μ₁ hn Φ χ hχ h₀ s =
        (χ (z₀ : IdeleClassGroup (𝓞 F) F) : ℂ)⁻¹ * epsteinSeries μ₁ hn Φ χ hχ g s := by
      dsimp only [h₀]
      rw [mul_assoc, epsteinSeries_mul_scalar μ₁ hn hΦ0, epsteinSeries_mul_rationalGLHom]
    rw [heq, norm_mul, norm_inv, (HeckeCharacter.shift_eq_zero_iff χ).mp hχ _, inv_one, one_mul]
  have hq_le : ‖epsteinSeries μ₁ hn Φ χ hχ g s‖ ≤
      C_out * (automorphicQuotientHeight F n g) ^ K := by
    rw [hnorm_eq]
    calc ‖epsteinSeries μ₁ hn Φ χ hχ h₀ s‖
        ≤ C_base * (adelicGLNorm F n h₀) ^ K := hadelic h₀ hA hB hsep
      _ ≤ C_base * (2 * automorphicQuotientHeight F n g) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [one_le_adelicGLNorm F n h₀])
            hr_lt.le K) hC_base_pos.le
      _ = C_out * (automorphicQuotientHeight F n g) ^ K := by
          dsimp only [C_out]
          rw [mul_pow]
          ring
  exact ⟨hq_le, hq_le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hqp.le hqb.2.1 K) (by positivity))⟩

/-- **Uniform Punctured-Disk Bound for `(s - 1) * E(g, Φ, 1, s)`**: when $\Phi(0) = 0$, on
`{s | s ≠ 1 ∧ ‖s - 1‖ ≤ 1}`, `‖(s - 1) * epsteinSeries μ₁ hn Φ 1 shift_one g s‖` is uniformly
bounded by a polynomial in `automorphicQuotientHeight F n g`. -/
theorem exists_norm_sub_one_mul_epsteinSeries_one_le {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (hn : 1 ≤ n) {Φ : AdelicFactorizedVec F n} (hΦ0 : Φ 0 = 0) :
    ∃ C > 0, ∃ K : ℕ, ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {s : ℂ},
      s ≠ 1 → ‖s - 1‖ ≤ 1 →
        ‖(s - 1) * epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one g s‖ ≤
          C * (automorphicQuotientHeight F n g) ^ K := by
  have him0 : heckeRadialIm (1 : HeckeCharacter F) = 0 := by
    simpa using (heckeNormPow_im_components F 0).2.2
  have hω1 : heckeNormOneChar (1 : HeckeCharacter F) HeckeCharacter.shift_one = 1 := by
    ext h
    rfl
  obtain ⟨C₁, hC₁, K₁, hub₁⟩ := integrableOn_and_upperIntegral_vecTheta_le μ₁ Φ (2 * (n : ℝ))
  obtain ⟨C₂, hC₂, K₂, hub₂⟩ :=
    integrableOn_and_upperIntegral_vecTheta_le μ₁ (vecAdelicFourier Φ) (n : ℝ)
  let κ : ℂ := (((μ₁ Set.univ).toReal / (n : ℝ) : ℝ) : ℂ) * vecAdelicFourier Φ 0
  let K : ℕ := 2 + max K₁ K₂ + 1
  let C_base : ℝ := C₁ + C₂ + ‖κ‖ + 1
  have hC_base_pos : 0 < C_base := by positivity
  let C_out : ℝ := 2 ^ K * C_base
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadelic (h : GL (Fin n) (AdeleRing (𝓞 F) F)) {s : ℂ}
      (hs_ne : s ≠ 1) (hs_le : ‖s - 1‖ ≤ 1) :
      ‖(s - 1) * epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one h s‖ ≤
        C_base * (adelicGLNorm F n h) ^ K := by
    have hh1 := one_le_adelicGLNorm F n h
    have habs_s1 : |s.re - 1| ≤ 1 := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (s - 1)).trans hs_le
    have hs_re : 0 ≤ s.re ∧ s.re ≤ 2 :=
      ⟨by linarith [(abs_le.mp habs_s1).1], by linarith [(abs_le.mp habs_s1).2]⟩
    have hs_abs2 : |s.re| ≤ (2 : ℕ) := by
      rw [abs_of_nonneg hs_re.1]
      exact_mod_cast hs_re.2
    have hs1_abs2 : |(s - 1).re| ≤ (2 : ℕ) := by
      simpa [Complex.sub_re] using habs_s1.trans (by norm_num)
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne
    have hnz : ¬((n : ℂ) * (s - 1) + Complex.I * (heckeRadialIm (1 : HeckeCharacter F) : ℂ) = 0 ∧
        heckeNormOneChar (1 : HeckeCharacter F) HeckeCharacter.shift_one = 1) := by
      rw [him0, Complex.ofReal_zero, mul_zero, add_zero]
      exact fun h0 ↦ mul_ne_zero hn_ne hs1 h0.1
    have hrew : (s - 1) * epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one h s =
        (s - 1) * (normPower (GodementJacquet.adelicDetNorm F h) s *
          upperZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
            (vecTheta Φ h) (fun c ↦ ((1 : HeckeCharacter F) c : ℂ)) ((n : ℂ) * s)) +
        (s - 1) * (normPower (GodementJacquet.adelicDetNorm F h) (s - 1) *
          upperZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
            (vecTheta (vecAdelicFourier Φ) (transposeGL h⁻¹))
            (fun c ↦ ((1 : HeckeCharacter F) c : ℂ)⁻¹) ((n : ℂ) - (n : ℂ) * s)) +
        normPower (GodementJacquet.adelicDetNorm F h) (s - 1) * κ := by
      rw [epsteinSeries_of_not_pole μ₁ hn Φ 1 HeckeCharacter.shift_one h hnz, epsteinSeriesRaw,
        epsteinHolomorphicPart, hω1, normOneCharDelta_one, mul_one, him0, Complex.ofReal_zero,
        mul_zero, add_zero, mul_add, mul_add]
      congr 1
      dsimp only [κ]
      push_cast
      field_simp
    rw [hrew]
    have h1_bdd (c : IdeleClassGroup (𝓞 F) F) : ‖((1 : HeckeCharacter F) c : ℂ)‖ ≤ 1 := by
      change ‖((1 : ℂˣ) : ℂ)‖ ≤ 1
      simp
    have h1_ibdd (c : IdeleClassGroup (𝓞 F) F) : ‖((1 : HeckeCharacter F) c : ℂ)⁻¹‖ ≤ 1 := by
      change ‖((1 : ℂˣ) : ℂ)⁻¹‖ ≤ 1
      simp
    have ht₁ : ‖(s - 1) * (normPower (GodementJacquet.adelicDetNorm F h) s *
        upperZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
          (vecTheta Φ h) (fun c ↦ ((1 : HeckeCharacter F) c : ℂ)) ((n : ℂ) * s))‖ ≤
        C₁ * (adelicGLNorm F n h) ^ K := by
      rw [norm_mul, norm_mul]
      have hu := (norm_upperZetaIntegral_le (hasRapidNormDecay_vecTheta μ₁ Φ h) zero_le_one
        h1_bdd (s := (n : ℂ) * s) (B := 2 * (n : ℝ)) (by
          simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
          nlinarith [hs_re.2, Nat.cast_nonneg (α := ℝ) n])).trans
        ((one_mul _).trans_le (hub₁ h).2)
      calc ‖s - 1‖ * (‖normPower _ s‖ * ‖upperZetaIntegral _ _ _ _ _‖)
          ≤ 1 * ((adelicGLNorm F n h) ^ 2 * (C₁ * (adelicGLNorm F n h) ^ K₁)) :=
            mul_le_mul hs_le (mul_le_mul (norm_normPower_adelicDetNorm_le n h hs_abs2) hu
              (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
        _ = C₁ * (adelicGLNorm F n h) ^ (2 + K₁) := by
            rw [pow_add]
            ring
        _ ≤ C₁ * (adelicGLNorm F n h) ^ K :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh1 (by omega)) hC₁.le
    have ht₂ : ‖(s - 1) * (normPower (GodementJacquet.adelicDetNorm F h) (s - 1) *
        upperZetaIntegral (ideleClassHaar F μ₁) (fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ))
          (vecTheta (vecAdelicFourier Φ) (transposeGL h⁻¹))
          (fun c ↦ ((1 : HeckeCharacter F) c : ℂ)⁻¹) ((n : ℂ) - (n : ℂ) * s))‖ ≤
        C₂ * (adelicGLNorm F n h) ^ K := by
      rw [norm_mul, norm_mul]
      have hu := (norm_upperZetaIntegral_le
        (hasRapidNormDecay_vecTheta μ₁ (vecAdelicFourier Φ) (transposeGL h⁻¹)) zero_le_one
        h1_ibdd (s := (n : ℂ) - (n : ℂ) * s) (B := (n : ℝ)) (by
          simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
            zero_mul, sub_zero]
          nlinarith [hs_re.1, Nat.cast_nonneg (α := ℝ) n])).trans
        ((one_mul _).trans_le
          ((hub₂ (transposeGL h⁻¹)).2.trans_eq (by rw [adelicGLNorm_transpose_inv])))
      calc ‖s - 1‖ * (‖normPower _ (s - 1)‖ * ‖upperZetaIntegral _ _ _ _ _‖)
          ≤ 1 * ((adelicGLNorm F n h) ^ 2 * (C₂ * (adelicGLNorm F n h) ^ K₂)) :=
            mul_le_mul hs_le (mul_le_mul (norm_normPower_adelicDetNorm_le n h hs1_abs2) hu
              (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
        _ = C₂ * (adelicGLNorm F n h) ^ (2 + K₂) := by
            rw [pow_add]
            ring
        _ ≤ C₂ * (adelicGLNorm F n h) ^ K :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh1 (by omega)) hC₂.le
    have ht₃ : ‖normPower (GodementJacquet.adelicDetNorm F h) (s - 1) * κ‖ ≤
        ‖κ‖ * (adelicGLNorm F n h) ^ K := by
      rw [norm_mul]
      calc ‖normPower _ (s - 1)‖ * ‖κ‖
          ≤ (adelicGLNorm F n h) ^ 2 * ‖κ‖ :=
            mul_le_mul_of_nonneg_right (norm_normPower_adelicDetNorm_le n h hs1_abs2)
              (norm_nonneg _)
        _ ≤ (adelicGLNorm F n h) ^ K * ‖κ‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh1 (by omega)) (norm_nonneg _)
        _ = ‖κ‖ * (adelicGLNorm F n h) ^ K := mul_comm _ _
    have hpK : 0 ≤ (adelicGLNorm F n h) ^ K := by positivity
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    dsimp only [C_base]
    linarith
  refine ⟨C_out, by positivity, K, fun g {s} hs_ne hs_le ↦ ?_⟩
  obtain ⟨z₀, γ₀, hr_lt⟩ := (automorphicQuotientHeight_bounds F n g).2.2
  let h₀ := Matrix.GeneralLinearGroup.scalar (Fin n) z₀ *
    AutomorphicForm.rationalGLHom (𝓞 F) F n γ₀ * g
  have heq_h₀ : epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one h₀ s =
      epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one g s := by
    dsimp only [h₀]
    rw [mul_assoc, epsteinSeries_mul_scalar μ₁ hn hΦ0, epsteinSeries_mul_rationalGLHom]
    have h1 : ((1 : HeckeCharacter F) (z₀ : IdeleClassGroup (𝓞 F) F) : ℂ) = 1 := rfl
    rw [h1, inv_one, one_mul]
  rw [← heq_h₀]
  calc ‖(s - 1) * epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one h₀ s‖
      ≤ C_base * (adelicGLNorm F n h₀) ^ K := hadelic h₀ hs_ne hs_le
    _ ≤ C_base * (2 * automorphicQuotientHeight F n g) ^ K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [one_le_adelicGLNorm F n h₀])
          hr_lt.le K) hC_base_pos.le
    _ = C_out * (automorphicQuotientHeight F n g) ^ K := by
        dsimp only [C_out]
        rw [mul_pow]
        ring

/-- **Dominated-Convergence Residue Pairing Against Rapidly Decaying Cusp-Form Products**:
if $\Phi(0) = 0$ and $F_1(x)\,\overline{F_2(x)}$ is integrable against all powers of
`automorphicQuotientHeight`, then $(s - 1) \int_X F_1\,\overline{F_2}\,E(p(\cdot), \Phi, 1, s)$
converges to $(\mu_1(C_F^1) / n)\,\widehat{\Phi}(0) \int_X F_1\,\overline{F_2}$. -/
theorem tendsto_sub_one_mul_integral_epsteinSeries_one {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (hn : 1 ≤ n) {Φ : AdelicFactorizedVec F n} (hΦ0 : Φ 0 = 0)
    {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (p : X → GL (Fin n) (AdeleRing (𝓞 F) F)) (F₁ F₂ : X → ℂ)
    (hF_meas : AEStronglyMeasurable (fun x ↦ F₁ x * star (F₂ x)) ν)
    (hE_meas : ∀ s : ℂ, s ≠ 1 → ‖s - 1‖ ≤ 1 →
      AEStronglyMeasurable (fun x ↦ epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one (p x) s) ν)
    (h_decay : ∀ K : ℕ,
      Integrable (fun x ↦ ‖F₁ x * star (F₂ x)‖ * (automorphicQuotientHeight F n (p x)) ^ K) ν) :
    Tendsto (fun s ↦ (s - 1) * ∫ x, F₁ x * star (F₂ x) *
        epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one (p x) s ∂ν)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ)
      (nhds (((((μ₁ Set.univ).toReal / (n : ℝ) : ℝ) : ℂ) * vecAdelicFourier Φ 0) *
        ∫ x, F₁ x * star (F₂ x) ∂ν)) := by
  obtain ⟨C, _, K, hbound⟩ := exists_norm_sub_one_mul_epsteinSeries_one_le μ₁ hn hΦ0
  let κ : ℂ := (((μ₁ Set.univ).toReal / (n : ℝ) : ℝ) : ℂ) * vecAdelicFourier Φ 0
  have hrew (s : ℂ) : (s - 1) * ∫ x, F₁ x * star (F₂ x) *
      epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one (p x) s ∂ν =
      ∫ x, (F₁ x * star (F₂ x)) *
        ((s - 1) * epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one (p x) s) ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  simp_rw [hrew]
  have hrhs : κ * (∫ x, F₁ x * star (F₂ x) ∂ν) = ∫ x, (F₁ x * star (F₂ x)) * κ ∂ν := by
    rw [integral_mul_const, mul_comm]
  rw [hrhs]
  have hU : {s : ℂ | s ≠ 1 ∧ ‖s - 1‖ ≤ 1} ∈ nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ := by
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) zero_lt_one] with s hs hne
    rw [Metric.mem_ball, dist_eq_norm] at hs
    exact ⟨hne, hs.le⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ C * (‖F₁ x * star (F₂ x)‖ * (automorphicQuotientHeight F n (p x)) ^ K))
    ?_ ?_ ((h_decay K).const_mul C) ?_
  · filter_upwards [hU] with s hs
    exact hF_meas.mul ((hE_meas s hs.1 hs.2).const_mul (s - 1))
  · filter_upwards [hU] with s hs
    refine Eventually.of_forall fun x ↦ ?_
    rw [norm_mul]
    calc ‖F₁ x * star (F₂ x)‖ *
          ‖(s - 1) * epsteinSeries μ₁ hn Φ 1 HeckeCharacter.shift_one (p x) s‖
        ≤ ‖F₁ x * star (F₂ x)‖ * (C * (automorphicQuotientHeight F n (p x)) ^ K) :=
          mul_le_mul_of_nonneg_left (hbound (p x) hs.1 hs.2) (norm_nonneg _)
      _ = C * (‖F₁ x * star (F₂ x)‖ * (automorphicQuotientHeight F n (p x)) ^ K) := by ring
  · refine Eventually.of_forall fun x ↦ tendsto_const_nhds.mul ?_
    exact (tendsto_and_meromorphicOrderAt_epsteinSeries_one μ₁ hn Φ (p x)).1

/-- **Concrete Unconditional Non-Vacuity Witness**: for every number field $F$, every $n \ge 1$,
every Haar measure $\mu_1$ on $C_F^1$, and every $g \in \mathrm{GL}_n(\mathbb{A}_F)$, the
unramified nonnegative test function `archShiftedBumpVec F hn` ($\Phi(0) = 0$) gives an
Epstein–Eisenstein series agreeing with `epsteinSeriesConv` on $1 < \mathrm{Re}(s)$ and possessing
a genuine simple pole (`meromorphicOrderAt = -1`) with strictly positive real residue at $s = 1$. -/
theorem archShiftedBumpVec_epsteinSeries_one_simple_pole (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (hn : 1 ≤ n) (μ₁ : Measure (IdeleClassGroup.normOne F)) [μ₁.IsHaarMeasure]
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    (∀ s : ℂ, 1 < s.re →
      epsteinSeries μ₁ hn (archShiftedBumpVec F hn) 1 HeckeCharacter.shift_one g s =
        epsteinSeriesConv μ₁ (archShiftedBumpVec F hn) 1 g s) ∧
    (∀ s : ℂ, s ≠ 1 →
      AnalyticAt ℂ
        (epsteinSeries μ₁ hn (archShiftedBumpVec F hn) 1 HeckeCharacter.shift_one g) s) ∧
    meromorphicOrderAt
      (epsteinSeries μ₁ hn (archShiftedBumpVec F hn) 1 HeckeCharacter.shift_one g) 1 =
      (-1 : ℤ) ∧
    0 < (((((μ₁ Set.univ).toReal / (n : ℝ) : ℝ) : ℂ) *
      vecAdelicFourier (archShiftedBumpVec F hn) 0)).re := by
  have hspec := archShiftedBumpVec_spec F hn
  have hres := tendsto_and_meromorphicOrderAt_epsteinSeries_one μ₁ hn (archShiftedBumpVec F hn) g
  have hμ_pos : 0 < (μ₁ Set.univ).toReal :=
    ENNReal.toReal_pos
      (Measure.IsOpenPosMeasure.open_pos (μ := μ₁) Set.univ isOpen_univ Set.univ_nonempty)
      (measure_ne_top μ₁ Set.univ)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun s hs ↦ epsteinSeries_eq_conv μ₁ hn hspec.1 1 HeckeCharacter.shift_one g hs,
    (analyticAt_and_meromorphic_epsteinSeries_one μ₁ hn (archShiftedBumpVec F hn) g).1,
    (hres.2 hspec.2.2.2.2.2).2, ?_⟩
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (div_pos hμ_pos hn_pos) hspec.2.2.2.1

end EpsteinContinuationAndResidue

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.EpsteinSeries

end PaperLib

end
