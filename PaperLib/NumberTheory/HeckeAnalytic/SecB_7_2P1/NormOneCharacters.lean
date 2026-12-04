/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# Norm-One Trivial Unitary Hecke Characters and Analytic Dedekind Log-Derivative

This module classifies unitary Hecke characters of a number field $F$ that are trivial on the
norm-one idele class group $C_F^1$, constructs an explicit unitary Hecke character of $\mathbb{Q}$
that is nontrivial on $C_{\mathbb{Q}}^1$, and upgrades the regularized logarithmic derivative of
the Dedekind zeta function $\zeta_F$ to an analytic function on a neighborhood of
$\{\mathrm{Re}\, s \ge 1\}$.

## Main declarations

- `NumberField.HeckeAnalytic.normPow_apply_eq_one_of_mem_normOne`: every norm
  character `‖·‖ ^ s` is trivial on the norm-one idele class group `C_F¹`.
- `NumberField.HeckeAnalytic.normPow_injective`: the map `s ↦ ‖·‖ ^ s` from `ℂ` to
  `HeckeCharacter F` is injective.
- `NumberField.HeckeAnalytic.normPow_neg_I_mul_injective`: the purely imaginary
  parametrization `t₀ ↦ ‖·‖ ^ (-I * t₀)` from `ℝ` to `HeckeCharacter F` is injective.
- `NumberField.HeckeAnalytic.trivialOnNormOne_iff_exists_normPow`: a unitary Hecke
  character is trivial on `C_F¹` if and only if it equals `‖·‖ ^ (-I * t₀)` for some `t₀ : ℝ`.
- `NumberField.HeckeAnalytic.existsUnique_normPow_of_trivialOnNormOne`: uniqueness of
  the real parameter `t₀` for a unitary Hecke character trivial on `C_F¹`.
- `NumberField.HeckeAnalytic.not_trivialOnNormOne_iff`: a unitary Hecke character is
  nontrivial on `C_F¹` if and only if it is not equal to `‖·‖ ^ (I * t)` for any `t : ℝ`.
- `NumberField.HeckeAnalytic.exists_nontrivialOnNormOne_rat`: existence of a unitary
  Hecke character of `ℚ` nontrivial on `C_ℚ¹` (from the odd quadratic Dirichlet character mod `4`).
- `NumberField.HeckeAnalytic.exists_analyticOnNhd_neg_deriv_dedekindZeta_div_sub`:
  `-ζ_F'(s) / ζ_F(s) - 1 / (s - 1)` extends from `Re s > 1` to a function analytic at every `s`
  with `1 ≤ s.re`.

## References

- J. Neukirch, *Algebraic Number Theory*, Chapter VII, §§5–6.
- J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory*, §3.
-/

public section
noncomputable section

open Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped NNReal NumberField Topology

namespace NumberField.HeckeAnalytic

/-! ### Unitary Hecke characters trivial on `C_F¹` -/

/-- The continuous exponential homomorphism `Multiplicative ℝ →ₜ* ℝ≥0ˣ`, sending `.ofAdd t` to
`Real.exp t` as a positive real unit. -/
private def expPosHom : Multiplicative ℝ →ₜ* ℝ≥0ˣ where
  toFun t :=
    Units.mk0 (⟨Real.exp (Multiplicative.toAdd t), (Real.exp_pos _).le⟩ : ℝ≥0)
      (NNReal.coe_ne_zero.mp (Real.exp_pos _).ne')
  map_one' := Units.ext <| NNReal.eq <| Real.exp_zero
  map_mul' x y := Units.ext <| NNReal.eq <| Real.exp_add _ _
  continuous_toFun := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact Continuous.subtype_mk (Real.continuous_exp.comp continuous_toAdd) _
    · refine (Continuous.subtype_mk (Real.continuous_exp.comp continuous_toAdd.neg)
        (fun t ↦ (Real.exp_pos _).le) : Continuous fun t : Multiplicative ℝ ↦
          (⟨Real.exp (-Multiplicative.toAdd t), (Real.exp_pos _).le⟩ : ℝ≥0)).congr fun t ↦ ?_
      apply NNReal.eq
      rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
      exact Real.exp_neg (Multiplicative.toAdd t)

private lemma coe_expPosHom (t : ℝ) :
    ((expPosHom (.ofAdd t) : ℝ≥0) : ℝ) = Real.exp t :=
  rfl

section NormOneClassification

variable {F : Type*} [Field F] [NumberField F]

private lemma normPow_comp_section_expPosHom (w : InfinitePlace F) (s : ℂ) :
    (HeckeCharacter.normPow F s).comp ((ideleClassNormSection F w).comp expPosHom) =
      TauCeti.expUnitHom s := by
  refine ContinuousMonoidHom.ext fun t ↦ Units.ext ?_
  obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
  rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.comp_toFun,
    HeckeCharacter.normPow_apply, ideleClassNorm_ideleClassNormSection,
    coe_expPosHom, TauCeti.ofReal_exp_cpow, TauCeti.coe_expUnitHom_complex]

/-- Every norm character `‖·‖ ^ s` takes the value `1` on the norm-one idele class group `C_F¹`. -/
theorem normPow_apply_eq_one_of_mem_normOne (s : ℂ) {c : IdeleClassGroup (𝓞 F) F}
    (hc : c ∈ IdeleClassGroup.normOne F) :
    HeckeCharacter.normPow F s c = 1 := by
  apply Units.ext
  rw [HeckeCharacter.normPow_apply, IdeleClassGroup.mem_normOne_iff.mp hc]
  simp

/-- The norm character map `s ↦ ‖·‖ ^ s` from `ℂ` to `HeckeCharacter F` is injective. -/
theorem normPow_injective : Function.Injective (HeckeCharacter.normPow F) := by
  intro s₁ s₂ h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  apply TauCeti.expUnitHom_injective
  rw [← normPow_comp_section_expPosHom w s₁, ← normPow_comp_section_expPosHom w s₂, h]

/-- The purely imaginary norm character parametrization `t₀ ↦ ‖·‖ ^ (-I * t₀)` from `ℝ` to
`HeckeCharacter F` is injective. -/
theorem normPow_neg_I_mul_injective :
    Function.Injective (fun t₀ : ℝ ↦ HeckeCharacter.normPow F (-Complex.I * (t₀ : ℂ))) := by
  intro t₁ t₂ h
  have hs := normPow_injective h
  have hI : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  exact Complex.ofReal_injective (mul_left_cancel₀ hI hs)

/-- A unitary Hecke character (`χ.shift = 0`) is trivial on the norm-one idele class group `C_F¹`
if and only if it is a purely imaginary norm character `‖·‖ ^ (-I * t₀)` for some `t₀ : ℝ`. -/
theorem trivialOnNormOne_iff_exists_normPow {χ : HeckeCharacter F} (hχ : χ.shift = 0) :
    (∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) ↔
      ∃ t₀ : ℝ, χ = HeckeCharacter.normPow F (-Complex.I * (t₀ : ℂ)) := by
  constructor
  · intro htriv
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    let φ : Multiplicative ℝ →ₜ* ℂˣ := χ.comp ((ideleClassNormSection F w).comp expPosHom)
    obtain ⟨s, hs, -⟩ := TauCeti.existsUnique_eq_expUnitHom_complex φ
    have h1 := congrArg (fun u : ℂˣ ↦ ‖(u : ℂ)‖) (DFunLike.congr_fun hs (.ofAdd (1 : ℝ)))
    have hφ1 : ‖(φ (.ofAdd (1 : ℝ)) : ℂ)‖ = 1 :=
      (HeckeCharacter.shift_eq_zero_iff χ).mp hχ _
    rw [hφ1, TauCeti.coe_expUnitHom_complex, Complex.ofReal_one, one_mul, Complex.norm_exp] at h1
    have hsre : s.re = 0 := Real.exp_injective (h1.symm.trans Real.exp_zero.symm)
    let t₀ : ℝ := -s.im
    have hs_eq : s = -Complex.I * (t₀ : ℂ) := by
      apply Complex.ext
      · simp [hsre]
      · simp [t₀]
    have hcomp : χ.comp ((ideleClassNormSection F w).comp expPosHom) =
        (HeckeCharacter.normPow F s).comp ((ideleClassNormSection F w).comp expPosHom) :=
      hs.trans (normPow_comp_section_expPosHom w s).symm
    refine ⟨t₀, ContinuousMonoidHom.ext fun c ↦ ?_⟩
    let u : ℝ≥0ˣ := ideleClassNorm c
    have hmem : c * (ideleClassNormSection F w u)⁻¹ ∈ IdeleClassGroup.normOne F := by
      rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv, ideleClassNorm_ideleClassNormSection,
        mul_inv_cancel]
    have hsplit : c = (c * (ideleClassNormSection F w u)⁻¹) * ideleClassNormSection F w u :=
      (inv_mul_cancel_right _ _).symm
    have hu : expPosHom (.ofAdd (Real.log ((u : ℝ≥0) : ℝ))) = u :=
      Units.ext <| NNReal.eq <| by
        rw [coe_expPosHom, Real.exp_log (coe_ideleClassNorm_pos c)]
    have hsec : χ (ideleClassNormSection F w u) =
        HeckeCharacter.normPow F s (ideleClassNormSection F w u) := by
      have h := DFunLike.congr_fun hcomp (.ofAdd (Real.log ((u : ℝ≥0) : ℝ)))
      simpa only [ContinuousMonoidHom.comp_toFun, hu] using h
    calc χ c
        = χ ((c * (ideleClassNormSection F w u)⁻¹) * ideleClassNormSection F w u) :=
          congrArg χ hsplit
      _ = χ (c * (ideleClassNormSection F w u)⁻¹) * χ (ideleClassNormSection F w u) :=
          map_mul _ _ _
      _ = 1 * HeckeCharacter.normPow F s (ideleClassNormSection F w u) := by
          rw [htriv _ hmem, hsec]
      _ = HeckeCharacter.normPow F s (c * (ideleClassNormSection F w u)⁻¹) *
            HeckeCharacter.normPow F s (ideleClassNormSection F w u) := by
          rw [normPow_apply_eq_one_of_mem_normOne _ hmem]
      _ = HeckeCharacter.normPow F s c := by
          rw [← map_mul, ← hsplit]
      _ = HeckeCharacter.normPow F (-Complex.I * (t₀ : ℂ)) c := by
          rw [hs_eq]
  · rintro ⟨t₀, rfl⟩ c hc
    exact normPow_apply_eq_one_of_mem_normOne _ hc

/-- A unitary Hecke character trivial on `C_F¹` equals `‖·‖ ^ (-I * t₀)` for a unique `t₀ : ℝ`. -/
theorem existsUnique_normPow_of_trivialOnNormOne {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (htriv : ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) :
    ∃! t₀ : ℝ, χ = HeckeCharacter.normPow F (-Complex.I * (t₀ : ℂ)) := by
  obtain ⟨t₀, ht₀⟩ := (trivialOnNormOne_iff_exists_normPow hχ).mp htriv
  exact ⟨t₀, ht₀, fun t₁ ht₁ ↦ normPow_neg_I_mul_injective (ht₁.symm.trans ht₀)⟩

/-- A unitary Hecke character (`χ.shift = 0`) is nontrivial on `C_F¹` if and only if it is not
equal to `‖·‖ ^ (I * t)` for any `t : ℝ`. -/
theorem not_trivialOnNormOne_iff {χ : HeckeCharacter F} (hχ : χ.shift = 0) :
    (¬ ∀ c ∈ IdeleClassGroup.normOne F, χ c = 1) ↔
      ∀ t : ℝ, χ ≠ HeckeCharacter.normPow F (Complex.I * (t : ℂ)) := by
  rw [trivialOnNormOne_iff_exists_normPow hχ]
  push Not
  refine ⟨fun h t ↦ ?_, fun h t₀ ↦ ?_⟩
  · simpa [Complex.ofReal_neg] using h (-t)
  · simpa [Complex.ofReal_neg] using h (-t₀)

end NormOneClassification

/-! ### A unitary Hecke character of `ℚ` nontrivial on `C_ℚ¹` -/

/-- There exists a unitary Hecke character of `ℚ` that is nontrivial on the norm-one idele class
group `C_ℚ¹`, witnessed by the odd quadratic Dirichlet character modulo `4`. -/
theorem exists_nontrivialOnNormOne_rat :
    ∃ χ : HeckeCharacter ℚ, χ.shift = 0 ∧ ¬ ∀ c ∈ IdeleClassGroup.normOne ℚ, χ c = 1 := by
  let ψ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hψ_ne_one : ψ ≠ 1 := by
    intro h1
    have hneg : ZMod.χ₄ ((-1 : ℤ) : ZMod 4) = -1 := ZMod.χ₄_int_three_mod_four (by decide)
    rw [Int.cast_neg, Int.cast_one] at hneg
    have hval : ψ (-1) = -1 := by simp [ψ, hneg]
    have hone : ψ (-1) = 1 := by
      rw [h1]
      exact MulChar.one_apply isUnit_one.neg
    have : (-1 : ℂ) = 1 := hval.symm.trans hone
    norm_num at this
  let χ : HeckeCharacter ℚ := HeckeCharacter.ofDirichletCharacter 4 (by norm_num) ψ
  have hfin : χ.IsFiniteOrder := HeckeCharacter.isFiniteOrder_ofDirichletCharacter ψ
  have hshift : χ.shift = 0 := HeckeCharacter.shift_eq_zero_of_isOfFinOrder hfin
  refine ⟨χ, hshift, fun htriv ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := (trivialOnNormOne_iff_exists_normPow hshift).mp htriv
  have hs0 : -Complex.I * (t₀ : ℂ) = 0 :=
    HeckeCharacter.isFiniteOrder_normPow_iff.mp (ht₀ ▸ hfin)
  have hχ1 : χ = 1 := by
    rw [ht₀, hs0, HeckeCharacter.normPow_zero]
  have hψ1 : ψ = 1 :=
    HeckeCharacter.ofDirichletCharacter_injective (n := 4) (hn := by norm_num) <| by
      rw [map_one]
      exact hχ1
  exact hψ_ne_one hψ1

/-! ### Analytic regularized logarithmic derivative of `ζ_F` on `Re s ≥ 1` -/

/-- The regularized negative logarithmic derivative `-ζ_F'(s) / ζ_F(s) - 1 / (s - 1)` of the
Dedekind zeta function extends from `Re s > 1` to a function analytic at every point of the closed
half-plane `Re s ≥ 1`. -/
theorem exists_analyticOnNhd_neg_deriv_dedekindZeta_div_sub
    (F : Type*) [Field F] [NumberField F] :
    ∃ H : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ H s) ∧
      (∀ s : ℂ, 1 < s.re →
        H s = -deriv (NumberField.dedekindZeta F) s / NumberField.dedekindZeta F s -
          1 / (s - 1)) := by
  obtain ⟨G, hG, hGζ⟩ := TauCeti.exists_differentiableOn_eq_dedekindZeta_sub F
  set U : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ F : ℝ) < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUs {s : ℂ} (hs : 1 ≤ s.re) : U ∈ 𝓝 s :=
    hU.mem_nhds (TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re F hs)
  set ρ : ℂ := (NumberField.dedekindZeta_residue F : ℂ)
  set H₀ : ℂ → ℂ := fun s ↦ (s - 1) * G s + ρ
  have hH₀ : DifferentiableOn ℂ H₀ U := ((differentiableOn_id.sub_const 1).mul hG).add_const ρ
  have hsub {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by simp [h] at hs
  have hH₀ζ {s : ℂ} (hs : 1 < s.re) : H₀ s = (s - 1) * NumberField.dedekindZeta F s := by
    simp only [H₀, hGζ s hs]
    field_simp [hsub hs]
    ring
  have hH₀0 {s : ℂ} (hs : 1 ≤ s.re) : H₀ s ≠ 0 := by
    rcases hs.lt_or_eq with hs | hs
    · rw [hH₀ζ hs]
      exact mul_ne_zero (hsub hs) (TauCeti.dedekindZeta_ne_zero_of_one_lt_re hs)
    rcases eq_or_ne s 1 with rfl | hs1
    · simpa [H₀, ρ] using NumberField.dedekindZeta_residue_ne_zero F
    have hne := TauCeti.ne_zero_of_eqOn_dedekindZeta (K := F) (f := fun z ↦ H₀ z / (z - 1))
      hs.symm hs1
      ((hH₀.differentiableAt (hUs hs.le)).div (differentiableAt_id.sub_const 1)
        (sub_ne_zero.mpr hs1))
      fun z (hz : 1 < z.re) ↦ by simp only [hH₀ζ hz, mul_div_cancel_left₀ _ (hsub hz)]
    exact fun h ↦ hne (by simp [h])
  refine ⟨fun s ↦ -logDeriv H₀ s, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hH₀_an : AnalyticAt ℂ H₀ s := hH₀.analyticAt (hUs hs)
    have hH₀'_an : AnalyticAt ℂ (deriv H₀) s := (hH₀.deriv hU).analyticAt (hUs hs)
    exact (hH₀'_an.div hH₀_an (hH₀0 hs)).neg
  · have hL : logDeriv (NumberField.dedekindZeta F) s = logDeriv (H₀ / fun z ↦ z - 1) s :=
      (logDeriv_congr_nhds <| eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs) fun z (hz : 1 < z.re) ↦ by
          simp only [Pi.div_apply, hH₀ζ hz, mul_div_cancel_left₀ _ (hsub hz)]).eq_of_nhds
    dsimp only
    rw [neg_div, ← logDeriv_apply, hL,
      logDeriv_div (g := fun z ↦ z - 1) s (hH₀0 hs.le) (hsub hs)
        (hH₀.differentiableAt (hUs hs.le)) (differentiableAt_id.sub_const 1),
      logDeriv_apply (· - 1), deriv_sub_const, deriv_id'']
    ring

end NumberField.HeckeAnalytic
