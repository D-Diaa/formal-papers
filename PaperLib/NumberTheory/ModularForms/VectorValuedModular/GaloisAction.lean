/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.CuspSeparation
public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.ModularFormDivisor
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField

import TauCeti.Analysis.Complex.Fuchsian.Compactification.Conj
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Conj
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Slash Action on Normal Subgroups and Galois Compatibility

For subgroups `Γ, H ≤ SL(2, ℤ)` with `Γ.Normal` (and `[Γ.FiniteIndex]` where modular forms,
cusps, or Galois faithfulness/descent are used), this module sets up:

1. The right slash action `modularFormSlash` / `cuspFormSlash` of `SL(2, ℤ)` on `M_k(Γ)` and
   `S_k(Γ)`, and the character eigenspaces `modularFormEigenspace` and `cuspFormEigenspace` for
   an unrestricted subgroup `H ≤ SL(2, ℤ)` and character `χ : H →* ℂˣ`.
2. Compatibility of `CuspSeparation.galoisAut` (`(galoisAut Γ g F)([z]) = F([g⁻¹ • z])`) with
   its underlying biholomorphism `galoisConj`, with `quotMeromorphic` (`galoisAut_quotMeromorphic`
   and `quotMeromorphic_mul_cancel`, where `Γ ≤ Γ(3)` is only needed for `quotMeromorphic` and
   `quotMeromorphic_mul_cancel` drops `Γ.Normal`), faithfulness modulo `Γ.withCenter`
   (`mem_withCenter_of_galoisAut_eq_one` and `galoisAut_eq_one_iff`), order invariance
   (`place_ord_galoisAut`), and Galois descent (`mem_range_compactifiedQuotientComap_iff` for
   finite-index `Γ ≤ H`).

## References

- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §7.5.
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §6.1.
-/

public noncomputable section

open ModularForm

namespace PaperLib.VectorValuedModular

open UpperHalfPlane Matrix Matrix.SpecialLinearGroup Subgroup Subgroup.CompactifiedQuotient
open TauCeti TauCeti.RiemannSurface TauCeti.Fuchsian
open Filter Topology Complex
open scoped MatrixGroups ModularForm Manifold Pointwise

/-! ### 1. Slash Action on `M_k(Γ)` and `S_k(Γ)` for Normal `Γ` and Eigenspaces -/

private lemma mdifferentiable_slash {f : ℍ → ℂ} (hf : MDiff f) (k : ℤ) (g : SL(2, ℤ)) :
    MDiff (f ∣[k] g) := by
  have hf_diff : DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp hf
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hden : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero g ⟨z, hz⟩
  have hmob_diff : DifferentiableAt ℂ
      (fun w : ℂ ↦ ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))) z :=
    (((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _)).div
      (((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _)) hden
  have hgz_mem : ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ∈
      upperHalfPlaneSet := by
    have hval : ((g • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) =
        ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
      simp [UpperHalfPlane.coe_specialLinearGroup_apply]
    rw [← hval]
    exact (g • (⟨z, hz⟩ : ℍ)).im_pos
  have hf_at : DifferentiableAt ℂ (f ∘ ofComplex)
      (((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))) :=
    (hf_diff _ hgz_mem).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hgz_mem)
  have hden_diff : DifferentiableAt ℂ
      (fun w : ℂ ↦ ((g 1 0 : ℂ) * w + (g 1 1 : ℂ)) ^ (-k)) z :=
    ((((differentiableAt_const _).mul differentiableAt_id).add
      (differentiableAt_const _)).zpow (Or.inl hden))
  have hprod : DifferentiableAt ℂ (fun w : ℂ ↦
      (f ∘ ofComplex) (((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))) *
        ((g 1 0 : ℂ) * w + (g 1 1 : ℂ)) ^ (-k)) z :=
    (hf_at.comp z hmob_diff).mul hden_diff
  refine hprod.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw
    have hw_val : ((g • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) =
        ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ)) := by
      simp [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw, SL_slash_apply,
      UpperHalfPlane.denom, ← hw_val, UpperHalfPlane.ofComplex_apply]
    simp
  · have hz_val : ((g • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) =
        ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
      simp [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz, SL_slash_apply,
      UpperHalfPlane.denom, ← hz_val, UpperHalfPlane.ofComplex_apply]
    simp

/-- Right slash action of `SL(2, ℤ)` on `ModularForm (Γ.map (mapGL ℝ)) k` for normal `Γ`. -/
def modularFormSlash {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g : SL(2, ℤ)) (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    ModularForm (Γ.map (mapGL ℝ)) k where
  toFun := (f : ℍ → ℂ) ∣[k] g
  slash_action_eq' := by
    intro γ hγ
    obtain ⟨γ₀, hγ₀, rfl⟩ := hγ
    have hconj : g * γ₀ * g⁻¹ ∈ Γ := (inferInstance : Γ.Normal).conj_mem γ₀ hγ₀ g
    have hf := f.slash_action_eq' _ ⟨g * γ₀ * g⁻¹, hconj, rfl⟩
    change ((f : ℍ → ℂ) ∣[k] g) ∣[k] γ₀ = (f : ℍ → ℂ) ∣[k] g
    rw [← SlashAction.slash_mul, show g * γ₀ = (g * γ₀ * g⁻¹) * g by group,
      SlashAction.slash_mul]
    have hf' : (f : ℍ → ℂ) ∣[k] (g * γ₀ * g⁻¹) = (f : ℍ → ℂ) := hf
    rw [hf']
  holo' := mdifferentiable_slash f.holo' k g
  bdd_at_cusps' {c} hc := by
    have hcSL := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mp hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hcSL]
    intro A _
    rw [← SlashAction.slash_mul]
    have hc'SL : IsCusp (mapGL ℝ (g * A) • (OnePoint.infty : OnePoint ℝ)) (mapGL ℝ).range :=
      isCusp_SL2Z_iff'.mpr ⟨g * A, rfl⟩
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mpr hc'SL
    exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc'SL).mp (f.bdd_at_cusps' hc') (g * A) rfl

@[simp]
theorem modularFormSlash_coe {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g : SL(2, ℤ)) (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    (modularFormSlash g f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[k] g := by rfl

theorem modularFormSlash_one {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) : modularFormSlash 1 f = f := by
  ext z; simp [modularFormSlash_coe]

theorem modularFormSlash_mul {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g₁ g₂ : SL(2, ℤ)) (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    modularFormSlash (g₁ * g₂) f = modularFormSlash g₂ (modularFormSlash g₁ f) := by
  ext z
  change ((f : ℍ → ℂ) ∣[k] (g₁ * g₂)) z = (((f : ℍ → ℂ) ∣[k] g₁) ∣[k] g₂) z
  rw [SlashAction.slash_mul]

theorem modularFormSlash_of_mem {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    modularFormSlash γ f = f := by
  ext z
  exact congrFun (f.slash_action_eq' _ ⟨γ, hγ, rfl⟩) z

theorem modularFormSlash_neg_one {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    modularFormSlash (-1 : SL(2, ℤ)) f = ((-1 : ℂ) ^ k) • f := by
  ext z
  change ((f : ℍ → ℂ) ∣[k] (-1 : SL(2, ℤ))) z = ((-1 : ℂ) ^ k) * f z
  rw [SL_slash_apply]
  have hsmul : (-1 : SL(2, ℤ)) • z = z := by
    apply UpperHalfPlane.ext; simp
  have hden : UpperHalfPlane.denom (-1 : SL(2, ℤ)) z = -1 := by
    simp [UpperHalfPlane.denom]
  have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + k = 2 * k by ring, _root_.zpow_mul]
      norm_num
    exact inv_eq_of_mul_eq_one_right hsq
  rw [hsmul, hden, _root_.zpow_neg, hinv]
  ring

theorem modularFormSlash_add {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g : SL(2, ℤ)) (f₁ f₂ : ModularForm (Γ.map (mapGL ℝ)) k) :
    modularFormSlash g (f₁ + f₂) = modularFormSlash g f₁ + modularFormSlash g f₂ := by
  ext z; simp [modularFormSlash_coe, SL_slash_apply, add_mul]

theorem modularFormSlash_smul {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g : SL(2, ℤ)) (c : ℂ) (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    modularFormSlash g (c • f) = c • modularFormSlash g f := by
  ext z; simp [modularFormSlash_coe, SL_slash_apply, mul_assoc]

theorem modularFormSlash_ne_zero {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g : SL(2, ℤ)) {f : ModularForm (Γ.map (mapGL ℝ)) k} (hf : f ≠ 0) :
    modularFormSlash g f ≠ 0 := fun h0 ↦ hf <| by
  have := congrArg (modularFormSlash g⁻¹) h0
  rw [← modularFormSlash_mul, mul_inv_cancel, modularFormSlash_one] at this
  exact this.trans (by ext z; simp [modularFormSlash_coe, SL_slash_apply])

/-- Right slash action of `SL(2, ℤ)` on `CuspForm (Γ.map (mapGL ℝ)) k` for normal `Γ`. -/
def cuspFormSlash {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g : SL(2, ℤ)) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    CuspForm (Γ.map (mapGL ℝ)) k where
  toFun := (f : ℍ → ℂ) ∣[k] g
  slash_action_eq' := (modularFormSlash g (CuspForm.toModularFormₗ f)).slash_action_eq'
  holo' := mdifferentiable_slash f.holo' k g
  zero_at_cusps' {c} hc := by
    have hcSL := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hcSL]
    intro A _
    rw [← SlashAction.slash_mul]
    have hc'SL : IsCusp (mapGL ℝ (g * A) • (OnePoint.infty : OnePoint ℝ)) (mapGL ℝ).range :=
      isCusp_SL2Z_iff'.mpr ⟨g * A, rfl⟩
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mpr hc'SL
    exact (OnePoint.isZeroAt_iff_forall_SL2Z hc'SL).mp (f.zero_at_cusps' hc') (g * A) rfl

@[simp]
theorem cuspFormSlash_coe {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g : SL(2, ℤ)) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    (cuspFormSlash g f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[k] g := by rfl

theorem toModularForm_cuspFormSlash {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g : SL(2, ℤ)) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    CuspForm.toModularFormₗ (cuspFormSlash g f) =
      modularFormSlash g (CuspForm.toModularFormₗ f) := by
  ext z; rfl

theorem cuspFormSlash_one {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (f : CuspForm (Γ.map (mapGL ℝ)) k) : cuspFormSlash 1 f = f :=
  CuspForm.toModularFormₗ_injective (by
    rw [toModularForm_cuspFormSlash, modularFormSlash_one])

theorem cuspFormSlash_mul {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g₁ g₂ : SL(2, ℤ)) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    cuspFormSlash (g₁ * g₂) f = cuspFormSlash g₂ (cuspFormSlash g₁ f) :=
  CuspForm.toModularFormₗ_injective (by
    rw [toModularForm_cuspFormSlash, toModularForm_cuspFormSlash, toModularForm_cuspFormSlash,
      modularFormSlash_mul])

theorem cuspFormSlash_of_mem {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    cuspFormSlash γ f = f :=
  CuspForm.toModularFormₗ_injective (by
    rw [toModularForm_cuspFormSlash, modularFormSlash_of_mem hγ])

theorem cuspFormSlash_add {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g : SL(2, ℤ)) (f₁ f₂ : CuspForm (Γ.map (mapGL ℝ)) k) :
    cuspFormSlash g (f₁ + f₂) = cuspFormSlash g f₁ + cuspFormSlash g f₂ :=
  CuspForm.toModularFormₗ_injective (by
    rw [toModularForm_cuspFormSlash, map_add, modularFormSlash_add, map_add,
      toModularForm_cuspFormSlash, toModularForm_cuspFormSlash])

theorem cuspFormSlash_smul {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal] {k : ℤ}
    (g : SL(2, ℤ)) (c : ℂ) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    cuspFormSlash g (c • f) = c • cuspFormSlash g f :=
  CuspForm.toModularFormₗ_injective (by
    rw [toModularForm_cuspFormSlash, _root_.map_smul, modularFormSlash_smul, _root_.map_smul,
      toModularForm_cuspFormSlash])

/-- The `χ`-eigenspace in `M_k(Γ)` under the right slash action of an arbitrary subgroup
`H ≤ SL(2, ℤ)` and character `χ : H →* ℂˣ` (with no restriction on `H`, `χ|_Γ`, or `χ(-1)`). -/
def modularFormEigenspace (Γ H : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ.Normal]
    (χ : H →* ℂˣ) (k : ℤ) : Submodule ℂ (ModularForm (Γ.map (mapGL ℝ)) k) where
  carrier := {f | ∀ h : H, modularFormSlash h.1 f = (χ h : ℂ) • f}
  add_mem' {f₁ f₂} h₁ h₂ h := by rw [modularFormSlash_add, h₁ h, h₂ h, smul_add]
  zero_mem' h := by ext z; simp [modularFormSlash_coe, SL_slash_apply]
  smul_mem' c f hf h := by rw [modularFormSlash_smul, hf h, smul_comm]

/-- The `χ`-eigenspace in `S_k(Γ)` under the right slash action of an arbitrary subgroup
`H ≤ SL(2, ℤ)` and character `χ : H →* ℂˣ` (with no restriction on `H`, `χ|_Γ`, or `χ(-1)`). -/
def cuspFormEigenspace (Γ H : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ.Normal]
    (χ : H →* ℂˣ) (k : ℤ) : Submodule ℂ (CuspForm (Γ.map (mapGL ℝ)) k) where
  carrier := {f | ∀ h : H, cuspFormSlash h.1 f = (χ h : ℂ) • f}
  add_mem' {f₁ f₂} h₁ h₂ h := by rw [cuspFormSlash_add, h₁ h, h₂ h, smul_add]
  zero_mem' h := by ext z; simp [cuspFormSlash_coe, SL_slash_apply]
  smul_mem' c f hf h := by rw [cuspFormSlash_smul, hf h, smul_comm]

theorem mem_modularFormEigenspace_iff {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    (χ : H →* ℂˣ) (k : ℤ) (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    f ∈ modularFormEigenspace Γ H χ k ↔ ∀ h : H, modularFormSlash h.1 f = (χ h : ℂ) • f :=
  Iff.rfl

theorem mem_cuspFormEigenspace_iff {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    (χ : H →* ℂˣ) (k : ℤ) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    f ∈ cuspFormEigenspace Γ H χ k ↔ ∀ h : H, cuspFormSlash h.1 f = (χ h : ℂ) • f :=
  Iff.rfl

/-! ### 2. Underlying Biholomorphism `galoisConj` and Compatibility with `galoisAut` -/

theorem conjAct_map_sl2zToPSL2R_eq_self (Γ : Subgroup SL(2, ℤ)) [Γ.Normal]
    (g : SL(2, ℤ)) :
    ConjAct.toConjAct (sl2zToPSL2R g) • (Γ.map sl2zToPSL2R) = Γ.map sl2zToPSL2R :=
  conjAct_pointwise_smul_iff.mpr (mem_normalizer_map_sl2zToPSL2R g)

/-- The biholomorphism `X(Γ) → X(Γ)` underlying `galoisAut Γ g`, sending `[z] ↦ [g⁻¹ • z]`. -/
def galoisConj (Γ : Subgroup SL(2, ℤ)) [Γ.Normal] (g : SL(2, ℤ)) :
    (Γ.map sl2zToPSL2R).CompactifiedQuotient → (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
  compactifiedQuotientConj (conjAct_map_sl2zToPSL2R_eq_self Γ g⁻¹)

theorem galoisAut_eq_conjComap (Γ : Subgroup SL(2, ℤ)) [Γ.Normal]
    (g : SL(2, ℤ)) :
    galoisAut Γ g = compactifiedQuotientConjComap (conjAct_map_sl2zToPSL2R_eq_self Γ g⁻¹) := by
  apply AlgEquiv.ext
  intro F
  apply CompactifiedQuotient.meromorphicFunction_ext
  intro z
  rw [galoisAut_apply_ofQuotient, compactifiedQuotientConjComap_apply,
    compactifiedQuotientConj_ofQuotient, quotientConjHomeomorph_mk, UpperHalfPlane.sl2zToPSL2R_smul]

@[simp]
theorem galoisAut_apply (Γ : Subgroup SL(2, ℤ)) [Γ.Normal] (g : SL(2, ℤ))
    (F : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient)
    (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    galoisAut Γ g F x = F (galoisConj Γ g x) := by
  rw [galoisAut_eq_conjComap, compactifiedQuotientConjComap_apply, galoisConj]

theorem galoisConj_ofQuotient (Γ : Subgroup SL(2, ℤ)) [Γ.Normal]
    (g : SL(2, ℤ)) (z : ℍ) :
    galoisConj Γ g (ofQuotient (Quotient.mk _ z)) =
      ofQuotient (Quotient.mk _ (g⁻¹ • z)) := by
  simp only [galoisConj, compactifiedQuotientConj_ofQuotient, quotientConjHomeomorph_mk]
  congr 1
  exact congrArg (Quotient.mk _) (UpperHalfPlane.sl2zToPSL2R_smul g⁻¹ z)

theorem galoisConj_ofCusp (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ.Normal]
    (g γ : SL(2, ℤ)) :
    galoisConj Γ g (ofCusp (Γ.cuspOrbitOfSL2Z γ)) =
      ofCusp (Γ.cuspOrbitOfSL2Z (g⁻¹ * γ)) := by
  rw [galoisConj, compactifiedQuotientConj_ofCusp]
  congr 1
  let c : (Γ.map sl2zToPSL2R).cuspPoints :=
    ⟨sl2zToPSL2R γ • (OnePoint.infty : OnePoint ℝ), Subgroup.mem_cuspPoints.mpr
      (Γ.isCuspPoint_map_sl2zToPSL2R_smul_infty γ)⟩
  have hc : Γ.cuspOrbitOfSL2Z γ = (Γ.map sl2zToPSL2R).cuspOrbitMk c :=
    Subtype.ext (by rw [Subgroup.cuspOrbitOfSL2Z_val, Subgroup.cuspOrbitMk_val])
  rw [hc, Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  exact Subtype.ext (by
    rw [Subgroup.cuspOrbitMk_val, Subgroup.cuspOrbitOfSL2Z_val, map_mul, mul_smul])

theorem mdifferentiable_galoisConj (Γ : Subgroup SL(2, ℤ)) [Γ.Normal]
    (g : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (galoisConj Γ g) :=
  mdifferentiable_compactifiedQuotientConj (conjAct_map_sl2zToPSL2R_eq_self Γ g⁻¹)

theorem galoisConj_one (Γ : Subgroup SL(2, ℤ)) [Γ.Normal]
    (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    galoisConj Γ 1 x = x := by
  have h1 : sl2zToPSL2R (1 : SL(2, ℤ))⁻¹ = 1 := by simp
  have h := compactifiedQuotientConj_of_mem (g := sl2zToPSL2R (1 : SL(2, ℤ))⁻¹)
    (by rw [h1]; exact Subgroup.one_mem _) (conjAct_map_sl2zToPSL2R_eq_self Γ (1 : SL(2, ℤ))⁻¹)
  exact congrFun h x

theorem galoisConj_comp (Γ : Subgroup SL(2, ℤ)) [Γ.Normal]
    (g₁ g₂ : SL(2, ℤ)) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    galoisConj Γ g₁ (galoisConj Γ g₂ x) = galoisConj Γ (g₂ * g₁) x := by
  have hcont1 : Continuous (galoisConj Γ g₁ ∘ galoisConj Γ g₂) :=
    (mdifferentiable_galoisConj Γ g₁).continuous.comp (mdifferentiable_galoisConj Γ g₂).continuous
  have hcont2 : Continuous (galoisConj Γ (g₂ * g₁)) :=
    (mdifferentiable_galoisConj Γ (g₂ * g₁)).continuous
  have hdense : Dense (Set.range (ofQuotient (Γ := Γ.map sl2zToPSL2R))) :=
    dense_range_ofQuotient (Γ := Γ.map sl2zToPSL2R)
  have hEq : Set.EqOn (galoisConj Γ g₁ ∘ galoisConj Γ g₂) (galoisConj Γ (g₂ * g₁))
      (Set.range (ofQuotient (Γ := Γ.map sl2zToPSL2R))) := by
    rintro _ ⟨p, rfl⟩
    induction p using Quotient.inductionOn with
    | h z =>
      simp only [Function.comp_apply, galoisConj_ofQuotient, _root_.mul_inv_rev, mul_smul]
  exact congrFun (Continuous.ext_on hdense hcont1 hcont2 hEq) x

theorem galoisConj_inv_left (Γ : Subgroup SL(2, ℤ)) [Γ.Normal]
    (g : SL(2, ℤ)) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    galoisConj Γ g⁻¹ (galoisConj Γ g x) = x := by
  rw [galoisConj_comp, mul_inv_cancel, galoisConj_one]

theorem galoisConj_inv_right (Γ : Subgroup SL(2, ℤ)) [Γ.Normal]
    (g : SL(2, ℤ)) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    galoisConj Γ g (galoisConj Γ g⁻¹ x) = x := by
  rw [galoisConj_comp, inv_mul_cancel, galoisConj_one]

theorem galoisConj_map {Γ H : Subgroup SL(2, ℤ)} [Γ.Normal]
    (hle : Γ ≤ H) {h : SL(2, ℤ)} (hh : h ∈ H)
    (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    compactifiedQuotientMap (Subgroup.map_mono hle) (galoisConj Γ h x) =
      compactifiedQuotientMap (Subgroup.map_mono hle) x := by
  have hcont1 : Continuous (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ∘
      galoisConj Γ h) :=
    (mdifferentiable_compactifiedQuotientMap _).continuous.comp
      (mdifferentiable_galoisConj Γ h).continuous
  have hcont2 : Continuous (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) :=
    (mdifferentiable_compactifiedQuotientMap _).continuous
  have hdense : Dense (Set.range (ofQuotient (Γ := Γ.map sl2zToPSL2R))) :=
    dense_range_ofQuotient (Γ := Γ.map sl2zToPSL2R)
  have hEq : Set.EqOn (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ∘
      galoisConj Γ h) (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
      (Set.range (ofQuotient (Γ := Γ.map sl2zToPSL2R))) := by
    rintro _ ⟨p, rfl⟩
    induction p using Quotient.inductionOn with
    | h z =>
      simp only [Function.comp_apply, galoisConj_ofQuotient, compactifiedQuotientMap_ofQuotient]
      congr 1
      apply Quotient.sound
      change MulAction.orbitRel (H.map sl2zToPSL2R) ℍ (h⁻¹ • z) z
      rw [MulAction.orbitRel_apply]
      refine ⟨⟨sl2zToPSL2R h⁻¹, ⟨h⁻¹, H.inv_mem hh, rfl⟩⟩, ?_⟩
      exact UpperHalfPlane.sl2zToPSL2R_smul h⁻¹ z
  exact congrFun (Continuous.ext_on hdense hcont1 hcont2 hEq) x

theorem localMultiplicity_galoisConj (Γ : Subgroup SL(2, ℤ)) [Γ.Normal]
    (g : SL(2, ℤ)) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    RiemannSurface.localMultiplicity (galoisConj Γ g) x = 1 := by
  have hcomp_id : galoisConj Γ g⁻¹ ∘ galoisConj Γ g = id :=
    funext fun y ↦ galoisConj_inv_left Γ g y
  have hmul := RiemannSurface.localMultiplicity_comp_of_eventually_mdifferentiableAt
    (f := galoisConj Γ g) (g := galoisConj Γ g⁻¹) (x := x)
    (Filter.Eventually.of_forall fun y ↦ mdifferentiable_galoisConj Γ g⁻¹ y)
    (Filter.Eventually.of_forall fun y ↦ mdifferentiable_galoisConj Γ g y)
  rw [hcomp_id, RiemannSurface.localMultiplicity_id] at hmul
  exact Nat.eq_one_of_mul_eq_one_left hmul.symm

/-! ### 3. Compatibility with `quotMeromorphic`, Faithfulness, Order Invariance, and Descent -/

private lemma dense_setOf_ne_zero {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    Dense {z : ℍ | e z ≠ 0} := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro z
  by_contra hnot
  have hU : {w : ℍ | e w ≠ 0}ᶜ ∈ 𝓝 z :=
    Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hnot)
      (Set.compl_subset_compl.mpr subset_closure)
  have hzero : (e : ℍ → ℂ) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hU] with w hw
    simpa using hw
  have hdiff := UpperHalfPlane.mdifferentiable_iff.mp e.holo'
  have hana := hdiff.analyticOnNhd isOpen_upperHalfPlaneSet
  have hevC : ((e : ℍ → ℂ) ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] 0 := by
    obtain ⟨V, hVsub, hVopen, hzV⟩ := eventually_nhds_iff.mp hzero
    have hV_im : ((↑) : ℍ → ℂ) '' V ∈ 𝓝 (z : ℂ) :=
      (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap V hVopen).mem_nhds ⟨z, hzV, rfl⟩
    filter_upwards [hV_im] with w hw
    rcases hw with ⟨u, huV, rfl⟩
    have hu_eq : ofComplex (u : ℂ) = u := ofComplex_apply_of_im_pos u.im_pos
    simpa [Function.comp_apply, hu_eq] using hVsub u huV
  have hEq := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (Convex.isPreconnected (convex_halfSpace_im_gt 0)) z.im_pos hevC
  apply he
  ext w
  simpa [Function.comp_apply, ofComplex_apply_of_im_pos w.im_pos] using hEq w.im_pos

private lemma isOpen_setOf_ne_zero {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (e : ModularForm (Γ.map (mapGL ℝ)) k) :
    IsOpen {z : ℍ | e z ≠ 0} :=
  isOpen_ne.preimage e.holo'.continuous

private lemma eq_of_eqOn_dense_ofQuotient {Γ : Subgroup SL(2, ℤ)}
    {S : Set ℍ} (hS : Dense S)
    {φ ψ : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient}
    (h : ∀ z ∈ S, φ (ofQuotient (Quotient.mk _ z)) = ψ (ofQuotient (Quotient.mk _ z))) :
    φ = ψ := by
  have hdense_X : Dense ((ofQuotient ∘ Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ)) ''
      S) := by
    have h1 : DenseRange (ofQuotient (Γ := Γ.map sl2zToPSL2R)) :=
      dense_range_ofQuotient (Γ := Γ.map sl2zToPSL2R)
    have hdense_q : Dense (Quotient.mk (MulAction.orbitRel (Γ.map sl2zToPSL2R) ℍ) '' S) :=
      Quotient.mk_surjective.denseRange.dense_image continuous_quotient_mk' hS
    rw [Set.image_comp]
    exact h1.dense_image continuous_ofQuotient hdense_q
  apply MeromorphicFunction.ext
  have hEqOn : Set.EqOn φ ψ ((ofQuotient ∘ Quotient.mk _) '' S) := by
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz
  exact congrFun (Continuous.ext_on hdense_X φ.continuous ψ.continuous hEqOn)

theorem galoisAut_quotMeromorphic {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (g : SL(2, ℤ))
    (f : ModularForm (Γ.map (mapGL ℝ)) k) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    galoisAut Γ g (quotMeromorphic hΓ f e) =
      quotMeromorphic hΓ (modularFormSlash g⁻¹ f) (modularFormSlash g⁻¹ e) := by
  have hge : modularFormSlash g⁻¹ e ≠ 0 := modularFormSlash_ne_zero g⁻¹ he
  apply eq_of_eqOn_dense_ofQuotient (dense_setOf_ne_zero hge)
  intro z hne_slash
  have hne : e (g⁻¹ • z) ≠ 0 := by
    intro h0
    apply hne_slash
    change ((e : ℍ → ℂ) ∣[k] g⁻¹) z = 0
    rw [SL_slash_apply, h0, zero_mul]
  rw [galoisAut_apply_ofQuotient,
    quotMeromorphic_ofQuotient_of_ne_zero hΓ f e hne,
    quotMeromorphic_ofQuotient_of_ne_zero hΓ (modularFormSlash g⁻¹ f) (modularFormSlash g⁻¹ e)
      hne_slash]
  congr 1
  change f (g⁻¹ • z) / e (g⁻¹ • z) =
    ((f : ℍ → ℂ) ∣[k] g⁻¹) z / ((e : ℍ → ℂ) ∣[k] g⁻¹) z
  rw [SL_slash_apply, SL_slash_apply]
  have hden : (UpperHalfPlane.denom (g⁻¹ : SL(2, ℤ)) z) ^ (-k) ≠ 0 :=
    zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero (g⁻¹ : SL(2, ℤ)) z)
  exact (mul_div_mul_right _ _ hden).symm

theorem quotMeromorphic_mul_cancel {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (f e₁ e₂ : ModularForm (Γ.map (mapGL ℝ)) k) (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) :
    quotMeromorphic hΓ f e₁ * quotMeromorphic hΓ e₁ e₂ = quotMeromorphic hΓ f e₂ := by
  have hdense : Dense ({z : ℍ | e₁ z ≠ 0} ∩ {z : ℍ | e₂ z ≠ 0}) :=
    (dense_setOf_ne_zero he₁).inter_of_isOpen_left (dense_setOf_ne_zero he₂)
      (isOpen_setOf_ne_zero e₁)
  apply eq_of_eqOn_dense_ofQuotient hdense
  rintro z ⟨h1, h2⟩
  have hv1 := quotMeromorphic_ofQuotient_of_ne_zero hΓ f e₁ h1
  have hv2 := quotMeromorphic_ofQuotient_of_ne_zero hΓ e₁ e₂ h2
  have hv3 := quotMeromorphic_ofQuotient_of_ne_zero hΓ f e₂ h2
  rw [MeromorphicFunction.mul_apply_of_eq_coe hv1 hv2, hv3]
  congr 1
  exact div_mul_div_cancel₀ h1

/-- `galoisAut Γ g = 1` implies `g ∈ Γ.withCenter`. -/
theorem mem_withCenter_of_galoisAut_eq_one {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    {g : SL(2, ℤ)} (hg : galoisAut Γ g = 1) : g ∈ Γ.withCenter := by
  by_contra hnot
  have hne : (ofQuotient (Quotient.mk _ testPointTwoI) :
        (Γ.map sl2zToPSL2R).CompactifiedQuotient) ≠
      ofQuotient (Quotient.mk _ (g⁻¹ • testPointTwoI)) := by
    intro heq
    have hqeq := Subgroup.CompactifiedQuotient.ofQuotient_injective heq
    obtain ⟨⟨_, γ, hγ, rfl⟩, hsmul⟩ := Quotient.exact hqeq
    have hsmul' : (γ * g⁻¹) • testPointTwoI = testPointTwoI := by
      rw [mul_smul]
      simpa [UpperHalfPlane.sl2zToPSL2R_smul] using hsmul
    have hstab := stabilizer_testPointTwoI (γ * g⁻¹) hsmul'
    apply hnot
    rw [Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg]
    refine ⟨γ, hγ, ?_⟩
    rcases hstab with h1 | hneg1
    · left
      have := congrArg (· * g) h1
      simpa [mul_assoc] using this.symm
    · right
      have := congrArg (· * g) hneg1
      have h2 : γ = -g := by simpa [mul_assoc] using this
      simpa using congrArg Neg.neg h2.symm
  obtain ⟨F, hFne⟩ := exists_meromorphicFunction_separating_orbit Γ (g₁ := 1) (g₂ := g⁻¹)
    (by simpa using hne)
  have hfix := congrArg (fun φ ↦ φ F (ofQuotient (Quotient.mk _ testPointTwoI))) hg
  rw [galoisAut_apply_ofQuotient] at hfix
  exact hFne (by simpa using hfix.symm)

/-- `galoisAut Γ g = 1` if and only if `g ∈ Γ.withCenter`. -/
theorem galoisAut_eq_one_iff {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    {g : SL(2, ℤ)} : galoisAut Γ g = 1 ↔ g ∈ Γ.withCenter :=
  ⟨mem_withCenter_of_galoisAut_eq_one, galoisAut_eq_one_of_mem_withCenter⟩

/-- Biholomorphism invariance of algebraic order under `galoisAut`. -/
theorem place_ord_galoisAut {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    (g : SL(2, ℤ)) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient)
    {F : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient} (hF : F ≠ 0) :
    (pointPlaceEquiv Γ x).ord (galoisAut Γ g F) =
      (pointPlaceEquiv Γ (galoisConj Γ g x)).ord F := by
  have hFg : galoisAut Γ g F ≠ 0 := fun h0 ↦
    hF ((galoisAut Γ g).injective (h0.trans (map_zero _).symm))
  have h1 := pointPlaceEquiv_ord Γ x hFg
  have h2 := pointPlaceEquiv_ord Γ (galoisConj Γ g x) hF
  rw [MeromorphicFunction.order_apply] at h1 h2
  have hfp : (galoisAut Γ g F).finitePart = F.finitePart ∘ galoisConj Γ g := by
    rw [galoisAut_eq_conjComap, finitePart_compactifiedQuotientConjComap]; rfl
  have hnc : ¬ Filter.EventuallyConst (galoisConj Γ g) (𝓝 x) := by
    intro hc
    have hmul0 := RiemannSurface.localMultiplicity_eq_zero_of_eventuallyConst hc
    have hmul1 := localMultiplicity_galoisConj Γ g x
    omega
  have hord_eq : RiemannSurface.meromorphicOrderAt (galoisAut Γ g F).finitePart x =
      RiemannSurface.meromorphicOrderAt F.finitePart (galoisConj Γ g x) := by
    rw [hfp, RiemannSurface.meromorphicOrderAt_comp (F.meromorphicAt_finitePart _)
      (Filter.Eventually.of_forall fun y ↦ mdifferentiable_galoisConj Γ g y) hnc,
      localMultiplicity_galoisConj Γ g x]
    simp
  have : (((pointPlaceEquiv Γ x).ord (galoisAut Γ g F) : ℤ) : WithTop ℤ) =
      (((pointPlaceEquiv Γ (galoisConj Γ g x)).ord F : ℤ) : WithTop ℤ) :=
    h1.trans (hord_eq.trans h2.symm)
  exact WithTop.coe_injective this

/-- **Galois Descent**: a meromorphic function `F ∈ M(X(Γ))` is invariant under `H ≥ Γ`
if and only if it is the pullback of a meromorphic function on `X(H)`. -/
theorem mem_range_compactifiedQuotientComap_iff
    {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hle : Γ ≤ H) (F : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    (∀ h ∈ H, galoisAut Γ h F = F) ↔
      F ∈ Set.range (compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) :=
  ⟨exists_compactifiedQuotientComap_eq_of_invariant hle F,
    fun ⟨G, hG⟩ _ hh ↦ hG ▸ galoisAut_compactifiedQuotientComap hle hh G⟩

end PaperLib.VectorValuedModular
