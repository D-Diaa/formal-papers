/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelFunction
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
public import TauCeti.NumberTheory.ModularForms.Degeneracy

import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.BeilinsonRegulatorForm
import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelDistribution
import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelUnit
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

/-!
# Integral Smoothed Siegel Units, Degeneracy Maps, and Distribution Laws on `Y(M, N)`

This module establishes the geometric degeneracy pullbacks on the compactified modular curves
`X(M, N) = ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient`, proves interior nonvanishing
and holomorphy (`≠ 0, ∞` on `ℍ`) for smoothed Siegel units, packages canonical horizontal and
vertical Siegel units `gammaMNUnitLeft` and `gammaMNUnitRight` on `X(M, N)`, and derives their
horizontal and vertical distribution identities under `scaleGL` and `(scaleGL)⁻¹`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.gammaMNComap`,
  `PaperLib.NumberTheory.ModularForms.gammaMNScaleComap`,
  `PaperLib.NumberTheory.ModularForms.gammaMNInvScaleComap`: `ℂ`-algebra pullback maps on
  meromorphic function fields for level inclusions and `τ ↦ d τ`, `τ ↦ τ / d`.
* `PaperLib.NumberTheory.ModularForms.gammaMNUnitLeft`,
  `PaperLib.NumberTheory.ModularForms.gammaMNUnitRight`: canonical horizontal and vertical
  smoothed Siegel units on `X(M, N)`.

## Main results

* `PaperLib.NumberTheory.ModularForms.GammaMN_map_sl2zToPSL2R_le_of_dvd`,
  `PaperLib.NumberTheory.ModularForms.GammaMN_map_sl2zToPSL2R_le_conjAct_scaleGL_of_dvd`,
  `PaperLib.NumberTheory.ModularForms.GammaMN_map_sl2zToPSL2R_le_conjAct_inv_scaleGL_of_dvd`:
  projective subgroup inclusions and `scaleGL` conjugations for `GammaMN M N`.
* `PaperLib.NumberTheory.ModularForms.gammaMNUnitLeft_ne_zero_ne_infty`,
  `PaperLib.NumberTheory.ModularForms.gammaMNUnitRight_ne_zero_ne_infty`: interior unit regularity.
* `PaperLib.NumberTheory.ModularForms.prod_gammaMNUnitRight_eq_gammaMNScaleComap`,
  `PaperLib.NumberTheory.ModularForms.prod_gammaMNUnitLeft_eq_gammaMNInvScaleComap`: horizontal and
  vertical distribution identities on `X(M, N)`.

## References

* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [D. S. Kubert and S. Lang, *Modular Units*][kubert-lang1981] (1981), Grundlehren math. Wiss.
  244, Springer-Verlag.
-/

public section

open scoped Complex MatrixGroups UpperHalfPlane OnePoint Topology Manifold Pointwise ConjAct
open _root_.CongruenceSubgroup Subgroup.CompactifiedQuotient

namespace PaperLib.NumberTheory.ModularForms

private noncomputable def scaleGLPos (d : ℕ) [NeZero d] : GL(2, ℝ)⁺ :=
  ⟨TauCeti.scaleGL d, TauCeti.val_det_scaleGL_pos⟩

private noncomputable def scalePSL (d : ℕ) [NeZero d] : PSL(2, ℝ) :=
  glPosToPSL2R (scaleGLPos d)

private lemma scalePSL_smul (d : ℕ) [NeZero d] (τ : ℍ) :
    scalePSL d • τ = TauCeti.scaleGL d • τ :=
  UpperHalfPlane.glPosToPSL2R_smul (scaleGLPos d) τ

private lemma inv_scalePSL_smul (d : ℕ) [NeZero d] (τ : ℍ) :
    (scalePSL d)⁻¹ • τ = (TauCeti.scaleGL d)⁻¹ • τ := by
  rw [scalePSL, ← map_inv, UpperHalfPlane.glPosToPSL2R_smul]
  rfl

private lemma glPosToPSL2R_mapGL (γ : SL(2, ℤ)) :
    glPosToPSL2R ⟨Matrix.SpecialLinearGroup.mapGL ℝ γ,
      by simp [Matrix.SpecialLinearGroup.det_mapGL]⟩ = sl2zToPSL2R γ := by
  apply eq_of_smul_eq_smul (α := ℍ)
  intro τ
  rw [UpperHalfPlane.glPosToPSL2R_smul, UpperHalfPlane.sl2zToPSL2R_smul]
  rfl

private lemma scalePSL_mul_sl2zToPSL2R_mul_inv (d : ℕ) [NeZero d] (γ γ' : SL(2, ℤ))
    (hmat : TauCeti.scaleGL d * Matrix.SpecialLinearGroup.mapGL ℝ γ * (TauCeti.scaleGL d)⁻¹ =
      Matrix.SpecialLinearGroup.mapGL ℝ γ') :
    scalePSL d * sl2zToPSL2R γ * (scalePSL d)⁻¹ = sl2zToPSL2R γ' := by
  rw [← glPosToPSL2R_mapGL γ, ← glPosToPSL2R_mapGL γ']
  dsimp only [scalePSL]
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  exact Subtype.ext hmat

/-- Monotonicity of `(GammaMN M N).map sl2zToPSL2R` under divisibility `M₁ ∣ M₂` and
`N₁ ∣ N₂`. -/
theorem GammaMN_map_sl2zToPSL2R_le_of_dvd {M₁ M₂ N₁ N₂ : ℕ} (hM : M₁ ∣ M₂) (hN : N₁ ∣ N₂) :
    (GammaMN M₂ N₂).map sl2zToPSL2R ≤ (GammaMN M₁ N₁).map sl2zToPSL2R :=
  Subgroup.map_mono (GammaMN_le_GammaMN_of_dvd hM hN)

/-- Projective `scaleGL` conjugation inclusion: for `d * N ∣ N'`,
`(GammaMN M N').map sl2zToPSL2R ≤ ConjAct.toConjAct s⁻¹ • (GammaMN M N).map sl2zToPSL2R`, where
`s = glPosToPSL2R ⟨TauCeti.scaleGL d, TauCeti.val_det_scaleGL_pos⟩`. -/
theorem GammaMN_map_sl2zToPSL2R_le_conjAct_scaleGL_of_dvd {M N d N' : ℕ} [NeZero d]
    (hN' : d * N ∣ N') :
    (GammaMN M N').map sl2zToPSL2R ≤
      ConjAct.toConjAct
          (glPosToPSL2R ⟨TauCeti.scaleGL d, TauCeti.val_det_scaleGL_pos⟩)⁻¹ •
        ((GammaMN M N).map sl2zToPSL2R) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  obtain ⟨c, hc, hmem⟩ := conjScale_mem_GammaMN_of_mem_GammaMN_mul_right hN' hγ
  refine ⟨sl2zToPSL2R (TauCeti.conjScale d γ c hc), Subgroup.mem_map_of_mem _ hmem, ?_⟩
  have hconj := scalePSL_mul_sl2zToPSL2R_mul_inv d γ (TauCeti.conjScale d γ c hc)
    (TauCeti.mapGL_conjScale γ c hc)
  change ConjAct.toConjAct (scalePSL d)⁻¹ • sl2zToPSL2R (TauCeti.conjScale d γ c hc) =
    sl2zToPSL2R γ
  rw [← hconj]
  simp [ConjAct.smul_def]
  group

private lemma inv_scaleGL_mapGL_conj_mem {M N d M' : ℕ} [NeZero d] (hM' : d * M ∣ M')
    {γ : SL(2, ℤ)} (hγ : γ ∈ GammaMN M' N) :
    ∃ γ' ∈ GammaMN M N,
      (TauCeti.scaleGL d)⁻¹ * Matrix.SpecialLinearGroup.mapGL ℝ γ * TauCeti.scaleGL d =
        Matrix.SpecialLinearGroup.mapGL ℝ γ' := by
  have hGL : ((GammaMN M' N).map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (TauCeti.scaleGL d) •
        ((GammaMN M N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) :=
    GammaMN_map_le_conjAct_inv_scaleGL_of_dvd hM'
  have hmem := hGL (Subgroup.mem_map_of_mem _ hγ)
  rw [Subgroup.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨_, ⟨γ', hγ', rfl⟩, hconj⟩ := hmem
  refine ⟨γ', hγ', ?_⟩
  have hconj' : Matrix.SpecialLinearGroup.mapGL ℝ γ =
      TauCeti.scaleGL d * Matrix.SpecialLinearGroup.mapGL ℝ γ' * (TauCeti.scaleGL d)⁻¹ := by
    simpa [ConjAct.smul_def, mul_assoc] using hconj.symm
  rw [hconj']
  group

/-- Projective inverse-`scaleGL` conjugation inclusion: for `d * M ∣ M'`,
`(GammaMN M' N).map sl2zToPSL2R ≤ ConjAct.toConjAct s • (GammaMN M N).map sl2zToPSL2R`, where
`s = glPosToPSL2R ⟨TauCeti.scaleGL d, TauCeti.val_det_scaleGL_pos⟩`. -/
theorem GammaMN_map_sl2zToPSL2R_le_conjAct_inv_scaleGL_of_dvd {M N d M' : ℕ} [NeZero d]
    (hM' : d * M ∣ M') :
    (GammaMN M' N).map sl2zToPSL2R ≤
      ConjAct.toConjAct
          (glPosToPSL2R ⟨TauCeti.scaleGL d, TauCeti.val_det_scaleGL_pos⟩) •
        ((GammaMN M N).map sl2zToPSL2R) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  obtain ⟨γ', hγ', hmat⟩ := inv_scaleGL_mapGL_conj_mem hM' hγ
  refine ⟨sl2zToPSL2R γ', Subgroup.mem_map_of_mem _ hγ', ?_⟩
  have hmat' : TauCeti.scaleGL d * Matrix.SpecialLinearGroup.mapGL ℝ γ' * (TauCeti.scaleGL d)⁻¹ =
      Matrix.SpecialLinearGroup.mapGL ℝ γ := by
    rw [← hmat]
    group
  have hconj : scalePSL d * sl2zToPSL2R γ' * (scalePSL d)⁻¹ = sl2zToPSL2R γ := by
    rw [← glPosToPSL2R_mapGL γ', ← glPosToPSL2R_mapGL γ]
    dsimp only [scalePSL]
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext hmat'
  change ConjAct.toConjAct (scalePSL d) • sl2zToPSL2R γ' = sl2zToPSL2R γ
  simpa [ConjAct.smul_def] using hconj

section DegeneracyMaps

/-- Standard level-inclusion pullback map on meromorphic function fields
`ℂ(X(M₁, N₁)) →ₐ[ℂ] ℂ(X(M₂, N₂))` for `M₁ ∣ M₂` and `N₁ ∣ N₂`. -/
noncomputable def gammaMNComap {M₁ M₂ N₁ N₂ : ℕ}
    (hM : M₁ ∣ M₂) (hN : N₁ ∣ N₂) :
    TauCeti.RiemannSurface.MeromorphicFunction
        ((GammaMN M₁ N₁).map sl2zToPSL2R).CompactifiedQuotient →ₐ[ℂ]
      TauCeti.RiemannSurface.MeromorphicFunction
        ((GammaMN M₂ N₂).map sl2zToPSL2R).CompactifiedQuotient :=
  Subgroup.compactifiedQuotientComap (GammaMN_map_sl2zToPSL2R_le_of_dvd hM hN)

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.gammaMNComap`. -/
theorem gammaMNComap_def {M₁ M₂ N₁ N₂ : ℕ}
    (hM : M₁ ∣ M₂) (hN : N₁ ∣ N₂) :
    gammaMNComap hM hN =
      Subgroup.compactifiedQuotientComap (GammaMN_map_sl2zToPSL2R_le_of_dvd hM hN) := by
  rw [gammaMNComap]

/-- Evaluation of `gammaMNComap` on interior points `ofQuotient ⟦τ⟧`. -/
@[simp]
theorem gammaMNComap_apply_ofQuotient {M₁ M₂ N₁ N₂ : ℕ}
    (hM : M₁ ∣ M₂) (hN : N₁ ∣ N₂)
    (F : TauCeti.RiemannSurface.MeromorphicFunction
      ((GammaMN M₁ N₁).map sl2zToPSL2R).CompactifiedQuotient) (τ : ℍ) :
    gammaMNComap hM hN F (ofQuotient (Quotient.mk _ τ)) =
      F (ofQuotient (Quotient.mk _ τ)) := by
  rw [gammaMNComap_def, Subgroup.compactifiedQuotientComap_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient]
  rfl

/-- Reflexivity of `gammaMNComap`. -/
@[simp]
theorem gammaMNComap_refl (M N : ℕ) :
    gammaMNComap (dvd_refl M) (dvd_refl N) = AlgHom.id ℂ _ := by
  ext F
  rw [gammaMNComap_def, Subgroup.compactifiedQuotientComap_refl, AlgHom.id_apply]

/-- Functorial composition of `gammaMNComap`. -/
theorem gammaMNComap_comp {M₁ M₂ M₃ N₁ N₂ N₃ : ℕ}
    (hM₁ : M₁ ∣ M₂) (hN₁ : N₁ ∣ N₂) (hM₂ : M₂ ∣ M₃) (hN₂ : N₂ ∣ N₃) :
    (gammaMNComap hM₂ hN₂).comp (gammaMNComap hM₁ hN₁) =
      gammaMNComap (hM₁.trans hM₂) (hN₁.trans hN₂) := by
  apply AlgHom.ext
  intro F
  rw [AlgHom.comp_apply, gammaMNComap_def, gammaMNComap_def, gammaMNComap_def]
  exact (Subgroup.compactifiedQuotientComap_trans
    (GammaMN_map_sl2zToPSL2R_le_of_dvd hM₂ hN₂)
    (GammaMN_map_sl2zToPSL2R_le_of_dvd hM₁ hN₁) F).symm

/-- Injectivity of `gammaMNComap`. -/
theorem gammaMNComap_injective {M₁ M₂ N₁ N₂ : ℕ}
    (hM : M₁ ∣ M₂) (hN : N₁ ∣ N₂) :
    Function.Injective (gammaMNComap hM hN) := by
  rw [gammaMNComap_def]
  exact @Subgroup.compactifiedQuotientComap_injective _ _ _ _
    (GammaMN_map_sl2zToPSL2R_le_of_dvd hM hN)

/-- Scaling degeneracy pullback `F(τ) ↦ F(d τ)` on modular curves `X(M, N') → X(M, N)` for
`d * N ∣ N'`. -/
noncomputable def gammaMNScaleComap {M N d N' : ℕ} [NeZero d]
    (hN' : d * N ∣ N') :
    TauCeti.RiemannSurface.MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient →ₐ[ℂ]
      TauCeti.RiemannSurface.MeromorphicFunction
        ((GammaMN M N').map sl2zToPSL2R).CompactifiedQuotient :=
  let s : PSL(2, ℝ) := glPosToPSL2R ⟨TauCeti.scaleGL d, TauCeti.val_det_scaleGL_pos⟩
  let Γconj : Subgroup PSL(2, ℝ) := ConjAct.toConjAct s⁻¹ • ((GammaMN M N).map sl2zToPSL2R)
  have hconj : ConjAct.toConjAct s • Γconj = (GammaMN M N).map sl2zToPSL2R := by
    dsimp only [Γconj]
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  have : DiscreteTopology Γconj := TauCeti.discreteTopology_of_conjAct_smul_eq rfl
  (Subgroup.compactifiedQuotientComap
      (GammaMN_map_sl2zToPSL2R_le_conjAct_scaleGL_of_dvd hN')).comp
    (Subgroup.compactifiedQuotientConjComap hconj).toAlgHom

/-- Pointwise evaluation of `gammaMNScaleComap` on `ℍ` sends `F` to `τ ↦ F (d • τ)`. -/
@[simp]
theorem gammaMNScaleComap_apply_ofQuotient {M N d N' : ℕ} [NeZero d]
    (hN' : d * N ∣ N')
    (F : TauCeti.RiemannSurface.MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient) (τ : ℍ) :
    gammaMNScaleComap hN' F (ofQuotient (Quotient.mk _ τ)) =
      F (ofQuotient (Quotient.mk _ (TauCeti.scaleGL d • τ))) := by
  let s : PSL(2, ℝ) := glPosToPSL2R ⟨TauCeti.scaleGL d, TauCeti.val_det_scaleGL_pos⟩
  let Γconj : Subgroup PSL(2, ℝ) := ConjAct.toConjAct s⁻¹ • ((GammaMN M N).map sl2zToPSL2R)
  have hconj : ConjAct.toConjAct s • Γconj = (GammaMN M N).map sl2zToPSL2R := by
    dsimp only [Γconj]
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  have : DiscreteTopology Γconj := TauCeti.discreteTopology_of_conjAct_smul_eq rfl
  change Subgroup.compactifiedQuotientComap
      (GammaMN_map_sl2zToPSL2R_le_conjAct_scaleGL_of_dvd hN')
      (Subgroup.compactifiedQuotientConjComap hconj F) (ofQuotient (Quotient.mk _ τ)) = _
  rw [Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient]
  change Subgroup.compactifiedQuotientConjComap hconj F (ofQuotient (Quotient.mk _ τ)) = _
  rw [Subgroup.compactifiedQuotientConjComap_apply, Subgroup.compactifiedQuotientConj_ofQuotient,
    Subgroup.quotientConjHomeomorph_mk]
  have hsmul : s • τ = TauCeti.scaleGL d • τ :=
    UpperHalfPlane.glPosToPSL2R_smul ⟨TauCeti.scaleGL d, TauCeti.val_det_scaleGL_pos⟩ τ
  rw [hsmul]

/-- Injectivity of `gammaMNScaleComap`. -/
theorem gammaMNScaleComap_injective {M N d N' : ℕ} [NeZero d]
    (hN' : d * N ∣ N') :
    Function.Injective (gammaMNScaleComap (M := M) (N := N) (d := d) hN') := by
  intro F₁ F₂ h
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  have hdiv : ∃ τ₀ : ℍ, TauCeti.scaleGL d • τ₀ = τ :=
    ⟨(TauCeti.scaleGL d)⁻¹ • τ, by simp⟩
  obtain ⟨τ₀, rfl⟩ := hdiv
  have h' := congrFun (congrArg DFunLike.coe h) (ofQuotient (Quotient.mk _ τ₀))
  simpa only [gammaMNScaleComap_apply_ofQuotient] using h'

/-- Inverse-scaling degeneracy pullback `F(τ) ↦ F(τ / d)` on modular curves `X(M', N) → X(M, N)`
for `d * M ∣ M'`. -/
noncomputable def gammaMNInvScaleComap {M N d M' : ℕ} [NeZero d]
    (hM' : d * M ∣ M') :
    TauCeti.RiemannSurface.MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient →ₐ[ℂ]
      TauCeti.RiemannSurface.MeromorphicFunction
        ((GammaMN M' N).map sl2zToPSL2R).CompactifiedQuotient :=
  let s : PSL(2, ℝ) := glPosToPSL2R ⟨TauCeti.scaleGL d, TauCeti.val_det_scaleGL_pos⟩
  let Γconj : Subgroup PSL(2, ℝ) := ConjAct.toConjAct s • ((GammaMN M N).map sl2zToPSL2R)
  have hconj : ConjAct.toConjAct s⁻¹ • Γconj = (GammaMN M N).map sl2zToPSL2R := by
    dsimp only [Γconj]
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have : DiscreteTopology Γconj := TauCeti.discreteTopology_of_conjAct_smul_eq rfl
  (Subgroup.compactifiedQuotientComap
      (GammaMN_map_sl2zToPSL2R_le_conjAct_inv_scaleGL_of_dvd hM')).comp
    (Subgroup.compactifiedQuotientConjComap hconj).toAlgHom

/-- Pointwise evaluation of `gammaMNInvScaleComap` on `ℍ` sends `F` to `τ ↦ F ((scaleGL d)⁻¹ • τ)`.
-/
@[simp]
theorem gammaMNInvScaleComap_apply_ofQuotient {M N d M' : ℕ} [NeZero d]
    (hM' : d * M ∣ M')
    (F : TauCeti.RiemannSurface.MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient) (τ : ℍ) :
    gammaMNInvScaleComap hM' F (ofQuotient (Quotient.mk _ τ)) =
      F (ofQuotient (Quotient.mk _ ((TauCeti.scaleGL d)⁻¹ • τ))) := by
  let s : PSL(2, ℝ) := glPosToPSL2R ⟨TauCeti.scaleGL d, TauCeti.val_det_scaleGL_pos⟩
  let Γconj : Subgroup PSL(2, ℝ) := ConjAct.toConjAct s • ((GammaMN M N).map sl2zToPSL2R)
  have hconj : ConjAct.toConjAct s⁻¹ • Γconj = (GammaMN M N).map sl2zToPSL2R := by
    dsimp only [Γconj]
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have : DiscreteTopology Γconj := TauCeti.discreteTopology_of_conjAct_smul_eq rfl
  change Subgroup.compactifiedQuotientComap
      (GammaMN_map_sl2zToPSL2R_le_conjAct_inv_scaleGL_of_dvd hM')
      (Subgroup.compactifiedQuotientConjComap hconj F) (ofQuotient (Quotient.mk _ τ)) = _
  rw [Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient]
  change Subgroup.compactifiedQuotientConjComap hconj F (ofQuotient (Quotient.mk _ τ)) = _
  rw [Subgroup.compactifiedQuotientConjComap_apply, Subgroup.compactifiedQuotientConj_ofQuotient,
    Subgroup.quotientConjHomeomorph_mk]
  have hsmul : s⁻¹ • τ = (TauCeti.scaleGL d)⁻¹ • τ := by
    change (glPosToPSL2R (⟨TauCeti.scaleGL d, TauCeti.val_det_scaleGL_pos⟩ : GL(2, ℝ)⁺))⁻¹ • τ =
      _
    rw [← map_inv]
    exact UpperHalfPlane.glPosToPSL2R_smul _ τ
  rw [hsmul]

/-- Injectivity of `gammaMNInvScaleComap`. -/
theorem gammaMNInvScaleComap_injective {M N d M' : ℕ} [NeZero d]
    (hM' : d * M ∣ M') :
    Function.Injective (gammaMNInvScaleComap (M := M) (N := N) (d := d) hM') := by
  intro F₁ F₂ h
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  have hdiv : ∃ τ₀ : ℍ, (TauCeti.scaleGL d)⁻¹ • τ₀ = τ :=
    ⟨TauCeti.scaleGL d • τ, by simp⟩
  obtain ⟨τ₀, rfl⟩ := hdiv
  have h' := congrFun (congrArg DFunLike.coe h) (ofQuotient (Quotient.mk _ τ₀))
  simpa only [gammaMNInvScaleComap_apply_ofQuotient] using h'

end DegeneracyMaps

section ModularUnitsAndDistribution

/-- Interior nonvanishing and holomorphy of `gammaMNUnitLeft` on `ℍ`. -/
private lemma smoothedSiegelUnit_ne_zero_ne_infty {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {c : ℤ} {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c r ↑(γ • τ) = smoothedSiegelFunction c r τ) :
    ∀ τ : ℍ,
      (smoothedSiegelUnit hr hcr hinv :
          TauCeti.RiemannSurface.MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (smoothedSiegelUnit hr hcr hinv :
          TauCeti.RiemannSurface.MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
  smoothedSiegelUnit_holo_ne_zero hr hcr hinv

private lemma left_nonint {M : ℕ} [NeZero M] {c : ℤ} (a₀ : ℤ) (ha : ¬ (M : ℤ) ∣ a₀)
    (hca : ¬ (M : ℤ) ∣ c * a₀) :
    (∀ s : Fin 2 → ℤ, ![(a₀ : ℝ) / M, 0] ≠ fun i ↦ (s i : ℝ)) ∧
      (∀ s : Fin 2 → ℤ, c • ![(a₀ : ℝ) / M, 0] ≠ fun i ↦ (s i : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  refine ⟨fun s hs ↦ ha ⟨s 0, ?_⟩, fun s hs ↦ hca ⟨s 0, ?_⟩⟩
  · have h0 := congrFun hs 0
    exact_mod_cast (by simpa [div_eq_iff hM0] using h0 : (a₀ : ℝ) = (s 0 : ℝ) * M) |>.trans
      (mul_comm _ _)
  · have h0 := congrFun hs 0
    have h0' : ((c * a₀ : ℤ) : ℝ) / M = (s 0 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using h0
    exact_mod_cast (by simpa [div_eq_iff hM0] using h0' :
      ((c * a₀ : ℤ) : ℝ) = (s 0 : ℝ) * M) |>.trans (mul_comm _ _)

private lemma right_nonint {N : ℕ} [NeZero N] {c : ℤ} (a₁ : ℤ) (ha : ¬ (N : ℤ) ∣ a₁)
    (hca : ¬ (N : ℤ) ∣ c * a₁) :
    (∀ s : Fin 2 → ℤ, ![0, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ)) ∧
      (∀ s : Fin 2 → ℤ, c • ![0, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ⟨fun s hs ↦ ha ⟨s 1, ?_⟩, fun s hs ↦ hca ⟨s 1, ?_⟩⟩
  · have h1 := congrFun hs 1
    exact_mod_cast (by simpa [div_eq_iff hN0] using h1 : (a₁ : ℝ) = (s 1 : ℝ) * N) |>.trans
      (mul_comm _ _)
  · have h1 := congrFun hs 1
    have h1' : ((c * a₁ : ℤ) : ℝ) / N = (s 1 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using h1
    exact_mod_cast (by simpa [div_eq_iff hN0] using h1' :
      ((c * a₁ : ℤ) : ℝ) = (s 1 : ℝ) * N) |>.trans (mul_comm _ _)

/-- Canonical horizontal smoothed Siegel unit `{}_c g_{(a₀ / M, 0)}` on `X(M, N)`. -/
noncomputable def gammaMNUnitLeft (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ} (hc6 : IsCoprime c 6)
    (a₀ : ℤ) (ha : ¬ (M : ℤ) ∣ a₀) (hca : ¬ (M : ℤ) ∣ c * a₀) :
    (TauCeti.RiemannSurface.MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
  smoothedSiegelUnit
    (left_nonint a₀ ha hca).1
    (left_nonint a₀ ha hca).2
    fun _ hγ τ ↦ smoothedSiegelFunction_smul_of_mem_GammaMN_left hc6 a₀ hca hγ τ

/-- Evaluation of `gammaMNUnitLeft` on interior points `ofQuotient ⟦τ⟧`. -/
@[simp]
theorem coe_gammaMNUnitLeft (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ} (hc6 : IsCoprime c 6)
    (a₀ : ℤ) (ha : ¬ (M : ℤ) ∣ a₀) (hca : ¬ (M : ℤ) ∣ c * a₀) (τ : ℍ) :
    (gammaMNUnitLeft M N hc6 a₀ ha hca :
        TauCeti.RiemannSurface.MeromorphicFunction
          ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) =
      ((smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] τ : ℂ) : OnePoint ℂ) :=
  coe_smoothedSiegelUnit _ _ _ τ

/-- Every `gammaMNUnitLeft` is holomorphic and nonvanishing on `ℍ` (neither `0` nor `∞`). -/
theorem gammaMNUnitLeft_ne_zero_ne_infty (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ}
    (hc6 : IsCoprime c 6) (a₀ : ℤ) (ha : ¬ (M : ℤ) ∣ a₀) (hca : ¬ (M : ℤ) ∣ c * a₀) (τ : ℍ) :
    (gammaMNUnitLeft M N hc6 a₀ ha hca :
        TauCeti.RiemannSurface.MeromorphicFunction
          ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
    (gammaMNUnitLeft M N hc6 a₀ ha hca :
        TauCeti.RiemannSurface.MeromorphicFunction
          ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
  smoothedSiegelUnit_ne_zero_ne_infty _ _ _ τ

/-- Canonical vertical smoothed Siegel unit `{}_c g_{(0, a₁ / N)}` on `X(M, N)`. -/
noncomputable def gammaMNUnitRight (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ} (hc6 : IsCoprime c 6)
    (a₁ : ℤ) (ha : ¬ (N : ℤ) ∣ a₁) (hca : ¬ (N : ℤ) ∣ c * a₁) :
    (TauCeti.RiemannSurface.MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
  smoothedSiegelUnit
    (right_nonint a₁ ha hca).1
    (right_nonint a₁ ha hca).2
    fun _ hγ τ ↦ smoothedSiegelFunction_smul_of_mem_GammaMN_right hc6 a₁ hca hγ τ

/-- Evaluation of `gammaMNUnitRight` on interior points `ofQuotient ⟦τ⟧`. -/
@[simp]
theorem coe_gammaMNUnitRight (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ} (hc6 : IsCoprime c 6)
    (a₁ : ℤ) (ha : ¬ (N : ℤ) ∣ a₁) (hca : ¬ (N : ℤ) ∣ c * a₁) (τ : ℍ) :
    (gammaMNUnitRight M N hc6 a₁ ha hca :
        TauCeti.RiemannSurface.MeromorphicFunction
          ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) =
      ((smoothedSiegelFunction c ![0, (a₁ : ℝ) / N] τ : ℂ) : OnePoint ℂ) :=
  coe_smoothedSiegelUnit _ _ _ τ

/-- Every `gammaMNUnitRight` is holomorphic and nonvanishing on `ℍ` (neither `0` nor `∞`). -/
theorem gammaMNUnitRight_ne_zero_ne_infty (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ}
    (hc6 : IsCoprime c 6) (a₁ : ℤ) (ha : ¬ (N : ℤ) ∣ a₁) (hca : ¬ (N : ℤ) ∣ c * a₁) (τ : ℍ) :
    (gammaMNUnitRight M N hc6 a₁ ha hca :
        TauCeti.RiemannSurface.MeromorphicFunction
          ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
    (gammaMNUnitRight M N hc6 a₁ ha hca :
        TauCeti.RiemannSurface.MeromorphicFunction
          ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
  smoothedSiegelUnit_ne_zero_ne_infty _ _ _ τ

/-- Periodicity of `gammaMNUnitLeft` under shifting `a₀` by multiples of `M`. -/
theorem gammaMNUnitLeft_add_mul (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ} (hc6 : IsCoprime c 6)
    (a₀ k : ℤ) (ha : ¬ (M : ℤ) ∣ a₀) (hca : ¬ (M : ℤ) ∣ c * a₀)
    (ha' : ¬ (M : ℤ) ∣ a₀ + k * M) (hca' : ¬ (M : ℤ) ∣ c * (a₀ + k * M)) :
    gammaMNUnitLeft M N hc6 (a₀ + k * M) ha' hca' = gammaMNUnitLeft M N hc6 a₀ ha hca := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  apply Units.ext
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  rw [coe_gammaMNUnitLeft, coe_gammaMNUnitLeft]
  have hvec : ![((a₀ + k * M : ℤ) : ℝ) / M, 0] =
      ![(a₀ : ℝ) / M, 0] + fun i ↦ ((![k, 0] i : ℤ) : ℝ) := by
    ext i
    fin_cases i <;> [simp [add_div, mul_div_cancel_right₀ _ hM0]; simp]
  rw [hvec, smoothedSiegelFunction_add_intCast _ _ _ (left_nonint a₀ ha hca).2 τ.im_pos]

/-- Periodicity of `gammaMNUnitRight` under shifting `a₁` by multiples of `N`. -/
theorem gammaMNUnitRight_add_mul (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ} (hc6 : IsCoprime c 6)
    (a₁ j : ℤ) (ha : ¬ (N : ℤ) ∣ a₁) (hca : ¬ (N : ℤ) ∣ c * a₁)
    (ha' : ¬ (N : ℤ) ∣ a₁ + j * N) (hca' : ¬ (N : ℤ) ∣ c * (a₁ + j * N)) :
    gammaMNUnitRight M N hc6 (a₁ + j * N) ha' hca' = gammaMNUnitRight M N hc6 a₁ ha hca := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  apply Units.ext
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  rw [coe_gammaMNUnitRight, coe_gammaMNUnitRight]
  have hvec : ![0, ((a₁ + j * N : ℤ) : ℝ) / N] =
      ![0, (a₁ : ℝ) / N] + fun i ↦ ((![0, j] i : ℤ) : ℝ) := by
    ext i
    fin_cases i <;> [simp; simp [add_div, mul_div_cancel_right₀ _ hN0]]
  rw [hvec, smoothedSiegelFunction_add_intCast _ _ _ (right_nonint a₁ ha hca).2 τ.im_pos]

/-- Pullback of `gammaMNUnitLeft` along `gammaMNComap` (`M₁ = M₂ = M`, `N₁ ∣ N₂`). -/
theorem gammaMNUnitLeft_comap {M N₁ N₂ : ℕ} [NeZero M] [NeZero N₁] [NeZero N₂]
    (hN : N₁ ∣ N₂) {c : ℤ} (hc6 : IsCoprime c 6) (a₀ : ℤ) (ha : ¬ (M : ℤ) ∣ a₀)
    (hca : ¬ (M : ℤ) ∣ c * a₀) :
    Units.map (gammaMNComap (dvd_refl M) hN).toMonoidHom
        (gammaMNUnitLeft M N₁ hc6 a₀ ha hca) =
      gammaMNUnitLeft M N₂ hc6 a₀ ha hca := by
  apply Units.ext
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  simp

/-- Pullback of `gammaMNUnitRight` along `gammaMNComap` (`M₁ ∣ M₂`, `N₁ = N₂ = N`). -/
theorem gammaMNUnitRight_comap {M₁ M₂ N : ℕ} [NeZero M₁] [NeZero M₂] [NeZero N]
    (hM : M₁ ∣ M₂) {c : ℤ} (hc6 : IsCoprime c 6) (a₁ : ℤ) (ha : ¬ (N : ℤ) ∣ a₁)
    (hca : ¬ (N : ℤ) ∣ c * a₁) :
    Units.map (gammaMNComap hM (dvd_refl N)).toMonoidHom
        (gammaMNUnitRight M₁ N hc6 a₁ ha hca) =
      gammaMNUnitRight M₂ N hc6 a₁ ha hca := by
  apply Units.ext
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  simp

/-- Shifting an integer not divisible by `N` by a multiple of `N` is not divisible by `l * N`. -/
theorem not_dvd_add_mul {l N : ℕ} {a j : ℤ}
    (ha : ¬ (N : ℤ) ∣ a) :
    ¬ ((l * N : ℕ) : ℤ) ∣ a + j * N := by
  intro ⟨t, ht⟩
  apply ha
  refine ⟨t * l - j, ?_⟩
  push_cast at ht
  linear_combination ht

private lemma units_mul_apply_of_eq_coe {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ⊤ X] [ConnectedSpace X]
    {u₁ u₂ : (TauCeti.RiemannSurface.MeromorphicFunction X)ˣ} {x : X} {z₁ z₂ : ℂ}
    (h₁ : (u₁ : TauCeti.RiemannSurface.MeromorphicFunction X) x = (z₁ : OnePoint ℂ))
    (h₂ : (u₂ : TauCeti.RiemannSurface.MeromorphicFunction X) x = (z₂ : OnePoint ℂ)) :
    ((u₁ * u₂ : (TauCeti.RiemannSurface.MeromorphicFunction X)ˣ) :
      TauCeti.RiemannSurface.MeromorphicFunction X) x = ((z₁ * z₂ : ℂ) : OnePoint ℂ) := by
  rw [Units.val_mul, TauCeti.RiemannSurface.MeromorphicFunction.mul_apply
    (by rw [h₁]; exact OnePoint.coe_ne_infty _)
    (by rw [h₂]; exact OnePoint.coe_ne_infty _),
    TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe h₁,
    TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe h₂]

private lemma units_prod_apply_of_eq_coe {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ⊤ X] [ConnectedSpace X] {ι : Type*} (s : Finset ι)
    (u : ι → (TauCeti.RiemannSurface.MeromorphicFunction X)ˣ) {x : X} (z : ι → ℂ)
    (h : ∀ i ∈ s, (u i : TauCeti.RiemannSurface.MeromorphicFunction X) x = (z i : OnePoint ℂ)) :
    ((∏ i ∈ s, u i : (TauCeti.RiemannSurface.MeromorphicFunction X)ˣ) :
      TauCeti.RiemannSurface.MeromorphicFunction X) x = ((∏ i ∈ s, z i : ℂ) : OnePoint ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact units_mul_apply_of_eq_coe (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Horizontal distribution identity on `X(M, l * N)`**: for `l > 0` coprime to `c` and
`N ∤ a₁`, `N ∤ c * a₁`,
`∏_{j=0}^{l-1} {}_c g_{(0, (a₁ + j N) / (l N))} = (-1)^(c(c-1)(l-1)/2) · V_l({}_c g_{(0, a₁ / N)})`.
-/
theorem prod_gammaMNUnitRight_eq_gammaMNScaleComap (M N l : ℕ) [NeZero M] [NeZero N] [NeZero l]
    {c : ℤ} (hc6 : IsCoprime c 6) (hcl : Nat.Coprime c.natAbs l)
    (a₁ : ℤ) (ha : ¬ (N : ℤ) ∣ a₁) (hca : ¬ (N : ℤ) ∣ c * a₁) :
    (∏ j ∈ Finset.range l,
        gammaMNUnitRight M (l * N) hc6 (a₁ + (j : ℤ) * N)
          (not_dvd_add_mul ha)
          (fun h ↦ not_dvd_add_mul (l := l) hca (j := c * (j : ℤ))
            (by simpa [mul_add, mul_assoc, mul_left_comm] using h))) =
      Units.map
          (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction
            ((GammaMN M (l * N)).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
          ((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2)) *
        Units.map (gammaMNScaleComap (M := M) (N := N) (d := l) (dvd_refl (l * N))).toMonoidHom
          (gammaMNUnitRight M N hc6 a₁ ha hca) := by
  have hlpos : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  apply Units.ext
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  rw [units_prod_apply_of_eq_coe (Finset.range l) _
      (fun j ↦ smoothedSiegelFunction c ![0, ((a₁ : ℝ) / N + (j : ℝ)) / l] τ) fun j _ ↦ by
    rw [coe_gammaMNUnitRight]
    have hvec : ![0, ((a₁ + (j : ℤ) * N : ℤ) : ℝ) / ((l * N : ℕ) : ℝ)] =
        ![0, ((a₁ : ℝ) / N + (j : ℝ)) / l] := by
      ext i
      fin_cases i
      · simp
      · push_cast; field_simp [hlR, hNR]
    rw [hvec]]
  rw [units_mul_apply_of_eq_coe
    (z₁ := (-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2))
    (z₂ := smoothedSiegelFunction c ![0, (a₁ : ℝ) / N] (TauCeti.scaleGL l • τ : ℍ))
    (by
      change (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction _)
        (((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) : ℂˣ) : ℂ))
        (ofQuotient (Quotient.mk _ τ)) = _
      rw [TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap,
        Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one])
    (by simp)]
  have hhor := prod_smoothedSiegelFunction_horizontal c l hlpos hcl ![0, (a₁ : ℝ) / N]
    (right_nonint a₁ ha hca).2 τ.im_pos
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hhor
  simpa [TauCeti.coe_scaleGL_smul] using congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) hhor

/-- **Vertical distribution identity on `X(l * M, N)`**: for `l > 0` coprime to `c` and
`M ∤ a₀`, `M ∤ c * a₀`,
`∏_{k=0}^{l-1} {}_c g_{((a₀ + k M)/(l M), 0)} = (-1)^(c(c-1)(l-1)/2) {}_c g_{(a₀/M, 0)}(·/l)`.
-/
theorem prod_gammaMNUnitLeft_eq_gammaMNInvScaleComap (M N l : ℕ) [NeZero M] [NeZero N] [NeZero l]
    {c : ℤ} (hc6 : IsCoprime c 6) (hcl : Nat.Coprime c.natAbs l)
    (a₀ : ℤ) (ha : ¬ (M : ℤ) ∣ a₀) (hca : ¬ (M : ℤ) ∣ c * a₀) :
    (∏ k ∈ Finset.range l,
        gammaMNUnitLeft (l * M) N hc6 (a₀ + (k : ℤ) * M)
          (not_dvd_add_mul ha)
          (fun h ↦ not_dvd_add_mul (l := l) hca (j := c * (k : ℤ))
            (by simpa [mul_add, mul_assoc, mul_left_comm] using h))) =
      Units.map
          (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction
            ((GammaMN (l * M) N).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
          ((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2)) *
        Units.map (gammaMNInvScaleComap (M := M) (N := N) (d := l) (dvd_refl (l * M))).toMonoidHom
          (gammaMNUnitLeft M N hc6 a₀ ha hca) := by
  have hlpos : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  apply Units.ext
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  rw [units_prod_apply_of_eq_coe (Finset.range l) _
      (fun k ↦ smoothedSiegelFunction c ![((a₀ : ℝ) / M + (k : ℝ)) / l, 0] τ) fun k _ ↦ by
    rw [coe_gammaMNUnitLeft]
    have hvec : ![((a₀ + (k : ℤ) * M : ℤ) : ℝ) / ((l * M : ℕ) : ℝ), 0] =
        ![((a₀ : ℝ) / M + (k : ℝ)) / l, 0] := by
      ext i
      fin_cases i
      · push_cast; field_simp [hlR, hMR]
      · simp
    rw [hvec]]
  rw [units_mul_apply_of_eq_coe
    (z₁ := (-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2))
    (z₂ := smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] ((TauCeti.scaleGL l)⁻¹ • τ : ℍ))
    (by
      change (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction _)
        (((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) : ℂˣ) : ℂ))
        (ofQuotient (Quotient.mk _ τ)) = _
      rw [TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap,
        Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one])
    (by simp)]
  have hvert := prod_smoothedSiegelFunction_vertical hc6 hlpos hcl ![(a₀ : ℝ) / M, 0]
    (left_nonint a₀ ha hca).2 τ.im_pos
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hvert
  simpa [TauCeti.coe_inv_scaleGL_smul] using congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) hvert

/-- Non-vacuous witness on `Y(2, 3)` and `Y(2, 6)`: `gammaMNUnitLeft` and `gammaMNUnitRight`
are everywhere finite and nonvanishing on `ℍ` and satisfy the horizontal distribution law at
`l = 2`, `c = 5` with trivial sign `(-1)^10 = 1`. -/
private theorem gammaMNUnit_levelTwoThree_witness :
    let hc : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
    let ha₂ : ¬ (2 : ℤ) ∣ 1 := by decide
    let hca₂ : ¬ (2 : ℤ) ∣ 5 * 1 := by decide
    let ha₃ : ¬ (3 : ℤ) ∣ 1 := by decide
    let hca₃ : ¬ (3 : ℤ) ∣ 5 * 1 := by decide
    let uL := gammaMNUnitLeft 2 3 hc 1 ha₂ hca₂
    let uR := gammaMNUnitRight 2 3 hc 1 ha₃ hca₃
    (∀ τ : ℍ,
        (uL : TauCeti.RiemannSurface.MeromorphicFunction
            ((GammaMN 2 3).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
        (uL : TauCeti.RiemannSurface.MeromorphicFunction
            ((GammaMN 2 3).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) ≠ ∞) ∧
      (∀ τ : ℍ,
        (uR : TauCeti.RiemannSurface.MeromorphicFunction
            ((GammaMN 2 3).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
        (uR : TauCeti.RiemannSurface.MeromorphicFunction
            ((GammaMN 2 3).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) ≠ ∞) ∧
      (∏ j ∈ Finset.range 2,
          gammaMNUnitRight 2 (2 * 3) hc (1 + (j : ℤ) * 3)
            (not_dvd_add_mul ha₃)
            (fun h ↦ not_dvd_add_mul (l := 2) hca₃ (j := (5 : ℤ) * (j : ℤ))
              (by simpa [mul_add, mul_assoc, mul_left_comm] using h))) =
        Units.map (gammaMNScaleComap (M := 2) (N := 3) (d := 2) (dvd_refl (2 * 3))).toMonoidHom
          uR := by
  intro hc ha₂ hca₂ ha₃ hca₃ uL uR
  refine ⟨gammaMNUnitLeft_ne_zero_ne_infty 2 3 hc 1 ha₂ hca₂,
    gammaMNUnitRight_ne_zero_ne_infty 2 3 hc 1 ha₃ hca₃, ?_⟩
  have hdist := prod_gammaMNUnitRight_eq_gammaMNScaleComap 2 3 2 hc (by decide) 1 ha₃ hca₃
  simp only [Nat.cast_ofNat] at hdist
  have hsgn : (-1 : ℂˣ) ^ ((5 : ℤ) * (5 - 1) * ((2 : ℤ) - 1) / 2) = 1 := by
    rw [show (5 : ℤ) * (5 - 1) * ((2 : ℤ) - 1) / 2 = (10 : ℤ) by decide]
    exact Units.ext (by norm_num)
  rw [hdist, hsgn, map_one, one_mul]

end ModularUnitsAndDistribution

end PaperLib.NumberTheory.ModularForms
