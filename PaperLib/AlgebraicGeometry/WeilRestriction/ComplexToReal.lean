/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.AlgebraicGeometry.WeilRestriction.Basic
public import PaperLib.AlgebraicGeometry.WeilRestriction.FiniteEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.TensorProduct.Basic

import PaperLib.AlgebraicGeometry.WeilRestriction.Existence
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.RingTheory.Etale.Field

/-!
# Complex-to-Real Weil Restriction, Conjugate Schemes, and Base Change

For the finite étale quadratic extension `ℂ / ℝ`, the Weil restriction functor `Res_{ℂ/ℝ}` sends
complex schemes `X` (for instance, quasi-projective `ℂ`-schemes) to real schemes `Res_{ℂ/ℝ} X`
whose `ℝ`-points canonically identify with `X(ℂ)`. After base change back to `Spec ℂ`, the
diagonal splitting `ℂ ⊗[ℝ] ℂ ≃ₐ[ℂ] (Fin 2 → ℂ)` induces a canonical `ℂ`-scheme isomorphism
`(Res_{ℂ/ℝ} X) ×_{Spec ℝ} Spec ℂ ≅ X ×_{Spec ℂ} ({}^τ X)`, where `{}^τ X` is the complex
conjugate scheme of `X`, under which the real locus embeds diagonally via `x ↦ (x, ι_X(x))`.

This module develops this theory over canonical `Mathlib` and `PaperLib` scheme-theoretic Weil
restriction carriers under standard Lean axioms:

* the base morphisms `specComplexToReal : Spec ℂ ⟶ Spec ℝ` and `specComplexConj : Spec ℂ ⟶ Spec ℂ`,
  non-triviality of `specComplexConj`, and finiteness, flatness, finite presentation, and étaleness
  instances for `specComplexToReal`;
* the `ℂ`-algebra isomorphism `complexTensorComplexEquivFinTwo : (ℂ ⊗[ℝ] ℂ) ≃ₐ[ℂ] (Fin 2 → ℂ)`
  and the induced scheme isomorphism `pullbackSpecComplexToRealIso`;
* the complex conjugate scheme `complexConjugateScheme X`, its functoriality
  `complexConjugateSchemeMap`, and the conjugation bijection `complexConjugatePointEquiv X` on
  `ℂ`-rational points;
* the real Weil restriction `realWeilRestriction X`, existence for quasi-projective `ℂ`-schemes,
  the `ℝ`-point bijection `realWeilRestrictionRealPointsEquiv X`, the base-change isomorphism
  `realWeilRestrictionBaseChangeIso X`, and its point-level diagonal compatibility.

## Main declarations

* `PaperLib.AlgebraicGeometry.specComplexToReal`, `PaperLib.AlgebraicGeometry.specComplexConj`,
  `PaperLib.AlgebraicGeometry.specComplexConjIso`,
  `PaperLib.AlgebraicGeometry.specComplexConj_ne_id`
* `PaperLib.AlgebraicGeometry.isFinite_specComplexToReal`,
  `PaperLib.AlgebraicGeometry.flat_specComplexToReal`,
  `PaperLib.AlgebraicGeometry.locallyOfFinitePresentation_specComplexToReal`,
  `PaperLib.AlgebraicGeometry.etale_specComplexToReal`
* `PaperLib.AlgebraicGeometry.complexTensorComplexEquivFinTwo`,
  `PaperLib.AlgebraicGeometry.pullbackSpecComplexToRealIso`
* `PaperLib.AlgebraicGeometry.complexConjugateScheme`,
  `PaperLib.AlgebraicGeometry.complexConjugateSchemeFst`,
  `PaperLib.AlgebraicGeometry.complexConjugateSchemeMap`,
  `PaperLib.AlgebraicGeometry.complexConjugatePointEquiv`
* `PaperLib.AlgebraicGeometry.hasWeilRestriction_specComplexToReal_of_isQuasiProjective`,
  `PaperLib.AlgebraicGeometry.realWeilRestriction`,
  `PaperLib.AlgebraicGeometry.realWeilRestrictionRealPointsEquiv`,
  `PaperLib.AlgebraicGeometry.realWeilRestrictionBaseChangeIso`

## References

* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Springer, 1990, Section 7.6,
  doi:10.1007/978-3-642-51438-8.
* B. Conrad, O. Gabber, and G. Prasad, *Pseudo-reductive Groups*, Cambridge University Press,
  2010, Appendix A.5, doi:10.1017/cbo9780511661143.
* A. Weil, *Adeles and Algebraic Groups*, Birkhäuser, 1982, doi:10.1007/978-1-4684-9156-2.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Base Morphisms for `ℂ / ℝ` and the Tensor Splitting `ℂ ⊗[ℝ] ℂ ≃ₐ[ℂ] (Fin 2 → ℂ)` -/

section BaseMorphisms

/-- The structural morphism `Spec ℂ ⟶ Spec ℝ` induced by `algebraMap ℝ ℂ`. -/
@[expose]
def specComplexToReal : Spec (.of ℂ) ⟶ Spec (.of ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

/-- Definitional unfolding of `specComplexToReal`. -/
theorem specComplexToReal_def :
    specComplexToReal = Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) := by rfl

/-- The complex conjugation automorphism `Spec ℂ ⟶ Spec ℂ` induced by `starRingEnd ℂ`. -/
@[expose]
def specComplexConj : Spec (.of ℂ) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (starRingEnd ℂ))

/-- Definitional unfolding of `specComplexConj`. -/
theorem specComplexConj_def :
    specComplexConj = Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) := by rfl

/-- Complex conjugation on `Spec ℂ` is an involution. -/
@[simp, reassoc]
theorem specComplexConj_comp_self :
    specComplexConj ≫ specComplexConj = 𝟙 (Spec (.of ℂ)) := by
  rw [specComplexConj_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
    ext z
    simp
  rw [h]
  exact Spec.map_id (CommRingCat.of ℂ)

/-- Complex conjugation on `Spec ℂ` is a morphism over `Spec ℝ`. -/
@[simp, reassoc]
theorem specComplexConj_comp_specComplexToReal :
    specComplexConj ≫ specComplexToReal = specComplexToReal := by
  rw [specComplexConj_def, specComplexToReal_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext r
    simp
  rw [h]

/-- Complex conjugation packaged as an automorphism of `Spec ℂ`. -/
@[expose] def specComplexConjIso : Spec (.of ℂ) ≅ Spec (.of ℂ) where
  hom := specComplexConj
  inv := specComplexConj
  hom_inv_id := specComplexConj_comp_self
  inv_hom_id := specComplexConj_comp_self

@[simp]
theorem specComplexConjIso_hom : specComplexConjIso.hom = specComplexConj := by rfl

@[simp]
theorem specComplexConjIso_inv : specComplexConjIso.inv = specComplexConj := by rfl

/-- Complex conjugation `specComplexConj` is not the identity on `Spec ℂ`. -/
theorem specComplexConj_ne_id : specComplexConj ≠ 𝟙 (Spec (.of ℂ)) := by
  intro h
  have hmap : CommRingCat.ofHom (starRingEnd ℂ) = 𝟙 (CommRingCat.of ℂ) :=
    Spec.map_injective (by simpa [specComplexConj, Spec.map_id] using h)
  have hI := congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ ↦ f.hom Complex.I) hmap
  have him := congrArg Complex.im hI
  simp at him; linarith

/-- `Spec ℂ ⟶ Spec ℝ` is a finite morphism. -/
instance isFinite_specComplexToReal : IsFinite specComplexToReal := by
  rw [specComplexToReal_def, IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- `Spec ℂ ⟶ Spec ℝ` is an étale morphism. -/
instance etale_specComplexToReal : Etale specComplexToReal := by
  rw [specComplexToReal_def, HasRingHomProperty.Spec_iff (P := @Etale)]
  have hEt : Algebra.Etale ℝ ℂ := Algebra.Etale.of_isSeparable ℝ ℂ
  exact RingHom.etale_algebraMap.mpr hEt

/-- `Spec ℂ ⟶ Spec ℝ` is a flat morphism. -/
instance flat_specComplexToReal : Flat specComplexToReal := inferInstance

/-- `Spec ℂ ⟶ Spec ℝ` is locally of finite presentation. -/
instance locallyOfFinitePresentation_specComplexToReal :
    LocallyOfFinitePresentation specComplexToReal := inferInstance

/-- **Diagonal splitting of `ℂ ⊗[ℝ] ℂ`.** Using the canonical left `ℂ`-algebra structure
`c ↦ c ⊗ₜ 1` on `ℂ ⊗[ℝ] ℂ`, this is the `ℂ`-algebra isomorphism
`a ⊗ₜ b ↦ ![a * b, a * conj b]`. -/
@[expose] def complexTensorComplexEquivFinTwo : (ℂ ⊗[ℝ] ℂ) ≃ₐ[ℂ] (Fin 2 → ℂ) :=
  let toFinTwo : (ℂ ⊗[ℝ] ℂ) →ₐ[ℝ] (Fin 2 → ℂ) :=
    Algebra.TensorProduct.lift
      (AlgHom.pi ![AlgHom.id ℝ ℂ, AlgHom.id ℝ ℂ])
      (AlgHom.pi ![AlgHom.id ℝ ℂ, Complex.conjAe.toAlgHom])
      (fun _ _ ↦ Commute.all _ _)
  have htmul : ∀ a b : ℂ, toFinTwo (a ⊗ₜ[ℝ] b) = ![a * b, a * starRingEnd ℂ b] := by
    intro a b
    ext i
    fin_cases i <;> simp [toFinTwo]
  { toFun := toFinTwo
    invFun := fun u ↦
      ((u 0 + u 1) / 2) ⊗ₜ[ℝ] (1 : ℂ) + ((u 0 - u 1) / (2 * Complex.I)) ⊗ₜ[ℝ] Complex.I
    map_mul' := toFinTwo.map_mul
    map_add' := toFinTwo.map_add
    commutes' := fun c ↦ by
      change toFinTwo (c ⊗ₜ[ℝ] (1 : ℂ)) = algebraMap ℂ (Fin 2 → ℂ) c
      rw [htmul]
      ext i
      fin_cases i <;> simp
    left_inv := fun x ↦ by
      refine TensorProduct.inductionOn x ?_ ?_
      · intro a b
        change (((toFinTwo (a ⊗ₜ[ℝ] b)) 0 + (toFinTwo (a ⊗ₜ[ℝ] b)) 1) / 2) ⊗ₜ[ℝ] (1 : ℂ) +
          (((toFinTwo (a ⊗ₜ[ℝ] b)) 0 -
            (toFinTwo (a ⊗ₜ[ℝ] b)) 1) / (2 * Complex.I)) ⊗ₜ[ℝ] Complex.I =
          a ⊗ₜ[ℝ] b
        rw [htmul]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h1 : (a * b + a * starRingEnd ℂ b) / 2 = a * (b.re : ℂ) := by
          rw [← mul_add, Complex.add_conj]
          push_cast
          ring
        have h2 : (a * b - a * starRingEnd ℂ b) / (2 * Complex.I) = a * (b.im : ℂ) := by
          rw [← mul_sub, Complex.sub_conj]
          have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
          push_cast
          field_simp [hI]
        rw [h1, h2]
        have hsmul1 : (a * (b.re : ℂ)) ⊗ₜ[ℝ] (1 : ℂ) = a ⊗ₜ[ℝ] (b.re : ℂ) := by
          have ha : a * (b.re : ℂ) = b.re • a := by
            rw [Complex.real_smul, mul_comm]
          rw [ha, TensorProduct.smul_tmul, Complex.real_smul, mul_one]
        have hsmul2 : (a * (b.im : ℂ)) ⊗ₜ[ℝ] Complex.I = a ⊗ₜ[ℝ] ((b.im : ℂ) * Complex.I) := by
          have ha : a * (b.im : ℂ) = b.im • a := by
            rw [Complex.real_smul, mul_comm]
          rw [ha, TensorProduct.smul_tmul, Complex.real_smul]
        rw [hsmul1, hsmul2, ← TensorProduct.tmul_add, Complex.re_add_im]
      · intro x y ihx ihy
        change (((toFinTwo (x + y)) 0 + (toFinTwo (x + y)) 1) / 2) ⊗ₜ[ℝ] (1 : ℂ) +
          (((toFinTwo (x + y)) 0 -
            (toFinTwo (x + y)) 1) / (2 * Complex.I)) ⊗ₜ[ℝ] Complex.I = x + y
        rw [map_add, Pi.add_apply, Pi.add_apply]
        have h0 : ((toFinTwo x 0 + toFinTwo y 0) + (toFinTwo x 1 + toFinTwo y 1)) / 2 =
            (toFinTwo x 0 + toFinTwo x 1) / 2 + (toFinTwo y 0 + toFinTwo y 1) / 2 := by ring
        have h1 : ((toFinTwo x 0 + toFinTwo y 0) - (toFinTwo x 1 + toFinTwo y 1)) /
              (2 * Complex.I) =
            (toFinTwo x 0 - toFinTwo x 1) / (2 * Complex.I) +
              (toFinTwo y 0 - toFinTwo y 1) / (2 * Complex.I) := by ring
        rw [h0, h1, TensorProduct.add_tmul, TensorProduct.add_tmul]
        exact (add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) ihx ihy)
    right_inv := fun u ↦ by
      rw [map_add, htmul, htmul]
      ext i
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      fin_cases i
      · change ((u 0 + u 1) / 2) * (1 : ℂ) + ((u 0 - u 1) / (2 * Complex.I)) * Complex.I = u 0
        field_simp [hI]
        ring
      · change ((u 0 + u 1) / 2) * starRingEnd ℂ (1 : ℂ) +
          ((u 0 - u 1) / (2 * Complex.I)) * starRingEnd ℂ Complex.I = u 1
        simp only [map_one, Complex.conj_I]
        field_simp [hI]
        ring }

@[simp]
theorem complexTensorComplexEquivFinTwo_tmul (a b : ℂ) :
    complexTensorComplexEquivFinTwo (a ⊗ₜ[ℝ] b) = ![a * b, a * starRingEnd ℂ b] := by
  ext i
  fin_cases i <;> simp [complexTensorComplexEquivFinTwo]

@[simp]
theorem complexTensorComplexEquivFinTwo_symm_apply (u : Fin 2 → ℂ) :
    complexTensorComplexEquivFinTwo.symm u =
      ((u 0 + u 1) / 2) ⊗ₜ[ℝ] (1 : ℂ) +
        ((u 0 - u 1) / (2 * Complex.I)) ⊗ₜ[ℝ] Complex.I := by rfl

/-- **Scheme-theoretic splitting of `Spec ℂ ×_{Spec ℝ} Spec ℂ`.**
Over `Spec ℂ` via `pullback.snd` and `Spec.algebraMap ℂ (Fin 2 → ℂ)`, this isomorphism identifies
the two connected components (`specPiEval (.of ℂ) 2 0` and `specPiEval (.of ℂ) 2 1`) with the
identity and complex conjugation on the first factor. -/
@[expose] def pullbackSpecComplexToRealIso :
    pullback specComplexToReal specComplexToReal ≅ Spec (.of (Fin 2 → ℂ)) :=
  let tensorToFinTwoIso : Spec (.of (ℂ ⊗[ℝ] ℂ)) ≅ Spec (.of (Fin 2 → ℂ)) :=
    { hom := Spec.map (CommRingCat.ofHom complexTensorComplexEquivFinTwo.symm.toRingHom)
      inv := Spec.map (CommRingCat.ofHom complexTensorComplexEquivFinTwo.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rw [show complexTensorComplexEquivFinTwo.symm.toRingHom.comp
            complexTensorComplexEquivFinTwo.toRingHom = RingHom.id (ℂ ⊗[ℝ] ℂ) from
          RingHom.ext fun x ↦ complexTensorComplexEquivFinTwo.symm_apply_apply x]
        exact Spec.map_id (CommRingCat.of (ℂ ⊗[ℝ] ℂ))
      inv_hom_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rw [show complexTensorComplexEquivFinTwo.toRingHom.comp
            complexTensorComplexEquivFinTwo.symm.toRingHom = RingHom.id (Fin 2 → ℂ) from
          RingHom.ext fun u ↦ complexTensorComplexEquivFinTwo.apply_symm_apply u]
        exact Spec.map_id (CommRingCat.of (Fin 2 → ℂ)) }
  pullbackSymmetry specComplexToReal specComplexToReal ≪≫
    (pullbackSpecIso ℝ ℂ ℂ :
      pullback specComplexToReal specComplexToReal ≅ Spec (.of (ℂ ⊗[ℝ] ℂ))) ≪≫
    tensorToFinTwoIso

/-- Forward morphism of `pullbackSpecComplexToRealIso`. -/
theorem pullbackSpecComplexToRealIso_hom :
    pullbackSpecComplexToRealIso.hom =
      (pullbackSymmetry specComplexToReal specComplexToReal).hom ≫
        (pullbackSpecIso ℝ ℂ ℂ).hom ≫
        Spec.map (CommRingCat.ofHom complexTensorComplexEquivFinTwo.symm.toRingHom) := by rfl

/-- Inverse morphism of `pullbackSpecComplexToRealIso`. -/
theorem pullbackSpecComplexToRealIso_inv :
    pullbackSpecComplexToRealIso.inv =
      Spec.map (CommRingCat.ofHom complexTensorComplexEquivFinTwo.toRingHom) ≫
        (pullbackSpecIso ℝ ℂ ℂ).inv ≫
        (pullbackSymmetry specComplexToReal specComplexToReal).inv := by rfl

@[simp, reassoc]
theorem pullbackSpecComplexToRealIso_hom_comp_algebraMap :
    pullbackSpecComplexToRealIso.hom ≫ Spec.algebraMap ℂ (Fin 2 → ℂ) =
      pullback.snd specComplexToReal specComplexToReal := by
  let tensorIso : pullback specComplexToReal specComplexToReal ≅ Spec (.of (ℂ ⊗[ℝ] ℂ)) :=
    pullbackSpecIso ℝ ℂ ℂ
  have hhom : pullbackSpecComplexToRealIso.hom =
      (pullbackSymmetry specComplexToReal specComplexToReal).hom ≫
        tensorIso.hom ≫
        Spec.map (CommRingCat.ofHom complexTensorComplexEquivFinTwo.symm.toRingHom) := rfl
  rw [hhom, Category.assoc, Category.assoc, Spec.algebraMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have hring : complexTensorComplexEquivFinTwo.symm.toRingHom.comp (algebraMap ℂ (Fin 2 → ℂ)) =
      Algebra.TensorProduct.includeLeftRingHom :=
    RingHom.ext fun c ↦ complexTensorComplexEquivFinTwo.symm.commutes c
  have hfst : tensorIso.hom ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      pullback.fst specComplexToReal specComplexToReal := pullbackSpecIso_hom_fst ℝ ℂ ℂ
  rw [hring, hfst, pullbackSymmetry_hom_comp_fst]

@[simp, reassoc]
theorem pullbackSpecComplexToRealIso_inv_snd :
    pullbackSpecComplexToRealIso.inv ≫ pullback.snd specComplexToReal specComplexToReal =
      Spec.algebraMap ℂ (Fin 2 → ℂ) := by
  rw [Iso.inv_comp_eq, pullbackSpecComplexToRealIso_hom_comp_algebraMap]

private theorem specPiEval_complex_eq (i : Fin 2) :
    specPiEval (.of ℂ) 2 i =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin 2 ↦ ℂ) i)) := rfl

@[simp, reassoc]
theorem specPiEval_zero_comp_pullbackSpecComplexToRealIso_inv_fst :
    specPiEval (.of ℂ) 2 0 ≫ pullbackSpecComplexToRealIso.inv ≫
        pullback.fst specComplexToReal specComplexToReal =
      𝟙 (Spec (.of ℂ)) := by
  let tensorIso : pullback specComplexToReal specComplexToReal ≅ Spec (.of (ℂ ⊗[ℝ] ℂ)) :=
    pullbackSpecIso ℝ ℂ ℂ
  have hinv : pullbackSpecComplexToRealIso.inv =
      Spec.map (CommRingCat.ofHom complexTensorComplexEquivFinTwo.toRingHom) ≫
        tensorIso.inv ≫
        (pullbackSymmetry specComplexToReal specComplexToReal).inv := rfl
  have hsnd : tensorIso.inv ≫ pullback.snd specComplexToReal specComplexToReal =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := ℂ)).toRingHom) :=
    pullbackSpecIso_inv_snd ℝ ℂ ℂ
  rw [hinv, Category.assoc, Category.assoc, pullbackSymmetry_inv_comp_fst,
    hsnd, specPiEval_complex_eq, ← Spec.map_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  have hring : (Pi.evalRingHom (fun _ : Fin 2 ↦ ℂ) 0).comp
      (complexTensorComplexEquivFinTwo.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := ℂ)).toRingHom) =
      RingHom.id ℂ := RingHom.ext fun b ↦ by
    change (complexTensorComplexEquivFinTwo ((1 : ℂ) ⊗ₜ[ℝ] b)) 0 = b; simp
  rw [hring]; exact Spec.map_id (CommRingCat.of ℂ)

@[simp, reassoc]
theorem specPiEval_one_comp_pullbackSpecComplexToRealIso_inv_fst :
    specPiEval (.of ℂ) 2 1 ≫ pullbackSpecComplexToRealIso.inv ≫
        pullback.fst specComplexToReal specComplexToReal =
      specComplexConj := by
  let tensorIso : pullback specComplexToReal specComplexToReal ≅ Spec (.of (ℂ ⊗[ℝ] ℂ)) :=
    pullbackSpecIso ℝ ℂ ℂ
  have hinv : pullbackSpecComplexToRealIso.inv =
      Spec.map (CommRingCat.ofHom complexTensorComplexEquivFinTwo.toRingHom) ≫
        tensorIso.inv ≫
        (pullbackSymmetry specComplexToReal specComplexToReal).inv := rfl
  have hsnd : tensorIso.inv ≫ pullback.snd specComplexToReal specComplexToReal =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := ℂ)).toRingHom) :=
    pullbackSpecIso_inv_snd ℝ ℂ ℂ
  rw [hinv, Category.assoc, Category.assoc, pullbackSymmetry_inv_comp_fst,
    hsnd, specPiEval_complex_eq, specComplexConj_def,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  have hring : (Pi.evalRingHom (fun _ : Fin 2 ↦ ℂ) 1).comp
      (complexTensorComplexEquivFinTwo.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := ℂ)).toRingHom) =
      starRingEnd ℂ := RingHom.ext fun b ↦ by
    change (complexTensorComplexEquivFinTwo ((1 : ℂ) ⊗ₜ[ℝ] b)) 1 = starRingEnd ℂ b; simp
  rw [hring]

end BaseMorphisms

/-! ### 2. Complex Conjugate Scheme `{}^τ X` and Conjugation on `ℂ`-Points -/

section ComplexConjugate

/-- **Complex conjugate scheme.** For a `ℂ`-scheme `X`, its complex conjugate `{}^τ X` is the
pullback of `X ↘ Spec ℂ` along complex conjugation `specComplexConj : Spec ℂ ⟶ Spec ℂ`. -/
@[expose]
def complexConjugateScheme (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Scheme.{0} :=
  pullback (X ↘ Spec (.of ℂ)) specComplexConj

/-- Definitional unfolding of `complexConjugateScheme`. -/
theorem complexConjugateScheme_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    complexConjugateScheme X = pullback (X ↘ Spec (.of ℂ)) specComplexConj := by rfl

/-- Canonical `Spec ℂ`-scheme structure on `complexConjugateScheme X` via `pullback.snd`. -/
instance instCanonicallyOverComplexConjugateScheme (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    (complexConjugateScheme X).CanonicallyOver (Spec (.of ℂ)) where
  hom := pullback.snd (X ↘ Spec (.of ℂ)) specComplexConj

/-- Definitional unfolding of the structure morphism of `complexConjugateScheme X`. -/
theorem complexConjugateScheme_over_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    (complexConjugateScheme X ↘ Spec (.of ℂ)) =
      pullback.snd (X ↘ Spec (.of ℂ)) specComplexConj := by rfl

/-- Canonical projection `complexConjugateScheme X ⟶ X` (antilinear over `Spec ℂ`). -/
def complexConjugateSchemeFst (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    complexConjugateScheme X ⟶ X :=
  pullback.fst (X ↘ Spec (.of ℂ)) specComplexConj

/-- Definitional unfolding of `complexConjugateSchemeFst`. -/
theorem complexConjugateSchemeFst_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    complexConjugateSchemeFst X = pullback.fst (X ↘ Spec (.of ℂ)) specComplexConj := by rfl

@[reassoc]
theorem complexConjugateSchemeFst_comp_over (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    complexConjugateSchemeFst X ≫ (X ↘ Spec (.of ℂ)) =
      (complexConjugateScheme X ↘ Spec (.of ℂ)) ≫ specComplexConj :=
  pullback.condition

private theorem complexConjugateScheme_hom_ext {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Z : Scheme.{0}} {g₁ g₂ : Z ⟶ complexConjugateScheme X}
    (hfst : g₁ ≫ complexConjugateSchemeFst X = g₂ ≫ complexConjugateSchemeFst X)
    (hsnd : g₁ ≫ (complexConjugateScheme X ↘ Spec (.of ℂ)) =
      g₂ ≫ (complexConjugateScheme X ↘ Spec (.of ℂ))) :
    g₁ = g₂ := by
  rw [complexConjugateSchemeFst_def] at hfst
  rw [complexConjugateScheme_over_def] at hsnd
  exact pullback.hom_ext hfst hsnd

/-- Functoriality of `complexConjugateScheme` on `Spec ℂ`-morphisms. -/
def complexConjugateSchemeMap {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] :
    complexConjugateScheme X ⟶ complexConjugateScheme Y :=
  pullback.map (X ↘ Spec (.of ℂ)) specComplexConj (Y ↘ Spec (.of ℂ)) specComplexConj
    f (𝟙 (Spec (.of ℂ))) (𝟙 (Spec (.of ℂ))) (by simp) (by simp)

/-- Definitional unfolding of `complexConjugateSchemeMap`. -/
theorem complexConjugateSchemeMap_def {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] :
    complexConjugateSchemeMap f =
      pullback.map (X ↘ Spec (.of ℂ)) specComplexConj (Y ↘ Spec (.of ℂ)) specComplexConj
        f (𝟙 (Spec (.of ℂ))) (𝟙 (Spec (.of ℂ))) (by simp) (by simp) := by rfl

/-- `complexConjugateSchemeMap f` is a morphism over `Spec ℂ`. -/
instance instIsOverComplexConjugateSchemeMap {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] :
    (complexConjugateSchemeMap f).IsOver (Spec (.of ℂ)) where
  comp_over :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)

@[simp, reassoc]
theorem complexConjugateSchemeMap_fst {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] :
    complexConjugateSchemeMap f ≫ complexConjugateSchemeFst Y =
      complexConjugateSchemeFst X ≫ f := by
  rw [complexConjugateSchemeMap_def, complexConjugateSchemeFst_def, complexConjugateSchemeFst_def]
  exact pullback.lift_fst _ _ _

@[simp]
theorem complexConjugateSchemeMap_id (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    complexConjugateSchemeMap (𝟙 X) = 𝟙 (complexConjugateScheme X) := by
  apply complexConjugateScheme_hom_ext
  · simp
  · rw [Category.id_comp, (instIsOverComplexConjugateSchemeMap (𝟙 X)).comp_over]

@[simp, reassoc]
theorem complexConjugateSchemeMap_comp {X Y Z : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] [Scheme.Over Z (Spec (.of ℂ))]
    (f : X ⟶ Y) (g : Y ⟶ Z) [Scheme.Hom.IsOver f (Spec (.of ℂ))]
    [Scheme.Hom.IsOver g (Spec (.of ℂ))] :
    complexConjugateSchemeMap (f ≫ g) =
      complexConjugateSchemeMap f ≫ complexConjugateSchemeMap g := by
  apply complexConjugateScheme_hom_ext
  · rw [complexConjugateSchemeMap_fst, Category.assoc, complexConjugateSchemeMap_fst,
      complexConjugateSchemeMap_fst_assoc]
  · rw [(instIsOverComplexConjugateSchemeMap (f ≫ g)).comp_over, Category.assoc,
      (instIsOverComplexConjugateSchemeMap g).comp_over,
      (instIsOverComplexConjugateSchemeMap f).comp_over]

private theorem specMap_algebraMap_id (k : Type) [CommRing k] :
    Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) :=
  Spec.map_id (CommRingCat.of k)

/-- **Conjugation bijection on `ℂ`-rational points.** Sends a `ℂ`-point `x : Spec ℂ ⟶ X` to the
induced `ℂ`-point `ι_X(x) : Spec ℂ ⟶ {}^τ X` given by precomposition with `specComplexConj`. -/
@[expose] def complexConjugatePointEquiv (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    (X ↘ Spec (.of ℂ)).RationalPoint ℂ ≃
      ((complexConjugateScheme X) ↘ Spec (.of ℂ)).RationalPoint ℂ :=
  let hid : Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = 𝟙 (Spec (.of ℂ)) :=
    Spec.map_id (CommRingCat.of ℂ)
  { toFun := fun x ↦
      Scheme.Hom.RationalPoint.mk
        (pullback.lift (specComplexConj ≫ x.hom) (𝟙 (Spec (.of ℂ))) (by
          rw [Category.assoc, x.comp_eq, hid, Category.comp_id, Category.id_comp]))
        ((pullback.lift_snd _ _ _).trans hid.symm)
    invFun := fun y ↦
      Scheme.Hom.RationalPoint.mk
        (specComplexConj ≫ y.hom ≫ complexConjugateSchemeFst X)
        (by
          rw [Category.assoc, Category.assoc, complexConjugateSchemeFst_comp_over,
            reassoc_of% y.comp_eq, hid, Category.id_comp, specComplexConj_comp_self])
    left_inv := fun x ↦ by
      apply Scheme.Hom.RationalPoint.ext
      change specComplexConj ≫
        pullback.lift (specComplexConj ≫ x.hom) (𝟙 (Spec (.of ℂ))) _ ≫
          pullback.fst (X ↘ Spec (.of ℂ)) specComplexConj = x.hom
      rw [pullback.lift_fst, specComplexConj_comp_self_assoc]
    right_inv := fun y ↦ by
      apply Scheme.Hom.RationalPoint.ext
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).trans (specComplexConj_comp_self_assoc _)
      · exact (pullback.lift_snd _ _ _).trans (y.comp_eq.trans hid).symm }

@[simp]
theorem complexConjugatePointEquiv_apply_hom (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (x : (X ↘ Spec (.of ℂ)).RationalPoint ℂ) :
    (complexConjugatePointEquiv X x).hom =
      pullback.lift (specComplexConj ≫ x.hom) (𝟙 (Spec (.of ℂ))) (by
        rw [Category.assoc, x.comp_eq, specMap_algebraMap_id, Category.comp_id,
          Category.id_comp]) := by rfl

@[reassoc]
theorem complexConjugatePointEquiv_apply_hom_fst (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (x : (X ↘ Spec (.of ℂ)).RationalPoint ℂ) :
    (complexConjugatePointEquiv X x).hom ≫ complexConjugateSchemeFst X =
      specComplexConj ≫ x.hom :=
  pullback.lift_fst _ _ _

@[simp]
theorem complexConjugatePointEquiv_symm_apply_hom (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (y : ((complexConjugateScheme X) ↘ Spec (.of ℂ)).RationalPoint ℂ) :
    ((complexConjugatePointEquiv X).symm y).hom =
      specComplexConj ≫ y.hom ≫ complexConjugateSchemeFst X := by rfl

/-- Naturality of `complexConjugatePointEquiv` with respect to `Spec ℂ`-morphisms. -/
theorem complexConjugatePointEquiv_map {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (f : X ⟶ Y) [hf : Scheme.Hom.IsOver f (Spec (.of ℂ))]
    (x : (X ↘ Spec (.of ℂ)).RationalPoint ℂ) :
    complexConjugatePointEquiv Y (Scheme.Hom.RationalPoint.map hf.comp_over x) =
      Scheme.Hom.RationalPoint.map (instIsOverComplexConjugateSchemeMap f).comp_over
        (complexConjugatePointEquiv X x) := by
  apply Scheme.Hom.RationalPoint.ext
  apply complexConjugateScheme_hom_ext
  · rw [complexConjugatePointEquiv_apply_hom_fst, Scheme.Hom.RationalPoint.map_hom,
      Scheme.Hom.RationalPoint.map_hom, Category.assoc, complexConjugateSchemeMap_fst,
      complexConjugatePointEquiv_apply_hom_fst_assoc]
  · rw [(complexConjugatePointEquiv Y _).comp_eq,
      (Scheme.Hom.RationalPoint.map (instIsOverComplexConjugateSchemeMap f).comp_over _).comp_eq]

end ComplexConjugate

/-! ### 3. Real Weil Restriction `Res_{ℂ/ℝ} X` and Its Base Change to `ℂ` -/

section RealWeilRestriction

/-- Every quasi-projective `ℂ`-scheme admits a Weil restriction along `Spec ℂ ⟶ Spec ℝ`. -/
theorem hasWeilRestriction_specComplexToReal_of_isQuasiProjective (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsQuasiProjective (X ↘ Spec (.of ℂ))] :
    HasWeilRestriction specComplexToReal X :=
  hasWeilRestriction_of_isQuasiProjective specComplexToReal X

/-- The real Weil restriction `Res_{ℂ/ℝ} X` of a `ℂ`-scheme `X`. -/
abbrev realWeilRestriction (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] : Scheme.{0} :=
  weilRestriction specComplexToReal X

private abbrev specRealAsOver : Over (Spec (.of ℝ)) :=
  Over.mk (𝟙 (Spec (.of ℝ)))

private def pullbackIdSpecComplexIso :
    pullback (𝟙 (Spec (.of ℝ))) specComplexToReal ≅ Spec (.of ℂ) where
  hom := pullback.snd (𝟙 (Spec (.of ℝ))) specComplexToReal
  inv := pullback.lift specComplexToReal (𝟙 (Spec (.of ℂ))) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← pullback.condition,
        Category.comp_id]
    · simp
  inv_hom_id := pullback.lift_snd _ _ _

/-- **Bijection `(Res_{ℂ/ℝ} X)(ℝ) ≃ X(ℂ)`.** Canonical identification between `ℝ`-rational points
of the real Weil restriction `Res_{ℂ/ℝ} X` and `ℂ`-rational points of `X`. -/
def realWeilRestrictionRealPointsEquiv (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] :
    (realWeilRestriction X ↘ Spec (.of ℝ)).RationalPoint ℝ ≃
      (X ↘ Spec (.of ℂ)).RationalPoint ℂ where
  toFun y :=
    let u : specRealAsOver ⟶ (realWeilRestriction X).asOver (Spec (.of ℝ)) :=
      Over.homMk y.hom (y.comp_eq.trans (specMap_algebraMap_id ℝ))
    let φ := weilRestrictionOverHomEquiv specComplexToReal X specRealAsOver u
    let φL : pullback (𝟙 (Spec (.of ℝ))) specComplexToReal ⟶ X := φ.left
    have hφL : φL ≫ (X ↘ Spec (.of ℂ)) = pullback.snd (𝟙 (Spec (.of ℝ))) specComplexToReal :=
      Over.w φ
    Scheme.Hom.RationalPoint.mk (pullbackIdSpecComplexIso.inv ≫ φL) (by
      rw [Category.assoc, hφL]
      change pullbackIdSpecComplexIso.inv ≫ pullbackIdSpecComplexIso.hom = _
      rw [pullbackIdSpecComplexIso.inv_hom_id, specMap_algebraMap_id])
  invFun x :=
    let φ : Over.mk (pullback.snd specRealAsOver.hom specComplexToReal) ⟶ X.asOver (Spec (.of ℂ)) :=
      Over.homMk (pullbackIdSpecComplexIso.hom ≫ x.hom) (by
        change (pullback.snd (𝟙 (Spec (.of ℝ))) specComplexToReal ≫ x.hom) ≫ (X ↘ Spec (.of ℂ)) =
          pullback.snd (𝟙 (Spec (.of ℝ))) specComplexToReal
        rw [Category.assoc, x.comp_eq, specMap_algebraMap_id, Category.comp_id])
    let u := (weilRestrictionOverHomEquiv specComplexToReal X specRealAsOver).symm φ
    Scheme.Hom.RationalPoint.mk u.left ((Over.w u).trans (specMap_algebraMap_id ℝ).symm)
  left_inv y := by
    apply Scheme.Hom.RationalPoint.ext
    let u : specRealAsOver ⟶ (realWeilRestriction X).asOver (Spec (.of ℝ)) :=
      Over.homMk y.hom (y.comp_eq.trans (specMap_algebraMap_id ℝ))
    let φ := weilRestrictionOverHomEquiv specComplexToReal X specRealAsOver u
    let φL : pullback (𝟙 (Spec (.of ℝ))) specComplexToReal ⟶ X := φ.left
    have hφL : φL ≫ (X ↘ Spec (.of ℂ)) = pullback.snd (𝟙 (Spec (.of ℝ))) specComplexToReal :=
      Over.w φ
    have hφ :
        Over.homMk (pullbackIdSpecComplexIso.hom ≫ pullbackIdSpecComplexIso.inv ≫ φL)
          (by
            change (pullbackIdSpecComplexIso.hom ≫ pullbackIdSpecComplexIso.inv ≫ φL) ≫
                (X ↘ Spec (.of ℂ)) = pullbackIdSpecComplexIso.hom
            rw [Iso.hom_inv_id_assoc, hφL]
            rfl) = φ := by
      apply Over.OverMorphism.ext
      exact Iso.hom_inv_id_assoc pullbackIdSpecComplexIso φL
    change ((weilRestrictionOverHomEquiv specComplexToReal X specRealAsOver).symm
      (Over.homMk (pullbackIdSpecComplexIso.hom ≫ pullbackIdSpecComplexIso.inv ≫ φL) _)).left =
      u.left
    rw [hφ]
    exact congrArg CommaMorphism.left
      ((weilRestrictionOverHomEquiv specComplexToReal X specRealAsOver).symm_apply_apply u)
  right_inv x := by
    apply Scheme.Hom.RationalPoint.ext
    let φ : Over.mk (pullback.snd specRealAsOver.hom specComplexToReal) ⟶ X.asOver (Spec (.of ℂ)) :=
      Over.homMk (pullbackIdSpecComplexIso.hom ≫ x.hom) (by
        change (pullback.snd (𝟙 (Spec (.of ℝ))) specComplexToReal ≫ x.hom) ≫ (X ↘ Spec (.of ℂ)) =
          pullback.snd (𝟙 (Spec (.of ℝ))) specComplexToReal
        rw [Category.assoc, x.comp_eq, specMap_algebraMap_id, Category.comp_id])
    change pullbackIdSpecComplexIso.inv ≫
      (weilRestrictionOverHomEquiv specComplexToReal X specRealAsOver
        ((weilRestrictionOverHomEquiv specComplexToReal X specRealAsOver).symm φ)).left = x.hom
    rw [(weilRestrictionOverHomEquiv specComplexToReal X specRealAsOver).apply_symm_apply φ]
    change pullbackIdSpecComplexIso.inv ≫ pullbackIdSpecComplexIso.hom ≫ x.hom = x.hom
    rw [Iso.inv_hom_id_assoc]

@[simp]
theorem realWeilRestrictionRealPointsEquiv_apply_hom (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X]
    (y : (realWeilRestriction X ↘ Spec (.of ℝ)).RationalPoint ℝ) :
    (realWeilRestrictionRealPointsEquiv X y).hom =
      pullback.lift (specComplexToReal ≫ y.hom) (𝟙 (Spec (.of ℂ))) (by
        rw [Category.assoc, y.comp_eq, specMap_algebraMap_id, Category.comp_id, Category.id_comp]) ≫
        weilRestrictionCounit specComplexToReal X := by
  let u : specRealAsOver ⟶ (realWeilRestriction X).asOver (Spec (.of ℝ)) :=
    Over.homMk y.hom (y.comp_eq.trans (specMap_algebraMap_id ℝ))
  have hu : specRealAsOver.hom ≫ 𝟙 (Spec (.of ℝ)) =
      u.left ≫ (realWeilRestriction X ↘ Spec (.of ℝ)) := by
    change 𝟙 (Spec (.of ℝ)) ≫ 𝟙 (Spec (.of ℝ)) = y.hom ≫ (realWeilRestriction X ↘ Spec (.of ℝ))
    rw [Category.comp_id, y.comp_eq, specMap_algebraMap_id]
  have h1 :
      (weilRestrictionOverHomEquiv specComplexToReal X specRealAsOver u).left =
        pullback.map specRealAsOver.hom specComplexToReal (realWeilRestriction X ↘ Spec (.of ℝ))
          specComplexToReal u.left (𝟙 (Spec (.of ℂ))) (𝟙 (Spec (.of ℝ)))
          (by exact hu) (by simp) ≫
        weilRestrictionCounit specComplexToReal X :=
    weilRestrictionOverHomEquiv_apply_left specComplexToReal X specRealAsOver u
  have hpb :
      pullbackIdSpecComplexIso.inv ≫
        pullback.map specRealAsOver.hom specComplexToReal (realWeilRestriction X ↘ Spec (.of ℝ))
          specComplexToReal u.left (𝟙 (Spec (.of ℂ))) (𝟙 (Spec (.of ℝ)))
          (by exact hu) (by simp) =
      pullback.lift (specComplexToReal ≫ y.hom) (𝟙 (Spec (.of ℂ))) (by
        rw [Category.assoc, y.comp_eq, specMap_algebraMap_id, Category.comp_id,
          Category.id_comp]) := by
    apply pullback.hom_ext
    · exact ((Category.assoc _ _ _).trans <|
        (congrArg (pullbackIdSpecComplexIso.inv ≫ ·) (pullback.lift_fst _ _ _)).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ u.left) (pullback.lift_fst _ _ _))).trans (pullback.lift_fst _ _ _).symm
    · simp [pullbackIdSpecComplexIso]
  change pullbackIdSpecComplexIso.inv ≫
    (weilRestrictionOverHomEquiv specComplexToReal X specRealAsOver u).left = _
  rw [h1]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ weilRestrictionCounit specComplexToReal X) hpb)

/-- Characterization of the inverse of `realWeilRestrictionRealPointsEquiv` via the counit. -/
theorem realWeilRestrictionRealPointsEquiv_symm_apply_counit (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [HasWeilRestriction specComplexToReal X]
    (x : (X ↘ Spec (.of ℂ)).RationalPoint ℂ) :
    pullback.lift (specComplexToReal ≫ ((realWeilRestrictionRealPointsEquiv X).symm x).hom)
        (𝟙 (Spec (.of ℂ))) (by
          rw [Category.assoc, ((realWeilRestrictionRealPointsEquiv X).symm x).comp_eq,
            specMap_algebraMap_id, Category.comp_id, Category.id_comp]) ≫
        weilRestrictionCounit specComplexToReal X =
      x.hom := by
  have h := congrArg Scheme.Hom.RationalPoint.hom
    ((realWeilRestrictionRealPointsEquiv X).apply_symm_apply x)
  simpa only [realWeilRestrictionRealPointsEquiv_apply_hom] using h

/-- Unfolding lemma for `realWeilRestrictionRealPointsEquiv` via the Weil-restriction counit. -/
theorem realWeilRestrictionRealPointsEquiv_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X]
    (y : (realWeilRestriction X ↘ Spec (.of ℝ)).RationalPoint ℝ) :
    (realWeilRestrictionRealPointsEquiv X y).hom =
      pullback.lift (specComplexToReal ≫ y.hom) (𝟙 (Spec (.of ℂ))) (by
        have hid : Spec.map (CommRingCat.ofHom (algebraMap ℝ ℝ)) = 𝟙 (Spec (.of ℝ)) :=
          Spec.map_id (CommRingCat.of ℝ)
        rw [Category.assoc, y.comp_eq, hid, Category.comp_id, Category.id_comp]) ≫
        weilRestrictionCounit specComplexToReal X :=
  realWeilRestrictionRealPointsEquiv_apply_hom X y

/-- Naturality of `realWeilRestrictionRealPointsEquiv` with respect to `Spec ℂ`-morphisms. -/
theorem realWeilRestrictionRealPointsEquiv_map {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] [HasWeilRestriction specComplexToReal X]
    [HasWeilRestriction specComplexToReal Y] (f : X ⟶ Y) [hf : Scheme.Hom.IsOver f (Spec (.of ℂ))]
    (y : (realWeilRestriction X ↘ Spec (.of ℝ)).RationalPoint ℝ) :
    realWeilRestrictionRealPointsEquiv Y
        (Scheme.Hom.RationalPoint.map
          (instIsOverWeilRestrictionMap specComplexToReal f).comp_over y) =
      Scheme.Hom.RationalPoint.map hf.comp_over (realWeilRestrictionRealPointsEquiv X y) := by
  apply Scheme.Hom.RationalPoint.ext
  rw [Scheme.Hom.RationalPoint.map_hom, realWeilRestrictionRealPointsEquiv_apply_hom,
    realWeilRestrictionRealPointsEquiv_apply_hom]
  have hcounit := pullback_map_weilRestrictionMap_counit specComplexToReal f
  have hlift :
      pullback.lift
        (specComplexToReal ≫
          (Scheme.Hom.RationalPoint.map
            (instIsOverWeilRestrictionMap specComplexToReal f).comp_over y).hom)
        (𝟙 (Spec (.of ℂ))) (by
          rw [Category.assoc,
            (Scheme.Hom.RationalPoint.map
              (instIsOverWeilRestrictionMap specComplexToReal f).comp_over y).comp_eq,
            specMap_algebraMap_id, Category.comp_id, Category.id_comp]) =
      pullback.lift (specComplexToReal ≫ y.hom) (𝟙 (Spec (.of ℂ))) (by
          rw [Category.assoc, y.comp_eq, specMap_algebraMap_id, Category.comp_id,
            Category.id_comp]) ≫
        pullback.map (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal
          (realWeilRestriction Y ↘ Spec (.of ℝ)) specComplexToReal
          (weilRestrictionMap specComplexToReal f) (𝟙 (Spec (.of ℂ))) (𝟙 (Spec (.of ℝ)))
          (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp [Scheme.Hom.RationalPoint.map_hom]
  exact (congrArg (· ≫ weilRestrictionCounit specComplexToReal Y) hlift).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hcounit).trans (Category.assoc _ _ _).symm))

/-! #### Base-change isomorphism `(Res_{ℂ/ℝ} X) ×_{Spec ℝ} Spec ℂ ≅ X ×_{Spec ℂ} ({}^τ X)` -/

/-- Canonical two-sheeted clopen cover of `T ×_{Spec ℂ} Spec (Fin 2 → ℂ)`. -/
private abbrev splitFinTwoCover (T : Over (Spec (.of ℂ))) :
    (pullback T.hom (Spec.algebraMap ℂ (Fin 2 → ℂ)) : Scheme.{0}).OpenCover where
  I₀ := Fin 2
  X _ := T.left
  f i := pullbackSpecPiIncl T.hom 2 i
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun z ↦ pullbackSpecPiIncl_jointlySurjective T.hom 2 z, fun _ ↦ inferInstance⟩

/-- Gluing a pair of morphisms out of `T.left` on `T ×_{Spec ℂ} Spec (Fin 2 → ℂ)`. -/
private def glueSplitFinTwoComplex {Y : Scheme.{0}} (T : Over (Spec (.of ℂ)))
    (f₀ f₁ : T.left ⟶ Y) :
    pullback T.hom (Spec.algebraMap ℂ (Fin 2 → ℂ)) ⟶ Y :=
  (splitFinTwoCover T).glueMorphisms (Fin.cases f₀ (fun _ ↦ f₁)) (fun i j ↦ by
    let 𝒰 := splitFinTwoCover T
    by_cases hij : i = j
    · subst hij
      have hEq : pullback.fst (𝒰.f i) (𝒰.f i) = pullback.snd (𝒰.f i) (𝒰.f i) :=
        (cancel_mono (𝒰.f i)).mp pullback.condition
      rw [hEq]
    · have hempty : IsEmpty (pullback (𝒰.f i) (𝒰.f j) : Scheme.{0}) := ⟨fun z ↦ by
        let P : Scheme.{0} := pullback (𝒰.f i) (𝒰.f j)
        let Q : Scheme.{0} := pullback T.hom (Spec.algebraMap ℂ (Fin 2 → ℂ))
        have h := congrArg (fun (g : P ⟶ Q) ↦ g z)
          (pullback.condition (f := 𝒰.f i) (g := 𝒰.f j))
        simp only [Scheme.Hom.comp_apply] at h
        exact pullbackSpecPiIncl_disjoint T.hom 2 hij _ _ h⟩
      exact Scheme.hom_ext_of_forall _ _ fun z ↦ hempty.elim z)

private theorem pullbackSpecPiIncl_zero_comp_glueSplitFinTwoComplex {Y : Scheme.{0}}
    (T : Over (Spec (.of ℂ))) (f₀ f₁ : T.left ⟶ Y) :
    pullbackSpecPiIncl T.hom 2 0 ≫ glueSplitFinTwoComplex T f₀ f₁ = f₀ :=
  (splitFinTwoCover T).ι_glueMorphisms _ _ (0 : Fin 2)

private theorem pullbackSpecPiIncl_one_comp_glueSplitFinTwoComplex {Y : Scheme.{0}}
    (T : Over (Spec (.of ℂ))) (f₀ f₁ : T.left ⟶ Y) :
    pullbackSpecPiIncl T.hom 2 1 ≫ glueSplitFinTwoComplex T f₀ f₁ = f₁ :=
  (splitFinTwoCover T).ι_glueMorphisms _ _ (1 : Fin 2)

private theorem glueSplitFinTwoComplex_hom_ext {Y : Scheme.{0}} (T : Over (Spec (.of ℂ)))
    {g₁ g₂ : pullback T.hom (Spec.algebraMap ℂ (Fin 2 → ℂ)) ⟶ Y}
    (h₀ : pullbackSpecPiIncl T.hom 2 0 ≫ g₁ = pullbackSpecPiIncl T.hom 2 0 ≫ g₂)
    (h₁ : pullbackSpecPiIncl T.hom 2 1 ≫ g₁ = pullbackSpecPiIncl T.hom 2 1 ≫ g₂) :
    g₁ = g₂ := by
  refine (splitFinTwoCover T).hom_ext _ _ fun i ↦ ?_
  fin_cases i
  · exact h₀
  · exact h₁

/-- Canonical pasting isomorphism identifying `T ×_{Spec ℂ} Spec (Fin 2 → ℂ)` with
`T ×_{Spec ℝ} Spec ℂ`. -/
private def pullbackSplitBaseIso (T : Over (Spec (.of ℂ))) :
    pullback T.hom (Spec.algebraMap ℂ (Fin 2 → ℂ)) ≅
      pullback (T.hom ≫ specComplexToReal) specComplexToReal where
  hom := pullback.lift
    (pullback.fst T.hom (Spec.algebraMap ℂ (Fin 2 → ℂ)))
    (pullback.snd T.hom (Spec.algebraMap ℂ (Fin 2 → ℂ)) ≫
      pullbackSpecComplexToRealIso.inv ≫ pullback.fst specComplexToReal specComplexToReal)
    (by
      rw [Category.assoc, Category.assoc, pullback.condition,
        ← Category.assoc (pullbackSpecComplexToRealIso.inv),
        pullbackSpecComplexToRealIso_inv_snd, ← pullback.condition_assoc])
  inv := pullback.lift
    (pullback.fst (T.hom ≫ specComplexToReal) specComplexToReal)
    (pullback.lift
      (pullback.snd (T.hom ≫ specComplexToReal) specComplexToReal)
      (pullback.fst (T.hom ≫ specComplexToReal) specComplexToReal ≫ T.hom)
      (by rw [Category.assoc, pullback.condition]) ≫
      pullbackSpecComplexToRealIso.hom)
    (by
      rw [Category.assoc, pullbackSpecComplexToRealIso_hom_comp_algebraMap, pullback.lift_snd])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      rw [← Category.assoc, ← Iso.eq_comp_inv]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_fst,
          Category.assoc, pullbackSpecComplexToRealIso_inv_snd, pullback.condition]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · simp

private theorem pullbackSpecPiIncl_zero_comp_pullbackSplitBaseIso_hom (T : Over (Spec (.of ℂ))) :
    pullbackSpecPiIncl T.hom 2 0 ≫ (pullbackSplitBaseIso T).hom =
      pullback.lift (𝟙 T.left) T.hom (by simp) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSplitBaseIso, pullback.lift_fst, pullback.lift_fst]
    exact pullbackSpecPiIncl_fst T.hom 2 0
  · rw [Category.assoc, pullbackSplitBaseIso, pullback.lift_snd, pullback.lift_snd,
      pullbackSpecPiIncl_snd_assoc, specPiEval_zero_comp_pullbackSpecComplexToRealIso_inv_fst,
      Category.comp_id]

private theorem pullbackSpecPiIncl_one_comp_pullbackSplitBaseIso_hom (T : Over (Spec (.of ℂ))) :
    pullbackSpecPiIncl T.hom 2 1 ≫ (pullbackSplitBaseIso T).hom =
      pullback.lift (𝟙 T.left) (T.hom ≫ specComplexConj) (by simp) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSplitBaseIso, pullback.lift_fst, pullback.lift_fst]
    exact pullbackSpecPiIncl_fst T.hom 2 1
  · rw [Category.assoc, pullbackSplitBaseIso, pullback.lift_snd, pullback.lift_snd,
      pullbackSpecPiIncl_snd_assoc, specPiEval_one_comp_pullbackSpecComplexToRealIso_inv_fst]

private abbrev realWeilRestrictionBaseChangeLHS (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] : Over (Spec (.of ℂ)) :=
  Over.mk (pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal)

private abbrev realWeilRestrictionBaseChangeRHS (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    Over (Spec (.of ℂ)) :=
  Over.mk
    (pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) ≫
      (X ↘ Spec (.of ℂ)))

private def liftOverBaseChangeLHS {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] {T : Over (Spec (.of ℂ))}
    (u : T ⟶ realWeilRestrictionBaseChangeLHS X) :
    Over.mk (T.hom ≫ specComplexToReal) ⟶ (realWeilRestriction X).asOver (Spec (.of ℝ)) :=
  let uL : T.left ⟶ pullback (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal := u.left
  have huL : uL ≫ pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal = T.hom :=
    Over.w u
  Over.homMk (uL ≫ pullback.fst (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal)
    (by
      change (uL ≫ pullback.fst _ _) ≫ (realWeilRestriction X ↘ Spec (.of ℝ)) =
        T.hom ≫ specComplexToReal
      rw [Category.assoc, pullback.condition, ← Category.assoc, huL])

/-- Forward map on `T`-valued points from `(Res_{ℂ/ℝ} X) ×_{Spec ℝ} Spec ℂ` to
`X ×_{Spec ℂ} ({}^τ X)`. -/
private def realWeilRestrictionBaseChangeToFun (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] (T : Over (Spec (.of ℂ)))
    (u : T ⟶ realWeilRestrictionBaseChangeLHS X) :
    T ⟶ realWeilRestrictionBaseChangeRHS X :=
  let φ := weilRestrictionOverHomEquiv specComplexToReal X (Over.mk (T.hom ≫ specComplexToReal))
    (liftOverBaseChangeLHS u)
  let φL : pullback (T.hom ≫ specComplexToReal) specComplexToReal ⟶ X := φ.left
  have hφL : φL ≫ (X ↘ Spec (.of ℂ)) = pullback.snd (T.hom ≫ specComplexToReal) specComplexToReal :=
    Over.w φ
  let f₀ : T.left ⟶ X := pullback.lift (𝟙 T.left) T.hom (by simp) ≫ φL
  let f₁ : T.left ⟶ X := pullback.lift (𝟙 T.left) (T.hom ≫ specComplexConj) (by simp) ≫ φL
  have hf₀ : f₀ ≫ (X ↘ Spec (.of ℂ)) = T.hom := by
    rw [Category.assoc, hφL, pullback.lift_snd]
  have hf₁ : f₁ ≫ (X ↘ Spec (.of ℂ)) = T.hom ≫ specComplexConj := by
    rw [Category.assoc, hφL, pullback.lift_snd]
  let g₁ : T.left ⟶ complexConjugateScheme X := pullback.lift f₁ T.hom hf₁
  have hg₁ : g₁ ≫ (complexConjugateScheme X ↘ Spec (.of ℂ)) = T.hom := by
    rw [complexConjugateScheme_over_def]
    exact pullback.lift_snd f₁ T.hom hf₁
  Over.homMk (pullback.lift f₀ g₁ (hf₀.trans hg₁.symm)) (by
    change pullback.lift f₀ g₁ (hf₀.trans hg₁.symm) ≫
      pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) ≫
      (X ↘ Spec (.of ℂ)) = T.hom
    rw [pullback.lift_fst_assoc, hf₀])

private theorem realWeilRestrictionBaseChangeToFun_left_fst (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [HasWeilRestriction specComplexToReal X]
    (T : Over (Spec (.of ℂ))) (u : T ⟶ realWeilRestrictionBaseChangeLHS X) :
    (realWeilRestrictionBaseChangeToFun X T u).left ≫
      pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) =
    pullback.lift (𝟙 T.left) T.hom (by simp) ≫
      (weilRestrictionOverHomEquiv specComplexToReal X (Over.mk (T.hom ≫ specComplexToReal))
        (liftOverBaseChangeLHS u)).left :=
  pullback.lift_fst _ _ _

private theorem realWeilRestrictionBaseChangeToFun_left_snd_fst (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [HasWeilRestriction specComplexToReal X]
    (T : Over (Spec (.of ℂ))) (u : T ⟶ realWeilRestrictionBaseChangeLHS X) :
    ((realWeilRestrictionBaseChangeToFun X T u).left ≫
      pullback.snd (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ))) ≫
      complexConjugateSchemeFst X =
    pullback.lift (𝟙 T.left) (T.hom ≫ specComplexConj) (by simp) ≫
      (weilRestrictionOverHomEquiv specComplexToReal X (Over.mk (T.hom ≫ specComplexToReal))
        (liftOverBaseChangeLHS u)).left :=
  (congrArg (· ≫ complexConjugateSchemeFst X) (pullback.lift_snd _ _ _)).trans
    (pullback.lift_fst _ _ _)

private theorem realWeilRestrictionBaseChangeToFun_left_snd_snd (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [HasWeilRestriction specComplexToReal X]
    (T : Over (Spec (.of ℂ))) (u : T ⟶ realWeilRestrictionBaseChangeLHS X) :
    ((realWeilRestrictionBaseChangeToFun X T u).left ≫
      pullback.snd (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ))) ≫
      (complexConjugateScheme X ↘ Spec (.of ℂ)) =
    T.hom :=
  (congrArg (· ≫ (complexConjugateScheme X ↘ Spec (.of ℂ))) (pullback.lift_snd _ _ _)).trans
    (by rw [complexConjugateScheme_over_def]; exact pullback.lift_snd _ _ _)

private theorem glueSplitFinTwoComplex_over {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (T : Over (Spec (.of ℂ))) (f₀ f₁ : T.left ⟶ X)
    (hf₀ : f₀ ≫ (X ↘ Spec (.of ℂ)) = T.hom)
    (hf₁ : f₁ ≫ (X ↘ Spec (.of ℂ)) = T.hom ≫ specComplexConj) :
    ((pullbackSplitBaseIso T).inv ≫ glueSplitFinTwoComplex T f₀ f₁) ≫ (X ↘ Spec (.of ℂ)) =
      pullback.snd (T.hom ≫ specComplexToReal) specComplexToReal := by
  rw [Category.assoc, Iso.inv_comp_eq]
  apply glueSplitFinTwoComplex_hom_ext T
  · rw [← Category.assoc, pullbackSpecPiIncl_zero_comp_glueSplitFinTwoComplex, hf₀,
      ← Category.assoc, pullbackSpecPiIncl_zero_comp_pullbackSplitBaseIso_hom, pullback.lift_snd]
  · rw [← Category.assoc, pullbackSpecPiIncl_one_comp_glueSplitFinTwoComplex, hf₁,
      ← Category.assoc, pullbackSpecPiIncl_one_comp_pullbackSplitBaseIso_hom, pullback.lift_snd]

/-- Inverse map on `T`-valued points from `X ×_{Spec ℂ} ({}^τ X)` to
`(Res_{ℂ/ℝ} X) ×_{Spec ℝ} Spec ℂ`. -/
private def realWeilRestrictionBaseChangeInvFun (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] (T : Over (Spec (.of ℂ)))
    (v : T ⟶ realWeilRestrictionBaseChangeRHS X) :
    T ⟶ realWeilRestrictionBaseChangeLHS X :=
  let vL : T.left ⟶ pullback (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) :=
    v.left
  let f₀ : T.left ⟶ X :=
    vL ≫ pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ))
  let g₁ : T.left ⟶ complexConjugateScheme X :=
    vL ≫ pullback.snd (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ))
  let f₁ : T.left ⟶ X := g₁ ≫ complexConjugateSchemeFst X
  have hf₀ : f₀ ≫ (X ↘ Spec (.of ℂ)) = T.hom := by
    have hv : vL ≫ pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) ≫
        (X ↘ Spec (.of ℂ)) = T.hom := Over.w v
    rwa [← Category.assoc] at hv
  have hg₁ : g₁ ≫ (complexConjugateScheme X ↘ Spec (.of ℂ)) = T.hom := by
    rw [← hf₀]
    change (vL ≫ pullback.snd _ _) ≫ _ = (vL ≫ pullback.fst _ _) ≫ _
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hf₁ : f₁ ≫ (X ↘ Spec (.of ℂ)) = T.hom ≫ specComplexConj := by
    rw [Category.assoc, complexConjugateSchemeFst_comp_over, reassoc_of% hg₁]
  let ψ : pullback (T.hom ≫ specComplexToReal) specComplexToReal ⟶ X :=
    (pullbackSplitBaseIso T).inv ≫ glueSplitFinTwoComplex T f₀ f₁
  let φ : Over.mk (pullback.snd (T.hom ≫ specComplexToReal) specComplexToReal) ⟶
      X.asOver (Spec (.of ℂ)) :=
    Over.homMk ψ (glueSplitFinTwoComplex_over T f₀ f₁ hf₀ hf₁)
  let uℝ := (weilRestrictionOverHomEquiv specComplexToReal X
    (Over.mk (T.hom ≫ specComplexToReal))).symm φ
  Over.homMk (pullback.lift uℝ.left T.hom (Over.w uℝ)) (by
    change pullback.lift uℝ.left T.hom (Over.w uℝ) ≫
      pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal = T.hom
    exact pullback.lift_snd _ _ _)

private theorem realWeilRestrictionBaseChange_left_inv (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] (T : Over (Spec (.of ℂ)))
    (u : T ⟶ realWeilRestrictionBaseChangeLHS X) :
    realWeilRestrictionBaseChangeInvFun X T (realWeilRestrictionBaseChangeToFun X T u) = u := by
  let uℝ := liftOverBaseChangeLHS u
  let φ := weilRestrictionOverHomEquiv specComplexToReal X (Over.mk (T.hom ≫ specComplexToReal)) uℝ
  let φL : pullback (T.hom ≫ specComplexToReal) specComplexToReal ⟶ X := φ.left
  have hφL : φL ≫ (X ↘ Spec (.of ℂ)) = pullback.snd (T.hom ≫ specComplexToReal) specComplexToReal :=
    Over.w φ
  have hglued :
      glueSplitFinTwoComplex T
        (pullback.lift (𝟙 T.left) T.hom (by simp) ≫ φL)
        (pullback.lift (𝟙 T.left) (T.hom ≫ specComplexConj) (by simp) ≫ φL) =
      (pullbackSplitBaseIso T).hom ≫ φL := by
    apply glueSplitFinTwoComplex_hom_ext T
    · exact (pullbackSpecPiIncl_zero_comp_glueSplitFinTwoComplex T _ _).trans
        ((congrArg (· ≫ φL) (pullbackSpecPiIncl_zero_comp_pullbackSplitBaseIso_hom T)).symm.trans
          (Category.assoc _ _ _))
    · exact (pullbackSpecPiIncl_one_comp_glueSplitFinTwoComplex T _ _).trans
        ((congrArg (· ≫ φL) (pullbackSpecPiIncl_one_comp_pullbackSplitBaseIso_hom T)).symm.trans
          (Category.assoc _ _ _))
  let v := realWeilRestrictionBaseChangeToFun X T u
  let vL : T.left ⟶ pullback (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) :=
    v.left
  let vf₀ : T.left ⟶ X :=
    vL ≫ pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ))
  let vf₁ : T.left ⟶ X :=
    (vL ≫ pullback.snd (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ))) ≫
      complexConjugateSchemeFst X
  have hvf₀ : vf₀ = pullback.lift (𝟙 T.left) T.hom (by simp) ≫ φL :=
    realWeilRestrictionBaseChangeToFun_left_fst X T u
  have hvf₁ : vf₁ = pullback.lift (𝟙 T.left) (T.hom ≫ specComplexConj) (by simp) ≫ φL :=
    realWeilRestrictionBaseChangeToFun_left_snd_fst X T u
  have hvf₀_over : vf₀ ≫ (X ↘ Spec (.of ℂ)) = T.hom := by
    rw [hvf₀, Category.assoc, hφL, pullback.lift_snd]
  have hvf₁_over : vf₁ ≫ (X ↘ Spec (.of ℂ)) = T.hom ≫ specComplexConj := by
    rw [hvf₁, Category.assoc, hφL, pullback.lift_snd]
  let ψ : pullback (T.hom ≫ specComplexToReal) specComplexToReal ⟶ X :=
    (pullbackSplitBaseIso T).inv ≫ glueSplitFinTwoComplex T vf₀ vf₁
  have hψ : ψ = φL := by
    dsimp only [ψ]
    rw [hvf₀, hvf₁, hglued, Iso.inv_hom_id_assoc]
  have hφEq :
      (Over.homMk ψ (glueSplitFinTwoComplex_over T vf₀ vf₁ hvf₀_over hvf₁_over) :
        Over.mk (pullback.snd (T.hom ≫ specComplexToReal) specComplexToReal) ⟶
          X.asOver (Spec (.of ℂ))) = φ :=
    Over.OverMorphism.ext hψ
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine (pullback.lift_fst _ _ _).trans ?_
    change ((weilRestrictionOverHomEquiv specComplexToReal X
      (Over.mk (T.hom ≫ specComplexToReal))).symm
        (Over.homMk ψ (glueSplitFinTwoComplex_over T vf₀ vf₁ hvf₀_over hvf₁_over))).left = uℝ.left
    rw [hφEq]
    exact congrArg CommaMorphism.left
      ((weilRestrictionOverHomEquiv specComplexToReal X
        (Over.mk (T.hom ≫ specComplexToReal))).symm_apply_apply uℝ)
  · exact (pullback.lift_snd _ _ _).trans (Over.w u).symm

private theorem realWeilRestrictionBaseChange_right_inv (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] (T : Over (Spec (.of ℂ)))
    (v : T ⟶ realWeilRestrictionBaseChangeRHS X) :
    realWeilRestrictionBaseChangeToFun X T (realWeilRestrictionBaseChangeInvFun X T v) = v := by
  let vL : T.left ⟶ pullback (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) :=
    v.left
  let f₀ : T.left ⟶ X :=
    vL ≫ pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ))
  let g₁ : T.left ⟶ complexConjugateScheme X :=
    vL ≫ pullback.snd (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ))
  let f₁ : T.left ⟶ X := g₁ ≫ complexConjugateSchemeFst X
  have hf₀ : f₀ ≫ (X ↘ Spec (.of ℂ)) = T.hom := by
    have hv : vL ≫ pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) ≫
        (X ↘ Spec (.of ℂ)) = T.hom := Over.w v
    rwa [← Category.assoc] at hv
  have hg₁ : g₁ ≫ (complexConjugateScheme X ↘ Spec (.of ℂ)) = T.hom := by
    rw [← hf₀]
    change (vL ≫ pullback.snd _ _) ≫ _ = (vL ≫ pullback.fst _ _) ≫ _
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hf₁ : f₁ ≫ (X ↘ Spec (.of ℂ)) = T.hom ≫ specComplexConj := by
    rw [Category.assoc, complexConjugateSchemeFst_comp_over, reassoc_of% hg₁]
  let φ : Over.mk (pullback.snd (T.hom ≫ specComplexToReal) specComplexToReal) ⟶
      X.asOver (Spec (.of ℂ)) :=
    Over.homMk ((pullbackSplitBaseIso T).inv ≫ glueSplitFinTwoComplex T f₀ f₁)
      (glueSplitFinTwoComplex_over T f₀ f₁ hf₀ hf₁)
  let uℝ := (weilRestrictionOverHomEquiv specComplexToReal X
    (Over.mk (T.hom ≫ specComplexToReal))).symm φ
  have huEq : liftOverBaseChangeLHS (realWeilRestrictionBaseChangeInvFun X T v) = uℝ := by
    apply Over.OverMorphism.ext
    change pullback.lift uℝ.left T.hom (Over.w uℝ) ≫
      pullback.fst (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal = uℝ.left
    exact pullback.lift_fst _ _ _
  have happly :
      (weilRestrictionOverHomEquiv specComplexToReal X (Over.mk (T.hom ≫ specComplexToReal))
        uℝ).left = (pullbackSplitBaseIso T).inv ≫ glueSplitFinTwoComplex T f₀ f₁ :=
    congrArg CommaMorphism.left
      ((weilRestrictionOverHomEquiv specComplexToReal X
        (Over.mk (T.hom ≫ specComplexToReal))).apply_symm_apply φ)
  apply Over.OverMorphism.ext; apply pullback.hom_ext
  · rw [realWeilRestrictionBaseChangeToFun_left_fst, huEq, happly]
    exact (congrArg (· ≫ _) (pullbackSpecPiIncl_zero_comp_pullbackSplitBaseIso_hom T).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (pullbackSpecPiIncl T.hom 2 0 ≫ ·)
        (Iso.hom_inv_id_assoc _ _)).trans
        (pullbackSpecPiIncl_zero_comp_glueSplitFinTwoComplex T f₀ f₁)))
  · apply complexConjugateScheme_hom_ext
    · rw [realWeilRestrictionBaseChangeToFun_left_snd_fst, huEq, happly]
      exact (congrArg (· ≫ _) (pullbackSpecPiIncl_one_comp_pullbackSplitBaseIso_hom T).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (pullbackSpecPiIncl T.hom 2 1 ≫ ·)
          (Iso.hom_inv_id_assoc _ _)).trans
          (pullbackSpecPiIncl_one_comp_glueSplitFinTwoComplex T f₀ f₁)))
    · exact (realWeilRestrictionBaseChangeToFun_left_snd_snd X T _).trans hg₁.symm

private def realWeilRestrictionBaseChangeYonedaIso (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] :
    yoneda.obj (realWeilRestrictionBaseChangeLHS X) ≅
      yoneda.obj (realWeilRestrictionBaseChangeRHS X) :=
  NatIso.ofComponents
    (fun T ↦
      { hom := TypeCat.ofHom (realWeilRestrictionBaseChangeToFun X T.unop)
        inv := TypeCat.ofHom (realWeilRestrictionBaseChangeInvFun X T.unop)
        hom_inv_id := by ext u; exact realWeilRestrictionBaseChange_left_inv X T.unop u
        inv_hom_id := by ext v; exact realWeilRestrictionBaseChange_right_inv X T.unop v })
    (fun {T₁ T₂} k ↦ by
      ext u
      let kℝ : Over.mk (T₂.unop.hom ≫ specComplexToReal) ⟶
          Over.mk (T₁.unop.hom ≫ specComplexToReal) :=
        Over.homMk k.unop.left (by dsimp; rw [← Category.assoc, Over.w k.unop])
      have hku : liftOverBaseChangeLHS (k.unop ≫ u) = kℝ ≫ liftOverBaseChangeLHS u :=
        Over.OverMorphism.ext (Category.assoc _ _ _)
      have hnat :
          (weilRestrictionOverHomEquiv specComplexToReal X
            (Over.mk (T₂.unop.hom ≫ specComplexToReal)) (kℝ ≫ liftOverBaseChangeLHS u)).left =
          ((Over.pullback specComplexToReal).map kℝ).left ≫
            (weilRestrictionOverHomEquiv specComplexToReal X
              (Over.mk (T₁.unop.hom ≫ specComplexToReal)) (liftOverBaseChangeLHS u)).left :=
        congrArg CommaMorphism.left
          (weilRestrictionOverHomEquiv_comp specComplexToReal kℝ (liftOverBaseChangeLHS u))
      apply Over.OverMorphism.ext; apply pullback.hom_ext
      · change (realWeilRestrictionBaseChangeToFun X T₂.unop (k.unop ≫ u)).left ≫ _ =
          k.unop.left ≫ (realWeilRestrictionBaseChangeToFun X T₁.unop u).left ≫ _
        rw [realWeilRestrictionBaseChangeToFun_left_fst,
          realWeilRestrictionBaseChangeToFun_left_fst, hku, hnat]
        have hl : pullback.lift (𝟙 T₂.unop.left) T₂.unop.hom (by simp) ≫
            ((Over.pullback specComplexToReal).map kℝ).left =
          k.unop.left ≫ pullback.lift (𝟙 T₁.unop.left) T₁.unop.hom (by simp) := by
          apply pullback.hom_ext <;> simp [kℝ]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (Category.assoc _ _ _))
      · change (realWeilRestrictionBaseChangeToFun X T₂.unop (k.unop ≫ u)).left ≫ _ =
          k.unop.left ≫ (realWeilRestrictionBaseChangeToFun X T₁.unop u).left ≫ _
        apply complexConjugateScheme_hom_ext
        · rw [realWeilRestrictionBaseChangeToFun_left_snd_fst, Category.assoc k.unop.left,
            realWeilRestrictionBaseChangeToFun_left_snd_fst, hku, hnat]
          have hl : pullback.lift (𝟙 T₂.unop.left) (T₂.unop.hom ≫ specComplexConj) (by simp) ≫
              ((Over.pullback specComplexToReal).map kℝ).left =
            k.unop.left ≫ pullback.lift (𝟙 T₁.unop.left) (T₁.unop.hom ≫ specComplexConj)
              (by simp) := by
            apply pullback.hom_ext <;> simp [kℝ, Over.w_assoc]
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hl).trans (Category.assoc _ _ _))
        · rw [realWeilRestrictionBaseChangeToFun_left_snd_snd, Category.assoc,
            realWeilRestrictionBaseChangeToFun_left_snd_snd]
          exact (Over.w k.unop).symm)

private def realWeilRestrictionBaseChangeOverIso (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] :
    realWeilRestrictionBaseChangeLHS X ≅ realWeilRestrictionBaseChangeRHS X :=
  Yoneda.fullyFaithful.preimageIso (realWeilRestrictionBaseChangeYonedaIso X)

/-- **Base change of real Weil restriction to `ℂ`.**
For any `ℂ`-scheme `X` admitting a Weil restriction `Res_{ℂ/ℝ} X`, there is a canonical
`Spec ℂ`-scheme isomorphism
`(Res_{ℂ/ℝ} X) ×_{Spec ℝ} Spec ℂ ≅ X ×_{Spec ℂ} ({}^τ X)`. -/
def realWeilRestrictionBaseChangeIso (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] :
    pullback (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal ≅
      pullback (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) :=
  (Over.forget (Spec (.of ℂ))).mapIso (realWeilRestrictionBaseChangeOverIso X)

@[simp, reassoc]
theorem realWeilRestrictionBaseChangeIso_hom_over (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] :
    (realWeilRestrictionBaseChangeIso X).hom ≫
        pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) ≫
        (X ↘ Spec (.of ℂ)) =
      pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal :=
  Over.w (realWeilRestrictionBaseChangeOverIso X).hom

@[simp, reassoc]
theorem realWeilRestrictionBaseChangeIso_inv_over (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] :
    (realWeilRestrictionBaseChangeIso X).inv ≫
        pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal =
      pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) ≫
        (X ↘ Spec (.of ℂ)) :=
  Over.w (realWeilRestrictionBaseChangeOverIso X).inv

/-- Unfolding characterization of `realWeilRestrictionBaseChangeIso` over `Spec ℂ`. -/
theorem realWeilRestrictionBaseChangeIso_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] :
    (realWeilRestrictionBaseChangeIso X).hom ≫
        pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) ≫
        (X ↘ Spec (.of ℂ)) =
      pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal ∧
    (realWeilRestrictionBaseChangeIso X).inv ≫
        pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal =
      pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) ≫
        (X ↘ Spec (.of ℂ)) :=
  ⟨realWeilRestrictionBaseChangeIso_hom_over X, realWeilRestrictionBaseChangeIso_inv_over X⟩

private theorem comp_realWeilRestrictionBaseChangeOverIso_hom (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [HasWeilRestriction specComplexToReal X]
    {T : Over (Spec (.of ℂ))} (u : T ⟶ realWeilRestrictionBaseChangeLHS X) :
    u ≫ (realWeilRestrictionBaseChangeOverIso X).hom =
      realWeilRestrictionBaseChangeToFun X T u :=
  congrArg (fun f : (T ⟶ realWeilRestrictionBaseChangeLHS X) ⟶
      (T ⟶ realWeilRestrictionBaseChangeRHS X) ↦ f u)
    (congrArg (fun η : yoneda.obj (realWeilRestrictionBaseChangeLHS X) ⟶
        yoneda.obj (realWeilRestrictionBaseChangeRHS X) ↦ η.app (op T))
      (Yoneda.fullyFaithful.map_preimage (realWeilRestrictionBaseChangeYonedaIso X).hom))

/-- First projection of `realWeilRestrictionBaseChangeIso`: composing with
`pullback.fst : X ×_{Spec ℂ} {}^τ X ⟶ X` yields the Weil-restriction counit. -/
@[simp, reassoc]
theorem realWeilRestrictionBaseChangeIso_hom_fst (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] :
    (realWeilRestrictionBaseChangeIso X).hom ≫
        pullback.fst (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) =
      weilRestrictionCounit specComplexToReal X := by
  have hcomp :
      (realWeilRestrictionBaseChangeIso X).hom =
        (realWeilRestrictionBaseChangeToFun X (realWeilRestrictionBaseChangeLHS X) (𝟙 _)).left := by
    simpa [realWeilRestrictionBaseChangeIso] using congrArg CommaMorphism.left
      (comp_realWeilRestrictionBaseChangeOverIso_hom X (𝟙 (realWeilRestrictionBaseChangeLHS X)))
  rw [hcomp, realWeilRestrictionBaseChangeToFun_left_fst, weilRestrictionOverHomEquiv_apply_left]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ weilRestrictionCounit _ X) ?_).trans (Category.id_comp _))
  apply pullback.hom_ext
  · simp only [liftOverBaseChangeLHS, Over.mk_left, Over.mk_hom, Category.assoc, limit.lift_π,
      PullbackCone.mk_pt, PullbackCone.mk_π_app, Category.id_comp, Over.homMk_left, Over.id_left]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.id_comp _))
  · simp [liftOverBaseChangeLHS]

/-- Second projection of `realWeilRestrictionBaseChangeIso` followed by `complexConjugateSchemeFst`:
equals base-change conjugation on `(Res_{ℂ/ℝ} X) ×_{Spec ℝ} Spec ℂ` composed with the counit. -/
@[reassoc]
theorem realWeilRestrictionBaseChangeIso_hom_snd_fst (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] :
    (realWeilRestrictionBaseChangeIso X).hom ≫
        pullback.snd (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) ≫
        complexConjugateSchemeFst X =
      pullback.lift
        (pullback.fst (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal)
        (pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal ≫ specComplexConj)
        (by rw [pullback.condition, Category.assoc, specComplexConj_comp_specComplexToReal]) ≫
        weilRestrictionCounit specComplexToReal X := by
  have hcomp :
      (realWeilRestrictionBaseChangeIso X).hom =
        (realWeilRestrictionBaseChangeToFun X (realWeilRestrictionBaseChangeLHS X) (𝟙 _)).left := by
    simpa [realWeilRestrictionBaseChangeIso] using congrArg CommaMorphism.left
      (comp_realWeilRestrictionBaseChangeOverIso_hom X (𝟙 (realWeilRestrictionBaseChangeLHS X)))
  rw [← Category.assoc, hcomp, realWeilRestrictionBaseChangeToFun_left_snd_fst,
    weilRestrictionOverHomEquiv_apply_left]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ weilRestrictionCounit _ X) ?_)
  apply pullback.hom_ext
  · simp only [liftOverBaseChangeLHS, Over.mk_left, Over.mk_hom, Category.assoc, limit.lift_π,
      PullbackCone.mk_pt, PullbackCone.mk_π_app, Over.homMk_left, Over.id_left]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.id_comp _))
  · simp [liftOverBaseChangeLHS]

/-- Second-factor structure-morphism compatibility of `realWeilRestrictionBaseChangeIso`. -/
@[simp, reassoc]
theorem realWeilRestrictionBaseChangeIso_hom_snd_over (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X] :
    (realWeilRestrictionBaseChangeIso X).hom ≫
        pullback.snd (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ)) ≫
        (complexConjugateScheme X ↘ Spec (.of ℂ)) =
      pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal := by
  rw [← pullback.condition, realWeilRestrictionBaseChangeIso_hom_over]

/-- Projection of an arbitrary `ℂ`-point of `(Res_{ℂ/ℝ} X) ×_{Spec ℝ} Spec ℂ` onto `X(ℂ)`. -/
theorem realWeilRestrictionBaseChangeIso_rationalPoint_fst (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [HasWeilRestriction specComplexToReal X]
    (z : (pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal).RationalPoint ℂ) :
    (Scheme.Hom.rationalPointPullbackEquiv
      (IsPullback.of_hasPullback (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ))) ℂ
      (Scheme.Hom.RationalPoint.map (realWeilRestrictionBaseChangeIso_hom_over X) z)).1.hom =
    z.hom ≫ weilRestrictionCounit specComplexToReal X := by
  rw [Scheme.Hom.rationalPointPullbackEquiv_apply_fst_hom, Scheme.Hom.RationalPoint.map_hom,
    Category.assoc, realWeilRestrictionBaseChangeIso_hom_fst]

/-- Projection of an arbitrary `ℂ`-point of `(Res_{ℂ/ℝ} X) ×_{Spec ℝ} Spec ℂ` onto
`({}^τ X)(ℂ)` (followed by `complexConjugateSchemeFst`). -/
theorem realWeilRestrictionBaseChangeIso_rationalPoint_snd_fst (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [HasWeilRestriction specComplexToReal X]
    (z : (pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal).RationalPoint ℂ) :
    (Scheme.Hom.rationalPointPullbackEquiv
      (IsPullback.of_hasPullback (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ))) ℂ
      (Scheme.Hom.RationalPoint.map (realWeilRestrictionBaseChangeIso_hom_over X) z)).2.hom ≫
      complexConjugateSchemeFst X =
    pullback.lift
      (z.hom ≫ pullback.fst (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal)
      (z.hom ≫ pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal ≫
        specComplexConj)
      (by rw [Category.assoc, pullback.condition, Category.assoc, Category.assoc,
        specComplexConj_comp_specComplexToReal]) ≫
      weilRestrictionCounit specComplexToReal X := by
  rw [Scheme.Hom.rationalPointPullbackEquiv_apply_snd_hom, Scheme.Hom.RationalPoint.map_hom,
    Category.assoc, Category.assoc, realWeilRestrictionBaseChangeIso_hom_snd_fst, ← Category.assoc]
  congr 1; apply pullback.hom_ext <;> simp

/-- **Point-level diagonal compatibility of `realWeilRestrictionBaseChangeIso`.**
For any `y : (Res_{ℂ/ℝ} X)(ℝ)` corresponding to `x : X(ℂ)`, passing `y` to a `ℂ`-point of
`(Res_{ℂ/ℝ} X) ×_{Spec ℝ} Spec ℂ` yields `(x, ι_X(x))` in `X(ℂ) × ({}^τ X)(ℂ)`. -/
theorem realWeilRestrictionBaseChangeIso_rationalPoint_compat (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [HasWeilRestriction specComplexToReal X]
    (y : (realWeilRestriction X ↘ Spec (.of ℝ)).RationalPoint ℝ) :
    let yℂ : (pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal).RationalPoint
        ℂ :=
      (Scheme.Hom.rationalPointBaseChangeEquiv
        (IsPullback.of_hasPullback (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal)
        ℂ).symm (y.extendScalars (Algebra.ofId ℝ ℂ))
    Scheme.Hom.rationalPointPullbackEquiv
      (IsPullback.of_hasPullback (X ↘ Spec (.of ℂ)) ((complexConjugateScheme X) ↘ Spec (.of ℂ))) ℂ
      (Scheme.Hom.RationalPoint.map (realWeilRestrictionBaseChangeIso_hom_over X) yℂ) =
    (realWeilRestrictionRealPointsEquiv X y,
      complexConjugatePointEquiv X (realWeilRestrictionRealPointsEquiv X y)) := by
  intro yℂ
  let yOver : specRealAsOver ⟶ (realWeilRestriction X).asOver (Spec (.of ℝ)) :=
    Over.homMk y.hom (y.comp_eq.trans (specMap_algebraMap_id ℝ))
  have hyℂ_fst :
      yℂ.hom ≫ pullback.fst (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal =
        specComplexToReal ≫ y.hom := by
    have h : ((Scheme.Hom.rationalPointBaseChangeEquiv
          (IsPullback.of_hasPullback (realWeilRestriction X ↘ Spec (.of ℝ))
            (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))))
          ℂ).symm (y.extendScalars (Algebra.ofId ℝ ℂ))).hom ≫
          pullback.fst (realWeilRestriction X ↘ Spec (.of ℝ))
            (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) =
          Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) ≫ y.hom := by
      rw [Scheme.Hom.rationalPointBaseChangeEquiv_symm_apply_hom, IsPullback.lift_fst,
        Scheme.Hom.RationalPoint.extendScalars_hom]; rfl
    exact h
  have hyℂ_snd :
      yℂ.hom ≫ pullback.snd (realWeilRestriction X ↘ Spec (.of ℝ)) specComplexToReal =
        𝟙 (Spec (.of ℂ)) :=
    yℂ.comp_eq.trans (specMap_algebraMap_id ℂ)
  have hpt : (realWeilRestrictionRealPointsEquiv X y).hom =
      pullbackIdSpecComplexIso.inv ≫
        (weilRestrictionOverHomEquiv specComplexToReal X specRealAsOver yOver).left := rfl
  apply Prod.ext
  · apply Scheme.Hom.RationalPoint.ext
    rw [realWeilRestrictionBaseChangeIso_rationalPoint_fst, hpt,
      weilRestrictionOverHomEquiv_apply_left]
    refine (congrArg (· ≫ weilRestrictionCounit specComplexToReal X) ?_).trans
      (Category.assoc _ _ _)
    apply pullback.hom_ext
    · simp only [hyℂ_fst, yOver, pullbackIdSpecComplexIso, Over.mk_left, Over.mk_hom,
        Category.assoc, limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ y.hom) (pullback.lift_fst _ _ _))).symm
    · simp [hyℂ_snd, pullbackIdSpecComplexIso]
  · apply Scheme.Hom.RationalPoint.ext
    apply complexConjugateScheme_hom_ext
    · rw [realWeilRestrictionBaseChangeIso_rationalPoint_snd_fst,
        complexConjugatePointEquiv_apply_hom_fst, hpt, weilRestrictionOverHomEquiv_apply_left]
      refine (congrArg (· ≫ weilRestrictionCounit specComplexToReal X) ?_).trans
        ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
      apply pullback.hom_ext
      · simp only [hyℂ_fst, yOver, pullbackIdSpecComplexIso, limit.lift_π, PullbackCone.mk_pt,
          PullbackCone.mk_π_app, Over.mk_left, Over.mk_hom, Category.assoc]
        exact (specComplexConj_comp_specComplexToReal_assoc y.hom).symm.trans
          (congrArg (specComplexConj ≫ ·)
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ y.hom) (pullback.lift_fst _ _ _))).symm)
      · simp [reassoc_of% hyℂ_snd, pullbackIdSpecComplexIso]
    · rw [Scheme.Hom.rationalPointPullbackEquiv_apply_snd_hom, Scheme.Hom.RationalPoint.map_hom,
        Category.assoc, Category.assoc, realWeilRestrictionBaseChangeIso_hom_snd_over, hyℂ_snd]
      exact ((complexConjugatePointEquiv X (realWeilRestrictionRealPointsEquiv X y)).comp_eq.trans
        (specMap_algebraMap_id ℂ)).symm

end RealWeilRestriction

end PaperLib.AlgebraicGeometry
