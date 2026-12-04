/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.AbelianHilbertNinety
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift

import PaperLib.NumberTheory.Automorphic.SatakeMultiplicity
import PaperLib.NumberTheory.ModularForms.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Conductor
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent

/-!
# Abelian Rank-One Definite Unitary Base Change via Adelic Hilbert's Theorem 90

Building on `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.AbelianHilbertNinety`,
this module establishes the unconditional rank-one ($n = 1$) base change from any totally definite
CM unitary group $\mathrm{U}(J)(\mathbb{A}_{E^+})$ to $\mathrm{GL}_1(\mathbb{A}_E)$ under standard
Lean axioms, together with hypothesis-sharpness counterexamples.

## Main results

* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.exists_heckeBaseChange_rank_one`:
  pulling back any definite unitary automorphic representation $\pi$ of rank $n = 1$ and regular
  $C$-algebraic weight $a$ along `adelicNormOneRatioHom J` produces a unitary Hecke character
  $\omega_0 : \mathrm{HeckeCharacter}\,E$ ($\omega_0.\mathrm{shift} = 0$) whose representation
  `AutomorphicForm.heckeGL1Rep ω₀` is unitary cuspidal automorphic, regular $C$-algebraic of weight
  $a$, conjugate-self-dual, and matches all split-place Satake polynomials outside $S_0$.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.exists_isobaricBaseChange_rank_one`:
  unconditional $n = 1$ ($r = 1$, $\sigma_0 = 0$) case of definite unitary isobaric base change.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.mul_complexConj_eq_one_of_ratio`:
  necessity of the norm-one condition $u \bar{u} = 1$ in quadratic Hilbert's Theorem 90.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.not_exists_complexConj_ratio_two`:
  sharpness counterexample $u = 2$ over any CM number field $E$.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.exists_unitary_not_finrank_one`:
  sharpness of topological irreducibility in abelian unitary Schur's lemma on $\mathbb{C}^2$.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.normPow_not_unitary_pullback`:
  sharpness of unitarity ($\omega_0.\mathrm{shift} = 0$) for non-unitary norm characters.

## References

* D. Hilbert, *Die Theorie der algebraischen Zahlkörper*, *Jahresber. Deutsch. Math.-Verein.* 4
  (1897), 175–546, Satz 90.
* E. Artin and J. Tate, *Class Field Theory*, W. A. Benjamin, New York, 1967.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Ann. of Math.
  Stud. 123, Princeton Univ. Press, 1990.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, *Astérisque* 336 (2011), 1–116,
  Cor. 5.3.
-/

public noncomputable section

open AutomorphicForm Complex IsDedekindDomain Module NumberField Polynomial
open PaperLib.AutomorphicForm
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.LFunctions
open scoped AdeleExtension AdicCompletionExtension BigOperators ComplexConjugate
open scoped FiniteAdeleExtension InfiniteAdeleExtension InnerProductSpace Matrix MatrixGroups
open scoped NumberField RestrictedProduct TensorProduct Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Local-Global Compatibility of the Adelic Norm-One Ratio Homomorphism -/

section LocalGlobalCompatibility

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

private lemma apply_cmRatToAdelicU_eq_self {J : Matrix (Fin 1) (Fin 1) E}
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (π : ContRepresentation ℂ
      (cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) H₀)
    (W : Submodule ℂ H₀)
    (ι : W →ₗ[ℂ] (cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) → ℂ))
    (hdense : Dense (W : Set H₀))
    (hinvW : ∀ g (w : W), π g w.1 ∈ W)
    (hinj : Function.Injective ι)
    (heq : ∀ (w : W) h g (hw' : π h w.1 ∈ W), ι ⟨π h w.1, hw'⟩ g = ι w (g * h))
    (hleft : ∀ (w : W) (γ : UnitarySimilitude.U J) g, ι w (cmRatToAdelicU J γ * g) = ι w g)
    (γ : UnitarySimilitude.U J) (x : H₀) :
    π (cmRatToAdelicU J γ) x = x := by
  let h := cmRatToAdelicU J γ
  have hW : ∀ w : W, π h w.1 = w.1 := fun w ↦ by
    have hw' : π h w.1 ∈ W := hinvW h w
    have hι : ι ⟨π h w.1, hw'⟩ = ι w := funext fun g ↦ by
      rw [heq w h g hw', mul_comm g h]
      exact hleft w γ g
    exact congrArg Subtype.val (hinj hι)
  have hcl : IsClosed {y : H₀ | π h y = y} :=
    isClosed_eq (ContinuousLinearMap.continuous (π h)) continuous_id
  exact hcl.closure_subset_iff.mpr (fun y hy ↦ hW ⟨y, hy⟩) (hdense x)

section ArchimedeanCompatibility

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

private def complexNormOneUnitary (b₀ : ℂˣ) :
    UnitarySimilitude.U (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  let sU := Units.map (starRingEnd ℂ).toMonoidHom
  let u₀ : ℂˣ := b₀ * (sU b₀)⁻¹
  ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) u₀, by
    rw [UnitarySimilitude.mem_U_iff]
    have hsU : ∀ x : ℂˣ, sU (sU x) = x := fun x ↦ Units.ext (star_star (x : ℂ))
    have hnorm_u : u₀ * sU u₀ = 1 := by dsimp only [u₀]; rw [map_mul, map_inv, hsU]; group
    have hnorm : (u₀ : ℂ) * star (u₀ : ℂ) = 1 := by
      have hv := congrArg Units.val hnorm_u
      rwa [Units.val_mul, Units.val_one, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, starRingEnd_apply] at hv
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.conjTranspose_apply, Matrix.one_apply_eq]
    change (u₀ : ℂ) * 1 * star (u₀ : ℂ) = 1
    rw [mul_one, hnorm]⟩

private def conjFrameUnitary {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (C : GL (Fin n) ℂ) (hC : C.val * M * (C.val)ᴴ = 1)
    (u : UnitarySimilitude.U (1 : Matrix (Fin n) (Fin n) ℂ)) : UnitarySimilitude.U M :=
  ⟨C⁻¹ * u.1 * C, UnitarySimilitude.mem_U_iff.mpr <| by
    have hu : u.1.val * (u.1.val)ᴴ = 1 := by simpa using UnitarySimilitude.mem_U_iff.mp u.2
    have hCi : (C⁻¹).val * C.val = 1 := Units.inv_mul C
    have hCiH : (C.val)ᴴ * ((C⁻¹).val)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hCi, Matrix.conjTranspose_one]
    calc (C⁻¹ * u.1 * C).val * M * ((C⁻¹ * u.1 * C).val)ᴴ
        = (C⁻¹).val * u.1.val * (C.val * M * (C.val)ᴴ) * (u.1.val)ᴴ * ((C⁻¹).val)ᴴ := by
            simp only [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (C⁻¹).val * (u.1.val * (u.1.val)ᴴ) * ((C⁻¹).val)ᴴ := by
            rw [hC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (C⁻¹).val * ((C⁻¹).val)ᴴ := by rw [hu, Matrix.mul_one]
      _ = (C⁻¹).val * (C.val * M * (C.val)ᴴ) * ((C⁻¹).val)ᴴ := by rw [hC, Matrix.mul_one]
      _ = ((C⁻¹).val * C.val) * M * ((C.val)ᴴ * ((C⁻¹).val)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hCi, hCiH, Matrix.one_mul, Matrix.mul_one]⟩

private lemma infiniteAdeleEquiv_ofCompletion_same_complex {K L : Type*} [Field K] [NumberField K]
    [Field L] (e : K ≃+* L) {u : InfinitePlace K} (hu_c : u.IsComplex)
    {w : InfinitePlace L} (hw_c : w.IsComplex) (hw : w.comap e.toRingHom = u)
    (hconj : ∀ x : K, w.embedding (e x) = star (u.embedding x)) (y : u.Completion) :
    InfinitePlace.Completion.ringEquivComplexOfIsComplex hw_c
      ((infiniteAdeleEquiv K L e (AdeleRing.ofCompletion (𝓞 K) K u y).1) w) =
      star (InfinitePlace.Completion.ringEquivComplexOfIsComplex hu_c y) := by
  let := e.toRingHom.toAlgebra
  have hw' : w.comap (algebraMap K L) = u := hw
  subst hw'
  have : w.LiesOver (w.comap (algebraMap K L)) := ⟨rfl⟩
  rw [infiniteAdeleEquiv_apply K L e, fst_ofComp_apply_sameU]
  let f₁ : (w.comap (algebraMap K L)).Completion → ℂ := fun z ↦
    InfinitePlace.Completion.ringEquivComplexOfIsComplex hw_c
      (AbsoluteValue.Completion.map (w.comap (algebraMap K L)).1 w.1 z)
  let f₂ : (w.comap (algebraMap K L)).Completion → ℂ := fun z ↦
    star (InfinitePlace.Completion.ringEquivComplexOfIsComplex hu_c z)
  have hf₁ : Continuous f₁ :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
      (AbsoluteValue.Completion.continuous_map _ w.1)
  have hf₂ : Continuous f₂ :=
    continuous_star.comp (InfinitePlace.Completion.isometry_extensionEmbedding _).continuous
  refine congrFun ((AbsoluteValue.Completion.denseRange_coe _).equalizer hf₁ hf₂ ?_) y
  funext a
  change f₁ (a : (w.comap (algebraMap K L)).Completion) =
    f₂ (a : (w.comap (algebraMap K L)).Completion)
  dsimp only [f₁, f₂]
  rw [AbsoluteValue.Completion.map_coe, WithAbs.map_apply,
    InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply,
    InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply,
    InfinitePlace.Completion.extensionEmbedding_coe,
    InfinitePlace.Completion.extensionEmbedding_coe,
    ← WithAbs.equiv_symm_apply, RingEquiv.apply_symm_apply]
  exact hconj (WithAbs.equiv _ a)

private lemma infiniteAdeleEquiv_ofCompletion_ne {K L : Type*} [Field K] [NumberField K]
    [Field L] (e : K ≃+* L) {u : InfinitePlace K} {w' : InfinitePlace L}
    (hne : w'.comap e.toRingHom ≠ u) (y : u.Completion) :
    (infiniteAdeleEquiv K L e (AdeleRing.ofCompletion (𝓞 K) K u y).1) w' = 1 := by
  let := e.toRingHom.toAlgebra
  have hne' : w'.comap (algebraMap K L) ≠ u := hne
  rw [infiniteAdeleEquiv_apply K L e, fst_ofComp_apply_of_neU K hne', map_one]

private lemma infiniteAdeleEquiv_complexConj_ofCompletion_eq {u w : InfinitePlace E}
    (hw : w.comap (IsCMField.complexConj E).toRingEquiv.toRingHom = u)
    (y : u.Completion) :
    let eu := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex u)
    let ew := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    ew ((infiniteAdeleEquiv E E (IsCMField.complexConj E).toRingEquiv
      (AdeleRing.ofCompletion (𝓞 E) E u y).1) w) = star (eu y) := by
  intro _eu _ew
  have hwm : w.comap (IsCMField.complexConj E).toRingEquiv.toRingHom = w := by
    ext x; exact IsCMField.infinitePlace_complexConj E w x
  have huw : u = w := hw.symm.trans hwm
  exact infiniteAdeleEquiv_ofCompletion_same_complex (IsCMField.complexConj E).toRingEquiv
    (IsTotallyComplex.isComplex u) (IsTotallyComplex.isComplex w) hw
    (fun x ↦ by rw [huw]; exact IsCMField.complexEmbedding_complexConj E w.embedding x) y

omit [IsCMField E] in
private lemma extensionEmbedding_adeleExtension_ofCompletion_sub_one_fst
    (w : InfinitePlace E)
    (y : (w.comap (algebraMap (maximalRealSubfield E) E)).Completion) :
    InfinitePlace.Completion.extensionEmbedding w
      ((adeleExtension (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) (𝓞 E) E
        (AdeleRing.ofCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
          (w.comap (algebraMap (maximalRealSubfield E) E)) (y + 1) - 1)).1 w) =
      InfinitePlace.Completion.extensionEmbedding
        (w.comap (algebraMap (maximalRealSubfield E) E)) y := by
  rw [adeleExtension_fst, infiniteAdeleExtension_apply, fst_ofComp_sub_one_selfU]
  have hlo : (InfinitePlace.mk w.embedding).LiesOver
      (w.comap (algebraMap (maximalRealSubfield E) E)) := by
    rw [InfinitePlace.mk_embedding]; exact ⟨rfl⟩
  have hcomp := (infinitePlace_mk_liesOver_iff w.embedding
    (w.comap (algebraMap (maximalRealSubfield E) E))).mp hlo
  refine congrFun ((AbsoluteValue.Completion.denseRange_coe _).equalizer
    ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
      (AbsoluteValue.Completion.continuous_map _ w.1))
    (InfinitePlace.Completion.isometry_extensionEmbedding _).continuous ?_) y
  funext r
  let v_inf := w.comap (algebraMap (maximalRealSubfield E) E)
  change InfinitePlace.Completion.extensionEmbedding w
      (AbsoluteValue.Completion.map v_inf.1 w.1 (r : v_inf.Completion)) =
    InfinitePlace.Completion.extensionEmbedding v_inf (r : v_inf.Completion)
  rw [AbsoluteValue.Completion.map_coe, WithAbs.map_apply,
    InfinitePlace.Completion.extensionEmbedding_coe,
    InfinitePlace.Completion.extensionEmbedding_coe]
  exact RingHom.congr_fun hcomp (WithAbs.equiv _ r)

omit [IsCMField E] in
private lemma infinitePlaceNonUnitalHomU_smul
    (v_inf : InfinitePlace (maximalRealSubfield E))
    (r : maximalRealSubfield E) (b : v_inf.Completion) :
    infinitePlaceNonUnitalHomU (maximalRealSubfield E) v_inf
        (algebraMap (maximalRealSubfield E) v_inf.Completion r * b) =
      algebraMap (maximalRealSubfield E)
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) r *
        infinitePlaceNonUnitalHomU (maximalRealSubfield E) v_inf b := by
  refine Prod.ext (funext fun q ↦ ?_) ?_
  · change (AdeleRing.ofCompletion _ _ v_inf (_ * b + 1) - 1).1 q =
      (algebraMap (maximalRealSubfield E)
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) r).1 q *
        (AdeleRing.ofCompletion _ _ v_inf (b + 1) - 1).1 q
    by_cases hq : q = v_inf
    · subst hq; rw [fst_ofComp_sub_one_selfU, fst_ofComp_sub_one_selfU]; rfl
    · rw [fst_ofComp_sub_one_of_neU _ hq, fst_ofComp_sub_one_of_neU _ hq, mul_zero]
  · change (AdeleRing.ofCompletion _ _ v_inf _ - 1).2 =
      _ * (AdeleRing.ofCompletion _ _ v_inf _ - 1).2
    rw [snd_ofComp_sub_oneU, snd_ofComp_sub_oneU, mul_zero]

private lemma adelicNormOneRatioHom_glOfCompletion (J : Matrix (Fin 1) (Fin 1) E)
    (w : InfinitePlace E) (g₁ : GL (Fin 1) ℂ)
    (C_τ : GL (Fin 1) ℂ) (hC_τ : C_τ.val * J.map w.embedding * (C_τ.val)ᴴ = 1) :
    let v_inf : InfinitePlace (maximalRealSubfield E) :=
      w.comap (algebraMap (maximalRealSubfield E) E)
    have hw_lo : (InfinitePlace.mk w.embedding).LiesOver v_inf := by
      rw [InfinitePlace.mk_embedding]; exact ⟨rfl⟩
    let ew := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    let ψ_inf := (cmArchimedeanTensorEquiv w.embedding v_inf hw_lo).symm.toRingHom
    have hJ_eq : (J.map w.embedding).map ψ_inf = J.map (Algebra.TensorProduct.includeLeft :
        E →ₐ[maximalRealSubfield E]
          TensorProduct (maximalRealSubfield E) E v_inf.Completion).toRingHom := by
      ext i j; simp [ψ_inf, cmArchimedeanTensorEquiv_symm_apply_embedding]
    adelicNormOneRatioHom J
        (glOfCompletion E 1 w (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g₁)) =
      uOfCompletion E J v_inf
        (cmUnitaryMap E (J.map w.embedding) J ψ_inf
          (cmArchimedeanTensorEquiv_symm_star w.embedding v_inf hw_lo) hJ_eq
          (conjFrameUnitary C_τ hC_τ
            (complexNormOneUnitary (Matrix.GeneralLinearGroup.det g₁)))) := by
  intro v_inf hw_lo ew ψ_inf hJ_eq
  let b₀ : ℂˣ := Matrix.GeneralLinearGroup.det g₁
  let u₀ : ℂˣ := b₀ * (Units.map (starRingEnd ℂ).toMonoidHom b₀)⁻¹
  let uJ := conjFrameUnitary C_τ hC_τ (complexNormOneUnitary b₀)
  refine Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  apply (cmAdeleTensorEquiv E).injective
  have hdet_map : Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g₁) =
      Units.map ew.symm.toMonoidHom b₀ :=
    Units.ext (by
      change Matrix.det _ = ew.symm (Matrix.det g₁.val)
      rw [Matrix.det_fin_one, Matrix.det_fin_one]; rfl)
  let z : IdeleGroup (𝓞 E) E :=
    IdeleGroup.ofCompletion (𝓞 E) E w (Units.map ew.symm.toMonoidHom b₀)
  have hlhs : cmAdeleTensorEquiv E
      ((adelicNormOneRatioHom J
        (glOfCompletion E 1 w (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g₁))).1.val 0 0) =
      (z : AdeleRing (𝓞 E) E) * (ideleComplexConj z⁻¹ : AdeleRing (𝓞 E) E) := by
    rw [cmAdeleTensorEquiv_adelicNormOneRatioHom_entry, det_glOfCompletion_one, hdet_map]
  have huJ_00 : uJ.1.val 0 0 = (u₀ : ℂ) := by
    have hCi : (C_τ⁻¹).val 0 0 * C_τ.val 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun (Units.inv_mul C_τ) 0) 0
    change (C_τ⁻¹ * (complexNormOneUnitary b₀).1 * C_τ).val 0 0 = (u₀ : ℂ)
    simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    change (C_τ⁻¹).val 0 0 * (u₀ : ℂ) * C_τ.val 0 0 = (u₀ : ℂ)
    linear_combination (u₀ : ℂ) * hCi
  let δ : TensorProduct (maximalRealSubfield E) E v_inf.Completion := ψ_inf (u₀ : ℂ) - 1
  let lift_δ : AdeleRing (𝓞 E) E :=
    cmAdeleTensorEquiv E
      (tensorNonUnitalLiftAux (E₀ := E)
        (infinitePlaceNonUnitalHomU (maximalRealSubfield E) v_inf)
        (infinitePlaceNonUnitalHomU_smul v_inf) δ)
  have hrhs : cmAdeleTensorEquiv E
      ((uOfCompletion E J v_inf
        (cmUnitaryMap E (J.map w.embedding) J ψ_inf
          (cmArchimedeanTensorEquiv_symm_star w.embedding v_inf hw_lo) hJ_eq uJ)).1.val 0 0) =
      1 + lift_δ := by
    change cmAdeleTensorEquiv E
      ((1 : Matrix (Fin 1) (Fin 1) _) 0 0 +
        tensorNonUnitalLiftAux (E₀ := E)
          (infinitePlaceNonUnitalHomU (maximalRealSubfield E) v_inf)
          (infinitePlaceNonUnitalHomU_smul v_inf)
          (ψ_inf (uJ.1.val 0 0) - 1)) = 1 + lift_δ
    rw [Matrix.one_apply_eq, map_add, map_one, huJ_00]
  rw [hlhs, hrhs, coe_ideleComplexConj]
  have hlift_snd : lift_δ.2 = 0 := by
    dsimp only [lift_δ]
    exact TensorProduct.inductionOn δ
      (fun x y ↦ by
        have hy_def : infinitePlaceNonUnitalHomU (maximalRealSubfield E) v_inf y =
            AdeleRing.ofCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
              v_inf (y + 1) - 1 := rfl
        rw [tensorNonUnitalLiftAux_tmul, cmAdeleTensorEquiv_tmul, hy_def]
        change (adeleExtension _ _ (𝓞 E) E _).2 * _ = 0
        rw [adeleExtension_snd, snd_ofComp_sub_oneU, map_zero, zero_mul])
      (fun u v ihu ihv ↦ by
        rw [map_add, map_add]
        change _ + _ = (0 : FiniteAdeleRing (𝓞 E) E); rw [ihu, ihv, add_zero])
  have hlift_fst_ne : ∀ w' : InfinitePlace E, w' ≠ w → lift_δ.1 w' = 0 := fun w' hw' ↦ by
    have hcomap_ne : w'.comap (algebraMap (maximalRealSubfield E) E) ≠ v_inf := fun heq ↦
      hw' ((IsCMField.equivInfinitePlace E).injective heq)
    dsimp only [lift_δ]
    exact TensorProduct.inductionOn δ
      (fun x y ↦ by
        have hy_def : infinitePlaceNonUnitalHomU (maximalRealSubfield E) v_inf y =
            AdeleRing.ofCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
              v_inf (y + 1) - 1 := rfl
        rw [tensorNonUnitalLiftAux_tmul, cmAdeleTensorEquiv_tmul, hy_def]
        change ((adeleExtension _ _ (𝓞 E) E _).1 w') * _ = 0
        rw [adeleExtension_fst, infiniteAdeleExtension_apply,
          fst_ofComp_sub_one_of_neU (maximalRealSubfield E) hcomap_ne, map_zero, zero_mul])
      (fun u v ihu ihv ↦ by
        rw [map_add, map_add]
        change _ + _ = (0 : w'.Completion); rw [ihu, ihv, add_zero])
  have hlift_fst_w : ew (lift_δ.1 w) = (u₀ : ℂ) - 1 := by
    have h_tmul : ∀ t : TensorProduct (maximalRealSubfield E) E v_inf.Completion,
        ew ((cmAdeleTensorEquiv E
          (tensorNonUnitalLiftAux (E₀ := E)
            (infinitePlaceNonUnitalHomU (maximalRealSubfield E) v_inf)
            (infinitePlaceNonUnitalHomU_smul v_inf) t)).1 w) =
          cmArchimedeanTensorEquiv w.embedding v_inf hw_lo t := fun t ↦
      TensorProduct.inductionOn t
        (fun x y ↦ by
          have hy_def : infinitePlaceNonUnitalHomU (maximalRealSubfield E) v_inf y =
              AdeleRing.ofCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
                v_inf (y + 1) - 1 := rfl
          rw [tensorNonUnitalLiftAux_tmul, cmAdeleTensorEquiv_tmul, hy_def]
          change ew (((adeleExtension _ _ (𝓞 E) E
            (AdeleRing.ofCompletion _ _ v_inf (y + 1) - 1)).1 w) *
            (algebraMap E (AdeleRing (𝓞 E) E) x).1 w) = _
          rw [map_mul, InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply,
            InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply,
            extensionEmbedding_adeleExtension_ofCompletion_sub_one_fst w y,
            AdeleRing.algebraMap_fst_apply, InfinitePlace.Completion.extensionEmbedding_coe,
            ← WithAbs.equiv_symm_apply, RingEquiv.apply_symm_apply,
            cmArchimedeanTensorEquiv_tmul, mul_comm])
        (fun u v ihu ihv ↦ by
          rw [map_add, map_add]; change ew (_ + _) = _; rw [map_add, ihu, ihv, map_add])
    have hu_symm : cmArchimedeanTensorEquiv w.embedding v_inf hw_lo (ψ_inf (u₀ : ℂ)) =
        (u₀ : ℂ) :=
      (cmArchimedeanTensorEquiv w.embedding v_inf hw_lo).apply_symm_apply (u₀ : ℂ)
    dsimp only [lift_δ, δ]
    rw [h_tmul, map_sub, map_one, hu_symm]
  have hz_inv : z⁻¹ = IdeleGroup.ofCompletion (𝓞 E) E w (Units.map ew.symm.toMonoidHom b₀⁻¹) := by
    rw [← map_inv, ← map_inv]
  have hwc_self : ∀ q : InfinitePlace E,
      q.comap (IsCMField.complexConj E).toRingEquiv.toRingHom = q :=
    fun q ↦ by ext x; exact IsCMField.infinitePlace_complexConj E q x
  refine Prod.ext (funext fun w' ↦ ?_) ?_
  · rw [AdeleRing.fst_mul, adeleGaloisAction_fst, infiniteAdeleGaloisAction_apply]
    by_cases hw' : w' = w
    · subst hw'
      apply ew.injective
      change ew ((z : AdeleRing (𝓞 E) E).1 w' *
        (infiniteAdeleEquiv E E (IsCMField.complexConj E).toRingEquiv
          ((z⁻¹ : IdeleGroup (𝓞 E) E) : AdeleRing (𝓞 E) E).1) w') = ew (1 + lift_δ.1 w')
      have hz_w : (z : AdeleRing (𝓞 E) E).1 w' = ew.symm (b₀ : ℂ) :=
        fst_ofComp_apply_sameU E w' (ew.symm (b₀ : ℂ))
      have hzin_w : ((z⁻¹ : IdeleGroup (𝓞 E) E) : AdeleRing (𝓞 E) E).1 =
          (AdeleRing.ofCompletion (𝓞 E) E w' (ew.symm (b₀⁻¹ : ℂˣ))).1 := by rw [hz_inv]; rfl
      rw [map_mul, hz_w, ew.apply_symm_apply, hzin_w,
        infiniteAdeleEquiv_complexConj_ofCompletion_eq (hwc_self w') (ew.symm (b₀⁻¹ : ℂˣ)),
        ew.apply_symm_apply, map_add, map_one, hlift_fst_w]
      have hinv_s : star ((b₀⁻¹ : ℂˣ) : ℂ) =
          (((Units.map (starRingEnd ℂ).toMonoidHom b₀)⁻¹ : ℂˣ) : ℂ) := by
        rw [← map_inv]; rfl
      rw [hinv_s]; change (b₀ : ℂ) * _ = 1 + ((b₀ : ℂ) * _ - 1); ring
    · change (z : AdeleRing (𝓞 E) E).1 w' *
        (infiniteAdeleEquiv E E (IsCMField.complexConj E).toRingEquiv
          ((z⁻¹ : IdeleGroup (𝓞 E) E) : AdeleRing (𝓞 E) E).1) w' = 1 + lift_δ.1 w'
      have hz_ne : (z : AdeleRing (𝓞 E) E).1 w' = 1 :=
        fst_ofComp_apply_of_neU E hw' (ew.symm (b₀ : ℂ))
      have hzin_1 : ((z⁻¹ : IdeleGroup (𝓞 E) E) : AdeleRing (𝓞 E) E).1 =
          (AdeleRing.ofCompletion (𝓞 E) E w (ew.symm (b₀⁻¹ : ℂˣ))).1 := by rw [hz_inv]; rfl
      have hne_c : w'.comap (IsCMField.complexConj E).toRingEquiv.toRingHom ≠ w := by
        rw [hwc_self]; exact hw'
      have hzin_ne : (infiniteAdeleEquiv E E (IsCMField.complexConj E).toRingEquiv
          ((z⁻¹ : IdeleGroup (𝓞 E) E) : AdeleRing (𝓞 E) E).1) w' = 1 := by
        rw [hzin_1]
        exact infiniteAdeleEquiv_ofCompletion_ne (IsCMField.complexConj E).toRingEquiv hne_c
          (ew.symm (b₀⁻¹ : ℂˣ))
      rw [hz_ne, hzin_ne, mul_one, hlift_fst_ne w' hw', add_zero]
  · change (z : AdeleRing (𝓞 E) E).2 *
      (adeleGaloisAction (maximalRealSubfield E) E (IsCMField.complexConj E)
        (z⁻¹ : IdeleGroup (𝓞 E) E)).2 =
      1 + lift_δ.2
    have hz2 : (z : AdeleRing (𝓞 E) E).2 = 1 := rfl
    have hzi2 : ((z⁻¹ : IdeleGroup (𝓞 E) E) : AdeleRing (𝓞 E) E).2 = 1 := by rw [hz_inv]; rfl
    rw [adeleGaloisAction_snd, hz2, hzi2, map_one, mul_one, hlift_snd, add_zero]

end ArchimedeanCompatibility

section SplitPlaceCompatibility

private def ringEquivUnder {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (u : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 K) :=
  let _ : Algebra K L := e.toRingHom.toAlgebra
  u.under (𝓞 K)

private def ringEquivAdicCompletionHom {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L)
    {w : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}
    (hu : ringEquivUnder e u = w) :
    w.adicCompletion K →+* u.adicCompletion L :=
  let _ : Algebra K L := e.toRingHom.toAlgebra
  have _ : u.asIdeal.LiesOver w.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu.symm⟩
  HeightOneSpectrum.adicCompletionExtension K L w u

private lemma continuous_ringEquivAdicCompletionHom {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L)
    {w : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}
    (hu : ringEquivUnder e u = w) :
    Continuous (ringEquivAdicCompletionHom e hu) := by
  let := e.toRingHom.toAlgebra
  have : u.asIdeal.LiesOver w.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu.symm⟩
  exact HeightOneSpectrum.continuous_adicCompletionExtension K L w u

private lemma ringEquivAdicCompletionHom_coe {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L)
    {w : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}
    (hu : ringEquivUnder e u = w) (x : K) :
    ringEquivAdicCompletionHom e hu (algebraMap K (w.adicCompletion K) x) =
      algebraMap L (u.adicCompletion L) (e x) := by
  let := e.toRingHom.toAlgebra
  have : u.asIdeal.LiesOver w.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu.symm⟩
  exact HeightOneSpectrum.adicCompletionExtension_coe K L w u x

private lemma exists_valued_pow_ringEquivAdicCompletionHom {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L)
    {w : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}
    (hu : ringEquivUnder e u = w) :
    ∃ n : ℕ, ∀ z : w.adicCompletion K,
      Valued.v (ringEquivAdicCompletionHom e hu z) = Valued.v z ^ n := by
  let := e.toRingHom.toAlgebra
  have : u.asIdeal.LiesOver w.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu.symm⟩
  exact ⟨w.asIdeal.ramificationIdx' u.asIdeal, fun z ↦
    HeightOneSpectrum.valued_adicCompletionExtension K L w u z⟩

private lemma finiteAdeleEquiv_ofAdicCompletion_same {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L)
    {w : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}
    (hu : ringEquivUnder e u = w) (y : w.adicCompletion K) :
    (finiteAdeleEquiv K L e (AdeleRing.ofAdicCompletion (𝓞 K) K w y).2) u =
      (AdeleRing.ofAdicCompletion (𝓞 L) L u (ringEquivAdicCompletionHom e hu y)).2 u := by
  let := e.toRingHom.toAlgebra
  have hu' : u.under (𝓞 K) = w := hu
  subst hu'
  rw [finiteAdeleEquiv_apply K L e, snd_ofAdic_apply_sameU, snd_ofAdic_apply_sameU]
  rfl

private lemma finiteAdeleEquiv_ofAdicCompletion_ne {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L)
    {w : HeightOneSpectrum (𝓞 K)} {u q : HeightOneSpectrum (𝓞 L)}
    (hu : ringEquivUnder e u = w) (hqu : q ≠ u) (hqw : ringEquivUnder e q ≠ w)
    (y : w.adicCompletion K) :
    (finiteAdeleEquiv K L e (AdeleRing.ofAdicCompletion (𝓞 K) K w y).2) q =
      (AdeleRing.ofAdicCompletion (𝓞 L) L u (ringEquivAdicCompletionHom e hu y)).2 q := by
  let := e.toRingHom.toAlgebra
  have hqw' : q.under (𝓞 K) ≠ w := hqw
  rw [finiteAdeleEquiv_apply K L e, snd_ofAdic_apply_of_neU K hqw', map_one,
    snd_ofAdic_apply_of_neU L hqu]

private lemma ringEquivUnder_complexConj (u : HeightOneSpectrum (𝓞 E)) :
    ringEquivUnder (IsCMField.complexConj E).toRingEquiv u = conjPrime E u := by
  unfold ringEquivUnder
  apply HeightOneSpectrum.ext
  rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def]
  ext x
  rw [Ideal.mem_comap, mem_asIdeal_conjPrime_iff]
  exact Iff.of_eq (congrArg (· ∈ u.asIdeal) (Subtype.ext rfl))

private def conjAdicCompletionHom {w u : HeightOneSpectrum (𝓞 E)} (hu : conjPrime E u = w) :
    w.adicCompletion E →+* u.adicCompletion E :=
  ringEquivAdicCompletionHom (IsCMField.complexConj E).toRingEquiv
    ((ringEquivUnder_complexConj u).trans hu)

private lemma continuous_conjAdicCompletionHom {w u : HeightOneSpectrum (𝓞 E)}
    (hu : conjPrime E u = w) : Continuous (conjAdicCompletionHom hu) :=
  continuous_ringEquivAdicCompletionHom (IsCMField.complexConj E).toRingEquiv
    ((ringEquivUnder_complexConj u).trans hu)

private lemma conjAdicCompletionHom_coe {w u : HeightOneSpectrum (𝓞 E)}
    (hu : conjPrime E u = w) (x : E) :
    conjAdicCompletionHom hu (algebraMap E (w.adicCompletion E) x) =
      algebraMap E (u.adicCompletion E) (IsCMField.complexConj E x) :=
  ringEquivAdicCompletionHom_coe (IsCMField.complexConj E).toRingEquiv
    ((ringEquivUnder_complexConj u).trans hu) x

private lemma conjAdicCompletionHom_comp_self {w u : HeightOneSpectrum (𝓞 E)}
    (hu : conjPrime E u = w) (hw : conjPrime E w = u) :
    (conjAdicCompletionHom hw).comp (conjAdicCompletionHom hu) =
      RingHom.id (w.adicCompletion E) :=
  DFunLike.coe_injective <| (w.denseRange_algebraMap E).equalizer
    ((continuous_conjAdicCompletionHom hw).comp (continuous_conjAdicCompletionHom hu))
    continuous_id <| funext fun x ↦ by
      simp only [Function.comp_apply, RingHom.coe_comp, RingHom.id_apply,
        conjAdicCompletionHom_coe, IsCMField.complexConj_apply_apply]

private lemma valued_conjAdicCompletionHom {w u : HeightOneSpectrum (𝓞 E)}
    (hu : conjPrime E u = w) (y : w.adicCompletion E) :
    Valued.v (conjAdicCompletionHom hu y) = Valued.v y := by
  have hw : conjPrime E w = u := by rw [← hu, conjPrime_conjPrime]
  obtain ⟨e₁, he₁⟩ := exists_valued_pow_ringEquivAdicCompletionHom
    (IsCMField.complexConj E).toRingEquiv ((ringEquivUnder_complexConj u).trans hu)
  obtain ⟨e₂, he₂⟩ := exists_valued_pow_ringEquivAdicCompletionHom
    (IsCMField.complexConj E).toRingEquiv ((ringEquivUnder_complexConj w).trans hw)
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (w.adicCompletion E)
  have hϖ_v : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1) :=
    w.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  have hpow := congrArg Valued.v
    (RingHom.congr_fun (conjAdicCompletionHom_comp_self hu hw) (ϖ : w.adicCompletion E))
  change Valued.v (ringEquivAdicCompletionHom _ _ (ringEquivAdicCompletionHom _ _ _)) =
    Valued.v (ϖ : w.adicCompletion E) at hpow
  rw [he₂, he₁, ← pow_mul, hϖ_v, ← WithZero.exp_nsmul, nsmul_eq_mul] at hpow
  have heq_int : (e₁ * e₂ : ℤ) * (-1) = -1 := WithZero.exp_inj.mp hpow
  have he1 : e₁ = 1 := Nat.eq_one_of_mul_eq_one_right (by omega : (e₁ * e₂ : ℕ) = 1)
  change Valued.v (ringEquivAdicCompletionHom _ _ y) = Valued.v y
  rw [he₁ y, he1, pow_one]

private lemma conjAdicCompletionHom_comp_extension
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w u : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (hu : conjPrime E u = w) :
    have _ : w.asIdeal.LiesOver v.asIdeal := hw;
    have _ : u.asIdeal.LiesOver v.asIdeal := by
      have hwu : conjPrime E w = u := by rw [← hu, conjPrime_conjPrime]
      rw [← hwu]; exact liesOver_conjPrime hw;
    (conjAdicCompletionHom hu).comp
        (HeightOneSpectrum.adicCompletionExtension (maximalRealSubfield E) E v w) =
      HeightOneSpectrum.adicCompletionExtension (maximalRealSubfield E) E v u := by
  let F := maximalRealSubfield E
  have : w.asIdeal.LiesOver v.asIdeal := hw
  have : u.asIdeal.LiesOver v.asIdeal := by
    have hwu : conjPrime E w = u := by rw [← hu, conjPrime_conjPrime]
    rw [← hwu]; exact liesOver_conjPrime hw
  refine HeightOneSpectrum.eq_adicCompletionExtension_of_continuous F E v u
    ((continuous_conjAdicCompletionHom hu).comp
      (HeightOneSpectrum.continuous_adicCompletionExtension F E v w)) fun r ↦ ?_
  rw [RingHom.comp_apply, HeightOneSpectrum.adicCompletionExtension_coe]
  change conjAdicCompletionHom hu (algebraMap E (w.adicCompletion E) (algebraMap F E r)) = _
  rw [conjAdicCompletionHom_coe, AlgEquiv.commutes (IsCMField.complexConj E) r]; rfl

private lemma ideleComplexConj_ofAdicCompletion {w u : HeightOneSpectrum (𝓞 E)}
    (hu : conjPrime E u = w) (y : (w.adicCompletion E)ˣ) :
    ideleComplexConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w y) =
      IdeleGroup.ofAdicCompletion (𝓞 E) E u
        (Units.map (conjAdicCompletionHom hu).toMonoidHom y) := by
  apply Units.ext
  rw [coe_ideleComplexConj]
  refine Prod.ext ?_ (FiniteAdeleRing.ext E fun q ↦ ?_)
  · rw [adeleGaloisAction_fst]
    exact map_one (infiniteAdeleGaloisAction (maximalRealSubfield E) E (IsCMField.complexConj E))
  · rw [adeleGaloisAction_snd, finiteAdeleGaloisAction_apply]
    change (finiteAdeleEquiv E E (IsCMField.complexConj E).toRingEquiv
        (AdeleRing.ofAdicCompletion (𝓞 E) E w (y : w.adicCompletion E)).2) q =
      (AdeleRing.ofAdicCompletion (𝓞 E) E u
        (conjAdicCompletionHom hu (y : w.adicCompletion E))).2 q
    by_cases hqu : q = u
    · subst hqu
      exact finiteAdeleEquiv_ofAdicCompletion_same (IsCMField.complexConj E).toRingEquiv
        ((ringEquivUnder_complexConj q).trans hu) (y : w.adicCompletion E)
    · have hqw : ringEquivUnder (IsCMField.complexConj E).toRingEquiv q ≠ w := by
        rw [ringEquivUnder_complexConj]
        intro h
        apply hqu
        rw [← conjPrime_conjPrime E q, h, ← hu, conjPrime_conjPrime]
      exact finiteAdeleEquiv_ofAdicCompletion_ne (IsCMField.complexConj E).toRingEquiv
        ((ringEquivUnder_complexConj u).trans hu) hqu hqw (y : w.adicCompletion E)

omit [IsCMField E] in
private lemma adeleExtension_ofAdicCompletion_sub_one_snd
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {u : HeightOneSpectrum (𝓞 E)} (hu : u.asIdeal.LiesOver v.asIdeal)
    (y : v.adicCompletion (maximalRealSubfield E)) :
    have _ : u.asIdeal.LiesOver v.asIdeal := hu;
    (adeleExtension (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) (𝓞 E) E
      (AdeleRing.ofAdicCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
        v (y + 1) - 1)).2 u =
      HeightOneSpectrum.adicCompletionExtension (maximalRealSubfield E) E v u y := by
  have hv_eq : u.under (𝓞 (maximalRealSubfield E)) = v :=
    HeightOneSpectrum.under_eq_iff_liesOver.mpr hu
  subst hv_eq
  rw [adeleExtension_snd, finiteAdeleExtension_apply, snd_ofAdic_sub_one_selfU]

omit [IsCMField E] in
private lemma finitePlaceNonUnitalHomU_smul
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (r : maximalRealSubfield E) (b : v.adicCompletion (maximalRealSubfield E)) :
    finitePlaceNonUnitalHomU (maximalRealSubfield E) v
        (algebraMap (maximalRealSubfield E) (v.adicCompletion (maximalRealSubfield E)) r * b) =
      algebraMap (maximalRealSubfield E)
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) r *
        finitePlaceNonUnitalHomU (maximalRealSubfield E) v b := by
  refine Prod.ext ?_ (FiniteAdeleRing.ext (maximalRealSubfield E) fun q ↦ ?_)
  · change (AdeleRing.ofAdicCompletion _ _ v _ - 1).1 =
      _ * (AdeleRing.ofAdicCompletion _ _ v _ - 1).1
    rw [fst_ofAdic_sub_oneU, fst_ofAdic_sub_oneU, mul_zero]
  · change (AdeleRing.ofAdicCompletion _ _ v (_ * b + 1) - 1).2 q =
      (algebraMap (maximalRealSubfield E)
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) r).2 q *
        (AdeleRing.ofAdicCompletion _ _ v (b + 1) - 1).2 q
    by_cases hq : q = v
    · subst hq
      rw [snd_ofAdic_sub_one_selfU, snd_ofAdic_sub_one_selfU, AdeleRing.algebraMap_snd_apply]
      rfl
    · rw [snd_ofAdic_sub_one_of_neU _ hq, snd_ofAdic_sub_one_of_neU _ hq, mul_zero]

private lemma cmAdeleTensorEquiv_finiteLift_snd_same
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (hsplit : w ≠ conjPrime E w)
    (t : TensorProduct (maximalRealSubfield E) E (v.adicCompletion (maximalRealSubfield E))) :
    (cmAdeleTensorEquiv E
      (tensorNonUnitalLiftAux (E₀ := E)
        (finitePlaceNonUnitalHomU (maximalRealSubfield E) v)
        (finitePlaceNonUnitalHomU_smul v) t)).2 w =
      ((cmSplitPlaceTensorEquiv hw hsplit).symm t).fst :=
  TensorProduct.inductionOn t
    (fun x y ↦ by
      have hy_def : finitePlaceNonUnitalHomU (maximalRealSubfield E) v y =
          AdeleRing.ofAdicCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
            v (y + 1) - 1 := rfl
      rw [tensorNonUnitalLiftAux_tmul, cmAdeleTensorEquiv_tmul, hy_def,
        cmSplitPlaceTensorEquiv_symm_tmul]
      change ((adeleExtension _ _ (𝓞 E) E
        (AdeleRing.ofAdicCompletion _ _ v (y + 1) - 1)).2 w) *
        (algebraMap E (AdeleRing (𝓞 E) E) x).2 w = _
      rw [adeleExtension_ofAdicCompletion_sub_one_snd hw y, AdeleRing.algebraMap_snd_apply]
      exact mul_comm _ _)
    (fun a b iha ihb ↦ by
      rw [map_add, map_add, ← UnitarySimilitude.SwapProd.fstRingHom_apply, map_add, map_add,
        UnitarySimilitude.SwapProd.fstRingHom_apply,
        UnitarySimilitude.SwapProd.fstRingHom_apply]
      exact congrArg₂ (· + ·) iha ihb)

private lemma cmAdeleTensorEquiv_finiteLift_snd_conj
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (hsplit : w ≠ conjPrime E w)
    (t : TensorProduct (maximalRealSubfield E) E (v.adicCompletion (maximalRealSubfield E))) :
    (cmAdeleTensorEquiv E
      (tensorNonUnitalLiftAux (E₀ := E)
        (finitePlaceNonUnitalHomU (maximalRealSubfield E) v)
        (finitePlaceNonUnitalHomU_smul v) t)).2 (conjPrime E w) =
      conjAdicCompletionHom (conjPrime_conjPrime E w)
        (((cmSplitPlaceTensorEquiv hw hsplit).symm t).snd) := by
  have hw_c : (conjPrime E w).asIdeal.LiesOver v.asIdeal := liesOver_conjPrime hw
  exact TensorProduct.inductionOn t
    (fun x y ↦ by
      have hy_def : finitePlaceNonUnitalHomU (maximalRealSubfield E) v y =
          AdeleRing.ofAdicCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
            v (y + 1) - 1 := rfl
      rw [tensorNonUnitalLiftAux_tmul, cmAdeleTensorEquiv_tmul, hy_def,
        cmSplitPlaceTensorEquiv_symm_tmul]
      change ((adeleExtension _ _ (𝓞 E) E
        (AdeleRing.ofAdicCompletion _ _ v (y + 1) - 1)).2 (conjPrime E w)) *
        (algebraMap E (AdeleRing (𝓞 E) E) x).2 (conjPrime E w) = _
      rw [adeleExtension_ofAdicCompletion_sub_one_snd hw_c y, AdeleRing.algebraMap_snd_apply]
      change _ = conjAdicCompletionHom (conjPrime_conjPrime E w)
        (algebraMap E (w.adicCompletion E) (IsCMField.complexConj E x) *
          HeightOneSpectrum.adicCompletionExtension (maximalRealSubfield E) E v w y)
      rw [map_mul, conjAdicCompletionHom_coe, IsCMField.complexConj_apply_apply,
        ← RingHom.comp_apply, conjAdicCompletionHom_comp_extension hw]
      exact mul_comm _ _)
    (fun a b iha ihb ↦ by
      rw [map_add, map_add, ← UnitarySimilitude.SwapProd.sndRingHom_apply, map_add, map_add,
        map_add, UnitarySimilitude.SwapProd.sndRingHom_apply,
        UnitarySimilitude.SwapProd.sndRingHom_apply]
      exact congrArg₂ (· + ·) iha ihb)

private lemma adelicNormOneRatioHom_glOfAdicCompletion_split
    {J : Matrix (Fin 1) (Fin 1) E} (hJH : Jᴴ = J) (hJdet : IsUnit J.det)
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (hsplit : w ≠ conjPrime E w) (g₁ : GL (Fin 1) (w.adicCompletion E)) :
    let J_w : GL (Fin 1) (w.adicCompletion E) := localHermitianGL hJdet w
    let ψ_split := (cmSplitPlaceTensorEquiv hw hsplit).toRingHom
    let locHom : GL (Fin 1) (w.adicCompletion E) →*
        cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
      (uOfAdicCompletion E J v).comp
        ((cmUnitaryMap E (UnitarySimilitude.SwapProd.pairMatrix J_w.val J_w.valᵀ) J
          ψ_split (cmSplitPlaceTensorEquiv_star hw hsplit)
          (map_cmSplitPlaceTensorEquiv_pair hJH hJdet hw hsplit)).comp
          (uHermSwapProdMulEquiv J_w).symm.toMonoidHom)
    adelicNormOneRatioHom J (glOfAdicCompletion E 1 w g₁) = locHom g₁ := by
  intro J_w ψ_split locHom
  refine Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  apply (cmAdeleTensorEquiv E).injective
  let z₁ : (w.adicCompletion E)ˣ := Matrix.GeneralLinearGroup.det g₁
  let z : IdeleGroup (𝓞 E) E := IdeleGroup.ofAdicCompletion (𝓞 E) E w z₁
  have hlhs : cmAdeleTensorEquiv E
      ((adelicNormOneRatioHom J (glOfAdicCompletion E 1 w g₁)).1.val 0 0) =
      (z : AdeleRing (𝓞 E) E) * (ideleComplexConj z⁻¹ : AdeleRing (𝓞 E) E) := by
    rw [cmAdeleTensorEquiv_adelicNormOneRatioHom_entry, det_glOfAdicCompletion_one]
  let p : UnitarySimilitude.SwapProd (w.adicCompletion E) :=
    ⟨((z₁ : w.adicCompletion E), ((z₁⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E))⟩
  have hpair_00 : ((uHermSwapProdMulEquiv J_w).symm g₁).1.val 0 0 = p := by
    have hJJ : J_w.val 0 0 * (J_w⁻¹ : GL (Fin 1) (w.adicCompletion E)).val 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun (Units.mul_inv J_w) 0) 0
    change (UnitarySimilitude.SwapProd.pairGL g₁ (hermCompanionGL J_w g₁)).val 0 0 = p
    rw [UnitarySimilitude.SwapProd.coe_pairGL]
    refine UnitarySimilitude.SwapProd.ext ?_ ?_
    · rw [UnitarySimilitude.SwapProd.fst_pairMatrix]
      exact (Matrix.det_fin_one g₁.val).symm
    · rw [UnitarySimilitude.SwapProd.snd_pairMatrix]
      change (J_w.valᵀ * (g₁⁻¹ : GL (Fin 1) _).valᵀ * (J_w⁻¹ : GL (Fin 1) _).valᵀ) 0 0 =
        ((z₁⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E)
      rw [show ((z₁⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E) =
        (g₁⁻¹ : GL (Fin 1) _).val 0 0 from Matrix.det_fin_one _]
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.transpose_apply]
      linear_combination (g₁⁻¹ : GL (Fin 1) (w.adicCompletion E)).val 0 0 * hJJ
  let δ : TensorProduct (maximalRealSubfield E) E (v.adicCompletion (maximalRealSubfield E)) :=
    ψ_split p - 1
  let lift_δ : AdeleRing (𝓞 E) E :=
    cmAdeleTensorEquiv E
      (tensorNonUnitalLiftAux (E₀ := E)
        (finitePlaceNonUnitalHomU (maximalRealSubfield E) v)
        (finitePlaceNonUnitalHomU_smul v) δ)
  have hrhs : cmAdeleTensorEquiv E ((locHom g₁).1.val 0 0) = 1 + lift_δ := by
    change cmAdeleTensorEquiv E
      ((1 : Matrix (Fin 1) (Fin 1) _) 0 0 +
        tensorNonUnitalLiftAux (E₀ := E)
          (finitePlaceNonUnitalHomU (maximalRealSubfield E) v)
          (finitePlaceNonUnitalHomU_smul v)
          (ψ_split (((uHermSwapProdMulEquiv J_w).symm g₁).1.val 0 0) - 1)) = 1 + lift_δ
    rw [Matrix.one_apply_eq, map_add, map_one, hpair_00]
  rw [hlhs, hrhs]
  have hlift_fst : lift_δ.1 = 0 := by
    dsimp only [lift_δ]
    exact TensorProduct.inductionOn δ
      (fun x y ↦ by
        have hy_def : finitePlaceNonUnitalHomU (maximalRealSubfield E) v y =
            AdeleRing.ofAdicCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
              v (y + 1) - 1 := rfl
        rw [tensorNonUnitalLiftAux_tmul, cmAdeleTensorEquiv_tmul, hy_def]
        change (adeleExtension _ _ (𝓞 E) E _).1 * _ = 0
        rw [adeleExtension_fst, fst_ofAdic_sub_oneU, map_zero, zero_mul])
      (fun u₁ u₂ ih₁ ih₂ ↦ by
        rw [map_add, map_add]
        change _ + _ = (0 : InfiniteAdeleRing E); rw [ih₁, ih₂, add_zero])
  have hz_inv : z⁻¹ = IdeleGroup.ofAdicCompletion (𝓞 E) E w z₁⁻¹ := (map_inv _ _).symm
  have hconj_z := ideleComplexConj_ofAdicCompletion (conjPrime_conjPrime E w) z₁⁻¹
  refine Prod.ext ?_ (FiniteAdeleRing.ext E fun u ↦ ?_)
  · change (z : AdeleRing (𝓞 E) E).1 * (ideleComplexConj z⁻¹ : AdeleRing (𝓞 E) E).1 =
      1 + lift_δ.1
    have hz1 : (z : AdeleRing (𝓞 E) E).1 = 1 := rfl
    have hzi1 : (ideleComplexConj z⁻¹ : AdeleRing (𝓞 E) E).1 = 1 := by rw [hz_inv, hconj_z]; rfl
    rw [hz1, hzi1, mul_one, hlift_fst, add_zero]
  · change (z : AdeleRing (𝓞 E) E).2 u * (ideleComplexConj z⁻¹ : AdeleRing (𝓞 E) E).2 u =
      1 + lift_δ.2 u
    by_cases hu_lo : u.asIdeal.LiesOver v.asIdeal
    · rcases (split_primes_above_info hw hsplit).2 u hu_lo with rfl | rfl
      · have h1 : (z : AdeleRing (𝓞 E) E).2 u = (z₁ : u.adicCompletion E) :=
          snd_ofAdic_apply_sameU E u (z₁ : u.adicCompletion E)
        have h2 : (ideleComplexConj z⁻¹ : AdeleRing (𝓞 E) E).2 u = 1 := by
          rw [hz_inv, hconj_z]; exact snd_ofAdic_apply_of_neU E hsplit _
        have hp_eq : (cmSplitPlaceTensorEquiv hw hsplit).symm (ψ_split p) = p :=
          (cmSplitPlaceTensorEquiv hw hsplit).symm_apply_apply p
        dsimp only [lift_δ, δ]
        rw [h1, h2, mul_one, cmAdeleTensorEquiv_finiteLift_snd_same hw hsplit,
          map_sub, map_one, hp_eq, ← UnitarySimilitude.SwapProd.fstRingHom_apply, map_sub, map_one,
          UnitarySimilitude.SwapProd.fstRingHom_apply]
        change (z₁ : u.adicCompletion E) = 1 + ((z₁ : u.adicCompletion E) - 1); ring
      · have h1 : (z : AdeleRing (𝓞 E) E).2 (conjPrime E w) = 1 :=
          snd_ofAdic_apply_of_neU E hsplit.symm _
        have h2 : (ideleComplexConj z⁻¹ : AdeleRing (𝓞 E) E).2 (conjPrime E w) =
            conjAdicCompletionHom (conjPrime_conjPrime E w)
              ((z₁⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E) := by
          rw [hz_inv, hconj_z]; exact snd_ofAdic_apply_sameU E (conjPrime E w) _
        have hp_eq : (cmSplitPlaceTensorEquiv hw hsplit).symm (ψ_split p) = p :=
          (cmSplitPlaceTensorEquiv hw hsplit).symm_apply_apply p
        dsimp only [lift_δ, δ]
        rw [h1, one_mul, h2, cmAdeleTensorEquiv_finiteLift_snd_conj hw hsplit,
          map_sub, map_one, hp_eq, ← UnitarySimilitude.SwapProd.sndRingHom_apply, map_sub, map_one,
          map_sub, map_one, UnitarySimilitude.SwapProd.sndRingHom_apply]
        exact (add_sub_cancel 1 _).symm
    · have hunder_ne : u.under (𝓞 (maximalRealSubfield E)) ≠ v :=
        fun h ↦ hu_lo (HeightOneSpectrum.under_eq_iff_liesOver.mp h)
      have huw : u ≠ w := fun h ↦ hu_lo (h ▸ hw)
      have hucw : u ≠ conjPrime E w := fun h ↦ hu_lo (h ▸ liesOver_conjPrime hw)
      have hlift_u : lift_δ.2 u = 0 := by
        dsimp only [lift_δ]
        exact TensorProduct.inductionOn δ
          (fun x y ↦ by
            have hy_def : finitePlaceNonUnitalHomU (maximalRealSubfield E) v y =
                AdeleRing.ofAdicCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
                  v (y + 1) - 1 := rfl
            rw [tensorNonUnitalLiftAux_tmul, cmAdeleTensorEquiv_tmul, hy_def]
            change ((adeleExtension _ _ (𝓞 E) E _).2 u) * _ = 0
            rw [adeleExtension_snd, finiteAdeleExtension_apply,
              snd_ofAdic_sub_one_of_neU (maximalRealSubfield E) hunder_ne, map_zero, zero_mul])
          (fun a b iha ihb ↦ by
            rw [map_add, map_add]
            exact (congrArg₂ (· + ·) iha ihb).trans (add_zero 0))
      have h1 : (z : AdeleRing (𝓞 E) E).2 u = 1 := snd_ofAdic_apply_of_neU E huw _
      have h2 : (ideleComplexConj z⁻¹ : AdeleRing (𝓞 E) E).2 u = 1 := by
        rw [hz_inv, hconj_z]; exact snd_ofAdic_apply_of_neU E hucw _
      rw [h1, h2, mul_one, hlift_u, add_zero]

omit [IsCMField E] in
private lemma mem_unitFiltration_zero_of_valued_eq_one {w : HeightOneSpectrum (𝓞 E)}
    {u : (w.adicCompletion E)ˣ} (hu : Valued.v (u : w.adicCompletion E) = 1) :
    u ∈ TauCeti.unitFiltration (w.adicCompletion E) 0 := by
  rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
  exact ⟨hu, by simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hu.le (map_one _).le)⟩

end SplitPlaceCompatibility

end LocalGlobalCompatibility

/-! ### 2. Rank-One ($n = 1$) Definite Unitary Base Change to $\mathrm{GL}_1(\mathbb{A}_E)$ -/

section RankOneBaseChange

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **Rank-One ($n = 1$) Definite Unitary Base Change via Adelic Hilbert-90**: pulling back any
unitary topologically irreducible automorphic representation $\pi$ of a rank-one totally definite
unitary group $\mathrm{U}(J)(\mathbb{A}_{E^+})$ of regular $C$-algebraic weight $a$ along
`adelicNormOneRatioHom J` yields a unitary Hecke character $\omega_0 : \mathrm{HeckeCharacter}\,E$
($\omega_0.\mathrm{shift} = 0$) whose representation `AutomorphicForm.heckeGL1Rep ω₀` is unitary
cuspidal automorphic, regular $C$-algebraic of weight $a$, unramified outside a conjugate-symmetric
finite set $S_E$ (disjoint from all split primes outside $S_0$), conjugate-self-dual, and matches
all split-place Satake polynomials outside $S_0$. -/
theorem exists_heckeBaseChange_rank_one
    {J : Matrix (Fin 1) (Fin 1) E} {a : (E →+* ℂ) → Fin 1 → ℤ}
    {S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))}
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {π : ContRepresentation ℂ
      (cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) H₀}
    {α_split : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
      (w : HeightOneSpectrum (𝓞 E)),
      w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin 1 → ℂˣ}
    (hπ : IsDefiniteUnitaryAutomorphicRep J a S₀ π α_split) :
    finrank ℂ H₀ = 1 ∧
    ∃ (ω₀ : HeckeCharacter E) (S_E : Finset (HeightOneSpectrum (𝓞 E)))
      (α_E : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ),
      ω₀.shift = 0 ∧
      (∀ (g : GL (Fin 1) (AdeleRing (𝓞 E) E)) (x : H₀),
        π (adelicNormOneRatioHom J g) x =
          (ω₀ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) • x) ∧
      IsUnitaryCuspidalAutomorphicRep ω₀ (heckeGL1Rep ω₀) ∧
      IsRegularAlgebraicCuspidalOfWeight a (heckeGL1Rep ω₀) ∧
      (∀ w ∉ S_E,
        conjPrime E w ∉ S_E ∧
        HasUnramifiedSatakeParameter (heckeGL1Rep ω₀) w (α_E w) ∧
        unramifiedSatakeInvPoly (fun k ↦ (α_E (conjPrime E w) k : ℂ)) =
          unramifiedSatakeInvPoly (fun k ↦ (((α_E w k)⁻¹ : ℂˣ) : ℂ))) ∧
      ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (w : HeightOneSpectrum (𝓞 E))
        (hw : w.asIdeal.LiesOver v.asIdeal) (hsplit : w ≠ conjPrime E w) (hv : v ∉ S₀),
        w ∉ S_E ∧
        unramifiedSatakeInvPoly (fun k ↦ (α_E w k : ℂ)) =
          unramifiedSatakeInvPoly (fun j ↦ (α_split v w hw hsplit hv j : ℂ)) := by
  let F := maximalRealSubfield E
  let A_pos := AdeleRing (𝓞 F) F
  let : TopologicalSpace (TensorProduct F E A_pos) := cmAdeleTensorTopology E
  obtain ⟨hJ, ha, hunit, hcont, hirr, hauto, harch, hsplit_sat⟩ := hπ
  obtain ⟨W, ι, hdense, hinvW, hinj, heq, hleft_all⟩ := hauto
  obtain ⟨hfr, χ_π, hχ_norm, hχ_act⟩ := exists_unitary_char_of_commGroup π hunit hcont hirr
  have _ : Nontrivial H₀ := hirr.nontrivial
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : H₀)
  -- Step 1: Descend `χ_π ∘ adelicNormOneRatioHom J ∘ scalar` to `HeckeCharacter E`.
  let sc1 : IdeleGroup (𝓞 E) E →* GL (Fin 1) (AdeleRing (𝓞 E) E) :=
    Matrix.GeneralLinearGroup.scalar (Fin 1)
  have hsc1_det : ∀ g : GL (Fin 1) (AdeleRing (𝓞 E) E),
      sc1 (Matrix.GeneralLinearGroup.det g) = g := fun g ↦
    Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j
      change (Matrix.GeneralLinearGroup.det g : AdeleRing (𝓞 E) E) = g.val 0 0
      exact Matrix.det_fin_one g.val
  have hdet_sc1 : ∀ z : IdeleGroup (𝓞 E) E, Matrix.GeneralLinearGroup.det (sc1 z) = z := fun z ↦
    Units.ext (by
      change Matrix.det (sc1 z).val = (z : AdeleRing (𝓞 E) E)
      rw [Matrix.det_fin_one]
      exact Matrix.diagonal_apply_eq (fun _ : Fin 1 ↦ (z : AdeleRing (𝓞 E) E)) 0)
  have hsc1_cont : Continuous sc1 :=
    Units.continuous_iff.mpr
      ⟨continuous_matrix fun i j ↦ by fin_cases i; fin_cases j; exact Units.continuous_val,
        continuous_matrix fun i j ↦ by fin_cases i; fin_cases j; exact Units.continuous_coe_inv⟩
  let ω_idele : IdeleGroup (𝓞 E) E →* ℂˣ :=
    χ_π.toMonoidHom.comp ((adelicNormOneRatioHom J).comp sc1)
  have hω_ker : IdeleGroup.principalSubgroup (𝓞 E) E ≤ ω_idele.ker := by
    rintro _ ⟨e, rfl⟩
    let u_e : Eˣ := e * (Units.map (IsCMField.complexConj E).toRingHom.toMonoidHom e)⁻¹
    have hinv_e : (((Units.map (IsCMField.complexConj E).toRingHom.toMonoidHom e)⁻¹ : Eˣ) : E) =
        IsCMField.complexConj E ((e⁻¹ : Eˣ) : E) := by rw [← map_inv]; rfl
    have hnorm_e : (u_e : E) * IsCMField.complexConj E (u_e : E) = 1 := by
      dsimp only [u_e]
      rw [Units.val_mul, hinv_e, map_mul, IsCMField.complexConj_apply_apply]
      calc (e : E) * IsCMField.complexConj E ((e⁻¹ : Eˣ) : E) *
              (IsCMField.complexConj E (e : E) * ((e⁻¹ : Eˣ) : E))
          = ((e : E) * ((e⁻¹ : Eˣ) : E)) *
              (IsCMField.complexConj E (e : E) * IsCMField.complexConj E ((e⁻¹ : Eˣ) : E)) := by
                ring
        _ = 1 := by rw [Units.mul_inv, ← map_mul, Units.mul_inv, map_one, one_mul]
    let γ_U : UnitarySimilitude.U J :=
      ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) u_e, by
        rw [UnitarySimilitude.mem_U_iff]
        ext i j; fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Matrix.conjTranspose_apply]
        change (u_e : E) * J 0 0 * IsCMField.complexConj E (u_e : E) = J 0 0
        rw [mul_right_comm, hnorm_e, one_mul]⟩
    have heq_rat : adelicNormOneRatioHom J (sc1 (IdeleGroup.unitEmbedding (𝓞 E) E e)) =
        cmRatToAdelicU J γ_U := by
      refine Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      apply (cmAdeleTensorEquiv E).injective
      rw [cmAdeleTensorEquiv_adelicNormOneRatioHom_entry, hdet_sc1]
      have hconj_e : (ideleComplexConj (IdeleGroup.unitEmbedding (𝓞 E) E e)⁻¹ :
          AdeleRing (𝓞 E) E) =
          algebraMap E (AdeleRing (𝓞 E) E) (IsCMField.complexConj E ((e⁻¹ : Eˣ) : E)) := by
        rw [coe_ideleComplexConj, ← map_inv (IdeleGroup.unitEmbedding (𝓞 E) E)]
        exact adeleGaloisAction_algebraMap F E (IsCMField.complexConj E) ((e⁻¹ : Eˣ) : E)
      have hrhs : cmAdeleTensorEquiv E ((cmRatToAdelicU J γ_U).1.val 0 0) =
          algebraMap E (AdeleRing (𝓞 E) E) (u_e : E) := by
        change cmAdeleTensorEquiv E
          ((Algebra.TensorProduct.includeLeft : E →ₐ[F] TensorProduct F E A_pos) (u_e : E)) = _
        exact cmAdeleTensorEquiv_includeLeft E (u_e : E)
      rw [hconj_e, hrhs]
      change algebraMap E (AdeleRing (𝓞 E) E) (e : E) *
          algebraMap E (AdeleRing (𝓞 E) E) (IsCMField.complexConj E ((e⁻¹ : Eˣ) : E)) =
        algebraMap E (AdeleRing (𝓞 E) E) ((e : E) *
          (((Units.map (IsCMField.complexConj E).toRingHom.toMonoidHom e)⁻¹ : Eˣ) : E))
      rw [hinv_e, map_mul]
    have hact1 := apply_cmRatToAdelicU_eq_self π W ι hdense hinvW hinj heq
      (fun w γ' g ↦ (hleft_all w).2 γ' g) γ_U v₀
    rw [hχ_act] at hact1
    exact Units.ext <| by
      change (χ_π (adelicNormOneRatioHom J (sc1 (IdeleGroup.unitEmbedding (𝓞 E) E e))) : ℂ) = 1
      rw [heq_rat]; exact smul_left_injective ℂ hv₀_ne (hact1.trans (one_smul ℂ v₀).symm)
  let ω₀ : HeckeCharacter E :=
    { toMonoidHom := QuotientGroup.lift (IdeleGroup.principalSubgroup (𝓞 E) E) ω_idele hω_ker
      continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
        (χ_π.continuous.comp ((continuous_adelicNormOneRatioHom J).comp hsc1_cont)) }
  have hω₀_mk : ∀ z : IdeleGroup (𝓞 E) E,
      ω₀ (QuotientGroup.mk z) = χ_π (adelicNormOneRatioHom J (sc1 z)) := fun _ ↦ rfl
  have hω₀_shift : ω₀.shift = 0 := (HeckeCharacter.shift_eq_zero_iff ω₀).mpr fun c ↦ by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c; exact hχ_norm (adelicNormOneRatioHom J (sc1 z))
  have hratio_conj : ∀ z : IdeleGroup (𝓞 E) E,
      adelicNormOneRatioHom J (sc1 (ideleComplexConj z)) =
        (adelicNormOneRatioHom J (sc1 z))⁻¹ := fun z ↦ by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, ← map_mul]
    refine Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    apply (cmAdeleTensorEquiv E).injective
    rw [cmAdeleTensorEquiv_adelicNormOneRatioHom_entry, hdet_sc1]
    have h1 : (z * ideleComplexConj z : IdeleGroup (𝓞 E) E) *
        ideleComplexConj (z * ideleComplexConj z)⁻¹ = 1 := by
      rw [map_inv, map_mul, ideleComplexConj_involutive, mul_comm (ideleComplexConj z) z,
        mul_inv_cancel]
    have h1v : ((z * ideleComplexConj z : IdeleGroup (𝓞 E) E) : AdeleRing (𝓞 E) E) *
        (ideleComplexConj (z * ideleComplexConj z)⁻¹ : AdeleRing (𝓞 E) E) = 1 := by
      rw [← Units.val_mul, h1, Units.val_one]
    rw [h1v]
    exact (map_one (cmAdeleTensorEquiv E)).symm
  have hω₀_conj : ∀ z : IdeleGroup (𝓞 E) E,
      ω₀ (QuotientGroup.mk (ideleComplexConj z)) = (ω₀ (QuotientGroup.mk z))⁻¹ := fun z ↦ by
    rw [hω₀_mk, hω₀_mk, hratio_conj, map_inv]
  have hpull : ∀ (g : GL (Fin 1) (AdeleRing (𝓞 E) E)) (x : H₀),
      π (adelicNormOneRatioHom J g) x =
        (ω₀ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) • x := fun g x ↦ by
    rw [hω₀_mk, hsc1_det g]
    exact hχ_act (adelicNormOneRatioHom J g) x
  -- Step 2: Match archimedean Borel weights to prove `IsRegularAlgebraicCuspidalOfWeight a`.
  have hreg : IsRegularAlgebraicCuspidalOfWeight a (heckeGL1Rep ω₀) := by
    refine ⟨ha, fun w ↦ ?_⟩
    let ew := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    let v_inf : InfinitePlace F := w.comap (algebraMap F E)
    have hw_lo : (InfinitePlace.mk w.embedding).LiesOver v_inf := by
      rw [InfinitePlace.mk_embedding]; exact ⟨rfl⟩
    let ψ_inf := (cmArchimedeanTensorEquiv w.embedding v_inf hw_lo).symm.toRingHom
    have hJ_eq : (J.map w.embedding).map ψ_inf = J.map (Algebra.TensorProduct.includeLeft :
        E →ₐ[F] TensorProduct F E v_inf.Completion).toRingHom := by
      ext i j; rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
      exact cmArchimedeanTensorEquiv_symm_apply_embedding w.embedding v_inf hw_lo (J i j)
    obtain ⟨C_τ, hC_τ⟩ := exists_gl_conj_eq_one_of_isTotallyDefiniteHermitianMatrix hJ w.embedding
    obtain ⟨d, ρ_alg, j_alg, v_hw, _, hj_inj, hvhw_ne, hhw_b, hu_int⟩ :=
      harch w.embedding v_inf ψ_inf (cmArchimedeanTensorEquiv_symm_star w.embedding v_inf hw_lo)
        (cmArchimedeanTensorEquiv_symm_apply_embedding w.embedding v_inf hw_lo)
        hJ_eq C_τ hC_τ
    have hj_vhw_ne : j_alg v_hw ≠ 0 := fun h0 ↦ hvhw_ne (hj_inj (h0.trans j_alg.map_zero.symm))
    have hchar_borel : ∀ b : blockParabolicSubgroup ⟨1, id⟩ ℂ,
        ω₀ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det
          (glOfCompletion E 1 w (Matrix.GeneralLinearGroup.map ew.symm.toRingHom b.1)))) =
          borelWeightChar a w.embedding b := fun b ↦ by
      let b₀ : ℂˣ := Matrix.GeneralLinearGroup.det b.1
      let u₀ : ℂˣ := b₀ * (Units.map (starRingEnd ℂ).toMonoidHom b₀)⁻¹
      let u_one := complexNormOneUnitary b₀
      let b_u : blockParabolicSubgroup ⟨1, id⟩ ℂ :=
        ⟨u_one.1, ⟨fun i j hij ↦ absurd hij (by fin_cases i; fin_cases j; omega),
          fun i j hij ↦ absurd hij (by fin_cases i; fin_cases j; omega)⟩⟩
      have hbu_diag : borelDiagUnit 0 b_u = u₀ :=
        Units.ext (Matrix.diagonal_apply_eq (fun _ : Fin 1 ↦ (u₀ : ℂ)) 0)
      have hb_diag : borelDiagUnit 0 b = b₀ :=
        Units.ext (Matrix.det_fin_one b.1.val).symm
      have hloc := adelicNormOneRatioHom_glOfCompletion J w b.1 C_τ hC_τ
      have h1 := hu_int u_one v_hw
      have h2 := congrArg j_alg (hhw_b b_u)
      rw [j_alg.map_smul, Fin.prod_univ_one, Subsingleton.elim (Fin.rev (0 : Fin 1)) 0,
        hbu_diag] at h2
      have h3 : ((u₀ ^ (-a w.embedding 0) : ℂˣ) : ℂ) • j_alg v_hw =
          (ω₀ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det
            (glOfCompletion E 1 w (Matrix.GeneralLinearGroup.map ew.symm.toRingHom b.1)))) : ℂ) •
            j_alg v_hw := by
        rw [← h2, h1]
        exact (congrArg (fun u ↦ π u (j_alg v_hw)) hloc).symm.trans (hpull _ _)
      apply Units.ext
      rw [← smul_left_injective ℂ hj_vhw_ne h3]
      change ((u₀ ^ (-a w.embedding 0) : ℂˣ) : ℂ) =
        ((∏ k : Fin 1, (borelDiagUnit k b) ^ (-a w.embedding k) *
          (Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit k b)) ^
            (a w.embedding k + ((1 : ℤ) - 1 - 2 * (k.1 : ℤ))) : ℂˣ) : ℂ)
      rw [Fin.prod_univ_one, hb_diag]; congr 1
      dsimp only [u₀]
      rw [mul_zpow, ← zpow_neg_one (Units.map (starRingEnd ℂ).toMonoidHom b₀),
        ← zpow_mul, neg_one_mul, neg_neg]
      simp
    let φ_w : GL (Fin 1) ℂ →* ℂˣ :=
      ω₀.toMonoidHom.comp ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 E) E)).comp
        (Matrix.GeneralLinearGroup.det.comp
          ((glOfCompletion E 1 w).comp (Matrix.GeneralLinearGroup.map ew.symm.toRingHom))))
    have hφ_cont : Continuous (fun g : GL (Fin 1) ℂ ↦ (φ_w g : ℂ)) := by
      have hew_cont : Continuous ew.symm :=
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (IsTotallyComplex.isComplex w)).symm.continuous
      have hmap_cont : Continuous (Units.map ew.symm.toMonoidHom : ℂˣ → w.Completionˣ) :=
        Units.continuous_iff.mpr ⟨hew_cont.comp Units.continuous_val,
          hew_cont.comp Units.continuous_coe_inv⟩
      have heq_φ : (fun g : GL (Fin 1) ℂ ↦ (φ_w g : ℂ)) = fun g ↦
          (ω₀ (IdeleClassGroup.ofCompletion (𝓞 E) E w
            (Units.map ew.symm.toMonoidHom (Matrix.GeneralLinearGroup.det g))) : ℂ) := by
        funext g; dsimp only [φ_w]
        simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, det_glOfCompletion_one]
        have hdet_g : Matrix.GeneralLinearGroup.det
            (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g) =
            Units.map ew.symm.toMonoidHom (Matrix.GeneralLinearGroup.det g) :=
          Units.ext (by
            change Matrix.det _ = ew.symm (Matrix.det g.val)
            rw [Matrix.det_fin_one, Matrix.det_fin_one]; rfl)
        rw [IdeleClassGroup.ofCompletion_apply, hdet_g]; rfl
      rw [heq_φ]
      exact Units.continuous_val.comp (ω₀.continuous.comp
        ((IdeleClassGroup.continuous_ofCompletion (𝓞 E) E w).comp
          (hmap_cont.comp continuous_det_fin_one)))
    let jw : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] (GL (Fin 1) ℂ → ℂ) :=
      { toFun := fun c g ↦ (c : ℂ) * (φ_w g : ℂ)
        map_add' := fun c₁ c₂ ↦ funext fun g ↦ add_mul _ _ _
        map_smul' := fun r c ↦ funext fun g ↦ by simp [mul_assoc] }
    refine ⟨⊤, jw, dense_univ, fun _ _ ↦ trivial,
      fun c₁ c₂ h ↦ Subtype.ext (by simpa [jw, map_one] using congrFun h 1),
      fun x h g _ ↦ ?_, fun x ↦ ⟨continuous_const.mul hφ_cont, fun b g ↦ ?_⟩⟩
    · change heckeGL1Rep ω₀ (glOfCompletion E 1 w
        (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1 * (φ_w g : ℂ) =
        x.1 * (φ_w (g * h) : ℂ)
      rw [heckeGL1Rep_apply, map_mul, Units.val_mul]
      change (φ_w h : ℂ) * x.1 * (φ_w g : ℂ) = x.1 * ((φ_w g : ℂ) * (φ_w h : ℂ)); ring
    · change x.1 * (φ_w (b.1 * g) : ℂ) =
        (borelWeightChar a w.embedding b : ℂ) * (x.1 * (φ_w g : ℂ))
      rw [map_mul, Units.val_mul, show φ_w b.1 = borelWeightChar a w.embedding b from hchar_borel b]
      ring
  -- Step 3: Conductor conjugate-symmetry, unramified Satake parameters, and conjugate-self-duality.
  let S_E : Finset (HeightOneSpectrum (𝓞 E)) := (finiteConductorModulus ω₀).support
  let α_E : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ :=
    fun w _ ↦ ω₀.finiteComponent w (TauCeti.exists_isUniformizer (w.adicCompletion E)).choose
  have hcond_symm : ∀ w ∉ S_E, conjPrime E w ∉ S_E := fun w hw hcw ↦ by
    have hw0 : ω₀.conductorExponent w = 0 :=
      not_not.mp ((ω₀.dvd_finiteConductor_iff w).not.mp
        ((mem_support_finiteConductorModulus_iff ω₀ w).not.mp hw))
    have hcw0 : ω₀.conductorExponent (conjPrime E w) = 0 := by
      rw [HeckeCharacter.conductorExponent_eq_zero_iff]
      intro u hu
      have hu1 := ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff _).mp hu).1
      let y : (w.adicCompletion E)ˣ :=
        Units.map (conjAdicCompletionHom (rfl : conjPrime E w = conjPrime E w)).toMonoidHom u
      have hy_v : Valued.v (y : w.adicCompletion E) = 1 :=
        (valued_conjAdicCompletionHom rfl (u : (conjPrime E w).adicCompletion E)).trans hu1
      have hy_mem := mem_unitFiltration_zero_of_valued_eq_one hy_v
      have hcomp_u : Units.map (conjAdicCompletionHom (conjPrime_conjPrime E w)).toMonoidHom y =
          u := Units.ext <|
        RingHom.congr_fun (conjAdicCompletionHom_comp_self rfl (conjPrime_conjPrime E w))
          (u : (conjPrime E w).adicCompletion E)
      have hfc_y := (HeckeCharacter.conductorExponent_eq_zero_iff ω₀ w).mp hw0 y hy_mem
      rw [← hcomp_u, HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply,
        ← ideleComplexConj_ofAdicCompletion (conjPrime_conjPrime E w) y, hω₀_conj,
        ← IdeleClassGroup.ofAdicCompletion_apply, ← HeckeCharacter.finiteComponent_apply, hfc_y,
        inv_one]
    exact ((ω₀.dvd_finiteConductor_iff (conjPrime E w)).mp
      ((mem_support_finiteConductorModulus_iff ω₀ (conjPrime E w)).mp hcw)) hcw0
  have hunram : ∀ w ∉ S_E, HasUnramifiedSatakeParameter (heckeGL1Rep ω₀) w (α_E w) := fun w hw ↦ by
    obtain ⟨αw, hαw_val, hαw_sat⟩ := hasUnramifiedSatakeParameter_heckeGL1Rep hω₀_shift hw
    have hndvd : ¬ w.asIdeal ∣ ω₀.finiteConductor :=
      (mem_support_finiteConductorModulus_iff ω₀ w).not.mp hw
    let ϖ₀ := (TauCeti.exists_isUniformizer (w.adicCompletion E)).choose
    have hϖ₀ := w.isUniformizer_iff_valued_eq_exp_neg_one.mp
      (TauCeti.exists_isUniformizer (w.adicCompletion E)).choose_spec
    have hprime := heckeMultiplicativeWeight_apply_prime ω₀ hndvd ϖ₀ hϖ₀
    rw [val_unitaryHeckeWeight, hprime] at hαw_val
    rwa [← show αw = α_E w from
      funext fun k ↦ by fin_cases k; exact Units.ext hαw_val]
  have hcsd : ∀ w ∉ S_E,
      unramifiedSatakeInvPoly (fun k ↦ (α_E (conjPrime E w) k : ℂ)) =
        unramifiedSatakeInvPoly (fun k ↦ (((α_E w k)⁻¹ : ℂˣ) : ℂ)) := fun w hw ↦ by
    have hcw0 : ω₀.conductorExponent (conjPrime E w) = 0 :=
      not_not.mp ((ω₀.dvd_finiteConductor_iff (conjPrime E w)).not.mp
        ((mem_support_finiteConductorModulus_iff ω₀ (conjPrime E w)).not.mp (hcond_symm w hw)))
    let ϖ_w := (TauCeti.exists_isUniformizer (w.adicCompletion E)).choose
    have hϖ_w := w.isUniformizer_iff_valued_eq_exp_neg_one.mp
      (TauCeti.exists_isUniformizer (w.adicCompletion E)).choose_spec
    let ϖ_cw := (TauCeti.exists_isUniformizer ((conjPrime E w).adicCompletion E)).choose
    have hϖ_cw := (conjPrime E w).isUniformizer_iff_valued_eq_exp_neg_one.mp
      (TauCeti.exists_isUniformizer ((conjPrime E w).adicCompletion E)).choose_spec
    let ϖ_img : ((conjPrime E w).adicCompletion E)ˣ :=
      Units.map (conjAdicCompletionHom (conjPrime_conjPrime E w)).toMonoidHom ϖ_w
    have hϖ_img_v : Valued.v (ϖ_img : (conjPrime E w).adicCompletion E) = WithZero.exp (-1) :=
      (valued_conjAdicCompletionHom (conjPrime_conjPrime E w) (ϖ_w : w.adicCompletion E)).trans hϖ_w
    have hquo_v : Valued.v ((ϖ_cw * ϖ_img⁻¹ : ((conjPrime E w).adicCompletion E)ˣ) :
        (conjPrime E w).adicCompletion E) = 1 := by
      have hp : Valued.v (ϖ_img : (conjPrime E w).adicCompletion E) *
          Valued.v ((ϖ_img⁻¹ : ((conjPrime E w).adicCompletion E)ˣ) :
            (conjPrime E w).adicCompletion E) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [Units.val_mul, map_mul, hϖ_cw]; rwa [hϖ_img_v] at hp
    have hfc_eq : ω₀.finiteComponent (conjPrime E w) ϖ_cw =
        ω₀.finiteComponent (conjPrime E w) ϖ_img := mul_inv_eq_one.mp <| by
      rw [← map_inv, ← map_mul]
      exact (HeckeCharacter.conductorExponent_eq_zero_iff ω₀ _).mp hcw0 _
        (mem_unitFiltration_zero_of_valued_eq_one hquo_v)
    have hfc_img : ω₀.finiteComponent (conjPrime E w) ϖ_img = (ω₀.finiteComponent w ϖ_w)⁻¹ := by
      rw [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply,
        ← ideleComplexConj_ofAdicCompletion (conjPrime_conjPrime E w) ϖ_w, hω₀_conj,
        HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
    congr 1; funext k; fin_cases k; exact congrArg Units.val (hfc_eq.trans hfc_img)
  -- Step 4: Match split-place Satake parameters outside `S₀` unconditionally.
  refine ⟨hfr, ω₀, S_E, α_E, hω₀_shift, hpull,
    isUnitaryCuspidalAutomorphicRep_heckeGL1Rep hω₀_shift, hreg,
    fun w hw ↦ ⟨hcond_symm w hw, hunram w hw, hcsd w hw⟩, fun v w hw hsplit hv ↦ ?_⟩
  obtain ⟨-, hJH, hJdet, -⟩ := (isTotallyDefiniteHermitianMatrix_iff J).mp hJ
  let J_w := localHermitianGL hJdet w
  let ψ_split := (cmSplitPlaceTensorEquiv hw hsplit).toRingHom
  let locHom : GL (Fin 1) (w.adicCompletion E) →* cmUnitaryGroup E J A_pos :=
    (uOfAdicCompletion E J v).comp
      ((cmUnitaryMap E (UnitarySimilitude.SwapProd.pairMatrix J_w.val J_w.valᵀ) J
        ψ_split (cmSplitPlaceTensorEquiv_star hw hsplit)
        (map_cmSplitPlaceTensorEquiv_pair hJH hJdet hw hsplit)).comp
        (uHermSwapProdMulEquiv J_w).symm.toMonoidHom)
  obtain ⟨x₀, hinv₀, hx₀_ne, heig₀⟩ := hsplit_sat v w hw hsplit hv J_w ψ_split
    (cmSplitPlaceTensorEquiv_star hw hsplit)
    (cmSplitPlaceTensorEquiv_apply_algebraMap hw hsplit)
    (map_cmSplitPlaceTensorEquiv_pair hJH hJdet hw hsplit)
  have hloc_act : ∀ g₁ : GL (Fin 1) (w.adicCompletion E),
      π (locHom g₁) x₀ = (heckeGL1Rep ω₀ (glOfAdicCompletion E 1 w g₁) 1) • x₀ := fun g₁ ↦ by
    rw [← adelicNormOneRatioHom_glOfAdicCompletion_split hJH hJdet hw hsplit g₁, hpull,
      heckeGL1Rep_apply, mul_one]
  have hw_not_mem : w ∉ S_E := fun hmem ↦
    ((ω₀.dvd_finiteConductor_iff w).mp ((mem_support_finiteConductorModulus_iff ω₀ w).mp hmem)) <|
      (HeckeCharacter.conductorExponent_eq_zero_iff ω₀ w).mpr fun u hu ↦ by
        have hu1 := ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff w).mp hu).1
        have hinv_v : Valued.v ((u⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E) = 1 := by
          have hp : Valued.v (u : w.adicCompletion E) *
              Valued.v ((u⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E) = 1 := by
            rw [← map_mul, Units.mul_inv, map_one]
          rwa [hu1, one_mul] at hp
        let u_int : (w.adicCompletionIntegers E)ˣ :=
          { val := ⟨(u : w.adicCompletion E),
              (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 E) E w).mpr hu1.le⟩
            inv := ⟨((u⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E),
              (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 E) E w).mpr hinv_v.le⟩
            val_inv := Subtype.ext (Units.mul_inv u)
            inv_val := Subtype.ext (Units.inv_mul u) }
        let k_int : GL (Fin 1) (w.adicCompletionIntegers E) :=
          Matrix.GeneralLinearGroup.scalar (Fin 1) u_int
        let k := Matrix.GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype k_int
        have hk_mem : k ∈ localHyperspecialSubgroup E 1 w := by
          rw [localHyperspecialSubgroup_def]; exact ⟨k_int, rfl⟩
        have hval1 : heckeGL1Rep ω₀ (glOfAdicCompletion E 1 w k) 1 = 1 :=
          smul_left_injective ℂ hx₀_ne
            (((hloc_act k).symm.trans (hinv₀ k hk_mem)).trans (one_smul ℂ x₀).symm)
        have hk_det : Matrix.GeneralLinearGroup.det k = u :=
          Units.ext (by
            change Matrix.det k.val = (u : w.adicCompletion E)
            rw [Matrix.det_fin_one]; rfl)
        rw [heckeGL1Rep_apply, mul_one, det_glOfAdicCompletion_one, hk_det] at hval1
        rw [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
        exact Units.ext hval1
  have hinv_hecke : ∀ k ∈ localHyperspecialSubgroup E 1 w,
      heckeGL1Rep ω₀ (glOfAdicCompletion E 1 w k) 1 = 1 := fun k hk ↦
    smul_left_injective ℂ hx₀_ne
      (((hloc_act k).symm.trans (hinv₀ k hk)).trans (one_smul ℂ x₀).symm)
  have hsat_split : HasUnramifiedSatakeParameter (heckeGL1Rep ω₀) w (α_split v w hw hsplit hv) := by
    rw [hasUnramifiedSatakeParameter_iff]
    refine ⟨1, hinv_hecke, one_ne_zero, fun ϖ hϖ k ↦ ?_⟩
    obtain ⟨hfin, hsum⟩ := heig₀ ϖ hϖ k
    refine ⟨hfin, ?_⟩
    have hterm : ∀ q : localHyperspecialSubgroup E 1 w ⧸
        sphericalDoubleCosetStab E 1 w ϖ (k.1 + 1),
        sphericalCosetTerm π locHom x₀ hinv₀ ϖ (k.1 + 1) q =
          (sphericalCosetTerm (heckeGL1Rep ω₀) (glOfAdicCompletion E 1 w) 1 hinv_hecke ϖ
            (k.1 + 1) q) • x₀ := fun q ↦ by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      rw [sphericalCosetTerm_mk, sphericalCosetTerm_mk, hloc_act]
    rw [funext hterm, ← Finset.sum_smul] at hsum
    exact (smul_left_injective ℂ hx₀_ne hsum).trans (by rw [smul_eq_mul, mul_one])
  exact ⟨hw_not_mem, unramifiedSatakeInvPoly_eq_of_hasUnramifiedSatakeParameter
    (heckeGL1Rep ω₀) w
    (fun x y _ _ hx ↦ ⟨y * x⁻¹, by rw [smul_eq_mul, inv_mul_cancel_right₀ hx]⟩)
    (hunram w hw_not_mem) hsat_split⟩

/-- **Unconditional Rank-One ($n = 1$) Case of Definite Unitary Isobaric Base Change** (under
standard Lean axioms): packages `exists_heckeBaseChange_rank_one` into the single-cuspidal ($r = 1$,
$\sigma_0 = 0$) isobaric base-change existential conclusion. -/
theorem exists_isobaricBaseChange_rank_one
    {J : Matrix (Fin 1) (Fin 1) E} {a : (E →+* ℂ) → Fin 1 → ℤ}
    {S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))}
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {π : ContRepresentation ℂ
      (cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) H₀}
    {α_split : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
      (w : HeightOneSpectrum (𝓞 E)),
      w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin 1 → ℂˣ}
    (hπ : IsDefiniteUnitaryAutomorphicRep J a S₀ π α_split) :
    ∃ (r : ℕ) (m : Fin r → ℕ) (H : Fin r → Type)
      (hNorm : ∀ i, NormedAddCommGroup (H i)) (hInner : ∀ i, InnerProductSpace ℂ (H i))
      (hComp : ∀ i, CompleteSpace (H i)) (ω : Fin r → HeckeCharacter E)
      (πE : ∀ i, let _ := hNorm i; let _ := hInner i
        ContRepresentation ℂ (GL (Fin (m i)) (AdeleRing (𝓞 E) E)) (H i))
      (σ : Fin r → ℝ) (S_E : Finset (HeightOneSpectrum (𝓞 E)))
      (α_E : ∀ i, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ) (τ_perm : Equiv.Perm (Fin r)),
      (∑ i : Fin r, m i) = 1 ∧
      (∀ i : Fin r, let _ := hNorm i; let _ := hInner i; let _ := hComp i
        IsUnitaryCuspidalAutomorphicRep (ω i) (πE i) ∧
        ∀ w ∉ S_E, HasUnramifiedSatakeParameter (πE i) w (α_E i w)) ∧
      (∀ i : Fin r, m (τ_perm i) = m i ∧ σ (τ_perm i) = -σ i ∧
        ∀ w ∉ S_E, conjPrime E w ∉ S_E →
          unramifiedSatakeInvPoly (fun k ↦ (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
            unramifiedSatakeInvPoly (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) ∧
      (∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (w : HeightOneSpectrum (𝓞 E))
        (hw : w.asIdeal.LiesOver v.asIdeal) (hsplit : w ≠ conjPrime E w) (hv : v ∉ S₀),
        w ∉ S_E →
          (∏ i : Fin r, unramifiedSatakeInvPoly (fun k ↦
            ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ))) =
            unramifiedSatakeInvPoly (fun j ↦ (α_split v w hw hsplit hv j : ℂ))) ∧
      (∀ hr1 : r = 1, let i₀ : Fin r := hr1 ▸ (0 : Fin 1)
        let _ := hNorm i₀; let _ := hInner i₀
        σ i₀ = 0 ∧ ∃ hmn : m i₀ = 1,
          IsRegularAlgebraicCuspidalOfWeight (fun τ k ↦ a τ ⟨k.1, k.2.trans_eq hmn⟩) (πE i₀)) := by
  obtain ⟨_, ω₀, S_E, α_E, _, _, hcusp, hreg, hunram, hsplit_eq⟩ :=
    exists_heckeBaseChange_rank_one hπ
  refine ⟨1, fun _ ↦ 1, fun _ ↦ ℂ, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ ω₀, fun _ ↦ heckeGL1Rep ω₀, fun _ ↦ 0, S_E,
    fun _ ↦ α_E, 1, by simp, fun _ ↦ ⟨hcusp, fun w hw ↦ (hunram w hw).2.1⟩,
    fun _ ↦ ⟨rfl, by simp, fun w hw _ ↦ (hunram w hw).2.2⟩,
    fun v w hw hsplit hv _ ↦ ?_, fun hr1 ↦ ?_⟩
  · rw [Fin.prod_univ_one]; simpa [Complex.cpow_zero, one_mul] using (hsplit_eq v w hw hsplit hv).2
  · have hrfl : hr1 = rfl := Subsingleton.elim hr1 rfl
    subst hrfl; exact ⟨rfl, rfl, hreg⟩

end RankOneBaseChange

/-! ### 3. Sharpness Counterexamples -/

section SharpnessCounterexamples

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **Converse of Quadratic Hilbert's Theorem 90**: every ratio $u = e \cdot \bar{e}^{-1}$ with
$e \in E^\times$ satisfies the norm-one identity $u \cdot \bar{u} = 1$. -/
theorem mul_complexConj_eq_one_of_ratio {u : E}
    (h : ∃ e : Eˣ, (e : E) * (IsCMField.complexConj E (e : E))⁻¹ = u) :
    u * IsCMField.complexConj E u = 1 := by
  obtain ⟨e, rfl⟩ := h
  have he_ne : (e : E) ≠ 0 := e.ne_zero
  have hce_ne : IsCMField.complexConj E (e : E) ≠ 0 :=
    (map_ne_zero_iff (IsCMField.complexConj E) (IsCMField.complexConj E).injective).mpr he_ne
  rw [map_mul, map_inv₀, IsCMField.complexConj_apply_apply]
  field_simp [he_ne, hce_ne]

/-- **Sharpness of the Norm-One Hypothesis in `exists_mul_complexConj_inv_eq`**: over any CM number
field $E$, $2 \in E$ has norm $4 \neq 1$ and therefore is not of the form $e \cdot \bar{e}^{-1}$ for
any $e \in E^\times$. -/
theorem not_exists_complexConj_ratio_two :
    ¬ ∃ e : Eˣ, (e : E) * (IsCMField.complexConj E (e : E))⁻¹ = (2 : E) := by
  intro h
  have hnorm := mul_complexConj_eq_one_of_ratio h
  rw [map_ofNat] at hnorm
  norm_num at hnorm

/-- **Sharpness of Topological Irreducibility in `exists_unitary_char_of_commGroup`**: on
$\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), the trivial representation of any commutative
topological group $G$ is continuous and unitary, yet has complex dimension $2 \neq 1$. -/
theorem exists_unitary_not_finrank_one (G : Type*) [CommGroup G] [TopologicalSpace G] :
    ∃ π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin 2)),
      (∀ g : G, π g ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      (∀ x : EuclideanSpace ℂ (Fin 2), Continuous (fun g : G ↦ π g x)) ∧
      finrank ℂ (EuclideanSpace ℂ (Fin 2)) ≠ 1 := by
  refine ⟨ContRepresentation.ofMonoidHom
      { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ (one_mul 1).symm },
    fun _ ↦ Submonoid.one_mem _, fun _ ↦ continuous_const, ?_⟩
  rw [(WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).finrank_eq, Module.finrank_fin_fun]
  omega

/-- **Sharpness of Unitarity ($\omega_0.\mathrm{shift} = 0$) in `exists_heckeBaseChange_rank_one`**:
for any complex exponent $s$ with $\mathrm{Re}(s) \neq 0$, `HeckeCharacter.normPow E s` has nonzero
shift and cannot factor on $\mathbb{A}_E^\times$ through any norm-one character on
$\mathrm{U}(J)(\mathbb{A}_{E^+})$. -/
theorem normPow_not_unitary_pullback (J : Matrix (Fin 1) (Fin 1) E) {s : ℂ} (hs : s.re ≠ 0) :
    (HeckeCharacter.normPow E s).shift ≠ 0 ∧
    ¬ ∃ χ : cmUnitaryGroup E J
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) →* ℂˣ,
      (∀ u, ‖(χ u : ℂ)‖ = 1) ∧
      ∀ z : IdeleGroup (𝓞 E) E,
        HeckeCharacter.normPow E s (QuotientGroup.mk z) = χ (ideleNormOneRatioHom J z) := by
  have hsh : (HeckeCharacter.normPow E s).shift ≠ 0 := by rwa [HeckeCharacter.shift_normPow]
  refine ⟨hsh, ?_⟩
  rintro ⟨χ, hχ_norm, hfac⟩
  apply hsh
  rw [HeckeCharacter.shift_eq_zero_iff]
  intro c
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  rw [hfac z]
  exact hχ_norm _

end SharpnessCounterexamples

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
