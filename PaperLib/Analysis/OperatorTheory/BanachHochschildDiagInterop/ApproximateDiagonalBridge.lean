/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.Derivation.Universal
public import TauCeti.Analysis.Normed.Algebra.HochschildCohomology.Complex
public import TauCeti.Analysis.Normed.Module.Dual.Bimodule

/-!
# Approximate Diagonals, Universal One-Forms, and Bounded Hochschild Cohomology

This module bridges bounded derivations and degree-one bounded Hochschild cohomology with
completed universal one-forms and approximate diagonals of Banach algebras, verified under
standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.BanachHochschildDiagInterop.boundedDerivations`: the `𝕜`-submodule of bounded
  derivations `A →L[𝕜] E` for bounded bimodule actions `L` and `R`.
* `PaperLib.Analysis.BanachHochschildDiagInterop.innerDerivationCLM`: the inner derivation
  `a ↦ L a x - R a x` implemented by an element `x : E`.
* `PaperLib.Analysis.BanachHochschildDiagInterop.boundedDerivationsEquivCocyclesOne`: the linear
  isomorphism identifying bounded derivations with bounded Hochschild `1`-cocycles.
* `PaperLib.Analysis.BanachHochschildDiagInterop.universalOneFormsCocycle`: the canonical bounded
  Hochschild `1`-cocycle associated to `TauCeti.CompletedUniversalOneForms.d`.
* `PaperLib.Analysis.BanachHochschildDiagInterop.universalOneFormBimoduleHom`: the `𝕜`-submodule of
  bounded bimodule homomorphisms `TauCeti.CompletedUniversalOneForms 𝕜 B →L[𝕜] E`.
* `PaperLib.Analysis.BanachHochschildDiagInterop.derivationEquivUniversalOneFormCLM` and
  `PaperLib.Analysis.BanachHochschildDiagInterop.derivation_equiv_universalOneFormCLM`: the
  representing linear isomorphism between bounded Hochschild `1`-cocycles and bounded bimodule
  homomorphisms out of `TauCeti.CompletedUniversalOneForms 𝕜 B`, together with its dual-bimodule
  specialization.
* `PaperLib.Analysis.BanachHochschildDiagInterop.derivationTensorLift`: the bounded tensor lift
  `A ⊗̂π A →L[𝕜] E` sending `x ⊗ y ↦ L x (D y)`.
* `PaperLib.Analysis.BanachHochschildDiagInterop.matrixExactDiagonal` and
  `PaperLib.Analysis.BanachHochschildDiagInterop.piExactDiagonal`: explicit exact diagonals for
  finite matrix algebras and finite product algebras.

## Main results

* `PaperLib.Analysis.BanachHochschildDiagInterop.innerDerivation_mem_hochschildCoboundaries`: every
  inner derivation defines a degree-one bounded Hochschild coboundary, and conversely.
* `PaperLib.Analysis.BanachHochschildDiagInterop.approximateDiagonal_bimoduleCentrality_bound`: the
  quantitative norm estimate
  `‖L a (Φ m) - R a (Φ m) - L (mul' 𝕜 A m) (D a)‖ ≤ ‖L‖ * ‖D‖ * ‖mulLeft a m - mulRight a m‖`,
  yielding convergence along approximate diagonals and vanishing of `H¹` in the presence of an
  exact diagonal.
* `PaperLib.Analysis.BanachHochschildDiagInterop.finiteMatrixAlgebra_exactDiagonal_amenable`: every
  finite matrix Banach algebra admits an exact diagonal, hence has vanishing first bounded
  Hochschild cohomology in every left-unital Banach bimodule.

## References

* B. E. Johnson, *Cohomology in Banach algebras*, Mem. Amer. Math. Soc. 127 (1972).
* B. E. Johnson, *Approximate diagonals and cohomology of certain annihilator Banach algebras*,
  Amer. J. Math. 94 (1972), 685–698.
* V. Runde, *Lectures on Amenability*, Springer, 2002, §2.1–§2.2.
* H. G. Dales, *Banach Algebras and Automatic Continuity*, §2.8–§2.9.
-/

public section

noncomputable section

open CategoryTheory Filter Topology TauCeti CompletedProjectiveTensor
open scoped TensorProduct

namespace PaperLib.Analysis.BanachHochschildDiagInterop

/-! ### Bounded derivations, inner derivations, and Hochschild 1-cocycles -/

section BoundedDerivationsBasic

variable {𝕜 A E : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (L R : A →L[𝕜] E →L[𝕜] E)

/-- The `𝕜`-submodule of bounded derivations from `A` into the Banach bimodule `(E, L, R)`. -/
def boundedDerivations : Submodule 𝕜 (A →L[𝕜] E) where
  carrier := {D : A →L[𝕜] E | ∀ a b : A, D (a * b) = L a (D b) + R b (D a)}
  zero_mem' a b := by simp
  add_mem' {D₁ D₂} h₁ h₂ a b := by
    simp only [add_apply, h₁ a b, h₂ a b, map_add]
    abel
  smul_mem' c {D} hD a b := by
    simp only [smul_apply, hD a b, map_smul, smul_add]

/-- The carrier of `boundedDerivations L R` consists of bounded linear maps satisfying the
bimodule Leibniz identity. -/
theorem boundedDerivations_def :
    (boundedDerivations L R : Set (A →L[𝕜] E)) =
      {D : A →L[𝕜] E | ∀ a b : A, D (a * b) = L a (D b) + R b (D a)} := (rfl)

/-- Membership in `boundedDerivations L R` is characterized by the bimodule Leibniz rule. -/
theorem mem_boundedDerivations_iff {D : A →L[𝕜] E} :
    D ∈ boundedDerivations L R ↔ ∀ a b : A, D (a * b) = L a (D b) + R b (D a) :=
  Iff.rfl

/-- The bounded linear map sending `x : E` to the inner derivation `a ↦ L a x - R a x`. -/
def innerDerivationMap : E →L[𝕜] A →L[𝕜] E :=
  L.flip - R.flip

/-- The bounded inner derivation `a ↦ L a x - R a x` implemented by `x : E`. -/
def innerDerivationCLM (x : E) : A →L[𝕜] E :=
  L.flip x - R.flip x

/-- Explicit formula for `innerDerivationMap`. -/
theorem innerDerivationMap_def : innerDerivationMap L R = L.flip - R.flip := (rfl)

/-- Explicit formula for `innerDerivationCLM`. -/
theorem innerDerivationCLM_def (x : E) : innerDerivationCLM L R x = L.flip x - R.flip x := (rfl)

/-- `innerDerivationMap` evaluates to `innerDerivationCLM`. -/
@[simp]
theorem innerDerivationMap_apply (x : E) :
    innerDerivationMap L R x = innerDerivationCLM L R x := (rfl)

/-- Evaluation of the inner derivation implemented by `x` at an algebra element `a`. -/
@[simp]
theorem innerDerivationCLM_apply (x : E) (a : A) :
    innerDerivationCLM L R x a = L a x - R a x := (rfl)

/-- The inner derivation implemented by `0` is zero. -/
@[simp]
theorem innerDerivationCLM_zero : innerDerivationCLM L R 0 = 0 := by
  ext a
  simp

/-- Inner derivations are additive in the implementing element. -/
theorem innerDerivationCLM_add (x y : E) :
    innerDerivationCLM L R (x + y) = innerDerivationCLM L R x + innerDerivationCLM L R y := by
  ext a
  simp only [innerDerivationCLM_apply, add_apply, map_add]
  abel

/-- Inner derivations preserve subtraction in the implementing element. -/
theorem innerDerivationCLM_sub (x y : E) :
    innerDerivationCLM L R (x - y) = innerDerivationCLM L R x - innerDerivationCLM L R y := by
  ext a
  simp only [innerDerivationCLM_apply, sub_apply, map_sub]
  abel

/-- Inner derivations are `𝕜`-homogeneous in the implementing element. -/
theorem innerDerivationCLM_smul (c : 𝕜) (x : E) :
    innerDerivationCLM L R (c • x) = c • innerDerivationCLM L R x := by
  ext a
  simp [smul_sub]

/-- An inner derivation vanishes iff its implementing element is bimodule-central. -/
theorem innerDerivationCLM_eq_zero_iff (x : E) :
    innerDerivationCLM L R x = 0 ↔ ∀ a : A, L a x = R a x := by
  constructor
  · intro h a
    have ha : innerDerivationCLM L R x a = 0 := by simp [h]
    exact sub_eq_zero.mp ha
  · intro h
    ext a
    simp [h a]

/-- Operator norm bound for an inner derivation in terms of `‖L‖`, `‖R‖`, and `‖x‖`. -/
theorem norm_innerDerivationCLM_le (x : E) :
    ‖innerDerivationCLM L R x‖ ≤ (‖L‖ + ‖R‖) * ‖x‖ := by
  calc
    ‖innerDerivationCLM L R x‖ = ‖L.flip x - R.flip x‖ := rfl
    _ ≤ ‖L.flip x‖ + ‖R.flip x‖ := norm_sub_le _ _
    _ ≤ ‖L.flip‖ * ‖x‖ + ‖R.flip‖ * ‖x‖ :=
      add_le_add (L.flip.le_opNorm x) (R.flip.le_opNorm x)
    _ = (‖L‖ + ‖R‖) * ‖x‖ := by
      rw [ContinuousLinearMap.opNorm_flip, ContinuousLinearMap.opNorm_flip, add_mul]

/-- Every inner derivation of a Banach bimodule is a bounded derivation. -/
theorem innerDerivationCLM_mem_boundedDerivations
    (hL : ∀ a b x, L (a * b) x = L a (L b x))
    (hR : ∀ a b x, R (a * b) x = R b (R a x))
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) (x : E) :
    innerDerivationCLM L R x ∈ boundedDerivations L R := by
  intro a b
  simp only [innerDerivationCLM_apply, map_sub, hL a b x, hR a b x, hLR a b x]
  abel

/-- The identification `ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1)` preserves
operator norms. -/
theorem norm_ofSubsingleton_eq (D : A →L[𝕜] E) :
    ‖ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) D‖ = ‖D‖ := by
  apply le_antisymm
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg D) fun m ↦ ?_
    simpa [Fin.prod_univ_one] using D.le_opNorm (m 0)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ ?_
    simpa [Fin.prod_univ_one] using
      (ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) D).le_opNorm (fun _ : Fin 1 ↦ a)

end BoundedDerivationsBasic

section BoundedDerivationsHochschild

variable {𝕜 A E : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (L R : A →L[𝕜] E →L[𝕜] E)

/-- The canonical linear isomorphism between bounded derivations and bounded Hochschild
`1`-cocycles. -/
def boundedDerivationsEquivCocyclesOne :
    boundedDerivations L R ≃ₗ[𝕜] ContinuousLinearMap.hochschildBimoduleCocycles L R 1 where
  toFun D :=
    ⟨ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) D.1, by
      rw [ContinuousLinearMap.mem_hochschildBimoduleCocycles_iff,
        ContinuousLinearMap.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff]
      exact D.2⟩
  map_add' _ _ := Subtype.ext <| by ext m; rfl
  map_smul' _ _ := Subtype.ext <| by ext m; rfl
  invFun T :=
    ⟨(ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1)).symm T.1, by
      have hT : ContinuousLinearMap.hochschildBimoduleCoboundary L R 1 T.1 = 0 :=
        (ContinuousLinearMap.mem_hochschildBimoduleCocycles_iff L R).mp T.2
      rw [← (ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1)).apply_symm_apply T.1]
        at hT
      exact (ContinuousLinearMap.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff L R _).mp
        hT⟩
  left_inv D := Subtype.ext <|
    (ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1)).symm_apply_apply D.1
  right_inv T := Subtype.ext <|
    (ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1)).apply_symm_apply T.1

/-- Underlying `1`-cochain of `boundedDerivationsEquivCocyclesOne L R D`. -/
@[simp]
theorem boundedDerivationsEquivCocyclesOne_apply_coe (D : boundedDerivations L R) :
    (boundedDerivationsEquivCocyclesOne L R D :
        ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 ↦ A) E) =
      ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) D.1 := (rfl)

/-- Pointwise evaluation of `boundedDerivationsEquivCocyclesOne L R D`. -/
theorem boundedDerivationsEquivCocyclesOne_apply_eval
    (D : boundedDerivations L R) (a : Fin 1 → A) :
    (boundedDerivationsEquivCocyclesOne L R D).1 a = D.1 (a 0) := (rfl)

/-- Pointwise evaluation of the inverse of `boundedDerivationsEquivCocyclesOne L R`. -/
@[simp]
theorem boundedDerivationsEquivCocyclesOne_symm_apply_coe
    (T : ContinuousLinearMap.hochschildBimoduleCocycles L R 1) (a : A) :
    ((boundedDerivationsEquivCocyclesOne L R).symm T).1 a = T.1 (fun _ ↦ a) := (rfl)

/-- `boundedDerivationsEquivCocyclesOne` is an isometry on underlying bounded maps. -/
theorem norm_boundedDerivationsEquivCocyclesOne (D : boundedDerivations L R) :
    ‖(boundedDerivationsEquivCocyclesOne L R D).1‖ = ‖D.1‖ :=
  norm_ofSubsingleton_eq D.1

/-- The degree-zero Hochschild coboundary of a constant `0`-cochain is the `1`-cochain associated
to the corresponding inner derivation. -/
theorem hochschildCoboundary_zero_constOfIsEmpty_eq_ofSubsingleton_innerDerivation (x : E) :
    ContinuousLinearMap.hochschildBimoduleCoboundary L R 0
        (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 ↦ A) x) =
      ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) (innerDerivationCLM L R x) := by
  ext a
  exact ContinuousLinearMap.hochschildBimoduleCoboundary_constOfIsEmpty L R x a

/-- Every inner derivation defines a degree-one bounded Hochschild coboundary. -/
theorem innerDerivation_mem_hochschildCoboundaries (x : E) :
    ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) (innerDerivationCLM L R x) ∈
      ContinuousLinearMap.hochschildBimoduleCoboundaries L R 1 := by
  rw [ContinuousLinearMap.mem_hochschildBimoduleCoboundaries_succ_iff]
  exact ⟨ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 ↦ A) x,
    hochschildCoboundary_zero_constOfIsEmpty_eq_ofSubsingleton_innerDerivation L R x⟩

/-- A bounded `1`-cochain is a Hochschild `1`-coboundary iff it corresponds to an inner
derivation. -/
theorem mem_hochschildCoboundaries_one_iff_innerDerivation
    (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 ↦ A) E) :
    T ∈ ContinuousLinearMap.hochschildBimoduleCoboundaries L R 1 ↔
      ∃ x : E,
        T = ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1)
          (innerDerivationCLM L R x) := by
  rw [ContinuousLinearMap.mem_hochschildBimoduleCoboundaries_one_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    ext a
    have ha : a = fun _ : Fin 1 ↦ a 0 := funext fun i ↦ congrArg a (Subsingleton.elim i 0)
    rw [ha]
    exact hx (a 0)
  · rintro ⟨x, rfl⟩
    exact ⟨x, fun _ ↦ rfl⟩

/-- A bounded linear map `D : A →L[𝕜] E` gives a Hochschild `1`-coboundary iff `D` is inner. -/
theorem ofSubsingleton_mem_hochschildCoboundaries_iff (D : A →L[𝕜] E) :
    ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) D ∈
        ContinuousLinearMap.hochschildBimoduleCoboundaries L R 1 ↔
      ∃ x : E, D = innerDerivationCLM L R x := by
  rw [mem_hochschildCoboundaries_one_iff_innerDerivation]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1)).injective hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

variable (hL : ∀ a b x, L (a * b) x = L a (L b x))
  (hR : ∀ a b x, R (a * b) x = R b (R a x))
  (hLR : ∀ a b x, L a (R b x) = R b (L a x))

/-- Every inner derivation represents the zero class in first bounded Hochschild cohomology. -/
theorem mk_innerDerivation_eq_zero (x : E) :
    ContinuousLinearMap.hochschildBimoduleCohomology.mk L R hL hR hLR 1
        (boundedDerivationsEquivCocyclesOne L R
          ⟨innerDerivationCLM L R x,
            innerDerivationCLM_mem_boundedDerivations L R hL hR hLR x⟩) = 0 := by
  rw [ContinuousLinearMap.hochschildBimoduleCohomology.mk_eq_zero_iff]
  exact innerDerivation_mem_hochschildCoboundaries L R x

/-- A bounded derivation has zero cohomology class in `H¹` iff it is an inner derivation. -/
theorem mk_eq_zero_iff_exists_innerDerivation (D : boundedDerivations L R) :
    ContinuousLinearMap.hochschildBimoduleCohomology.mk L R hL hR hLR 1
        (boundedDerivationsEquivCocyclesOne L R D) = 0 ↔
      ∃ x : E, D.1 = innerDerivationCLM L R x := by
  rw [ContinuousLinearMap.hochschildBimoduleCohomology.mk_eq_zero_iff,
    boundedDerivationsEquivCocyclesOne_apply_coe,
    ofSubsingleton_mem_hochschildCoboundaries_iff]

/-- The degree `0 → 1` differential of the bounded Hochschild cochain complex sends a constant
`0`-cochain `x` to the `1`-cochain of `innerDerivationCLM L R x`. -/
theorem hochschildCochainComplex_d_zero_one_constOfIsEmpty (x : E) :
    (ContinuousLinearMap.hochschildBimoduleCochainComplexXIso L R hL hR hLR 1).hom
        ((ContinuousLinearMap.hochschildBimoduleCochainComplex L R hL hR hLR).d 0 1
          ((ContinuousLinearMap.hochschildBimoduleCochainComplexXIso L R hL hR hLR 0).inv
            (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 ↦ A) x))) =
      ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) (innerDerivationCLM L R x) := by
  have hd := ContinuousLinearMap.hochschildBimoduleCochainComplex_d_apply L R hL hR hLR 0
    ((ContinuousLinearMap.hochschildBimoduleCochainComplexXIso L R hL hR hLR 0).inv
      (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 ↦ A) x))
  simpa [hochschildCoboundary_zero_constOfIsEmpty_eq_ofSubsingleton_innerDerivation] using hd

/-- The degree `1 → 2` differential of the bounded Hochschild cochain complex kills the
`1`-cochain of `D` iff `D` is a bounded derivation. -/
theorem hochschildCochainComplex_d_one_two_ofSubsingleton_eq_zero_iff (D : A →L[𝕜] E) :
    (ContinuousLinearMap.hochschildBimoduleCochainComplexXIso L R hL hR hLR 2).hom
        ((ContinuousLinearMap.hochschildBimoduleCochainComplex L R hL hR hLR).d 1 2
          ((ContinuousLinearMap.hochschildBimoduleCochainComplexXIso L R hL hR hLR 1).inv
            (ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) D))) = 0 ↔
      D ∈ boundedDerivations L R := by
  have hd := ContinuousLinearMap.hochschildBimoduleCochainComplex_d_apply L R hL hR hLR 1
    ((ContinuousLinearMap.hochschildBimoduleCochainComplexXIso L R hL hR hLR 1).inv
      (ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) D))
  have hclean :
      (ContinuousLinearMap.hochschildBimoduleCochainComplexXIso L R hL hR hLR 2).hom
        ((ContinuousLinearMap.hochschildBimoduleCochainComplex L R hL hR hLR).d 1 2
          ((ContinuousLinearMap.hochschildBimoduleCochainComplexXIso L R hL hR hLR 1).inv
            (ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) D))) =
      ContinuousLinearMap.hochschildBimoduleCoboundary L R 1
        (ContinuousMultilinearMap.ofSubsingleton 𝕜 A E (0 : Fin 1) D) := by
    simpa using hd
  rw [hclean, ContinuousLinearMap.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff]
  rfl

end BoundedDerivationsHochschild

section UniversalOneFormsCocycle

variable (𝕜 B : Type*) [NontriviallyNormedField 𝕜] [NormedRing B]
  [NormedAlgebra 𝕜 B] [CompleteSpace B]

/-- The universal derivation `CompletedUniversalOneForms.d 𝕜 B` belongs to
`boundedDerivations` for the canonical outer bimodule actions. -/
theorem universalOneForms_d_mem_boundedDerivations :
    CompletedUniversalOneForms.d 𝕜 B ∈
      boundedDerivations (CompletedUniversalOneForms.leftAction 𝕜 B)
        (CompletedUniversalOneForms.rightAction 𝕜 B) :=
  fun a b ↦ CompletedUniversalOneForms.d_mul a b

/-- The canonical bounded Hochschild `1`-cocycle associated to the universal derivation
`CompletedUniversalOneForms.d 𝕜 B`. -/
def universalOneFormsCocycle :
    ContinuousLinearMap.hochschildBimoduleCocycles
      (CompletedUniversalOneForms.leftAction 𝕜 B)
      (CompletedUniversalOneForms.rightAction 𝕜 B) 1 :=
  boundedDerivationsEquivCocyclesOne
    (CompletedUniversalOneForms.leftAction 𝕜 B)
    (CompletedUniversalOneForms.rightAction 𝕜 B)
    ⟨CompletedUniversalOneForms.d 𝕜 B, universalOneForms_d_mem_boundedDerivations 𝕜 B⟩

/-- Underlying `1`-cochain of `universalOneFormsCocycle 𝕜 B`. -/
theorem universalOneFormsCocycle_def :
    (universalOneFormsCocycle 𝕜 B :
        ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 ↦ B) (CompletedUniversalOneForms 𝕜 B)) =
      ContinuousMultilinearMap.ofSubsingleton 𝕜 B (CompletedUniversalOneForms 𝕜 B) (0 : Fin 1)
        (CompletedUniversalOneForms.d 𝕜 B) := (rfl)

/-- Pointwise evaluation of `universalOneFormsCocycle 𝕜 B`. -/
@[simp]
theorem universalOneFormsCocycle_coe (a : Fin 1 → B) :
    (universalOneFormsCocycle 𝕜 B).1 a = CompletedUniversalOneForms.d 𝕜 B (a 0) := (rfl)

end UniversalOneFormsCocycle

/-! ### Universal representing isomorphism via completed universal one-forms -/

section UnitalDerivations

variable {𝕜 B E F : Type*} [NontriviallyNormedField 𝕜] [NormedRing B] [NormedAlgebra 𝕜 B]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every bounded derivation of a unital normed algebra into a unital bimodule annihilates `1`. -/
theorem derivation_map_one_eq_zero (L R : B →L[𝕜] E →L[𝕜] E)
    (h1L : ∀ x, L 1 x = x) (h1R : ∀ x, R 1 x = x)
    {D : B →L[𝕜] E} (hD : D ∈ boundedDerivations L R) :
    D 1 = 0 := by
  have h1 := hD 1 1
  rw [mul_one, h1L, h1R] at h1
  exact left_eq_add.mp h1

/-- Postcomposition of a bounded derivation with a bounded bimodule intertwiner yields a bounded
derivation. -/
theorem postcomp_mem_boundedDerivations
    {L R : B →L[𝕜] E →L[𝕜] E} {L' R' : B →L[𝕜] F →L[𝕜] F}
    (φ : E →L[𝕜] F) (hφL : ∀ a x, φ (L a x) = L' a (φ x)) (hφR : ∀ a x, φ (R a x) = R' a (φ x))
    {D : B →L[𝕜] E} (hD : D ∈ boundedDerivations L R) :
    φ.comp D ∈ boundedDerivations L' R' := fun a b ↦ by
  simp only [ContinuousLinearMap.comp_apply, hD a b, map_add, hφL, hφR]

/-- Postcomposition of a bounded Hochschild `1`-cocycle with a bounded bimodule intertwiner
yields a bounded Hochschild `1`-cocycle. -/
theorem postcomp_mem_hochschildCocycles_one
    {L R : B →L[𝕜] E →L[𝕜] E} {L' R' : B →L[𝕜] F →L[𝕜] F}
    (φ : E →L[𝕜] F) (hφL : ∀ a x, φ (L a x) = L' a (φ x)) (hφR : ∀ a x, φ (R a x) = R' a (φ x))
    (T : ContinuousLinearMap.hochschildBimoduleCocycles L R 1) :
    φ.compContinuousMultilinearMap T.1 ∈
      ContinuousLinearMap.hochschildBimoduleCocycles L' R' 1 := by
  have hD := postcomp_mem_boundedDerivations φ hφL hφR
    ((boundedDerivationsEquivCocyclesOne L R).symm T).2
  have heq :
      φ.compContinuousMultilinearMap T.1 =
        ContinuousMultilinearMap.ofSubsingleton 𝕜 B F (0 : Fin 1)
          (φ.comp ((boundedDerivationsEquivCocyclesOne L R).symm T).1) := by
    ext a
    have ha : a = fun _ : Fin 1 ↦ a 0 := funext fun i ↦ congrArg a (Subsingleton.elim i 0)
    rw [ha]
    rfl
  rw [heq, ContinuousLinearMap.mem_hochschildBimoduleCocycles_iff,
    ContinuousLinearMap.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff]
  exact hD

end UnitalDerivations

section UniversalProperty

variable {𝕜 B E F : Type*} [NontriviallyNormedField 𝕜] [NormedRing B] [NormedAlgebra 𝕜 B]
  [CompleteSpace B] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The `𝕜`-submodule of bounded `B`-bimodule homomorphisms from
`CompletedUniversalOneForms 𝕜 B` into `(E, L, R)`. -/
def universalOneFormBimoduleHom (L R : B →L[𝕜] E →L[𝕜] E) :
    Submodule 𝕜 (CompletedUniversalOneForms 𝕜 B →L[𝕜] E) where
  carrier :=
    {f | (∀ a t, f (CompletedUniversalOneForms.leftAction 𝕜 B a t) = L a (f t)) ∧
      (∀ a t, f (CompletedUniversalOneForms.rightAction 𝕜 B a t) = R a (f t))}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {f₁ f₂} h₁ h₂ :=
    ⟨fun a t ↦ by simp [h₁.1 a t, h₂.1 a t], fun a t ↦ by simp [h₁.2 a t, h₂.2 a t]⟩
  smul_mem' c {f} hf :=
    ⟨fun a t ↦ by simp [hf.1 a t], fun a t ↦ by simp [hf.2 a t]⟩

/-- Carrier description of `universalOneFormBimoduleHom L R`. -/
theorem universalOneFormBimoduleHom_def (L R : B →L[𝕜] E →L[𝕜] E) :
    (universalOneFormBimoduleHom L R : Set (CompletedUniversalOneForms 𝕜 B →L[𝕜] E)) =
      {f | (∀ a t, f (CompletedUniversalOneForms.leftAction 𝕜 B a t) = L a (f t)) ∧
        (∀ a t, f (CompletedUniversalOneForms.rightAction 𝕜 B a t) = R a (f t))} := (rfl)

/-- Membership in `universalOneFormBimoduleHom L R` means intertwining both outer actions. -/
theorem mem_universalOneFormBimoduleHom_iff {L R : B →L[𝕜] E →L[𝕜] E}
    {f : CompletedUniversalOneForms 𝕜 B →L[𝕜] E} :
    f ∈ universalOneFormBimoduleHom L R ↔
      (∀ a t, f (CompletedUniversalOneForms.leftAction 𝕜 B a t) = L a (f t)) ∧
      (∀ a t, f (CompletedUniversalOneForms.rightAction 𝕜 B a t) = R a (f t)) :=
  Iff.rfl

private theorem lift_add [CompleteSpace E] (L : B →L[𝕜] E →L[𝕜] E) (D₁ D₂ : B →L[𝕜] E) :
    CompletedUniversalOneForms.lift L (D₁ + D₂) =
      CompletedUniversalOneForms.lift L D₁ + CompletedUniversalOneForms.lift L D₂ := by
  ext t
  have hflip : (L.flip.comp (D₁ + D₂)).flip = (L.flip.comp D₁).flip + (L.flip.comp D₂).flip := by
    ext x y
    simp
  simp only [CompletedUniversalOneForms.lift_apply, add_apply, hflip, map_add]

private theorem lift_smul [CompleteSpace E] (L : B →L[𝕜] E →L[𝕜] E) (c : 𝕜) (D : B →L[𝕜] E) :
    CompletedUniversalOneForms.lift L (c • D) = c • CompletedUniversalOneForms.lift L D := by
  ext t
  have hflip : (L.flip.comp (c • D)).flip = c • (L.flip.comp D).flip := by
    ext x y
    simp
  simp only [CompletedUniversalOneForms.lift_apply, smul_apply, hflip, map_smul]

section RepresentingEquiv

variable [CompleteSpace E] (L R : B →L[𝕜] E →L[𝕜] E)
  (hL : ∀ a b x, L (a * b) x = L a (L b x))
  (hLR : ∀ a b x, L a (R b x) = R b (L a x))
  (h1L : ∀ x, L 1 x = x) (h1R : ∀ x, R 1 x = x)

/-- The representing linear isomorphism identifying bounded derivations into a unital Banach
bimodule with bounded bimodule homomorphisms out of `CompletedUniversalOneForms 𝕜 B`. -/
def boundedDerivationsEquivUniversalOneFormCLM :
    boundedDerivations L R ≃ₗ[𝕜] universalOneFormBimoduleHom L R where
  toFun D :=
    ⟨CompletedUniversalOneForms.lift L D.1,
      ⟨CompletedUniversalOneForms.lift_leftAction L D.1 hL,
        CompletedUniversalOneForms.lift_rightAction L R D.1 hL hLR D.2⟩⟩
  map_add' D₁ D₂ := Subtype.ext (lift_add L D₁.1 D₂.1)
  map_smul' c D := Subtype.ext (lift_smul L c D.1)
  invFun f :=
    ⟨f.1.comp (CompletedUniversalOneForms.d 𝕜 B), fun a b ↦ by
      simp only [ContinuousLinearMap.comp_apply, CompletedUniversalOneForms.d_mul,
        map_add, f.2.1, f.2.2]⟩
  left_inv D := Subtype.ext <| by
    ext b
    exact CompletedUniversalOneForms.lift_d L D.1 h1L
      (derivation_map_one_eq_zero L R h1L h1R D.2) b
  right_inv f := Subtype.ext <|
    (CompletedUniversalOneForms.lift_unique L
      (f.1.comp (CompletedUniversalOneForms.d 𝕜 B)) f.1 f.2.1 (fun _ ↦ rfl)).symm

/-- The forward map of `boundedDerivationsEquivUniversalOneFormCLM` is given by
`CompletedUniversalOneForms.lift`. -/
theorem boundedDerivationsEquivUniversalOneFormCLM_apply_coe (D : boundedDerivations L R) :
    (boundedDerivationsEquivUniversalOneFormCLM L R hL hLR h1L h1R D).1 =
      CompletedUniversalOneForms.lift L D.1 := (rfl)

/-- Evaluating the representing bimodule map on `d b` recovers `D b`. -/
@[simp]
theorem boundedDerivationsEquivUniversalOneFormCLM_apply_d
    (D : boundedDerivations L R) (b : B) :
    (boundedDerivationsEquivUniversalOneFormCLM L R hL hLR h1L h1R D).1
        (CompletedUniversalOneForms.d 𝕜 B b) = D.1 b :=
  CompletedUniversalOneForms.lift_d L D.1 h1L (derivation_map_one_eq_zero L R h1L h1R D.2) b

/-- Evaluating the inverse map on `f` composes `f` with the universal derivation `d`. -/
@[simp]
theorem boundedDerivationsEquivUniversalOneFormCLM_symm_apply
    (f : universalOneFormBimoduleHom L R) (b : B) :
    ((boundedDerivationsEquivUniversalOneFormCLM L R hL hLR h1L h1R).symm f).1 b =
      f.1 (CompletedUniversalOneForms.d 𝕜 B b) := (rfl)

/-- Upper norm bound for the representing bimodule map of a bounded derivation. -/
theorem norm_boundedDerivationsEquivUniversalOneFormCLM_le (D : boundedDerivations L R) :
    ‖(boundedDerivationsEquivUniversalOneFormCLM L R hL hLR h1L h1R D).1‖ ≤ ‖L‖ * ‖D.1‖ :=
  CompletedUniversalOneForms.norm_lift_le L D.1

/-- Upper norm bound for the bounded derivation induced by a bimodule map on universal
one-forms. -/
theorem norm_boundedDerivationsEquivUniversalOneFormCLM_symm_le
    (f : universalOneFormBimoduleHom L R) :
    ‖((boundedDerivationsEquivUniversalOneFormCLM L R hL hLR h1L h1R).symm f).1‖ ≤
      2 * ‖(1 : B)‖ * ‖f.1‖ := by
  calc
    ‖f.1.comp (CompletedUniversalOneForms.d 𝕜 B)‖ ≤
        ‖f.1‖ * ‖CompletedUniversalOneForms.d 𝕜 B‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖f.1‖ * (2 * ‖(1 : B)‖) :=
      mul_le_mul_of_nonneg_left (CompletedUniversalOneForms.norm_d_le 𝕜 B) (norm_nonneg f.1)
    _ = 2 * ‖(1 : B)‖ * ‖f.1‖ := by ring

/-- The universal representing linear isomorphism between bounded Hochschild `1`-cocycles and
bounded bimodule homomorphisms out of `CompletedUniversalOneForms 𝕜 B`. -/
def derivationEquivUniversalOneFormCLM :
    ContinuousLinearMap.hochschildBimoduleCocycles L R 1 ≃ₗ[𝕜]
      universalOneFormBimoduleHom L R :=
  (boundedDerivationsEquivCocyclesOne L R).symm.trans
    (boundedDerivationsEquivUniversalOneFormCLM L R hL hLR h1L h1R)

/-- Evaluating the representing bimodule map of a Hochschild `1`-cocycle `T` on `d b` recovers
`T (fun _ ↦ b)`. -/
@[simp]
theorem derivationEquivUniversalOneFormCLM_apply_d
    (T : ContinuousLinearMap.hochschildBimoduleCocycles L R 1) (b : B) :
    (derivationEquivUniversalOneFormCLM L R hL hLR h1L h1R T).1
        (CompletedUniversalOneForms.d 𝕜 B b) = T.1 (fun _ ↦ b) :=
  boundedDerivationsEquivUniversalOneFormCLM_apply_d L R hL hLR h1L h1R
    ((boundedDerivationsEquivCocyclesOne L R).symm T) b

/-- Evaluating the inverse of `derivationEquivUniversalOneFormCLM` on `f` recovers
`a ↦ f (d (a 0))`. -/
@[simp]
theorem derivationEquivUniversalOneFormCLM_symm_apply
    (f : universalOneFormBimoduleHom L R) (a : Fin 1 → B) :
    ((derivationEquivUniversalOneFormCLM L R hL hLR h1L h1R).symm f).1 a =
      f.1 (CompletedUniversalOneForms.d 𝕜 B (a 0)) := (rfl)

/-- Upper norm bound for the representing bimodule map of a bounded Hochschild `1`-cocycle. -/
theorem norm_derivationEquivUniversalOneFormCLM_le
    (T : ContinuousLinearMap.hochschildBimoduleCocycles L R 1) :
    ‖(derivationEquivUniversalOneFormCLM L R hL hLR h1L h1R T).1‖ ≤ ‖L‖ * ‖T.1‖ := by
  have hnorm : ‖((boundedDerivationsEquivCocyclesOne L R).symm T).1‖ = ‖T.1‖ := by
    have h := norm_boundedDerivationsEquivCocyclesOne L R
      ((boundedDerivationsEquivCocyclesOne L R).symm T)
    simpa using h.symm
  simpa [derivationEquivUniversalOneFormCLM, hnorm] using
    norm_boundedDerivationsEquivUniversalOneFormCLM_le L R hL hLR h1L h1R
      ((boundedDerivationsEquivCocyclesOne L R).symm T)

/-- Upper norm bound for the Hochschild `1`-cocycle associated to a bimodule map on universal
one-forms. -/
theorem norm_derivationEquivUniversalOneFormCLM_symm_le
    (f : universalOneFormBimoduleHom L R) :
    ‖((derivationEquivUniversalOneFormCLM L R hL hLR h1L h1R).symm f).1‖ ≤
      2 * ‖(1 : B)‖ * ‖f.1‖ := by
  have hnorm :
      ‖((derivationEquivUniversalOneFormCLM L R hL hLR h1L h1R).symm f).1‖ =
        ‖((boundedDerivationsEquivUniversalOneFormCLM L R hL hLR h1L h1R).symm f).1‖ :=
    norm_boundedDerivationsEquivCocyclesOne L R
      ((boundedDerivationsEquivUniversalOneFormCLM L R hL hLR h1L h1R).symm f)
  rw [hnorm]
  exact norm_boundedDerivationsEquivUniversalOneFormCLM_symm_le L R hL hLR h1L h1R f

/-- **Universal representing theorem for bounded Hochschild `1`-cocycles**: there exists a
`𝕜`-linear isomorphism between bounded Hochschild `1`-cocycles and bounded bimodule homomorphisms
out of `CompletedUniversalOneForms 𝕜 B` intertwined with `CompletedUniversalOneForms.d` and
satisfying two-sided operator norm bounds. -/
theorem derivation_equiv_universalOneFormCLM
    (hL : ∀ a b x, L (a * b) x = L a (L b x))
    (hLR : ∀ a b x, L a (R b x) = R b (L a x))
    (h1L : ∀ x, L 1 x = x) (h1R : ∀ x, R 1 x = x) :
    ∃ e : ContinuousLinearMap.hochschildBimoduleCocycles L R 1 ≃ₗ[𝕜]
        universalOneFormBimoduleHom L R,
      (∀ T b, (e T).1 (CompletedUniversalOneForms.d 𝕜 B b) = T.1 (fun _ ↦ b)) ∧
      (∀ f a, (e.symm f).1 a = f.1 (CompletedUniversalOneForms.d 𝕜 B (a 0))) ∧
      (∀ T, ‖(e T).1‖ ≤ ‖L‖ * ‖T.1‖) ∧
      (∀ f, ‖(e.symm f).1‖ ≤ 2 * ‖(1 : B)‖ * ‖f.1‖) :=
  ⟨derivationEquivUniversalOneFormCLM L R hL hLR h1L h1R,
    derivationEquivUniversalOneFormCLM_apply_d L R hL hLR h1L h1R,
    derivationEquivUniversalOneFormCLM_symm_apply L R hL hLR h1L h1R,
    norm_derivationEquivUniversalOneFormCLM_le L R hL hLR h1L h1R,
    norm_derivationEquivUniversalOneFormCLM_symm_le L R hL hLR h1L h1R⟩

end RepresentingEquiv

/-- Naturality of `boundedDerivationsEquivUniversalOneFormCLM` under bounded bimodule
intertwiners `φ : E →L[𝕜] F`. -/
theorem boundedDerivationsEquivUniversalOneFormCLM_natural
    [CompleteSpace E] [CompleteSpace F]
    {L R : B →L[𝕜] E →L[𝕜] E} {L' R' : B →L[𝕜] F →L[𝕜] F}
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hLR : ∀ a b x, L a (R b x) = R b (L a x))
    (h1L : ∀ x, L 1 x = x) (h1R : ∀ x, R 1 x = x)
    (hL' : ∀ a b y, L' (a * b) y = L' a (L' b y)) (hLR' : ∀ a b y, L' a (R' b y) = R' b (L' a y))
    (h1L' : ∀ y, L' 1 y = y) (h1R' : ∀ y, R' 1 y = y)
    (φ : E →L[𝕜] F) (hφL : ∀ a x, φ (L a x) = L' a (φ x)) (hφR : ∀ a x, φ (R a x) = R' a (φ x))
    (D : boundedDerivations L R) :
    (boundedDerivationsEquivUniversalOneFormCLM L' R' hL' hLR' h1L' h1R'
        ⟨φ.comp D.1, postcomp_mem_boundedDerivations φ hφL hφR D.2⟩).1 =
      φ.comp (boundedDerivationsEquivUniversalOneFormCLM L R hL hLR h1L h1R D).1 := by
  symm
  refine CompletedUniversalOneForms.lift_unique L' (φ.comp D.1)
    (φ.comp (boundedDerivationsEquivUniversalOneFormCLM L R hL hLR h1L h1R D).1)
    (fun a t ↦ ?_) (fun a ↦ ?_)
  · simp only [ContinuousLinearMap.comp_apply,
      (boundedDerivationsEquivUniversalOneFormCLM L R hL hLR h1L h1R D).2.1 a t, hφL]
  · simp only [ContinuousLinearMap.comp_apply,
      boundedDerivationsEquivUniversalOneFormCLM_apply_d]

/-- Naturality of `derivationEquivUniversalOneFormCLM` under bounded bimodule intertwiners
`φ : E →L[𝕜] F`. -/
theorem derivationEquivUniversalOneFormCLM_natural
    [CompleteSpace E] [CompleteSpace F]
    {L R : B →L[𝕜] E →L[𝕜] E} {L' R' : B →L[𝕜] F →L[𝕜] F}
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hLR : ∀ a b x, L a (R b x) = R b (L a x))
    (h1L : ∀ x, L 1 x = x) (h1R : ∀ x, R 1 x = x)
    (hL' : ∀ a b y, L' (a * b) y = L' a (L' b y)) (hLR' : ∀ a b y, L' a (R' b y) = R' b (L' a y))
    (h1L' : ∀ y, L' 1 y = y) (h1R' : ∀ y, R' 1 y = y)
    (φ : E →L[𝕜] F) (hφL : ∀ a x, φ (L a x) = L' a (φ x)) (hφR : ∀ a x, φ (R a x) = R' a (φ x))
    (T : ContinuousLinearMap.hochschildBimoduleCocycles L R 1) :
    (derivationEquivUniversalOneFormCLM L' R' hL' hLR' h1L' h1R'
        ⟨φ.compContinuousMultilinearMap T.1,
          postcomp_mem_hochschildCocycles_one φ hφL hφR T⟩).1 =
      φ.comp (derivationEquivUniversalOneFormCLM L R hL hLR h1L h1R T).1 := by
  have hD := boundedDerivationsEquivUniversalOneFormCLM_natural
    hL hLR h1L h1R hL' hLR' h1L' h1R' φ hφL hφR
    ((boundedDerivationsEquivCocyclesOne L R).symm T)
  have hsymm :
      ((boundedDerivationsEquivCocyclesOne L' R').symm
          ⟨φ.compContinuousMultilinearMap T.1,
            postcomp_mem_hochschildCocycles_one φ hφL hφR T⟩) =
        ⟨φ.comp ((boundedDerivationsEquivCocyclesOne L R).symm T).1,
          postcomp_mem_boundedDerivations φ hφL hφR
            ((boundedDerivationsEquivCocyclesOne L R).symm T).2⟩ :=
    Subtype.ext <| by ext b; rfl
  simpa [derivationEquivUniversalOneFormCLM, hsymm] using hD

section DualBimodule

variable [CompleteSpace 𝕜] (L R : B →L[𝕜] E →L[𝕜] E)
  (hR : ∀ a b x, R (a * b) x = R b (R a x))
  (hLR : ∀ a b x, L a (R b x) = R b (L a x))
  (h1L : ∀ x, L 1 x = x) (h1R : ∀ x, R 1 x = x)

/-- Dual-bimodule specialization of `derivationEquivUniversalOneFormCLM` for `StrongDual 𝕜 E`
equipped with `ContinuousLinearMap.dualAction R` and `ContinuousLinearMap.dualAction L`. -/
def dualDerivationEquivUniversalOneFormCLM :
    ContinuousLinearMap.hochschildBimoduleCocycles
        (ContinuousLinearMap.dualAction R) (ContinuousLinearMap.dualAction L) 1 ≃ₗ[𝕜]
      universalOneFormBimoduleHom
        (ContinuousLinearMap.dualAction R) (ContinuousLinearMap.dualAction L) :=
  derivationEquivUniversalOneFormCLM
    (ContinuousLinearMap.dualAction R) (ContinuousLinearMap.dualAction L)
    (ContinuousLinearMap.dualAction_mul_apply_of_right hR)
    (ContinuousLinearMap.dualAction_apply_dualAction_apply_comm hLR)
    (fun φ ↦ by ext x; simp [h1R]) (fun φ ↦ by ext x; simp [h1L])

/-- Evaluation of `dualDerivationEquivUniversalOneFormCLM` on universal differentials `d b`. -/
@[simp]
theorem dualDerivationEquivUniversalOneFormCLM_apply_d
    (T : ContinuousLinearMap.hochschildBimoduleCocycles
      (ContinuousLinearMap.dualAction R) (ContinuousLinearMap.dualAction L) 1) (b : B) :
    (dualDerivationEquivUniversalOneFormCLM L R hR hLR h1L h1R T).1
        (CompletedUniversalOneForms.d 𝕜 B b) = T.1 (fun _ ↦ b) :=
  derivationEquivUniversalOneFormCLM_apply_d ..

/-- Evaluation of the inverse of `dualDerivationEquivUniversalOneFormCLM`. -/
@[simp]
theorem dualDerivationEquivUniversalOneFormCLM_symm_apply
    (f : universalOneFormBimoduleHom
      (ContinuousLinearMap.dualAction R) (ContinuousLinearMap.dualAction L)) (a : Fin 1 → B) :
    ((dualDerivationEquivUniversalOneFormCLM L R hR hLR h1L h1R).symm f).1 a =
      f.1 (CompletedUniversalOneForms.d 𝕜 B (a 0)) := (rfl)

end DualBimodule

/-- Naturality of `dualDerivationEquivUniversalOneFormCLM` under the adjoint
`ContinuousLinearMap.precomp 𝕜 φ` of a bounded bimodule intertwiner `φ : E →L[𝕜] F`. -/
theorem dualDerivationEquivUniversalOneFormCLM_natural [CompleteSpace 𝕜]
    {L R : B →L[𝕜] E →L[𝕜] E} {L' R' : B →L[𝕜] F →L[𝕜] F}
    (hR : ∀ a b x, R (a * b) x = R b (R a x)) (hLR : ∀ a b x, L a (R b x) = R b (L a x))
    (h1L : ∀ x, L 1 x = x) (h1R : ∀ x, R 1 x = x)
    (hR' : ∀ a b y, R' (a * b) y = R' b (R' a y)) (hLR' : ∀ a b y, L' a (R' b y) = R' b (L' a y))
    (h1L' : ∀ y, L' 1 y = y) (h1R' : ∀ y, R' 1 y = y)
    (φ : E →L[𝕜] F) (hφL : ∀ a x, φ (L a x) = L' a (φ x)) (hφR : ∀ a x, φ (R a x) = R' a (φ x))
    (T : ContinuousLinearMap.hochschildBimoduleCocycles
      (ContinuousLinearMap.dualAction R') (ContinuousLinearMap.dualAction L') 1) :
    (dualDerivationEquivUniversalOneFormCLM L R hR hLR h1L h1R
        ⟨(ContinuousLinearMap.precomp 𝕜 φ).compContinuousMultilinearMap T.1,
          postcomp_mem_hochschildCocycles_one (ContinuousLinearMap.precomp 𝕜 φ)
            (ContinuousLinearMap.precomp_dualAction_apply hφR)
            (ContinuousLinearMap.precomp_dualAction_apply hφL) T⟩).1 =
      (ContinuousLinearMap.precomp 𝕜 φ).comp
        (dualDerivationEquivUniversalOneFormCLM L' R' hR' hLR' h1L' h1R' T).1 :=
  derivationEquivUniversalOneFormCLM_natural
    (ContinuousLinearMap.dualAction_mul_apply_of_right hR')
    (ContinuousLinearMap.dualAction_apply_dualAction_apply_comm hLR')
    (fun ψ ↦ by ext y; simp [h1R']) (fun ψ ↦ by ext y; simp [h1L'])
    (ContinuousLinearMap.dualAction_mul_apply_of_right hR)
    (ContinuousLinearMap.dualAction_apply_dualAction_apply_comm hLR)
    (fun φ' ↦ by ext x; simp [h1R]) (fun φ' ↦ by ext x; simp [h1L])
    (ContinuousLinearMap.precomp 𝕜 φ)
    (ContinuousLinearMap.precomp_dualAction_apply hφR)
    (ContinuousLinearMap.precomp_dualAction_apply hφL) T

end UniversalProperty

/-! ### Approximate diagonals, bimodule centrality bounds, and vanishing of `H¹` -/

section DerivationTensorLiftBasic

variable {𝕜 A E : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- The bounded linear map `A ⊗̂π A →L[𝕜] E` induced by `(x, y) ↦ L x (D y)`. -/
def derivationTensorLift (L : A →L[𝕜] E →L[𝕜] E) (D : A →L[𝕜] E) :
    CompletedProjectiveTensor 𝕜 A A →L[𝕜] E :=
  liftIsometry 𝕜 A A E (L.flip.comp D).flip

/-- Explicit definition of `derivationTensorLift`. -/
theorem derivationTensorLift_def (L : A →L[𝕜] E →L[𝕜] E) (D : A →L[𝕜] E) :
    derivationTensorLift L D = liftIsometry 𝕜 A A E (L.flip.comp D).flip := (rfl)

/-- Evaluation of `derivationTensorLift L D` on coerced pure projective tensors (in `simp`-normal
form). -/
@[simp]
theorem derivationTensorLift_coe_tmul (L : A →L[𝕜] E →L[𝕜] E) (D : A →L[𝕜] E) (x y : A) :
    derivationTensorLift L D
        (((⟨x ⊗ₜ[𝕜] y⟩ : ProjectiveTensor 𝕜 A A) : CompletedProjectiveTensor 𝕜 A A)) =
      L x (D y) := by
  rw [derivationTensorLift_def, liftIsometry_coe]
  simp

/-- Evaluation of `derivationTensorLift L D` on pure completed projective tensors `tmulL x y`. -/
theorem derivationTensorLift_tmul (L : A →L[𝕜] E →L[𝕜] E) (D : A →L[𝕜] E) (x y : A) :
    derivationTensorLift L D (tmulL x y) = L x (D y) := by
  rw [tmulL_apply, derivationTensorLift_coe_tmul]

/-- Operator norm bound for `derivationTensorLift L D`. -/
theorem norm_derivationTensorLift_le (L : A →L[𝕜] E →L[𝕜] E) (D : A →L[𝕜] E) :
    ‖derivationTensorLift L D‖ ≤ ‖L‖ * ‖D‖ := by
  rw [derivationTensorLift_def, LinearIsometryEquiv.norm_map, ContinuousLinearMap.opNorm_flip]
  simpa only [ContinuousLinearMap.opNorm_flip] using ContinuousLinearMap.opNorm_comp_le L.flip D

/-- Pointwise norm bound for `derivationTensorLift L D m`. -/
theorem norm_derivationTensorLift_apply_le (L : A →L[𝕜] E →L[𝕜] E) (D : A →L[𝕜] E)
    (m : CompletedProjectiveTensor 𝕜 A A) :
    ‖derivationTensorLift L D m‖ ≤ ‖L‖ * ‖D‖ * ‖m‖ :=
  ((derivationTensorLift L D).le_opNorm m).trans <|
    mul_le_mul_of_nonneg_right (norm_derivationTensorLift_le L D) (norm_nonneg m)

/-- Along any filter eventually bounded in norm by `C`, the lifted elements `Φ m` are eventually
bounded in norm by `‖L‖ * ‖D‖ * C`. -/
theorem eventually_norm_derivationTensorLift_le_of_bounded
    (L : A →L[𝕜] E →L[𝕜] E) (D : A →L[𝕜] E)
    {l : Filter (CompletedProjectiveTensor 𝕜 A A)} {C : ℝ}
    (hC : ∀ᶠ m in l, ‖m‖ ≤ C) :
    ∀ᶠ m in l, ‖derivationTensorLift L D m‖ ≤ ‖L‖ * ‖D‖ * C :=
  hC.mono fun m hm ↦ (norm_derivationTensorLift_apply_le L D m).trans <|
    mul_le_mul_of_nonneg_left hm (mul_nonneg (norm_nonneg L) (norm_nonneg D))

/-- `derivationTensorLift L D` intertwines the outer left action `mulLeft` with `L`. -/
theorem derivationTensorLift_mulLeft [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (L : A →L[𝕜] E →L[𝕜] E) (D : A →L[𝕜] E) (hL : ∀ a b x, L (a * b) x = L a (L b x))
    (a : A) (m : CompletedProjectiveTensor 𝕜 A A) :
    derivationTensorLift L D (mulLeft 𝕜 A a m) = L a (derivationTensorLift L D m) := by
  have h : derivationTensorLift L D ∘L mulLeft 𝕜 A a = L a ∘L derivationTensorLift L D := by
    apply continuousLinearMap_ext
    intro x y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mulLeft_apply_coe_tmul,
      ← tmulL_apply, ← tmulL_apply, derivationTensorLift_tmul, derivationTensorLift_tmul, hL]
  exact congrArg (fun f ↦ f m) h

end DerivationTensorLiftBasic

section ApproximateDiagonalCentrality

variable {𝕜 A E : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (L R : A →L[𝕜] E →L[𝕜] E) (D : A →L[𝕜] E)
  (hL : ∀ a b x, L (a * b) x = L a (L b x))
  (hLR : ∀ a b x, L a (R b x) = R b (L a x))
  (hD : D ∈ boundedDerivations L R)

include hL hLR hD

/-- Exact identity for `derivationTensorLift L D` applied to the outer right action `mulRight`. -/
theorem derivationTensorLift_mulRight (a : A) (m : CompletedProjectiveTensor 𝕜 A A) :
    derivationTensorLift L D (mulRight 𝕜 A a m) =
      R a (derivationTensorLift L D m) + L (mul' 𝕜 A m) (D a) := by
  have h :
      derivationTensorLift L D ∘L mulRight 𝕜 A a =
        R a ∘L derivationTensorLift L D + (L.flip (D a)) ∘L mul' 𝕜 A := by
    apply continuousLinearMap_ext
    intro x y
    rw [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, mulRight_apply_coe_tmul, mul'_coe_tmul,
      ← tmulL_apply, ← tmulL_apply, derivationTensorLift_tmul, derivationTensorLift_tmul,
      ContinuousLinearMap.flip_apply, hD y a, map_add, hL x y, hLR x a, add_comm]
  exact congrArg (fun f ↦ f m) h

/-- Exact commutator identity connecting the outer commutator `a · m - m · a` on `A ⊗̂π A` to
the bimodule commutator `L a (Φ m) - R a (Φ m)` and the multiplication term
`L (mul' 𝕜 A m) (D a)`. -/
theorem derivationTensorLift_mulLeft_sub_mulRight (a : A) (m : CompletedProjectiveTensor 𝕜 A A) :
    derivationTensorLift L D (mulLeft 𝕜 A a m - mulRight 𝕜 A a m) =
      L a (derivationTensorLift L D m) - R a (derivationTensorLift L D m) -
        L (mul' 𝕜 A m) (D a) := by
  rw [map_sub, derivationTensorLift_mulLeft L D hL a m,
    derivationTensorLift_mulRight L R D hL hLR hD a m]
  abel

/-- Quantitative bimodule centrality norm bound for the tensor lift
`Φ = derivationTensorLift L D` of a bounded derivation `D`. -/
theorem approximateDiagonal_bimoduleCentrality_bound
    (a : A) (m : CompletedProjectiveTensor 𝕜 A A) :
    ‖L a (derivationTensorLift L D m) - R a (derivationTensorLift L D m) -
        L (mul' 𝕜 A m) (D a)‖ ≤
      ‖L‖ * ‖D‖ * ‖mulLeft 𝕜 A a m - mulRight 𝕜 A a m‖ := by
  rw [← derivationTensorLift_mulLeft_sub_mulRight L R D hL hLR hD a m]
  exact norm_derivationTensorLift_apply_le L D _

/-- Along any approximate diagonal, the bimodule centrality defect
`L a (Φ m) - R a (Φ m) - L (mul' 𝕜 A m) (D a)` converges to `0`. -/
theorem tendsto_bimoduleCentrality_of_isApproximateDiagonal
    {l : Filter (CompletedProjectiveTensor 𝕜 A A)} (hdiag : IsApproximateDiagonal 𝕜 l) (a : A) :
    Tendsto
      (fun m ↦
        L a (derivationTensorLift L D m) - R a (derivationTensorLift L D m) -
          L (mul' 𝕜 A m) (D a))
      l (𝓝 0) := by
  have hcont := ((derivationTensorLift L D).continuous.tendsto 0).comp
    (hdiag.tendsto_mulLeft_sub_mulRight a)
  rw [map_zero] at hcont
  exact hcont.congr fun m ↦ derivationTensorLift_mulLeft_sub_mulRight L R D hL hLR hD a m

/-- Along any approximate diagonal, the bimodule centrality defect eventually has norm strictly
below any `ε > 0`. -/
theorem eventually_bimoduleCentrality_lt_of_isApproximateDiagonal
    {l : Filter (CompletedProjectiveTensor 𝕜 A A)} (hdiag : IsApproximateDiagonal 𝕜 l)
    (a : A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in l,
      ‖L a (derivationTensorLift L D m) - R a (derivationTensorLift L D m) -
        L (mul' 𝕜 A m) (D a)‖ < ε := by
  have ht := tendsto_bimoduleCentrality_of_isApproximateDiagonal L R D hL hLR hD hdiag a
  exact (tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually (gt_mem_nhds hε)

end ApproximateDiagonalCentrality

section UnitalDiagonalVanishing

variable {𝕜 B E : Type*} [NontriviallyNormedField 𝕜] [NormedRing B] [NormedAlgebra 𝕜 B]
  [CompleteSpace B] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Along an approximate diagonal of a unital Banach algebra, the inner derivations implemented
by `Φ m` converge pointwise to `D`. -/
theorem tendsto_innerDerivation_of_isApproximateDiagonal
    (L R : B →L[𝕜] E →L[𝕜] E) (D : B →L[𝕜] E)
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hLR : ∀ a b x, L a (R b x) = R b (L a x))
    (h1L : ∀ x, L 1 x = x) (hD : D ∈ boundedDerivations L R)
    {l : Filter (CompletedProjectiveTensor 𝕜 B B)} (hdiag : IsApproximateDiagonal 𝕜 l) (a : B) :
    Tendsto (fun m ↦ innerDerivationCLM L R (derivationTensorLift L D m) a) l (𝓝 (D a)) := by
  have h1 : Tendsto (fun m ↦ mul' 𝕜 B m) l (𝓝 1) := by
    simpa [one_mul] using hdiag.tendsto_mul_mul' 1
  have hmul : Tendsto (fun m ↦ L (mul' 𝕜 B m) (D a)) l (𝓝 (D a)) := by
    have hc : Continuous (fun b : B ↦ L b (D a)) := (L.flip (D a)).continuous
    simpa [Function.comp_def, h1L (D a)] using (hc.tendsto 1).comp h1
  have hadd :=
    (tendsto_bimoduleCentrality_of_isApproximateDiagonal L R D hL hLR hD hdiag a).add hmul
  rw [zero_add] at hadd
  refine hadd.congr fun m ↦ ?_
  simp only [innerDerivationCLM_apply]
  abel

/-- If `m` is an exact diagonal of a unital Banach algebra `B`, then every bounded derivation
into a left-unital Banach bimodule is explicitly the inner derivation implemented by
`derivationTensorLift L D m`. -/
theorem eq_innerDerivation_of_exactDiagonal
    (L R : B →L[𝕜] E →L[𝕜] E) (D : B →L[𝕜] E)
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hLR : ∀ a b x, L a (R b x) = R b (L a x))
    (h1L : ∀ x, L 1 x = x) (hD : D ∈ boundedDerivations L R)
    {m : CompletedProjectiveTensor 𝕜 B B}
    (hm : ∀ a, mulLeft 𝕜 B a m = mulRight 𝕜 B a m) (h1 : mul' 𝕜 B m = 1) :
    D = innerDerivationCLM L R (derivationTensorLift L D m) := by
  ext a
  have hcomm := derivationTensorLift_mulLeft_sub_mulRight L R D hL hLR hD a m
  rw [hm a, sub_self, map_zero, h1, h1L (D a)] at hcomm
  exact (sub_eq_zero.mp hcomm.symm).symm

/-- Existence and quantitative norm bound for an implementing element of any bounded derivation
over a unital Banach algebra admitting an exact diagonal. -/
theorem exists_innerDerivation_of_exactDiagonal
    (L R : B →L[𝕜] E →L[𝕜] E) (D : B →L[𝕜] E)
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hLR : ∀ a b x, L a (R b x) = R b (L a x))
    (h1L : ∀ x, L 1 x = x) (hD : D ∈ boundedDerivations L R)
    {m : CompletedProjectiveTensor 𝕜 B B}
    (hm : ∀ a, mulLeft 𝕜 B a m = mulRight 𝕜 B a m) (h1 : mul' 𝕜 B m = 1) :
    ∃ x : E, D = innerDerivationCLM L R x ∧ ‖x‖ ≤ ‖L‖ * ‖D‖ * ‖m‖ :=
  ⟨derivationTensorLift L D m,
    eq_innerDerivation_of_exactDiagonal L R D hL hLR h1L hD hm h1,
    norm_derivationTensorLift_apply_le L D m⟩

/-- A unital Banach algebra admitting an exact diagonal has vanishing first bounded Hochschild
cohomology in every left-unital Banach bimodule. -/
theorem subsingleton_hochschildCohomology_one_of_exactDiagonal
    (L R : B →L[𝕜] E →L[𝕜] E)
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hR : ∀ a b x, R (a * b) x = R b (R a x))
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) (h1L : ∀ x, L 1 x = x)
    {m : CompletedProjectiveTensor 𝕜 B B}
    (hm : ∀ a, mulLeft 𝕜 B a m = mulRight 𝕜 B a m) (h1 : mul' 𝕜 B m = 1) :
    Subsingleton (ContinuousLinearMap.hochschildBimoduleCohomology L R hL hR hLR 1) := by
  rw [ContinuousLinearMap.hochschildBimoduleCohomology.subsingleton_one_iff]
  intro D hD
  refine ⟨derivationTensorLift L D m, fun a ↦ ?_⟩
  exact congrArg (fun f : B →L[𝕜] E ↦ f a)
    (eq_innerDerivation_of_exactDiagonal L R D hL hLR h1L hD hm h1)

/-- If `m` is an exact diagonal of `B`, then the universal derivation
`CompletedUniversalOneForms.d 𝕜 B` is itself inner, implemented by
`m - 1 ⊗ 1 ∈ CompletedUniversalOneForms 𝕜 B`. -/
theorem universalOneForms_d_eq_innerDerivation_of_exactDiagonal
    {m : CompletedProjectiveTensor 𝕜 B B}
    (hm : ∀ a, mulLeft 𝕜 B a m = mulRight 𝕜 B a m) (h1 : mul' 𝕜 B m = 1) :
    ∃ ω : CompletedUniversalOneForms 𝕜 B,
      CompletedUniversalOneForms.d 𝕜 B =
        innerDerivationCLM
          (CompletedUniversalOneForms.leftAction 𝕜 B)
          (CompletedUniversalOneForms.rightAction 𝕜 B) ω := by
  have hmem : m - tmulL (1 : B) (1 : B) ∈ CompletedUniversalOneForms 𝕜 B := by
    change mul' 𝕜 B (m - tmulL (1 : B) (1 : B)) = 0
    rw [map_sub, h1, tmulL_apply, mul'_coe_tmul, mul_one, sub_self]
  refine ⟨⟨m - tmulL (1 : B) (1 : B), hmem⟩, ?_⟩
  ext a
  simp only [innerDerivationCLM_apply, Submodule.coe_sub, CompletedUniversalOneForms.coe_d,
    CompletedUniversalOneForms.coe_leftAction, CompletedUniversalOneForms.coe_rightAction,
    map_sub, hm a, tmulL_apply, mulLeft_apply_coe_tmul, mulRight_apply_coe_tmul, mul_one, one_mul]
  abel

end UnitalDiagonalVanishing

/-! ### Explicit exact diagonals for finite matrix and product algebras -/

section AlgEquivMatrixDiagonal

variable {𝕜 B n : Type*} [Fintype n] [DecidableEq n]
  [NontriviallyNormedField 𝕜] [NormedRing B] [NormedAlgebra 𝕜 B]

private theorem matrix_mul_single_eq_sum (A : Matrix n n 𝕜) (i k₀ : n) :
    A * Matrix.single i k₀ (1 : 𝕜) = ∑ j : n, A j i • Matrix.single j k₀ (1 : 𝕜) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single,
    Matrix.of_apply, smul_eq_mul]
  by_cases hc : c = k₀
  · subst hc; simp [Finset.sum_ite_eq', Finset.mem_univ]
  · simp [Ne.symm hc]

private theorem matrix_single_mul_eq_sum (A : Matrix n n 𝕜) (j k₀ : n) :
    Matrix.single k₀ j (1 : 𝕜) * A = ∑ i : n, A j i • Matrix.single k₀ i (1 : 𝕜) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single,
    Matrix.of_apply, smul_eq_mul]
  by_cases hr : r = k₀
  · subst hr; simp [Finset.sum_ite_eq', Finset.mem_univ]
  · simp [Ne.symm hr]

private theorem sum_matrix_single_mul_single (k₀ : n) :
    ∑ i : n, Matrix.single i k₀ (1 : 𝕜) * Matrix.single k₀ i (1 : 𝕜) = (1 : Matrix n n 𝕜) := by
  have hterm :
      ∀ i : n, Matrix.single i k₀ (1 : 𝕜) * Matrix.single k₀ i (1 : 𝕜) =
        Matrix.single i i (1 : 𝕜) := by
    intro i
    ext r c
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    by_cases hr : r = i
    · subst hr
      by_cases hc : c = r
      · subst hc; simp
      · simp [Ne.symm hc]
    · simp [Ne.symm hr]
  simp_rw [hterm]
  ext r c
  simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : ∀ i : n, ¬(i = r ∧ i = c) := fun i h ↦ hrc (h.1.symm.trans h.2)
    simp [hrc, hne]

/-- Norm-independent exact diagonal `∑ i, φ(E_{i, k₀}) ⊗ φ(E_{k₀, i})` in any unital normed
algebra `B` equipped with a `𝕜`-algebra isomorphism `φ : Matrix n n 𝕜 ≃ₐ[𝕜] B`. -/
def algEquivMatrixExactDiagonal (φ : Matrix n n 𝕜 ≃ₐ[𝕜] B) (k₀ : n) :
    CompletedProjectiveTensor 𝕜 B B :=
  ∑ i : n, tmulL (φ (Matrix.single i k₀ (1 : 𝕜))) (φ (Matrix.single k₀ i (1 : 𝕜)))

/-- Explicit sum formula for `algEquivMatrixExactDiagonal φ k₀`. -/
theorem algEquivMatrixExactDiagonal_def (φ : Matrix n n 𝕜 ≃ₐ[𝕜] B) (k₀ : n) :
    algEquivMatrixExactDiagonal φ k₀ =
      ∑ i : n, tmulL (φ (Matrix.single i k₀ (1 : 𝕜))) (φ (Matrix.single k₀ i (1 : 𝕜))) := (rfl)

/-- `algEquivMatrixExactDiagonal φ k₀` is central for the outer bimodule actions of `B`. -/
theorem mulLeft_algEquivMatrixExactDiagonal_eq_mulRight
    (φ : Matrix n n 𝕜 ≃ₐ[𝕜] B) (k₀ : n) (b : B) :
    mulLeft 𝕜 B b (algEquivMatrixExactDiagonal φ k₀) =
      mulRight 𝕜 B b (algEquivMatrixExactDiagonal φ k₀) := by
  let A : Matrix n n 𝕜 := φ.symm b
  have hb : b = φ A := (φ.apply_symm_apply b).symm
  rw [algEquivMatrixExactDiagonal_def, map_sum, map_sum]
  have hL :
      ∀ i : n,
        mulLeft 𝕜 B b
            (tmulL (φ (Matrix.single i k₀ (1 : 𝕜))) (φ (Matrix.single k₀ i (1 : 𝕜)))) =
          ∑ j : n,
            A j i • tmulL (φ (Matrix.single j k₀ (1 : 𝕜))) (φ (Matrix.single k₀ i (1 : 𝕜))) := by
    intro i
    have hmul :
        b * φ (Matrix.single i k₀ (1 : 𝕜)) =
          ∑ j : n, A j i • φ (Matrix.single j k₀ (1 : 𝕜)) := by
      rw [hb, ← map_mul, matrix_mul_single_eq_sum A i k₀, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul φ (A j i) _
    rw [tmulL_apply, mulLeft_apply_coe_tmul, ← tmulL_apply, hmul, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hR :
      ∀ j : n,
        mulRight 𝕜 B b
            (tmulL (φ (Matrix.single j k₀ (1 : 𝕜))) (φ (Matrix.single k₀ j (1 : 𝕜)))) =
          ∑ i : n,
            A j i • tmulL (φ (Matrix.single j k₀ (1 : 𝕜))) (φ (Matrix.single k₀ i (1 : 𝕜))) := by
    intro j
    have hmul :
        φ (Matrix.single k₀ j (1 : 𝕜)) * b =
          ∑ i : n, A j i • φ (Matrix.single k₀ i (1 : 𝕜)) := by
      rw [hb, ← map_mul, matrix_single_mul_eq_sum A j k₀, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul φ (A j i) _
    rw [tmulL_apply, mulRight_apply_coe_tmul, ← tmulL_apply, hmul, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  simp_rw [hL, hR]
  exact Finset.sum_comm

/-- The multiplication map `mul'` sends `algEquivMatrixExactDiagonal φ k₀` to `1`. -/
theorem mul'_algEquivMatrixExactDiagonal [CompleteSpace B]
    (φ : Matrix n n 𝕜 ≃ₐ[𝕜] B) (k₀ : n) :
    mul' 𝕜 B (algEquivMatrixExactDiagonal φ k₀) = 1 := by
  rw [algEquivMatrixExactDiagonal_def, map_sum]
  have hterm :
      ∀ i : n,
        mul' 𝕜 B (tmulL (φ (Matrix.single i k₀ (1 : 𝕜))) (φ (Matrix.single k₀ i (1 : 𝕜)))) =
          φ (Matrix.single i k₀ (1 : 𝕜) * Matrix.single k₀ i (1 : 𝕜)) := fun i ↦ by
    rw [tmulL_apply, mul'_coe_tmul, map_mul]
  simp_rw [hterm, ← map_sum, sum_matrix_single_mul_single k₀, map_one]

/-- Any unital Banach algebra isomorphic as a `𝕜`-algebra to `Matrix n n 𝕜` (for nonempty finite
`n`, witnessed by `k₀ : n`) admits an exact diagonal for arbitrary Banach algebra norms. -/
theorem algEquivMatrix_exactDiagonal_amenable [CompleteSpace B]
    (φ : Matrix n n 𝕜 ≃ₐ[𝕜] B) (k₀ : n) :
    IsApproximateDiagonal 𝕜 (pure (algEquivMatrixExactDiagonal φ k₀)) :=
  isApproximateDiagonal_pure
    (mulLeft_algEquivMatrixExactDiagonal_eq_mulRight φ k₀)
    (mul'_algEquivMatrixExactDiagonal φ k₀)

end AlgEquivMatrixDiagonal

section FiniteMatrixDiagonal

open scoped Matrix.Norms.Operator

variable (𝕜 : Type*) {n : Type*} [Fintype n] [DecidableEq n] [NontriviallyNormedField 𝕜]

/-- The explicit exact diagonal `∑ i, E_{i, k₀} ⊗ E_{k₀, i}` in the completed projective tensor
square of `Matrix n n 𝕜` (with the `ℓ∞` operator norm), parameterized by a pivot `k₀ : n`. -/
def matrixExactDiagonal (k₀ : n) :
    CompletedProjectiveTensor 𝕜 (Matrix n n 𝕜) (Matrix n n 𝕜) :=
  algEquivMatrixExactDiagonal (AlgEquiv.refl : Matrix n n 𝕜 ≃ₐ[𝕜] Matrix n n 𝕜) k₀

/-- Explicit sum formula for `matrixExactDiagonal 𝕜 k₀`. -/
theorem matrixExactDiagonal_def (k₀ : n) :
    matrixExactDiagonal 𝕜 k₀ =
      ∑ i : n, tmulL (Matrix.single i k₀ (1 : 𝕜)) (Matrix.single k₀ i (1 : 𝕜)) := (rfl)

/-- `matrixExactDiagonal 𝕜 k₀` is central for the outer bimodule actions of `Matrix n n 𝕜`. -/
theorem mulLeft_matrixExactDiagonal_eq_mulRight (k₀ : n) (A : Matrix n n 𝕜) :
    mulLeft 𝕜 (Matrix n n 𝕜) A (matrixExactDiagonal 𝕜 k₀) =
      mulRight 𝕜 (Matrix n n 𝕜) A (matrixExactDiagonal 𝕜 k₀) :=
  mulLeft_algEquivMatrixExactDiagonal_eq_mulRight
    (AlgEquiv.refl : Matrix n n 𝕜 ≃ₐ[𝕜] Matrix n n 𝕜) k₀ A

/-- The multiplication map `mul'` sends `matrixExactDiagonal 𝕜 k₀` to the identity matrix `1`. -/
theorem mul'_matrixExactDiagonal [CompleteSpace 𝕜] (k₀ : n) :
    mul' 𝕜 (Matrix n n 𝕜) (matrixExactDiagonal 𝕜 k₀) = 1 :=
  mul'_algEquivMatrixExactDiagonal
    (AlgEquiv.refl : Matrix n n 𝕜 ≃ₐ[𝕜] Matrix n n 𝕜) k₀

/-- Every finite matrix Banach algebra `Matrix n n 𝕜` (for nonempty finite `n`, witnessed by
`k₀ : n`) admits the exact diagonal `matrixExactDiagonal 𝕜 k₀` and hence is amenable via a
constant approximate diagonal. -/
theorem finiteMatrixAlgebra_exactDiagonal_amenable [CompleteSpace 𝕜] (k₀ : n) :
    IsApproximateDiagonal 𝕜 (pure (matrixExactDiagonal 𝕜 k₀)) :=
  algEquivMatrix_exactDiagonal_amenable
    (AlgEquiv.refl : Matrix n n 𝕜 ≃ₐ[𝕜] Matrix n n 𝕜) k₀

/-- Every bounded derivation from a finite matrix Banach algebra into a left-unital Banach
bimodule is inner. -/
theorem finiteMatrixAlgebra_derivation_eq_inner [CompleteSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (k₀ : n) (L R : Matrix n n 𝕜 →L[𝕜] E →L[𝕜] E) (D : Matrix n n 𝕜 →L[𝕜] E)
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hLR : ∀ a b x, L a (R b x) = R b (L a x))
    (h1L : ∀ x, L 1 x = x) (hD : D ∈ boundedDerivations L R) :
    D = innerDerivationCLM L R (derivationTensorLift L D (matrixExactDiagonal 𝕜 k₀)) :=
  eq_innerDerivation_of_exactDiagonal L R D hL hLR h1L hD
    (mulLeft_matrixExactDiagonal_eq_mulRight 𝕜 k₀) (mul'_matrixExactDiagonal 𝕜 k₀)

/-- First bounded Hochschild cohomology of `Matrix n n 𝕜` vanishes in every left-unital Banach
bimodule. -/
theorem finiteMatrixAlgebra_subsingleton_hochschildCohomology_one [CompleteSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (k₀ : n) (L R : Matrix n n 𝕜 →L[𝕜] E →L[𝕜] E)
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hR : ∀ a b x, R (a * b) x = R b (R a x))
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) (h1L : ∀ x, L 1 x = x) :
    Subsingleton (ContinuousLinearMap.hochschildBimoduleCohomology L R hL hR hLR 1) :=
  subsingleton_hochschildCohomology_one_of_exactDiagonal L R hL hR hLR h1L
    (mulLeft_matrixExactDiagonal_eq_mulRight 𝕜 k₀) (mul'_matrixExactDiagonal 𝕜 k₀)

end FiniteMatrixDiagonal

section FiniteProductDiagonal

variable (𝕜 ι : Type*) [Fintype ι] [DecidableEq ι] [NontriviallyNormedField 𝕜]

/-- The explicit exact diagonal `∑ i, eᵢ ⊗ eᵢ` in the completed projective tensor square of the
finite product Banach algebra `ι → 𝕜`. -/
def piExactDiagonal : CompletedProjectiveTensor 𝕜 (ι → 𝕜) (ι → 𝕜) :=
  ∑ i : ι, tmulL (Pi.single i (1 : 𝕜)) (Pi.single i (1 : 𝕜))

/-- Explicit sum formula for `piExactDiagonal 𝕜 ι`. -/
theorem piExactDiagonal_def :
    piExactDiagonal 𝕜 ι = ∑ i : ι, tmulL (Pi.single i (1 : 𝕜)) (Pi.single i (1 : 𝕜)) := (rfl)

private theorem pi_mul_single {α : Type*} [DecidableEq α] (f : α → 𝕜) (i : α) :
    f * Pi.single i (1 : 𝕜) = f i • Pi.single i (1 : 𝕜) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private theorem pi_single_mul {α : Type*} [DecidableEq α] (f : α → 𝕜) (i : α) :
    Pi.single i (1 : 𝕜) * f = f i • Pi.single i (1 : 𝕜) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- `piExactDiagonal 𝕜 ι` is central for the outer bimodule actions of `ι → 𝕜`. -/
theorem mulLeft_piExactDiagonal_eq_mulRight (f : ι → 𝕜) :
    mulLeft 𝕜 (ι → 𝕜) f (piExactDiagonal 𝕜 ι) = mulRight 𝕜 (ι → 𝕜) f (piExactDiagonal 𝕜 ι) := by
  rw [piExactDiagonal_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tmulL_apply, mulLeft_apply_coe_tmul, mulRight_apply_coe_tmul, ← tmulL_apply, ← tmulL_apply,
    pi_mul_single 𝕜 f i, pi_single_mul 𝕜 f i]
  simp

/-- The multiplication map `mul'` sends `piExactDiagonal 𝕜 ι` to `1`. -/
theorem mul'_piExactDiagonal [CompleteSpace 𝕜] :
    mul' 𝕜 (ι → 𝕜) (piExactDiagonal 𝕜 ι) = 1 := by
  rw [piExactDiagonal_def, map_sum]
  ext j
  simp only [Finset.sum_apply, Pi.one_apply]
  have hterm :
      ∀ i : ι,
        (mul' 𝕜 (ι → 𝕜) (tmulL (Pi.single i (1 : 𝕜)) (Pi.single i (1 : 𝕜)))) j =
          (Pi.single i (1 : 𝕜) : ι → 𝕜) j := fun i ↦ by
    rw [tmulL_apply, mul'_coe_tmul]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

/-- Every finite product Banach algebra `ι → 𝕜` admits the exact diagonal `piExactDiagonal 𝕜 ι`. -/
theorem piAlgebra_exactDiagonal_amenable [CompleteSpace 𝕜] :
    IsApproximateDiagonal 𝕜 (pure (piExactDiagonal 𝕜 ι)) :=
  isApproximateDiagonal_pure
    (mulLeft_piExactDiagonal_eq_mulRight 𝕜 ι) (mul'_piExactDiagonal 𝕜 ι)

end FiniteProductDiagonal

section FiniteProductCohomology

/-- First bounded Hochschild cohomology of `ι → 𝕜` vanishes in every left-unital Banach
bimodule. -/
theorem piAlgebra_subsingleton_hochschildCohomology_one
    (𝕜 ι : Type*) [Fintype ι] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (L R : (ι → 𝕜) →L[𝕜] E →L[𝕜] E)
    (hL : ∀ a b x, L (a * b) x = L a (L b x)) (hR : ∀ a b x, R (a * b) x = R b (R a x))
    (hLR : ∀ a b x, L a (R b x) = R b (L a x)) (h1L : ∀ x, L 1 x = x) :
    Subsingleton (ContinuousLinearMap.hochschildBimoduleCohomology L R hL hR hLR 1) := by
  classical
  exact subsingleton_hochschildCohomology_one_of_exactDiagonal L R hL hR hLR h1L
    (mulLeft_piExactDiagonal_eq_mulRight 𝕜 ι) (mul'_piExactDiagonal 𝕜 ι)

end FiniteProductCohomology

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open scoped Matrix.Norms.Operator

/-- Concrete non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: the commutator with `E_{0,1}` is
a nonzero bounded derivation that corresponds via `derivationEquivUniversalOneFormCLM` to a
nonzero bimodule homomorphism on universal one-forms, lies in `hochschildBimoduleCoboundaries`,
and `Matrix (Fin 2) (Fin 2) ℝ` admits an explicit exact diagonal. -/
private theorem matrix2_commutator_nontrivial_witness :
    let L := ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)
    let R := (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).flip
    let hL : ∀ a b x, L (a * b) x = L a (L b x) := fun a b x ↦ mul_assoc a b x
    let hLR : ∀ a b x, L a (R b x) = R b (L a x) := fun a b x ↦ (mul_assoc a x b).symm
    let h1L : ∀ x, L 1 x = x := one_mul
    let h1R : ∀ x, R 1 x = x := mul_one
    ∃ D : boundedDerivations L R,
      D.1 ≠ 0 ∧
      (derivationEquivUniversalOneFormCLM L R hL hLR h1L h1R
        (boundedDerivationsEquivCocyclesOne L R D)).1 ≠ 0 ∧
      ContinuousMultilinearMap.ofSubsingleton ℝ (Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 1) D.1 ∈
        ContinuousLinearMap.hochschildBimoduleCoboundaries L R 1 ∧
      IsApproximateDiagonal ℝ (pure (matrixExactDiagonal ℝ (0 : Fin 2))) := by
  intro L R hL hLR h1L h1R
  have hR : ∀ a b x, R (a * b) x = R b (R a x) := fun a b x ↦ (mul_assoc x a b).symm
  let e01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
  let e00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  let D : boundedDerivations L R :=
    ⟨innerDerivationCLM L R e01,
      innerDerivationCLM_mem_boundedDerivations L R hL hR hLR e01⟩
  have hDeval : D.1 e00 0 1 = 1 := by
    change (e00 * e01 - e01 * e00) 0 1 = 1
    simp [e00, e01, Matrix.mul_apply, Matrix.single]
  have hDne : D.1 ≠ 0 := by
    intro h0
    have : D.1 e00 0 1 = 0 := by simp [h0]
    linarith
  have hFne :
      (derivationEquivUniversalOneFormCLM L R hL hLR h1L h1R
        (boundedDerivationsEquivCocyclesOne L R D)).1 ≠ 0 := by
    intro h0
    have hval := derivationEquivUniversalOneFormCLM_apply_d L R hL hLR h1L h1R
      (boundedDerivationsEquivCocyclesOne L R D) e00
    rw [h0] at hval
    have hzero : D.1 e00 = 0 := by simpa using hval.symm
    have : D.1 e00 0 1 = 0 := by simp [hzero]
    linarith
  exact ⟨D, hDne, hFne, innerDerivation_mem_hochschildCoboundaries L R e01,
    finiteMatrixAlgebra_exactDiagonal_amenable ℝ (0 : Fin 2)⟩

/-- Sharpness witness for `derivation_map_one_eq_zero`: on `B = ℝ`, `E = ℝ` with unital left
action `L a x = a * x` and zero right action `R = 0`, the identity map `id` is a bounded
derivation satisfying `D 1 = 1 ≠ 0`, so right unitality `h1R` cannot be omitted. -/
private theorem nonunital_rightAction_derivation_map_one_ne_zero :
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    let R : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    (∀ a b x, L (a * b) x = L a (L b x)) ∧
    (∀ a b x, R (a * b) x = R b (R a x)) ∧
    (∀ a b x, L a (R b x) = R b (L a x)) ∧
    (∀ x, L 1 x = x) ∧
    ContinuousLinearMap.id ℝ ℝ ∈ boundedDerivations L R ∧
    ContinuousLinearMap.id ℝ ℝ 1 ≠ 0 := by
  refine ⟨fun a b x ↦ mul_assoc a b x, fun _ _ _ ↦ rfl, fun a _ _ ↦ by simp,
    fun x ↦ one_mul x, fun a b ↦ by simp, one_ne_zero⟩

/-- Sharpness witness for `derivation_map_one_eq_zero`: on `B = ℝ`, `E = ℝ` with zero left
action `L = 0` and unital right action `R a x = x * a`, the identity map `id` is a bounded
derivation satisfying `D 1 = 1 ≠ 0`, so left unitality `h1L` cannot be omitted. -/
private theorem nonunital_leftAction_derivation_map_one_ne_zero :
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let R : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).flip
    (∀ a b x, L (a * b) x = L a (L b x)) ∧
    (∀ a b x, R (a * b) x = R b (R a x)) ∧
    (∀ a b x, L a (R b x) = R b (L a x)) ∧
    (∀ x, R 1 x = x) ∧
    ContinuousLinearMap.id ℝ ℝ ∈ boundedDerivations L R ∧
    ContinuousLinearMap.id ℝ ℝ 1 ≠ 0 := by
  refine ⟨fun _ _ _ ↦ rfl, fun a b x ↦ (mul_assoc x a b).symm, fun _ _ _ ↦ by simp,
    fun x ↦ mul_one x, fun a b ↦ by simp [mul_comm], one_ne_zero⟩

end Witnesses

end PaperLib.Analysis.BanachHochschildDiagInterop

end
