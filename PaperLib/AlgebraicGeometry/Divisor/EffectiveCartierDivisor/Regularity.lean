/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.RegularLocus.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.RegularLocalRing.OfQuotient

/-!
# Pointwise Regularity Ascent Along Effective Cartier Divisors

On any locally Noetherian scheme `X`, if `I : X.IdealSheafData` is an effective Cartier divisor
with closed subscheme `ι : I.subscheme ⟶ X` and `y : I.subscheme` is a point whose stalk
`𝒪_{I.subscheme, y}` is a regular local ring, then the ambient stalk `𝒪_{X, ι(y)}` is also a
regular local ring; equivalently, `ι '' I.subscheme.regularLocus ⊆ X.regularLocus`. This sharpens
the global regularity ascent of `TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Regular` to a
purely pointwise statement: regularity is not required at any other point of the divisor.

We also record positive and converse-failure examples on `𝔸²_ℚ = Spec ℚ[X][Y]`: the coordinate
line `V(Y)` is nonempty and regular everywhere, ascending regularity to `𝔸²_ℚ` at every point,
whereas the double line `V(Y²)` provides a nonempty effective Cartier divisor on a regular scheme
whose closed subscheme fails to be regular (it is not even reduced). All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.Divisor.coordLineIdealSheaf`: the coordinate-line ideal sheaf
  `V(Y)` on `𝔸²_ℚ = Spec ℚ[X][Y]`.

## Main results

* `IsEffectiveCartier.isRegularLocalRing_stalk_of_isRegularLocalRing_subscheme`
  (in `PaperLib.AlgebraicGeometry.Divisor`): pointwise stalk regularity ascent from
  `I.subscheme` to `X`.
* `PaperLib.AlgebraicGeometry.Divisor.IsEffectiveCartier.image_regularLocus_subscheme_subset`:
  regular-locus image inclusion `I.subschemeι '' I.subscheme.regularLocus ⊆ X.regularLocus`.
* `IsEffectiveCartier.isRegularLocalRing_stalk_of_exists_regular_subscheme`
  (in `PaperLib.AlgebraicGeometry.Divisor`): support-point formulation of pointwise regularity
  ascent.
* `PaperLib.AlgebraicGeometry.Divisor.coordLineIdealSheaf_def`,
  `PaperLib.AlgebraicGeometry.Divisor.isEffectiveCartier_coordLineIdealSheaf`,
  `PaperLib.AlgebraicGeometry.Divisor.instNonemptySubschemeCoordLineIdealSheaf`,
  `PaperLib.AlgebraicGeometry.Divisor.isRegular_subscheme_coordLineIdealSheaf`,
  `PaperLib.AlgebraicGeometry.Divisor.isRegularLocalRing_stalk_coordLineIdealSheaf`, and
  `PaperLib.AlgebraicGeometry.Divisor.exists_effectiveCartier_on_regular_not_isRegular`:
  positive and converse-failure examples.

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Cambridge, Section 19, Theorem 19.2 and Section 14, Theorem 14.2, ISBN 978-1-139-17176-2,
  doi:10.1017/CBO9781139171762.
* [W. Bruns and J. Herzog, *Cohen-Macaulay Rings*][brunsHerzog1998] (1998), Revised ed.,
  Cambridge Studies in Advanced Mathematics 39, Cambridge University Press, Cambridge, Section 2.2,
  Theorem 2.2.5, ISBN 0-521-56674-6.
* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York, Ch. II, Section 6, ISBN 0-387-90244-9, MR463157.
* [The Stacks Project Authors, *The Stacks Project*][stacks-project] (2018),
  Tag 00NU (Lemma 10.106.7), Tag 01WQ, Tag 02IS.

## Tags

effective Cartier divisor, regular local ring, regular locus, algebraic geometry
-/

public section

open CategoryTheory TopologicalSpace
open _root_.AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry.Divisor

section PointwiseRegularityAscent

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- **Pointwise ambient regularity ascent along an effective Cartier divisor.** On a locally
Noetherian scheme `X`, if `I` is an effective Cartier divisor and `y : I.subscheme` has regular
local ring `𝒪_{I.subscheme, y}`, then the ambient local ring `𝒪_{X, I.subschemeι y}` is regular. -/
theorem IsEffectiveCartier.isRegularLocalRing_stalk_of_isRegularLocalRing_subscheme
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {y : I.subscheme}
    (hy : IsRegularLocalRing (I.subscheme.presheaf.stalk y)) :
    IsRegularLocalRing (X.presheaf.stalk (I.subschemeι y)) := by
  obtain ⟨r, hr_reg, hr_max, ⟨e⟩⟩ := hI.exists_stalk_subscheme_ringEquiv_quotient y
  have : IsRegularLocalRing (X.presheaf.stalk (I.subschemeι y) ⧸ Ideal.span {r}) :=
    IsRegularLocalRing.of_ringEquiv e
  exact TauCeti.IsRegularLocalRing.of_quotient_nonZeroDivisor
    (X.presheaf.stalk (I.subschemeι y)) hr_max
    (isLeftRegular_iff_isRegular.mp hr_reg.isLeftRegular).mem_nonZeroDivisors

/-- Regular-locus image inclusion along an effective Cartier divisor: on a locally Noetherian
scheme `X`, the image of `I.subscheme.regularLocus` under `I.subschemeι` is contained in
`X.regularLocus`. -/
theorem IsEffectiveCartier.image_regularLocus_subscheme_subset
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    I.subschemeι '' I.subscheme.regularLocus ⊆ X.regularLocus := by
  rintro _ ⟨y, hy, rfl⟩
  exact Scheme.mem_regularLocus.mpr
    (IsEffectiveCartier.isRegularLocalRing_stalk_of_isRegularLocalRing_subscheme hI
      (Scheme.mem_regularLocus.mp hy))

/-- Support-point formulation: if `x : X` lifts to a regular point `y : I.subscheme` of an
effective Cartier divisor `I` on a locally Noetherian scheme `X`, then `𝒪_{X, x}` is a regular
local ring. -/
theorem IsEffectiveCartier.isRegularLocalRing_stalk_of_exists_regular_subscheme
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {x : X}
    (h : ∃ y : I.subscheme,
      I.subschemeι y = x ∧ IsRegularLocalRing (I.subscheme.presheaf.stalk y)) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨y, rfl, hy⟩ := h
  exact IsEffectiveCartier.isRegularLocalRing_stalk_of_isRegularLocalRing_subscheme hI hy

end PointwiseRegularityAscent

section Examples

private lemma isEffectiveCartier_ofIdealTop_span_inv {A : Type*} [CommRing A] [IsDomain A]
    {f : A} (hf : f ≠ 0) :
    (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {(Scheme.ΓSpecIso (.of A)).inv f})).IsEffectiveCartier := by
  have h := Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop (𝟙 (Spec (.of A)))
    (Scheme.isSMulRegular_ΓSpecIso_inv (IsSMulRegular.of_ne_zero hf))
  simpa only [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply] using h

private noncomputable def specOfIdealTopSubschemeGlobalRingEquiv
    {A : Type*} [CommRing A] (f : A) :
    Γ((Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {(Scheme.ΓSpecIso (.of A)).inv f})).subscheme, ⊤) ≃+*
      A ⧸ Ideal.span {f} := by
  let R := CommRingCat.of A
  let I : (Spec R).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {(Scheme.ΓSpecIso R).inv f})
  let Utop : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top (Spec R)⟩
  let e₁ : Γ(I.subscheme, ⊤) ≃+* Γ(Spec R, Utop) ⧸ I.ideal Utop :=
    (I.subschemeObjIso Utop).commRingCatIsoToRingEquiv
  let eR : Γ(Spec R, Utop) ≃+* A := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  have hideal : (I.ideal Utop).map eR.toRingHom = Ideal.span {f} := by
    have hU : I.ideal Utop = Ideal.span {(Scheme.ΓSpecIso R).inv f} := by
      have htop : (homOfLE (le_top : Utop.1 ≤ ⊤)).op = 𝟙 (Opposite.op ⊤) := rfl
      rw [Scheme.IdealSheafData.ofIdealTop_ideal, htop, (Spec R).presheaf.map_id,
        CommRingCat.hom_id, Ideal.map_id]
    rw [hU, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) (eR.apply_symm_apply f)
  exact e₁.trans (Ideal.quotientEquiv _ _ eR hideal.symm)

/-- The coordinate-line ideal sheaf `V(Y)` on `𝔸²_ℚ = Spec ℚ[X][Y]`. -/
noncomputable def coordLineIdealSheaf :
    (Spec (.of (Polynomial (Polynomial ℚ)))).IdealSheafData :=
  let R := CommRingCat.of (Polynomial (Polynomial ℚ))
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {(Scheme.ΓSpecIso R).inv Polynomial.X})

/-- Definitional unfolding of `coordLineIdealSheaf`. -/
theorem coordLineIdealSheaf_def :
    coordLineIdealSheaf =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span
          {(Scheme.ΓSpecIso (.of (Polynomial (Polynomial ℚ)))).inv Polynomial.X}) := by rfl

/-- The coordinate line `V(Y) ⊆ 𝔸²_ℚ` is an effective Cartier divisor. -/
theorem isEffectiveCartier_coordLineIdealSheaf : coordLineIdealSheaf.IsEffectiveCartier := by
  rw [coordLineIdealSheaf_def]
  exact isEffectiveCartier_ofIdealTop_span_inv Polynomial.X_ne_zero

private noncomputable def coordLineGlobalRingEquiv :
    Γ(coordLineIdealSheaf.subscheme, ⊤) ≃+* Polynomial ℚ := by
  let e₁ :=
    specOfIdealTopSubschemeGlobalRingEquiv (Polynomial.X : Polynomial (Polynomial ℚ))
  let φ : Polynomial (Polynomial ℚ) →+* Polynomial ℚ := Polynomial.evalRingHom 0
  have hsurj : Function.Surjective φ := fun p ↦ ⟨Polynomial.C p, by simp [φ]⟩
  have hker : RingHom.ker φ = Ideal.span {(Polynomial.X : Polynomial (Polynomial ℚ))} := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change Polynomial.eval 0 p = 0 ↔ Polynomial.X ∣ p
    exact Polynomial.dvd_iff_isRoot.symm.trans (by simp)
  exact e₁.trans
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))

/-- The closed subscheme `V(Y) ⊆ 𝔸²_ℚ` is nonempty. -/
instance instNonemptySubschemeCoordLineIdealSheaf :
    Nonempty coordLineIdealSheaf.subscheme := by
  have hA : IsAffineOpen (⊤ : coordLineIdealSheaf.subscheme.Opens) :=
    (isAffineOpen_top (Spec (.of (Polynomial (Polynomial ℚ))))).preimage
      coordLineIdealSheaf.subschemeι
  let p : PrimeSpectrum Γ(coordLineIdealSheaf.subscheme, ⊤) :=
    PrimeSpectrum.comap coordLineGlobalRingEquiv.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
  exact ⟨hA.fromSpec p⟩

/-- The coordinate line `V(Y) ⊆ 𝔸²_ℚ` is a regular scheme. -/
theorem isRegular_subscheme_coordLineIdealSheaf :
    TauCeti.AlgebraicGeometry.IsRegular coordLineIdealSheaf.subscheme := by
  have : IsLocallyNoetherian coordLineIdealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian coordLineIdealSheaf.subschemeι
  have hA : IsAffineOpen (⊤ : coordLineIdealSheaf.subscheme.Opens) :=
    (isAffineOpen_top (Spec (.of (Polynomial (Polynomial ℚ))))).preimage
      coordLineIdealSheaf.subschemeι
  have : IsNoetherianRing Γ(coordLineIdealSheaf.subscheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, hA⟩
  have : IsRegularRing (Polynomial ℚ) := inferInstance
  have hregRing : IsRegularRing Γ(coordLineIdealSheaf.subscheme, ⊤) :=
    IsRegularRing.of_ringEquiv coordLineGlobalRingEquiv.symm
  refine ⟨fun y ↦ ?_⟩
  exact (TauCeti.AlgebraicGeometry.isRegularRing_iff_isRegularLocalRing_stalk hA).mp
    hregRing y trivial

/-- Every point `y` of the coordinate line `V(Y) ⊆ 𝔸²_ℚ` has regular stalk on `V(Y)` and
ascends to a regular stalk on `𝔸²_ℚ`. -/
theorem isRegularLocalRing_stalk_coordLineIdealSheaf
    (y : coordLineIdealSheaf.subscheme) :
    IsRegularLocalRing (coordLineIdealSheaf.subscheme.presheaf.stalk y) ∧
      IsRegularLocalRing
        ((Spec (.of (Polynomial (Polynomial ℚ)))).presheaf.stalk
          (coordLineIdealSheaf.subschemeι y)) := by
  have hy : IsRegularLocalRing (coordLineIdealSheaf.subscheme.presheaf.stalk y) :=
    isRegular_subscheme_coordLineIdealSheaf.isRegularLocalRing_stalk y
  exact ⟨hy,
    IsEffectiveCartier.isRegularLocalRing_stalk_of_isRegularLocalRing_subscheme
      isEffectiveCartier_coordLineIdealSheaf hy⟩

private theorem exists_regular_stalk_coordLineIdealSheaf :
    ∃ y : coordLineIdealSheaf.subscheme,
      IsRegularLocalRing (coordLineIdealSheaf.subscheme.presheaf.stalk y) ∧
        IsRegularLocalRing
          ((Spec (.of (Polynomial (Polynomial ℚ)))).presheaf.stalk
            (coordLineIdealSheaf.subschemeι y)) :=
  let ⟨y⟩ := instNonemptySubschemeCoordLineIdealSheaf
  ⟨y, isRegularLocalRing_stalk_coordLineIdealSheaf y⟩

/-- Converse-failure example: in every universe `u`, there exists a globally regular scheme `X`
carrying a nonempty effective Cartier divisor `I` whose closed subscheme `I.subscheme` fails to be
regular (realized by the double line `V(Y²)` on `𝔸²_ℚ`, lifted to universe `u`). -/
theorem exists_effectiveCartier_on_regular_not_isRegular :
    ∃ (X : Scheme.{u}) (_ : TauCeti.AlgebraicGeometry.IsRegular X) (I : X.IdealSheafData),
      I.IsEffectiveCartier ∧ Nonempty I.subscheme ∧
        ¬ TauCeti.AlgebraicGeometry.IsRegular I.subscheme := by
  let A := ULift.{u} (Polynomial (Polynomial ℚ))
  let eU : A ≃+* Polynomial (Polynomial ℚ) := ULift.ringEquiv
  have : IsDomain A := eU.toMulEquiv.isDomain _
  have : IsNoetherianRing A := isNoetherianRing_of_ringEquiv _ eU.symm
  have : IsRegularRing (Polynomial (Polynomial ℚ)) := inferInstance
  have : IsRegularRing A := IsRegularRing.of_ringEquiv eU.symm
  let R : CommRingCat.{u} := CommRingCat.of A
  let X : Scheme.{u} := Spec R
  let f₀ : Polynomial (Polynomial ℚ) := Polynomial.X ^ 2
  let f : A := eU.symm f₀
  let I : X.IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {(Scheme.ΓSpecIso R).inv f})
  -- Step 1: `V(Y²)` is an effective Cartier divisor because `Y² ≠ 0` in the domain `ℚ[X][Y]`.
  have hf : f ≠ 0 := eU.symm.map_ne_zero_iff.mpr (pow_ne_zero 2 Polynomial.X_ne_zero)
  have hI : I.IsEffectiveCartier := isEffectiveCartier_ofIdealTop_span_inv hf
  have hA : IsAffineOpen (⊤ : I.subscheme.Opens) :=
    (isAffineOpen_top X).preimage I.subschemeι
  have hmap : (Ideal.span {f}).map eU.toRingHom = Ideal.span {f₀} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) (eU.apply_symm_apply f₀)
  let eQ : Γ(I.subscheme, ⊤) ≃+* Polynomial (Polynomial ℚ) ⧸ Ideal.span {f₀} :=
    (specOfIdealTopSubschemeGlobalRingEquiv f).trans (Ideal.quotientEquiv _ _ eU hmap.symm)
  -- Step 2: `V(Y²)` is nonempty because `(Y²)` is a proper ideal of `ℚ[X][Y]`.
  have hne : Nonempty I.subscheme := by
    have htop : Ideal.span {f₀} ≠ (⊤ : Ideal (Polynomial (Polynomial ℚ))) := by
      intro h
      have hu : IsUnit f₀ := Ideal.span_singleton_eq_top.mp h
      have hc : IsUnit (Polynomial.eval 0 f₀) := hu.map (Polynomial.evalRingHom 0)
      simp [f₀] at hc
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
    have : m.IsPrime := hm.isPrime
    let q' : PrimeSpectrum (Polynomial (Polynomial ℚ) ⧸ Ideal.span {f₀}) :=
      ⟨m.map (Ideal.Quotient.mk (Ideal.span {f₀})),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]
          exact hle)⟩
    exact ⟨hA.fromSpec (PrimeSpectrum.comap eQ.toRingHom q')⟩
  -- Step 3: `V(Y²)` is not regular because `ℚ[X][Y]/(Y²)` has the nonzero nilpotent class `Y`.
  have hnotreg : ¬ TauCeti.AlgebraicGeometry.IsRegular I.subscheme := by
    intro hreg
    have : IsRegularRing Γ(I.subscheme, ⊤) := hreg.component_regular ⟨⊤, hA⟩
    have hregQ : IsRegularRing (Polynomial (Polynomial ℚ) ⧸ Ideal.span {f₀}) :=
      IsRegularRing.of_ringEquiv eQ
    have hred : _root_.IsReduced (Polynomial (Polynomial ℚ) ⧸ Ideal.span {f₀}) :=
      @TauCeti.IsRegularRing.isReduced _ _ hregQ
    let xbar : Polynomial (Polynomial ℚ) ⧸ Ideal.span {f₀} :=
      Ideal.Quotient.mk (Ideal.span {f₀}) Polynomial.X
    have hxsq : xbar ^ 2 = 0 := by
      change Ideal.Quotient.mk (Ideal.span {f₀}) (Polynomial.X ^ 2) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f₀)
    have hx0 : xbar = 0 := hred.eq_zero xbar ⟨2, hxsq⟩
    have hdvd : Polynomial.X ^ 2 ∣ (Polynomial.X : Polynomial (Polynomial ℚ)) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx0)
    obtain ⟨q, hq⟩ := hdvd
    have hdeg := congrArg Polynomial.natDegree hq
    have hq0 : q ≠ 0 := fun hq0 ↦ by
      simp [hq0] at hq
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hq0,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
    omega
  exact ⟨X, inferInstance, I, hI, hne, hnotreg⟩

end Examples

end PaperLib.AlgebraicGeometry.Divisor
