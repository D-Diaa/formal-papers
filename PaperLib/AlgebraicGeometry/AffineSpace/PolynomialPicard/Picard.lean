module

public import PaperLib.AlgebraicGeometry.AffineSpace.Basic
public import PaperLib.AlgebraicGeometry.Picard.Affine
public import PaperLib.RingTheory.DedekindDomain.ClassGroup.Picard

import PaperLib.AlgebraicGeometry.AffineSpace.PolynomialPicard.ClassGroup

/-!
# Ring and Affine Scheme `𝔸^I`-Homotopy Invariance of Picard Groups and `ℤ[√-5]` Witnesses

Building on algebraic `𝔸^I`-homotopy invariance of ideal class groups
(`PaperLib.AlgebraicGeometry.AffineSpace.PolynomialPicard.ClassGroup`), we establish
multiplicative group isomorphisms `CommRing.Pic R ≃* CommRing.Pic R[X]`,
`CommRing.Pic R ≃* CommRing.Pic (MvPolynomial I R)`, and
`LineBundleClass (Spec (.of R)) ≃* LineBundleClass 𝔸(n; Spec (.of R))` over any integrally closed
domain `R` and arbitrary index type, retracted by evaluation at any tuple `v` or coordinate section
`coordSection v`, together with nontrivial order-`2` witnesses over `ℤ[√-5]`.

## Main declarations

* `CommRing.Pic.bijective_mapAlgebra_polynomial`, `CommRing.Pic.polynomialMulEquiv`,
  `CommRing.Pic.mapRingHom_evalRingHom_eq_polynomialMulEquiv_symm`
* `CommRing.Pic.bijective_mapAlgebra_mvPolynomial`, `CommRing.Pic.mvPolynomialMulEquiv`,
  `CommRing.Pic.mapRingHom_eval_eq_mvPolynomialMulEquiv_symm`
* `AlgebraicGeometry.AffineSpace.bijective_pullbackHom_over_spec`,
  `AlgebraicGeometry.AffineSpace.specPicardMulEquiv`,
  `AlgebraicGeometry.AffineSpace.pullbackHom_coordSection_spec_eq_symm`
* `QuadraticAlgebra.instIsIntegrallyClosedNegFive`,
  `ClassGroup.natCard_mvPolynomial_quadraticAlgebra_neg_five`,
  `CommRing.Pic.natCard_mvPolynomial_quadraticAlgebra_neg_five`,
  `CommRing.Pic.instNontrivialMvPolynomialZsqrtdNegFive`,
  `AlgebraicGeometry.AffineSpace.natCard_lineBundleClass_spec_quadraticAlgebra_neg_five`,
  `AlgebraicGeometry.AffineSpace.instNontrivialLineBundleClassSpecQuadraticAlgebraNegFive`
-/

public section

open scoped Polynomial
open CategoryTheory TauCeti TauCeti.AlgebraicGeometry PaperLib.AlgebraicGeometry.AffineSpace

private lemma pic_retract_leftInverse {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (ev : A →+* R) (hev : ev.comp (algebraMap R A) = RingHom.id R) :
    Function.LeftInverse (CommRing.Pic.mapRingHom ev) (CommRing.Pic.mapAlgebra R A) := fun m ↦ by
  rw [← CommRing.Pic.mapRingHom_algebraMap, CommRing.Pic.mapRingHom_mapRingHom, hev,
    CommRing.Pic.mapRingHom_id_apply]

namespace CommRing.Pic

universe u v

section Univariate

variable (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

/-- Over any integrally closed domain `R`, scalar extension `CommRing.Pic.mapAlgebra R R[X]` on
ring Picard groups is bijective. -/
theorem bijective_mapAlgebra_polynomial :
    Function.Bijective (CommRing.Pic.mapAlgebra R R[X]) := by
  have hcomp : (CommRing.Pic.mapAlgebra R R[X] : CommRing.Pic R → _) =
      ClassGroup.equivPic R[X] ∘ ClassGroup.extendedHom R R[X] ∘
        (ClassGroup.equivPic R).symm := funext fun m ↦ by
    dsimp only [Function.comp_apply]
    conv_lhs => rw [← (ClassGroup.equivPic R).apply_symm_apply m]
    exact PaperLib.ClassGroup.mapAlgebra_equivPic _
  exact hcomp ▸ (ClassGroup.equivPic R[X]).bijective.comp
    ((ClassGroup.extendedHom_polynomial_bijective R).comp (ClassGroup.equivPic R).symm.bijective)

/-- Canonical multiplicative group isomorphism `CommRing.Pic R ≃* CommRing.Pic R[X]` over an
integrally closed domain `R`, with inverse induced by evaluation at `0`. -/
noncomputable def polynomialMulEquiv : CommRing.Pic R ≃* CommRing.Pic R[X] where
  toFun := CommRing.Pic.mapAlgebra R R[X]
  invFun := CommRing.Pic.mapRingHom (Polynomial.evalRingHom (0 : R))
  left_inv := pic_retract_leftInverse (Polynomial.evalRingHom (0 : R)) (by ext r; simp)
  right_inv := (pic_retract_leftInverse (Polynomial.evalRingHom (0 : R))
    (by ext r; simp)).rightInverse_of_surjective (bijective_mapAlgebra_polynomial R).2
  map_mul' := map_mul (CommRing.Pic.mapAlgebra R R[X])

theorem polynomialMulEquiv_def :
    (polynomialMulEquiv R).toMonoidHom = CommRing.Pic.mapAlgebra R R[X] := by rfl

@[simp, grind =] theorem polynomialMulEquiv_apply (m : CommRing.Pic R) :
    polynomialMulEquiv R m = CommRing.Pic.mapAlgebra R R[X] m := by rfl

@[simp, grind =] theorem polynomialMulEquiv_symm_apply (m : CommRing.Pic R[X]) :
    (polynomialMulEquiv R).symm m =
      CommRing.Pic.mapRingHom (Polynomial.evalRingHom (0 : R)) m := by rfl

variable {R} in
/-- Evaluation at any `a : R` induces the inverse `(CommRing.Pic.polynomialMulEquiv R).symm` on
ring Picard groups. -/
theorem mapRingHom_evalRingHom_eq_polynomialMulEquiv_symm (a : R) :
    CommRing.Pic.mapRingHom (Polynomial.evalRingHom a) =
      (polynomialMulEquiv R).symm.toMonoidHom := by
  ext m : 1; obtain ⟨m₀, rfl⟩ := (polynomialMulEquiv R).surjective m
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, polynomialMulEquiv_apply]
  exact pic_retract_leftInverse (Polynomial.evalRingHom a) (by ext r; simp) m₀

end Univariate

section Multivariate

variable (I : Type v) (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

/-- Over any integrally closed domain `R` and arbitrary index type `I`, scalar extension
`CommRing.Pic.mapAlgebra R (MvPolynomial I R)` on ring Picard groups is bijective. -/
theorem bijective_mapAlgebra_mvPolynomial :
    Function.Bijective (CommRing.Pic.mapAlgebra R (MvPolynomial I R)) := by
  have hcomp : (CommRing.Pic.mapAlgebra R (MvPolynomial I R) : CommRing.Pic R → _) =
      ClassGroup.equivPic (MvPolynomial I R) ∘ ClassGroup.extendedHom R (MvPolynomial I R) ∘
        (ClassGroup.equivPic R).symm := funext fun m ↦ by
    dsimp only [Function.comp_apply]
    conv_lhs => rw [← (ClassGroup.equivPic R).apply_symm_apply m]
    exact PaperLib.ClassGroup.mapAlgebra_equivPic _
  exact hcomp ▸ (ClassGroup.equivPic (MvPolynomial I R)).bijective.comp
    ((ClassGroup.extendedHom_mvPolynomial_bijective I R).comp
      (ClassGroup.equivPic R).symm.bijective)

/-- Canonical multiplicative group isomorphism
`CommRing.Pic R ≃* CommRing.Pic (MvPolynomial I R)` over an integrally closed domain `R` for any
index type `I`, with inverse induced by constant-term evaluation `MvPolynomial.constantCoeff`. -/
noncomputable def mvPolynomialMulEquiv :
    CommRing.Pic R ≃* CommRing.Pic (MvPolynomial I R) where
  toFun := CommRing.Pic.mapAlgebra R (MvPolynomial I R)
  invFun := CommRing.Pic.mapRingHom (MvPolynomial.constantCoeff : MvPolynomial I R →+* R)
  left_inv := pic_retract_leftInverse
    (MvPolynomial.constantCoeff : MvPolynomial I R →+* R) (by ext r; simp)
  right_inv := (pic_retract_leftInverse
    (MvPolynomial.constantCoeff : MvPolynomial I R →+* R) (by ext r; simp))
      |>.rightInverse_of_surjective (bijective_mapAlgebra_mvPolynomial I R).2
  map_mul' := map_mul (CommRing.Pic.mapAlgebra R (MvPolynomial I R))

theorem mvPolynomialMulEquiv_def :
    (mvPolynomialMulEquiv I R).toMonoidHom = CommRing.Pic.mapAlgebra R (MvPolynomial I R) := by rfl

@[simp, grind =] theorem mvPolynomialMulEquiv_apply (m : CommRing.Pic R) :
    mvPolynomialMulEquiv I R m = CommRing.Pic.mapAlgebra R (MvPolynomial I R) m := by rfl

@[simp, grind =] theorem mvPolynomialMulEquiv_symm_apply (m : CommRing.Pic (MvPolynomial I R)) :
    (mvPolynomialMulEquiv I R).symm m =
      CommRing.Pic.mapRingHom (MvPolynomial.constantCoeff : MvPolynomial I R →+* R) m := by rfl

variable {I R} in
/-- Evaluation `MvPolynomial.eval v` at any tuple `v : I → R` induces the inverse
`(CommRing.Pic.mvPolynomialMulEquiv I R).symm` on ring Picard groups. -/
theorem mapRingHom_eval_eq_mvPolynomialMulEquiv_symm (v : I → R) :
    CommRing.Pic.mapRingHom (MvPolynomial.eval v) =
      (mvPolynomialMulEquiv I R).symm.toMonoidHom := by
  ext m : 1; obtain ⟨m₀, rfl⟩ := (mvPolynomialMulEquiv I R).surjective m
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, mvPolynomialMulEquiv_apply]
  exact pic_retract_leftInverse (MvPolynomial.eval v) (by ext r; simp) m₀

variable {I R} in
@[simp] theorem mapRingHom_eval_apply (v : I → R) (m : CommRing.Pic (MvPolynomial I R)) :
    CommRing.Pic.mapRingHom (MvPolynomial.eval v) m =
      CommRing.Pic.mapRingHom (MvPolynomial.constantCoeff : MvPolynomial I R →+* R) m := by
  rw [← mvPolynomialMulEquiv_symm_apply]
  exact DFunLike.congr_fun (mapRingHom_eval_eq_mvPolynomialMulEquiv_symm v) m

end Multivariate

end CommRing.Pic

namespace AlgebraicGeometry.AffineSpace

universe u

section AffineSpec

variable (n : Type u) (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

/-- Over an affine normal domain `Spec (.of R)`, line-bundle pullback along the structure
projection `𝔸(n; Spec (.of R)) ↘ Spec (.of R)` is bijective for every index type `n : Type u`. -/
theorem bijective_pullbackHom_over_spec :
    Function.Bijective (LineBundleClass.pullbackHom (𝔸(n; Spec (.of R)) ↘ Spec (.of R))) := by
  let e_spec : LineBundleClass 𝔸(n; Spec (.of R)) ≃*
      LineBundleClass (Spec (.of (MvPolynomial n R))) :=
    { toFun := LineBundleClass.pullbackHom (SpecIso n (.of R)).inv
      invFun := LineBundleClass.pullbackHom (SpecIso n (.of R)).hom
      left_inv a := by
        rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
          LineBundleClass.pullback_comp, Iso.hom_inv_id, LineBundleClass.pullback_id]
      right_inv b := by
        rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
          LineBundleClass.pullback_comp, Iso.inv_hom_id, LineBundleClass.pullback_id]
      map_mul' := map_mul _ }
  have hcomp : e_spec ∘ LineBundleClass.pullbackHom (𝔸(n; Spec (.of R)) ↘ Spec (.of R)) =
      specPicMulEquiv (.of (MvPolynomial n R)) ∘
        CommRing.Pic.mapAlgebra R (MvPolynomial n R) ∘
          (specPicMulEquiv (.of R)).symm := funext fun a ↦ by
    dsimp only [Function.comp_apply, e_spec, MulEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_comp, SpecIso_inv_over]
    conv_lhs => rw [← (specPicMulEquiv (.of R)).apply_symm_apply a]
    rw [pullback_specPicMulEquiv, CommRingCat.hom_ofHom,
      ← MvPolynomial.algebraMap_eq, CommRing.Pic.mapRingHom_algebraMap]
  have hbij : Function.Bijective (e_spec ∘
      LineBundleClass.pullbackHom (𝔸(n; Spec (.of R)) ↘ Spec (.of R))) :=
    hcomp ▸ (specPicMulEquiv (.of (MvPolynomial n R))).bijective.comp
      ((CommRing.Pic.bijective_mapAlgebra_mvPolynomial n R).comp
        (specPicMulEquiv (.of R)).symm.bijective)
  exact e_spec.bijective.of_comp_iff' _ |>.mp hbij

/-- Canonical multiplicative group isomorphism
`LineBundleClass (Spec (.of R)) ≃* LineBundleClass 𝔸(n; Spec (.of R))` over an integrally closed
domain `R`, induced by pullback along `𝔸(n; Spec (.of R)) ↘ Spec (.of R)` with inverse induced by
pullback along `zeroSection n (Spec (.of R))`. -/
noncomputable def specPicardMulEquiv :
    LineBundleClass (Spec (.of R)) ≃* LineBundleClass 𝔸(n; Spec (.of R)) where
  toFun := LineBundleClass.pullbackHom (𝔸(n; Spec (.of R)) ↘ Spec (.of R))
  invFun := LineBundleClass.pullbackHom (zeroSection n (Spec (.of R)))
  left_inv a := by
    rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_comp, zeroSection_over, LineBundleClass.pullback_id]
  right_inv := Function.LeftInverse.rightInverse_of_surjective
    (fun a ↦ by
      rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullback_comp, zeroSection_over, LineBundleClass.pullback_id])
    (bijective_pullbackHom_over_spec n R).2
  map_mul' := map_mul _

theorem specPicardMulEquiv_def :
    (specPicardMulEquiv n R).toMonoidHom =
      LineBundleClass.pullbackHom (𝔸(n; Spec (.of R)) ↘ Spec (.of R)) := by rfl

@[simp, grind =] theorem specPicardMulEquiv_apply (a : LineBundleClass (Spec (.of R))) :
    specPicardMulEquiv n R a =
      LineBundleClass.pullback (𝔸(n; Spec (.of R)) ↘ Spec (.of R)) a := by
  change LineBundleClass.pullbackHom (𝔸(n; Spec (.of R)) ↘ Spec (.of R)) a = _
  rw [LineBundleClass.pullbackHom_apply]

@[simp, grind =] theorem specPicardMulEquiv_symm_apply (b : LineBundleClass 𝔸(n; Spec (.of R))) :
    (specPicardMulEquiv n R).symm b =
      LineBundleClass.pullback (zeroSection n (Spec (.of R))) b := by
  change LineBundleClass.pullbackHom (zeroSection n (Spec (.of R))) b = _
  rw [LineBundleClass.pullbackHom_apply]

variable {n R} in
/-- Pulling back line-bundle classes along any coordinate section
`coordSection v : Spec (.of R) ⟶ 𝔸(n; Spec (.of R))` coincides with
`(specPicardMulEquiv n R).symm`. -/
theorem pullbackHom_coordSection_spec_eq_symm (v : n → Γ(Spec (.of R), ⊤)) :
    LineBundleClass.pullbackHom (coordSection v) = (specPicardMulEquiv n R).symm.toMonoidHom := by
  ext b : 1; obtain ⟨a, rfl⟩ := (specPicardMulEquiv n R).surjective b
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, specPicardMulEquiv_apply,
    LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, coordSection_over,
    LineBundleClass.pullback_id]

variable {n R} in
@[simp] theorem pullback_coordSection_spec_apply (v : n → Γ(Spec (.of R), ⊤))
    (b : LineBundleClass 𝔸(n; Spec (.of R))) :
    LineBundleClass.pullback (coordSection v) b =
      LineBundleClass.pullback (zeroSection n (Spec (.of R))) b := by
  rw [← LineBundleClass.pullbackHom_apply, ← specPicardMulEquiv_symm_apply]
  exact DFunLike.congr_fun (pullbackHom_coordSection_spec_eq_symm v) b

end AffineSpec

end AlgebraicGeometry.AffineSpace

section SqrtNegFiveWitnesses

/-- `QuadraticAlgebra ℤ (-5) 0` (`ℤ[√-5]`) is integrally closed. -/
instance QuadraticAlgebra.instIsIntegrallyClosedNegFive :
    IsIntegrallyClosed (QuadraticAlgebra ℤ (-5) 0) := by
  have hsf : Squarefree (-5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
  exact IsIntegrallyClosed.of_equiv
    (QuadraticAlgebra.ringOfIntegersEquiv hsf (by decide)).toRingEquiv

namespace ClassGroup

/-- Over `ℤ[√-5] = QuadraticAlgebra ℤ (-5) 0` and any index type `I`, the ideal class group of
`MvPolynomial I (QuadraticAlgebra ℤ (-5) 0)` has order `2`. -/
theorem natCard_mvPolynomial_quadraticAlgebra_neg_five (I : Type*) :
    Nat.card (ClassGroup (MvPolynomial I (QuadraticAlgebra ℤ (-5) 0))) = 2 :=
  (Nat.card_congr
    (ClassGroup.mvPolynomialMulEquiv I (QuadraticAlgebra ℤ (-5) 0)).symm.toEquiv).trans
    TauCeti.NumberField.SqrtNegFive.natCard_classGroup_eq_two

/-- `ClassGroup (MvPolynomial I (QuadraticAlgebra ℤ (-5) 0))` is nontrivial for every index type
`I`. -/
instance instNontrivialMvPolynomialQuadraticAlgebraNegFive (I : Type*) :
    Nontrivial (ClassGroup (MvPolynomial I (QuadraticAlgebra ℤ (-5) 0))) :=
  (ClassGroup.mvPolynomialMulEquiv I (QuadraticAlgebra ℤ (-5) 0)).symm.toEquiv.nontrivial

end ClassGroup

namespace CommRing.Pic

/-- Over `ℤ[√-5] = QuadraticAlgebra ℤ (-5) 0` and any index type `I`, the Picard group of
`MvPolynomial I (QuadraticAlgebra ℤ (-5) 0)` has order `2`. -/
theorem natCard_mvPolynomial_quadraticAlgebra_neg_five (I : Type*) :
    Nat.card (CommRing.Pic (MvPolynomial I (QuadraticAlgebra ℤ (-5) 0))) = 2 :=
  (Nat.card_congr
    (CommRing.Pic.mvPolynomialMulEquiv I (QuadraticAlgebra ℤ (-5) 0)).symm.toEquiv).trans
    PaperLib.CommRing.Pic.natCard_quadraticAlgebra_neg_five

/-- `CommRing.Pic (MvPolynomial I (QuadraticAlgebra ℤ (-5) 0))` is nontrivial for every index type
`I`. -/
instance instNontrivialMvPolynomialQuadraticAlgebraNegFive (I : Type*) :
    Nontrivial (CommRing.Pic (MvPolynomial I (QuadraticAlgebra ℤ (-5) 0))) :=
  (CommRing.Pic.mvPolynomialMulEquiv I (QuadraticAlgebra ℤ (-5) 0)).symm.toEquiv.nontrivial

/-- `CommRing.Pic (MvPolynomial I (Zsqrtd (-5)))` is nontrivial for every index type `I`. -/
noncomputable instance instNontrivialMvPolynomialZsqrtdNegFive (I : Type*) :
    Nontrivial (CommRing.Pic (MvPolynomial I (Zsqrtd (-5)))) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (CommRing.Pic (Zsqrtd (-5)))
  refine ⟨⟨CommRing.Pic.mapAlgebra (Zsqrtd (-5)) (MvPolynomial I (Zsqrtd (-5))) x,
    CommRing.Pic.mapAlgebra (Zsqrtd (-5)) (MvPolynomial I (Zsqrtd (-5))) y, fun h ↦ hxy ?_⟩⟩
  exact (pic_retract_leftInverse
    (MvPolynomial.constantCoeff : MvPolynomial I (Zsqrtd (-5)) →+* Zsqrtd (-5))
    (RingHom.ext fun r ↦ by simp)).injective h

end CommRing.Pic

namespace AlgebraicGeometry.AffineSpace

/-- Over the Dedekind domain `ℤ[√-5] = QuadraticAlgebra ℤ (-5) 0` and any index type `n : Type`,
the Picard group `LineBundleClass 𝔸(n; Spec (.of (QuadraticAlgebra ℤ (-5) 0)))` has order `2`. -/
theorem natCard_lineBundleClass_spec_quadraticAlgebra_neg_five (n : Type) :
    Nat.card (LineBundleClass 𝔸(n; Spec (.of (QuadraticAlgebra ℤ (-5) 0)))) = 2 :=
  (Nat.card_congr
    (specPicardMulEquiv n (QuadraticAlgebra ℤ (-5) 0)).symm.toEquiv).trans <|
    (Nat.card_congr (specPicMulEquiv (.of (QuadraticAlgebra ℤ (-5) 0))).symm.toEquiv).trans
      PaperLib.CommRing.Pic.natCard_quadraticAlgebra_neg_five

/-- `LineBundleClass 𝔸(n; Spec (.of (QuadraticAlgebra ℤ (-5) 0)))` is nontrivial for every index
type `n : Type`. -/
instance instNontrivialLineBundleClassSpecQuadraticAlgebraNegFive (n : Type) :
    Nontrivial (LineBundleClass 𝔸(n; Spec (.of (QuadraticAlgebra ℤ (-5) 0)))) :=
  (specPicardMulEquiv n (QuadraticAlgebra ℤ (-5) 0)).symm.toEquiv.trans
    (specPicMulEquiv (.of (QuadraticAlgebra ℤ (-5) 0))).symm.toEquiv |>.nontrivial

end AlgebraicGeometry.AffineSpace

end SqrtNegFiveWitnesses

end
