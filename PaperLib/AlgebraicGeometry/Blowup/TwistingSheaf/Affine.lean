module

public import PaperLib.AlgebraicGeometry.Blowup.TwistingSheaf.ShiftDown
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import TauCeti.AlgebraicGeometry.Blowup.Exceptional

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Affine Rees Algebra `Proj`: Exceptional Ideal Sheaf and Twisting Sheaf `𝒪(1)`

For any commutative ring `R` and ideal `I : Ideal R`, polynomial division by `t` defines an
additive degree-`-1` shift operator `reesShiftDown R I : reesAlgebra I →+ reesAlgebra I`
satisfying `IsShiftDown (reesAlgebra.grade I) (reesShiftDown R I)`. Passing to `Proj`, this yields
a canonical `𝒪_{Proj R[It]}`-module monomorphism
`affineBlowupTwistingOneToUnit R I : Proj.twistingSheaf (reesAlgebra.grade I) 1 ⟶ 𝒪` whose image
ideal sheaf is `affineBlowupExceptionalIdeal R I`, giving the canonical isomorphism
`affineBlowupExceptionalSheafIsoTwistingOne R I : (affineBlowupExceptionalIdeal R I).sheaf ≅ 𝒪(1)`.

Because the Rees algebra `R[It]` is generated as an `R`-algebra by its degree-`1` homogeneous piece
(`adjoin_reesAlgebra_grade_one_eq_top`), every twisting sheaf `𝒪(n)` on `Proj R[It]` is invertible
and satisfies `[𝒪(1)] = [𝒪(-E)]`, `[𝒪(E)] = [𝒪(-1)]`, and `[𝒪(n)] = [𝒪(E)] ^ (-n)` in
`Pic(Proj R[It])` for all `n ∈ ℤ`. No Noetherian or finite-type hypotheses are assumed.

## Main declarations

* `TauCeti.AlgebraicGeometry.reesShiftDown`,
  `TauCeti.AlgebraicGeometry.isShiftDown_reesShiftDown`, and
  `TauCeti.AlgebraicGeometry.not_isShiftDown_zero_reesAlgebra_int`: polynomial division by `X` on
  `R[It]`, its `IsShiftDown` verification, and a concrete negative witness on `ℤ[2t]`.
* `TauCeti.AlgebraicGeometry.affineBlowupTwistingOneToUnit`,
  `TauCeti.AlgebraicGeometry.imageIdealSheaf_affineBlowupTwistingOneToUnit`, and
  `TauCeti.AlgebraicGeometry.affineBlowupExceptionalSheafIsoTwistingOne`: canonical monomorphism
  `𝒪(1) ⟶ 𝒪` and isomorphism `(affineBlowupExceptionalIdeal R I).sheaf ≅ 𝒪(1)` on `Proj R[It]`.
* `TauCeti.AlgebraicGeometry.adjoin_reesAlgebra_grade_one_eq_top`,
  `TauCeti.AlgebraicGeometry.affineBlowupTwistingInvertibleSheaf`,
  `TauCeti.AlgebraicGeometry.lineBundleClass_affineBlowupTwistingOne`,
  `TauCeti.AlgebraicGeometry.lineBundleClass_affineBlowupTwisting_eq_zpow_ideal`,
  `TauCeti.AlgebraicGeometry.lineBundleClass_affineBlowupDivisorLineBundle`, and
  `TauCeti.AlgebraicGeometry.lineBundleClass_affineBlowupTwisting_eq_zpow_divisor`:
  degree-one generation, invertibility, and Picard-group identities on `Proj R[It]`.
-/

public section

noncomputable section

open CategoryTheory Opposite Polynomial
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf

universe u

namespace TauCeti.AlgebraicGeometry

section AffineBlowup

variable (R : Type u) [CommRing R] (I : Ideal R)

/-- Polynomial division by `X` on `R[It] ⊆ R[X]`, sending `r t^{n+1}` to `r t^n`. -/
def reesShiftDown : reesAlgebra I →+ reesAlgebra I where
  toFun p := ⟨(p : R[X]).divX, (mem_reesAlgebra_iff I _).mpr fun n ↦ by
    rw [Polynomial.coeff_divX]
    exact Ideal.pow_le_pow_right (Nat.le_succ n) ((mem_reesAlgebra_iff I _).mp p.2 (n + 1))⟩
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by ext n; simp [Polynomial.coeff_divX])

/-- Underlying polynomial of `reesShiftDown R I p` is `(p : R[X]).divX`. -/
@[simp, grind =]
theorem coe_reesShiftDown (p : reesAlgebra I) :
    ((reesShiftDown R I p : reesAlgebra I) : R[X]) = (p : R[X]).divX := by
  rfl

private lemma X_mul_coe_reesShiftDown {i : ℕ} {p : reesAlgebra I}
    (hp : p ∈ reesAlgebra.grade I (i + 1)) :
    Polynomial.X * ((reesShiftDown R I p : reesAlgebra I) : R[X]) = (p : R[X]) := by
  obtain ⟨r, -, hpr⟩ := reesAlgebra.mem_grade_iff.mp hp
  ext n
  change (Polynomial.X * (p : R[X]).divX).coeff n = (p : R[X]).coeff n
  rw [← hpr]
  cases n with
  | zero => simp
  | succ k => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]

private lemma X_mul_cancel_poly {p q : R[X]} (h : Polynomial.X * p = Polynomial.X * q) :
    p = q := by
  ext n
  simpa [Polynomial.coeff_X_mul] using congrArg (fun f : R[X] ↦ f.coeff (n + 1)) h

/-- `reesShiftDown R I` is a multiplicative, cancellative degree-`-1` shift on
`reesAlgebra.grade I`. -/
theorem isShiftDown_reesShiftDown :
    IsShiftDown (reesAlgebra.grade I) (reesShiftDown R I) where
  map_grade {i r} hr := by
    obtain ⟨c, hc, hcr⟩ := reesAlgebra.mem_grade_iff.mp hr
    refine reesAlgebra.mem_grade_iff.mpr ⟨c, Ideal.pow_le_pow_right (Nat.le_succ i) hc, ?_⟩
    change Polynomial.monomial i c = (r : R[X]).divX
    rw [← hcr]
    ext n; simp [Polynomial.coeff_divX, Finsupp.single_apply]
  mul_shift s {j r} hr := by
    refine Subtype.ext (X_mul_cancel_poly R ?_)
    have hX : Polynomial.X * ((s * reesShiftDown R I r : reesAlgebra I) : R[X]) =
        ((s * r : reesAlgebra I) : R[X]) := by
      calc Polynomial.X * ((s * reesShiftDown R I r : reesAlgebra I) : R[X])
          = (s : R[X]) * (Polynomial.X * ((reesShiftDown R I r : reesAlgebra I) : R[X])) := by
            push_cast; ring
        _ = ((s * r : reesAlgebra I) : R[X]) := by
            rw [X_mul_coe_reesShiftDown R I hr]; push_cast; rfl
    refine hX.trans ?_
    ext n
    change ((s : R[X]) * (r : R[X])).coeff n =
      (Polynomial.X * ((s : R[X]) * (r : R[X])).divX).coeff n
    cases n with
    | zero =>
      obtain ⟨c, -, hcr⟩ := reesAlgebra.mem_grade_iff.mp hr
      simp [Polynomial.mul_coeff_zero, ← hcr]
    | succ k => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]
  mul_cancel_iff a c {i j b d} hb hd := by
    have hX {x y : reesAlgebra I} {k : ℕ} (hy : y ∈ reesAlgebra.grade I (k + 1)) :
        Polynomial.X * ((x * reesShiftDown R I y : reesAlgebra I) : R[X]) =
          ((x * y : reesAlgebra I) : R[X]) := by
      calc Polynomial.X * ((x * reesShiftDown R I y : reesAlgebra I) : R[X])
          = (x : R[X]) * (Polynomial.X * ((reesShiftDown R I y : reesAlgebra I) : R[X])) := by
            push_cast; ring
        _ = ((x * y : reesAlgebra I) : R[X]) := by
            rw [X_mul_coe_reesShiftDown R I hy]; push_cast; rfl
    exact ⟨fun h ↦ Subtype.ext <| (hX hb).symm.trans
        ((congrArg (fun p : reesAlgebra I ↦ Polynomial.X * (p : R[X])) h).trans (hX hd)),
      fun h ↦ Subtype.ext <| X_mul_cancel_poly R <|
        (hX hb).trans ((congrArg Subtype.val h).trans (hX hd).symm)⟩

private lemma reesShiftDown_monomialDegreeOne {a : R} (ha : a ∈ I) :
    reesShiftDown R I (reesAlgebra.monomialDegreeOne ha) =
      (reesAlgebra.gradeZeroEquiv I a : reesAlgebra I) := by
  refine Subtype.ext ?_
  change ((reesAlgebra.monomialDegreeOne ha : reesAlgebra I) : R[X]).divX =
    ((reesAlgebra.gradeZeroEquiv I a : reesAlgebra I) : R[X])
  rw [reesAlgebra.coe_monomialDegreeOne, reesAlgebra.coe_gradeZeroEquiv]
  ext n
  cases n with
  | zero => simp [Polynomial.coeff_divX]
  | succ k => simp [Polynomial.coeff_divX, Polynomial.coeff_monomial]

/-- The canonical `𝒪_{Proj R[It]}`-module monomorphism `𝒪(1) ⟶ 𝒪` on an affine blowup, obtained by
dividing numerators of degree-`1` local fractions by the Rees variable `t`. -/
def affineBlowupTwistingOneToUnit :
    Proj.twistingSheaf (reesAlgebra.grade I) 1 ⟶
      SheafOfModules.unit (Proj (reesAlgebra.grade I)).ringCatSheaf :=
  (isShiftDown_reesShiftDown R I).twistingOneToUnit

/-- Definitional unfolding of `affineBlowupTwistingOneToUnit`. -/
theorem affineBlowupTwistingOneToUnit_def :
    affineBlowupTwistingOneToUnit R I =
      (isShiftDown_reesShiftDown R I).twistingOneToUnit := by
  rfl

/-- `affineBlowupTwistingOneToUnit` is a monomorphism of `𝒪_{Proj R[It]}`-modules. -/
instance mono_affineBlowupTwistingOneToUnit : Mono (affineBlowupTwistingOneToUnit R I) :=
  (isShiftDown_reesShiftDown R I).mono_twistingOneToUnit

/-- The image ideal sheaf of `affineBlowupTwistingOneToUnit` is the exceptional ideal sheaf
`affineBlowupExceptionalIdeal R I`. -/
@[simp, grind =]
theorem imageIdealSheaf_affineBlowupTwistingOneToUnit :
    (affineBlowupTwistingOneToUnit R I).imageIdealSheaf = affineBlowupExceptionalIdeal R I := by
  let f (a : I) : reesAlgebra I := reesAlgebra.monomialDegreeOne a.2
  have hf (a : I) : f a ∈ reesAlgebra.grade I 1 := reesAlgebra.monomialDegreeOne_mem_grade a.2
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun a : I ↦ ⟨Proj.basicOpen (reesAlgebra.grade I) (f a),
      Proj.isAffineOpen_basicOpen _ (f a) (hf a) one_pos⟩)
    (Proj.iSup_basicOpen_eq_top _ _
      (reesAlgebra.irrelevant_eq_span_monomialDegreeOne (s := ((↑) : I → R))
        (by rw [Subtype.range_coe, Ideal.span_eq])).le) fun a ↦ ?_
  rw [Scheme.Modules.Hom.imageIdealSheaf_ideal, affineBlowupTwistingOneToUnit_def,
    (isShiftDown_reesShiftDown R I).imageIdeal_twistingOneToUnit_basicOpen (hf a),
    affineBlowupExceptionalIdeal_def, Scheme.IdealSheafData.comap_ofIdealTop,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, ← CommRingCat.hom_comp]
  let U := Proj.basicOpen (reesAlgebra.grade I) (f a)
  let e0 : CommRingCat.of R ≅ CommRingCat.of (reesAlgebra.grade I 0) :=
    (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso
  have hcomp :
      ((Proj.toSpecZero (reesAlgebra.grade I) ≫ Spec.map e0.hom).appTop ≫
        (Proj (reesAlgebra.grade I)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom =
      (Proj.awayToSection (reesAlgebra.grade I) (f a)).hom.comp
        ((HomogeneousLocalization.fromZeroRingHom (reesAlgebra.grade I) (.powers (f a))).comp
          ((reesAlgebra.gradeZeroEquiv I).toRingHom.comp (Scheme.ΓSpecIso (.of R)).hom.hom)) := by
    have h1 :
        (Proj.toSpecZero (reesAlgebra.grade I) ≫ Spec.map e0.hom).appTop ≫
          (Proj (reesAlgebra.grade I)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op =
        (Spec.map e0.hom).appTop ≫ (Proj.toSpecZero (reesAlgebra.grade I)).appLE ⊤ U le_top := by
      rw [Scheme.Hom.comp_appTop, Category.assoc]; rfl
    rw [h1, Proj.toSpecZero_appLE_basicOpen _ (hf a) one_pos]
    ext x
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality e0.hom) x
    exact congrArg (fun z ↦ (Proj.awayToSection (reesAlgebra.grade I) (f a))
      (HomogeneousLocalization.fromZeroRingHom (reesAlgebra.grade I) (.powers (f a)) z)) hnat
  rw [hcomp, ← Ideal.map_map, ← Ideal.map_map, ← Ideal.map_map]
  have hcancel : (I.map (Scheme.ΓSpecIso (.of R)).inv.hom).map (Scheme.ΓSpecIso (.of R)).hom.hom =
      I := by
    rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]
  rw [hcancel]
  let g0 := HomogeneousLocalization.fromZeroRingHom (reesAlgebra.grade I) (.powers (f a))
    (reesAlgebra.gradeZeroEquiv I a.1)
  have hshift : HomogeneousLocalization.fromZeroRingHom (reesAlgebra.grade I) (.powers (f a))
        ⟨reesShiftDown R I (f a), (isShiftDown_reesShiftDown R I).map_grade (hf a)⟩ = g0 :=
    congrArg _ (Subtype.ext (reesShiftDown_monomialDegreeOne R I a.2))
  have hspan : (I.map (reesAlgebra.gradeZeroEquiv I).toRingHom).map
        (HomogeneousLocalization.fromZeroRingHom (reesAlgebra.grade I) (.powers (f a))) =
      Ideal.span {g0} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_span_singleton]
      refine ⟨HomogeneousLocalization.Away.mk (reesAlgebra.grade I) (hf a) 1
          (reesAlgebra.monomialDegreeOne hb)
          (by simpa using reesAlgebra.monomialDegreeOne_mem_grade hb), ?_⟩
      ext1
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk]
      have hfrom (r : R) :
          (HomogeneousLocalization.fromZeroRingHom (reesAlgebra.grade I) (.powers (f a))
            ((reesAlgebra.gradeZeroEquiv I).toRingHom r)).val =
            Localization.mk (reesAlgebra.gradeZeroEquiv I r : reesAlgebra I) 1 :=
        HomogeneousLocalization.val_mk _
      have hg0 : g0.val = Localization.mk (reesAlgebra.gradeZeroEquiv I a.1 : reesAlgebra I) 1 :=
        HomogeneousLocalization.val_mk _
      rw [hfrom b, hg0, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      refine ⟨1, Subtype.ext ?_⟩
      simp only [OneMemClass.coe_one, one_mul, pow_one]
      push_cast
      simp only [reesAlgebra.coe_gradeZeroEquiv, reesAlgebra.coe_monomialDegreeOne, f,
        Polynomial.C_mul_monomial, mul_comm]
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ a.2)
  rw [hshift, hspan, Ideal.map_span, Set.image_singleton]; rfl

/-- **Affine blowup exceptional ideal sheaf and twisting sheaf isomorphism.** For every commutative
ring `R` and ideal `I : Ideal R`, there is a canonical `𝒪_{Proj R[It]}`-module isomorphism
`(affineBlowupExceptionalIdeal R I).sheaf ≅ Proj.twistingSheaf (reesAlgebra.grade I) 1`. -/
@[expose]
def affineBlowupExceptionalSheafIsoTwistingOne :
    (affineBlowupExceptionalIdeal R I).sheaf ≅ Proj.twistingSheaf (reesAlgebra.grade I) 1 :=
  eqToIso (congrArg Scheme.IdealSheafData.sheaf
      (imageIdealSheaf_affineBlowupTwistingOneToUnit R I).symm) ≪≫
    (affineBlowupTwistingOneToUnit R I).imageIdealSheafIso.symm

/-- Definitional unfolding of `affineBlowupExceptionalSheafIsoTwistingOne`. -/
theorem affineBlowupExceptionalSheafIsoTwistingOne_def :
    affineBlowupExceptionalSheafIsoTwistingOne R I =
      eqToIso (congrArg Scheme.IdealSheafData.sheaf
          (imageIdealSheaf_affineBlowupTwistingOneToUnit R I).symm) ≪≫
        (affineBlowupTwistingOneToUnit R I).imageIdealSheafIso.symm :=
  rfl

/-- Composing the inverse of `affineBlowupExceptionalSheafIsoTwistingOne` with the ideal inclusion
recovers `affineBlowupTwistingOneToUnit`. -/
@[simp]
theorem affineBlowupExceptionalSheafIsoTwistingOne_inv_sheafι :
    (affineBlowupExceptionalSheafIsoTwistingOne R I).inv ≫
        (affineBlowupExceptionalIdeal R I).sheafι =
      affineBlowupTwistingOneToUnit R I :=
  eqToIso_inv_sheafι (affineBlowupTwistingOneToUnit R I)
    (imageIdealSheaf_affineBlowupTwistingOneToUnit R I)

/-- Composing `affineBlowupExceptionalSheafIsoTwistingOne.hom` with `affineBlowupTwistingOneToUnit`
recovers the canonical ideal inclusion `(affineBlowupExceptionalIdeal R I).sheafι`. -/
@[simp]
theorem affineBlowupExceptionalSheafIsoTwistingOne_hom_twistingOneToUnit :
    (affineBlowupExceptionalSheafIsoTwistingOne R I).hom ≫
        affineBlowupTwistingOneToUnit R I =
      (affineBlowupExceptionalIdeal R I).sheafι :=
  eqToIso_hom_comp (affineBlowupTwistingOneToUnit R I)
    (imageIdealSheaf_affineBlowupTwistingOneToUnit R I)

/-- The Rees algebra `R[It]` is generated as an `R`-algebra by its degree-`1` homogeneous piece. -/
theorem adjoin_reesAlgebra_grade_one_eq_top :
    Algebra.adjoin R (reesAlgebra.grade I 1 : Set (reesAlgebra I)) = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro f -
  have hmon : ∀ (n : ℕ) (c : R) (hc : c ∈ I ^ n),
      (⟨Polynomial.monomial n c, reesAlgebra.monomial_mem.mpr hc⟩ : reesAlgebra I) ∈
        Algebra.adjoin R (reesAlgebra.grade I 1 : Set (reesAlgebra I)) := by
    intro n
    induction n with
    | zero =>
      intro c _
      have hC : (⟨Polynomial.monomial 0 c, reesAlgebra.monomial_mem.mpr (by simp)⟩ :
          reesAlgebra I) = algebraMap R (reesAlgebra I) c := by
        ext1; simp [Polynomial.monomial_zero_left]
      rw [hC]; exact Subalgebra.algebraMap_mem _ c
    | succ n ih =>
      intro c hc
      rw [pow_succ'] at hc
      have hmem {x : R} (hx : x ∈ I * I ^ n) : Polynomial.monomial (n + 1) x ∈ reesAlgebra I :=
        reesAlgebra.monomial_mem.mpr (by rwa [pow_succ'])
      refine Submodule.mul_induction_on' (C := fun x hx ↦
          (⟨Polynomial.monomial (n + 1) x, hmem hx⟩ : reesAlgebra I) ∈
            Algebra.adjoin R (reesAlgebra.grade I 1 : Set (reesAlgebra I)))
        (fun a ha b hb ↦ ?_) (fun x hx y hy ihx ihy ↦ ?_) hc
      · have hmul : (⟨Polynomial.monomial (n + 1) (a * b),
              hmem (Ideal.mul_mem_mul ha hb)⟩ : reesAlgebra I) =
            reesAlgebra.monomialDegreeOne ha *
              ⟨Polynomial.monomial n b, reesAlgebra.monomial_mem.mpr hb⟩ := by
          ext1; simp [Polynomial.monomial_mul_monomial, add_comm 1 n]
        rw [hmul]
        exact Subalgebra.mul_mem _
          (Algebra.subset_adjoin (reesAlgebra.monomialDegreeOne_mem_grade ha)) (ih b hb)
      · have hadd : (⟨Polynomial.monomial (n + 1) (x + y), hmem (add_mem hx hy)⟩ :
              reesAlgebra I) =
            ⟨Polynomial.monomial (n + 1) x, hmem hx⟩ +
              ⟨Polynomial.monomial (n + 1) y, hmem hy⟩ := by ext1; simp
        rw [hadd]; exact Subalgebra.add_mem _ ihx ihy
  have hf : f = ∑ n ∈ (f : R[X]).support,
      (⟨Polynomial.monomial n ((f : R[X]).coeff n),
        reesAlgebra.monomial_mem.mpr ((mem_reesAlgebra_iff I _).mp f.2 n)⟩ : reesAlgebra I) := by
    refine Subtype.ext ?_; push_cast; exact Polynomial.as_sum_support (f : R[X])
  rw [hf]
  exact Subalgebra.sum_mem _ fun n _ ↦ hmon n _ ((mem_reesAlgebra_iff I _).mp f.2 n)

/-- The exceptional ideal sheaf of an affine blowup is invertible. -/
instance instIsInvertibleAffineBlowupExceptionalSheaf :
    TauCeti.SheafOfModules.IsInvertible
      (R := (Proj (reesAlgebra.grade I)).ringCatSheaf)
      (affineBlowupExceptionalIdeal R I).sheaf :=
  (isEffectiveCartier_affineBlowupExceptionalIdeal (R := R) (I := I)).isInvertible_sheaf

/-- Every twisting sheaf `𝒪(n)` on an affine blowup `Proj R[It]` is invertible. -/
instance instIsInvertibleAffineBlowupTwistingSheaf (n : ℤ) :
    TauCeti.SheafOfModules.IsInvertible
      (R := (Proj (reesAlgebra.grade I)).ringCatSheaf)
      (Proj.twistingSheaf (reesAlgebra.grade I) n) :=
  Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (fun a : I ↦ reesAlgebra.monomialDegreeOne a.2)
    (fun a ↦ reesAlgebra.monomialDegreeOne_mem_grade a.2)
    (Proj.iSup_basicOpen_eq_top _ _
      (reesAlgebra.irrelevant_eq_span_monomialDegreeOne (s := ((↑) : I → R))
        (by rw [Subtype.range_coe, Ideal.span_eq])).le) n

/-- The twisting sheaf `𝒪(n)` on the affine blowup `Proj R[It]` packaged as an invertible sheaf. -/
@[expose]
def affineBlowupTwistingInvertibleSheaf (n : ℤ) :
    InvertibleSheaf (Proj (reesAlgebra.grade I)) :=
  ⟨Proj.twistingSheaf (reesAlgebra.grade I) n,
    instIsInvertibleAffineBlowupTwistingSheaf R I n⟩

/-- Definitional unfolding of `affineBlowupTwistingInvertibleSheaf`. -/
theorem affineBlowupTwistingInvertibleSheaf_def (n : ℤ) :
    affineBlowupTwistingInvertibleSheaf R I n =
      ⟨Proj.twistingSheaf (reesAlgebra.grade I) n,
        instIsInvertibleAffineBlowupTwistingSheaf R I n⟩ :=
  rfl

/-- The underlying module of `affineBlowupTwistingInvertibleSheaf R I n` is `𝒪(n)`. -/
@[simp, grind =]
theorem affineBlowupTwistingInvertibleSheaf_obj (n : ℤ) :
    (affineBlowupTwistingInvertibleSheaf R I n).obj =
      Proj.twistingSheaf (reesAlgebra.grade I) n :=
  rfl

/-- In `Pic(Proj R[It])`, `[𝒪(1)] = [𝒪(-E)]`. -/
@[simp, grind =]
theorem lineBundleClass_affineBlowupTwistingOne :
    LineBundleClass.mk (affineBlowupTwistingInvertibleSheaf R I 1) =
      LineBundleClass.mk
        (isEffectiveCartier_affineBlowupExceptionalIdeal (R := R) (I := I)).toInvertibleSheaf := by
  rw [LineBundleClass.mk_eq_mk_iff, affineBlowupTwistingInvertibleSheaf_obj,
    Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
  exact ⟨(affineBlowupExceptionalSheafIsoTwistingOne R I).symm⟩

/-- In `Pic(Proj R[It])`, `[𝒪(n)] = [𝒪(-E)] ^ n` for every `n : ℤ`. -/
theorem lineBundleClass_affineBlowupTwisting_eq_zpow_ideal (n : ℤ) :
    LineBundleClass.mk (affineBlowupTwistingInvertibleSheaf R I n) =
      LineBundleClass.mk
        (isEffectiveCartier_affineBlowupExceptionalIdeal (R := R) (I := I)).toInvertibleSheaf ^
          n := by
  have hz := Proj.lineBundleClass_twistingSheaf_eq_zpow
    (fun a : I ↦ reesAlgebra.monomialDegreeOne a.2)
    (fun a ↦ reesAlgebra.monomialDegreeOne_mem_grade a.2)
    (Proj.iSup_basicOpen_eq_top _ _
      (reesAlgebra.irrelevant_eq_span_monomialDegreeOne (s := ((↑) : I → R))
        (by rw [Subtype.range_coe, Ideal.span_eq])).le) n
  exact hz.trans (congrArg (· ^ n) (lineBundleClass_affineBlowupTwistingOne R I))

/-- In `Pic(Proj R[It])`, `[𝒪(E)] = [𝒪(-1)]`. -/
theorem lineBundleClass_affineBlowupDivisorLineBundle :
    LineBundleClass.mk
        (isEffectiveCartier_affineBlowupExceptionalIdeal (R := R) (I := I)).divisorLineBundle =
      LineBundleClass.mk (affineBlowupTwistingInvertibleSheaf R I (-1)) := by
  rw [Scheme.IdealSheafData.IsEffectiveCartier.mk_divisorLineBundle,
    lineBundleClass_affineBlowupTwisting_eq_zpow_ideal R I (-1), zpow_neg_one]

/-- In `Pic(Proj R[It])`, `[𝒪(n)] = [𝒪(E)] ^ (-n)` for every `n : ℤ`. -/
theorem lineBundleClass_affineBlowupTwisting_eq_zpow_divisor (n : ℤ) :
    LineBundleClass.mk (affineBlowupTwistingInvertibleSheaf R I n) =
      LineBundleClass.mk
        (isEffectiveCartier_affineBlowupExceptionalIdeal (R := R) (I := I)).divisorLineBundle ^
          (-n) := by
  rw [Scheme.IdealSheafData.IsEffectiveCartier.mk_divisorLineBundle, inv_zpow', neg_neg]
  exact lineBundleClass_affineBlowupTwisting_eq_zpow_ideal R I n

/-- On the nontrivial Rees algebra of `(2) ⊆ ℤ`, the zero additive map does not satisfy
`IsShiftDown`, providing a concrete negative witness complementary to
`isShiftDown_reesShiftDown`. -/
theorem not_isShiftDown_zero_reesAlgebra_int :
    ¬ IsShiftDown (reesAlgebra.grade (Ideal.span {(2 : ℤ)})) 0 := by
  intro hS
  have h2 : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span rfl
  have hr : reesAlgebra.monomialDegreeOne h2 ∈ reesAlgebra.grade (Ideal.span {(2 : ℤ)}) 1 :=
    reesAlgebra.monomialDegreeOne_mem_grade h2
  have h0 : reesAlgebra.monomialDegreeOne h2 = 0 := by
    simpa using (hS.mul_cancel_iff 1 0 hr hr).mp (by simp)
  have hcoeff := congrArg (fun p : reesAlgebra (Ideal.span {(2 : ℤ)}) ↦ (p : ℤ[X]).coeff 1) h0
  simp [reesAlgebra.coe_monomialDegreeOne] at hcoeff

end AffineBlowup

end TauCeti.AlgebraicGeometry

end
