module

public import PaperLib.AlgebraicGeometry.Curves.ArithmeticCurve.VerticalDivisor
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Localization
public import PaperLib.AlgebraicGeometry.Scheme.SpecialFiber.NumericalType
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Picard.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Weight

/-!
# Special-Fiber Numerical Types and Vertical-Horizontal Multidegree Specialization

On a proper, flat, regular, Noetherian integral scheme `toBase : X ⟶ Spec (.of R)` of coheight at
most two over a one-dimensional local ring `(R, (π))` (`π` regular, `toBase η_X ≠ closedPoint R`),
the special-fiber components `C_i = closure {i}` carry reduced `ResidueField R`-structures,
multiplicities `m_i ≥ 1`, constant-field weights `w_i ≥ 1`, genera `g_i`, and intersection matrix
`A`.

Defines `closureComponentGenus`, `HasFiniteSpecialFiberCohomology`, and multidegree specialization
homomorphisms on `Additive (LineBundleClass X)`, `SchemeWeilDivisor X`, and
`(WeilDivisor.OrderSystem.ofScheme X).ClassGroup` valued in the canonical
`PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType` from
`PaperLib.AlgebraicGeometry.Scheme.SpecialFiber.NumericalType`.

## Main declarations

* `AlgebraicGeometry.Scheme.closureComponentGenus`,
  `AlgebraicGeometry.Scheme.Hom.specialFiberGenus_eq_closureComponentGenus`, and
  `AlgebraicGeometry.Scheme.Hom.HasFiniteSpecialFiberCohomology`.
* `picSpecialFiberMultidegree` and `picWeightedSpecialFiberMultidegree`.
* `weilSpecialFiberMultidegree`, `weilWeightedSpecialFiberMultidegree`, and
  `classGroupWeightedSpecialFiberMultidegree`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped Matrix
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal
  isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
  isEffectiveCartier_comap_subschemeι_vanishingIdeal_closure_singleton_of_isRegular)
open PaperLib.AlgebraicGeometry.Scheme.Hom (IsHorizontalPrime horizontalDivisors verticalDivisors
  isVerticalPrime_iff_eq_closedPoint isVerticalPrime_iff_not_isHorizontalPrime
  mem_horizontalDivisors_iff_support mem_verticalDivisors_iff mem_verticalDivisors_iff_support
  horizontalPart_ofPoint_of_isVerticalPrime)

universe u

private theorem numericalType_mk_eq_zero (T : NumericalType.{u}) (d : T.Component → ℤ)
    (hd : d ∈ T.principalDivisors) :
    (Submodule.Quotient.mk (p := T.principalDivisors) d : T.Pic) = 0 :=
  letI : AddCommGroup (T.Component → ℤ) := Pi.addCommGroup
  letI : Module ℤ (T.Component → ℤ) := Pi.module _ _ _
  (Submodule.Quotient.mk_eq_zero T.principalDivisors).mpr hd

namespace AlgebraicGeometry.Scheme

/-! ### Intrinsic closure-component genus -/

/-- The **component genus** `g_x = dim_{κ_x} H¹(C_x, 𝒪_{C_x})` of the reduced closure
`C_x = closure {x}` of a point `x : X` over its constant ring `κ_x = Γ(C_x, ⊤)`. -/
def closureComponentGenus {X : Scheme.{u}} (x : X) : ℕ :=
  Module.finrank Γ((vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme, ⊤)
    (Cohomology (InvertibleSheaf.trivial
      (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme).obj 1)

/-- Definitional formula for `closureComponentGenus`. -/
theorem closureComponentGenus_def {X : Scheme.{u}} (x : X) :
    X.closureComponentGenus x =
      Module.finrank Γ((vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme, ⊤)
        (Cohomology (InvertibleSheaf.trivial
          (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme).obj 1) := rfl

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

/-! ### Component-cohomology finiteness and special-fiber support -/

section ComponentCohomology

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- `PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberGenus toBase hx` agrees with the intrinsic
`X.closureComponentGenus x`. -/
theorem specialFiberGenus_eq_closureComponentGenus {x : X} (hx : toBase x = closedPoint R) :
    PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberGenus toBase hx =
      X.closureComponentGenus x := by
  rw [PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberGenus_def, Scheme.closureComponentGenus_def]

/-- Tower identity `w_x · g_x = dim_k H¹(C_x, 𝒪_{C_x})` on a proper scheme over `Spec (.of R)`. -/
theorem specialFiberWeight_mul_closureComponentGenus [IsProper toBase] {x : X}
    (hx : toBase x = closedPoint R) :
    let _ := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hx)
    toBase.specialFiberWeight hx * X.closureComponentGenus x =
      Module.finrank (ResidueField R) (Cohomology (InvertibleSheaf.trivial
        (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme).obj 1) := by
  rw [Scheme.closureComponentGenus_def]
  exact toBase.specialFiberWeight_mul_finrank_cohomology_one hx

/-- Every codimension-one component `C_η = closure {η}` of the special fiber has
finite-dimensional `H⁰(C_η, 𝒪_{C_η})` and `H¹(C_η, 𝒪_{C_η})` over `ResidueField R`. -/
def HasFiniteSpecialFiberCohomology : Prop :=
  ∀ (η : CodimensionOnePoint X) (hc : toBase η = closedPoint R) (n : Fin 2),
    let _ := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc)
    FiniteDimensional (ResidueField R)
      (Cohomology (InvertibleSheaf.trivial
        (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj n)

/-- Definitional formula for `HasFiniteSpecialFiberCohomology`. -/
theorem hasFiniteSpecialFiberCohomology_def :
    toBase.HasFiniteSpecialFiberCohomology =
      ∀ (η : CodimensionOnePoint X) (hc : toBase η = closedPoint R) (n : Fin 2),
        let _ := subschemeOverResidueField
          (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc)
        FiniteDimensional (ResidueField R)
          (Cohomology (InvertibleSheaf.trivial
            (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj n) := rfl

/-- Characterization of `HasFiniteSpecialFiberCohomology` as degree-`0` and degree-`1`
cohomology finiteness over `ResidueField R` on every vertical codimension-one closure. -/
@[grind =]
theorem hasFiniteSpecialFiberCohomology_iff :
    toBase.HasFiniteSpecialFiberCohomology ↔
      ∀ (η : CodimensionOnePoint X) (hc : toBase η = closedPoint R) (n : Fin 2),
        let _ := subschemeOverResidueField
          (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc)
        FiniteDimensional (ResidueField R)
          (Cohomology (InvertibleSheaf.trivial
            (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj n) := Iff.rfl

variable {toBase} in
/-- Construct `HasFiniteSpecialFiberCohomology` from degree-`0` and degree-`1` finiteness. -/
theorem HasFiniteSpecialFiberCohomology.mk
    (h₀ : ∀ (η : CodimensionOnePoint X) (hc : toBase η = closedPoint R),
      let _ := subschemeOverResidueField
        (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc)
      FiniteDimensional (ResidueField R)
        (Cohomology (InvertibleSheaf.trivial
          (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj 0))
    (h₁ : ∀ (η : CodimensionOnePoint X) (hc : toBase η = closedPoint R),
      let _ := subschemeOverResidueField
        (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc)
      FiniteDimensional (ResidueField R)
        (Cohomology (InvertibleSheaf.trivial
          (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj 1)) :
    toBase.HasFiniteSpecialFiberCohomology :=
  fun η hc n ↦ Fin.cases (h₀ η hc) (fun i ↦ Subsingleton.elim i 0 ▸ h₁ η hc) n

variable {toBase} in
/-- Degree-`0` projection of `HasFiniteSpecialFiberCohomology`. -/
theorem HasFiniteSpecialFiberCohomology.cohomology_zero
    (hfin : toBase.HasFiniteSpecialFiberCohomology) :
    PaperLib.AlgebraicGeometry.Scheme.Hom.HasFiniteComponentCohomology toBase 0 :=
  fun η hc ↦ hfin η hc 0

variable {toBase} in
/-- Degree-`1` projection of `HasFiniteSpecialFiberCohomology`. -/
theorem HasFiniteSpecialFiberCohomology.cohomology_one
    (hfin : toBase.HasFiniteSpecialFiberCohomology) :
    PaperLib.AlgebraicGeometry.Scheme.Hom.HasFiniteComponentCohomology toBase 1 :=
  fun η hc ↦ hfin η hc 1

end ComponentCohomology

section NumericalTypeBase

variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X]

/-- Nonemptiness of the special fiber implies nonemptiness of its codimension-one finset. -/
theorem nonempty_specialFiberFinset [IsNoetherian X] (hη : toBase (genericPoint X) ≠ closedPoint R)
    (hne : (toBase ⁻¹' {closedPoint R}).Nonempty) :
    Nonempty (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset := by
  obtain ⟨x, hx⟩ := hne
  rw [← toBase.biUnion_closure_eq_preimage_closedPoint hη, Set.mem_iUnion₂] at hx
  obtain ⟨η, hηc, -⟩ := hx
  exact ⟨⟨η, (Set.Finite.mem_toFinset _).mpr hηc⟩⟩

/-- Every vertical Weil divisor `D ∈ toBase.verticalDivisors` expands over the special-fiber
component finset as `∑ j, D(j) • WeilDivisor.ofPoint j.1`. -/
theorem eq_sum_specialFiberFinset_of_mem_verticalDivisors [IsDomain R] [IsNoetherian X]
    (hη : toBase (genericPoint X) ≠ closedPoint R) {D : SchemeWeilDivisor X}
    (hD : D ∈ verticalDivisors toBase) :
    D = ∑ j : (toBase.finite_setOf_base_eq_closedPoint
          (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset,
        WeilDivisor.coeff D j.1 • WeilDivisor.ofPoint j.1 := by
  classical
  have hR := toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη
  let S := (toBase.finite_setOf_base_eq_closedPoint hR hη).toFinset
  have hsub : D.support ⊆ S := fun ξ hξ ↦ (Set.Finite.mem_toFinset _).mpr
    ((isVerticalPrime_iff_eq_closedPoint toBase hR ξ).mp
      (((mem_verticalDivisors_iff_support toBase).mp hD) ξ hξ))
  conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D]
  rw [Finset.sum_subset hsub fun ξ _ hξD ↦ by
    rw [not_not.mp (mt WeilDivisor.mem_support_iff.mpr hξD), zero_smul]]
  exact (Finset.sum_coe_sort S fun η ↦ WeilDivisor.coeff D η • WeilDivisor.ofPoint η).symm

end NumericalTypeBase

section PrimeLineBundleHelper

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [TauCeti.AlgebraicGeometry.IsRegular X]

/-- Under `equivWeilDivisorOfIsRegular`, a prime Weil divisor `WeilDivisor.ofPoint η` corresponds
to the inverse line-bundle class `(LineBundleClass.mk 𝒪_X(-closure {η}))⁻¹`. -/
theorem toLineBundleClass_equivWeilDivisorOfIsRegular_symm_ofPoint
    (hX : ∀ x : X, Order.coheight x ≤ 2) (η : CodimensionOnePoint X) :
    ((Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).symm
        (WeilDivisor.ofPoint η)).toLineBundleClass =
      (LineBundleClass.mk
        (isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
          hX η.2).toInvertibleSheaf)⁻¹ := by
  let _ := fun x ↦ IsRegular.uniqueFactorizationMonoid_stalk x (hX x)
  have : IsNormalScheme X := isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have hEC := isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular hX η.2
  set D := (Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).symm (WeilDivisor.ofPoint η)
  have hDtoWeil : D.toWeilDivisor = WeilDivisor.ofPoint η :=
    (Scheme.CartierDivisor.equivWeilDivisorOfIsRegular_apply hX D).symm.trans
      ((Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).apply_symm_apply _)
  have hDeff : D.IsEffective := by
    rw [Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme, hDtoWeil]
    exact WeilDivisor.ofPoint_nonneg η
  have hloc : ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧
      hDeff.sectionsIdealSheaf.ideal V =
        (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).ideal V := fun x ↦ by
    obtain ⟨U, hxU, a, haReg, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hEC x
    have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
    have ha0 : a ≠ 0 := fun h0 ↦ one_ne_zero (α := Γ(X, U))
      (haReg (by change a • (1 : Γ(X, U)) = a • 0; rw [h0, zero_smul, zero_smul]))
    have hfa : X.germToFunctionField U.1 a ≠ 0 :=
      (map_ne_zero_iff _ (X.germToFunctionField_injective U.1)).mpr ha0
    let g : Additive X.functionFieldˣ := Additive.ofMul (Units.mk0 _ hfa)
    have hg : ∀ y : CodimensionOnePoint X, (y : X) ∈ U.1 →
        WeilDivisor.coeff (WeilDivisor.ofPoint η) y = SchemeWeilDivisor.orderAt y g := fun y hy ↦ by
      rw [SchemeWeilDivisor.orderAt_apply, toMul_ofMul, Units.val_mk0,
        ← X.algebraMap_germ_eq_germToFunctionField hy a]
      have hy0 := (map_ne_zero_iff _ (germ_injective_of_isIntegral X y.1 hy)).mpr ha0
      have hmap := congrArg (_root_.Ideal.map (X.presheaf.germ U.1 y.1 hy).hom) hUa
      rw [_root_.Ideal.map_span, Set.image_singleton] at hmap
      by_cases hyη : y = η
      · subst hyη
        rw [WeilDivisor.coeff_ofPoint_self]
        rw [Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes hy
          specializes_rfl] at hmap
        exact (Scheme.ord_algebraMap_stalk_eq_one y.2 specializes_rfl hmap).symm
      · rw [WeilDivisor.coeff_ofPoint_of_ne hyη]
        have hnot : ¬ (η : X) ⤳ (y : X) :=
          fun hsp ↦ hyη (CodimensionOnePoint.eq_of_specializes hsp).symm
        rw [Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_not_specializes hy
          hnot] at hmap
        symm
        rw [Scheme.ord_algebraMap_stalk_eq_zero_iff y.2 specializes_rfl hy0, _root_.Ideal.mem_comap,
          TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, RingHom.id_apply,
          IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
        exact _root_.Ideal.span_singleton_eq_top.mp hmap.symm
    have hDU : D |_ U.1 = Scheme.rationalUnitClass X U.1 g := by
      have hsymm : D = (SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial
          (WeilDivisor.ofPoint η)).cartierDivisorOfIsNormalScheme :=
        Scheme.CartierDivisor.toWeilDivisorHom_injective <| by
          rw [Scheme.CartierDivisor.toWeilDivisorHom_apply, hDtoWeil,
            Scheme.CartierDivisor.toWeilDivisorHom_apply,
            SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme]
      exact hsymm ▸ (SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial
        (WeilDivisor.ofPoint η)).cartierDivisorOfIsNormalScheme_restrict U.1 g hg
    have hnegU := Scheme.CartierDivisor.rationalUnitClass_inv_eq_neg_of_eq hDU.symm
    refine ⟨U, hxU, ?_⟩
    rw [hUa]
    ext b
    rw [Scheme.CartierDivisor.IsEffective.mem_sectionsIdealSheaf_ideal_iff,
      Scheme.CartierDivisor.mem_sections_iff_of_rationalUnitClass_eq le_rfl hnegU,
      Scheme.rationalFunctionsEquiv_toRationalFunctions_app, _root_.Ideal.mem_span_singleton']
    exact exists_congr fun d ↦ by
      rw [← (X.germToFunctionField_injective U.1).eq_iff, map_mul,
        Units.val_inv_eq_inv_val, Units.val_mk0, eq_inv_mul_iff_mul_eq₀ hfa, mul_comm]
  choose V hxV hVeq using hloc
  have hIdeal := Scheme.IdealSheafData.ext_of_iSup_eq_top V
    (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxV x⟩) hVeq
  have hinv := hDeff.mk_toInvertibleSheaf_sectionsIdealSheaf
  rw [LineBundleClass.mk_toInvertibleSheaf_congr _ hEC hIdeal] at hinv
  exact inv_eq_iff_eq_inv.mp hinv.symm

end PrimeLineBundleHelper

/-! ### Realized numerical type and Picard/Weil multidegree homomorphisms -/

section CurveModelCore

variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X] [IsProper toBase]
  (hX : ∀ x : X, Order.coheight x ≤ 2) (hη : toBase (genericPoint X) ≠ closedPoint R)
  (hfin : toBase.HasFiniteSpecialFiberCohomology)
include hX hfin

omit [Ring.DimensionLEOne R] [IsIntegral X] [IsNoetherian X] in
/-- Proper-curve and cohomology-finiteness package for any codimension-one component `C_η` of the
special fiber under `HasFiniteSpecialFiberCohomology`. -/
theorem specialFiberComponent_curve_props {η : CodimensionOnePoint X}
    (hc : toBase η = closedPoint R) :
    let _ := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc)
    IsProper ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘
        Spec (.of (ResidueField R))) ∧
      TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
        ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘
          Spec (.of (ResidueField R))) ∧
      FiniteDimensional (ResidueField R) (Cohomology (InvertibleSheaf.trivial
        (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj 0) ∧
      FiniteDimensional (ResidueField R) (Cohomology (InvertibleSheaf.trivial
        (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj 1) :=
  ⟨isProper_subschemeOverResidueField _,
    toBase.relativeDimensionLE_subscheme_vanishingIdeal_closure_singleton hX
      (fun h ↦ one_ne_zero (η.2.symm.trans (Order.coheight_eq_zero.mpr h))) hc,
    hfin η hc 0, hfin η hc 1⟩

/-- The **`k`-multidegree specialization homomorphism** `mdeg_k : Pic(X) →+ ℤ^{I_s}` sending an
additive line-bundle class `a` to `i ↦ (a · C_i)_k`. -/
def picSpecialFiberMultidegree :
    Additive (LineBundleClass X) →+
      ((toBase.finite_setOf_base_eq_closedPoint
        (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset → ℤ) where
  toFun a i :=
    let _ := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
        ((Set.Finite.mem_toFinset _).mp i.2))
    LineBundleClass.intersectionNumber (ResidueField R)
      (vanishingIdeal ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subschemeι
      (Additive.toMul a)
  map_zero' := funext fun i ↦ by
    let _ := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
        ((Set.Finite.mem_toFinset _).mp i.2))
    exact LineBundleClass.intersectionNumber_one (ResidueField R) _
  map_add' a b := funext fun i ↦ by
    have hi : toBase i.1 = closedPoint R := (Set.Finite.mem_toFinset _).mp i.2
    let _ := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hi)
    obtain ⟨_, _, _, _⟩ := toBase.specialFiberComponent_curve_props hX hfin hi
    rw [toMul_add]
    exact LineBundleClass.intersectionNumber_mul_of_isIntegral (ResidueField R) _ _ _

/-- Component evaluation formula for `picSpecialFiberMultidegree`. -/
@[grind =]
theorem picSpecialFiberMultidegree_apply (a : Additive (LineBundleClass X))
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    toBase.picSpecialFiberMultidegree hX hη hfin a i =
      let _ := subschemeOverResidueField
        (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
          ((Set.Finite.mem_toFinset _).mp i.2))
      LineBundleClass.intersectionNumber (ResidueField R)
        (vanishingIdeal ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subschemeι
        (Additive.toMul a) := rfl

/-- Definitional formula for `picSpecialFiberMultidegree`. -/
theorem picSpecialFiberMultidegree_def (a : Additive (LineBundleClass X)) :
    toBase.picSpecialFiberMultidegree hX hη hfin a =
      fun i ↦ toBase.picSpecialFiberMultidegree hX hη hfin a i := rfl

/-- Every coordinate `(a · C_i)_k` of `picSpecialFiberMultidegree` is divisible by `w_i`. -/
theorem specialFiberWeight_dvd_picSpecialFiberMultidegree (a : Additive (LineBundleClass X))
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    (toBase.specialFiberWeight ((Set.Finite.mem_toFinset _).mp i.2) : ℤ) ∣
      toBase.picSpecialFiberMultidegree hX hη hfin a i := by
  have hi : toBase i.1 = closedPoint R := (Set.Finite.mem_toFinset _).mp i.2
  let _ := subschemeOverResidueField
    (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hi)
  rw [specialFiberWeight_def, picSpecialFiberMultidegree_apply]
  exact LineBundleClass.finrank_cohomology_zero_trivial_dvd_intersectionNumber (ResidueField R) _
    (toBase.isField_globalSections_subscheme_closure_singleton hi) _

/-- The **weight-normalized multidegree specialization homomorphism**
`mdeg_wt : Pic(X) →+ ℤ^{I_s}` dividing `(a · C_i)_k` by `w_i`. -/
def picWeightedSpecialFiberMultidegree :
    Additive (LineBundleClass X) →+
      ((toBase.finite_setOf_base_eq_closedPoint
        (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset → ℤ) where
  toFun a i :=
    toBase.picSpecialFiberMultidegree hX hη hfin a i /
      (toBase.specialFiberWeight ((Set.Finite.mem_toFinset _).mp i.2) : ℤ)
  map_zero' := funext fun i ↦ by rw [map_zero, Pi.zero_apply, Int.zero_ediv]
  map_add' a b := funext fun i ↦ by
    have hi : toBase i.1 = closedPoint R := (Set.Finite.mem_toFinset _).mp i.2
    have hw0 : (toBase.specialFiberWeight hi : ℤ) ≠ 0 :=
      (Nat.cast_pos.mpr (toBase.specialFiberWeight_pos hi (hfin i.1 hi 0))).ne'
    obtain ⟨qa, hqa⟩ := toBase.specialFiberWeight_dvd_picSpecialFiberMultidegree hX hη hfin a i
    obtain ⟨qb, hqb⟩ := toBase.specialFiberWeight_dvd_picSpecialFiberMultidegree hX hη hfin b i
    change (toBase.picSpecialFiberMultidegree hX hη hfin (a + b) i) /
        (toBase.specialFiberWeight hi : ℤ) =
      (toBase.picSpecialFiberMultidegree hX hη hfin a i) / (toBase.specialFiberWeight hi : ℤ) +
        (toBase.picSpecialFiberMultidegree hX hη hfin b i) / (toBase.specialFiberWeight hi : ℤ)
    rw [map_add, Pi.add_apply, hqa, hqb, ← mul_add, Int.mul_ediv_cancel_left _ hw0,
      Int.mul_ediv_cancel_left _ hw0, Int.mul_ediv_cancel_left _ hw0]

/-- Definitional formula for `picWeightedSpecialFiberMultidegree`. -/
theorem picWeightedSpecialFiberMultidegree_def (a : Additive (LineBundleClass X)) :
    toBase.picWeightedSpecialFiberMultidegree hX hη hfin a = fun i ↦
      toBase.picSpecialFiberMultidegree hX hη hfin a i /
        (toBase.specialFiberWeight ((Set.Finite.mem_toFinset _).mp i.2) : ℤ) := rfl

/-- Component evaluation formula for `picWeightedSpecialFiberMultidegree`. -/
@[simp, grind =]
theorem picWeightedSpecialFiberMultidegree_apply (a : Additive (LineBundleClass X))
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    toBase.picWeightedSpecialFiberMultidegree hX hη hfin a i =
      toBase.picSpecialFiberMultidegree hX hη hfin a i /
        (toBase.specialFiberWeight ((Set.Finite.mem_toFinset _).mp i.2) : ℤ) := rfl

/-- Exact-division recovery: multiplying `picWeightedSpecialFiberMultidegree` by `w_i` recovers
`picSpecialFiberMultidegree`. -/
theorem picWeightedSpecialFiberMultidegree_mul_weight (a : Additive (LineBundleClass X))
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    toBase.picWeightedSpecialFiberMultidegree hX hη hfin a i *
        (toBase.specialFiberWeight ((Set.Finite.mem_toFinset _).mp i.2) : ℤ) =
      toBase.picSpecialFiberMultidegree hX hη hfin a i :=
  Int.ediv_mul_cancel (toBase.specialFiberWeight_dvd_picSpecialFiberMultidegree hX hη hfin a i)

section RegularModel

variable [TauCeti.AlgebraicGeometry.IsRegular X]

/-- The **`k`-multidegree specialization `ℤ`-linear map** `ρ_{X, k} : Div(X) →ₗ[ℤ] ℤ^{I_s}`. -/
def weilSpecialFiberMultidegree :
    SchemeWeilDivisor X →ₗ[ℤ]
      ((toBase.finite_setOf_base_eq_closedPoint
        (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset → ℤ) :=
  ((toBase.picSpecialFiberMultidegree hX hη hfin).comp
    ((Scheme.CartierDivisor.toLineBundleClassHom (X := X)).comp
      (Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).symm.toAddMonoidHom)).toIntLinearMap

/-- Definitional formula for `weilSpecialFiberMultidegree`. -/
theorem weilSpecialFiberMultidegree_def (D : SchemeWeilDivisor X) :
    toBase.weilSpecialFiberMultidegree hX hη hfin D =
      toBase.picSpecialFiberMultidegree hX hη hfin
        (Scheme.CartierDivisor.toLineBundleClassHom
          ((Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).symm D)) := rfl

/-- Component evaluation formula for `weilSpecialFiberMultidegree`. -/
@[grind =]
theorem weilSpecialFiberMultidegree_apply (D : SchemeWeilDivisor X)
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    toBase.weilSpecialFiberMultidegree hX hη hfin D i =
      toBase.picSpecialFiberMultidegree hX hη hfin (Additive.ofMul
        ((Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).symm D).toLineBundleClass) i := by
  rw [weilSpecialFiberMultidegree_def, Scheme.CartierDivisor.toLineBundleClassHom_apply]

/-- The **weight-normalized Weil-divisor multidegree specialization `ℤ`-linear map**
`ρ_{X, wt} : Div(X) →ₗ[ℤ] ℤ^{I_s}`. -/
def weilWeightedSpecialFiberMultidegree :
    SchemeWeilDivisor X →ₗ[ℤ]
      ((toBase.finite_setOf_base_eq_closedPoint
        (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset → ℤ) :=
  ((toBase.picWeightedSpecialFiberMultidegree hX hη hfin).comp
    ((Scheme.CartierDivisor.toLineBundleClassHom (X := X)).comp
      (Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).symm.toAddMonoidHom)).toIntLinearMap

/-- Definitional formula for `weilWeightedSpecialFiberMultidegree`. -/
theorem weilWeightedSpecialFiberMultidegree_def (D : SchemeWeilDivisor X) :
    toBase.weilWeightedSpecialFiberMultidegree hX hη hfin D =
      toBase.picWeightedSpecialFiberMultidegree hX hη hfin
        (Scheme.CartierDivisor.toLineBundleClassHom
          ((Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).symm D)) := rfl

/-- Component evaluation formula for `weilWeightedSpecialFiberMultidegree`. -/
@[simp, grind =]
theorem weilWeightedSpecialFiberMultidegree_apply (D : SchemeWeilDivisor X)
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    toBase.weilWeightedSpecialFiberMultidegree hX hη hfin D i =
      toBase.weilSpecialFiberMultidegree hX hη hfin D i /
        (toBase.specialFiberWeight ((Set.Finite.mem_toFinset _).mp i.2) : ℤ) := by
  rw [weilWeightedSpecialFiberMultidegree_def, picWeightedSpecialFiberMultidegree_apply,
    weilSpecialFiberMultidegree_def]

/-- Evaluating `weilSpecialFiberMultidegree` on `[C_j]` yields `i ↦ a_{i, j}`. -/
@[simp, grind =]
theorem weilSpecialFiberMultidegree_ofPoint_vertical
    (j : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    toBase.weilSpecialFiberMultidegree hX hη hfin (WeilDivisor.ofPoint j.1) =
      fun i ↦ toBase.specialFiberIntersectionMatrix hX hη i j := by
  funext i
  rw [weilSpecialFiberMultidegree_apply, picSpecialFiberMultidegree_apply, toMul_ofMul,
    toLineBundleClass_equivWeilDivisorOfIsRegular_symm_ofPoint hX j.1,
    specialFiberIntersectionMatrix_apply]

/-- Principal Weil divisors have zero `k`-multidegree specialization. -/
@[simp, grind =]
theorem weilSpecialFiberMultidegree_principalDivisor (g : Additive X.functionFieldˣ) :
    toBase.weilSpecialFiberMultidegree hX hη hfin
      ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) = 0 := by
  have heq : (Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).symm
      ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) =
      Scheme.principalCartierDivisor X (Additive.toMul g) :=
    (Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).injective <| by
      rw [AddEquiv.apply_symm_apply, Scheme.CartierDivisor.equivWeilDivisorOfIsRegular_apply,
        Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor]
  rw [weilSpecialFiberMultidegree_def, heq, Scheme.CartierDivisor.toLineBundleClassHom_apply,
    Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor, ofMul_one, map_zero]

/-- Principal Weil divisors have zero weight-normalized multidegree specialization. -/
@[simp, grind =]
theorem weilWeightedSpecialFiberMultidegree_principalDivisor (g : Additive X.functionFieldˣ) :
    toBase.weilWeightedSpecialFiberMultidegree hX hη hfin
      ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) = 0 := by
  ext i
  rw [weilWeightedSpecialFiberMultidegree_apply, weilSpecialFiberMultidegree_principalDivisor]
  exact Int.zero_ediv _

/-- `weilWeightedSpecialFiberMultidegree` annihilates `div_X(π) = ∑_{j ∈ I_s} m_j [C_j]`. -/
theorem weilWeightedSpecialFiberMultidegree_principalDivisor_uniformizer
    {π : R} (hπ : π ∈ maximalIdeal R) (hπ0 : π ≠ 0) :
    toBase.weilWeightedSpecialFiberMultidegree hX hη hfin
        (∑ x ∈ (toBase.finite_setOf_base_eq_closedPoint
            (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset,
          (toBase.specialFiberMultiplicity π x : ℤ) • WeilDivisor.ofPoint x) = 0 := by
  rw [← toBase.principalDivisor_eq_sum_specialFiber hη hπ hπ0]
  exact toBase.weilWeightedSpecialFiberMultidegree_principalDivisor hX hη hfin _

/-! ### Part (b): Vertical surjectivity onto `principalDivisors` and class-group descent -/

section VerticalAndPicardDescent

variable [Flat toBase] {π : R} (hπ : maximalIdeal R = Ideal.span {π}) (hreg : IsSMulRegular R π)
  (hconn : _root_.IsPreconnected (toBase ⁻¹' {closedPoint R}))

/-- Evaluating `weilWeightedSpecialFiberMultidegree` on `[C_j]` yields the `j`-th row of
`(PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType ...).weightedIntersection`. -/
theorem weilWeightedSpecialFiberMultidegree_ofPoint_vertical
    (j : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    toBase.weilWeightedSpecialFiberMultidegree hX hη hfin (WeilDivisor.ofPoint j.1) =
      fun i ↦ (PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType toBase hX hη hπ
        hreg hconn hfin.cohomology_zero hfin.cohomology_one).weightedIntersection j i :=
  let T := PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType toBase hX hη hπ hreg
    hconn hfin.cohomology_zero hfin.cohomology_one
  funext fun i ↦
    ((toBase.weilWeightedSpecialFiberMultidegree_apply hX hη hfin _ i).trans <|
      congrArg (· / (toBase.specialFiberWeight ((Set.Finite.mem_toFinset _).mp i.2) : ℤ)) <|
        (congrFun (toBase.weilSpecialFiberMultidegree_ofPoint_vertical hX hη hfin j) i).trans <|
          (toBase.specialFiberIntersectionMatrix_isSymm hX hη
            hfin.cohomology_zero hfin.cohomology_one).apply j i).trans
      (T.weightedIntersection_apply j i).symm

/-- The **quotient specialization homomorphism** `ρ̄_{X, wt} : Cl(X) →+ Pic(T(X/R, π))`. -/
def classGroupWeightedSpecialFiberMultidegree :
    (WeilDivisor.OrderSystem.ofScheme X).ClassGroup →+
      (PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType toBase hX hη hπ hreg hconn
        hfin.cohomology_zero hfin.cohomology_one).Pic :=
  let T := PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType toBase hX hη hπ hreg
    hconn hfin.cohomology_zero hfin.cohomology_one
  letI : AddCommGroup (T.Component → ℤ) := Pi.addCommGroup
  letI : Module ℤ (T.Component → ℤ) := Pi.module _ _ _
  WeilDivisor.OrderSystem.ClassGroup.lift (WeilDivisor.OrderSystem.ofScheme X)
    (T.principalDivisors.mkQ.toAddMonoidHom.comp
      (toBase.weilWeightedSpecialFiberMultidegree hX hη hfin).toAddMonoidHom)
    fun g ↦ (congrArg T.principalDivisors.mkQ
      (toBase.weilWeightedSpecialFiberMultidegree_principalDivisor hX hη hfin g)).trans
      (map_zero T.principalDivisors.mkQ)

/-- Evaluating `classGroupWeightedSpecialFiberMultidegree` on a divisor class yields the
quotient class of `weilWeightedSpecialFiberMultidegree`. -/
@[simp, grind =]
theorem classGroupWeightedSpecialFiberMultidegree_divisorClass (D : SchemeWeilDivisor X) :
    toBase.classGroupWeightedSpecialFiberMultidegree hX hη hfin hπ hreg hconn
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D) =
      Submodule.Quotient.mk (toBase.weilWeightedSpecialFiberMultidegree hX hη hfin D) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D

/-- Compatibility of `classGroupWeightedSpecialFiberMultidegree` with
`weilClassGroupEquivLineBundleClassOfIsRegular hX`. -/
theorem classGroupWeightedSpecialFiberMultidegree_eq_comp_equiv
    (c : (WeilDivisor.OrderSystem.ofScheme X).ClassGroup) :
    toBase.classGroupWeightedSpecialFiberMultidegree hX hη hfin hπ hreg hconn c =
      Submodule.Quotient.mk
        (toBase.picWeightedSpecialFiberMultidegree hX hη hfin
          (Scheme.CartierDivisor.weilClassGroupEquivLineBundleClassOfIsRegular hX c)) := by
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
  rw [classGroupWeightedSpecialFiberMultidegree_divisorClass,
    weilWeightedSpecialFiberMultidegree_def]
  congr 2
  apply (Scheme.CartierDivisor.weilClassGroupEquivLineBundleClassOfIsRegular hX).symm.injective
  rw [AddEquiv.symm_apply_apply,
    Scheme.CartierDivisor.weilClassGroupEquivLineBundleClassOfIsRegular_symm_apply,
    Scheme.CartierDivisor.toLineBundleClassHom_apply,
    Scheme.CartierDivisor.lineBundleClassToWeilClassGroupHom_toLineBundleClass,
    ← Scheme.CartierDivisor.equivWeilDivisorOfIsRegular_apply hX, AddEquiv.apply_symm_apply]

/-- `weilWeightedSpecialFiberMultidegree` maps `verticalDivisors toBase` **onto**
`(PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType ...).principalDivisors`. -/
theorem map_weilWeightedSpecialFiberMultidegree_verticalDivisors [IsDomain R] :
    (verticalDivisors toBase).map (toBase.weilWeightedSpecialFiberMultidegree hX hη hfin) =
      (PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType toBase hX hη hπ hreg hconn
        hfin.cohomology_zero hfin.cohomology_one).principalDivisors := by
  let T := PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType toBase hX hη hπ hreg
    hconn hfin.cohomology_zero hfin.cohomology_one
  have hsum : ∀ v : T.Component → ℤ,
      toBase.weilWeightedSpecialFiberMultidegree hX hη hfin
        (∑ j : T.Component, v j • WeilDivisor.ofPoint j.1) = v ᵥ* T.weightedIntersection :=
    fun v ↦ funext fun i ↦
      (congrFun (map_sum (toBase.weilWeightedSpecialFiberMultidegree hX hη hfin)
        (fun j : T.Component ↦ v j • WeilDivisor.ofPoint j.1) Finset.univ) i).trans <|
        (Finset.sum_apply i Finset.univ _).trans <|
          Finset.sum_congr rfl fun j _ ↦
            (congrFun (map_zsmul (toBase.weilWeightedSpecialFiberMultidegree hX hη hfin)
              (v j) (WeilDivisor.ofPoint j.1)) i).trans <|
              congrArg (v j * ·)
                (congrFun (toBase.weilWeightedSpecialFiberMultidegree_ofPoint_vertical
                  hX hη hfin hπ hreg hconn j) i)
  refine Submodule.ext fun d ↦ Submodule.mem_map.trans (Iff.trans ⟨?_, ?_⟩
    T.mem_principalDivisors_iff.symm)
  · rintro ⟨D, hD, rfl⟩; exact ⟨fun j ↦ WeilDivisor.coeff D j.1, (hsum _).symm.trans <|
      congrArg (toBase.weilWeightedSpecialFiberMultidegree hX hη hfin)
        (toBase.eq_sum_specialFiberFinset_of_mem_verticalDivisors hη hD).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨∑ j : T.Component, v j • WeilDivisor.ofPoint j.1,
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) ?_, hsum v⟩
    rw [mem_verticalDivisors_iff toBase, horizontalPart_ofPoint_of_isVerticalPrime toBase]
    exact (isVerticalPrime_iff_eq_closedPoint toBase
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) j.1).mpr
      ((Set.Finite.mem_toFinset _).mp j.2)

/-- `classGroupWeightedSpecialFiberMultidegree` vanishes on every vertical divisor class. -/
theorem classGroupWeightedSpecialFiberMultidegree_divisorClass_vertical
    [IsDomain R] {D : SchemeWeilDivisor X} (hD : D ∈ verticalDivisors toBase) :
    toBase.classGroupWeightedSpecialFiberMultidegree hX hη hfin hπ hreg hconn
      ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D) = 0 :=
  let T := PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType toBase hX hη hπ hreg
    hconn hfin.cohomology_zero hfin.cohomology_one
  letI : AddCommGroup (T.Component → ℤ) := Pi.addCommGroup
  letI : Module ℤ (T.Component → ℤ) := Pi.module _ _ _
  let hmem : toBase.weilWeightedSpecialFiberMultidegree hX hη hfin D ∈
      (verticalDivisors toBase).map (toBase.weilWeightedSpecialFiberMultidegree hX hη hfin) :=
    Submodule.mem_map_of_mem hD
  (toBase.classGroupWeightedSpecialFiberMultidegree_divisorClass
    hX hη hfin hπ hreg hconn D).trans <|
    numericalType_mk_eq_zero T _ <|
      (toBase.map_weilWeightedSpecialFiberMultidegree_verticalDivisors
        hX hη hfin hπ hreg hconn) ▸ hmem

end VerticalAndPicardDescent

/-! ### Part (c): Nonnegativity on horizontal prime and effective horizontal divisors -/

section HorizontalNonnegativity

variable [IsDomain R]

/-- Every horizontal codimension-one point `ξ` meets every special-fiber component nonnegatively. -/
theorem weilSpecialFiberMultidegree_ofPoint_nonneg_of_isHorizontalPrime
    {ξ : CodimensionOnePoint X} (hξ : IsHorizontalPrime toBase ξ) :
    0 ≤ toBase.weilSpecialFiberMultidegree hX hη hfin (WeilDivisor.ofPoint ξ) := fun i ↦ by
  have hi : toBase i.1 = closedPoint R := (Set.Finite.mem_toFinset _).mp i.2
  have hne : i.1 ≠ ξ := fun h ↦
    (isVerticalPrime_iff_not_isHorizontalPrime toBase i.1).mp
      ((isVerticalPrime_iff_eq_closedPoint toBase
        (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) i.1).mpr hi) (h ▸ hξ)
  let _ := subschemeOverResidueField
    (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hi)
  obtain ⟨_, _, _, _⟩ := toBase.specialFiberComponent_curve_props hX hfin hi
  rw [Pi.zero_apply, weilSpecialFiberMultidegree_apply, picSpecialFiberMultidegree_apply,
    toMul_ofMul, toLineBundleClass_equivWeilDivisorOfIsRegular_symm_ofPoint hX ξ]
  exact LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg_of_ne (ResidueField R)
    hX hne

/-- Every horizontal codimension-one point `ξ` has nonnegative weighted multidegree. -/
theorem weilWeightedSpecialFiberMultidegree_ofPoint_nonneg_horizontal
    {ξ : CodimensionOnePoint X} (hξ : IsHorizontalPrime toBase ξ) :
    0 ≤ toBase.weilWeightedSpecialFiberMultidegree hX hη hfin (WeilDivisor.ofPoint ξ) :=
  fun i ↦ Int.ediv_nonneg
    (toBase.weilSpecialFiberMultidegree_ofPoint_nonneg_of_isHorizontalPrime hX hη hfin hξ i)
    (Nat.cast_nonneg _)

/-- Every effective horizontal Weil divisor `D ∈ horizontalDivisors toBase` (`0 ≤ D`) has
nonnegative `k`-multidegree specialization. -/
theorem weilSpecialFiberMultidegree_nonneg_of_mem_horizontalDivisors
    {D : SchemeWeilDivisor X} (hDeff : 0 ≤ D) (hDhor : D ∈ horizontalDivisors toBase) :
    0 ≤ toBase.weilSpecialFiberMultidegree hX hη hfin D := by
  rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D, map_sum]
  refine Finset.sum_nonneg fun ξ hξ i ↦ ?_
  have hprim := toBase.weilSpecialFiberMultidegree_ofPoint_nonneg_of_isHorizontalPrime hX hη hfin
    (((mem_horizontalDivisors_iff_support toBase).mp hDhor) ξ hξ) i
  rw [Pi.zero_apply, map_zsmul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (WeilDivisor.coeff_nonneg hDeff ξ) hprim

/-- Every effective horizontal Weil divisor `D ∈ horizontalDivisors toBase` (`0 ≤ D`) has
nonnegative weight-normalized multidegree specialization. -/
theorem weilWeightedSpecialFiberMultidegree_nonneg_horizontalDivisors
    {D : SchemeWeilDivisor X} (hDeff : 0 ≤ D) (hDhor : D ∈ horizontalDivisors toBase) :
    0 ≤ toBase.weilWeightedSpecialFiberMultidegree hX hη hfin D := fun i ↦
  Int.ediv_nonneg
    (toBase.weilSpecialFiberMultidegree_nonneg_of_mem_horizontalDivisors hX hη hfin hDeff hDhor i)
    (Nat.cast_nonneg _)

end HorizontalNonnegativity

end RegularModel

end CurveModelCore

end AlgebraicGeometry.Scheme.Hom

end
