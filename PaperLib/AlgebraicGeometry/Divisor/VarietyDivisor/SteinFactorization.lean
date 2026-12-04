module

public import PaperLib.AlgebraicGeometry.Birational.Contraction
public import PaperLib.AlgebraicGeometry.Curves.AffineCurve
public import PaperLib.AlgebraicGeometry.Normalization.Absolute
public import PaperLib.AlgebraicGeometry.Normalization.Nagata
public import PaperLib.AlgebraicGeometry.Scheme.RelativeSpec.Affinization
public import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.RationalMaps
public import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.Varieties

import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProjectiveModel
import PaperLib.AlgebraicGeometry.Cohomology.ProperFiniteness
import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
import PaperLib.AlgebraicGeometry.Scheme.RelativeSpec.MorphismProperties
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Finite Morphism Degree, Scheme-Theoretic Stein Factorization, and Variety Normalization

Develops unconditionally under standard Lean axioms:
1. **Finite morphism degree** (`AlgebraicGeometry.Scheme.Hom`): `finiteDegree`, positivity,
   multiplicativity, agreement with `RationalMap.degree` and `functionFieldDegree`, and the
   degree-one birationality characterization for finite dominant morphisms of integral schemes.
2. **Scheme-theoretic Stein factorization** (`AlgebraicGeometry.Scheme.Hom`): structure-sheaf
   pushforward isomorphism `IsIso f.toAffinization.c`, properness and contraction of
   `f.toAffinization`, finiteness and properness of `f.fromAffinization` under properness into
   locally Noetherian targets (Stein finiteness), comparison morphism
   `f.affinizationToNormalization : f.affinization ⟶ f.normalization`, and canonical isomorphism
   `f.affinization ≅ f.normalization`.
3. **Variety normalization** (`AlgebraicGeometry.Scheme`): induced base-scheme structure and
   lift compatibility on `X.normalization`, `X.fromNormalization`, and `f.liftNormalization`,
   finiteness, modification, preservation of normality, properness, projectivity,
   quasi-projectivity, `varietyDim`, `topologicalKrullDim`, and the variety normality isomorphism
   criterion.
4. **Non-degenerate witnesses** (`AlgebraicGeometry.RationalMaps`): the non-normal cuspidal cubic
   $\mathrm{Spec}\,\mathbb{Q}[t^2, t^3]$ and the proper non-affine Stein morphism
   $\mathbb{P}^1_{\mathbb{Q}} \to \mathrm{Spec}\,\mathbb{Q}$.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors Polynomial

universe u

namespace AlgebraicGeometry.Scheme.Hom

section FiniteDegree

variable {X Y Z : Scheme.{u}}

/-- The **degree** `[K(X) : f^* K(Y)]` of a dominant morphism `f : X ⟶ Y` between integral schemes
(in particular any finite dominant morphism). -/
noncomputable def finiteDegree [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] : ℕ :=
  Module.finrank f.functionFieldMap.hom.fieldRange X.functionField

/-- Definitional unfolding of `Scheme.Hom.finiteDegree`. -/
theorem finiteDegree_def [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    f.finiteDegree = Module.finrank f.functionFieldMap.hom.fieldRange X.functionField := by rfl

/-- `Scheme.Hom.finiteDegree` agrees with `PaperLib.AlgebraicGeometry.Scheme.RationalMap.degree`
of `f.toRationalMap`. -/
@[simp, grind =]
theorem finiteDegree_eq_rationalMap_degree [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsDominant f] :
    f.finiteDegree = PaperLib.AlgebraicGeometry.Scheme.RationalMap.degree f.toRationalMap :=
  (PaperLib.AlgebraicGeometry.Scheme.RationalMap.degree_toRationalMap f).symm

/-- `Scheme.Hom.finiteDegree` agrees with `SchemeWeilDivisor.functionFieldDegree`. -/
theorem finiteDegree_eq_functionFieldDegree [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsDominant f] :
    f.finiteDegree = TauCeti.AlgebraicGeometry.SchemeWeilDivisor.functionFieldDegree f := by rfl

/-- Along a finite dominant morphism `f : X ⟶ Y` of integral schemes, `X.functionField` is
finite-dimensional over `f.functionFieldMap.hom.fieldRange`. -/
theorem finiteDimensional_functionField_over_fieldRange [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] :
    FiniteDimensional f.functionFieldMap.hom.fieldRange X.functionField := by
  let _ : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
  have : FiniteDimensional Y.functionField X.functionField := f.finite_functionFieldMap
  let _ : Algebra Y.functionField f.functionFieldMap.hom.fieldRange :=
    f.functionFieldMap.hom.rangeRestrict.toAlgebra
  have : IsScalarTower Y.functionField f.functionFieldMap.hom.fieldRange X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Module.Finite.of_restrictScalars_finite Y.functionField
    f.functionFieldMap.hom.fieldRange X.functionField

/-- Every finite dominant morphism of integral schemes has strictly positive degree. -/
theorem finiteDegree_pos [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsFinite f] [IsDominant f] :
    0 < f.finiteDegree := by
  have := f.finiteDimensional_functionField_over_fieldRange
  exact Module.finrank_pos

/-- The identity morphism has finite degree `1`. -/
@[grind =]
theorem finiteDegree_id [IsIntegral X] : (𝟙 X : X ⟶ X).finiteDegree = 1 := by
  rw [finiteDegree_def]
  have hid : (𝟙 X : X ⟶ X).functionFieldMap.hom = RingHom.id X.functionField :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.functionFieldMap_id (X := X))
  rw [hid]
  let eL : (RingHom.id X.functionField).fieldRange ≃ₗ[(RingHom.id X.functionField).fieldRange]
      X.functionField :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, x, rfl⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact eL.finrank_eq.symm.trans (Module.finrank_self _)

private lemma finiteDimensional_toRationalMap_functionFieldMap [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] :
    FiniteDimensional
      (PaperLib.AlgebraicGeometry.Scheme.RationalMap.functionFieldMap
        f.toRationalMap).fieldRange
      X.functionField := by
  rw [PaperLib.AlgebraicGeometry.Scheme.RationalMap.functionFieldMap_toRationalMap]
  exact f.finiteDimensional_functionField_over_fieldRange

/-- Multiplicativity of `Scheme.Hom.finiteDegree` under composition of finite dominant morphisms. -/
theorem finiteDegree_comp [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite f] [IsFinite g] [IsDominant f] [IsDominant g] :
    (f ≫ g).finiteDegree = f.finiteDegree * g.finiteDegree := by
  have := finiteDimensional_toRationalMap_functionFieldMap f
  have := finiteDimensional_toRationalMap_functionFieldMap g
  have hmul :=
    PaperLib.AlgebraicGeometry.Scheme.RationalMap.degree_comp f.toRationalMap g.toRationalMap
  rw [← finiteDegree_eq_rationalMap_degree, ← finiteDegree_eq_rationalMap_degree] at hmul
  rw [← hmul, finiteDegree_def, PaperLib.AlgebraicGeometry.Scheme.RationalMap.degree_def,
    Scheme.Hom.functionFieldMap_comp,
    PaperLib.AlgebraicGeometry.Scheme.RationalMap.functionFieldMap_comp,
    PaperLib.AlgebraicGeometry.Scheme.RationalMap.functionFieldMap_toRationalMap,
    PaperLib.AlgebraicGeometry.Scheme.RationalMap.functionFieldMap_toRationalMap]
  rfl

/-- A finite dominant morphism `f : X ⟶ Y` of integral schemes whose function-field map is
bijective is a birational morphism: clearing denominators of a finite set of generators on an
affine chart yields an isomorphism over a nonempty principal open of `Y`. -/
theorem isBirational_of_isFinite_of_bijective_functionFieldMap [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (hbij : Function.Bijective f.functionFieldMap.hom) :
    IsBirational f := by
  classical
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  obtain ⟨V, hV, hy₀, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y₀)
  have : Nonempty V := ⟨⟨y₀, hy₀⟩⟩
  have hU : IsAffineOpen (f ⁻¹ᵁ V) := hV.preimage f
  have : Nonempty (f ⁻¹ᵁ V) := inferInstance
  let A := Γ(Y, V); let B := Γ(X, f ⁻¹ᵁ V)
  let _ : Algebra A B := (f.app V).hom.toAlgebra
  have hfracA : IsFractionRing A Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y V hV
  obtain ⟨s, hs⟩ := (f.finite_app V hV).fg_top
  have hgen : ∀ b : B, ∃ a d : A, d ≠ 0 ∧ algebraMap A B d * b = algebraMap A B a := fun b ↦ by
    obtain ⟨y, hy⟩ := hbij.2 (X.germToFunctionField (f ⁻¹ᵁ V) b)
    obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj A⁰ y
    refine ⟨a, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2,
      X.germToFunctionField_injective (f ⁻¹ᵁ V) ?_⟩
    have hcomm (r : A) : X.germToFunctionField (f ⁻¹ᵁ V) (algebraMap A B r) =
        f.functionFieldMap (Y.germToFunctionField V r) :=
      (congr($(f.germToFunctionField_functionFieldMap V) r)).symm
    rw [map_mul, hcomm d.1, hcomm a, ← hy, ← map_mul]
    refine congrArg f.functionFieldMap ?_
    change algebraMap A Y.functionField d.1 * y = algebraMap A Y.functionField a
    rw [mul_comm]
    exact had
  choose aOf dOf hdNe hEq using hgen
  let t : A := ∏ b ∈ s, dOf b
  have ht_ne : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ hdNe b
  let W : Y.Opens := Y.basicOpen t
  have hWV : W ≤ V := Y.basicOpen_le t
  have hηV : genericPoint Y ∈ V := (genericPoint_specializes y₀).mem_open V.isOpen hy₀
  have hηW : genericPoint Y ∈ W := by
    rw [Scheme.mem_basicOpen Y t (genericPoint Y) hηV]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (Y.germToFunctionField V).hom
      (Y.germToFunctionField_injective V)).mpr ht_ne)
  have hW_dense : Dense (W : Set Y) := W.2.dense ⟨genericPoint Y, hηW⟩
  have hfW_dense : Dense (f ⁻¹ᵁ W : Set X) :=
    (f ⁻¹ᵁ W).2.dense ⟨genericPoint X, by
      change f (genericPoint X) ∈ W; rwa [f.genericPoint_eq_of_isDominant]⟩
  have hW_aff : IsAffineOpen W := hV.basicOpen t
  have hfW_aff : IsAffineOpen (f ⁻¹ᵁ W) := hW_aff.preimage f
  have hlocA : IsLocalization.Away t Γ(Y, W) := hV.isLocalization_basicOpen t
  let _ : Algebra B Γ(X, f ⁻¹ᵁ W) :=
    (X.presheaf.map (homOfLE (f.preimage_mono hWV)).op).hom.toAlgebra
  have hlocB : IsLocalization.Away (f.app V t) Γ(X, f ⁻¹ᵁ W) := by
    have h1 := hU.isLocalization_basicOpen (f.app V t)
    let e := X.presheaf.mapIso (eqToIso (f.preimage_basicOpen t)).op
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (f.app V t))
      (AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv) fun r ↦ by
        change e.hom (X.presheaf.map (homOfLE (X.basicOpen_le (f.app V t))).op r) =
          X.presheaf.map (homOfLE (f.preimage_mono hWV)).op r
        have hcomp : X.presheaf.map (homOfLE (X.basicOpen_le (f.app V t))).op ≫ e.hom =
            X.presheaf.map (homOfLE (f.preimage_mono hWV)).op := by
          dsimp only [e]
          rw [Functor.mapIso_hom, ← Functor.map_comp]
          exact congrArg X.presheaf.map (Subsingleton.elim _ _)
        exact ConcreteCategory.congr_hom hcomp r)
  have hbi : Function.Bijective (f.app W) := by
    have : Nonempty (f ⁻¹ᵁ W) := ⟨⟨genericPoint X, by
      change f (genericPoint X) ∈ W; rwa [f.genericPoint_eq_of_isDominant]⟩⟩
    have hinj : Function.Injective (f.app W) := by
      have h := f.appLE_injective_of_isDominant W (f ⁻¹ᵁ W) le_rfl
      rwa [Scheme.Hom.appLE_eq_app] at h
    refine ⟨hinj, fun z ↦ ?_⟩
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hbz⟩ := IsLocalization.surj (Submonoid.powers (f.app V t)) z
    have hres (r : A) : f.app W (Y.presheaf.map (homOfLE hWV).op r) =
        X.presheaf.map (homOfLE (f.preimage_mono hWV)).op (f.app V r) := by
      have h := ConcreteCategory.congr_hom (f.naturality (homOfLE hWV).op) r
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
      exact h
    have hmem : ∀ x : B, ∃ r : Γ(Y, W),
        f.app W r = X.presheaf.map (homOfLE (f.preimage_mono hWV)).op x := fun x ↦ by
      have hx : x ∈ Submodule.span A (s : Set B) := by rw [hs]; trivial
      refine Submodule.span_induction (R := A) (s := (s : Set B)) ?_
        ⟨0, by rw [map_zero, map_zero]⟩
        (fun _ _ _ _ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ ⟨r₁ + r₂, by rw [map_add, map_add, h₁, h₂]⟩)
        (fun a _ _ ⟨r, hr⟩ ↦ ⟨Y.presheaf.map (homOfLE hWV).op a * r, by
          rw [map_mul, hres, hr, ← map_mul]; rfl⟩) hx
      intro b hbs
      let c : A := ∏ b' ∈ s.erase b, dOf b'
      let u : Γ(Y, W) := IsLocalization.mk' (M := Submonoid.powers t) Γ(Y, W) (c * aOf b)
        ⟨t, 1, pow_one t⟩
      refine ⟨u, ?_⟩
      have hu : Y.presheaf.map (homOfLE hWV).op t * u =
          Y.presheaf.map (homOfLE hWV).op (c * aOf b) :=
        IsLocalization.mk'_spec' (M := Submonoid.powers t) Γ(Y, W)
          (c * aOf b) ⟨t, 1, pow_one t⟩
      have hunit : IsUnit (X.presheaf.map (homOfLE (f.preimage_mono hWV)).op (f.app V t)) :=
        IsLocalization.map_units (M := Submonoid.powers (f.app V t)) Γ(X, f ⁻¹ᵁ W)
          ⟨f.app V t, 1, pow_one _⟩
      apply hunit.mul_left_cancel
      conv_lhs => rw [← hres t, ← map_mul, hu, hres]
      rw [← map_mul]
      congr 1
      change algebraMap A B (c * aOf b) = algebraMap A B t * b
      dsimp only [t, c]
      rw [← Finset.mul_prod_erase s dOf hbs, map_mul, map_mul,
        mul_comm (algebraMap A B (dOf b)), mul_assoc, hEq b]
    obtain ⟨r, hr⟩ := hmem b
    obtain ⟨u, hu⟩ := IsLocalization.map_units (M := Submonoid.powers t) Γ(Y, W) ⟨t ^ n, n, rfl⟩
    have hu' : Y.presheaf.map (homOfLE hWV).op (t ^ n) = u := hu.symm
    refine ⟨u.inv * r, ?_⟩
    have hpow : f.app W (Y.presheaf.map (homOfLE hWV).op (t ^ n)) =
        X.presheaf.map (homOfLE (f.preimage_mono hWV)).op (f.app V t ^ n) := by
      rw [hres, map_pow]
    have hunitX : IsUnit (X.presheaf.map (homOfLE (f.preimage_mono hWV)).op (f.app V t ^ n)) := by
      rw [← hpow, hu']
      exact u.isUnit.map (f.app W).hom
    apply hunitX.mul_left_cancel
    calc X.presheaf.map (homOfLE (f.preimage_mono hWV)).op (f.app V t ^ n) * f.app W (u.inv * r)
        = f.app W ((u : Γ(Y, W)) * (u.inv * r)) := by rw [← hpow, hu', ← map_mul]
      _ = f.app W r := by rw [← mul_assoc, u.val_inv, one_mul]
      _ = X.presheaf.map (homOfLE (f.preimage_mono hWV)).op b := hr
      _ = X.presheaf.map (homOfLE (f.preimage_mono hWV)).op (f.app V t ^ n) * z := by
          dsimp only at hbz
          rw [mul_comm]
          exact hbz.symm
  have : IsIso (f.app W) := (ConcreteCategory.isIso_iff_bijective _).mpr hbi
  have hiso_res : IsIso (f ∣_ W) := by
    have h2 : f ∣_ W = hfW_aff.isoSpec.hom ≫ Spec.map (f.app W) ≫ hW_aff.isoSpec.inv := by
      rw [← cancel_mono W.ι, morphismRestrict_ι, Category.assoc, Category.assoc,
        hW_aff.isoSpec_inv_ι, ← Scheme.Hom.appLE_eq_app,
        IsAffineOpen.SpecMap_appLE_fromSpec f hW_aff hfW_aff le_rfl,
        IsAffineOpen.isoSpec_hom_fromSpec_assoc]
    rw [h2]; infer_instance
  exact ⟨⟨W, hW_dense, hfW_dense, hiso_res⟩⟩

/-- **Degree one equals birationality for finite dominant morphisms of integral schemes.** -/
theorem finiteDegree_eq_one_iff_isBirational [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] :
    f.finiteDegree = 1 ↔ IsBirational f := by
  have := finiteDimensional_toRationalMap_functionFieldMap f
  rw [finiteDegree_eq_rationalMap_degree,
    PaperLib.AlgebraicGeometry.Scheme.RationalMap.degree_eq_one_iff_bijective_functionFieldMap,
    PaperLib.AlgebraicGeometry.Scheme.RationalMap.functionFieldMap_toRationalMap]
  exact ⟨f.isBirational_of_isFinite_of_bijective_functionFieldMap,
    fun _ ↦ ConcreteCategory.bijective_of_isIso f.functionFieldMap⟩

/-- Variant of `finiteDegree_eq_one_iff_isBirational` for `f.toRationalMap.IsBirational`. -/
theorem finiteDegree_eq_one_iff_isBirational_rationalMap [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] :
    f.finiteDegree = 1 ↔ f.toRationalMap.IsBirational := by
  have := finiteDimensional_toRationalMap_functionFieldMap f
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · have : IsBirational f := f.finiteDegree_eq_one_iff_isBirational.mp h
    infer_instance
  · rw [finiteDegree_eq_rationalMap_degree,
      PaperLib.AlgebraicGeometry.Scheme.RationalMap.degree_eq_one_iff_bijective_functionFieldMap]
    exact
      PaperLib.AlgebraicGeometry.Scheme.RationalMap.bijective_functionFieldMap_of_isBirational
        f.toRationalMap

end FiniteDegree

section SteinFactorization

open PaperLib.AlgebraicGeometry.Scheme.Hom
open scoped PaperLib.AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

/-- **Structure-sheaf pushforward isomorphism of `f.toAffinization`**: the comorphism
`𝒪_{f.affinization} ⟶ (f.toAffinization)_* 𝒪_X` is an isomorphism of presheaves of rings. -/
instance instIsIsoCToAffinization : IsIso (toAffinization f).c := by
  let S₂ : TopCat.Sheaf CommRingCat (affinization f) :=
    (TopCat.Sheaf.pushforward CommRingCat (toAffinization f).base).obj X.sheaf
  let ψ : (affinization f).sheaf ⟶ S₂ := ObjectProperty.homMk (toAffinization f).c
  have hB : Opens.IsBasis (Set.range (Subtype.val : (affinization f).affineOpens →
      (affinization f).Opens)) := by
    rw [Subtype.range_coe]; exact (affinization f).isBasis_affineOpens
  have hbi := (PaperLib.CategoryTheory.CommMon.relativeSpec_isIso_iff
      (toAffinization f).pushforwardStructureAlgebra).mp
    (instIsIsoFromAffinizationToAffinization f)
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB fun U ↦ by
    have hAlg : IsIso
        ((toAffinization f).pushforwardStructureAlgebra.toSectionsPresheaf.app (op U.1)) := by
      rw [CommMon.toSectionsPresheaf_app]
      exact (ConcreteCategory.isIso_iff_bijective _).mpr (hbi U.1 U.2)
    have hc := NatTrans.congr_app
      (toAffinization f).pushforwardStructureAlgebra_toSectionsPresheaf_comp (op U.1)
    rw [NatTrans.comp_app] at hc
    change IsIso ((toAffinization f).c.app (op U.1))
    rw [← hc]
    exact IsIso.comp_isIso
  exact inferInstanceAs (IsIso ((TopCat.Sheaf.forget CommRingCat (affinization f)).map ψ))

/-- The canonical morphism `f.toAffinization` into `f.affinization` is proper whenever `f` is. -/
instance instIsProperToAffinization [IsProper f] : IsProper (toAffinization f) := by
  have : IsProper (toAffinization f ≫ fromAffinization f) := by
    rw [toAffinization_fromAffinization f]; infer_instance
  exact IsProper.of_comp (toAffinization f) (fromAffinization f)

private lemma surjective_of_isProper_of_isIso_c {A B : Scheme.{u}} (g : A ⟶ B)
    [IsProper g] [IsIso g.c] : Surjective g := by
  refine ⟨fun y ↦ ?_⟩
  by_contra hnot
  let U : B.Opens := ⟨(Set.range g)ᶜ, g.isClosedMap.isClosed_range.isOpen_compl⟩
  have hpre : g ⁻¹ᵁ U = ⊥ := by
    ext a; exact ⟨fun ha ↦ False.elim (ha ⟨a, rfl⟩), False.elim⟩
  have hApp : IsIso (g.app U) := NatIso.isIso_app_of_isIso g.c (op U)
  have hSubX : Subsingleton Γ(A, g ⁻¹ᵁ U) := by
    rw [hpre]
    have h01 : (0 : Γ(A, ⊥)) = 1 := by
      let down : ULift.{u} ℤ[X] →+* ℤ[X] :=
        { toFun := ULift.down, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      let φ0 : CommRingCat.of (ULift.{u} ℤ[X]) ⟶ Γ(A, ⊥) :=
        CommRingCat.ofHom ((Polynomial.eval₂RingHom (Int.castRingHom _) 0).comp down)
      let φ1 : CommRingCat.of (ULift.{u} ℤ[X]) ⟶ Γ(A, ⊥) :=
        CommRingCat.ofHom ((Polynomial.eval₂RingHom (Int.castRingHom _) 1).comp down)
      have heq : φ0 = φ1 := A.sheaf.isTerminalOfEmpty.hom_ext φ0 φ1
      simpa [φ0, φ1, down] using ConcreteCategory.congr_hom heq (ULift.up Polynomial.X)
    exact subsingleton_of_zero_eq_one h01
  have hSubU : Subsingleton Γ(B, U) :=
    (ConcreteCategory.bijective_of_isIso (g.app U)).1.subsingleton
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ U from hnot)
  have hSubV : Subsingleton Γ(B, V) := by
    have h01 : (0 : Γ(B, V)) = 1 := by
      have := congrArg (B.presheaf.map (homOfLE hVU).op) (Subsingleton.elim (0 : Γ(B, U)) 1)
      simpa using this
    exact subsingleton_of_zero_eq_one h01
  exact (hV.primeIdealOf ⟨y, hyV⟩).isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr (Subsingleton.elim (0 : Γ(B, V)) 1 ▸ Ideal.zero_mem _))

/-- Whenever `f` is proper, `f.toAffinization` is a proper contraction (`IsContraction`). -/
instance instIsContractionToAffinization [IsProper f] :
    _root_.AlgebraicGeometry.IsContraction (toAffinization f) :=
  have : Surjective (toAffinization f) := surjective_of_isProper_of_isIso_c (toAffinization f)
  _root_.AlgebraicGeometry.isContraction_iff.mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Stein Finiteness Theorem.** If `f : X ⟶ Y` is a proper morphism into a locally Noetherian
scheme `Y`, then the affine projection `f.fromAffinization : f.affinization ⟶ Y` is finite. -/
instance instIsFiniteFromAffinization [IsProper f] [IsLocallyNoetherian Y] :
    IsFinite (fromAffinization f) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : (𝟙_ X.Modules).IsCoherent := inferInstance
  have : ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).IsCoherent :=
    f.isCoherent_pushforward_of_isProper (𝟙_ X.Modules)
  change IsFinite f.pushforwardStructureAlgebra.relativeSpecToBase
  rw [CommMon.relativeSpec_finite_iff.{u}]
  intro U hU
  exact (Scheme.Modules.isCoherent_sections_of_isAffineOpen
    ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)) U hU).toFinite

/-- Under properness over a locally Noetherian target, `f.fromAffinization` is also proper. -/
instance instIsProperFromAffinization [IsProper f] [IsLocallyNoetherian Y] :
    IsProper (fromAffinization f) :=
  inferInstance

/-- Canonical comparison morphism `f.affinization ⟶ f.normalization` over `Y`, induced by the
universal property of `f.affinization` applied to the affine morphism `f.fromNormalization`. -/
noncomputable def affinizationToNormalization : affinization f ⟶ f.normalization :=
  affinizationDesc f f.toNormalization f.fromNormalization f.toNormalization_fromNormalization

/-- `f.toAffinization ≫ f.affinizationToNormalization = f.toNormalization`. -/
@[reassoc (attr := simp)]
theorem toAffinization_comp_affinizationToNormalization :
    toAffinization f ≫ f.affinizationToNormalization = f.toNormalization :=
  toAffinization_affinizationDesc f f.toNormalization f.fromNormalization
    f.toNormalization_fromNormalization

/-- `f.affinizationToNormalization ≫ f.fromNormalization = f.fromAffinization`. -/
@[reassoc (attr := simp)]
theorem affinizationToNormalization_comp_fromNormalization :
    f.affinizationToNormalization ≫ f.fromNormalization = fromAffinization f :=
  affinizationDesc_fromAffinization f f.toNormalization f.fromNormalization
    f.toNormalization_fromNormalization

/-- **Stein–Normalization Isomorphism.** When `f : X ⟶ Y` is proper and `Y` is locally
Noetherian, `f.fromAffinization` is finite (hence integral), so `f.affinization` is canonically
isomorphic over `Y` to the relative normalization `f.normalization`. -/
noncomputable def affinizationIsoNormalization [IsProper f] [IsLocallyNoetherian Y] :
    affinization f ≅ f.normalization where
  hom := f.affinizationToNormalization
  inv := f.normalizationDesc (toAffinization f) (fromAffinization f)
    (toAffinization_fromAffinization f).symm
  hom_inv_id := by
    refine affinization_hom_ext f (fromAffinization f) ?_ (Category.id_comp _) ?_
    · rw [Category.assoc, f.normalizationDesc_comp,
        f.affinizationToNormalization_comp_fromNormalization]
    · rw [← Category.assoc, f.toAffinization_comp_affinizationToNormalization,
        f.toNormalization_normalizationDesc, Category.comp_id]
  inv_hom_id := by
    refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_ ?_ (Category.id_comp _)
    · rw [← Category.assoc, f.toNormalization_normalizationDesc,
        f.toAffinization_comp_affinizationToNormalization, Category.comp_id]
    · rw [Category.assoc, f.affinizationToNormalization_comp_fromNormalization,
        f.normalizationDesc_comp]

/-- For proper `f : X ⟶ Y` over a locally Noetherian target `Y`, `f.affinizationToNormalization` is
an isomorphism. -/
instance instIsIsoAffinizationToNormalization [IsProper f] [IsLocallyNoetherian Y] :
    IsIso f.affinizationToNormalization :=
  Iso.isIso_hom f.affinizationIsoNormalization

end SteinFactorization

end AlgebraicGeometry.Scheme.Hom

/-! ### Variety Normalization -/

namespace AlgebraicGeometry.Scheme

section VarietyNormalization

open TauCeti.AlgebraicGeometry

/-- Over any base scheme `S`, the unique normalization lift of a dominant `S`-morphism is itself
an `S`-morphism. -/
instance instIsOverLiftNormalization {Z X S : Scheme.{u}} [IsIntegral Z]
    [IsNormalScheme Z] [IsIntegral X] [Scheme.Over Z S] [Scheme.Over X S] (f : Z ⟶ X)
    [IsDominant f] [Hom.IsOver f S] : Hom.IsOver f.liftNormalization S := by
  rw [Hom.isOver_iff]
  change f.liftNormalization ≫ X.fromNormalization ≫ (X ↘ S) = Z ↘ S
  rw [← Category.assoc, f.liftNormalization_fromNormalization, comp_over]

section OverField

variable (K : Type u) [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- For any algebraic variety `X` over a field `K`, `X.fromNormalization` is finite. -/
theorem isFinite_fromNormalization [X.IsVarietyOver K] [IsIntegral X] :
    IsFinite X.fromNormalization :=
  have : IsNagataScheme X := IsNagataScheme.of_locallyOfFiniteType_field (X ↘ Spec (.of K))
  IsNagataScheme.isFinite_fromNormalization

/-- For any algebraic variety `X` over `K`, `X.fromNormalization` is a modification. -/
theorem isModification_fromNormalization [X.IsVarietyOver K] [IsIntegral X] :
    IsModification X.fromNormalization :=
  have : IsNagataScheme X := IsNagataScheme.of_locallyOfFiniteType_field (X ↘ Spec (.of K))
  IsNagataScheme.isModification_fromNormalization

/-- The normalization `X.normalization` of any `K`-variety is a normal variety over `K`. -/
instance instIsNormalVarietyOverNormalization [X.IsVarietyOver K] [IsIntegral X] :
    PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver (X := X.normalization) K :=
  have : IsFinite X.fromNormalization := isFinite_fromNormalization K
  have : IsSeparated (X.normalization ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @IsSeparated X.fromNormalization (X ↘ Spec (.of K))
      inferInstance inferInstance
  have : LocallyOfFiniteType (X.normalization ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType X.fromNormalization (X ↘ Spec (.of K))
      inferInstance inferInstance
  have : QuasiCompact (X.normalization ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @QuasiCompact X.fromNormalization (X ↘ Spec (.of K))
      inferInstance inferInstance
  { toIsIntegral := inferInstance, toIsNormalScheme := inferInstance }

/-- Normalization preserves properness over `Spec (.of K)`. -/
theorem isProper_normalization [X.IsVarietyOver K] [IsIntegral X]
    [IsProper (X ↘ Spec (.of K))] :
    IsProper (X.normalization ↘ Spec (.of K)) := by
  have : IsFinite X.fromNormalization := isFinite_fromNormalization K
  exact MorphismProperty.comp_mem @IsProper X.fromNormalization (X ↘ Spec (.of K))
    inferInstance inferInstance

private theorem isNormalProjectiveVarietyOver_normalization
    [hP : X.IsProjectiveVarietyOver K] [IsIntegral X] :
    PaperLib.AlgebraicGeometry.Scheme.IsNormalProjectiveVarietyOver
      (X := X.normalization) K := by
  have : X.normalization.IsProjectiveOver K :=
    TauCeti.AlgebraicGeometry.AbelianVariety.isProjectiveOver_normalization X
  have : PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver (X := X.normalization) K :=
    inferInstance
  have : X.normalization.IsProjectiveVarietyOver K :=
    IsProjectiveVarietyOver.of_isProjectiveOver K
  exact ⟨⟩

/-- The normalization of a projective variety over `K` is a normal projective variety over `K`. -/
instance instIsNormalProjectiveVarietyOverNormalization
    [X.IsProjectiveVarietyOver K] [IsIntegral X] :
    PaperLib.AlgebraicGeometry.Scheme.IsNormalProjectiveVarietyOver
      (X := X.normalization) K :=
  isNormalProjectiveVarietyOver_normalization K

private theorem isNormalQuasiProjectiveVarietyOver_normalization
    [hQP : X.IsQuasiProjectiveVarietyOver K] [IsIntegral X] :
    PaperLib.AlgebraicGeometry.Scheme.IsNormalQuasiProjectiveVarietyOver
      (X := X.normalization) K := by
  obtain ⟨Y, oY, hY, j, hjOpen, -, _, hjOver⟩ :=
    (isQuasiProjectiveVarietyOver_iff_exists_isOpenImmersion_isProjectiveVarietyOver K).mp hQP
  let U : Y.Opens := j.opensRange
  have : Nonempty U := ⟨⟨j (Classical.arbitrary X), ⟨_, rfl⟩⟩⟩
  have : IsIntegral Y := hY.toIsVarietyOver.toIsIntegral
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let eXU : X ≅ U.toScheme := j.isoOpensRange
  let eNormXU : X.normalization ≅ U.toScheme.normalization :=
    { hom := eXU.hom.normalizationDomMap, inv := eXU.inv.normalizationDomMap,
      hom_inv_id := by
        have h : (eXU.hom.normalizationDomMap ≫ eXU.inv.normalizationDomMap) ≫
            X.fromNormalization = 𝟙 X.normalization ≫ X.fromNormalization := by
          rw [Category.assoc, Hom.normalizationDomMap_fromNormalization,
            Hom.normalizationDomMap_fromNormalization_assoc, eXU.hom_inv_id,
            Category.comp_id, Category.id_comp]
        have hdom : IsDominant ((eXU.hom.normalizationDomMap ≫ eXU.inv.normalizationDomMap) ≫
            X.fromNormalization) := by rw [h, Category.id_comp]; infer_instance
        exact @Hom.cancel_fromNormalization _ _ _ _ _ _ h hdom,
      inv_hom_id := by
        have h : (eXU.inv.normalizationDomMap ≫ eXU.hom.normalizationDomMap) ≫
            U.toScheme.fromNormalization = 𝟙 U.toScheme.normalization ≫
              U.toScheme.fromNormalization := by
          rw [Category.assoc, Hom.normalizationDomMap_fromNormalization,
            Hom.normalizationDomMap_fromNormalization_assoc, eXU.inv_hom_id,
            Category.comp_id, Category.id_comp]
        have hdom : IsDominant ((eXU.inv.normalizationDomMap ≫ eXU.hom.normalizationDomMap) ≫
            U.toScheme.fromNormalization) := by rw [h, Category.id_comp]; infer_instance
        exact @Hom.cancel_fromNormalization _ _ _ _ _ _ h hdom }
  have heNormXU_over : Hom.IsOver eNormXU.hom (Spec (.of K)) := by
    rw [Hom.isOver_iff]
    change eXU.hom.normalizationDomMap ≫ (U.toScheme.fromNormalization ≫
        (U.ι ≫ (Y ↘ Spec (.of K)))) =
      X.fromNormalization ≫ (X ↘ Spec (.of K))
    rw [Hom.normalizationDomMap_fromNormalization_assoc, Hom.isoOpensRange_hom_ι_assoc, comp_over]
  let eOpen : U.toScheme.normalization ≅ (Y.fromNormalization ⁻¹ᵁ U).toScheme :=
    Y.opensNormalizationIso U
  have heOpen_over : Hom.IsOver eOpen.hom (Spec (.of K)) := by
    rw [Hom.isOver_iff]
    change (Y.opensNormalizationIso U).hom ≫ (Y.fromNormalization ⁻¹ᵁ U).ι ≫
        Y.fromNormalization ≫ (Y ↘ Spec (.of K)) =
      U.toScheme.fromNormalization ≫ U.ι ≫ (Y ↘ Spec (.of K))
    rw [← morphismRestrict_ι_assoc Y.fromNormalization U,
      Y.opensNormalizationIso_hom_morphismRestrict_assoc U]
  let eTotal : X.normalization ≅ (Y.fromNormalization ⁻¹ᵁ U).toScheme :=
    eNormXU ≪≫ eOpen
  have : Hom.IsOver eTotal.hom (Spec (.of K)) := by
    rw [Hom.isOver_iff]
    change (eNormXU.hom ≫ eOpen.hom) ≫ _ = _
    have h1 : eOpen.hom ≫ (Y.fromNormalization ⁻¹ᵁ U).toScheme ↘ Spec (.of K) =
        U.toScheme.normalization ↘ Spec (.of K) := by
      rwa [← Hom.isOver_iff]
    have h2 : eNormXU.hom ≫ U.toScheme.normalization ↘ Spec (.of K) =
        X.normalization ↘ Spec (.of K) := by
      rwa [← Hom.isOver_iff]
    rw [Category.assoc, h1, h2]
  have : Nonempty (Y.fromNormalization ⁻¹ᵁ U) := inferInstance
  have : PaperLib.AlgebraicGeometry.Scheme.IsNormalProjectiveVarietyOver
      (X := Y.normalization) K :=
    instIsNormalProjectiveVarietyOverNormalization K
  exact (PaperLib.AlgebraicGeometry.Scheme.isNormalQuasiProjectiveVarietyOver_iff_of_iso
    K eTotal).mpr inferInstance

/-- The normalization of a quasi-projective variety over `K` is a normal quasi-projective variety
over `K`. -/
instance instIsNormalQuasiProjectiveVarietyOverNormalization
    [X.IsQuasiProjectiveVarietyOver K] [IsIntegral X] :
    PaperLib.AlgebraicGeometry.Scheme.IsNormalQuasiProjectiveVarietyOver
      (X := X.normalization) K :=
  isNormalQuasiProjectiveVarietyOver_normalization K

/-- Normalization preserves algebraic dimension `varietyDim K`. -/
@[simp, grind =]
theorem varietyDim_normalization_eq [X.IsVarietyOver K] [IsIntegral X] :
    X.normalization.varietyDim K = X.varietyDim K := by
  have : IsModification X.fromNormalization := isModification_fromNormalization K
  have : IsBirational X.fromNormalization := inferInstance
  have hbij := ConcreteCategory.bijective_of_isIso X.fromNormalization.functionFieldMap
  let e : X.functionField ≃ₐ[K] X.normalization.functionField :=
    AlgEquiv.ofBijective (X.fromNormalization.functionFieldAlgHom K)
      ⟨fun a b hab ↦ hbij.1 <| by
         simpa only [Scheme.Hom.functionFieldAlgHom_apply] using hab,
       fun y ↦ (hbij.2 y).imp fun x hx ↦ by
         simpa only [Scheme.Hom.functionFieldAlgHom_apply] using hx⟩
  rw [varietyDim_def, varietyDim_def, e.trdeg_eq]

/-- Normalization preserves `topologicalKrullDim`. -/
theorem topologicalKrullDim_normalization_eq [X.IsVarietyOver K] [IsIntegral X] :
    topologicalKrullDim X.normalization = topologicalKrullDim X := by
  have : IsFinite X.fromNormalization := isFinite_fromNormalization K
  have : LocallyOfFiniteType (X.normalization ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType X.fromNormalization (X ↘ Spec (.of K))
      inferInstance inferInstance
  rw [topologicalKrullDim_eq_varietyDim K, topologicalKrullDim_eq_varietyDim K,
    varietyDim_normalization_eq K]

/-- On a `K`-variety `X`, `X.fromNormalization` is an isomorphism iff `X` is a normal variety
over `K`. -/
theorem isIso_fromNormalization_iff_isNormalVarietyOver [hX : X.IsVarietyOver K] [IsIntegral X] :
    IsIso X.fromNormalization ↔
      PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver (X := X) K := by
  rw [X.isIso_fromNormalization_iff_isNormalScheme,
    PaperLib.AlgebraicGeometry.Scheme.isNormalVarietyOver_iff]
  exact ⟨fun hN ↦ ⟨hX, hN⟩, fun h ↦ h.2⟩

end OverField

end VarietyNormalization

end AlgebraicGeometry.Scheme

/-! ### Non-Degenerate Stein and Normalization Witnesses -/

namespace AlgebraicGeometry.RationalMaps

section Witnesses

open TauCeti.AlgebraicGeometry

/-- **Non-normal variety normalization witness**: the rational cuspidal cubic
`X = Spec ℚ[t², t³]` is an integral affine `ℚ`-variety that is not normal (so its normalization
morphism is not an isomorphism), while `X.normalization` is a normal `ℚ`-variety of dimension `1`
with finite modification `X.fromNormalization`. -/
theorem cuspidalCurve_normalization_witness_rat :
    let X : Scheme.{0} := Spec (.of cuspidalSubalgebraRat)
    X.IsVarietyOver ℚ ∧
      ¬ PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver (X := X) ℚ ∧
      ¬ IsIso X.fromNormalization ∧
      PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver (X := X.normalization) ℚ ∧
      IsFinite X.fromNormalization ∧
      IsModification X.fromNormalization ∧
      X.normalization.varietyDim ℚ = 1 := by
  let X : Scheme.{0} := Spec (.of cuspidalSubalgebraRat)
  have hft : Algebra.FiniteType ℚ cuspidalSubalgebraRat := by
    rw [cuspidalSubalgebraRat_def]; exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
  have hvar : X.IsVarietyOver ℚ :=
    (Scheme.isVarietyOver_spec_iff ℚ cuspidalSubalgebraRat).mpr ⟨inferInstance, hft⟩
  have hnotNorm : ¬ PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver (X := X) ℚ := fun h ↦
    Scheme.not_isNormalScheme_spec_cuspidalSubalgebraRat h.toIsNormalScheme
  have hnotIso : ¬ IsIso X.fromNormalization :=
    Scheme.not_isIso_fromNormalization_spec_cuspidalSubalgebraRat
  have hdim : X.varietyDim ℚ = 1 := by
    let ι : Spec (.of ℚ[X]) ⟶ X :=
      Spec.map (CommRingCat.ofHom cuspidalSubalgebraRat.val.toRingHom)
    have : Scheme.Hom.IsOver ι (Spec (.of ℚ)) := by
      rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over, ← Spec.map_comp]
      congr 1
    have : IsDominant ι := isDominant_iff_genericPoint_eq.mpr <| by
      rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext (Ideal.ext fun a ↦ by
        change (a : ℚ[X]) ∈ (⊥ : Ideal ℚ[X]) ↔ a ∈ (⊥ : Ideal cuspidalSubalgebraRat)
        simp)
    have hle1 : X.varietyDim ℚ ≤ (Spec (.of ℚ[X])).varietyDim ℚ :=
      Scheme.varietyDim_le_of_isDominant ℚ ι
    rw [Scheme.varietyDim_spec_polynomial] at hle1
    have hpos : 0 < X.varietyDim ℚ :=
      Nat.pos_of_ne_zero fun h0 ↦ not_subsingleton_iff_nontrivial.mpr
        Scheme.nontrivial_spec_cuspidalSubalgebraRat
        ((Scheme.varietyDim_eq_zero_iff_subsingleton ℚ).mp h0)
    exact le_antisymm hle1 hpos
  have : IsNagataScheme X := IsNagataScheme.of_locallyOfFiniteType_field (X ↘ Spec (.of ℚ))
  refine ⟨hvar, hnotNorm, hnotIso, inferInstance, Scheme.isFinite_fromNormalization ℚ,
    Scheme.isModification_fromNormalization ℚ, ?_⟩
  rw [Scheme.varietyDim_normalization_eq ℚ, hdim]

section

open PaperLib.AlgebraicGeometry.Scheme.Hom (toAffinization fromAffinization)
open scoped PaperLib.AlgebraicGeometry.Scheme.Hom

/-- **Proper non-affine Stein factorization witness**: for `f : ℙ¹_ℚ ↘ Spec ℚ`, the Stein
morphism `f.toAffinization` is a proper contraction that is not an isomorphism, while
`f.fromAffinization` is a finite isomorphism and `f.affinizationToNormalization` is an
isomorphism. -/
theorem projectiveLine_stein_witness_rat :
    let f := projectiveLine ℚ ↘ Spec (.of ℚ)
    _root_.AlgebraicGeometry.IsContraction (toAffinization f) ∧
      IsProper (toAffinization f) ∧
      ¬ IsIso (toAffinization f) ∧
      IsFinite (fromAffinization f) ∧
      IsIso (fromAffinization f) ∧
      IsIso f.affinizationToNormalization := by
  let f := projectiveLine ℚ ↘ Spec (.of ℚ)
  have hnotIso : ¬ IsIso (toAffinization f) :=
    PaperLib.AlgebraicGeometry.not_isIso_toAffinization_projectiveLine_rat
  have hisoBase : IsIso (fromAffinization f) := by
    change IsIso f.pushforwardStructureAlgebra.relativeSpecToBase
    rw [PaperLib.CategoryTheory.CommMon.relativeSpec_isIso_iff]
    intro U _
    have hIsoC : IsIso f.c := IsContraction.isIso_c inferInstance
    have hApp : IsIso (f.c.app (op U)) := NatIso.isIso_app_of_isIso f.c (op U)
    have hc := NatTrans.congr_app f.pushforwardStructureAlgebra_toSectionsPresheaf_comp (op U)
    rw [NatTrans.comp_app] at hc
    have hSec : IsIso (f.pushforwardStructureAlgebra.toSectionsPresheaf.app (op U)) := by
      rw [← hc] at hApp
      exact IsIso.of_isIso_comp_right _
        (f.pushforwardStructureAlgebraPresheafIso.hom.app (op U))
    have hbij := ConcreteCategory.bijective_of_isIso
      (f.pushforwardStructureAlgebra.toSectionsPresheaf.app (op U))
    rwa [CommMon.toSectionsPresheaf_app] at hbij
  exact ⟨inferInstance, inferInstance, hnotIso, inferInstance, hisoBase, inferInstance⟩

end

end Witnesses

end AlgebraicGeometry.RationalMaps
