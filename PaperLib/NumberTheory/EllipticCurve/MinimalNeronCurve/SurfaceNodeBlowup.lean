/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Extension.Cotangent.LocalizationAway
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Unramified.LocalStructure
public import TauCeti.AlgebraicGeometry.Blowup.BaseChange
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.Blowup.Restriction
public import TauCeti.AlgebraicGeometry.Curves.Node.Descent
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.Curves.Node.SingularLocus
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Base
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Etale
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Descent
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Fiber
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.RingTheory.Extension.Cotangent.Rank
public import TauCeti.RingTheory.Extension.Presentation.LocalizationAway
public import TauCeti.RingTheory.Finiteness.Nakayama
public import TauCeti.RingTheory.Flat.Annihilator
public import TauCeti.RingTheory.Node.Blowup
public import TauCeti.RingTheory.Syntomic.Descent
public import TauCeti.RingTheory.Syntomic.Fiber
public import TauCeti.RingTheory.Syntomic.Localization

/-!
# Iterated Node Blowup Over Two-Dimensional Regular Bases

For a nodal relative curve `X ⟶ Spec B` over a two-dimensional regular base `Spec B` (such as a
smooth relative curve over `Spec ℤ[1/L]`) and a finitely generated radical divisor ideal
`I_red : Ideal B`, this module develops the canonical iterated blowup engine resolving all thick
nodes `u v = u₀ · πⁿ` (`n ≥ 2`) along `V(I_red)` while leaving smooth points and regular
thickness-`1` nodes `u v = u₀ · π` untouched:

1. **Ideal-Sheaf Colon & Canonical Non-Regular Node Center**:
   - Proves flat base change `(I.map φ).colon (J.map φ) = (I.colon J).map φ` for any finitely
     generated ideal `J`, and defines `idealSheafColonTop I J₀ hJ₀` commuting with all flat
     pullbacks;
   - Defines `nonRegularNodeCenter B I_red hI X := Sing(X/B) ⊔ I_red·𝒪_X ⊔ (Sing(X/B) : I_red·𝒪_X)`,
     which commutes with all étale morphisms and flat base changes, equals `⊤` on smooth points
     and thickness-`1` nodes `u v = u₀ · π`, and equals `NodeAlgebra.originIdeal π (u₀ · πⁿ)` on
     every thick node `u v = u₀ · πⁿ` (`n ≥ 2`, `π ∈ nonZeroDivisors`).
2. **Étale Source Descent for Syntomic and Nodal Morphisms**:
   - Proves `syntomicOfRelativeDimension_of_etale_surjective` and
     `atWorstNodalOfRelativeDimensionOne_of_etale_surjective` via standard-étale square-zero
     deformations and the Jacobi–Zariski conormal sequence.
3. **Bounded Node Thickness and Affine Blowup Comparison**:
   - Defines `HasBoundedNodeThickness` for étale-local node charts
     `Spec (NodeAlgebra R' (u * π ^ k))` (`1 ≤ k ≤ n`) and constructs `blowupOfIdealTopIsoProj`
     identifying the ideal-sheaf blowup of `Spec A` with `Proj (reesAlgebra.grade J)`.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Mathematics 349, Springer, 1973, Chapitre II & VII.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, §4.3 & §9.3.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TensorProduct
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace PaperLib.NumberTheory.EllipticCurve.MinimalNeronCurve

universe u

/-! ### 1. Flat Base Change of Ideal Colons and Ideal-Sheaf Pullbacks -/

section IdealColon

/-- **Flat base change of ideal colons**: for any flat `R`-algebra `S`, any ideal `I : Ideal R`,
and any finitely generated ideal `J : Ideal R`, `(I S) : (J S) = (I : J) S`. -/
theorem ideal_colon_map_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (I J : Ideal R) (hJ : J.FG) :
    (I.map (algebraMap R S)).colon (J.map (algebraMap R S)) = (I.colon J).map (algebraMap R S) := by
  classical
  obtain ⟨s, rfl⟩ := hJ
  let g : s → R ⧸ I := fun x ↦ Ideal.Quotient.mk I x.1
  let e : S ⊗[R] (R ⧸ I) ≃ₗ[S] S ⧸ I.map (algebraMap R S) :=
    (TensorProduct.AlgebraTensorModule.tensorQuotEquivQuotMapSMul
      (R := R) (S := S) (N := S) I).trans
      (Submodule.quotEquivOfEq _ _ (by
        change Ideal.map (algebraMap R S) I * (⊤ : Ideal S) = Ideal.map (algebraMap R S) I
        exact Ideal.mul_top _))
  have he_tmul (r : R) : e ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S r) := by
    simp only [e, LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.tensorQuotEquivQuotMapSMul_tmul_mk,
      Submodule.quotEquivOfEq_mk, Algebra.smul_def, mul_one]; rfl
  have hcolR : I.colon (Ideal.span (s : Set R)) = (Submodule.span R (Set.range g)).annihilator := by
    ext r
    simp only [Submodule.mem_colon, Submodule.mem_annihilator_span, Set.mem_range,
      forall_exists_index, g, Subtype.forall]
    refine ⟨fun hr _ x hx h ↦ h ▸ Ideal.Quotient.eq_zero_iff_mem.mpr (hr x (Ideal.subset_span hx)),
      fun hr y hy ↦ Submodule.span_induction (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp
          (hr _ x hx rfl)) (by simp) (fun _ _ _ _ ha hb ↦ by rw [smul_add]; exact I.add_mem ha hb)
        (fun a _ _ hb ↦ by rw [smul_eq_mul, smul_eq_mul, mul_left_comm]; exact I.mul_mem_left a hb)
        hy⟩
  have hcolS : (I.map (algebraMap R S)).colon ((Ideal.span (s : Set R)).map (algebraMap R S)) =
      (Submodule.span S (Set.range fun x : s ↦ (1 : S) ⊗ₜ[R] g x)).annihilator := by
    ext a
    simp only [Submodule.mem_colon, Ideal.map_span, Submodule.mem_annihilator_span,
      Set.mem_range, forall_exists_index, Subtype.forall, g]
    refine ⟨fun ha _ x hx h ↦ ?_, fun ha y hy ↦ ?_⟩
    · subst h; apply e.injective
      rw [map_zero, LinearEquiv.map_smul, he_tmul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (ha _ (Ideal.subset_span ⟨x, hx, rfl⟩))
    · refine Submodule.span_induction (fun z hz ↦ ?_) (by simp) (fun _ _ _ _ hu hv ↦ by
        rw [smul_add]; exact (I.map _).add_mem hu hv) (fun u _ _ hv ↦ by
        rw [smul_eq_mul, smul_eq_mul, mul_left_comm]; exact (I.map _).mul_mem_left u hv) hy
      rcases hz with ⟨x, hx, rfl⟩
      have h0 := congrArg e (ha _ x hx rfl)
      rw [map_zero, LinearEquiv.map_smul, he_tmul] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw [hcolS, hcolR]; exact TauCeti.annihilator_flat_baseChange_generators g

/-- Colon of an ideal sheaf `I` on `X` by the ideal sheaf generated by a finitely generated ideal
`J₀ : Ideal Γ(X, ⊤)` of global sections. -/
def idealSheafColonTop {X : Scheme.{u}} (I : X.IdealSheafData) (J₀ : Ideal Γ(X, ⊤))
    (hJ₀ : J₀.FG) : X.IdealSheafData where
  ideal U := (I.ideal U).colon
    (J₀.map (X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op).hom : Ideal Γ(X, U))
  map_ideal_basicOpen U f := by
    let φ := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
    let _ : Algebra Γ(X, U) Γ(X, X.basicOpen f) := φ.toAlgebra
    have _ : IsLocalization.Away f Γ(X, X.basicOpen f) := U.2.isLocalization_basicOpen f
    have _ : Module.Flat Γ(X, U) Γ(X, X.basicOpen f) := IsLocalization.flat _ (Submonoid.powers f)
    have hcomp : (X.presheaf.map (homOfLE (le_top : X.basicOpen f ≤ ⊤)).op).hom =
        (algebraMap Γ(X, U) Γ(X, X.basicOpen f)).comp
          (X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op).hom := by
      rw [show algebraMap Γ(X, U) Γ(X, X.basicOpen f) = φ from rfl, ← CommRingCat.hom_comp,
        ← Functor.map_comp]; rfl
    have hI' : (I.ideal U).map (algebraMap Γ(X, U) Γ(X, X.basicOpen f)) =
        I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
    change ((I.ideal U).colon
        (J₀.map (X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op).hom : Ideal Γ(X, U))).map
        (algebraMap Γ(X, U) Γ(X, X.basicOpen f)) = _
    rw [← ideal_colon_map_of_flat (I.ideal U) _ (hJ₀.map _), hI', Ideal.map_map]
    congr 2; exact hcomp.symm ▸ rfl

@[simp]
theorem idealSheafColonTop_ideal {X : Scheme.{u}} (I : X.IdealSheafData) (J₀ : Ideal Γ(X, ⊤))
    (hJ₀ : J₀.FG) (U : X.affineOpens) :
    (idealSheafColonTop I J₀ hJ₀).ideal U =
      (I.ideal U).colon
        (J₀.map (X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op).hom : Ideal Γ(X, U)) := (rfl)

/-- **Flat pullback of `idealSheafColonTop`**: for any flat morphism `g : X' ⟶ X`,
`(I : J₀·𝒪_X).comap g = (I.comap g) : (g* J₀)·𝒪_{X'}`. -/
theorem idealSheafColonTop_comap_of_flat {X' X : Scheme.{u}} (g : X' ⟶ X) [Flat g]
    (I : X.IdealSheafData) (J₀ : Ideal Γ(X, ⊤)) (hJ₀ : J₀.FG) :
    (idealSheafColonTop I J₀ hJ₀).comap g =
      idealSheafColonTop (I.comap g) (J₀.map g.appTop.hom) (hJ₀.map _) := by
  refine Scheme.IdealSheafData.ext_of_comap_fromSpec_over g fun U V hVU ↦ ?_
  rw [Scheme.IdealSheafData.comap_comap_fromSpec_eq_ofIdealTop _ g U.2 V.2 hVU,
    Scheme.IdealSheafData.comap_fromSpec_eq_ofIdealTop _ V.2]
  congr 2
  rw [idealSheafColonTop_ideal, idealSheafColonTop_ideal,
    Scheme.IdealSheafData.ideal_comap_of_le I g U V hVU]
  have hfl : (g.appLE U.1 V.1 hVU).hom.Flat :=
    (HasRingHomProperty.iff_appLE (P := @Flat)).mp inferInstance U V hVU
  let _ : Algebra Γ(X, U) Γ(X', V) := (g.appLE U.1 V.1 hVU).hom.toAlgebra
  have _ : Module.Flat Γ(X, U) Γ(X', V) := RingHom.flat_algebraMap_iff.mp hfl
  have hnat : (algebraMap Γ(X, U) Γ(X', V)).comp
      (X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op).hom =
      (X'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom.comp g.appTop.hom := by
    change (g.appLE U.1 V.1 hVU).hom.comp _ = _
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    congr 1
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE, Scheme.Hom.appTop]
    rfl
  change ((I.ideal U).colon
      (J₀.map (X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op).hom : Ideal Γ(X, U))).map
      (algebraMap Γ(X, U) Γ(X', V)) = _
  rw [← ideal_colon_map_of_flat (I.ideal U) _ (hJ₀.map _), Ideal.map_map, Ideal.map_map, hnat]
  rfl

/-- Blowing up along the unit ideal sheaf `⊤` is an isomorphism. -/
theorem isIso_blowupToBase_top (X : Scheme.{u}) :
    IsIso (⊤ : X.IdealSheafData).blowupToBase := by
  have _ : IsIso ((⊤ : X.IdealSheafData).blowupToBase ∣_ (⊤ : X.Opens)) :=
    (⊤ : X.IdealSheafData).isIso_blowupToBase_restrict_of_disjoint_support (by simp)
  have hpre : (⊤ : X.IdealSheafData).blowupToBase ⁻¹ᵁ (⊤ : X.Opens) = ⊤ := Scheme.Hom.preimage_top _
  have hι : (Scheme.topIso _).inv ≫ eqToHom (congrArg Scheme.Opens.toScheme hpre.symm) ≫
      ((⊤ : X.IdealSheafData).blowupToBase ⁻¹ᵁ (⊤ : X.Opens)).ι = 𝟙 _ := by
    have hgen : ∀ {U : (⊤ : X.IdealSheafData).blowup.Opens} (hU : U = ⊤),
        eqToHom (congrArg Scheme.Opens.toScheme hU.symm) ≫ U.ι =
          (⊤ : (⊤ : X.IdealSheafData).blowup.Opens).ι := by rintro U rfl; simp
    rw [hgen hpre]; exact (Scheme.topIso _).inv_hom_id
  have hm := morphismRestrict_ι (⊤ : X.IdealSheafData).blowupToBase (⊤ : X.Opens)
  have heq : (⊤ : X.IdealSheafData).blowupToBase =
      (Scheme.topIso _).inv ≫ eqToHom (congrArg Scheme.Opens.toScheme hpre.symm) ≫
        ((⊤ : X.IdealSheafData).blowupToBase ∣_ (⊤ : X.Opens)) ≫ (Scheme.topIso _).hom := by
    rw [show ((⊤ : X.IdealSheafData).blowupToBase ∣_ (⊤ : X.Opens)) ≫ (Scheme.topIso _).hom =
      _ from hm, ← Category.assoc (eqToHom _), ← Category.assoc (Scheme.topIso _).inv,
      Category.assoc (Scheme.topIso _).inv,
      ← Category.assoc _ _ (⊤ : X.IdealSheafData).blowupToBase, hι, Category.id_comp]
  rw [heq]; infer_instance

end IdealColon

/-! ### 2. Canonical Non-Regular Node Center `nonRegularNodeCenter` -/

section NonRegularCenter

/-- **Canonical non-regular node center** on a relative curve `X ⟶ Spec B` over an affine base
`Spec B` with finitely generated divisor ideal `I_red : Ideal B`:
`Sing(X/B) ⊔ I_red·𝒪_X ⊔ (Sing(X/B) : I_red·𝒪_X)`.
It equals `⊤` on the smooth locus and at every regular thickness-`1` node `u v = u₀ · π`, and
equals `NodeAlgebra.originIdeal π (u₀ · πⁿ)` at every thick node `u v = u₀ · πⁿ` (`n ≥ 2`). -/
def nonRegularNodeCenter (B : Type u) [CommRing B] (I_red : Ideal B) (hI : I_red.FG)
    (X : Scheme.{u}) [X.Over (Spec (.of B))]
    [Flat (X ↘ Spec (.of B))] [LocallyOfFinitePresentation (X ↘ Spec (.of B))]
    [PureRelativeDimension 1 (X ↘ Spec (.of B))] : X.IdealSheafData :=
  let J₀ : Ideal Γ(X, ⊤) :=
    (I_red.map (Scheme.ΓSpecIso (.of B)).inv.hom).map (X ↘ Spec (.of B)).appTop.hom
  X.singularLocus B ⊔ Scheme.IdealSheafData.ofIdealTop J₀ ⊔
    idealSheafColonTop (X.singularLocus B) J₀ ((hI.map _).map _)

private theorem nonRegularNodeCenter_comap_aux {B B' : Type u} [CommRing B] [CommRing B']
    [Algebra B B'] (I_red : Ideal B) (hI : I_red.FG) {X X' : Scheme.{u}}
    [X.Over (Spec (.of B))] [X'.Over (Spec (.of B'))]
    [Flat (X ↘ Spec (.of B))] [LocallyOfFinitePresentation (X ↘ Spec (.of B))]
    [PureRelativeDimension 1 (X ↘ Spec (.of B))]
    [Flat (X' ↘ Spec (.of B'))] [LocallyOfFinitePresentation (X' ↘ Spec (.of B'))]
    [PureRelativeDimension 1 (X' ↘ Spec (.of B'))]
    (g : X' ⟶ X) [Flat g]
    (hcomm : (X' ↘ Spec (.of B')) ≫ Spec.map (CommRingCat.ofHom (algebraMap B B')) =
      g ≫ (X ↘ Spec (.of B)))
    (hsing : (X.singularLocus B).comap g = X'.singularLocus B') :
    (nonRegularNodeCenter B I_red hI X).comap g =
      nonRegularNodeCenter B' (I_red.map (algebraMap B B')) (hI.map _) X' := by
  have hJ : ((I_red.map (Scheme.ΓSpecIso (.of B)).inv.hom).map (X ↘ Spec (.of B)).appTop.hom).map
      g.appTop.hom = ((I_red.map (algebraMap B B')).map (Scheme.ΓSpecIso (.of B')).inv.hom).map
        (X' ↘ Spec (.of B')).appTop.hom := by
    rw [Ideal.map_map, Ideal.map_map, Ideal.map_map, Ideal.map_map]; congr 1
    change ((Scheme.ΓSpecIso (.of B)).inv ≫ (X ↘ Spec (.of B)).appTop ≫ g.appTop).hom =
      (CommRingCat.ofHom (algebraMap B B') ≫ (Scheme.ΓSpecIso (.of B')).inv ≫
        (X' ↘ Spec (.of B')).appTop).hom
    congr 1
    rw [← Scheme.Hom.comp_appTop, ← hcomm, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality]
  unfold nonRegularNodeCenter
  rw [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_sup, hsing,
    Scheme.IdealSheafData.comap_ofIdealTop, idealSheafColonTop_comap_of_flat g, hsing]
  simp only [hJ]

/-- `nonRegularNodeCenter` commutes with every étale morphism `g : X' ⟶ X` lying over a formally
étale (or étale) base map `Spec B' ⟶ Spec B`. -/
theorem nonRegularNodeCenter_comap_of_etale_base {B B' : Type u} [CommRing B] [CommRing B']
    [Algebra B B'] [Algebra.Etale B B'] (I_red : Ideal B) (hI : I_red.FG)
    {X X' : Scheme.{u}} [X.Over (Spec (.of B))] [X'.Over (Spec (.of B'))]
    [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of B))]
    [Flat (X ↘ Spec (.of B))] [LocallyOfFinitePresentation (X ↘ Spec (.of B))]
    [PureRelativeDimension 1 (X ↘ Spec (.of B))]
    [Flat (X' ↘ Spec (.of B'))] [LocallyOfFinitePresentation (X' ↘ Spec (.of B'))]
    [PureRelativeDimension 1 (X' ↘ Spec (.of B'))]
    (g : X' ⟶ X) [Etale g]
    (hcomm : (X' ↘ Spec (.of B')) ≫ Spec.map (CommRingCat.ofHom (algebraMap B B')) =
      g ≫ (X ↘ Spec (.of B))) :
    (nonRegularNodeCenter B I_red hI X).comap g =
      nonRegularNodeCenter B' (I_red.map (algebraMap B B')) (hI.map _) X' := by
  let _ : X'.Over (Spec (.of B)) := ⟨g ≫ (X ↘ Spec (.of B))⟩
  have _ : g.IsOver (Spec (.of B)) := ⟨rfl⟩
  have _ : Flat (X' ↘ Spec (.of B)) := inferInstanceAs (Flat (g ≫ (X ↘ Spec (.of B))))
  have _ : LocallyOfFinitePresentation (X' ↘ Spec (.of B)) :=
    inferInstanceAs (LocallyOfFinitePresentation (g ≫ (X ↘ Spec (.of B))))
  have _ : SyntomicOfRelativeDimension 1 (X' ↘ Spec (.of B)) :=
    zero_add 1 ▸ inferInstanceAs (SyntomicOfRelativeDimension (0 + 1) (g ≫ (X ↘ Spec (.of B))))
  have _ : PureRelativeDimension 1 (X' ↘ Spec (.of B)) := inferInstance
  refine nonRegularNodeCenter_comap_aux I_red hI g hcomm ?_
  rw [← Scheme.singularLocus_eq_comap_of_etale (R := B) g]
  exact Scheme.singularLocus_eq_of_formallyUnramified_base hcomm

/-- Special case over a fixed base `Spec B`: `nonRegularNodeCenter` commutes with every étale
morphism `g : Y ⟶ X` over `Spec B`. -/
theorem nonRegularNodeCenter_comap_of_etale {B : Type u} [CommRing B] (I_red : Ideal B)
    (hI : I_red.FG) {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of B))] [Scheme.Over Y (Spec (.of B))]
    [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of B))]
    [Flat (X ↘ Spec (.of B))] [LocallyOfFinitePresentation (X ↘ Spec (.of B))]
    [PureRelativeDimension 1 (X ↘ Spec (.of B))]
    [Flat (Y ↘ Spec (.of B))] [LocallyOfFinitePresentation (Y ↘ Spec (.of B))]
    [PureRelativeDimension 1 (Y ↘ Spec (.of B))]
    (g : Y ⟶ X) [Etale g] [g.IsOver (Spec (.of B))] :
    (nonRegularNodeCenter B I_red hI X).comap g = nonRegularNodeCenter B I_red hI Y := by
  have hcomm : (Y ↘ Spec (.of B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap B B)) =
      g ≫ (X ↘ Spec (.of B)) := by
    rw [show Spec.map (CommRingCat.ofHom (algebraMap B B)) = 𝟙 (Spec (.of B)) from Spec.map_id _,
      Category.comp_id]
    exact ((g.isOver_iff (S := Spec (.of B))).mp inferInstance).symm
  simpa using nonRegularNodeCenter_comap_of_etale_base I_red hI g hcomm

/-- `nonRegularNodeCenter` commutes with flat base change along `Spec B' ⟶ Spec B`. -/
theorem nonRegularNodeCenter_comap_of_isPullback {B B' : Type u} [CommRing B] [CommRing B']
    [Algebra B B'] [Module.Flat B B'] (I_red : Ideal B) (hI : I_red.FG)
    {X Y : Scheme.{u}} [X.Over (Spec (.of B))] [Y.Over (Spec (.of B'))]
    [Flat (X ↘ Spec (.of B))] [LocallyOfFinitePresentation (X ↘ Spec (.of B))]
    [PureRelativeDimension 1 (X ↘ Spec (.of B))]
    [Flat (Y ↘ Spec (.of B'))] [LocallyOfFinitePresentation (Y ↘ Spec (.of B'))]
    [PureRelativeDimension 1 (Y ↘ Spec (.of B'))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of B')) (X ↘ Spec (.of B))
      (Spec.map (CommRingCat.ofHom (algebraMap B B')))) :
    (nonRegularNodeCenter B I_red hI X).comap g =
      nonRegularNodeCenter B' (I_red.map (algebraMap B B')) (hI.map _) Y := by
  have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap B B'))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have _ : Flat g := MorphismProperty.of_isPullback H.flip inferInstance
  exact nonRegularNodeCenter_comap_aux I_red hI g H.w.symm
    (Scheme.singularLocus_eq_comap_of_isPullback H).symm

/-- The support of `nonRegularNodeCenter` is contained in the singular locus of `X ↘ Spec B`. -/
theorem support_nonRegularNodeCenter_le_singularLocus {B : Type u} [CommRing B] (I_red : Ideal B)
    (hI : I_red.FG) (X : Scheme.{u}) [X.Over (Spec (.of B))] [Flat (X ↘ Spec (.of B))]
    [LocallyOfFinitePresentation (X ↘ Spec (.of B))] [PureRelativeDimension 1 (X ↘ Spec (.of B))] :
    (nonRegularNodeCenter B I_red hI X).support ≤ (X.singularLocus B).support :=
  Scheme.IdealSheafData.support_antitone (le_sup_of_le_left le_sup_left)

/-- The support of `nonRegularNodeCenter` is contained in the preimage of `V(I_red)`. -/
theorem support_nonRegularNodeCenter_le_preimage {B : Type u} [CommRing B] (I_red : Ideal B)
    (hI : I_red.FG) (X : Scheme.{u}) [X.Over (Spec (.of B))] [Flat (X ↘ Spec (.of B))]
    [LocallyOfFinitePresentation (X ↘ Spec (.of B))] [PureRelativeDimension 1 (X ↘ Spec (.of B))] :
    (nonRegularNodeCenter B I_red hI X).support ≤
      ((Scheme.IdealSheafData.ofIdealTop (I_red.map (Scheme.ΓSpecIso (.of B)).inv.hom)).comap
        (X ↘ Spec (.of B))).support :=
  Scheme.IdealSheafData.support_antitone <| by
    rw [Scheme.IdealSheafData.comap_ofIdealTop]; exact le_sup_of_le_left le_sup_right

/-- The blowup along `nonRegularNodeCenter` is an isomorphism over any open `U ⊆ X` disjoint
from `(X ↘ Spec B)⁻¹ (V(I_red))`. -/
theorem isIso_blowupToBase_nonRegularNodeCenter_restrict {B : Type u} [CommRing B]
    (I_red : Ideal B) (hI : I_red.FG) (X : Scheme.{u}) [X.Over (Spec (.of B))]
    [Flat (X ↘ Spec (.of B))] [LocallyOfFinitePresentation (X ↘ Spec (.of B))]
    [PureRelativeDimension 1 (X ↘ Spec (.of B))] {U : X.Opens}
    (hU : Disjoint (U : Set X)
      (((Scheme.IdealSheafData.ofIdealTop (I_red.map (Scheme.ΓSpecIso (.of B)).inv.hom)).comap
        (X ↘ Spec (.of B))).support : Set X)) :
    IsIso ((nonRegularNodeCenter B I_red hI X).blowupToBase ∣_ U) :=
  (nonRegularNodeCenter B I_red hI X).isIso_blowupToBase_restrict_of_disjoint_support
    (hU.mono_right (support_nonRegularNodeCenter_le_preimage I_red hI X))

/-- Algebraic colon computation on `NodeAlgebra R (u * π^n)`:
- For `n ≤ 1`, `(x, y) ⊔ (π) ⊔ ((x, y) : (π)) = ⊤`.
- For `n ≥ 2` and `π ∈ nonZeroDivisors R`,
  `(x, y) ⊔ (π) ⊔ ((x, y) : (π)) = originIdeal π (u * π^n)`. -/
private theorem nodeAlgebra_center_ideal_eq_top_of_le_one {R : Type u} [CommRing R]
    (π : R) (u : Rˣ) {n : ℕ} (hn : n ≤ 1) :
    let a : R := (u : R) * π ^ n
    let S : Ideal (NodeAlgebra R a) := Ideal.span {NodeAlgebra.coord a 0, NodeAlgebra.coord a 1}
    let J : Ideal (NodeAlgebra R a) := Ideal.span {algebraMap R (NodeAlgebra R a) π}
    S ⊔ J ⊔ S.colon J = ⊤ := by
  dsimp only; set a : R := (u : R) * π ^ n
  set S : Ideal (NodeAlgebra R a) := Ideal.span {NodeAlgebra.coord a 0, NodeAlgebra.coord a 1}
  rw [Ideal.eq_top_iff_one]; refine Ideal.mem_sup_right (Submodule.mem_colon.mpr fun y hy ↦ ?_)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy; rw [one_smul]
  have haS : algebraMap R (NodeAlgebra R a) a ∈ S := by
    rw [← NodeAlgebra.coord_zero_mul_coord_one a]
    exact S.mul_mem_right _ (Ideal.subset_span (by simp))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · have h1 : (1 : NodeAlgebra R a) ∈ S := by
      have : (u : R) = a := by simp [a]
      rw [← map_one (algebraMap R (NodeAlgebra R a)), ← u.inv_mul, map_mul, this]
      exact S.mul_mem_left _ haS
    exact S.mul_mem_left _ (S.mul_mem_left _ h1 |> fun h ↦ by simpa using h)
  · have hπS : algebraMap R (NodeAlgebra R a) π ∈ S := by
      have : (u⁻¹ : Rˣ).val * a = π := by simp [a, ← mul_assoc]
      rw [← this, map_mul]; exact S.mul_mem_left _ haS
    exact S.mul_mem_right _ hπS

private theorem nodeAlgebra_center_ideal_eq_originIdeal {R : Type u} [CommRing R]
    {π : R} (hπ : π ∈ nonZeroDivisors R) (u : Rˣ) {n : ℕ} (hn : 2 ≤ n) :
    let a : R := (u : R) * π ^ n
    let S : Ideal (NodeAlgebra R a) := Ideal.span {NodeAlgebra.coord a 0, NodeAlgebra.coord a 1}
    let J : Ideal (NodeAlgebra R a) := Ideal.span {algebraMap R (NodeAlgebra R a) π}
    S ⊔ J ⊔ S.colon J = NodeAlgebra.originIdeal π a := by
  dsimp only; set a : R := (u : R) * π ^ n
  set S : Ideal (NodeAlgebra R a) := Ideal.span {NodeAlgebra.coord a 0, NodeAlgebra.coord a 1}
  set J : Ideal (NodeAlgebra R a) := Ideal.span {algebraMap R (NodeAlgebra R a) π}
  have hSJ : S ⊔ J = NodeAlgebra.originIdeal π a := by
    rw [NodeAlgebra.originIdeal_def, ← Ideal.span_union]; congr 1; ext z; simp [or_comm]
  rw [hSJ]; refine sup_eq_left.mpr fun z hz ↦ ?_
  have hπz : algebraMap R (NodeAlgebra R a) π * z ∈ S := by
    have h1 := (Submodule.mem_colon.mp hz) _ (Ideal.mem_span_singleton_self _)
    rwa [smul_eq_mul, mul_comm] at h1
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (NodeAlgebra.evalZero a z)
  have hker : RingHom.ker (NodeAlgebra.evalZero a).toRingHom = S := by
    rw [← NodeAlgebra.jacobianIdeal_eq_ker_evalZero a, NodeAlgebra.jacobianIdeal_def]
  have hz_sub : z - algebraMap R (NodeAlgebra R a) r ∈ S := by
    rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      (NodeAlgebra.evalZero a).commutes r, ← hr, Ideal.Quotient.algebraMap_eq, sub_self]
  have hπr_mem : algebraMap R (NodeAlgebra R a) (π * r) ∈ S := by
    rw [map_mul, show algebraMap R (NodeAlgebra R a) π * algebraMap R (NodeAlgebra R a) r =
      algebraMap R (NodeAlgebra R a) π * z -
        algebraMap R (NodeAlgebra R a) π * (z - algebraMap R (NodeAlgebra R a) r) by ring]
    exact S.sub_mem hπz (S.mul_mem_left _ hz_sub)
  have hπr_zero : Ideal.Quotient.mk (Ideal.span {a}) (π * r) = 0 := by
    have h1 := RingHom.mem_ker.mp (hker.symm ▸ hπr_mem)
    simpa [AlgHom.commutes] using h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hπr_zero)
  have hr_dvd : π ∣ r := by
    have hn2 : n = (n - 2) + 2 := by omega
    have hmul : π * r = π * ((u : R) * π ^ (n - 2) * π * c) := by
      calc π * r = a * c := hc
        _ = (u : R) * π ^ ((n - 2) + 2) * c := by rw [← hn2]
        _ = π * ((u : R) * π ^ (n - 2) * π * c) := by rw [pow_add, pow_two]; ring
    have hreg : IsLeftRegular π := (Commute.isRegular_iff (Commute.all _)).mp
      (isRegular_iff_mem_nonZeroDivisors.mpr hπ)
    exact ⟨(u : R) * π ^ (n - 2) * c, by rw [hreg hmul]; ring⟩
  obtain ⟨d, rfl⟩ := hr_dvd
  rw [show z = algebraMap R (NodeAlgebra R a) (π * d) +
    (z - algebraMap R (NodeAlgebra R a) (π * d)) by ring]
  refine (NodeAlgebra.originIdeal π a).add_mem ?_ (hSJ ▸ Ideal.mem_sup_left hz_sub)
  rw [map_mul]
  exact (NodeAlgebra.originIdeal π a).mul_mem_right _ (NodeAlgebra.algebraMap_mem_originIdeal π a)

instance nodeSpecFlat {R : Type u} [CommRing R] (a : R) :
    Flat (Spec (.of (NodeAlgebra R a)) ↘ Spec (.of R)) := NodeAlgebra.flat_spec a

instance nodeSpecLFP {R : Type u} [CommRing R] (a : R) :
    LocallyOfFinitePresentation (Spec (.of (NodeAlgebra R a)) ↘ Spec (.of R)) :=
  NodeAlgebra.locallyOfFinitePresentation_spec a

instance nodeSpecPureDim {R : Type u} [CommRing R] (a : R) :
    PureRelativeDimension 1 (Spec (.of (NodeAlgebra R a)) ↘ Spec (.of R)) :=
  NodeAlgebra.pureRelativeDimension_spec a

private theorem presheaf_map_top_id (X : Scheme.{u}) :
    (X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op).hom = RingHom.id _ := by
  have h1 : homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤) = 𝟙 _ := rfl
  rw [h1, op_id, CategoryTheory.Functor.map_id]; rfl

private theorem nonRegularNodeCenter_nodeAlgebra_ideal_top {R : Type u} [CommRing R]
    (π a : R) :
    (nonRegularNodeCenter R (Ideal.span {π}) (Submodule.fg_span_singleton π)
      (Spec (.of (NodeAlgebra R a)))).ideal ⟨⊤, isAffineOpen_top _⟩ =
    (let S : Ideal (NodeAlgebra R a) := Ideal.span {NodeAlgebra.coord a 0, NodeAlgebra.coord a 1}
     let J : Ideal (NodeAlgebra R a) := Ideal.span {algebraMap R (NodeAlgebra R a) π}
     (S ⊔ J ⊔ S.colon J).map (Scheme.ΓSpecIso (.of (NodeAlgebra R a))).inv.hom) := by
  let e := (Scheme.ΓSpecIso (.of (NodeAlgebra R a))).symm.commRingCatIsoToRingEquiv
  set J₀ : Ideal Γ(Spec (.of (NodeAlgebra R a)), ⊤) :=
    ((Ideal.span {π}).map (Scheme.ΓSpecIso (.of R)).inv.hom).map
      (Spec (.of (NodeAlgebra R a)) ↘ Spec (.of R)).appTop.hom
  have hS : ((Spec (.of (NodeAlgebra R a))).singularLocus R).ideal ⟨⊤, isAffineOpen_top _⟩ =
      (Ideal.span {NodeAlgebra.coord a 0, NodeAlgebra.coord a 1}).map e.toRingHom := by
    rw [NodeAlgebra.singularLocus_ideal_top a]; rfl
  have hJ : J₀ = (Ideal.span {algebraMap R (NodeAlgebra R a) π}).map e.toRingHom := by
    dsimp only [J₀]
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    congr 2
    change ((Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R (NodeAlgebra R a)))).appTop).hom π =
      (CommRingCat.ofHom (algebraMap R (NodeAlgebra R a)) ≫
        (Scheme.ΓSpecIso (.of (NodeAlgebra R a))).inv).hom π
    rw [Scheme.ΓSpecIso_inv_naturality]
  have hcol : (((Spec (.of (NodeAlgebra R a))).singularLocus R).ideal ⟨⊤, isAffineOpen_top _⟩).colon
      (J₀ : Ideal Γ(Spec (.of (NodeAlgebra R a)), ⊤)) =
      ((Ideal.span {NodeAlgebra.coord a 0, NodeAlgebra.coord a 1}).colon
        (Ideal.span {algebraMap R (NodeAlgebra R a) π})).map e.toRingHom := by
    rw [hS, hJ]
    let _ : Algebra (NodeAlgebra R a) Γ(Spec (.of (NodeAlgebra R a)), ⊤) := e.toRingHom.toAlgebra
    let eLin : NodeAlgebra R a ≃ₗ[NodeAlgebra R a] Γ(Spec (.of (NodeAlgebra R a)), ⊤) :=
      { e with map_smul' := fun r x ↦ map_mul e r x }
    have _ : Module.Flat (NodeAlgebra R a) Γ(Spec (.of (NodeAlgebra R a)), ⊤) :=
      Module.Flat.of_linearEquiv eLin.symm
    exact ideal_colon_map_of_flat _ _ (Submodule.fg_span_singleton _)
  have hJ₀_fg : J₀.FG := Ideal.FG.map (Ideal.FG.map (Submodule.fg_span_singleton π) _) _
  rw [show (nonRegularNodeCenter R (Ideal.span {π}) (Submodule.fg_span_singleton π) _).ideal
      ⟨⊤, isAffineOpen_top _⟩ = ((Spec (.of (NodeAlgebra R a))).singularLocus R).ideal
        ⟨⊤, isAffineOpen_top _⟩ ⊔ (Scheme.IdealSheafData.ofIdealTop J₀).ideal
        ⟨⊤, isAffineOpen_top _⟩ ⊔ (idealSheafColonTop ((Spec (.of (NodeAlgebra R a))).singularLocus
        R) J₀ hJ₀_fg).ideal ⟨⊤, isAffineOpen_top _⟩ from rfl,
    Scheme.IdealSheafData.ofIdealTop_ideal, idealSheafColonTop_ideal, presheaf_map_top_id,
    Ideal.map_id, hcol, hS, hJ, ← Ideal.map_sup, ← Ideal.map_sup]; rfl

/-- On a node chart `Spec (NodeAlgebra R (u * π^n))` with `I_red = (π)` and `n ≤ 1`,
`nonRegularNodeCenter = ⊤` (so blowing up is an isomorphism). -/
theorem nonRegularNodeCenter_nodeAlgebra_eq_top_of_le_one {R : Type u} [CommRing R]
    (π : R) (u : Rˣ) {n : ℕ} (hn : n ≤ 1) :
    nonRegularNodeCenter R (Ideal.span {π}) (Submodule.fg_span_singleton π)
      (Spec (.of (NodeAlgebra R ((u : R) * π ^ n)))) = ⊤ := by
  refine (Scheme.IdealSheafData.equivOfIsAffine (X := Spec (.of (NodeAlgebra R _)))).injective ?_
  change (nonRegularNodeCenter R (Ideal.span {π}) (Submodule.fg_span_singleton π) _).ideal
    ⟨⊤, isAffineOpen_top _⟩ = ⊤
  rw [nonRegularNodeCenter_nodeAlgebra_ideal_top]; dsimp only
  rw [nodeAlgebra_center_ideal_eq_top_of_le_one π u hn, Ideal.map_top]

/-- On a thick node chart `Spec (NodeAlgebra R (u * π^n))` (`n ≥ 2`, `π ∈ nonZeroDivisors R`,
`I_red = (π)`), `nonRegularNodeCenter` is cut out by `NodeAlgebra.originIdeal π (u * π^n)`. -/
theorem nonRegularNodeCenter_nodeAlgebra_eq_originIdeal {R : Type u} [CommRing R]
    {π : R} (hπ : π ∈ nonZeroDivisors R) (u : Rˣ) {n : ℕ} (hn : 2 ≤ n) :
    nonRegularNodeCenter R (Ideal.span {π}) (Submodule.fg_span_singleton π)
      (Spec (.of (NodeAlgebra R ((u : R) * π ^ n)))) =
    Scheme.IdealSheafData.ofIdealTop
      ((NodeAlgebra.originIdeal π ((u : R) * π ^ n)).map
        (Scheme.ΓSpecIso (.of (NodeAlgebra R ((u : R) * π ^ n)))).inv.hom) := by
  refine (Scheme.IdealSheafData.equivOfIsAffine (X := Spec (.of (NodeAlgebra R _)))).injective ?_
  change (nonRegularNodeCenter R (Ideal.span {π}) (Submodule.fg_span_singleton π) _).ideal
    ⟨⊤, isAffineOpen_top _⟩ = (Scheme.IdealSheafData.ofIdealTop _).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [nonRegularNodeCenter_nodeAlgebra_ideal_top]; dsimp only
  rw [nodeAlgebra_center_ideal_eq_originIdeal hπ u hn, Scheme.IdealSheafData.ofIdealTop_ideal,
    presheaf_map_top_id, Ideal.map_id]

end NonRegularCenter

/-! ### 3. Étale Source Descent for Syntomic and Nodal Morphisms -/

section EtaleSourceDescent

/-- Lifting a monic polynomial along a surjective ring homomorphism to a monic polynomial. -/
private theorem exists_monic_map_eq {A₁ A : Type*} [CommRing A₁] [CommRing A]
    (q : A₁ →+* A) (hq : Function.Surjective q) (f : Polynomial A) (hf : f.Monic) :
    ∃ F : Polynomial A₁, F.Monic ∧ F.map q = f := by
  classical
  choose s hs using hq
  let F : Polynomial A₁ := Polynomial.X ^ f.natDegree +
    ∑ i ∈ Finset.range f.natDegree, Polynomial.C (s (f.coeff i)) * Polynomial.X ^ i
  have hdeg : (∑ i ∈ Finset.range f.natDegree,
      Polynomial.C (s (f.coeff i)) * Polynomial.X ^ i).degree < (f.natDegree : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
      fun i hi ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  refine ⟨F, Polynomial.monic_X_pow_add hdeg, ?_⟩
  ext i
  have hsum_coeff : (∑ b ∈ Finset.range f.natDegree,
      Polynomial.C (s (f.coeff b)) * Polynomial.X ^ b).coeff i =
      ∑ b ∈ Finset.range f.natDegree, if i = b then s (f.coeff b) else 0 := by
    change Polynomial.lcoeff A₁ i _ = _; rw [map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ Polynomial.coeff_C_mul_X_pow _ _ _
  simp only [F, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    hsum_coeff, map_add, map_sum]
  by_cases hi : i < f.natDegree
  · have hne : i ≠ f.natDegree := ne_of_lt hi
    simp only [hne, ↓reduceIte, map_zero, zero_add]
    rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp only [Ne.symm hbi, ↓reduceIte, map_zero])
      (fun hni ↦ absurd (Finset.mem_range.mpr hi) hni)]
    simp only [↓reduceIte, hs]
  · have hzero : ∑ b ∈ Finset.range f.natDegree, q (if i = b then s (f.coeff b) else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        have hne : i ≠ b := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hb) (not_lt.mp hi))
        simp only [hne, ↓reduceIte, map_zero]
    rw [hzero, add_zero]
    by_cases heq : i = f.natDegree
    · subst heq; simp only [↓reduceIte, map_one, hf.coeff_natDegree]
    · simp only [heq, ↓reduceIte, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (not_lt.mp hi)
        (Ne.symm heq))).symm

private theorem ker_liftAlgHom_adjoinRoot_eq {A₁ A T : Type*} [CommRing A₁] [CommRing A]
    [CommRing T] [Algebra A₁ A] [Algebra A T] [Algebra A₁ T] [IsScalarTower A₁ A T]
    (hq₁_surj : Function.Surjective (algebraMap A₁ A))
    (Q : StandardEtalePresentation A T) (F G : Polynomial A₁)
    (hF_map : F.map (algebraMap A₁ A) = Q.f) (hG_map : G.map (algebraMap A₁ A) = Q.g)
    (π₁ : Localization.Away (AdjoinRoot.mk F G) →ₐ[A₁] T)
    (hπ₁_mk : ∀ p : Polynomial A₁,
      π₁ (algebraMap (AdjoinRoot F) (Localization.Away (AdjoinRoot.mk F G)) (AdjoinRoot.mk F p)) =
        Polynomial.aeval Q.x (p.map (algebraMap A₁ A))) :
    RingHom.ker π₁.toRingHom =
      (RingHom.ker (algebraMap A₁ A)).map
        (algebraMap A₁ (Localization.Away (AdjoinRoot.mk F G))) := by
  let q₁ := algebraMap A₁ A
  let R₁ := AdjoinRoot F
  let B₁ := Localization.Away (AdjoinRoot.mk F G)
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
  · intro b hb
    obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hbm⟩ := IsLocalization.surj (Submonoid.powers (AdjoinRoot.mk F G)) b
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
    have hev : Polynomial.aeval Q.x (p.map q₁) = 0 := by
      have h1 := congrArg π₁ hbm
      have hb0 : π₁ b = 0 := hb
      rw [map_mul, map_pow, hb0, zero_mul, hπ₁_mk p] at h1
      exact h1.symm
    have h0 : algebraMap (AdjoinRoot Q.f) (Localization.Away (AdjoinRoot.mk Q.f Q.g))
        (AdjoinRoot.mk Q.f (p.map q₁)) = 0 := by
      have hmap : ∀ q : Polynomial A,
          (Q.equivRing.trans Q.P.equivAwayAdjoinRoot) (Polynomial.aeval Q.x q) =
            algebraMap (AdjoinRoot Q.f) _ (AdjoinRoot.mk Q.f q) := fun q ↦ by
        induction q using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | monomial d c =>
          simp only [Polynomial.aeval_monomial, map_mul, map_pow, AlgEquiv.trans_apply,
            AlgEquiv.commutes, StandardEtalePresentation.equivRing_x]
          have hX : Q.P.equivAwayAdjoinRoot Q.X =
              algebraMap (AdjoinRoot Q.f) _ (AdjoinRoot.root Q.f) :=
            Q.P.lift_X _ ⟨by rw [Polynomial.aeval_algebraMap_apply, AdjoinRoot.aeval_eq,
              AdjoinRoot.mk_self, map_zero],
              by rw [Polynomial.aeval_algebraMap_apply, AdjoinRoot.aeval_eq]; exact
                IsLocalization.Away.algebraMap_isUnit _⟩
          rw [hX, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
            AdjoinRoot.mk_X, map_mul, map_pow]
          change algebraMap A _ c * _ =
            algebraMap (AdjoinRoot Q.f) _ (algebraMap A (AdjoinRoot Q.f) c) * _
          rw [← IsScalarTower.algebraMap_apply A (AdjoinRoot Q.f)]
      rw [← hmap, hev, map_zero]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (AdjoinRoot.mk Q.f Q.g))
      (Localization.Away (AdjoinRoot.mk Q.f Q.g)) _).mp h0
    obtain ⟨r₀, hr₀⟩ : Q.f ∣ Q.g ^ n * p.map q₁ := by
      rw [← AdjoinRoot.mk_eq_zero, map_mul, map_pow]; exact hn
    obtain ⟨R₀, hR₀⟩ := Polynomial.map_surjective q₁ hq₁_surj r₀
    set H : Polynomial A₁ := G ^ n * p - F * R₀
    have hH0 : H.map q₁ = 0 := by
      simp only [H, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
      rw [hG_map, hF_map, hR₀, hr₀, sub_self]
    have hHmem : AdjoinRoot.mk F H ∈ (RingHom.ker q₁).map (algebraMap A₁ R₁) := by
      have hcoeff : ∀ d, H.coeff d ∈ RingHom.ker q₁ := fun d ↦ by
        rw [RingHom.mem_ker, ← Polynomial.coeff_map, hH0, Polynomial.coeff_zero]
      rw [H.as_sum_range_C_mul_X_pow, map_sum]
      refine Ideal.sum_mem _ fun d _ ↦ ?_
      rw [map_mul, AdjoinRoot.mk_C]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hcoeff d))
    have hEqR : AdjoinRoot.mk F (G ^ n * p) = AdjoinRoot.mk F H := by
      simp [H, map_sub, map_mul, AdjoinRoot.mk_self]
    have hmulB : b * algebraMap R₁ B₁ (AdjoinRoot.mk F G) ^ (m + n) ∈
        (RingHom.ker q₁).map (algebraMap A₁ B₁) := by
      have hbm' : b * algebraMap R₁ B₁ (AdjoinRoot.mk F G) ^ m =
          algebraMap R₁ B₁ (AdjoinRoot.mk F p) := by simpa only [map_pow] using hbm
      have h1 : b * algebraMap R₁ B₁ (AdjoinRoot.mk F G) ^ (m + n) =
          algebraMap R₁ B₁ (AdjoinRoot.mk F (G ^ n * p)) := by
        rw [pow_add, ← mul_assoc, hbm', mul_comm, ← map_pow, ← map_mul, ← map_pow, ← map_mul]
      rw [h1, hEqR, IsScalarTower.algebraMap_eq A₁ R₁ B₁, ← Ideal.map_map]
      exact Ideal.mem_map_of_mem _ hHmem
    exact (Ideal.mul_unit_mem_iff_mem _
      ((IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.mk F G)).pow (m + n))).mp hmulB
  · rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, π₁.commutes x,
      IsScalarTower.algebraMap_apply A₁ A T, RingHom.mem_ker.mp hx, map_zero]

private theorem tensor_injective_of_flat_quotient_retraction {A₁ A B₁ T M N : Type*}
    [CommRing A₁] [CommRing A] [CommRing B₁] [CommRing T]
    [Algebra A₁ A] [Algebra A₁ B₁] [Algebra A T] [Algebra A₁ T] [IsScalarTower A₁ A T]
    [Module.Flat A₁ B₁] [AddCommGroup M] [Module A M] [Module A₁ M] [IsScalarTower A₁ A M]
    [AddCommGroup N]
    (hq₁_surj : Function.Surjective (algebraMap A₁ A))
    (π₁ : B₁ →ₐ[A₁] T) (hπ₁_surj : Function.Surjective π₁)
    (hker_π₁ : RingHom.ker π₁.toRingHom = (RingHom.ker (algebraMap A₁ A)).map (algebraMap A₁ B₁))
    (cotToK₀ : M →ₗ[A₁] RingHom.ker (algebraMap A₁ A)) (hcot_inj : Function.Injective cotToK₀)
    (f : T ⊗[A] M →+ N) (ρ : N →+ B₁)
    (hcomp : ∀ (b : B₁) (m : M), ρ (f (π₁ b ⊗ₜ[A] m)) = b * algebraMap A₁ B₁ (cotToK₀ m).1) :
    Function.Injective f := by
  classical
  have _ : SMulCommClass A₁ A M := ⟨fun a₁ a c ↦ by
    rw [← IsScalarTower.algebraMap_smul A a₁ c, ← IsScalarTower.algebraMap_smul A a₁ (a • c),
      smul_comm]⟩
  have hK₀_smul (a : A₁) (ha : a ∈ RingHom.ker (algebraMap A₁ A)) (c : M) : a • c = 0 := by
    rw [← IsScalarTower.algebraMap_smul A a c, RingHom.mem_ker.mp ha, zero_smul]
  have hB₁_kill (b : B₁) (hb : b ∈ (RingHom.ker (algebraMap A₁ A)).map (algebraMap A₁ B₁))
      (c : M) : c ⊗ₜ[A₁] b = 0 := by
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [TensorProduct.tmul_add, hu, hv, add_zero])
      (fun r v _ hv ↦ by
        rw [smul_eq_mul]
        have : c ⊗ₜ[A₁] (r * v) = (LinearMap.lTensor M (LinearMap.mulLeft A₁ r)) (c ⊗ₜ[A₁] v) :=
          rfl
        rw [this, hv, map_zero]) hb
    rcases hz with ⟨a, ha, rfl⟩
    rw [← mul_one (algebraMap A₁ B₁ a), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      hK₀_smul a ha c, TensorProduct.zero_tmul]
  choose sec hsec using hπ₁_surj
  let fwd : M ⊗[A₁] B₁ →ₗ[A₁] T ⊗[A] M := TensorProduct.lift
    { toFun := fun c ↦
        { toFun := fun b ↦ π₁ b ⊗ₜ[A] c
          map_add' := fun x y ↦ by rw [map_add, TensorProduct.add_tmul]
          map_smul' := fun a b ↦ by
            change π₁ (a • b) ⊗ₜ[A] c = a • (π₁ b ⊗ₜ[A] c)
            rw [Algebra.smul_def, map_mul, π₁.commutes, IsScalarTower.algebraMap_apply A₁ A T,
              ← Algebra.smul_def, ← TensorProduct.smul_tmul', IsScalarTower.algebraMap_smul A a] }
      map_add' := fun _ _ ↦ by ext b; simp [TensorProduct.tmul_add]
      map_smul' := fun a c ↦ by
        ext b
        change π₁ b ⊗ₜ[A] (a • c) = a • (π₁ b ⊗ₜ[A] c)
        rw [← IsScalarTower.algebraMap_smul A a c, TensorProduct.tmul_smul,
          IsScalarTower.algebraMap_smul A a] }
  have hbwd_wd (t : T) (b₁ b₂ : B₁) (h₁ : π₁ b₁ = t) (h₂ : π₁ b₂ = t) (c : M) :
      c ⊗ₜ[A₁] b₁ = c ⊗ₜ[A₁] b₂ := by
    rw [← sub_eq_zero, ← TensorProduct.tmul_sub]
    exact hB₁_kill (b₁ - b₂) (hker_π₁ ▸ RingHom.mem_ker.mpr (by simp [h₁, h₂])) c
  let bwd : T ⊗[A] M →ₗ[A] M ⊗[A₁] B₁ := TensorProduct.lift
    { toFun := fun t ↦
        { toFun := fun c ↦ c ⊗ₜ[A₁] sec t
          map_add' := fun _ _ ↦ TensorProduct.add_tmul _ _ _
          map_smul' := fun a c ↦ (TensorProduct.smul_tmul' a c (sec t)).symm }
      map_add' := fun t₁ t₂ ↦ by
        ext c; rw [LinearMap.add_apply]
        change c ⊗ₜ[A₁] sec (t₁ + t₂) = c ⊗ₜ[A₁] sec t₁ + c ⊗ₜ[A₁] sec t₂
        rw [← TensorProduct.tmul_add]
        exact hbwd_wd _ _ _ (hsec _) (by simp [hsec]) c
      map_smul' := fun a t ↦ by
        ext c; obtain ⟨a₁, rfl⟩ := hq₁_surj a
        have h1 : π₁ (a₁ • sec t) = algebraMap A₁ A a₁ • t := by
          rw [Algebra.smul_def, map_mul, π₁.commutes, hsec, Algebra.smul_def,
            IsScalarTower.algebraMap_apply A₁ A]
        change c ⊗ₜ[A₁] sec (algebraMap A₁ A a₁ • t) = (algebraMap A₁ A a₁ • c) ⊗ₜ[A₁] sec t
        rw [IsScalarTower.algebraMap_smul A a₁ c, TensorProduct.smul_tmul]
        exact hbwd_wd _ _ _ (hsec _) h1 c }
  have hbwd_inj : Function.Injective bwd :=
    Function.LeftInverse.injective (g := fwd) fun z ↦ by
      induction z with
      | tmul t c =>
        change fwd (c ⊗ₜ[A₁] sec t) = t ⊗ₜ[A] c
        change π₁ (sec t) ⊗ₜ[A] c = t ⊗ₜ[A] c
        rw [hsec]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
  let ιMap : M ⊗[A₁] B₁ →ₗ[A₁] B₁ :=
    (TensorProduct.lid A₁ B₁).toLinearMap ∘ₗ
      LinearMap.rTensor B₁ ((RingHom.ker (algebraMap A₁ A)).subtype ∘ₗ cotToK₀)
  have hιMap_inj : Function.Injective ιMap :=
    (TensorProduct.lid A₁ B₁).injective.comp
      (Module.Flat.rTensor_preserves_injective_linearMap _ (Subtype.val_injective.comp hcot_inj))
  intro z₁ z₂ hz
  have hEq (z : T ⊗[A] M) : ρ (f z) = ιMap (bwd z) := by
    induction z with
    | tmul t c =>
      have := hcomp (sec t) c; rw [hsec t] at this
      change ρ (f (t ⊗ₜ[A] c)) = (cotToK₀ c).1 • sec t
      rw [Algebra.smul_def, mul_comm]; exact this
    | add x y hx hy => simp [map_add, hx, hy]
  apply hbwd_inj; apply hιMap_inj; rw [← hEq z₁, ← hEq z₂, hz]

/-- Existence of a flat lift `B₁` of a standard étale `A`-algebra `T` across a surjective algebra
homomorphism `A₁ → A`, with compatible maps `(QG.comp P).Ring →ₐ[k] B₁ →ₐ[A₁] T`. -/
private theorem exists_flat_lift_of_standardEtale {k A T ι : Type*} {A₁ : Type u}
    [CommRing k] [CommRing A] [CommRing T] [CommRing A₁]
    [Algebra k A] [Algebra k T] [Algebra A T] [IsScalarTower k A T]
    [Algebra k A₁] [Algebra A₁ A] [Algebra A₁ T] [IsScalarTower k A₁ T] [IsScalarTower A₁ A T]
    (P : Algebra.Generators k A ι) (Q : StandardEtalePresentation A T)
    (mk₁ : P.Ring →ₐ[k] A₁)
    (hq₁_surj : Function.Surjective (algebraMap A₁ A))
    (hmk : ∀ p : P.Ring, algebraMap A₁ A (mk₁ p) = algebraMap P.Ring A p) :
    ∃ (B₁ : Type u) (_ : CommRing B₁) (_ : Algebra k B₁) (_ : Algebra A₁ B₁)
      (_ : IsScalarTower k A₁ B₁) (_ : Module.Flat A₁ B₁)
      (π₁ : B₁ →ₐ[A₁] T) (ψ : (Q.toPresentation.toGenerators.comp P).Ring →ₐ[k] B₁),
      RingHom.ker π₁.toRingHom = (RingHom.ker (algebraMap A₁ A)).map (algebraMap A₁ B₁) ∧
      (π₁.restrictScalars k).comp ψ =
        IsScalarTower.toAlgHom k (Q.toPresentation.toGenerators.comp P).Ring T ∧
      ∀ p : P.Ring, ψ ((Q.toPresentation.toGenerators.toComp P).toAlgHom p) =
        algebraMap A₁ B₁ (mk₁ p) := by
  classical
  obtain ⟨F, hF_monic, hF_map⟩ := exists_monic_map_eq (algebraMap A₁ A) hq₁_surj Q.f Q.monic_f
  obtain ⟨G, hG_map⟩ := Polynomial.map_surjective (algebraMap A₁ A) hq₁_surj Q.g
  let R₁ := AdjoinRoot F
  let B₁ := Localization.Away (AdjoinRoot.mk F G)
  have _ : Module.Free A₁ R₁ := hF_monic.free_adjoinRoot
  have _ : Module.Flat A₁ R₁ := Module.Flat.of_free
  have _ : Module.Flat R₁ B₁ := IsLocalization.flat B₁ (Submonoid.powers (AdjoinRoot.mk F G))
  have _ : Module.Flat A₁ B₁ := Module.Flat.trans A₁ R₁ B₁
  have hev_map (p : Polynomial A₁) :
      Polynomial.eval₂ (Algebra.ofId A₁ T : A₁ →+* T) Q.x p =
        Polynomial.aeval Q.x (p.map (algebraMap A₁ A)) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; congr 1
    ext a; exact IsScalarTower.algebraMap_apply A₁ A T a
  let rToT : R₁ →ₐ[A₁] T :=
    AdjoinRoot.liftAlgHom F (Algebra.ofId A₁ T) Q.x (by rw [hev_map, hF_map]; exact Q.hasMap.1)
  have hrToT_G : IsUnit (rToT (AdjoinRoot.mk F G)) := by
    have : rToT (AdjoinRoot.mk F G) = Polynomial.aeval Q.x Q.g := by
      rw [← hG_map]; exact hev_map G
    rw [this]; exact Q.hasMap.2
  let π₁ : B₁ →ₐ[A₁] T := IsLocalization.Away.liftAlgHom (AdjoinRoot.mk F G) (f := rToT) hrToT_G
  have hπ₁_alg (r : R₁) : π₁ (algebraMap R₁ B₁ r) = rToT r :=
    IsLocalization.Away.lift_eq (AdjoinRoot.mk F G) hrToT_G r
  let QG := Q.toPresentation.toGenerators
  let valLift : Fin 2 ⊕ ι → B₁ := Sum.elim
    ![algebraMap R₁ B₁ (AdjoinRoot.root F), IsLocalization.Away.invSelf (AdjoinRoot.mk F G)]
    (fun i ↦ algebraMap A₁ B₁ (mk₁ (MvPolynomial.X i)))
  let ψ : (QG.comp P).Ring →ₐ[k] B₁ := MvPolynomial.aeval valLift
  refine ⟨B₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, π₁, ψ,
    ker_liftAlgHom_adjoinRoot_eq hq₁_surj Q F G hF_map hG_map π₁ fun p ↦ ?_, ?_, ?_⟩
  · rw [hπ₁_alg]; exact hev_map p
  · refine MvPolynomial.algHom_ext fun idx ↦ ?_
    have hR : IsScalarTower.toAlgHom k (QG.comp P).Ring T (MvPolynomial.X idx) =
        (QG.comp P).val idx := by simp
    rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hR,
      show ψ (MvPolynomial.X idx) = valLift idx from MvPolynomial.aeval_X valLift idx]
    rcases idx with j | i
    · fin_cases j
      · change π₁ (algebraMap R₁ B₁ (AdjoinRoot.root F)) = QG.val 0
        rw [hπ₁_alg, AdjoinRoot.liftAlgHom_root]
        change Q.x = Q.toPresentation.val 0
        rw [StandardEtalePresentation.toPresentation_val,
          StandardEtalePair.equivMvPolynomialQuotient_symm_apply, StandardEtalePair.lift_X]
      · change π₁ (IsLocalization.Away.invSelf (AdjoinRoot.mk F G)) = QG.val 1
        apply hrToT_G.mul_left_cancel
        have hinv : π₁ (algebraMap R₁ B₁ (AdjoinRoot.mk F G)) *
            π₁ (IsLocalization.Away.invSelf (AdjoinRoot.mk F G)) = 1 := by
          rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
        rw [← hπ₁_alg, hinv, hπ₁_alg]
        have hG' : rToT (AdjoinRoot.mk F G) = Polynomial.aeval Q.x Q.g := by
          rw [← hG_map]; exact hev_map G
        rw [hG']
        have hrel := Q.toPresentation.aeval_val_relation 1
        rw [StandardEtalePresentation.toPresentation_relation, Matrix.cons_val_one,
          Matrix.cons_val_zero, map_sub, map_one, map_mul,
          StandardEtalePresentation.aeval_val_equivMvPolynomial, MvPolynomial.aeval_X] at hrel
        linear_combination -hrel
    · change π₁ (algebraMap A₁ B₁ (mk₁ (MvPolynomial.X i))) = algebraMap A T (P.val i)
      rw [π₁.commutes, IsScalarTower.algebraMap_apply A₁ A T, hmk]
      congr 1; exact (P.algebraMap_apply (MvPolynomial.X i)).trans (MvPolynomial.aeval_X P.val i)
  · intro p
    have hcomp : ψ.comp (QG.toComp P).toAlgHom =
        ((Algebra.ofId A₁ B₁).restrictScalars k).comp mk₁ := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply, ψ, valLift,
        Algebra.Generators.toComp_toAlgHom, MvPolynomial.rename_X, MvPolynomial.aeval_X,
        Sum.elim_inr]
    exact AlgHom.congr_fun hcomp p

/-- Given any flat square-zero lift `B₁` of `T` over `A₁` receiving `E₂.Ring` compatibly with
`E₁.Ring → A₁`, the base-change map `T ⊗[A] (I/I²) → J/J²` on conormal modules is injective. -/
private theorem liftBaseChange_cotangent_injective_of_flat_lift
    {k A T A₁ B₁ : Type*}
    [CommRing k] [CommRing A] [CommRing T] [CommRing A₁] [CommRing B₁]
    [Algebra k A] [Algebra k T] [Algebra A T]
    [Algebra A₁ A] [Algebra A₁ T] [Algebra A₁ B₁] [IsScalarTower A₁ A T] [Module.Flat A₁ B₁]
    (E₁ : Algebra.Extension k A) (E₂ : Algebra.Extension k T) (f : E₁.Hom E₂)
    (mk₁ : E₁.Ring →+* A₁) (hmk_surj : Function.Surjective mk₁)
    (hq₁_surj : Function.Surjective (algebraMap A₁ A))
    (hmk : ∀ p : E₁.Ring, algebraMap A₁ A (mk₁ p) = algebraMap E₁.Ring A p)
    (hker_q₁ : RingHom.ker (algebraMap A₁ A) = E₁.ker.map mk₁)
    (hker_sq : (RingHom.ker (algebraMap A₁ A)) ^ 2 = ⊥)
    (hker_mk₁ : ∀ x : E₁.Ring, mk₁ x = 0 ↔ x ∈ E₁.ker ^ 2)
    (π₁ : B₁ →ₐ[A₁] T) (ψ : E₂.Ring →+* B₁)
    (hker_π₁ : RingHom.ker π₁.toRingHom = (RingHom.ker (algebraMap A₁ A)).map (algebraMap A₁ B₁))
    (hπ₁_ψ : ∀ w : E₂.Ring, π₁ (ψ w) = algebraMap E₂.Ring T w)
    (hψ_f : ∀ p : E₁.Ring, ψ (f.toRingHom p) = algebraMap A₁ B₁ (mk₁ p)) :
    Function.Injective ((Algebra.Extension.Cotangent.map f).liftBaseChange T) := by
  classical
  have hπ₁_surj : Function.Surjective π₁ := fun t ↦ by
    obtain ⟨w, hw⟩ := E₂.algebraMap_surjective t
    exact ⟨ψ w, (hπ₁_ψ w).trans hw⟩
  have hkill_sq : ∀ x ∈ E₂.ker ^ 2, ψ x = 0 := fun x hx ↦ by
    have hmem : ψ x ∈ ((RingHom.ker (algebraMap A₁ A)).map (algebraMap A₁ B₁)) ^ 2 := by
      have : E₂.ker.map ψ ≤ (RingHom.ker (algebraMap A₁ A)).map (algebraMap A₁ B₁) := by
        rw [Ideal.map_le_iff_le_comap]; intro y hy
        rw [Ideal.mem_comap, ← hker_π₁, RingHom.mem_ker]
        exact (hπ₁_ψ y).trans (RingHom.mem_ker.mp hy)
      exact (Ideal.map_pow ψ E₂.ker 2 ▸ Ideal.pow_right_mono this 2) (Ideal.mem_map_of_mem _ hx)
    rw [← Ideal.map_pow, hker_sq, Ideal.map_bot] at hmem; exact hmem
  choose sec₂ hsec₂ using Algebra.Extension.Cotangent.mk_surjective (P := E₂)
  have hρ_wd (x y : E₂.ker)
      (hxy : Algebra.Extension.Cotangent.mk x = Algebra.Extension.Cotangent.mk y) :
      ψ x.1 = ψ y.1 := by
    rw [← sub_eq_zero, ← map_sub]
    exact hkill_sq _ ((Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem x y).mp hxy)
  let ρ : E₂.Cotangent →+ B₁ :=
    { toFun := fun c ↦ ψ (sec₂ c).1
      map_zero' := by rw [hρ_wd (sec₂ 0) 0 (by rw [hsec₂, map_zero])]; exact map_zero ψ
      map_add' := fun c₁ c₂ ↦ by
        rw [hρ_wd (sec₂ (c₁ + c₂)) (sec₂ c₁ + sec₂ c₂) (by rw [map_add, hsec₂, hsec₂, hsec₂])]
        exact map_add ψ _ _ }
  have hρ_mk (x : E₂.ker) : ρ (Algebra.Extension.Cotangent.mk x) = ψ x.1 :=
    hρ_wd (sec₂ _) x (hsec₂ _)
  have hρ_smul (w : E₂.Ring) (x : E₂.ker) :
      ρ (w • Algebra.Extension.Cotangent.mk x) = ψ w * ψ x.1 := by
    rw [← map_smul, hρ_mk]; exact map_mul ψ w x.1
  choose sec₁ hsec₁ using Algebra.Extension.Cotangent.mk_surjective (P := E₁)
  have hcot_wd (x y : E₁.ker)
      (hxy : Algebra.Extension.Cotangent.mk x = Algebra.Extension.Cotangent.mk y) :
      mk₁ x.1 = mk₁ y.1 := by
    rw [← sub_eq_zero, ← map_sub]
    exact (hker_mk₁ _).mpr ((Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem x y).mp hxy)
  let cotToK₀ : E₁.Cotangent →ₗ[A₁] RingHom.ker (algebraMap A₁ A) :=
    { toFun := fun c ↦ ⟨mk₁ (sec₁ c).1, hker_q₁.symm ▸ Ideal.mem_map_of_mem _ (sec₁ c).2⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
        change mk₁ (sec₁ (c₁ + c₂)).1 = mk₁ (sec₁ c₁).1 + mk₁ (sec₁ c₂).1
        rw [hcot_wd (sec₁ (c₁ + c₂)) (sec₁ c₁ + sec₁ c₂) (by rw [map_add, hsec₁, hsec₁, hsec₁])]
        exact map_add mk₁ _ _
      map_smul' := fun a c ↦ Subtype.ext <| by
        obtain ⟨r, rfl⟩ := hmk_surj a
        obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c
        have hsm : mk₁ r • Algebra.Extension.Cotangent.mk x =
            Algebra.Extension.Cotangent.mk (r • x) := by
          rw [← IsScalarTower.algebraMap_smul A (mk₁ r), hmk r,
            IsScalarTower.algebraMap_smul A, ← map_smul]
        change mk₁ (sec₁ (mk₁ r • Algebra.Extension.Cotangent.mk x)).1 =
          mk₁ r * mk₁ (sec₁ (Algebra.Extension.Cotangent.mk x)).1
        rw [hsm, hcot_wd (sec₁ _) (r • x) (hsec₁ _), hcot_wd (sec₁ _) x (hsec₁ _)]
        exact map_mul mk₁ r x.1 }
  have hcot_mk (x : E₁.ker) : (cotToK₀ (Algebra.Extension.Cotangent.mk x)).1 = mk₁ x.1 :=
    hcot_wd (sec₁ _) x (hsec₁ _)
  have hcotToK₀_inj : Function.Injective cotToK₀ := by
    rw [injective_iff_map_eq_zero]; intro c hc
    obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c
    exact (Algebra.Extension.Cotangent.mk_eq_zero_iff x).mpr
      ((hker_mk₁ x.1).mp ((hcot_mk x).symm.trans (congrArg Subtype.val hc)))
  refine tensor_injective_of_flat_quotient_retraction hq₁_surj π₁ hπ₁_surj hker_π₁
    cotToK₀ hcotToK₀_inj
    ((Algebra.Extension.Cotangent.map f).liftBaseChange T).toAddMonoidHom ρ fun b c ↦ ?_
  obtain ⟨w, hw⟩ := E₂.algebraMap_surjective (π₁ b)
  obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c
  have hbw_ker : b - ψ w ∈ (RingHom.ker (algebraMap A₁ A)).map (algebraMap A₁ B₁) :=
    hker_π₁ ▸ RingHom.mem_ker.mpr (by simp [hπ₁_ψ w, hw])
  have hkill_diff : (b - ψ w) * algebraMap A₁ B₁ (mk₁ x.1) = 0 := by
    have hmem : (b - ψ w) * algebraMap A₁ B₁ (mk₁ x.1) ∈
        ((RingHom.ker (algebraMap A₁ A)).map (algebraMap A₁ B₁)) ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul hbw_ker
        (Ideal.mem_map_of_mem _ (hker_q₁.symm ▸ Ideal.mem_map_of_mem _ x.2))
    rw [← Ideal.map_pow, hker_sq, Ideal.map_bot] at hmem; exact hmem
  have hlhs : ρ (((Algebra.Extension.Cotangent.map f).liftBaseChange T)
      (π₁ b ⊗ₜ[A] Algebra.Extension.Cotangent.mk x)) = ψ w * algebraMap A₁ B₁ (mk₁ x.1) := by
    rw [LinearMap.liftBaseChange_tmul, Algebra.Extension.Cotangent.map_mk, ← hw,
      IsScalarTower.algebraMap_smul T, hρ_smul]
    exact congrArg (ψ w * ·) (hψ_f x.1)
  rw [show ρ (((Algebra.Extension.Cotangent.map f).liftBaseChange T).toAddMonoidHom _) = _
      from hlhs, hcot_mk]
  linear_combination -hkill_diff

/-- For a standard étale presentation `Q : StandardEtalePresentation A T` and any `k`-generators
`P : Algebra.Generators k A ι`, the base-change map `T ⊗[A] (I/I²) → J/J²` on conormal modules is
injective. -/
private theorem liftBaseChange_cotangent_injective_of_standardEtale {k A T ι : Type*}
    [CommRing k] [CommRing A] [CommRing T] [Algebra k A] [Algebra k T] [Algebra A T]
    [IsScalarTower k A T] (P : Algebra.Generators k A ι) (Q : StandardEtalePresentation A T) :
    Function.Injective ((Algebra.Extension.Cotangent.map
      (Q.toPresentation.toGenerators.toComp P).toExtensionHom).liftBaseChange T) := by
  let A₁ := P.Ring ⧸ P.ker ^ 2
  have hle : P.ker ^ 2 ≤ P.ker := Ideal.pow_le_self (by norm_num)
  let q₁ : A₁ →ₐ[k] A := Ideal.Quotient.liftₐ (P.ker ^ 2) (IsScalarTower.toAlgHom k P.Ring A)
    fun x hx ↦ by
      change algebraMap P.Ring A x = 0; rw [P.algebraMap_apply]; exact P.aeval_val_eq_zero (hle hx)
  let _ : Algebra A₁ A := q₁.toRingHom.toAlgebra
  let _ : Algebra A₁ T := ((algebraMap A T).comp q₁.toRingHom).toAlgebra
  have _ : IsScalarTower k A₁ A := .of_algebraMap_eq fun x ↦ (q₁.commutes x).symm
  have _ : IsScalarTower A₁ A T := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k A₁ T := ⟨fun r a t ↦ by
    simp only [Algebra.smul_def, map_mul, mul_assoc]
    congr 1
    change algebraMap A T (q₁ (algebraMap k A₁ r)) = algebraMap k T r
    rw [q₁.commutes, IsScalarTower.algebraMap_apply k A T]⟩
  let mk₁ : P.Ring →ₐ[k] A₁ := Ideal.Quotient.mkₐ k (P.ker ^ 2)
  have hmk_surj : Function.Surjective (Ideal.Quotient.mk (P.ker ^ 2)) :=
    Ideal.Quotient.mk_surjective
  have hq₁_surj : Function.Surjective (algebraMap A₁ A) := fun a ↦ by
    obtain ⟨p, rfl⟩ := P.algebraMap_surjective a; exact ⟨mk₁ p, rfl⟩
  have hker_q₁ : RingHom.ker (algebraMap A₁ A) = P.ker.map (Ideal.Quotient.mk (P.ker ^ 2)) := by
    ext z; obtain ⟨p, rfl⟩ := hmk_surj z
    rw [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective _ hmk_surj]
    have hqmk (w : P.Ring) : algebraMap A₁ A (Ideal.Quotient.mk (P.ker ^ 2) w) = 0 ↔ w ∈ P.ker :=
      Iff.rfl
    refine ⟨fun hp ↦ ⟨p, (hqmk p).mp hp, rfl⟩, fun ⟨p', hp', hEq⟩ ↦ (hqmk p).mpr ?_⟩
    exact sub_sub_cancel p' p ▸ P.ker.sub_mem hp' (hle (Ideal.Quotient.eq.mp hEq))
  have hker_sq : (RingHom.ker (algebraMap A₁ A)) ^ 2 = ⊥ := by
    rw [hker_q₁, ← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hker_mk₁ (x : P.Ring) : mk₁.toRingHom x = 0 ↔ x ∈ P.ker ^ 2 := Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨B₁, _, _, _, _, _, π₁, ψ, hker_π₁, hπ₁_ψ, hψ_toComp⟩ :=
    exists_flat_lift_of_standardEtale P Q mk₁ hq₁_surj fun _ ↦ rfl
  exact liftBaseChange_cotangent_injective_of_flat_lift (A₁ := A₁) P.toExtension
    (Q.toPresentation.toGenerators.comp P).toExtension
    (Q.toPresentation.toGenerators.toComp P).toExtensionHom
    mk₁.toRingHom hmk_surj hq₁_surj (fun _ ↦ rfl) hker_q₁ hker_sq
    hker_mk₁ π₁ ψ.toRingHom hker_π₁
    (fun w ↦ AlgHom.congr_fun hπ₁_ψ w) hψ_toComp

/-- For a standard étale algebra `T` over `A` (with `Q : StandardEtalePresentation A T`) and
generators `P` of `A` over `k`, composing `Q` with `P` raises the fiber dimension of the conormal
module at any field point `F` of `T` by `2`. -/
private theorem finrank_tensor_cotangent_comp_standardEtale {k A T ι F : Type*}
    [CommRing k] [CommRing A] [CommRing T] [Field F]
    [Algebra k A] [Algebra k T] [Algebra A T] [IsScalarTower k A T]
    [Algebra A F] [Algebra T F] [IsScalarTower A T F]
    (P : Algebra.Generators k A ι) [Module.Finite A P.toExtension.Cotangent]
    (Q : StandardEtalePresentation A T) :
    Module.finrank F (F ⊗[T] (Q.toPresentation.toGenerators.comp P).toExtension.Cotangent) =
      Module.finrank F (F ⊗[A] P.toExtension.Cotangent) + 2 := by
  let QG := Q.toPresentation.toGenerators
  let f : T ⊗[A] P.toExtension.Cotangent →ₗ[T] (QG.comp P).toExtension.Cotangent :=
    (Algebra.Extension.Cotangent.map (QG.toComp P).toExtensionHom).liftBaseChange T
  let g : (QG.comp P).toExtension.Cotangent →ₗ[T] QG.toExtension.Cotangent :=
    Algebra.Extension.Cotangent.map (QG.ofComp P).toExtensionHom
  have hf : Function.Injective f := liftBaseChange_cotangent_injective_of_standardEtale P Q
  have hg : Function.Surjective g := Algebra.Generators.Cotangent.surjective_map_ofComp QG P
  have hex : Function.Exact f g := Algebra.Generators.Cotangent.exact QG P
  let eQ : QG.toExtension.Cotangent ≃ₗ[T] (Fin 2 → T) :=
    LinearEquiv.ofBijective Q.toSubmersivePresentation.cotangentComplexAux
      ⟨Q.toSubmersivePresentation.cotangentComplexAux_injective,
        Q.toSubmersivePresentation.cotangentComplexAux_surjective⟩
  have hfree : Module.Free T QG.toExtension.Cotangent := Module.Free.of_equiv eQ.symm
  have hproj : Module.Projective T QG.toExtension.Cotangent := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  let eSplit : (QG.comp P).toExtension.Cotangent ≃ₗ[T]
      (T ⊗[A] P.toExtension.Cotangent) × QG.toExtension.Cotangent :=
    LinearEquiv.ofBijective
      ((LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
          (LinearMap.codRestrict (LinearMap.range f) (LinearMap.id - s ∘ₗ g) fun x ↦ by
            rw [← hex.linearMap_ker_eq, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
              map_sub, LinearMap.comp_apply]
            have := LinearMap.congr_fun hs (g x)
            simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
            rw [this, sub_self])
        |>.prod g)
      ⟨fun x y hxy ↦ by
        have h1 : g x = g y := congrArg Prod.snd hxy
        have h2 : x - s (g x) = y - s (g y) := by
          have := congrArg (fun p ↦ f p.1) hxy
          simpa using this
        rw [h1] at h2; exact sub_left_inj.mp h2,
       fun ⟨u, v⟩ ↦ ⟨f u + s v, Prod.ext (by
          apply hf
          have hgv : g (f u) = 0 := hex.apply_apply_eq_zero u
          have hgsv : g (s v) = v := LinearMap.congr_fun hs v
          simp [hgv, hgsv])
        (by
          have hgv : g (f u) = 0 := hex.apply_apply_eq_zero u
          have hgsv : g (s v) = v := LinearMap.congr_fun hs v
          simp [hgv, hgsv])⟩⟩
  have _ : Nontrivial T := (algebraMap T F).domain_nontrivial
  have _ : Module.Finite T QG.toExtension.Cotangent := Module.Finite.equiv eQ.symm
  have _ : Module.Finite T (T ⊗[A] P.toExtension.Cotangent) := inferInstance
  rw [(eSplit.baseChange T F _ _).finrank_eq, (TensorProduct.prodRight T F F _ _).finrank_eq,
    Module.finrank_prod, (AlgebraTensorModule.cancelBaseChange A T F F _).finrank_eq,
    (eQ.baseChange T F _ _).finrank_eq, Module.finrank_baseChange (R := F) (S := T),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Over a field `k`, if a finitely generated `k`-algebra `A` admits a standard étale algebra `T`
which is standard syntomic of relative dimension `n` over `k` and has a prime `Q'` lying over a
prime `q` of `A`, then some basic open `A[1/g]` (`g ∉ q`) is standard syntomic of relative
dimension `n` over `k`. -/
private theorem exists_notMem_isStandardSyntomic_of_standardEtale_field {n : ℕ} {k A T : Type u}
    [Field k] [CommRing A] [CommRing T] [Algebra k A] [Algebra k T] [Algebra A T]
    [IsScalarTower k A T] [Algebra.FiniteType k A]
    (Q : StandardEtalePresentation A T)
    (hT : Algebra.IsStandardSyntomicOfRelativeDimension n k T)
    (q : Ideal A) [q.IsPrime] (Q' : Ideal T) [Q'.IsPrime] [Q'.LiesOver q] :
    ∃ g ∉ q, Algebra.IsStandardSyntomicOfRelativeDimension n k (Localization.Away g) := by
  classical
  have _ : Algebra.FinitePresentation k A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have _ : Algebra.IsStandardEtale A T := ⟨⟨Q⟩⟩
  have _ : Algebra.Etale A T := inferInstance
  have _ : Module.Flat A T := inferInstance
  have _ : Algebra.FinitePresentation A T := inferInstance
  have _ : Algebra.FiniteType k T :=
    Algebra.FiniteType.trans (R := k) (S := A) (A := T) inferInstance inferInstance
  have _ : Algebra.HasGoingDown A T := inferInstance
  have _ : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  let P := Algebra.Presentation.ofFinitePresentation k A
  let F := Q'.ResidueField
  let _ : Algebra A F := ((algebraMap T F).comp (algebraMap A T)).toAlgebra
  have _ : IsScalarTower A T F := .of_algebraMap_eq' rfl
  let _ : Algebra P.Ring F := ((algebraMap A F).comp (algebraMap P.Ring A)).toAlgebra
  have _ : IsScalarTower P.Ring A F := .of_algebraMap_eq' rfl
  have hF : ∀ r : P.Ring, algebraMap P.Ring A r ∈ q → algebraMap P.Ring F r = 0 := fun r hr ↦ by
    rw [IsScalarTower.algebraMap_apply P.Ring A F, IsScalarTower.algebraMap_apply A T F,
      Ideal.algebraMap_residueField_eq_zero]
    rw [Ideal.LiesOver.over (p := q) (P := Q')] at hr
    exact hr
  have hfin : Module.finrank F (F ⊗[P.Ring] P.ker) + n ≤
      Nat.card (Fin (Algebra.Presentation.ofFinitePresentationVars k A)) := by
    obtain ⟨ι', σ', _, _, P', hP'⟩ := hT.exists_presentation
    have _ : Module.Finite A P.toExtension.Cotangent :=
      Algebra.Extension.Cotangent.finite P.fg_ker
    have h1 :=
      (Q.toPresentation.toGenerators.comp P.toGenerators).finrank_tensor_cotangent_add_card_le F P'
    rw [finrank_tensor_cotangent_comp_standardEtale P.toGenerators Q,
      Algebra.Generators.finrank_tensor_cotangent] at h1
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at h1 hP' ⊢
    omega
  -- Find a basic open `D(h)` around `q` contained in `Set.range (Spec T → Spec A)`.
  have hopen : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap A T))) :=
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
      (R := A) (S := T)).isOpen_range
  have hq_mem : (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈
      Set.range (PrimeSpectrum.comap (algebraMap A T)) :=
    ⟨⟨Q', inferInstance⟩, PrimeSpectrum.ext (Ideal.LiesOver.over (p := q) (P := Q')).symm⟩
  obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hqh, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hq_mem hopen
  obtain ⟨h', hh'⟩ := P.aeval_val_surjective h
  have _ : Module.Finite P.Ring P.ker := by
    rw [Module.Finite.iff_fg, ← P.span_range_relation_eq_ker]
    exact Submodule.fg_span (Set.finite_range _)
  obtain ⟨s, hs, r, hr, hrs⟩ :=
    Module.exists_finset_card_le_finrank_and_smul_mem_span (R := P.Ring) (M := P.ker) (F := F)
  let ϕ : P.Ring →ₐ[k] A := MvPolynomial.aeval P.val
  have hker : RingHom.ker ϕ = P.ker := P.ker_eq_ker_aeval_val.symm
  have hk : ∀ l : s, (l : P.ker).1 ∈ RingHom.ker ϕ := fun l ↦ by rw [hker]; exact (l : P.ker).2
  have hg : ∀ x ∈ RingHom.ker ϕ,
      (r * h') * x ∈ Ideal.span (Set.range fun l : s ↦ (l : P.ker).1) := by
    intro x hx
    rw [hker] at hx
    have h1 := Submodule.mem_map_of_mem (f := P.ker.subtype) (hrs ⟨x, hx⟩)
    rw [Submodule.map_span] at h1
    have hrange : (Set.range fun l : s ↦ (l : P.ker).1) = P.ker.subtype '' s := by ext; simp
    rw [hrange, mul_right_comm]
    exact Ideal.mul_mem_right h' _ h1
  obtain ⟨PB⟩ := Algebra.Presentation.nonempty_presentation_localizationAway
    P.aeval_val_surjective hk hg
  have hrq : ϕ r ∉ q := fun h' ↦ hr (hF r (by rwa [Algebra.Generators.algebraMap_apply]))
  have hhq : h ∉ q := hqh
  have hrhq : ϕ (r * h') ∉ q := by
    rw [map_mul]; exact ‹q.IsPrime›.mul_notMem hrq (by simpa [ϕ, hh'] using hhq)
  refine ⟨ϕ (r * h'), hrhq, ?_⟩
  have hdisj : Disjoint (Submonoid.powers (ϕ (r * h')) : Set A) q :=
    (Ideal.disjoint_powers_iff_notMem _ ‹q.IsPrime›.isRadical).mpr hrhq
  have hqB : (q.map (algebraMap A (Localization.Away (ϕ (r * h'))))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ q inferInstance hdisj
  have _ : Nontrivial (Localization.Away (ϕ (r * h'))) := nontrivial_of_ne 0 1 fun h0 ↦
    hqB.ne_top ((Ideal.eq_top_iff_one _).mpr (h0 ▸ Ideal.zero_mem _))
  have hdimT : ringKrullDim T ≤ n :=
    TauCeti.ringKrullDim_le_of_locally_isStandardSyntomicOfRelativeDimension
      (RingHom.locally_of (TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso n) _
        (TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap.mpr hT))
  refine PB.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_le ?_
    ((ringKrullDim_le_iff_height_le _).mpr fun p _ ↦ ?_)
  · simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit, Fintype.card_coe,
      Fintype.card_fin] at hfin ⊢
    omega
  · rw [← IsLocalization.height_under (Submonoid.powers (ϕ (r * h'))) p]
    have hnot : ϕ (r * h') ∉ p.under A := fun hmem ↦
      (inferInstance : p.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem p hmem
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ϕ (r * h'))) (ϕ (r * h'))))
    have hhnot : h ∉ p.under A := fun hh ↦ hnot (by
      have hmem : ϕ r * h ∈ p.under A := (p.under A).mul_mem_left (ϕ r) hh
      have hmul : ϕ (r * h') = ϕ r * h := by rw [map_mul, hh']
      have htr : ∀ a b : A, a = b → a ∈ p.under A → b ∈ p.under A := fun _ _ h ha ↦ h ▸ ha
      exact htr _ _ hmul.symm hmem)
    obtain ⟨P₀, hP₀⟩ := hsub (show (⟨p.under A, inferInstance⟩ : PrimeSpectrum A) ∈
      PrimeSpectrum.basicOpen h from hhnot)
    have _ : P₀.asIdeal.LiesOver (p.under A) := ⟨(congrArg PrimeSpectrum.asIdeal hP₀).symm⟩
    have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    have hht : (p.under A).height ≤ P₀.asIdeal.height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (p.under A) P₀.asIdeal]
      exact le_self_add
    exact (WithBot.coe_le_coe.mpr hht).trans (Ideal.height_le_ringKrullDim_of_isPrime.trans hdimT)

private theorem specMap_ΓSpecIso_inv_eq_fromSpec_top (R : CommRingCat.{u}) :
    Spec.map (Scheme.ΓSpecIso R).inv = (isAffineOpen_top (Spec R)).fromSpec := by
  rw [IsAffineOpen.fromSpec_top, ← cancel_mono (Spec R).toSpecΓ, Scheme.isoSpec_inv_toSpecΓ]
  have h1 : (Spec R).toSpecΓ = Spec.map (Scheme.ΓSpecIso R).hom := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (Spec R).toSpecΓ
    rw [← hφ]; congr 1
    have h2 := congrArg (fun u ↦ (Scheme.ΓSpecIso _).inv ≫ u.appTop ≫ (Scheme.ΓSpecIso R).hom) hφ
    simpa [Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.toSpecΓ_appTop] using h2
  rw [h1, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

/-- **Étale source descent for syntomic morphisms**: if `g : X' ⟶ X` is an étale surjection,
`f : X ⟶ Y` is locally of finite presentation, and `g ≫ f` is syntomic of relative dimension `n`,
then `f` is syntomic of relative dimension `n`. -/
theorem syntomicOfRelativeDimension_of_etale_surjective {n : ℕ} {X' X Y : Scheme.{u}}
    (g : X' ⟶ X) (f : X ⟶ Y) [Etale g] [Surjective g] [LocallyOfFinitePresentation f]
    [SyntomicOfRelativeDimension n (g ≫ f)] : SyntomicOfRelativeDimension n f := by
  have _ : Flat (g ≫ f) := SyntomicOfRelativeDimension.flat n (g ≫ f)
  have _ : Flat f := Flat.of_comp_surjective g f
  refine SyntomicOfRelativeDimension.of_fiberToSpecResidueField f fun y ↦ ?_
  dsimp only [Scheme.Hom.fiber, Scheme.Hom.fiberToSpecResidueField]
  -- Reduce to a field base `k = Y.residueField y` and affine opens of the fiber.
  let k := Y.residueField y
  let f_k : pullback f (Y.fromSpecResidueField y) ⟶ Spec (.of k) :=
    pullback.snd f (Y.fromSpecResidueField y)
  let g_k : pullback (g ≫ f) (Y.fromSpecResidueField y) ⟶ pullback f (Y.fromSpecResidueField y) :=
    pullback.lift (pullback.fst (g ≫ f) (Y.fromSpecResidueField y) ≫ g)
      (pullback.snd (g ≫ f) (Y.fromSpecResidueField y)) (by simp [pullback.condition])
  have hpb : IsPullback (pullback.fst (g ≫ f) (Y.fromSpecResidueField y)) g_k g
      (pullback.fst f (Y.fromSpecResidueField y)) :=
    (IsPullback.of_hasPullback g (pullback.fst f (Y.fromSpecResidueField y))).of_iso
      (pullbackRightPullbackFstIso f (Y.fromSpecResidueField y) g) (.refl _) (.refl _) (.refl _)
      (by simp) (by apply pullback.hom_ext <;> simp [g_k, pullback.condition]) (by simp) (by simp)
  have _ : Etale g_k := MorphismProperty.of_isPullback hpb inferInstance
  have _ : Surjective g_k := MorphismProperty.of_isPullback hpb inferInstance
  have _ : SyntomicOfRelativeDimension n (g_k ≫ f_k) := by
    rw [show g_k ≫ f_k = pullback.snd (g ≫ f) (Y.fromSpecResidueField y) by simp [g_k, f_k]]
    exact MorphismProperty.of_isPullback (P := @SyntomicOfRelativeDimension n)
      (IsPullback.of_hasPullback (g ≫ f) (Y.fromSpecResidueField y)) inferInstance
  change SyntomicOfRelativeDimension n f_k
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @SyntomicOfRelativeDimension n)
    (pullback f (Y.fromSpecResidueField y)).affineCover]
  intro i
  let Ff := pullback f (Y.fromSpecResidueField y)
  let Fgf := pullback (g ≫ f) (Y.fromSpecResidueField y)
  let R_i : CommRingCat.{u} := Γ(Ff.affineCover.X i, ⊤)
  let e_i : Ff.affineCover.X i ≅ Spec R_i := (Ff.affineCover.X i).isoSpec
  let ι_i : Spec R_i ⟶ Ff := e_i.inv ≫ Ff.affineCover.f i
  let φ_i : Spec R_i ⟶ Spec (.of k) := ι_i ≫ f_k
  suffices hφ : SyntomicOfRelativeDimension n φ_i by
    change SyntomicOfRelativeDimension n (Ff.affineCover.f i ≫ f_k)
    rw [show Ff.affineCover.f i ≫ f_k = e_i.hom ≫ φ_i by simp [φ_i, ι_i]]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension n)
      e_i.hom φ_i).mpr hφ
  obtain ⟨α, hα⟩ := Spec.map_surjective φ_i
  rw [← hα]; algebraize [α.hom]
  have hαeq : α = CommRingCat.ofHom (algebraMap k R_i) := by
    ext; simp [RingHom.algebraMap_toAlgebra]
  rw [hαeq, syntomicOfRelativeDimension_SpecMap_iff, CommRingCat.hom_ofHom,
    RingHom.locally_iff_span_eq_top]
  have hftA : Algebra.FiniteType k R_i := RingHom.finiteType_algebraMap.mp <|
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (by rw [hα]; exact inferInstanceAs (LocallyOfFiniteType φ_i))
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let x : Ff := ι_i (⟨m, hm.isPrime⟩ : Spec R_i)
  obtain ⟨x', hx'⟩ := g_k.surjective x
  obtain ⟨U', hU', hx'U', hU'le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    Fgf.isBasis_affineOpens
    (show x' ∈ g_k ⁻¹ᵁ ι_i.opensRange by rw [Scheme.Hom.mem_preimage, hx']; exact ⟨_, rfl⟩)
  obtain ⟨W', hx'W', hW'U', hstdW'⟩ :
      ∃ W' : Fgf.affineOpens, x' ∈ W'.1 ∧ W'.1 ≤ U' ∧
        TauCeti.IsStandardSyntomicOfRelativeDimension n
          ((g_k ≫ f_k).appLE ⊤ W'.1 le_top).hom := by
    obtain ⟨V, hx'V, _, hVstd⟩ :=
      SyntomicOfRelativeDimension.exists_isStandardSyntomicOfRelativeDimension_appLE_top n
        (g_k ≫ f_k) x'
    obtain ⟨b, hble, hx'b⟩ := V.2.exists_basicOpen_le (V := U' ⊓ V.1) ⟨x', hx'U', hx'V⟩ hx'V
    refine ⟨⟨_, V.2.basicOpen b⟩, hx'b, fun z hz ↦ (hble hz).1, ?_⟩
    have hres : ((g_k ≫ f_k).appLE ⊤ (Fgf.basicOpen b) le_top).hom =
        (Fgf.presheaf.map (homOfLE (Scheme.basicOpen_le _ b)).op).hom.comp
          ((g_k ≫ f_k).appLE ⊤ V.1 le_top).hom := by
      rw [← CommRingCat.hom_comp]; congr 1; exact (Scheme.Hom.appLE_map _ _ _).symm
    rw [hres]
    let _ : Algebra Γ(Spec (.of k), ⊤) Γ(Fgf, V.1) := ((g_k ≫ f_k).appLE ⊤ V.1 le_top).hom.toAlgebra
    let _ : Algebra Γ(Fgf, V.1) Γ(Fgf, Fgf.basicOpen b) :=
      (Fgf.presheaf.map (homOfLE (Scheme.basicOpen_le _ b)).op).hom.toAlgebra
    let _ : Algebra Γ(Spec (.of k), ⊤) Γ(Fgf, Fgf.basicOpen b) :=
      ((Fgf.presheaf.map (homOfLE (Scheme.basicOpen_le _ b)).op).hom.comp
        ((g_k ≫ f_k).appLE ⊤ V.1 le_top).hom).toAlgebra
    have _ : IsScalarTower Γ(Spec (.of k), ⊤) Γ(Fgf, V.1) Γ(Fgf, Fgf.basicOpen b) :=
      .of_algebraMap_eq fun _ ↦ rfl
    have _ : IsLocalization.Away b Γ(Fgf, Fgf.basicOpen b) := V.2.isLocalization_basicOpen b
    have _ : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n
        Γ(Spec (.of k), ⊤) Γ(Fgf, V.1) :=
      TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap.mp hVstd
    exact TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap.mpr
      (TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.trans_localization_away b)
  have hW' : IsAffineOpen W'.1 := W'.2
  have _ : IsOpenImmersion hW'.fromSpec := hW'.isOpenImmersion_fromSpec
  have hW'range : Set.range (hW'.fromSpec ≫ g_k) ⊆ Set.range ι_i := by
    rintro _ ⟨z, rfl⟩; exact hU'le (hW'U' (hW'.range_fromSpec.le ⟨z, rfl⟩))
  let liftW' : Spec Γ(Fgf, W'.1) ⟶ Spec R_i :=
    IsOpenImmersion.lift ι_i (hW'.fromSpec ≫ g_k) hW'range
  have hliftW'_fac : liftW' ≫ ι_i = hW'.fromSpec ≫ g_k := IsOpenImmersion.lift_fac _ _ _
  have hliftW'_et : Etale liftW' := by
    have : Etale (liftW' ≫ ι_i) := by rw [hliftW'_fac]; infer_instance
    exact Etale.of_comp liftW' ι_i
  obtain ⟨β, hβ⟩ := Spec.map_surjective liftW'
  let _ : Algebra R_i Γ(Fgf, W'.1) := β.hom.toAlgebra
  have _ : Algebra.Etale R_i Γ(Fgf, W'.1) :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (hβ ▸ hliftW'_et))
  let _ : Algebra k Γ(Fgf, W'.1) :=
    ((algebraMap R_i Γ(Fgf, W'.1)).comp (algebraMap k R_i)).toAlgebra
  have _ : IsScalarTower k R_i Γ(Fgf, W'.1) := .of_algebraMap_eq fun _ ↦ rfl
  let Q₀ : Ideal Γ(Fgf, W'.1) := (hW'.primeIdealOf ⟨x', hx'W'⟩).asIdeal
  have _ : Q₀.IsPrime := (hW'.primeIdealOf ⟨x', hx'W'⟩).isPrime
  have hQ₀_over : Q₀.LiesOver m := by
    refine ⟨?_⟩
    have hpt : liftW' (hW'.primeIdealOf ⟨x', hx'W'⟩) = (⟨m, hm.isPrime⟩ : Spec R_i) := by
      apply ι_i.isOpenEmbedding.injective
      change (liftW' ≫ ι_i) (hW'.primeIdealOf ⟨x', hx'W'⟩) = x
      rw [hliftW'_fac]
      change g_k (hW'.fromSpec (hW'.primeIdealOf ⟨x', hx'W'⟩)) = x
      rw [hW'.fromSpec_primeIdealOf, hx']
    exact (congrArg PrimeSpectrum.asIdeal (hβ ▸ hpt)).symm
  have _ : Algebra.IsEtaleAt R_i Q₀ := inferInstance
  obtain ⟨t, htQ₀, hstdEt⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R_i) Q₀
  obtain ⟨⟨Q_et⟩⟩ := hstdEt
  let T' := Localization.Away t
  have hdisjT : Disjoint (Submonoid.powers t : Set Γ(Fgf, W'.1)) (Q₀ : Set Γ(Fgf, W'.1)) :=
    (Ideal.disjoint_powers_iff_notMem t (inferInstance : Q₀.IsPrime).isRadical).mpr htQ₀
  let Q' : Ideal T' := Q₀.map (algebraMap _ T')
  have _ : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ Q₀ inferInstance hdisjT
  have _ : Q'.LiesOver Q₀ :=
    ⟨(IsLocalization.under_map_of_isPrime_disjoint _ _ inferInstance hdisjT).symm⟩
  have _ : Q'.LiesOver m := .trans Q' Q₀ m
  have hT_syn : Algebra.IsStandardSyntomicOfRelativeDimension n k Γ(Fgf, W'.1) := by
    have hcomm : Spec.map (CommRingCat.ofHom (algebraMap k Γ(Fgf, W'.1))) =
        hW'.fromSpec ≫ g_k ≫ f_k := by
      have hαβ : CommRingCat.ofHom (algebraMap k Γ(Fgf, W'.1)) = α ≫ β := by rw [hαeq]; rfl
      rw [hαβ, Spec.map_comp, hβ, hα]
      simp only [φ_i, liftW', ← Category.assoc, IsOpenImmersion.lift_fac]
    have hEqHom : algebraMap k Γ(Fgf, W'.1) =
        (((g_k ≫ f_k).appLE ⊤ W'.1 le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom) := by
      have hcomm2 : Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ (g_k ≫ f_k).appLE ⊤ W'.1 le_top) =
          hW'.fromSpec ≫ g_k ≫ f_k := by
        rw [Spec.map_comp, specMap_ΓSpecIso_inv_eq_fromSpec_top]
        exact IsAffineOpen.SpecMap_appLE_fromSpec (g_k ≫ f_k) (isAffineOpen_top _) hW' le_top
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective (hcomm.trans hcomm2.symm))
    rw [← TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap, hEqHom]
    exact (TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso n).right _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hstdW'
  have hT'_syn : Algebra.IsStandardSyntomicOfRelativeDimension n k T' :=
    hT_syn.trans_localization_away t
  obtain ⟨g₀, hg₀m, hstdg₀⟩ :=
    exists_notMem_isStandardSyntomic_of_standardEtale_field Q_et hT'_syn m Q'
  refine hg₀m (hle (Ideal.subset_span ?_))
  rw [Set.mem_ofPred_eq, ← IsScalarTower.algebraMap_eq,
    TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap]
  exact hstdg₀

/-- **Étale source descent for nodal relative curves**: if `g : X' ⟶ X` is an étale surjection,
`f : X ⟶ Spec R` is locally of finite presentation, and `g ≫ f` is at worst nodal of relative
dimension one, then `f` is at worst nodal of relative dimension one. -/
theorem atWorstNodalOfRelativeDimensionOne_of_etale_surjective {R : Type u} [CommRing R]
    {X' X : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Spec (.of R)) [Etale g] [Surjective g]
    [LocallyOfFinitePresentation f] (h : AtWorstNodalOfRelativeDimensionOne (g ≫ f)) :
    AtWorstNodalOfRelativeDimensionOne f := by
  have _ : SyntomicOfRelativeDimension 1 (g ≫ f) := h.syntomic
  have _ : SyntomicOfRelativeDimension 1 f := syntomicOfRelativeDimension_of_etale_surjective g f
  rw [atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec f (Iso.refl _)]
  simp only [Iso.refl_hom, Category.comp_id]
  refine AffineAtWorstNodalOfRelativeDimensionOne.of_comp_surjective g ?_
  have h' := (atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec (g ≫ f) (Iso.refl _)).mp h
  simpa only [Iso.refl_hom, Category.comp_id] using h'

/-- **Postcomposing a nodal curve with an étale affine base map**: if `f : X ⟶ Spec R'` is at
worst nodal of relative dimension one and `R → R'` is étale, then `f ≫ Spec.algebraMap R R'` is
at worst nodal of relative dimension one over `Spec R`. -/
theorem atWorstNodalOfRelativeDimensionOne_comp_etale_spec {R R' : Type u} [CommRing R]
    [CommRing R'] [Algebra R R'] [Algebra.Etale R R'] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R')) (h : AtWorstNodalOfRelativeDimensionOne f) :
    AtWorstNodalOfRelativeDimensionOne (f ≫ Spec.algebraMap R R') := by
  have _ : Etale (Spec.algebraMap R R') :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have _ : SyntomicOfRelativeDimension 1 f := h.syntomic
  have hs : SyntomicOfRelativeDimension 1 (f ≫ Spec.algebraMap R R') :=
    add_zero 1 ▸ inferInstanceAs (SyntomicOfRelativeDimension (1 + 0) (f ≫ Spec.algebraMap R R'))
  rw [atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec _ (Iso.refl _)]
  simp only [Iso.refl_hom, Category.comp_id]
  let _ : X.Over (Spec (.of R')) := ⟨f⟩
  let _ : X.Over (Spec (.of R)) := ⟨f ≫ Spec.algebraMap R R'⟩
  have haff := (atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec f (Iso.refl _)).mp h
  simp only [Iso.refl_hom, Category.comp_id] at haff
  have _ : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R')) := hs |> fun _ ↦ h.syntomic
  have _ : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R)) := hs
  refine AffineAtWorstNodalOfRelativeDimensionOne.mk hs ?_
  have hsing : X.singularLocus R = X.singularLocus R' :=
    Scheme.singularLocus_eq_of_formallyUnramified_base (R := R) (S := R') (X := X) rfl
  change Unramified ((X.singularLocus R).subschemeι ≫ f ≫ Spec.algebraMap R R')
  have hsub : Unramified ((X.singularLocus R').subschemeι ≫ f ≫ Spec.algebraMap R R') := by
    rw [← Category.assoc]
    have _ : Unramified ((X.singularLocus R').subschemeι ≫ f) := haff.unramified_singularLocus
    infer_instance
  have hcongr : ∀ {I J : X.IdealSheafData}, I = J →
      Unramified (I.subschemeι ≫ f ≫ Spec.algebraMap R R') →
      Unramified (J.subschemeι ≫ f ≫ Spec.algebraMap R R') := fun {I J} hIJ hI ↦ by
    subst hIJ; exact hI
  exact hcongr hsing.symm hsub

end EtaleSourceDescent

/-! ### 4. Bounded Node Thickness and Affine Blowup Comparison -/

section BoundedNodeThickness

/-- A relative curve `X` over `Spec B` has **bounded node thickness `n`** along an ideal
`I : Ideal B` if every point in the singular locus of `X ↘ Spec B` admits an étale correspondence
`X ←(g)— Spec T —(ψ)→ Spec (NodeAlgebra R' (u * π ^ k))` over an étale `B`-algebra `R'`, where
`π` is a nonzerodivisor generating `I · R'`, `u` is a unit of `R'`, and `1 ≤ k ≤ n`. -/
@[expose] def HasBoundedNodeThickness (B : Type u) [CommRing B] (I : Ideal B) (X : Scheme.{u})
    [X.Over (Spec (.of B))] [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of B))] (n : ℕ) : Prop :=
  ∀ x : X, x ∈ (X.singularLocus B).support →
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra B R') (_ : Algebra.Etale B R')
      (T : Type u) (_ : CommRing T) (u : R'ˣ) (π : R') (k : ℕ),
      π ∈ nonZeroDivisors R' ∧ 1 ≤ k ∧ k ≤ n ∧ I.map (algebraMap B R') = Ideal.span {π} ∧
      ∃ (g : Spec (.of T) ⟶ X) (ψ : Spec (.of T) ⟶ Spec (.of (NodeAlgebra R' ((u : R') * π ^ k))))
        (y : Spec (.of T)), Etale g ∧ Etale ψ ∧ g y = x ∧
        g ≫ (X ↘ Spec (.of B)) =
          ψ ≫ Spec.algebraMap R' (NodeAlgebra R' ((u : R') * π ^ k)) ≫ Spec.algebraMap B R'

private theorem eqToHom_proj_toSpecCoeff {A : Type u} [CommRing A] {J₁ J₂ : Ideal A} (h : J₁ = J₂) :
    eqToHom (congrArg (fun K : Ideal A ↦ Proj (reesAlgebra.grade K)) h) ≫
      Proj.toSpecCoeff (reesAlgebra.grade J₂) = Proj.toSpecCoeff (reesAlgebra.grade J₁) := by
  subst h; simp

private theorem isIso_fst_of_isPullback_of_isIso_snd {C : Type*} [Category C]
    {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [IsIso g] : IsIso fst :=
  ⟨⟨h.lift (𝟙 X) (f ≫ inv g) (by simp), h.hom_ext (by simp) (by
      rw [← cancel_mono g, Category.assoc, Category.assoc, h.lift_snd_assoc, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id, h.w, Category.id_comp]), by simp⟩⟩

private noncomputable def blowupOfIdealTopIsoProjAux {A : Type u} [CommRing A] (J : Ideal A) :
    { e : (Scheme.IdealSheafData.ofIdealTop (X := Spec (.of A))
        (J.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ≅ Proj (reesAlgebra.grade J) //
      e.hom ≫ Proj.toSpecCoeff (reesAlgebra.grade J) =
        (Scheme.IdealSheafData.ofIdealTop (X := Spec (.of A))
          (J.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowupToBase } := by
  let I := Scheme.IdealSheafData.ofIdealTop (X := Spec (.of A))
    (J.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let U : (Spec (.of A)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hU : IsAffineOpen U.1 := U.2
  have hpb := I.isPullback_blowupChart_fromSpec hU
  have _ : IsIso hU.fromSpec := by rw [IsAffineOpen.fromSpec_top]; infer_instance
  have _ : IsIso (I.blowupChart hU) := isIso_fst_of_isPullback_of_isIso_snd hpb.flip
  have hideal : I.ideal ⟨U.1, hU⟩ = J.map (Scheme.ΓSpecIso (.of A)).inv.hom := by
    simp [I, U, Scheme.IdealSheafData.ofIdealTop_ideal]
  let eRing : A ≃+* Γ(Spec (.of A), ⊤) := (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
  let _ : Algebra A Γ(Spec (.of A), ⊤) := eRing.toRingHom.toAlgebra
  have _ : Module.Flat A Γ(Spec (.of A), ⊤) := Module.Flat.of_linearEquiv
    (LinearEquiv.symm
      { toEquiv := eRing.toEquiv, map_add' := eRing.map_add,
        map_smul' := fun r x ↦ map_mul eRing r x })
  have hpb_aff := TauCeti.AlgebraicGeometry.isPullback_affineBlowup_of_flat J Γ(Spec (.of A), ⊤)
  have _ : IsIso (Spec.map (CommRingCat.ofHom (algebraMap A Γ(Spec (.of A), ⊤)))) := by
    change IsIso (Spec.map (Scheme.ΓSpecIso (.of A)).inv); infer_instance
  let α := TauCeti.AlgebraicGeometry.affineBlowupBaseChangeHom J Γ(Spec (.of A), ⊤) ≫
    pullback.fst (Proj.toSpecCoeff (reesAlgebra.grade J))
      (Spec.map (CommRingCat.ofHom (algebraMap A Γ(Spec (.of A), ⊤))))
  have hα : IsIso α := isIso_fst_of_isPullback_of_isIso_snd hpb_aff
  let eEq := eqToIso (congrArg (fun K : Ideal Γ(Spec (.of A), ⊤) ↦ Proj (reesAlgebra.grade K))
    hideal)
  refine ⟨(asIso (I.blowupChart hU)).symm ≪≫ eEq ≪≫ @asIso _ _ _ _ α hα, ?_⟩
  have h1 : α ≫ Proj.toSpecCoeff (reesAlgebra.grade J) =
      Proj.toSpecCoeff (reesAlgebra.grade (J.map (algebraMap A Γ(Spec (.of A), ⊤)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A Γ(Spec (.of A), ⊤))) := hpb_aff.w
  have h2 := eqToHom_proj_toSpecCoeff hideal
  have hfrom := specMap_ΓSpecIso_inv_eq_fromSpec_top (.of A)
  have hmid : eEq.hom ≫ α ≫ Proj.toSpecCoeff (reesAlgebra.grade J) =
      I.blowupChart hU ≫ I.blowupToBase :=
    (congrArg (eEq.hom ≫ ·) h1).trans <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap A Γ(Spec (.of A), ⊤)))) h2).trans <|
      (congrArg (Proj.toSpecCoeff (reesAlgebra.grade (I.ideal ⟨U.1, hU⟩)) ≫ ·) hfrom).trans hpb.w
  exact (Category.assoc _ _ _).trans <|
    (congrArg ((asIso (I.blowupChart hU)).inv ≫ ·) ((Category.assoc _ _ _).trans hmid)).trans <|
      (asIso (I.blowupChart hU)).inv_hom_id_assoc I.blowupToBase

/-- Canonical isomorphism between the ideal-sheaf blowup of `Spec A` along `ofIdealTop` of a
mapped ideal `J` and the projective Rees spectrum `Proj (reesAlgebra.grade J)`. -/
noncomputable def blowupOfIdealTopIsoProj {A : Type u} [CommRing A] (J : Ideal A) :
    (Scheme.IdealSheafData.ofIdealTop (X := Spec (.of A))
      (J.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup ≅ Proj (reesAlgebra.grade J) :=
  (blowupOfIdealTopIsoProjAux J).1

/-- `blowupOfIdealTopIsoProj` commutes with the projections to `Spec A`. -/
@[reassoc] theorem blowupOfIdealTopIsoProj_hom_comp {A : Type u} [CommRing A] (J : Ideal A) :
    (blowupOfIdealTopIsoProj J).hom ≫ Proj.toSpecCoeff (reesAlgebra.grade J) =
      (Scheme.IdealSheafData.ofIdealTop (X := Spec (.of A))
        (J.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowupToBase :=
  (blowupOfIdealTopIsoProjAux J).2
end BoundedNodeThickness
end PaperLib.NumberTheory.EllipticCurve.MinimalNeronCurve
