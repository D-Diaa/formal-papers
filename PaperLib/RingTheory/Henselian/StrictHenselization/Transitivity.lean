module

public import TauCeti.RingTheory.Henselization.IndEtale
public import TauCeti.RingTheory.StrictHenselization.FromHenselization
public import TauCeti.RingTheory.StrictHenselization.Henselian
public import TauCeti.RingTheory.StrictHenselization.Lift
public import TauCeti.RingTheory.StrictHenselization.Map
public import TauCeti.RingTheory.StrictHenselization.ResidueField

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.Henselization.Jacobson
import TauCeti.RingTheory.StrictHenselization.Etale
import TauCeti.RingTheory.StrictHenselization.IndEtale
import TauCeti.RingTheory.StrictHenselization.MaximalIdeal

/-!
# Ind-Étale Absorption, Stalk Localization, and Transitivity of Pointed Étale Colimits

Universal ind-étale lifting and absorption, localization invariance and prime-stalk identification,
ordinary-to-strict and target-tower transitivity, and Galois automorphism classification for
`TauCeti.StrictHenselization.algebra R Ω`.

## Main definitions

* `PaperLib.StrictHenselization.indEtaleLift`: unique `R`-algebra lift of a pointing `A →ₐ[R] Ω`
  from an ind-étale `R`-algebra `A` to `TauCeti.StrictHenselization.algebra R Ω`.
* `PaperLib.StrictHenselization.indEtaleAbsorptionRingEquiv`,
  `PaperLib.StrictHenselization.etaleAbsorptionRingEquiv`,
  `PaperLib.StrictHenselization.targetCongr`: pointed ind-étale and étale absorption isomorphisms
  and target-equivalence functoriality.
* `PaperLib.StrictHenselization.localizationLift`,
  `PaperLib.StrictHenselization.localizationRingEquiv`,
  `PaperLib.StrictHenselization.primeStalkAtPrimeRingEquiv`,
  `PaperLib.StrictHenselization.primeStalkRingEquiv`: localization invariance and prime-stalk
  identification at `RingHom.ker (algebraMap R Ω)`.
* `PaperLib.StrictHenselization.pairHenselizationRingEquiv`,
  `PaperLib.StrictHenselization.fromHenselizationAbsorptionAlgEquiv`,
  `PaperLib.StrictHenselization.fromHenselizationAlgEquivOfIsSepClosed`,
  `PaperLib.StrictHenselization.towerAlgEquiv`,
  `PaperLib.StrictHenselization.towerSelfRingEquiv`: two-step ordinary-to-strict and iterated
  target-tower transitivity isomorphisms.
* `PaperLib.StrictHenselization.autCongr`,
  `PaperLib.StrictHenselization.localEndEquiv`,
  `PaperLib.StrictHenselization.autMulEquiv`: Galois action and classification of local
  endomorphisms and automorphisms of `TauCeti.StrictHenselization.algebra R Ω`.

## Main results

* `PaperLib.StrictHenselization.toTarget_comp_bijective_of_indEtale`: bijectivity of
  postcomposition with `TauCeti.StrictHenselization.toTarget R Ω` on `A →ₐ[R] algebra R Ω`
  for ind-étale `A`.
* `PaperLib.StrictHenselization.bijective_map_of_indEtale`: bijectivity of the functorial map
  for pointed ind-étale `R`-algebras.
* `PaperLib.StrictHenselization.comap_maximalIdeal_algebraMap`,
  `PaperLib.StrictHenselization.map_ker_algebraMap_eq_maximalIdeal`: contraction and generation
  of the maximal ideal of `TauCeti.StrictHenselization.algebra R Ω` for field targets `Ω`.
* `PaperLib.StrictHenselization.bijective_fromHenselization`: bijectivity of the comparison map
  from the ordinary local henselization when `ResidueField R` is separably closed.
* `PaperLib.StrictHenselization.autCongr_injective`,
  `PaperLib.StrictHenselization.exists_aut_ne_refl_zloc5_quadF5`: injectivity of the Galois
  action and non-rigidity witness over `ℤ_{(5)}` and `𝔽₅[X] ⧸ (X ^ 2 - 2)`.

## References

* M. Raynaud, *Anneaux locaux henséliens*, Lecture Notes in Mathematics 169, Springer, Berlin,
  1970, DOI `10.1007/bfb0069571`.
* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, Berlin, 1990,
  DOI `10.1007/978-3-642-51438-8`.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des schémas*,
  Grundlehren der mathematischen Wissenschaften 166, Springer, Berlin, 1971,
  ISBN `978-3-540-05113-8`.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, 1987, DOI `10.1017/cbo9781139171762`.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u

namespace PaperLib.StrictHenselization

open TauCeti TauCeti.StrictHenselization

/-! ### 1. Pointed ind-étale lifting, absorption, and target-equivalence invariance -/

private theorem algHom_ext_of_indEtale_of_ker_le_jacobson
    {R A T : Type u} {Ω : Type*} [CommRing R] [CommRing A] [CommRing T] [CommRing Ω]
    [Algebra R A] [TauCeti.Algebra.IndEtale R A] [Algebra R T]
    {π : T →+* Ω} (hker : RingHom.ker π ≤ Ideal.jacobson ⊥)
    {f g : A →ₐ[R] T} (hfg : ∀ a, π (f a) = π (g a)) : f = g := by
  obtain ⟨J, _, _, pres, hD⟩ := TauCeti.Algebra.IndEtale.ind_etale (R := R) (S := A)
  have hhom : CommAlgCat.ofHom f = CommAlgCat.ofHom g := by
    refine pres.isColimit.hom_ext fun j ↦ CommAlgCat.hom_ext ?_
    have := hD j
    apply TauCeti.Algebra.FormallyUnramified.ext_of_quotient_eq R (pres.diag.obj j) _ hker
    ext x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hfg ((pres.ι.app j).hom x)
  exact congrArg CommAlgCat.Hom.hom hhom

section IndEtaleLifting
variable (R Ω A : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]
  [CommRing A] [Algebra R A] [TauCeti.Algebra.IndEtale R A]

/-- Postcomposition with `toTarget R Ω` is bijective on `A →ₐ[R] algebra R Ω` for ind-étale `A`. -/
theorem toTarget_comp_bijective_of_indEtale :
    Function.Bijective ((toTarget R Ω).comp : (A →ₐ[R] algebra R Ω) → A →ₐ[R] Ω) := by
  refine ⟨fun f g hfg ↦ algHom_ext_of_indEtale_of_ker_le_jacobson (ker_toTarget_le_jacobson R Ω)
    (fun a ↦ DFunLike.congr_fun hfg a), fun u ↦ ?_⟩
  obtain ⟨J, _, _, pres, hD⟩ := TauCeti.Algebra.IndEtale.ind_etale (R := R) (S := A)
  have hbij (j : J) : Function.Bijective
      ((toTarget R Ω).comp : (pres.diag.obj j →ₐ[R] algebra R Ω) → pres.diag.obj j →ₐ[R] Ω) := by
    have := hD j; exact toTarget_comp_bijective R Ω (pres.diag.obj j)
  let stageLift (j : J) : pres.diag.obj j →ₐ[R] algebra R Ω :=
    Function.surjInv (hbij j).2 (u.comp (pres.ι.app j).hom)
  have hstage (j : J) : (toTarget R Ω).comp (stageLift j) = u.comp (pres.ι.app j).hom :=
    Function.surjInv_eq (hbij j).2 _
  let c : Cocone pres.diag :=
    { pt := CommAlgCat.of R (algebra R Ω)
      ι := { app := fun j ↦ CommAlgCat.ofHom (stageLift j)
             naturality := fun j k φ ↦ by
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
               refine CommAlgCat.hom_ext ((hbij j).1 ?_)
               rw [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, CommAlgCat.hom_ofHom,
                 ← AlgHom.comp_assoc, hstage k, AlgHom.comp_assoc]
               have hw := congrArg CommAlgCat.Hom.hom (pres.ι.naturality φ)
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
                 CommAlgCat.hom_comp] at hw
               rw [hw, hstage j] } }
  let liftHom : CommAlgCat.of R A ⟶ CommAlgCat.of R (algebra R Ω) := pres.isColimit.desc c
  have hcomp : CommAlgCat.ofHom ((toTarget R Ω).comp liftHom.hom) = CommAlgCat.ofHom u := by
    refine pres.isColimit.hom_ext fun j ↦ CommAlgCat.hom_ext ?_
    have hdesc := congrArg CommAlgCat.Hom.hom (pres.isColimit.fac c j)
    simp only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom] at hdesc ⊢
    rw [AlgHom.comp_assoc, hdesc]; exact hstage j
  exact ⟨liftHom.hom, congrArg CommAlgCat.Hom.hom hcomp⟩
variable {R Ω A}

/-- Unique `R`-algebra lift `A →ₐ[R] algebra R Ω` of `u : A →ₐ[R] Ω` for ind-étale `A`. -/
noncomputable def indEtaleLift (u : A →ₐ[R] Ω) : A →ₐ[R] algebra R Ω :=
  Function.surjInv (toTarget_comp_bijective_of_indEtale R Ω A).2 u

/-- Explicit characterization of `indEtaleLift` via `Function.surjInv`. -/
theorem indEtaleLift_def (u : A →ₐ[R] Ω) :
    indEtaleLift u = Function.surjInv (toTarget_comp_bijective_of_indEtale R Ω A).2 u := by rfl

/-- Composing `indEtaleLift u` with `toTarget R Ω` recovers `u`. -/
@[simp, grind =] theorem toTarget_comp_indEtaleLift (u : A →ₐ[R] Ω) :
    (toTarget R Ω).comp (indEtaleLift u) = u :=
  Function.surjInv_eq (toTarget_comp_bijective_of_indEtale R Ω A).2 u

/-- Pointwise compatibility of `indEtaleLift u` with `toTarget R Ω`. -/
@[simp, grind =] theorem toTarget_indEtaleLift (u : A →ₐ[R] Ω) (a : A) :
    toTarget R Ω (indEtaleLift u a) = u a := DFunLike.congr_fun (toTarget_comp_indEtaleLift u) a

/-- Any `f : A →ₐ[R] algebra R Ω` with `(toTarget R Ω).comp f = u` equals `indEtaleLift u`. -/
theorem eq_indEtaleLift {u : A →ₐ[R] Ω} {f : A →ₐ[R] algebra R Ω}
    (hf : (toTarget R Ω).comp f = u) : f = indEtaleLift u :=
  (toTarget_comp_bijective_of_indEtale R Ω A).1 (hf.trans (toTarget_comp_indEtaleLift u).symm)
end IndEtaleLifting
section IndEtaleAbsorption
variable (R Ω A : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]
  [CommRing A] [Algebra R A] [TauCeti.Algebra.IndEtale R A] [Algebra A Ω] [IsScalarTower R A Ω]
private noncomputable def indEtaleBackwardData :
    {g : algebra A Ω →+* algebra R Ω //
      (∀ r, g (algebraMap A (algebra A Ω) (algebraMap R A r)) = algebraMap R (algebra R Ω) r) ∧
      ∀ x, toTarget R Ω (g x) = toTarget A Ω x} :=
  let : Algebra R (algebra A Ω) := ((algebraMap A (algebra A Ω)).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A (algebra A Ω) := IsScalarTower.of_algebraMap_eq' rfl
  have : TauCeti.Algebra.IndEtale R (algebra A Ω) :=
    TauCeti.Algebra.IndEtale.comp (R := R) (S := A) (algebra A Ω)
  let φ := indEtaleLift <| AlgHom.mk (toTarget A Ω).toRingHom fun r ↦ by
    change toTarget A Ω (algebraMap A (algebra A Ω) (algebraMap R A r)) = algebraMap R Ω r
    rw [(toTarget A Ω).commutes, IsScalarTower.algebraMap_apply R A Ω]
  ⟨φ.toRingHom, φ.commutes, toTarget_indEtaleLift _⟩

private noncomputable def indEtaleBackward : algebra A Ω →+* algebra R Ω :=
  (indEtaleBackwardData R Ω A).1

private theorem indEtaleBackward_algebraMap (a : A) :
    indEtaleBackward R Ω A (algebraMap A (algebra A Ω) a) =
      indEtaleLift (IsScalarTower.toAlgHom R A Ω) a := by
  let g : A →ₐ[R] algebra R Ω := AlgHom.mk
    ((indEtaleBackward R Ω A).comp (algebraMap A (algebra A Ω))) (indEtaleBackwardData R Ω A).2.1
  refine DFunLike.congr_fun (eq_indEtaleLift (f := g) (AlgHom.ext fun b ↦ ?_)) a
  exact ((indEtaleBackwardData R Ω A).2.2 _).trans ((toTarget A Ω).commutes b)

private theorem map_comp_indEtaleLift :
    (map (algebraMap R A) (RingHom.id Ω)
      (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R A Ω])).comp
        (indEtaleLift (IsScalarTower.toAlgHom R A Ω)).toRingHom = algebraMap A (algebra A Ω) := by
  let : Algebra R (algebra A Ω) := ((algebraMap A (algebra A Ω)).comp (algebraMap R A)).toAlgebra
  let g₁ : A →ₐ[R] algebra A Ω :=
    AlgHom.mk ((map (algebraMap R A) (RingHom.id Ω)
      (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R A Ω])).comp
      (indEtaleLift (IsScalarTower.toAlgHom R A Ω)).toRingHom) fun r ↦ by
      change map (algebraMap R A) (RingHom.id Ω) _
        (indEtaleLift (IsScalarTower.toAlgHom R A Ω) (algebraMap R A r)) =
        algebraMap A (algebra A Ω) (algebraMap R A r)
      rw [(indEtaleLift (IsScalarTower.toAlgHom R A Ω)).commutes, map_algebraMap]
  let g₂ : A →ₐ[R] algebra A Ω := AlgHom.mk (algebraMap A (algebra A Ω)) fun _ ↦ rfl
  refine congrArg AlgHom.toRingHom (algHom_ext_of_indEtale_of_ker_le_jacobson (f := g₁) (g := g₂)
    (ker_toTarget_le_jacobson A Ω) fun a ↦ ?_)
  change toTarget A Ω (map (algebraMap R A) (RingHom.id Ω) _
    (indEtaleLift (IsScalarTower.toAlgHom R A Ω) a)) = toTarget A Ω (algebraMap A (algebra A Ω) a)
  rw [toTarget_map, RingHom.id_apply, toTarget_indEtaleLift, IsScalarTower.toAlgHom_apply,
    (toTarget A Ω).commutes]

private theorem indEtaleBackward_comp_map :
    (indEtaleBackward R Ω A).comp (map (algebraMap R A) (RingHom.id Ω)
      (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R A Ω])) =
      RingHom.id (algebra R Ω) := by
  refine (map_unique (RingHom.id R) (RingHom.id Ω) (by simp) _ ?_ ?_).trans
    (map_id (R := R) (Ω := Ω))
  · ext r; rw [RingHom.comp_apply, RingHom.comp_apply, map_algebraMap, indEtaleBackward_algebraMap,
      (indEtaleLift _).commutes, RingHom.comp_apply, RingHom.id_apply]
  · ext x; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      RingHom.id_apply]
    exact ((indEtaleBackwardData R Ω A).2.2 _).trans (toTarget_map _ _ _ x)

private theorem map_comp_indEtaleBackward :
    (map (algebraMap R A) (RingHom.id Ω)
      (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R A Ω])).comp
        (indEtaleBackward R Ω A) = RingHom.id (algebra A Ω) := by
  refine (map_unique (RingHom.id A) (RingHom.id Ω) (by simp) _ ?_ ?_).trans
    (map_id (R := A) (Ω := Ω))
  · ext a; rw [RingHom.comp_apply, RingHom.comp_apply, indEtaleBackward_algebraMap]
    simpa using DFunLike.congr_fun (map_comp_indEtaleLift R Ω A) a
  · ext x; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      toTarget_map, RingHom.id_apply]
    exact (indEtaleBackwardData R Ω A).2.2 x

/-- For an ind-étale `R`-algebra `A` pointed in `Ω`, `map (algebraMap R A) (id Ω)` is bijective. -/
theorem bijective_map_of_indEtale :
    Function.Bijective (map (algebraMap R A) (RingHom.id Ω)
      (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R A Ω])) :=
  ⟨fun _ _ h ↦ by
    simpa only [← RingHom.comp_apply, indEtaleBackward_comp_map R Ω A, RingHom.id_apply] using
      congrArg (indEtaleBackward R Ω A) h,
   fun z ↦ ⟨indEtaleBackward R Ω A z, DFunLike.congr_fun (map_comp_indEtaleBackward R Ω A) z⟩⟩

/-- Pointed ind-étale absorption isomorphism `algebra R Ω ≃+* algebra A Ω`. -/
noncomputable def indEtaleAbsorptionRingEquiv : algebra R Ω ≃+* algebra A Ω :=
  RingEquiv.ofRingHom
    (map (algebraMap R A) (RingHom.id Ω)
      (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R A Ω]))
    (indEtaleBackward R Ω A) (map_comp_indEtaleBackward R Ω A) (indEtaleBackward_comp_map R Ω A)

/-- Underlying forward ring homomorphism of `indEtaleAbsorptionRingEquiv`. -/
theorem indEtaleAbsorptionRingEquiv_def :
    (indEtaleAbsorptionRingEquiv R Ω A : algebra R Ω →+* algebra A Ω) = map (algebraMap R A)
      (RingHom.id Ω) (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R A Ω]) := by rfl

/-- Pointwise evaluation of `indEtaleAbsorptionRingEquiv R Ω A`. -/
@[simp, grind =] theorem indEtaleAbsorptionRingEquiv_apply (x : algebra R Ω) :
    indEtaleAbsorptionRingEquiv R Ω A x = map (algebraMap R A) (RingHom.id Ω)
      (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R A Ω]) x := by rfl

/-- `indEtaleAbsorptionRingEquiv R Ω A` intertwines target evaluations into `Ω`. -/
@[grind =] theorem toTarget_indEtaleAbsorptionRingEquiv (x : algebra R Ω) :
    toTarget A Ω (indEtaleAbsorptionRingEquiv R Ω A x) = toTarget R Ω x := by
  rw [indEtaleAbsorptionRingEquiv_apply, toTarget_map, RingHom.id_apply]

/-- `indEtaleAbsorptionRingEquiv R Ω A` carries `indEtaleLift` to `algebraMap A (algebra A Ω)`. -/
@[grind =] theorem indEtaleAbsorptionRingEquiv_indEtaleLift (a : A) :
    indEtaleAbsorptionRingEquiv R Ω A (indEtaleLift (IsScalarTower.toAlgHom R A Ω) a) =
      algebraMap A (algebra A Ω) a := DFunLike.congr_fun (map_comp_indEtaleLift R Ω A) a

/-- The inverse of `indEtaleAbsorptionRingEquiv R Ω A` sends `algebraMap A (algebra A Ω) a` to
`indEtaleLift (IsScalarTower.toAlgHom R A Ω) a`. -/
@[simp, grind =] theorem indEtaleAbsorptionRingEquiv_symm_algebraMap (a : A) :
    (indEtaleAbsorptionRingEquiv R Ω A).symm (algebraMap A (algebra A Ω) a) =
      indEtaleLift (IsScalarTower.toAlgHom R A Ω) a := indEtaleBackward_algebraMap R Ω A a

/-- The inverse of `indEtaleAbsorptionRingEquiv R Ω A` intertwines target evaluations into `Ω`. -/
@[simp, grind =] theorem toTarget_indEtaleAbsorptionRingEquiv_symm (y : algebra A Ω) :
    toTarget R Ω ((indEtaleAbsorptionRingEquiv R Ω A).symm y) = toTarget A Ω y :=
  (indEtaleBackwardData R Ω A).2.2 y
end IndEtaleAbsorption
section EtaleAbsorption
variable (R Ω A : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]
  [CommRing A] [Algebra R A] [Algebra.Etale R A] [Algebra A Ω] [IsScalarTower R A Ω]

/-- Pointed étale absorption isomorphism `algebra R Ω ≃+* algebra A Ω`. -/
noncomputable def etaleAbsorptionRingEquiv : algebra R Ω ≃+* algebra A Ω :=
  indEtaleAbsorptionRingEquiv R Ω A

/-- `etaleAbsorptionRingEquiv` specializes `indEtaleAbsorptionRingEquiv` to étale algebras. -/
theorem etaleAbsorptionRingEquiv_def :
    etaleAbsorptionRingEquiv R Ω A = indEtaleAbsorptionRingEquiv R Ω A := by rfl

/-- Pointwise evaluation of `etaleAbsorptionRingEquiv R Ω A`. -/
@[simp, grind =] theorem etaleAbsorptionRingEquiv_apply (x : algebra R Ω) :
    etaleAbsorptionRingEquiv R Ω A x = map (algebraMap R A) (RingHom.id Ω)
      (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R A Ω]) x := by rfl
end EtaleAbsorption
section TargetCongr
variable {R Ω Ω' Ω'' : Type u} [CommRing R] [CommRing Ω] [CommRing Ω'] [CommRing Ω'']
  [Algebra R Ω] [Algebra R Ω'] [Algebra R Ω'']
private theorem map_algEquiv_comp_symm (e : Ω ≃ₐ[R] Ω') :
    (map (RingHom.id R) e.toRingHom (RingHom.ext fun r ↦ by simp [e.commutes r])).comp
        (map (RingHom.id R) e.symm.toRingHom (RingHom.ext fun r ↦ by simp [e.symm.commutes r])) =
      RingHom.id (algebra R Ω') :=
  (map_unique (RingHom.id R) (RingHom.id Ω') (by simp) _ (by ext r; simp) (by ext x; simp)).trans
    (map_id (R := R) (Ω := Ω'))

/-- `R`-algebra equivalence `algebra R Ω ≃ₐ[R] algebra R Ω'` induced by `e : Ω ≃ₐ[R] Ω'`. -/
noncomputable def targetCongr (e : Ω ≃ₐ[R] Ω') : algebra R Ω ≃ₐ[R] algebra R Ω' :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom
    (map (RingHom.id R) e.toRingHom (RingHom.ext fun r ↦ by simp [e.commutes r]))
    (map (RingHom.id R) e.symm.toRingHom (RingHom.ext fun r ↦ by simp [e.symm.commutes r]))
    (map_algEquiv_comp_symm e) (map_algEquiv_comp_symm e.symm)) (fun r ↦ by simp)

/-- Underlying forward ring homomorphism of `targetCongr`. -/
theorem targetCongr_def (e : Ω ≃ₐ[R] Ω') :
    (targetCongr e : algebra R Ω →+* algebra R Ω') =
      map (RingHom.id R) e.toRingHom (RingHom.ext fun r ↦ by simp [e.commutes r]) := by rfl

/-- Pointwise evaluation of `targetCongr e`. -/
@[simp, grind =] theorem targetCongr_apply (e : Ω ≃ₐ[R] Ω') (x : algebra R Ω) :
    targetCongr e x =
      map (RingHom.id R) e.toRingHom (RingHom.ext fun r ↦ by simp [e.commutes r]) x := by rfl

/-- The inverse of `targetCongr e` is `targetCongr e.symm`. -/
@[simp, grind =] theorem targetCongr_symm (e : Ω ≃ₐ[R] Ω') :
    (targetCongr e).symm = targetCongr e.symm := by ext x; rfl

/-- `targetCongr` sends the identity equivalence `AlgEquiv.refl` to `AlgEquiv.refl`. -/
@[simp, grind =] theorem targetCongr_refl :
    targetCongr (AlgEquiv.refl : Ω ≃ₐ[R] Ω) = AlgEquiv.refl := by
  ext x; change map (RingHom.id R) (RingHom.id Ω) _ x = x; rw [map_id, RingHom.id_apply]

/-- Functoriality of `targetCongr` under composition of `R`-algebra equivalences. -/
theorem targetCongr_trans (e₁ : Ω ≃ₐ[R] Ω') (e₂ : Ω' ≃ₐ[R] Ω'') :
    (targetCongr e₁).trans (targetCongr e₂) = targetCongr (e₁.trans e₂) := by
  ext x; simp only [AlgEquiv.trans_apply, targetCongr_apply, map_map]; rfl

/-- `targetCongr e` intertwines `toTarget R Ω` and `toTarget R Ω'` via `e`. -/
@[grind =] theorem toTarget_targetCongr (e : Ω ≃ₐ[R] Ω') (x : algebra R Ω) :
    toTarget R Ω' (targetCongr e x) = e (toTarget R Ω x) := by
  rw [targetCongr_apply, toTarget_map]; rfl
end TargetCongr
/-! ### 2. Localization invariance and prime-stalk identification -/

section LocalizationInvariance
variable {R Ω : Type u} [CommRing R] [CommRing Ω] [Algebra R Ω]

/-- An element `r : R` whose image in `Ω` is a unit maps to a unit in `algebra R Ω`. -/
theorem isUnit_algebraMap_of_isUnit_target {r : R} (hr : IsUnit (algebraMap R Ω r)) :
    IsUnit (algebraMap R (algebra R Ω) r) :=
  (isUnit_iff_isUnit_toTarget R Ω _).mpr (by rwa [(toTarget R Ω).commutes r])
variable (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S]

/-- Universal `R`-algebra lift `S →ₐ[R] algebra R Ω` from a localization `S` at units in `Ω`. -/
noncomputable def localizationLift (hM : ∀ m ∈ M, IsUnit (algebraMap R Ω m)) :
    S →ₐ[R] algebra R Ω :=
  IsLocalization.liftAlgHom (M := M) (f := Algebra.ofId R (algebra R Ω))
    fun m ↦ isUnit_algebraMap_of_isUnit_target (hM m.1 m.2)

/-- Explicit description of `localizationLift` via `IsLocalization.liftAlgHom`. -/
theorem localizationLift_def (hM : ∀ m ∈ M, IsUnit (algebraMap R Ω m)) :
    localizationLift M S hM = IsLocalization.liftAlgHom (M := M) (f := Algebra.ofId R (algebra R Ω))
      (fun m ↦ isUnit_algebraMap_of_isUnit_target (hM m.1 m.2)) := by rfl

/-- `localizationLift M S hM` commutes with the canonical maps from `R`. -/
@[grind =] theorem localizationLift_algebraMap
    (hM : ∀ m ∈ M, IsUnit (algebraMap R Ω m)) (r : R) :
    localizationLift M S hM (algebraMap R S r) = algebraMap R (algebra R Ω) r :=
  IsLocalization.lift_eq _ r
section TowerPointing
variable [Algebra S Ω] [IsScalarTower R S Ω]
/-- Pointwise compatibility of `localizationLift M S hM` with `toTarget R Ω`. -/
@[simp, grind =] theorem toTarget_localizationLift
    (hM : ∀ m ∈ M, IsUnit (algebraMap R Ω m)) (s : S) :
    toTarget R Ω (localizationLift M S hM s) = algebraMap S Ω s := by
  refine DFunLike.congr_fun (IsLocalization.algHom_ext M (AlgHom.ext fun r ↦ ?_) :
    (toTarget R Ω).comp (localizationLift M S hM) = IsScalarTower.toAlgHom R S Ω) s
  change toTarget R Ω (localizationLift M S hM (algebraMap R S r)) =
    algebraMap S Ω (algebraMap R S r)
  rw [localizationLift_algebraMap, (toTarget R Ω).commutes, IsScalarTower.algebraMap_apply R S Ω]

private theorem localizationLift_eq_indEtaleLift (hM : ∀ m ∈ M, IsUnit (algebraMap R Ω m)) :
    have : TauCeti.Algebra.IndEtale R S := TauCeti.Algebra.IndEtale.of_isLocalization M
    localizationLift M S hM = indEtaleLift (IsScalarTower.toAlgHom R S Ω) := by
  have : TauCeti.Algebra.IndEtale R S := TauCeti.Algebra.IndEtale.of_isLocalization M
  exact eq_indEtaleLift (AlgHom.ext (toTarget_localizationLift M S hM))

variable (R Ω) in
/-- Localization invariance `algebra R Ω ≃+* algebra S Ω` for `IsLocalization M S` over `Ω`. -/
noncomputable def localizationRingEquiv : algebra R Ω ≃+* algebra S Ω :=
  have : TauCeti.Algebra.IndEtale R S := TauCeti.Algebra.IndEtale.of_isLocalization M
  indEtaleAbsorptionRingEquiv R Ω S

/-- Underlying forward ring homomorphism of `localizationRingEquiv`. -/
theorem localizationRingEquiv_def :
    (localizationRingEquiv R Ω M S : algebra R Ω →+* algebra S Ω) = map (algebraMap R S)
      (RingHom.id Ω) (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R S Ω]) := by rfl

/-- Pointwise evaluation of `localizationRingEquiv R Ω M S`. -/
@[simp, grind =] theorem localizationRingEquiv_apply (x : algebra R Ω) :
    localizationRingEquiv R Ω M S x = map (algebraMap R S) (RingHom.id Ω)
      (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R S Ω]) x := by rfl

/-- The inverse of `localizationRingEquiv R Ω M S` sends `algebraMap S (algebra S Ω) s` to
`localizationLift M S _ s`. -/
@[simp, grind =] theorem localizationRingEquiv_symm_algebraMap (s : S) :
    (localizationRingEquiv R Ω M S).symm (algebraMap S (algebra S Ω) s) =
      localizationLift M S (fun m hm ↦ by
        rw [IsScalarTower.algebraMap_apply R S Ω]
        exact (IsLocalization.map_units S ⟨m, hm⟩).map (algebraMap S Ω)) s := by
  have : TauCeti.Algebra.IndEtale R S := TauCeti.Algebra.IndEtale.of_isLocalization M
  change (indEtaleAbsorptionRingEquiv R Ω S).symm (algebraMap S (algebra S Ω) s) = _
  rw [indEtaleAbsorptionRingEquiv_symm_algebraMap, ← localizationLift_eq_indEtaleLift M S]

/-- `localizationRingEquiv R Ω M S` intertwines target evaluations into `Ω`. -/
@[grind =] theorem toTarget_localizationRingEquiv (x : algebra R Ω) :
    toTarget S Ω (localizationRingEquiv R Ω M S x) = toTarget R Ω x := by
  rw [localizationRingEquiv_apply, toTarget_map, RingHom.id_apply]
end TowerPointing
end LocalizationInvariance
section PrimeStalk
/-- When the target `Ω` is a field, `RingHom.ker (algebraMap R Ω)` is a prime ideal of `R`. -/
scoped instance isPrime_ker_algebraMap (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω] :
    (RingHom.ker (algebraMap R Ω)).IsPrime := RingHom.ker_isPrime (algebraMap R Ω)

/-- Canonical `Localization.AtPrime (RingHom.ker (algebraMap R Ω))`-algebra structure on `Ω`. -/
noncomputable instance algebraPrimeStalkTarget (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω] :
    Algebra (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) Ω :=
  (IsLocalization.lift (M := (RingHom.ker (algebraMap R Ω)).primeCompl)
    (g := algebraMap R Ω) fun m ↦ isUnit_iff_ne_zero.mpr m.2).toAlgebra

/-- The canonical prime-stalk algebra structure on `Ω` forms a scalar tower over `R`. -/
instance isScalarTower_primeStalkTarget (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω] :
    IsScalarTower R (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) Ω :=
  IsScalarTower.of_algebraMap_eq fun r ↦
    (IsLocalization.lift_eq (M := (RingHom.ker (algebraMap R Ω)).primeCompl)
      (fun m ↦ isUnit_iff_ne_zero.mpr m.2) r).symm

/-- At `p = RingHom.ker (algebraMap R Ω)` for a field `Ω`, `Localization.AtPrime p → Ω` is local. -/
theorem isLocalHom_algebraMap_atPrime_of_eq_ker {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω]
    (p : Ideal R) [p.IsPrime] [Algebra (Localization.AtPrime p) Ω]
    [IsScalarTower R (Localization.AtPrime p) Ω] (hp : p = RingHom.ker (algebraMap R Ω)) :
    IsLocalHom (algebraMap (Localization.AtPrime p) Ω) :=
  ((local_hom_tfae (algebraMap (Localization.AtPrime p) Ω)).out 1 3).mpr <| by
    rw [maximalIdeal_eq_bot, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime p) Ω, Ideal.map_le_iff_le_comap,
      ← RingHom.ker_eq_comap_bot, hp]

/-- Prime-stalk identification at any prime `p` equipped with a compatible scalar tower to `Ω`. -/
noncomputable def primeStalkAtPrimeRingEquiv {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω]
    (p : Ideal R) [p.IsPrime] [Algebra (Localization.AtPrime p) Ω]
    [IsScalarTower R (Localization.AtPrime p) Ω] :
    algebra R Ω ≃+* algebra (Localization.AtPrime p) Ω :=
  localizationRingEquiv R Ω p.primeCompl (Localization.AtPrime p)
variable (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω]

/-- Prime-stalk identification `algebra R Ω ≃+* algebra (Localization.AtPrime (ker (R → Ω))) Ω`. -/
noncomputable def primeStalkRingEquiv :
    algebra R Ω ≃+* algebra (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) Ω :=
  localizationRingEquiv R Ω (RingHom.ker (algebraMap R Ω)).primeCompl
    (Localization.AtPrime (RingHom.ker (algebraMap R Ω)))

/-- Underlying forward ring homomorphism of `primeStalkRingEquiv`. -/
theorem primeStalkRingEquiv_def :
    (primeStalkRingEquiv R Ω :
      algebra R Ω →+* algebra (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) Ω) =
      map (algebraMap R (Localization.AtPrime (RingHom.ker (algebraMap R Ω)))) (RingHom.id Ω)
        (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R
          (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) Ω]) := by rfl

/-- Pointwise evaluation of `primeStalkRingEquiv R Ω`. -/
@[simp, grind =] theorem primeStalkRingEquiv_apply (x : algebra R Ω) :
    primeStalkRingEquiv R Ω x =
      map (algebraMap R (Localization.AtPrime (RingHom.ker (algebraMap R Ω)))) (RingHom.id Ω)
        (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R
          (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) Ω]) x := by rfl

/-- `primeStalkRingEquiv R Ω` intertwines target evaluations into `Ω`. -/
@[grind =] theorem toTarget_primeStalkRingEquiv (x : algebra R Ω) :
    toTarget (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) Ω
        (primeStalkRingEquiv R Ω x) = toTarget R Ω x :=
  toTarget_localizationRingEquiv (RingHom.ker (algebraMap R Ω)).primeCompl
    (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) x

/-- `primeStalkRingEquiv` carries `maximalIdeal (algebra R Ω)` onto the stalk maximal ideal. -/
@[simp, grind =] theorem map_maximalIdeal_primeStalkRingEquiv :
    (maximalIdeal (algebra R Ω)).map (primeStalkRingEquiv R Ω :
      algebra R Ω →+* algebra (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) Ω) =
      maximalIdeal (algebra (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) Ω) := by
  ext y
  rw [Ideal.mem_map_iff_of_surjective (primeStalkRingEquiv R Ω :
    algebra R Ω →+* algebra (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) Ω)
    (primeStalkRingEquiv R Ω).surjective]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨(primeStalkRingEquiv R Ω).symm y, ?_,
    (primeStalkRingEquiv R Ω).apply_symm_apply y⟩⟩
  · rw [← hxy, ← ker_toTarget_eq_maximalIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, RingEquiv.coe_toRingHom, toTarget_primeStalkRingEquiv]
    exact RingHom.mem_ker.mp ((ker_toTarget_eq_maximalIdeal R Ω).symm ▸ hx)
  · rw [← ker_toTarget_eq_maximalIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← toTarget_primeStalkRingEquiv, (primeStalkRingEquiv R Ω).apply_symm_apply]
    exact RingHom.mem_ker.mp ((ker_toTarget_eq_maximalIdeal
      (Localization.AtPrime (RingHom.ker (algebraMap R Ω))) Ω).symm ▸ hy)

/-- When `Ω` is a field, `maximalIdeal (algebra R Ω)` contracts in `R` to `ker (algebraMap R Ω)`. -/
@[simp] theorem comap_maximalIdeal_algebraMap :
    (maximalIdeal (algebra R Ω)).comap (algebraMap R (algebra R Ω)) =
      RingHom.ker (algebraMap R Ω) := by
  ext r; rw [← ker_toTarget_eq_maximalIdeal R Ω, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, (toTarget R Ω).commutes]

/-- When `Ω` is a field, `RingHom.ker (algebraMap R Ω)` generates `maximalIdeal (algebra R Ω)`. -/
@[simp, grind =] theorem map_ker_algebraMap_eq_maximalIdeal :
    (RingHom.ker (algebraMap R Ω)).map (algebraMap R (algebra R Ω)) =
      maximalIdeal (algebra R Ω) := by
  let p := RingHom.ker (algebraMap R Ω)
  let Rp := Localization.AtPrime p
  have : IsLocalHom (algebraMap Rp Ω) := isLocalHom_algebraMap_atPrime_of_eq_ker p rfl
  have hpush : ((p.map (algebraMap R (algebra R Ω))).map
      (primeStalkRingEquiv R Ω : algebra R Ω →+* algebra Rp Ω)) = maximalIdeal (algebra Rp Ω) := by
    rw [Ideal.map_map, primeStalkRingEquiv_def, map_comp_algebraMap, ← Ideal.map_map,
      maximalIdeal_eq_map Rp Ω, Localization.AtPrime.map_eq_maximalIdeal]
  have hpull (I : Ideal (algebra R Ω)) :
      (I.map (primeStalkRingEquiv R Ω : algebra R Ω →+* algebra Rp Ω)).map
        ((primeStalkRingEquiv R Ω).symm : algebra Rp Ω →+* algebra R Ω) = I := by
    rw [Ideal.map_map, show ((primeStalkRingEquiv R Ω).symm : algebra Rp Ω →+* algebra R Ω).comp
      (primeStalkRingEquiv R Ω : algebra R Ω →+* algebra Rp Ω) = RingHom.id _ from
      RingHom.ext (primeStalkRingEquiv R Ω).symm_apply_apply, Ideal.map_id]
  rw [← hpull (p.map (algebraMap R (algebra R Ω))), hpush,
    ← map_maximalIdeal_primeStalkRingEquiv R Ω, hpull]
end PrimeStalk
/-! ### 3. Two-step ordinary-to-strict and iterated target-tower transitivity -/

section PairHenselizationTransitivity
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  (I : Ideal R) (J : Ideal S) [HenselianRing S J]

/-- Canonical `Henselization.algebra I`-algebra structure on `S` induced by `Henselization.lift`. -/
@[expose, instance_reducible]
noncomputable def pairHenselizationAlgebra (hIJ : I.map (algebraMap R S) ≤ J) :
    Algebra (Henselization.algebra I) S := (Henselization.lift hIJ).toRingHom.toAlgebra

/-- **Pair-henselization absorption**: for an ideal `I ≤ R` and a Henselian pair `(S, J)` with
`I.map (algebraMap R S) ≤ J`, equipping `S` with `pairHenselizationAlgebra I J hIJ` identifies
`algebra R S ≃+* algebra (Henselization.algebra I) S`. -/
noncomputable def pairHenselizationRingEquiv (hIJ : I.map (algebraMap R S) ≤ J) :
    let := pairHenselizationAlgebra I J hIJ; algebra R S ≃+* algebra (Henselization.algebra I) S :=
  let := pairHenselizationAlgebra I J hIJ
  have : IsScalarTower R (Henselization.algebra I) S :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((Henselization.lift hIJ).commutes r).symm
  indEtaleAbsorptionRingEquiv R S (Henselization.algebra I)

/-- Underlying forward ring homomorphism of `pairHenselizationRingEquiv`. -/
theorem pairHenselizationRingEquiv_def (hIJ : I.map (algebraMap R S) ≤ J) :
    let := pairHenselizationAlgebra I J hIJ
    (pairHenselizationRingEquiv I J hIJ : algebra R S →+* algebra (Henselization.algebra I) S) =
      map (algebraMap R (Henselization.algebra I)) (RingHom.id S) (RingHom.ext fun r ↦ by
        change RingHom.id S (algebraMap R S r) =
          Henselization.lift hIJ (algebraMap R (Henselization.algebra I) r); simp) := by rfl

/-- Pointwise evaluation of `pairHenselizationRingEquiv I J hIJ`. -/
@[simp] theorem pairHenselizationRingEquiv_apply (hIJ : I.map (algebraMap R S) ≤ J)
    (x : algebra R S) :
    let := pairHenselizationAlgebra I J hIJ
    pairHenselizationRingEquiv I J hIJ x =
      map (algebraMap R (Henselization.algebra I)) (RingHom.id S) (RingHom.ext fun r ↦ by
        change RingHom.id S (algebraMap R S r) =
          Henselization.lift hIJ (algebraMap R (Henselization.algebra I) r); simp) x := by rfl

/-- `pairHenselizationRingEquiv` intertwines target evaluations into `S`. -/
theorem toTarget_pairHenselizationRingEquiv (hIJ : I.map (algebraMap R S) ≤ J)
    (x : algebra R S) :
    let := pairHenselizationAlgebra I J hIJ
    toTarget (Henselization.algebra I) S (pairHenselizationRingEquiv I J hIJ x) =
      toTarget R S x := by
  let := pairHenselizationAlgebra I J hIJ
  have : IsScalarTower R (Henselization.algebra I) S :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((Henselization.lift hIJ).commutes r).symm
  exact toTarget_indEtaleAbsorptionRingEquiv R S (Henselization.algebra I) x

/-- The inverse of `pairHenselizationRingEquiv I J hIJ` sends `algebraMap _ _ y` to
`indEtaleLift (Henselization.lift hIJ) y`. -/
@[simp] theorem pairHenselizationRingEquiv_symm_algebraMap (hIJ : I.map (algebraMap R S) ≤ J)
    (y : Henselization.algebra I) :
    let := pairHenselizationAlgebra I J hIJ
    (pairHenselizationRingEquiv I J hIJ).symm
        (algebraMap (Henselization.algebra I) (algebra (Henselization.algebra I) S) y) =
      indEtaleLift (Henselization.lift hIJ) y := by
  let := pairHenselizationAlgebra I J hIJ
  have : IsScalarTower R (Henselization.algebra I) S :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((Henselization.lift hIJ).commutes r).symm
  change (indEtaleAbsorptionRingEquiv R S (Henselization.algebra I)).symm _ = _
  rw [indEtaleAbsorptionRingEquiv_symm_algebraMap,
    Henselization.eq_lift hIJ (IsScalarTower.toAlgHom R (Henselization.algebra I) S)]
end PairHenselizationTransitivity
section LocalHenselizationTransitivity
variable (R Ω : Type u) [CommRing R] [IsLocalRing R] [CommRing Ω] [Algebra R Ω]
  [Algebra (Henselization.algebra (maximalIdeal R)) Ω]
  [IsScalarTower R (Henselization.algebra (maximalIdeal R)) Ω]
  [Algebra R (algebra (Henselization.algebra (maximalIdeal R)) Ω)]
  [IsScalarTower R (Henselization.algebra (maximalIdeal R))
    (algebra (Henselization.algebra (maximalIdeal R)) Ω)]

/-- **Local ordinary-to-strict absorption**: for a local ring `R` and a compatible pointing of its
ordinary local henselization in `Ω`,
`algebra R Ω ≃ₐ[R] algebra (Henselization.algebra (maximalIdeal R)) Ω`. -/
noncomputable def fromHenselizationAbsorptionAlgEquiv :
    algebra R Ω ≃ₐ[R] algebra (Henselization.algebra (maximalIdeal R)) Ω :=
  AlgEquiv.ofRingEquiv
    (f := indEtaleAbsorptionRingEquiv R Ω (Henselization.algebra (maximalIdeal R))) fun r ↦ by
    rw [indEtaleAbsorptionRingEquiv_apply, map_algebraMap,
      IsScalarTower.algebraMap_apply R (Henselization.algebra (maximalIdeal R))
        (algebra (Henselization.algebra (maximalIdeal R)) Ω)]

/-- Underlying `RingEquiv` of `fromHenselizationAbsorptionAlgEquiv`. -/
theorem fromHenselizationAbsorptionAlgEquiv_def :
    (fromHenselizationAbsorptionAlgEquiv R Ω).toRingEquiv =
      indEtaleAbsorptionRingEquiv R Ω (Henselization.algebra (maximalIdeal R)) := by rfl

/-- Pointwise evaluation of `fromHenselizationAbsorptionAlgEquiv R Ω`. -/
@[simp, grind =] theorem fromHenselizationAbsorptionAlgEquiv_apply (x : algebra R Ω) :
    fromHenselizationAbsorptionAlgEquiv R Ω x =
      map (algebraMap R (Henselization.algebra (maximalIdeal R))) (RingHom.id Ω)
        (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R
          (Henselization.algebra (maximalIdeal R)) Ω]) x := by rfl

/-- `fromHenselizationAbsorptionAlgEquiv R Ω` intertwines target evaluations into `Ω`. -/
@[grind =] theorem toTarget_fromHenselizationAbsorptionAlgEquiv (x : algebra R Ω) :
    toTarget (Henselization.algebra (maximalIdeal R)) Ω
        (fromHenselizationAbsorptionAlgEquiv R Ω x) = toTarget R Ω x :=
  toTarget_indEtaleAbsorptionRingEquiv R Ω (Henselization.algebra (maximalIdeal R)) x
section WithHenselianTarget
variable [HenselianLocalRing Ω] [IsLocalHom (algebraMap R Ω)]
/-- `fromHenselizationAbsorptionAlgEquiv R Ω` sends `fromHenselization R Ω y` to the structure map
image of `y`. -/
@[grind =] theorem fromHenselizationAbsorptionAlgEquiv_fromHenselization
    (y : Henselization.algebra (maximalIdeal R)) :
    fromHenselizationAbsorptionAlgEquiv R Ω (fromHenselization R Ω y) =
      algebraMap (Henselization.algebra (maximalIdeal R))
        (algebra (Henselization.algebra (maximalIdeal R)) Ω) y := by
  change indEtaleAbsorptionRingEquiv R Ω (Henselization.algebra (maximalIdeal R))
    (fromHenselization R Ω y) = _
  rw [← eq_fromHenselization R Ω (indEtaleLift (IsScalarTower.toAlgHom R _ Ω)),
    indEtaleAbsorptionRingEquiv_indEtaleLift]

/-- The inverse of `fromHenselizationAbsorptionAlgEquiv R Ω` sends the structure map image of `y`
back to `fromHenselization R Ω y`. -/
@[simp, grind =] theorem fromHenselizationAbsorptionAlgEquiv_symm_algebraMap
    (y : Henselization.algebra (maximalIdeal R)) :
    (fromHenselizationAbsorptionAlgEquiv R Ω).symm
        (algebraMap (Henselization.algebra (maximalIdeal R))
          (algebra (Henselization.algebra (maximalIdeal R)) Ω) y) = fromHenselization R Ω y := by
  rw [← fromHenselizationAbsorptionAlgEquiv_fromHenselization R Ω y, AlgEquiv.symm_apply_apply]
end WithHenselianTarget
end LocalHenselizationTransitivity
section SepClosedResidueField
variable (R Ω : Type u) [CommRing R] [IsLocalRing R] [Field Ω] [Algebra R Ω]
  [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
  [Algebra.IsSeparable (ResidueField R) Ω]

/-- A scalar tower `R → ResidueField R → Ω` into a field `Ω` makes `algebraMap R Ω` local. -/
scoped instance isLocalHom_algebraMap_of_residueField_tower : IsLocalHom (algebraMap R Ω) := by
  rw [IsScalarTower.algebraMap_eq R (ResidueField R) Ω]
  exact RingHom.isLocalHom_comp (algebraMap (ResidueField R) Ω) (residue R)
section SepClosed
variable [IsSepClosed (ResidueField R)]

/-- When `ResidueField R` is separably closed and `Ω` is a separable algebraic extension of
`ResidueField R`, the comparison `fromHenselization R Ω` from the ordinary local henselization to
`algebra R Ω` is bijective. -/
theorem bijective_fromHenselization : Function.Bijective (fromHenselization R Ω) := by
  let Rh := Henselization.algebra (maximalIdeal R)
  let eK : ResidueField R ≃+* Ω := RingEquiv.ofBijective (algebraMap (ResidueField R) Ω)
    (IsSepClosed.algebraMap_bijective (ResidueField R) Ω)
  let eRhK : ResidueField R ≃+* ResidueField Rh :=
    RingEquiv.ofBijective (ResidueField.map (algebraMap R Rh))
      (Henselization.residueField_map_bijective R)
  let φ : Ω →ₐ[R] ResidueField Rh := AlgHom.mk (eRhK.toRingHom.comp eK.symm.toRingHom) fun r ↦ by
    have hr : eK (residue R r) = algebraMap R Ω r := by
      change algebraMap (ResidueField R) Ω (residue R r) = algebraMap R Ω r
      rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply R (ResidueField R) Ω]
    change eRhK (eK.symm (algebraMap R Ω r)) = algebraMap R (ResidueField Rh) r
    rw [← hr, eK.symm_apply_apply]
    change ResidueField.map (algebraMap R Rh) (residue R r) = algebraMap R (ResidueField Rh) r
    rw [ResidueField.map_residue, IsScalarTower.algebraMap_apply R Rh (ResidueField Rh),
      ResidueField.algebraMap_eq]
  let g : algebra R Ω →ₐ[R] Rh := lift R Ω φ
  have hg1 : g.comp (fromHenselization R Ω) = AlgHom.id R Rh :=
    Henselization.algHom_ext_of_map_le_jacobson (Henselization.extended_le_jacobson _)
  have hθ_res (y : Rh) :
      toTarget R Ω (fromHenselization R Ω y) = eK (eRhK.symm (residue Rh y)) := by
    obtain ⟨k, hk⟩ := eRhK.surjective (residue Rh y)
    obtain ⟨r, rfl⟩ := residue_surjective (R := R) k
    have hrRh : residue Rh (algebraMap R Rh r) = residue Rh y := by
      rw [← ResidueField.map_residue]; exact hk
    have hloc : IsLocalHom (fromHenselization R Ω).toRingHom :=
      isLocalHom_toRingHom (fromHenselization R Ω)
    have hm : fromHenselization R Ω (y - algebraMap R Rh r) ∈ maximalIdeal (algebra R Ω) :=
      map_maximalIdeal_le (fromHenselization R Ω).toRingHom
        (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp hrRh.symm))
    have h0 : toTarget R Ω (fromHenselization R Ω (y - algebraMap R Rh r)) = 0 :=
      RingHom.mem_ker.mp ((ker_toTarget_eq_maximalIdeal R Ω).symm ▸ hm)
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [h0, (fromHenselization R Ω).commutes, (toTarget R Ω).commutes, ← hk, eRhK.symm_apply_apply]
    change algebraMap R Ω r = algebraMap (ResidueField R) Ω (residue R r)
    rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply R (ResidueField R) Ω]
  have hg2 : ((fromHenselization R Ω).comp g).toRingHom = RingHom.id (algebra R Ω) := by
    refine (map_unique (RingHom.id R) (RingHom.id Ω) (by simp) _ (by ext r; simp) ?_).trans
      (map_id (R := R) (Ω := Ω))
    ext x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      RingHom.id_apply]
    rw [hθ_res (g x), residue_lift]
    exact (congrArg eK (eRhK.symm_apply_apply _)).trans (eK.apply_symm_apply _)
  refine ⟨fun y₁ y₂ h ↦ ?_, fun x ↦ ⟨g x, DFunLike.congr_fun hg2 x⟩⟩
  have hg1_y (y : Rh) : g (fromHenselization R Ω y) = y := DFunLike.congr_fun hg1 y
  rw [← hg1_y y₁, ← hg1_y y₂, h]

/-- When `ResidueField R` is separably closed and `Ω` is a separable algebraic extension of
`ResidueField R`, `fromHenselization R Ω` defines an `R`-algebra isomorphism
`Henselization.algebra (maximalIdeal R) ≃ₐ[R] algebra R Ω`. -/
noncomputable def fromHenselizationAlgEquivOfIsSepClosed :
    Henselization.algebra (maximalIdeal R) ≃ₐ[R] algebra R Ω :=
  AlgEquiv.ofBijective (fromHenselization R Ω) (bijective_fromHenselization R Ω)

/-- Underlying `R`-algebra homomorphism of `fromHenselizationAlgEquivOfIsSepClosed`. -/
theorem fromHenselizationAlgEquivOfIsSepClosed_def :
    (fromHenselizationAlgEquivOfIsSepClosed R Ω).toAlgHom = fromHenselization R Ω := by rfl

/-- Pointwise evaluation of `fromHenselizationAlgEquivOfIsSepClosed R Ω`. -/
@[simp, grind =] theorem fromHenselizationAlgEquivOfIsSepClosed_apply
    (x : Henselization.algebra (maximalIdeal R)) :
    fromHenselizationAlgEquivOfIsSepClosed R Ω x = fromHenselization R Ω x := by rfl
end SepClosed
end SepClosedResidueField
section TargetTowerTransitivity
variable (R Ω Ψ : Type u) [CommRing R] [CommRing Ω] [CommRing Ψ]
  [Algebra R Ω] [Algebra R Ψ] [Algebra Ω Ψ] [IsScalarTower R Ω Ψ]
private theorem isScalarTower_of_target_eq [Algebra (algebra R Ω) Ψ]
    (hΨ : algebraMap (algebra R Ω) Ψ = (algebraMap Ω Ψ).comp (toTarget R Ω).toRingHom) :
    IsScalarTower R (algebra R Ω) Ψ :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [RingHom.ext_iff.mp hΨ (algebraMap R (algebra R Ω) r), RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, (toTarget R Ω).commutes,
      IsScalarTower.algebraMap_apply R Ω Ψ]
section GeneralTower
variable [Algebra (algebra R Ω) Ψ] [Algebra R (algebra (algebra R Ω) Ψ)]
  [IsScalarTower R (algebra R Ω) (algebra (algebra R Ω) Ψ)]

/-- **Iterated target-tower transitivity**: along an `R`-algebra tower `R → Ω → Ψ`, when `Ψ` is
equipped with the `algebra R Ω`-algebra structure `(algebraMap Ω Ψ).comp (toTarget R Ω)`, the
functorial map induces an `R`-algebra isomorphism `algebra R Ψ ≃ₐ[R] algebra (algebra R Ω) Ψ`. -/
noncomputable def towerAlgEquiv
    (hΨ : algebraMap (algebra R Ω) Ψ = (algebraMap Ω Ψ).comp (toTarget R Ω).toRingHom) :
    algebra R Ψ ≃ₐ[R] algebra (algebra R Ω) Ψ :=
  have := isScalarTower_of_target_eq R Ω Ψ hΨ
  AlgEquiv.ofRingEquiv (f := indEtaleAbsorptionRingEquiv R Ψ (algebra R Ω)) fun r ↦ by
    rw [indEtaleAbsorptionRingEquiv_apply, map_algebraMap,
      IsScalarTower.algebraMap_apply R (algebra R Ω) (algebra (algebra R Ω) Ψ)]

/-- Underlying forward ring homomorphism of `towerAlgEquiv`. -/
theorem towerAlgEquiv_def
    (hΨ : algebraMap (algebra R Ω) Ψ = (algebraMap Ω Ψ).comp (toTarget R Ω).toRingHom) :
    (towerAlgEquiv R Ω Ψ hΨ : algebra R Ψ →+* algebra (algebra R Ω) Ψ) =
      map (algebraMap R (algebra R Ω)) (RingHom.id Ψ)
        (by have := isScalarTower_of_target_eq R Ω Ψ hΨ
            exact RingHom.ext fun r ↦ by
              simp [IsScalarTower.algebraMap_apply R (algebra R Ω) Ψ]) := by rfl

/-- Pointwise evaluation of `towerAlgEquiv R Ω Ψ hΨ`. -/
@[simp, grind =] theorem towerAlgEquiv_apply
    (hΨ : algebraMap (algebra R Ω) Ψ = (algebraMap Ω Ψ).comp (toTarget R Ω).toRingHom)
    (x : algebra R Ψ) :
    towerAlgEquiv R Ω Ψ hΨ x = map (algebraMap R (algebra R Ω)) (RingHom.id Ψ)
      (by have := isScalarTower_of_target_eq R Ω Ψ hΨ
          exact RingHom.ext fun r ↦ by
            simp [IsScalarTower.algebraMap_apply R (algebra R Ω) Ψ]) x := by rfl

/-- `towerAlgEquiv R Ω Ψ hΨ` intertwines target evaluations into `Ψ`. -/
@[grind =] theorem toTarget_towerAlgEquiv
    (hΨ : algebraMap (algebra R Ω) Ψ = (algebraMap Ω Ψ).comp (toTarget R Ω).toRingHom)
    (x : algebra R Ψ) :
    toTarget (algebra R Ω) Ψ (towerAlgEquiv R Ω Ψ hΨ x) = toTarget R Ψ x := by
  rw [towerAlgEquiv_apply, toTarget_map, RingHom.id_apply]

/-- The inverse of `towerAlgEquiv R Ω Ψ hΨ` sends `algebraMap _ _ y` to the functorial map along
`(id R, algebraMap Ω Ψ)`. -/
@[simp, grind =] theorem towerAlgEquiv_symm_algebraMap
    (hΨ : algebraMap (algebra R Ω) Ψ = (algebraMap Ω Ψ).comp (toTarget R Ω).toRingHom)
    (y : algebra R Ω) :
    (towerAlgEquiv R Ω Ψ hΨ).symm (algebraMap (algebra R Ω) (algebra (algebra R Ω) Ψ) y) =
      map (RingHom.id R) (algebraMap Ω Ψ)
        (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R Ω Ψ]) y := by
  have := isScalarTower_of_target_eq R Ω Ψ hΨ
  let m : algebra R Ω →ₐ[R] algebra R Ψ :=
    AlgHom.mk (map (RingHom.id R) (algebraMap Ω Ψ)
      (RingHom.ext fun r ↦ by simp [IsScalarTower.algebraMap_apply R Ω Ψ])) fun r ↦ by
      change map (RingHom.id R) (algebraMap Ω Ψ) _ (algebraMap R (algebra R Ω) r) =
        algebraMap R (algebra R Ψ) r
      rw [map_algebraMap, RingHom.id_apply]
  change (indEtaleAbsorptionRingEquiv R Ψ (algebra R Ω)).symm _ = m y
  rw [indEtaleAbsorptionRingEquiv_symm_algebraMap, ← eq_indEtaleLift (f := m) (AlgHom.ext fun z ↦ by
    change toTarget R Ψ (map (RingHom.id R) (algebraMap Ω Ψ) _ z) = algebraMap (algebra R Ω) Ψ z
    rw [toTarget_map, RingHom.ext_iff.mp hΨ z, RingHom.comp_apply]; rfl)]
end GeneralTower

/-- Self-contained ring equivalence `algebra R Ψ ≃+* algebra (algebra R Ω) Ψ` equipping `Ψ` with
the `(algebra R Ω)`-algebra structure `(algebraMap Ω Ψ).comp (toTarget R Ω)`. -/
noncomputable def towerSelfRingEquiv :
    let : Algebra (algebra R Ω) Ψ := ((algebraMap Ω Ψ).comp (toTarget R Ω).toRingHom).toAlgebra
    algebra R Ψ ≃+* algebra (algebra R Ω) Ψ :=
  let : Algebra (algebra R Ω) Ψ := ((algebraMap Ω Ψ).comp (toTarget R Ω).toRingHom).toAlgebra
  have := isScalarTower_of_target_eq R Ω Ψ rfl
  indEtaleAbsorptionRingEquiv R Ψ (algebra R Ω)

/-- Underlying forward ring homomorphism of `towerSelfRingEquiv`. -/
theorem towerSelfRingEquiv_def :
    let : Algebra (algebra R Ω) Ψ := ((algebraMap Ω Ψ).comp (toTarget R Ω).toRingHom).toAlgebra
    (towerSelfRingEquiv R Ω Ψ : algebra R Ψ →+* algebra (algebra R Ω) Ψ) =
      map (algebraMap R (algebra R Ω)) (RingHom.id Ψ)
        (by let : Algebra (algebra R Ω) Ψ :=
              ((algebraMap Ω Ψ).comp (toTarget R Ω).toRingHom).toAlgebra
            have := isScalarTower_of_target_eq R Ω Ψ rfl
            exact RingHom.ext fun r ↦ by
              simp [IsScalarTower.algebraMap_apply R (algebra R Ω) Ψ]) := by rfl
end TargetTowerTransitivity
/-! ### 4. Galois action on pointed étale colimits and non-uniqueness of automorphisms -/

section GaloisAction
variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]

/-- **Galois action on pointed étale colimits**: `targetCongr` assembles into a group homomorphism
`(Ω ≃ₐ[R] Ω) →* (algebra R Ω ≃ₐ[R] algebra R Ω)`. -/
noncomputable def autCongr : (Ω ≃ₐ[R] Ω) →* (algebra R Ω ≃ₐ[R] algebra R Ω) where
  toFun := targetCongr
  map_one' := targetCongr_refl
  map_mul' σ τ := (targetCongr_trans τ σ).symm

/-- `autCongr` acts on `σ : Ω ≃ₐ[R] Ω` by `targetCongr σ`. -/
theorem autCongr_def (σ : Ω ≃ₐ[R] Ω) : autCongr R Ω σ = targetCongr σ := by rfl

/-- Pointwise evaluation of `autCongr R Ω σ`. -/
@[simp, grind =] theorem autCongr_apply (σ : Ω ≃ₐ[R] Ω) (x : algebra R Ω) :
    autCongr R Ω σ x = targetCongr σ x := by rfl

/-- `autCongr R Ω σ` intertwines `toTarget R Ω` with `σ`. -/
@[grind =] theorem toTarget_autCongr_apply (σ : Ω ≃ₐ[R] Ω) (x : algebra R Ω) :
    toTarget R Ω (autCongr R Ω σ x) = σ (toTarget R Ω x) := toTarget_targetCongr σ x

/-- When `toTarget R Ω` is surjective, `autCongr R Ω` is injective. -/
theorem autCongr_injective (hsurj : Function.Surjective (toTarget R Ω)) :
    Function.Injective (autCongr R Ω) := by
  intro σ τ h; ext α; obtain ⟨x, rfl⟩ := hsurj α
  simpa only [toTarget_autCongr_apply] using congrArg (toTarget R Ω) (DFunLike.congr_fun h x)
end GaloisAction
section LocalAutomorphisms
private theorem isLocalHom_of_algEquiv {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (σ : A ≃ₐ[R] B) :
    IsLocalHom (σ : A →ₐ[R] B) := ⟨fun _ ha ↦ (MulEquiv.isUnit_map σ.toRingEquiv).mp ha⟩
variable (R Ω : Type u) [CommRing R] [IsLocalRing R] [Field Ω] [Algebra R Ω]
  [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]

/-- Restrict a `ResidueField R`-algebra automorphism of `Ω` to an `R`-algebra automorphism. -/
noncomputable def restrictScalarsAlgEquiv (τ : Ω ≃ₐ[ResidueField R] Ω) : Ω ≃ₐ[R] Ω :=
  { τ with
    commutes' := fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R (ResidueField R) Ω]; exact τ.commutes _ }
variable [Algebra.IsSeparable (ResidueField R) Ω]
private theorem toResidueFieldAlgHom_commutes
    (f : algebra R Ω →ₐ[R] algebra R Ω) [IsLocalHom f.toRingHom] (k : ResidueField R) :
    (residueFieldEquiv R Ω) (ResidueField.map f.toRingHom
      ((residueFieldEquiv R Ω).symm (algebraMap (ResidueField R) Ω k))) =
      algebraMap (ResidueField R) Ω k := by
  obtain ⟨r, rfl⟩ := residue_surjective (R := R) k
  rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply R (ResidueField R) Ω,
    ← (toTarget R Ω).commutes r, residueFieldEquiv_symm_toTarget, ResidueField.map_residue,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes r, residueFieldEquiv_residue]

private noncomputable def localEndToTargetEnd
    (f : {g : algebra R Ω →ₐ[R] algebra R Ω // IsLocalHom g}) : Ω →ₐ[ResidueField R] Ω :=
  have : IsLocalHom f.1.toRingHom := ⟨f.2.map_nonunit⟩
  AlgHom.mk ((residueFieldEquiv R Ω).toRingHom.comp
    ((ResidueField.map f.1.toRingHom).comp (residueFieldEquiv R Ω).symm.toRingHom))
    (toResidueFieldAlgHom_commutes R Ω f.1)

private theorem localEndToTargetEnd_toTarget
    (f : {g : algebra R Ω →ₐ[R] algebra R Ω // IsLocalHom g}) (x : algebra R Ω) :
    localEndToTargetEnd R Ω f (toTarget R Ω x) = toTarget R Ω (f.1 x) := by
  have : IsLocalHom f.1.toRingHom := ⟨f.2.map_nonunit⟩
  change residueFieldEquiv R Ω
    (ResidueField.map f.1.toRingHom ((residueFieldEquiv R Ω).symm (toTarget R Ω x))) = _
  rw [residueFieldEquiv_symm_toTarget, ResidueField.map_residue, residueFieldEquiv_residue]; rfl

/-- **Classification of local `R`-algebra endomorphisms of `algebra R Ω`**: over a local ring `R`
with a separable algebraic field extension `Ω` of `ResidueField R`, local `R`-algebra endomorphisms
of `algebra R Ω` correspond bijectively to `ResidueField R`-algebra endomorphisms of `Ω`. -/
noncomputable def localEndEquiv :
    {f : algebra R Ω →ₐ[R] algebra R Ω // IsLocalHom f} ≃ (Ω →ₐ[ResidueField R] Ω) where
  toFun := localEndToTargetEnd R Ω
  invFun φ := ⟨lift R Ω ((residueFieldEquiv R Ω).symm.toAlgHom.comp (φ.restrictScalars R)),
    inferInstance⟩
  left_inv f := Subtype.ext <| (eq_lift R Ω ((residueFieldEquiv R Ω).symm.toAlgHom.comp
      ((localEndToTargetEnd R Ω f).restrictScalars R)) <|
    AlgHom.ext fun x ↦ (residueFieldEquiv R Ω).injective <| by
      change residueFieldEquiv R Ω (residue (algebra R Ω) (f.1 x)) =
        residueFieldEquiv R Ω
          ((residueFieldEquiv R Ω).symm (localEndToTargetEnd R Ω f (toTarget R Ω x)))
      rw [residueFieldEquiv_residue, AlgEquiv.apply_symm_apply, localEndToTargetEnd_toTarget]).symm
  right_inv φ := AlgHom.ext fun α ↦ by
    obtain ⟨x, rfl⟩ := toTarget_surjective R Ω α
    rw [localEndToTargetEnd_toTarget, ← residueFieldEquiv_residue, residue_lift]
    exact (residueFieldEquiv R Ω).apply_symm_apply _

/-- Underlying ring homomorphism of `localEndEquiv R Ω f` via `ResidueField.map`. -/
theorem localEndEquiv_def (f : {g : algebra R Ω →ₐ[R] algebra R Ω // IsLocalHom g}) :
    have : IsLocalHom f.1.toRingHom := ⟨f.2.map_nonunit⟩
    (localEndEquiv R Ω f : Ω →+* Ω) = (residueFieldEquiv R Ω).toRingHom.comp
      ((ResidueField.map f.1.toRingHom).comp (residueFieldEquiv R Ω).symm.toRingHom) := by rfl

/-- Compatibility of `localEndEquiv R Ω f` with `toTarget R Ω`. -/
@[simp, grind =] theorem localEndEquiv_apply_toTarget
    (f : {g : algebra R Ω →ₐ[R] algebra R Ω // IsLocalHom g}) (x : algebra R Ω) :
    localEndEquiv R Ω f (toTarget R Ω x) = toTarget R Ω (f.1 x) :=
  localEndToTargetEnd_toTarget R Ω f x

/-- The underlying `R`-algebra endomorphism of `(localEndEquiv R Ω).symm φ`. -/
@[simp, grind =] theorem localEndEquiv_symm_apply (φ : Ω →ₐ[ResidueField R] Ω) :
    ((localEndEquiv R Ω).symm φ).1 =
      lift R Ω ((residueFieldEquiv R Ω).symm.toAlgHom.comp (φ.restrictScalars R)) := by rfl

private noncomputable def autToTargetAut (σ : algebra R Ω ≃ₐ[R] algebra R Ω) :
    Ω ≃ₐ[ResidueField R] Ω :=
  AlgEquiv.ofAlgHom
    (localEndEquiv R Ω ⟨σ.toAlgHom, isLocalHom_of_algEquiv σ⟩)
    (localEndEquiv R Ω ⟨σ.symm.toAlgHom, isLocalHom_of_algEquiv σ.symm⟩)
    (AlgHom.ext fun α ↦ by
      obtain ⟨x, rfl⟩ := toTarget_surjective R Ω α
      rw [AlgHom.comp_apply, localEndEquiv_apply_toTarget, localEndEquiv_apply_toTarget]
      exact congrArg (toTarget R Ω) (σ.apply_symm_apply x))
    (AlgHom.ext fun α ↦ by
      obtain ⟨x, rfl⟩ := toTarget_surjective R Ω α
      rw [AlgHom.comp_apply, localEndEquiv_apply_toTarget, localEndEquiv_apply_toTarget]
      exact congrArg (toTarget R Ω) (σ.symm_apply_apply x))

/-- **Galois automorphism isomorphism**: over a local ring `R` with a separable algebraic field
extension `Ω` of `ResidueField R`, `R`-algebra automorphisms of `algebra R Ω` form a group
canonically isomorphic to `Ω ≃ₐ[ResidueField R] Ω`, inverse to `autCongr` along scalar restriction
from `ResidueField R` to `R`. -/
noncomputable def autMulEquiv :
    (algebra R Ω ≃ₐ[R] algebra R Ω) ≃* (Ω ≃ₐ[ResidueField R] Ω) where
  toFun := autToTargetAut R Ω
  invFun τ := autCongr R Ω (restrictScalarsAlgEquiv R Ω τ)
  left_inv σ := AlgEquiv.ext fun x ↦ DFunLike.congr_fun
    (map_unique (RingHom.id R) (restrictScalarsAlgEquiv R Ω (autToTargetAut R Ω σ)).toRingHom
      _ σ.toRingHom (RingHom.ext fun r ↦ by simp [σ.commutes r])
      (RingHom.ext fun y ↦ (localEndEquiv_apply_toTarget R Ω
        ⟨σ.toAlgHom, isLocalHom_of_algEquiv σ⟩ y).symm)).symm x
  right_inv τ := AlgEquiv.ext fun α ↦ by
    obtain ⟨x, rfl⟩ := toTarget_surjective R Ω α
    exact (localEndEquiv_apply_toTarget R Ω _ x).trans
      (toTarget_autCongr_apply R Ω (restrictScalarsAlgEquiv R Ω τ) x)
  map_mul' σ₁ σ₂ := AlgEquiv.ext fun α ↦ by
    obtain ⟨x, rfl⟩ := toTarget_surjective R Ω α
    change localEndEquiv R Ω _ (toTarget R Ω x) =
      localEndEquiv R Ω _ (localEndEquiv R Ω _ (toTarget R Ω x))
    rw [localEndEquiv_apply_toTarget, localEndEquiv_apply_toTarget, localEndEquiv_apply_toTarget]
    rfl

/-- Underlying `ResidueField R`-algebra endomorphism of `autMulEquiv R Ω σ`. -/
theorem autMulEquiv_def (σ : algebra R Ω ≃ₐ[R] algebra R Ω) :
    (autMulEquiv R Ω σ).toAlgHom =
      localEndEquiv R Ω ⟨σ.toAlgHom, ⟨fun _ ha ↦ (MulEquiv.isUnit_map σ.toRingEquiv).mp ha⟩⟩ := by
  rfl

/-- Compatibility of `autMulEquiv R Ω σ` with `toTarget R Ω`. -/
@[simp, grind =] theorem autMulEquiv_apply_toTarget
    (σ : algebra R Ω ≃ₐ[R] algebra R Ω) (x : algebra R Ω) :
    autMulEquiv R Ω σ (toTarget R Ω x) = toTarget R Ω (σ x) :=
  localEndEquiv_apply_toTarget R Ω ⟨σ.toAlgHom, isLocalHom_of_algEquiv σ⟩ x

/-- Pointwise evaluation of `(autMulEquiv R Ω).symm τ`. -/
@[simp, grind =] theorem autMulEquiv_symm_apply
    (τ : Ω ≃ₐ[ResidueField R] Ω) (x : algebra R Ω) :
    (autMulEquiv R Ω).symm τ x = autCongr R Ω (restrictScalarsAlgEquiv R Ω τ) x := by rfl
end LocalAutomorphisms
/-! ### 5. Non-vacuity and non-rigidity witness on `ℤ_{(5)}` and `𝔽₅[X] ⧸ (X ^ 2 - 2)` -/

section NonRigidityWitness
open Polynomial
/-- `(5) ⊆ ℤ` is a prime ideal. -/
scoped instance isPrime_span_five_int : (Ideal.span {(5 : ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5))

private instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The `1`-dimensional local ring `ℤ_{(5)} = Localization.AtPrime (Ideal.span {(5 : ℤ)})`. -/
abbrev ZLoc5 : Type := Localization.AtPrime (Ideal.span {(5 : ℤ)})

private theorem irreducible_X_sq_sub_two_zmod5 :
    Irreducible (X ^ 2 - C (2 : ZMod 5) : (ZMod 5)[X]) := by
  have hdeg : (X ^ 2 - C (2 : ZMod 5) : (ZMod 5)[X]).natDegree = 2 := by compute_degree!
  have hmonic : (X ^ 2 - C (2 : ZMod 5) : (ZMod 5)[X]).Monic := by monicity!
  refine (hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
    (Multiset.eq_zero_of_forall_notMem fun a ha ↦ ?_)
  rw [mem_roots hmonic.ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at ha
  revert a ha; decide

/-- `X ^ 2 - 2` is irreducible over `𝔽₅`. -/
scoped instance fact_irreducible_X_sq_sub_two_zmod5 :
    Fact (Irreducible (X ^ 2 - C (2 : ZMod 5) : (ZMod 5)[X])) := ⟨irreducible_X_sq_sub_two_zmod5⟩

/-- The quadratic separable field extension `𝔽₅[X] ⧸ (X ^ 2 - 2)` of `𝔽₅`. -/
abbrev QuadF5 : Type := AdjoinRoot (X ^ 2 - C (2 : ZMod 5) : (ZMod 5)[X])

private instance finiteDimensional_quadF5 : FiniteDimensional (ZMod 5) QuadF5 :=
  (AdjoinRoot.powerBasis irreducible_X_sq_sub_two_zmod5.ne_zero).finite

private noncomputable def zloc5ToZMod5 : ZLoc5 →+* ZMod 5 :=
  IsLocalization.lift (M := (Ideal.span {(5 : ℤ)}).primeCompl) (g := Int.castRingHom (ZMod 5))
    fun m ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
      m.2 (Ideal.mem_span_singleton.mpr (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h0))

private theorem ker_zloc5ToZMod5 : RingHom.ker zloc5ToZMod5 = maximalIdeal ZLoc5 := by
  have : IsLocalHom zloc5ToZMod5 := ((local_hom_tfae zloc5ToZMod5).out 1 3).mpr <| by
    rw [maximalIdeal_eq_bot, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      show zloc5ToZMod5.comp (algebraMap ℤ ZLoc5) = Int.castRingHom (ZMod 5) from
        RingHom.ext fun n ↦ IsLocalization.lift_eq _ n,
      Ideal.map_span, Set.image_singleton,
      show (Int.castRingHom (ZMod 5)) 5 = 0 by decide, Ideal.span_singleton_eq_bot.mpr rfl]
  simpa only [RingHom.ker_eq_comap_bot, maximalIdeal_eq_bot] using maximalIdeal_comap zloc5ToZMod5

/-- Canonical ring equivalence `ResidueField ZLoc5 ≃+* ZMod 5`. -/
noncomputable def residueZLoc5Equiv : ResidueField ZLoc5 ≃+* ZMod 5 :=
  (Ideal.quotEquivOfEq ker_zloc5ToZMod5.symm).trans (RingHom.quotientKerEquivOfSurjective fun a ↦
    ⟨algebraMap ℤ ZLoc5 a.val, by rw [zloc5ToZMod5, IsLocalization.lift_eq]; simp⟩)

/-- Canonical `ResidueField ZLoc5`-algebra structure on `QuadF5` via `residueZLoc5Equiv`. -/
noncomputable instance algebraResidueZLoc5QuadF5 : Algebra (ResidueField ZLoc5) QuadF5 :=
  ((algebraMap (ZMod 5) QuadF5).comp residueZLoc5Equiv.toRingHom).toAlgebra

private theorem algebraMap_residueZLoc5_quadF5 (k : ResidueField ZLoc5) :
    algebraMap (ResidueField ZLoc5) QuadF5 k =
      algebraMap (ZMod 5) QuadF5 (residueZLoc5Equiv k) := rfl

/-- Canonical `ZLoc5`-algebra structure on `QuadF5` factoring through `ResidueField ZLoc5`. -/
noncomputable instance algebraZLoc5QuadF5 : Algebra ZLoc5 QuadF5 :=
  ((algebraMap (ResidueField ZLoc5) QuadF5).comp (residue ZLoc5)).toAlgebra

/-- `ZLoc5 → ResidueField ZLoc5 → QuadF5` forms a scalar tower. -/
instance isScalarTower_zloc5_quadF5 : IsScalarTower ZLoc5 (ResidueField ZLoc5) QuadF5 :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- `QuadF5` is a separable algebraic extension of `ResidueField ZLoc5`. -/
instance isSeparable_residueZLoc5_quadF5 : Algebra.IsSeparable (ResidueField ZLoc5) QuadF5 :=
  Algebra.IsSeparable.of_equiv_equiv residueZLoc5Equiv.symm (RingEquiv.refl QuadF5)
    (RingHom.ext fun a ↦ by
      change algebraMap (ResidueField ZLoc5) QuadF5 (residueZLoc5Equiv.symm a) =
        algebraMap (ZMod 5) QuadF5 a
      rw [algebraMap_residueZLoc5_quadF5, residueZLoc5Equiv.apply_symm_apply])

private theorem eval₂_neg_root_X_sq_sub_two :
    (X ^ 2 - C (2 : ZMod 5) : (ZMod 5)[X]).eval₂ (Algebra.ofId (ZMod 5) QuadF5).toRingHom
      (-AdjoinRoot.root (X ^ 2 - C (2 : ZMod 5))) = 0 := by
  have h0 := AdjoinRoot.eval₂_root (X ^ 2 - C (2 : ZMod 5) : (ZMod 5)[X])
  change (X ^ 2 - C (2 : ZMod 5) : (ZMod 5)[X]).eval₂
    (Algebra.ofId (ZMod 5) QuadF5).toRingHom (AdjoinRoot.root _) = 0 at h0
  simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq] using h0

private noncomputable def quadConjHom : QuadF5 →ₐ[ZMod 5] QuadF5 :=
  AdjoinRoot.liftAlgHom (X ^ 2 - C (2 : ZMod 5)) (Algebra.ofId (ZMod 5) QuadF5)
    (-AdjoinRoot.root (X ^ 2 - C (2 : ZMod 5))) eval₂_neg_root_X_sq_sub_two

private theorem quadConjHom_root :
    quadConjHom (AdjoinRoot.root (X ^ 2 - C (2 : ZMod 5))) =
      -AdjoinRoot.root (X ^ 2 - C (2 : ZMod 5)) := AdjoinRoot.liftAlgHom_root _ _ _ _

private noncomputable def quadConj : QuadF5 ≃ₐ[ResidueField ZLoc5] QuadF5 :=
  let hinv : quadConjHom.comp quadConjHom = AlgHom.id (ZMod 5) QuadF5 :=
    AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, quadConjHom_root, map_neg, quadConjHom_root, neg_neg, AlgHom.id_apply])
  let e5 : QuadF5 ≃ₐ[ZMod 5] QuadF5 := AlgEquiv.ofAlgHom quadConjHom quadConjHom hinv hinv
  { e5 with
    commutes' := fun k ↦ by
      rw [algebraMap_residueZLoc5_quadF5]; exact e5.commutes (residueZLoc5Equiv k) }

private theorem quadConj_ne_refl : quadConj ≠ AlgEquiv.refl := by
  intro h
  let r : QuadF5 := AdjoinRoot.root (X ^ 2 - C (2 : ZMod 5))
  have h1 : quadConjHom r = r := DFunLike.congr_fun h r
  rw [quadConjHom_root] at h1
  have h2 : (2 : QuadF5) * r = 0 := by rw [two_mul]; nth_rw 1 [← h1]; exact neg_add_cancel r
  have h2ne : (2 : QuadF5) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod 5) QuadF5) 2]
    exact (map_ne_zero_iff (algebraMap (ZMod 5) QuadF5) (RingHom.injective _)).mpr (by decide)
  have h0 := AdjoinRoot.eval₂_root (X ^ 2 - C (2 : ZMod 5) : (ZMod 5)[X])
  change (X ^ 2 - C (2 : ZMod 5) : (ZMod 5)[X]).eval₂ (algebraMap (ZMod 5) QuadF5) r = 0 at h0
  rw [(mul_eq_zero.mp h2).resolve_left h2ne, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
    zero_pow (by decide : 2 ≠ 0), zero_sub, neg_eq_zero, map_ofNat] at h0
  exact h2ne h0

private theorem not_isField_zloc5 : ¬ IsField ZLoc5 := by
  intro hf
  obtain ⟨u, hu⟩ := hf.mul_inv_cancel (a := algebraMap ℤ ZLoc5 5) fun h0 ↦
    (by decide : (5 : ℤ) ≠ 0) ((map_eq_zero_iff _ (IsLocalization.injective ZLoc5
      (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(5 : ℤ)})))).mp h0)
  exact notMem_maximalIdeal.mpr (.of_mul_eq_one u hu)
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff ZLoc5 (Ideal.span {(5 : ℤ)}) 5).mpr
      (Ideal.mem_span_singleton_self 5))

/-- **Non-vacuity and non-rigidity witness**: `ZLoc5 = ℤ_{(5)}` is a local ring that is not a field,
its pointed étale colimit `algebra ZLoc5 QuadF5` over the quadratic separable residue extension
`QuadF5 = 𝔽₅[X] ⧸ (X ^ 2 - 2)` is nontrivial, and `algebra ZLoc5 QuadF5` admits a non-identity
`ZLoc5`-algebra automorphism. -/
theorem exists_aut_ne_refl_zloc5_quadF5 :
    ¬ IsField ZLoc5 ∧ Nontrivial (algebra ZLoc5 QuadF5) ∧
      ∃ σ : algebra ZLoc5 QuadF5 ≃ₐ[ZLoc5] algebra ZLoc5 QuadF5, σ ≠ AlgEquiv.refl :=
  ⟨not_isField_zloc5, inferInstance, (autMulEquiv ZLoc5 QuadF5).symm quadConj, fun h ↦
    quadConj_ne_refl <| (autMulEquiv ZLoc5 QuadF5).symm.injective <|
      h.trans (map_one (autMulEquiv ZLoc5 QuadF5).symm).symm⟩
end NonRigidityWitness

end PaperLib.StrictHenselization
