module

public import TauCeti.RingTheory.Henselization.Local
public import TauCeti.RingTheory.Henselization.Map

import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.RingTheory.Henselian.Etale

/-!
# Stalk Henselizations along Étale Morphisms and Pair Henselizations

This module establishes stalk-henselization equivalences along residue-isomorphic étale morphisms
and closed-fibre primes of pair henselizations, together with a residue-field sharpness witness:

1. **Étale stalk comparison** (`bijective_map_localRingHom_of_etale`, `etaleStalkRingEquiv`,
   `etaleStalkAlgEquiv`): an étale `R`-algebra `S` at a prime `q` with bijective residue-field map
   `κ(q.under R) → κ(q)` induces a canonical isomorphism of stalk henselizations.
2. **Pair-henselization stalk comparison** (`le_under_of_extended_le`,
   `bijective_residueField_map_of_extended_le`, `bijective_map_localRingHom_of_extended_le`,
   `pairStalkRingEquiv`, `pairStalkAlgEquiv`, Stacks Tag 0DEK): for any prime `q` of `algebra I`
   containing `extended I`, the residue-field map `κ(q.under R) → κ(q)` and the induced map on
   stalk henselizations are bijective.
3. **Sharpness witness** (`fact_irreducible_X_sq_add_one_rat`,
   `etale_adjoinRoot_X_sq_add_one_rat`, `isEmpty_stalkEquiv_adjoinRoot_X_sq_add_one_rat`):
   a counterexample on `ℚ → AdjoinRoot (X ^ 2 + 1 : ℚ[X])` showing that residue-field bijectivity
   cannot be omitted.

## Main declarations

* `Henselization.bijective_map_localRingHom_of_etale`,
  `Henselization.etaleStalkRingEquiv`, `Henselization.etaleStalkAlgEquiv`,
  `Henselization.map_maximalIdeal_etaleStalkRingEquiv`
* `Henselization.le_under_of_extended_le`,
  `Henselization.bijective_residueField_map_of_extended_le`,
  `Henselization.bijective_map_localRingHom_of_extended_le`,
  `Henselization.pairStalkRingEquiv`, `Henselization.pairStalkAlgEquiv`,
  `Henselization.map_maximalIdeal_pairStalkRingEquiv`
* `Henselization.pairStalkRingEquiv_span_X_rat_witness`,
  `Henselization.fact_irreducible_X_sq_add_one_rat`,
  `Henselization.etale_adjoinRoot_X_sq_add_one_rat`,
  `Henselization.isEmpty_stalkEquiv_adjoinRoot_X_sq_add_one_rat`
-/

public section

open CategoryTheory IsLocalRing Polynomial TauCeti.Henselization

universe u

namespace Henselization

/-! ### 1. Stalk henselizations along étale morphisms and pair henselizations -/

section StalkComparisonHelper

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (q : Ideal A) [q.IsPrime]

private noncomputable def residueComparisonToBaseStalk
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl))) :
    A →+* ResidueField (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) :=
  let e₁ := RingEquiv.ofBijective
    (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)) hq
  let e₂ := RingEquiv.ofBijective
    (ResidueField.map (algebraMap (Localization.AtPrime (q.under R))
      (algebra (maximalIdeal (Localization.AtPrime (q.under R))))))
    (residueField_map_bijective (Localization.AtPrime (q.under R)))
  (e₁.symm.trans e₂).toRingHom.comp
    ((residue (Localization.AtPrime q)).comp (algebraMap A (Localization.AtPrime q)))

private theorem residueComparisonToBaseStalk_algebraMap
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl))) (r : R) :
    residueComparisonToBaseStalk q hq (algebraMap R A r) =
      residue (algebra (maximalIdeal (Localization.AtPrime (q.under R))))
        (algebraMap (Localization.AtPrime (q.under R))
          (algebra (maximalIdeal (Localization.AtPrime (q.under R))))
          (algebraMap R (Localization.AtPrime (q.under R)) r)) := by
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Aq := Localization.AtPrime q
  let Hp := TauCeti.Henselization.algebra (maximalIdeal Rp)
  let f_loc := Localization.localRingHom p q (algebraMap R A) rfl
  let e₁ := RingEquiv.ofBijective (ResidueField.map f_loc) hq
  let e₂ := RingEquiv.ofBijective (ResidueField.map (algebraMap Rp Hp))
    (residueField_map_bijective Rp)
  have h1 : f_loc (algebraMap R Rp r) = algebraMap A Aq (algebraMap R A r) :=
    Localization.localRingHom_to_map p q (algebraMap R A) rfl r
  have h2 : e₁ (residue Rp (algebraMap R Rp r)) = residue Aq (algebraMap A Aq (algebraMap R A r)) :=
    by rw [RingEquiv.ofBijective_apply, ResidueField.map_residue, h1]
  change e₂ (e₁.symm (residue Aq (algebraMap A Aq (algebraMap R A r)))) = _
  rw [e₁.symm_apply_eq.mpr h2.symm, RingEquiv.ofBijective_apply, ResidueField.map_residue]

private theorem isUnit_section_of_residue_eq
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)))
    {σ : A →+* algebra (maximalIdeal (Localization.AtPrime (q.under R)))}
    (hres : ∀ a : A, residue (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) (σ a) =
      residueComparisonToBaseStalk q hq a) (y : q.primeCompl) : IsUnit (σ y) := by
  rw [← residue_ne_zero_iff_isUnit, hres]
  let Rp := Localization.AtPrime (q.under R)
  let Aq := Localization.AtPrime q
  let e := (RingEquiv.ofBijective
    (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)) hq).symm.trans
    (RingEquiv.ofBijective (ResidueField.map (algebraMap Rp (algebra (maximalIdeal Rp))))
      (residueField_map_bijective Rp))
  exact (map_ne_zero_iff e e.injective).mpr
    ((residue_ne_zero_iff_isUnit _).mpr (IsLocalization.map_units Aq y))

private theorem map_maximalIdeal_lift_le_of_residue_eq
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)))
    {σ : A →+* algebra (maximalIdeal (Localization.AtPrime (q.under R)))}
    (hres : ∀ a : A, residue (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) (σ a) =
      residueComparisonToBaseStalk q hq a) :
    (maximalIdeal (Localization.AtPrime q)).map
        (IsLocalization.lift (M := q.primeCompl) (g := σ)
          (isUnit_section_of_residue_eq q hq hres)) ≤
      maximalIdeal (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) := by
  let Rp := Localization.AtPrime (q.under R)
  let Aq := Localization.AtPrime q
  have hmax : maximalIdeal Aq = q.map (algebraMap A Aq) :=
    Localization.AtPrime.map_eq_maximalIdeal.symm
  have hcomp : (IsLocalization.lift (M := q.primeCompl) (g := σ)
      (isUnit_section_of_residue_eq q hq hres)).comp (algebraMap A Aq) = σ :=
    RingHom.ext fun a ↦ IsLocalization.lift_eq (isUnit_section_of_residue_eq q hq hres) a
  rw [hmax, Ideal.map_map, hcomp, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, ← residue_eq_zero_iff, hres]
  have ha_res : residue Aq (algebraMap A Aq a) = 0 :=
    (residue_eq_zero_iff _).mpr ((IsLocalization.AtPrime.to_map_mem_maximal_iff Aq q a).mpr ha)
  let e : ResidueField Aq ≃+* ResidueField (algebra (maximalIdeal Rp)) :=
    (RingEquiv.ofBijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl))
      hq).symm.trans (RingEquiv.ofBijective
      (ResidueField.map (algebraMap Rp (algebra (maximalIdeal Rp))))
      (residueField_map_bijective Rp))
  change e (residue Aq (algebraMap A Aq a)) = 0
  rw [ha_res, map_zero]

private noncomputable def stalkBackwardOfSection
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)))
    (σ : A →+* algebra (maximalIdeal (Localization.AtPrime (q.under R))))
    (hres : ∀ a : A, residue (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) (σ a) =
      residueComparisonToBaseStalk q hq a) :
    algebra (maximalIdeal (Localization.AtPrime q)) →+*
      algebra (maximalIdeal (Localization.AtPrime (q.under R))) :=
  let : Algebra (Localization.AtPrime q)
      (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) :=
    (IsLocalization.lift (M := q.primeCompl) (g := σ)
      (isUnit_section_of_residue_eq q hq hres)).toAlgebra
  (lift (I := maximalIdeal (Localization.AtPrime q))
    (J := extended (maximalIdeal (Localization.AtPrime (q.under R)))) (by
      rw [RingHom.algebraMap_toAlgebra, ← maximalIdeal_eq_extended]
      exact map_maximalIdeal_lift_le_of_residue_eq q hq hres)).toRingHom

private theorem stalkBackwardOfSection_algebraMap
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)))
    (σ : A →+* algebra (maximalIdeal (Localization.AtPrime (q.under R))))
    (hres : ∀ a : A, residue (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) (σ a) =
      residueComparisonToBaseStalk q hq a) (x : Localization.AtPrime q) :
    stalkBackwardOfSection q hq σ hres (algebraMap (Localization.AtPrime q) _ x) =
      IsLocalization.lift (M := q.primeCompl) (g := σ)
        (isUnit_section_of_residue_eq q hq hres) x := by
  let : Algebra (Localization.AtPrime q)
      (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) :=
    (IsLocalization.lift (M := q.primeCompl) (g := σ)
      (isUnit_section_of_residue_eq q hq hres)).toAlgebra
  exact AlgHom.commutes _ x

private theorem stalkBackwardOfSection_comp_forward
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)))
    (σ : A →+* algebra (maximalIdeal (Localization.AtPrime (q.under R))))
    (hcomm : ∀ r : R, σ (algebraMap R A r) =
      algebraMap (Localization.AtPrime (q.under R)) _
        (algebraMap R (Localization.AtPrime (q.under R)) r))
    (hres : ∀ a : A, residue (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) (σ a) =
      residueComparisonToBaseStalk q hq a) :
    (stalkBackwardOfSection q hq σ hres).comp
      (map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)
        (map_maximalIdeal_le _)) =
      RingHom.id (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) := by
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Hp := TauCeti.Henselization.algebra (maximalIdeal Rp)
  let f_loc := Localization.localRingHom p q (algebraMap R A) rfl
  have hRp : (IsLocalization.lift (M := q.primeCompl) (g := σ)
      (isUnit_section_of_residue_eq q hq hres)).comp f_loc = algebraMap Rp Hp := by
    refine IsLocalization.ringHom_ext p.primeCompl (RingHom.ext fun r ↦ ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      Localization.localRingHom_to_map p q (algebraMap R A) rfl r,
      IsLocalization.lift_eq, hcomm r]
  have he : ((stalkBackwardOfSection q hq σ hres).comp (map f_loc (map_maximalIdeal_le _))).comp
      (algebraMap Rp Hp) = algebraMap Rp Hp := RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, map_algebraMap, stalkBackwardOfSection_algebraMap]
    exact DFunLike.congr_fun hRp x
  exact ringHom_ext_of_map_le_jacobson (he.trans (RingHom.id_comp _).symm)
    (by rw [he]; exact extended_le_jacobson _)

private theorem forward_comp_stalkBackwardOfSection_of_section_comp
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)))
    (σ : A →+* algebra (maximalIdeal (Localization.AtPrime (q.under R))))
    (hres : ∀ a : A, residue (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) (σ a) =
      residueComparisonToBaseStalk q hq a)
    (hA : (map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)
        (map_maximalIdeal_le _)).comp σ =
      (algebraMap (Localization.AtPrime q) (algebra (maximalIdeal (Localization.AtPrime q)))).comp
        (algebraMap A (Localization.AtPrime q))) :
    (map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)
      (map_maximalIdeal_le _)).comp (stalkBackwardOfSection q hq σ hres) =
      RingHom.id (algebra (maximalIdeal (Localization.AtPrime q))) := by
  let Aq := Localization.AtPrime q
  let Hq := TauCeti.Henselization.algebra (maximalIdeal Aq)
  let fwd := map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)
    (map_maximalIdeal_le _)
  have hAq : fwd.comp (IsLocalization.lift (M := q.primeCompl) (g := σ)
      (isUnit_section_of_residue_eq q hq hres)) = algebraMap Aq Hq := by
    apply IsLocalization.ringHom_ext q.primeCompl
    rw [RingHom.comp_assoc,
      show (IsLocalization.lift (M := q.primeCompl) (g := σ)
          (isUnit_section_of_residue_eq q hq hres)).comp (algebraMap A Aq) = σ
        from RingHom.ext fun a ↦ IsLocalization.lift_eq (isUnit_section_of_residue_eq q hq hres) a,
      hA]
  have he : (fwd.comp (stalkBackwardOfSection q hq σ hres)).comp (algebraMap Aq Hq) =
      algebraMap Aq Hq := RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, stalkBackwardOfSection_algebraMap]
    exact DFunLike.congr_fun hAq x
  exact ringHom_ext_of_map_le_jacobson (he.trans (RingHom.id_comp _).symm)
    (by rw [he]; exact extended_le_jacobson _)

private theorem residue_forward_comp_section_eq
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)))
    (σ : A →+* algebra (maximalIdeal (Localization.AtPrime (q.under R))))
    (hres : ∀ a : A, residue (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) (σ a) =
      residueComparisonToBaseStalk q hq a) (a : A) :
    residue (algebra (maximalIdeal (Localization.AtPrime q)))
        (map (Localization.localRingHom (q.under R) q (algebraMap R A) rfl)
          (map_maximalIdeal_le _) (σ a)) =
      residue (algebra (maximalIdeal (Localization.AtPrime q)))
        (algebraMap (Localization.AtPrime q) _ (algebraMap A (Localization.AtPrime q) a)) := by
  let Rp := Localization.AtPrime (q.under R)
  let Aq := Localization.AtPrime q
  let Hp := TauCeti.Henselization.algebra (maximalIdeal Rp)
  let Hq := TauCeti.Henselization.algebra (maximalIdeal Aq)
  let f_loc := Localization.localRingHom (q.under R) q (algebraMap R A) rfl
  let fwd := map f_loc (map_maximalIdeal_le _)
  have : IsLocalHom fwd := ((local_hom_tfae fwd).out 1 3).mpr <| by
    rw [maximalIdeal_eq_extended, maximalIdeal_eq_extended]; exact map_extended_le _ _
  change residue Hq (fwd (σ a)) = residue Hq (algebraMap Aq Hq (algebraMap A Aq a))
  rw [← ResidueField.map_residue fwd, hres a]
  let e₁ := RingEquiv.ofBijective (ResidueField.map f_loc) hq
  let e₂ := RingEquiv.ofBijective (ResidueField.map (algebraMap Rp Hp))
    (residueField_map_bijective Rp)
  change ResidueField.map fwd (e₂ (e₁.symm (residue Aq (algebraMap A Aq a)))) =
    ResidueField.map (algebraMap Aq Hq) (residue Aq (algebraMap A Aq a))
  set z := e₁.symm (residue Aq (algebraMap A Aq a))
  have hz : e₁ z = residue Aq (algebraMap A Aq a) := e₁.apply_symm_apply _
  rw [← hz]
  obtain ⟨w, hw⟩ := residue_surjective (R := Rp) z
  rw [← hw]
  change ResidueField.map fwd (ResidueField.map (algebraMap Rp Hp) (residue Rp w)) =
    ResidueField.map (algebraMap Aq Hq) (ResidueField.map f_loc (residue Rp w))
  rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue,
    ResidueField.map_residue, map_algebraMap]

private theorem map_maximalIdeal_of_ringEquiv {S₁ S₂ : Type u} [CommRing S₁] [IsLocalRing S₁]
    [CommRing S₂] [IsLocalRing S₂] (e : S₁ ≃+* S₂) :
    (maximalIdeal S₁).map (e : S₁ →+* S₂) = maximalIdeal S₂ := by
  ext y
  rw [Ideal.mem_map_iff_of_surjective (e : S₁ →+* S₂) e.surjective]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    exact fun hu ↦ hx (by simpa using hu.map e.symm.toRingHom)
  · rw [mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    exact fun hu ↦ hy (by simpa using hu.map e.toRingHom)

end StalkComparisonHelper

section EtaleStalk

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S]
  (q : Ideal S) [q.IsPrime]

private theorem exists_etaleStalkSection
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl))) :
    ∃ σ : S →+* algebra (maximalIdeal (Localization.AtPrime (q.under R))),
      (∀ r : R, σ (algebraMap R S r) =
        algebraMap (Localization.AtPrime (q.under R)) _
          (algebraMap R (Localization.AtPrime (q.under R)) r)) ∧
      ∀ s : S, residue (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) (σ s) =
        residueComparisonToBaseStalk q hq s := by
  let Rp := Localization.AtPrime (q.under R)
  let Hp := TauCeti.Henselization.algebra (maximalIdeal Rp)
  let : Algebra R Hp := ((algebraMap Rp Hp).comp (algebraMap R Rp)).toAlgebra
  have : IsScalarTower R Rp Hp := .of_algebraMap_eq' rfl
  let ψ : S →ₐ[R] ResidueField Hp :=
    { toRingHom := residueComparisonToBaseStalk q hq
      commutes' r := (residueComparisonToBaseStalk_algebraMap q hq r).trans <| by
        rw [IsScalarTower.algebraMap_apply R Rp (ResidueField Hp),
          IsScalarTower.algebraMap_apply Rp Hp (ResidueField Hp), ResidueField.algebraMap_eq] }
  obtain ⟨σ, hσ⟩ :=
    (TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := R) (S := Hp) (A := S)).2 ψ
  refine ⟨σ.toRingHom, fun r ↦ σ.commutes r, fun s ↦ ?_⟩
  have hs := DFunLike.congr_fun hσ s
  rwa [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ResidueField.algebraMap_eq] at hs

private noncomputable def etaleStalkBackward
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl))) :
    algebra (maximalIdeal (Localization.AtPrime q)) →+*
      algebra (maximalIdeal (Localization.AtPrime (q.under R))) :=
  stalkBackwardOfSection q hq (exists_etaleStalkSection q hq).choose
    (exists_etaleStalkSection q hq).choose_spec.2

private theorem etaleStalkBackward_comp_forward
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl))) :
    (etaleStalkBackward q hq).comp
      (map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)
        (map_maximalIdeal_le _)) =
      RingHom.id (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) :=
  stalkBackwardOfSection_comp_forward q hq (exists_etaleStalkSection q hq).choose
    (exists_etaleStalkSection q hq).choose_spec.1 (exists_etaleStalkSection q hq).choose_spec.2

private theorem forward_comp_etaleStalkBackward
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl))) :
    (map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)
      (map_maximalIdeal_le _)).comp (etaleStalkBackward q hq) =
      RingHom.id (algebra (maximalIdeal (Localization.AtPrime q))) := by
  let Sq := Localization.AtPrime q
  let Hq := TauCeti.Henselization.algebra (maximalIdeal Sq)
  let fwd := map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)
    (map_maximalIdeal_le _)
  let σ := (exists_etaleStalkSection q hq).choose
  have hcomm := (exists_etaleStalkSection q hq).choose_spec.1
  have hres := (exists_etaleStalkSection q hq).choose_spec.2
  let : Algebra R Hq :=
    (((algebraMap Sq Hq).comp (algebraMap S Sq)).comp (algebraMap R S)).toAlgebra
  apply forward_comp_stalkBackwardOfSection_of_section_comp q hq σ hres
  let g₁ : S →ₐ[R] Hq :=
    { toRingHom := fwd.comp σ
      commutes' r := by
        change fwd (σ (algebraMap R S r)) = _
        rw [hcomm r, map_algebraMap,
          Localization.localRingHom_to_map (q.under R) q (algebraMap R S) rfl r]; rfl }
  let g₂ : S →ₐ[R] Hq :=
    { toRingHom := (algebraMap Sq Hq).comp (algebraMap S Sq), commutes' _ := rfl }
  have hg : g₁ = g₂ := TauCeti.Algebra.FormallyUnramified.ext_of_quotient_eq R S (maximalIdeal Hq)
    (maximalIdeal_le_jacobson ⊥) (AlgHom.ext fun s ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← residue_def]
      exact residue_forward_comp_section_eq q hq σ hres s)
  exact congrArg AlgHom.toRingHom hg

/-- **Stalk henselizations along étale morphisms**: if `S` is an étale `R`-algebra and `q` is a
prime ideal of `S` whose residue-field map `κ(q.under R) → κ(q)` is bijective, then the induced map
on stalk henselizations is bijective. -/
theorem bijective_map_localRingHom_of_etale
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl))) :
    Function.Bijective
      (map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)
        (map_maximalIdeal_le _)) :=
  ⟨fun _ _ h ↦ by
    simpa only [← RingHom.comp_apply, etaleStalkBackward_comp_forward q hq, RingHom.id_apply] using
      congrArg (etaleStalkBackward q hq) h,
   fun z ↦ ⟨etaleStalkBackward q hq z, DFunLike.congr_fun (forward_comp_etaleStalkBackward q hq) z⟩⟩

/-- **Stalk henselization ring isomorphism along an étale morphism**: when `S` is étale over `R`
and `κ(q.under R) → κ(q)` is bijective, the stalk henselizations at `q.under R` and `q` are
canonically ring-isomorphic. -/
noncomputable def etaleStalkRingEquiv
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl))) :
    algebra (maximalIdeal (Localization.AtPrime (q.under R))) ≃+*
      algebra (maximalIdeal (Localization.AtPrime q)) :=
  RingEquiv.ofRingHom
    (map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl) (map_maximalIdeal_le _))
    (etaleStalkBackward q hq) (forward_comp_etaleStalkBackward q hq)
    (etaleStalkBackward_comp_forward q hq)

/-- The underlying ring homomorphism of `etaleStalkRingEquiv q hq` is the functorial map induced
by `Localization.localRingHom (q.under R) q (algebraMap R S) rfl`. -/
theorem etaleStalkRingEquiv_def
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl))) :
    (etaleStalkRingEquiv q hq :
      algebra (maximalIdeal (Localization.AtPrime (q.under R))) →+*
        algebra (maximalIdeal (Localization.AtPrime q))) =
      map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)
        (map_maximalIdeal_le _) := by rfl

/-- On elements, `etaleStalkRingEquiv q hq` acts as the functorial map induced by the canonical
local ring homomorphism `R_{q ∩ R} → S_q`. -/
@[simp, grind =]
theorem etaleStalkRingEquiv_apply
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)))
    (x : algebra (maximalIdeal (Localization.AtPrime (q.under R)))) :
    etaleStalkRingEquiv q hq x =
      map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)
        (map_maximalIdeal_le _) x := by rfl

/-- Left-inverse cancellation of `(etaleStalkRingEquiv q hq).symm` with the functorial map induced
by `Localization.localRingHom (q.under R) q (algebraMap R S) rfl`. -/
@[simp, grind =]
theorem etaleStalkRingEquiv_symm_apply
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)))
    (x : algebra (maximalIdeal (Localization.AtPrime (q.under R)))) :
    (etaleStalkRingEquiv q hq).symm
        (map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)
          (map_maximalIdeal_le _) x) = x :=
  (etaleStalkRingEquiv q hq).symm_apply_apply x

/-- On elements of `Localization.AtPrime (q.under R)` mapped into the target stalk henselization,
`(etaleStalkRingEquiv q hq).symm` recovers the base stalk structure map. -/
@[simp, grind =]
theorem etaleStalkRingEquiv_symm_algebraMap_localRingHom
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)))
    (x : Localization.AtPrime (q.under R)) :
    (etaleStalkRingEquiv q hq).symm
        (algebraMap (Localization.AtPrime q) (algebra (maximalIdeal (Localization.AtPrime q)))
          (Localization.localRingHom (q.under R) q (algebraMap R S) rfl x)) =
      algebraMap (Localization.AtPrime (q.under R))
        (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) x := by
  rw [← map_algebraMap (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)
    (map_maximalIdeal_le _) x, etaleStalkRingEquiv_symm_apply]

/-- `etaleStalkRingEquiv` carries the maximal ideal of the base stalk henselization onto that of
the étale stalk henselization. -/
@[simp, grind =]
theorem map_maximalIdeal_etaleStalkRingEquiv
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl))) :
    (maximalIdeal (algebra (maximalIdeal (Localization.AtPrime (q.under R))))).map
        (etaleStalkRingEquiv q hq :
          algebra (maximalIdeal (Localization.AtPrime (q.under R))) →+*
            algebra (maximalIdeal (Localization.AtPrime q))) =
      maximalIdeal (algebra (maximalIdeal (Localization.AtPrime q))) :=
  map_maximalIdeal_of_ringEquiv (etaleStalkRingEquiv q hq)

/-- `Localization.AtPrime (q.under R)`-algebra form of `etaleStalkRingEquiv` when the target stalk
henselization is equipped with a compatible scalar tower through `Localization.AtPrime q`. -/
noncomputable def etaleStalkAlgEquiv
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)))
    [Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [Algebra (Localization.AtPrime (q.under R))
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    [IsScalarTower (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
      (algebra (maximalIdeal (Localization.AtPrime q)))] :
    algebra (maximalIdeal (Localization.AtPrime (q.under R))) ≃ₐ[Localization.AtPrime (q.under R)]
      algebra (maximalIdeal (Localization.AtPrime q)) :=
  AlgEquiv.ofRingEquiv (f := etaleStalkRingEquiv q hq) fun x ↦ by
    rw [etaleStalkRingEquiv_apply, map_algebraMap,
      IsScalarTower.algebraMap_apply (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
        (algebra (maximalIdeal (Localization.AtPrime q))),
      Localization.AtPrime.algebraMap_eq (q.under R) q]

/-- The underlying ring equivalence of `etaleStalkAlgEquiv q hq` is
`etaleStalkRingEquiv q hq`. -/
theorem etaleStalkAlgEquiv_def
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)))
    [Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [Algebra (Localization.AtPrime (q.under R))
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    [IsScalarTower (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
      (algebra (maximalIdeal (Localization.AtPrime q)))] :
    (etaleStalkAlgEquiv q hq).toRingEquiv = etaleStalkRingEquiv q hq := by rfl

/-- On elements, `etaleStalkAlgEquiv q hq` agrees with `etaleStalkRingEquiv q hq`. -/
@[simp, grind =]
theorem etaleStalkAlgEquiv_apply
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)))
    [Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [Algebra (Localization.AtPrime (q.under R))
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    [IsScalarTower (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    (x : algebra (maximalIdeal (Localization.AtPrime (q.under R)))) :
    etaleStalkAlgEquiv q hq x = etaleStalkRingEquiv q hq x := by rfl

/-- On elements, `(etaleStalkAlgEquiv q hq).symm` agrees with
`(etaleStalkRingEquiv q hq).symm`. -/
@[simp, grind =]
theorem etaleStalkAlgEquiv_symm_apply
    (hq : Function.Bijective
      (ResidueField.map (Localization.localRingHom (q.under R) q (algebraMap R S) rfl)))
    [Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [Algebra (Localization.AtPrime (q.under R))
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    [IsScalarTower (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    (y : algebra (maximalIdeal (Localization.AtPrime q))) :
    (etaleStalkAlgEquiv q hq).symm y = (etaleStalkRingEquiv q hq).symm y := by rfl

end EtaleStalk

section PairStalk

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- Every ideal of `algebra I` containing `extended I` contracts to an ideal of `R` containing
`I`. -/
theorem le_under_of_extended_le {q : Ideal (algebra I)} (hq : extended I ≤ q) :
    I ≤ q.under R :=
  Ideal.map_le_iff_le_comap.mp hq

variable (q : Ideal (algebra I)) [q.IsPrime]

/-- For any prime ideal `q` of `algebra I` containing `extended I`, the canonical residue-field map
`κ(q.under R) → κ(q)` is bijective. -/
theorem bijective_residueField_map_of_extended_le (hq : extended I ≤ q) :
    Function.Bijective
      (ResidueField.map
        (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl)) := by
  let p := q.under R
  have hquot_bij : Function.Bijective
      (Ideal.quotientMap q (algebraMap R (algebra I)) le_rfl : R ⧸ p →+* algebra I ⧸ q) := by
    refine ⟨Ideal.quotientMap_injective, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_map_of_reducedMap_surjective I
      (quotient_bijective I).2 x
    exact ⟨Ideal.Quotient.mk p r,
      by rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]; exact hq hr⟩
  refine ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := residue_surjective y
  obtain ⟨a, ⟨b, hb⟩, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
  obtain ⟨u, hu⟩ := hquot_bij.2 (Ideal.Quotient.mk q a)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨v, hv⟩ := hquot_bij.2 (Ideal.Quotient.mk q b)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective v
  have hs : s ∈ p.primeCompl := fun hsp ↦ hb <| by
    have h0 : Ideal.Quotient.mk q (algebraMap R (algebra I) s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hsp
    rw [Ideal.quotientMap_mk, h0] at hv
    exact Ideal.Quotient.eq_zero_iff_mem.mp hv.symm
  refine ⟨residue (Localization.AtPrime p)
    (IsLocalization.mk' (Localization.AtPrime p) r ⟨s, hs⟩), ?_⟩
  rw [ResidueField.map_residue, Localization.localRingHom_mk']
  let Aq := Localization.AtPrime q
  apply ((IsLocalization.map_units Aq ⟨b, hb⟩).map (residue Aq)).mul_left_inj.mp
  have hrb_eq : residue Aq (algebraMap (algebra I) Aq b) =
      residue Aq (algebraMap (algebra I) Aq (algebraMap R (algebra I) s)) := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub, residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff Aq q, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    simpa only [Ideal.quotientMap_mk] using hv
  have hra_eq : residue Aq (algebraMap (algebra I) Aq (algebraMap R (algebra I) r)) =
      residue Aq (algebraMap (algebra I) Aq a) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff Aq q, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    simpa only [Ideal.quotientMap_mk] using hu
  have hs' : algebraMap R (algebra I) s ∈ q.primeCompl := hs
  calc
    residue Aq (IsLocalization.mk' Aq (algebraMap R (algebra I) r)
          ⟨algebraMap R (algebra I) s, hs'⟩) * residue Aq (algebraMap (algebra I) Aq b)
      = residue Aq (IsLocalization.mk' Aq (algebraMap R (algebra I) r)
          ⟨algebraMap R (algebra I) s, hs'⟩ *
          algebraMap (algebra I) Aq (algebraMap R (algebra I) s)) := by rw [hrb_eq, ← map_mul]
    _ = residue Aq (algebraMap (algebra I) Aq (algebraMap R (algebra I) r)) := by
        rw [IsLocalization.mk'_spec]
    _ = residue Aq (IsLocalization.mk' Aq a ⟨b, hb⟩ * algebraMap (algebra I) Aq b) := by
        rw [hra_eq, IsLocalization.mk'_spec]
    _ = residue Aq (IsLocalization.mk' Aq a ⟨b, hb⟩) * residue Aq (algebraMap (algebra I) Aq b) :=
        by rw [map_mul]

private theorem exists_pairStalkSection (hq : extended I ≤ q) :
    ∃ σ : algebra I →+* algebra (maximalIdeal (Localization.AtPrime (q.under R))),
      (∀ r : R, σ (algebraMap R (algebra I) r) =
        algebraMap (Localization.AtPrime (q.under R)) _
          (algebraMap R (Localization.AtPrime (q.under R)) r)) ∧
      ∀ x : algebra I, residue (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) (σ x) =
        residueComparisonToBaseStalk q (bijective_residueField_map_of_extended_le I q hq) x := by
  let Rp := Localization.AtPrime (q.under R)
  let Hp := TauCeti.Henselization.algebra (maximalIdeal Rp)
  let : Algebra R Hp := ((algebraMap Rp Hp).comp (algebraMap R Rp)).toAlgebra
  have : IsScalarTower R Rp Hp := .of_algebraMap_eq' rfl
  have hbij := bijective_residueField_map_of_extended_le I q hq
  let ψ : algebra I →ₐ[R] ResidueField Hp :=
    { toRingHom := residueComparisonToBaseStalk q hbij
      commutes' r := (residueComparisonToBaseStalk_algebraMap q hbij r).trans <| by
        rw [IsScalarTower.algebraMap_apply R Rp (ResidueField Hp),
          IsScalarTower.algebraMap_apply Rp Hp (ResidueField Hp), ResidueField.algebraMap_eq] }
  have hstage : ∀ B : Neighbourhood.{u, u} I,
      ∃ φ : B.obj →ₐ[R] Hp,
        (IsScalarTower.toAlgHom R Hp (ResidueField Hp)).comp φ = ψ.comp (stage I B) := fun B ↦ by
    have : Algebra.Etale R B.obj := ((isNeighbourhood_iff I B.obj).mp B.property).1
    exact (TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := R) (S := Hp) (A := B.obj)).2
      (ψ.comp (stage I B))
  let stageMap : ∀ B : Neighbourhood.{u, u} I, B.obj →ₐ[R] Hp := fun B ↦ (hstage B).choose
  have hcompat : ∀ {B C : Neighbourhood.{u, u} I} (f : B ⟶ C),
      (stageMap C).comp f.hom.hom = stageMap B := fun {B C} f ↦ by
    have : Algebra.Etale R B.obj := ((isNeighbourhood_iff I B.obj).mp B.property).1
    apply (TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := R) (S := Hp) (A := B.obj)).1
    rw [← AlgHom.comp_assoc, (hstage C).choose_spec, (hstage B).choose_spec,
      AlgHom.comp_assoc, stage_naturality]
  let σ_alg : algebra I →ₐ[R] Hp := descOfCompatible I stageMap hcompat
  refine ⟨σ_alg.toRingHom, fun r ↦ σ_alg.commutes r, fun x ↦ ?_⟩
  obtain ⟨B, b, rfl⟩ := exists_stage_eq I x
  have hb := DFunLike.congr_fun (hstage B).choose_spec b
  rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ResidueField.algebraMap_eq,
    AlgHom.comp_apply] at hb
  exact (congrArg (residue Hp) (descOfCompatible_stage_apply I stageMap hcompat B b)).trans hb

private noncomputable def pairStalkBackward (hq : extended I ≤ q) :
    algebra (maximalIdeal (Localization.AtPrime q)) →+*
      algebra (maximalIdeal (Localization.AtPrime (q.under R))) :=
  stalkBackwardOfSection q (bijective_residueField_map_of_extended_le I q hq)
    (exists_pairStalkSection I q hq).choose (exists_pairStalkSection I q hq).choose_spec.2

private theorem pairStalkBackward_comp_forward (hq : extended I ≤ q) :
    (pairStalkBackward I q hq).comp
      (map (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl)
        (map_maximalIdeal_le _)) =
      RingHom.id (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) :=
  stalkBackwardOfSection_comp_forward q (bijective_residueField_map_of_extended_le I q hq)
    (exists_pairStalkSection I q hq).choose (exists_pairStalkSection I q hq).choose_spec.1
    (exists_pairStalkSection I q hq).choose_spec.2

private theorem forward_comp_pairStalkBackward (hq : extended I ≤ q) :
    (map (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl)
      (map_maximalIdeal_le _)).comp (pairStalkBackward I q hq) =
      RingHom.id (algebra (maximalIdeal (Localization.AtPrime q))) := by
  let Aq := Localization.AtPrime q
  let Hq := TauCeti.Henselization.algebra (maximalIdeal Aq)
  let fwd := map (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl)
    (map_maximalIdeal_le _)
  have hbij := bijective_residueField_map_of_extended_le I q hq
  let σ := (exists_pairStalkSection I q hq).choose
  have hcomm := (exists_pairStalkSection I q hq).choose_spec.1
  have hres := (exists_pairStalkSection I q hq).choose_spec.2
  let : Algebra R Hq :=
    (((algebraMap Aq Hq).comp (algebraMap (algebra I) Aq)).comp
      (algebraMap R (algebra I))).toAlgebra
  apply forward_comp_stalkBackwardOfSection_of_section_comp q hbij σ hres
  let g₁ : algebra I →ₐ[R] Hq :=
    { toRingHom := fwd.comp σ
      commutes' r := by
        change fwd (σ (algebraMap R (algebra I) r)) = _
        rw [hcomm r, map_algebraMap,
          Localization.localRingHom_to_map (q.under R) q (algebraMap R (algebra I)) rfl r]; rfl }
  let g₂ : algebra I →ₐ[R] Hq :=
    { toRingHom := (algebraMap Aq Hq).comp (algebraMap (algebra I) Aq), commutes' _ := rfl }
  have hg : g₁ = g₂ := hom_ext fun B ↦ by
    have : Algebra.Etale R B.obj := ((isNeighbourhood_iff I B.obj).mp B.property).1
    exact TauCeti.Algebra.FormallyUnramified.ext_of_quotient_eq R B.obj (maximalIdeal Hq)
      (maximalIdeal_le_jacobson ⊥) (AlgHom.ext fun b ↦ by
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← residue_def]
        exact residue_forward_comp_section_eq q hbij σ hres (stage I B b))
  exact congrArg AlgHom.toRingHom hg

/-- **Pair-henselization stalk bijectivity** (Stacks Tag 0DEK): for any prime `q` of `algebra I`
containing `extended I`, the induced map from the stalk henselization of `R` at `q.under R` to that
of `algebra I` at `q` is bijective. -/
theorem bijective_map_localRingHom_of_extended_le (hq : extended I ≤ q) :
    Function.Bijective
      (map (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl)
        (map_maximalIdeal_le _)) :=
  ⟨fun _ _ h ↦ by
    simpa only [← RingHom.comp_apply, pairStalkBackward_comp_forward I q hq, RingHom.id_apply] using
      congrArg (pairStalkBackward I q hq) h,
   fun z ↦ ⟨pairStalkBackward I q hq z,
     DFunLike.congr_fun (forward_comp_pairStalkBackward I q hq) z⟩⟩

/-- **Pair-henselization stalk ring isomorphism** (Stacks Tag 0DEK): for any prime `q` of
`algebra I` containing `extended I`, the stalk henselization at `q` is canonically ring-isomorphic
to the stalk henselization of `R` at `q.under R`. -/
noncomputable def pairStalkRingEquiv (hq : extended I ≤ q) :
    algebra (maximalIdeal (Localization.AtPrime (q.under R))) ≃+*
      algebra (maximalIdeal (Localization.AtPrime q)) :=
  RingEquiv.ofRingHom
    (map (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl)
      (map_maximalIdeal_le _))
    (pairStalkBackward I q hq) (forward_comp_pairStalkBackward I q hq)
    (pairStalkBackward_comp_forward I q hq)

/-- The underlying ring homomorphism of `pairStalkRingEquiv I q hq` is the functorial map induced
by `Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl`. -/
theorem pairStalkRingEquiv_def (hq : extended I ≤ q) :
    (pairStalkRingEquiv I q hq :
      algebra (maximalIdeal (Localization.AtPrime (q.under R))) →+*
        algebra (maximalIdeal (Localization.AtPrime q))) =
      map (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl)
        (map_maximalIdeal_le _) := by rfl

/-- On elements, `pairStalkRingEquiv I q hq` acts as the functorial map induced by the canonical
local ring homomorphism `R_{q ∩ R} → (algebra I)_q`. -/
@[simp, grind =]
theorem pairStalkRingEquiv_apply (hq : extended I ≤ q)
    (x : algebra (maximalIdeal (Localization.AtPrime (q.under R)))) :
    pairStalkRingEquiv I q hq x =
      map (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl)
        (map_maximalIdeal_le _) x := by rfl

/-- Left-inverse cancellation of `(pairStalkRingEquiv I q hq).symm` with the functorial map
induced by `Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl`. -/
@[simp, grind =]
theorem pairStalkRingEquiv_symm_apply (hq : extended I ≤ q)
    (x : algebra (maximalIdeal (Localization.AtPrime (q.under R)))) :
    (pairStalkRingEquiv I q hq).symm
        (map (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl)
          (map_maximalIdeal_le _) x) = x :=
  (pairStalkRingEquiv I q hq).symm_apply_apply x

/-- On elements of `Localization.AtPrime (q.under R)` mapped into the target stalk henselization,
`(pairStalkRingEquiv I q hq).symm` recovers the base stalk structure map. -/
@[simp, grind =]
theorem pairStalkRingEquiv_symm_algebraMap_localRingHom (hq : extended I ≤ q)
    (x : Localization.AtPrime (q.under R)) :
    (pairStalkRingEquiv I q hq).symm
        (algebraMap (Localization.AtPrime q) (algebra (maximalIdeal (Localization.AtPrime q)))
          (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl x)) =
      algebraMap (Localization.AtPrime (q.under R))
        (algebra (maximalIdeal (Localization.AtPrime (q.under R)))) x := by
  rw [← map_algebraMap (Localization.localRingHom (q.under R) q (algebraMap R (algebra I)) rfl)
    (map_maximalIdeal_le _) x, pairStalkRingEquiv_symm_apply]

/-- `pairStalkRingEquiv` carries the maximal ideal of the base stalk henselization onto that of
the pair stalk henselization. -/
@[simp, grind =]
theorem map_maximalIdeal_pairStalkRingEquiv (hq : extended I ≤ q) :
    (maximalIdeal (algebra (maximalIdeal (Localization.AtPrime (q.under R))))).map
        (pairStalkRingEquiv I q hq :
          algebra (maximalIdeal (Localization.AtPrime (q.under R))) →+*
            algebra (maximalIdeal (Localization.AtPrime q))) =
      maximalIdeal (algebra (maximalIdeal (Localization.AtPrime q))) :=
  map_maximalIdeal_of_ringEquiv (pairStalkRingEquiv I q hq)

/-- `Localization.AtPrime (q.under R)`-algebra form of `pairStalkRingEquiv` when the target stalk
henselization is equipped with a compatible scalar tower through `Localization.AtPrime q`. -/
noncomputable def pairStalkAlgEquiv (hq : extended I ≤ q)
    [Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [Algebra (Localization.AtPrime (q.under R))
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    [IsScalarTower (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
      (algebra (maximalIdeal (Localization.AtPrime q)))] :
    algebra (maximalIdeal (Localization.AtPrime (q.under R))) ≃ₐ[Localization.AtPrime (q.under R)]
      algebra (maximalIdeal (Localization.AtPrime q)) :=
  AlgEquiv.ofRingEquiv (f := pairStalkRingEquiv I q hq) fun x ↦ by
    rw [pairStalkRingEquiv_apply, map_algebraMap,
      IsScalarTower.algebraMap_apply (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
        (algebra (maximalIdeal (Localization.AtPrime q))),
      Localization.AtPrime.algebraMap_eq (q.under R) q]

/-- The underlying ring equivalence of `pairStalkAlgEquiv I q hq` is
`pairStalkRingEquiv I q hq`. -/
theorem pairStalkAlgEquiv_def (hq : extended I ≤ q)
    [Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [Algebra (Localization.AtPrime (q.under R))
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    [IsScalarTower (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
      (algebra (maximalIdeal (Localization.AtPrime q)))] :
    (pairStalkAlgEquiv I q hq).toRingEquiv = pairStalkRingEquiv I q hq := by rfl

/-- On elements, `pairStalkAlgEquiv I q hq` agrees with `pairStalkRingEquiv I q hq`. -/
@[simp, grind =]
theorem pairStalkAlgEquiv_apply (hq : extended I ≤ q)
    [Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [Algebra (Localization.AtPrime (q.under R))
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    [IsScalarTower (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    (x : algebra (maximalIdeal (Localization.AtPrime (q.under R)))) :
    pairStalkAlgEquiv I q hq x = pairStalkRingEquiv I q hq x := by rfl

/-- On elements, `(pairStalkAlgEquiv I q hq).symm` agrees with
`(pairStalkRingEquiv I q hq).symm`. -/
@[simp, grind =]
theorem pairStalkAlgEquiv_symm_apply (hq : extended I ≤ q)
    [Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [Algebra (Localization.AtPrime (q.under R))
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    [IsScalarTower (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
      (algebra (maximalIdeal (Localization.AtPrime q)))]
    (y : algebra (maximalIdeal (Localization.AtPrime q))) :
    (pairStalkAlgEquiv I q hq).symm y = (pairStalkRingEquiv I q hq).symm y := by rfl

end PairStalk

/-! ### 2. Positive and residue-field sharpness witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `pairStalkRingEquiv`: on `ℚ[X]` along `(X)`, there is a
closed-fibre prime `q` of `algebra (Ideal.span {X})` with `extended (Ideal.span {X}) ≤ q` and
`q.under ℚ[X] ≠ ⊥` such that both stalk henselizations are nontrivial and ring-isomorphic. -/
theorem pairStalkRingEquiv_span_X_rat_witness :
    ∃ (q : Ideal (algebra (Ideal.span {(X : ℚ[X])}))), ∃ (_ : q.IsPrime),
      extended (Ideal.span {(X : ℚ[X])}) ≤ q ∧ q.under ℚ[X] ≠ ⊥ ∧
        Nontrivial (algebra (maximalIdeal (Localization.AtPrime (q.under ℚ[X])))) ∧
        Nontrivial (algebra (maximalIdeal (Localization.AtPrime q))) ∧
        Nonempty (algebra (maximalIdeal (Localization.AtPrime (q.under ℚ[X]))) ≃+*
          algebra (maximalIdeal (Localization.AtPrime q))) := by
  let I : Ideal ℚ[X] := Ideal.span {(X : ℚ[X])}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X)
  let q : Ideal (algebra I) := maximalIdeal (algebra I)
  have hunder : q.under ℚ[X] = I := by
    change (maximalIdeal (algebra I)).comap (algebraMap ℚ[X] (algebra I)) = I
    rw [maximalIdeal_eq_extended I, comap_extended I]
  have hne : q.under ℚ[X] ≠ ⊥ := by
    rw [hunder]
    exact Ideal.span_singleton_eq_bot.not.mpr Polynomial.X_ne_zero
  exact ⟨q, inferInstance, (maximalIdeal_eq_extended I).ge, hne, inferInstance, inferInstance,
    ⟨pairStalkRingEquiv I q (maximalIdeal_eq_extended I).ge⟩⟩

/-- `AdjoinRoot (X ^ 2 + 1 : ℚ[X])` is a field, hence `⊥` is a prime ideal. -/
noncomputable scoped instance fact_irreducible_X_sq_add_one_rat :
    Fact (Irreducible (X ^ 2 + 1 : ℚ[X])) := ⟨Polynomial.irreducible_X_sq_add_one ℚ⟩

/-- `ℚ[X] ⧸ (X ^ 2 + 1)` is étale over `ℚ`. -/
theorem etale_adjoinRoot_X_sq_add_one_rat :
    Algebra.Etale ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) :=
  (monic_X_pow_add_C (1 : ℚ) (by norm_num)).etale_adjoinRoot_iff.mpr
    (Polynomial.irreducible_X_sq_add_one ℚ).separable

/-- **Sharpness of the residue-field bijection hypothesis**: although
`AdjoinRoot (X ^ 2 + 1 : ℚ[X])` is étale over `ℚ`, the stalk henselizations at the generic points
`⊥` are not isomorphic as rings because the right-hand stalk contains a root of `X ^ 2 + 1 = 0`
whereas `ℚ` does not. -/
theorem isEmpty_stalkEquiv_adjoinRoot_X_sq_add_one_rat :
    IsEmpty
      (algebra (maximalIdeal (Localization.AtPrime (⊥ : Ideal ℚ))) ≃+*
        algebra (maximalIdeal
          (Localization.AtPrime (⊥ : Ideal (AdjoinRoot (X ^ 2 + 1 : ℚ[X])))))) := by
  let K := AdjoinRoot (X ^ 2 + 1 : ℚ[X])
  let Qloc := Localization.AtPrime (⊥ : Ideal ℚ)
  let Kloc := Localization.AtPrime (⊥ : Ideal K)
  have hQmax : maximalIdeal Qloc = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
  refine ⟨fun e ↦ ?_⟩
  let φK : K →+* algebra (maximalIdeal Kloc) :=
    (algebraMap Kloc (algebra (maximalIdeal Kloc))).comp (algebraMap K Kloc)
  have hiK : (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) ^ 2 + 1 = 0 := by
    have h : aeval (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) (X ^ 2 + 1 : ℚ[X]) = 0 :=
      (AdjoinRoot.aeval_eq (X ^ 2 + 1 : ℚ[X])).trans AdjoinRoot.mk_self
    simpa only [map_add, map_pow, aeval_X, map_one] using h
  have hy : (φK (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]))) ^ 2 + 1 = 0 := by
    rw [← map_pow, ← map_one φK, ← map_add, hiK, map_zero]
  let x := e.symm (φK (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])))
  have hx : x ^ 2 + 1 = 0 :=
    e.injective (by rw [map_add, map_pow, map_one, map_zero, e.apply_symm_apply, hy])
  have : HenselianRing Qloc (maximalIdeal Qloc) := by rw [hQmax]; infer_instance
  have hbijQ : Function.Bijective (algebraMap ℚ Qloc) :=
    (IsLocalization.atUnits ℚ (⊥ : Ideal ℚ).primeCompl
      (fun m hm ↦ isUnit_iff_ne_zero.mpr hm)).bijective
  let πQ : algebra (maximalIdeal Qloc) →ₐ[Qloc] Qloc := lift (J := maximalIdeal Qloc) (by simp)
  obtain ⟨q, hq⟩ := hbijQ.2 (πQ x)
  have hq0 : algebraMap ℚ Qloc (q ^ 2 + 1) = 0 := by
    rw [map_add, map_pow, map_one, hq, ← map_pow, ← map_one πQ, ← map_add, hx, map_zero]
  nlinarith [sq_nonneg q, (map_eq_zero_iff _ hbijQ.1).mp hq0]

end Witnesses

end Henselization
