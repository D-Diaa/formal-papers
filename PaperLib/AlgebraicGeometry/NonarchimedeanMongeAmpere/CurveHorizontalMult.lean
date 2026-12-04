/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Henselization.Algebra

import Mathlib.RingTheory.Polynomial.IsIntegral
import PaperLib.RingTheory.Henselian.LocalAlgebra.Characterization
import PaperLib.RingTheory.Henselization.Normal.Basic
import PaperLib.RingTheory.Valuation.TorsionFreeModule
import TauCeti.RingTheory.Henselization.BaseChange
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.Henselization.Local
import TauCeti.RingTheory.Henselization.Noetherian

/-!
# Henselian Local Polynomial Algebras and the Gauss Prime Ideal

This module establishes commutative-algebra foundations for local polynomial rings at the origin,
their Henselizations over arbitrary local rings, and the Gauss prime valuation ring over arbitrary
valuation domains:

1. **Origin localization and Henselization**: For a commutative local ring `R` with maximal ideal
   `m_R` and residue field `κ`, we define the maximal ideal `(X, m_R) ⊂ R[X]`
   (`originMaximalIdeal R`), its localization `LocalPolyOrigin R := R[X]_{(X, m_R)}`, and its
   Henselization `HenselianPolyOrigin R`, together with flatness and integral-closure permanence.
2. **Henselian quotients**: Modulo `(X)`, when `R` is a Henselian local integral domain,
   `HenselianPolyOrigin R ⧸ henselianPolyOriginIdealX R ≃+* R` (`henselianPolyOriginModXEquiv R`),
   showing `(X)` is prime. Modulo `m_R`, `HenselianPolyOrigin R ⧸ henselianPolyOriginIdealMax R`
   is ring-isomorphic to `HenselianPolyKappa R`, the Henselization of `κ[X]_{(X)}`
   (`henselianPolyOriginModMaxEquiv R`), showing `m_R` generates a prime ideal.
3. **Gauss prime valuation ring**: For any valuation domain `R`, the prime ideal
   `polyGaussPrime R := m_R · R[X]` has a valuation ring localization
   `Localization.AtPrime (polyGaussPrime R)` (`valuationRing_localization_polyGaussPrime`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.RingTheory.originMaximalIdeal`, `PaperLib.RingTheory.LocalPolyOrigin`,
  `PaperLib.RingTheory.HenselianPolyOrigin`, `PaperLib.RingTheory.localPolyOriginIdealX`,
  `PaperLib.RingTheory.henselianPolyOriginIdealX`,
  `PaperLib.RingTheory.henselianPolyOriginModXEquiv`.
* `PaperLib.RingTheory.kappaOriginIdeal`, `PaperLib.RingTheory.LocalPolyKappa`,
  `PaperLib.RingTheory.HenselianPolyKappa`, `PaperLib.RingTheory.localPolyOriginIdealMax`,
  `PaperLib.RingTheory.henselianPolyOriginIdealMax`,
  `PaperLib.RingTheory.henselianPolyOriginModMaxEquiv`.
* `PaperLib.RingTheory.polyGaussPrime`.

## Main results

* `PaperLib.RingTheory.isDomain_henselianPolyOrigin_mod_X`,
  `PaperLib.RingTheory.isPrime_henselianPolyOriginIdealMax`.
* `PaperLib.RingTheory.mem_polyGaussPrime_iff`, `PaperLib.RingTheory.isPrime_polyGaussPrime`,
  `PaperLib.RingTheory.valuationRing_localization_polyGaussPrime`.

## References

* Michel Raynaud, *Anneaux locaux henséliens*, Lecture Notes in Mathematics, vol. 169,
  Springer, 1970, DOI `10.1007/bfb0069571`.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics,
  vol. 8, Cambridge University Press, 1987, DOI `10.1017/cbo9781139171762`.
* Siegfried Bosch, Ulrich Güntzer, and Reinhold Remmert, *Non-Archimedean Analysis*,
  Grundlehren der mathematischen Wissenschaften, vol. 261, Springer, 1984,
  DOI `10.1007/978-3-642-52229-1`.
-/

public section

noncomputable section

universe u

namespace PaperLib.RingTheory

section HenselianQuotients

open IsLocalRing TauCeti.Henselization

/-- The maximal ideal `(X, m_R)` of `R[X]`, kernel of evaluation at `0` followed by the residue
map of `R`. -/
@[expose] def originMaximalIdeal (R : Type u) [CommRing R] [IsLocalRing R] :
    Ideal (Polynomial R) :=
  RingHom.ker ((IsLocalRing.residue R).comp (Polynomial.evalRingHom 0))

/-- A polynomial `g : Polynomial R` lies in `originMaximalIdeal R` iff its constant term lies in
the maximal ideal of `R`. -/
@[simp] lemma mem_originMaximalIdeal_iff {R : Type u} [CommRing R] [IsLocalRing R]
    (g : Polynomial R) :
    g ∈ originMaximalIdeal R ↔ g.coeff 0 ∈ IsLocalRing.maximalIdeal R := by
  change IsLocalRing.residue R (Polynomial.eval 0 g) = 0 ↔ _
  rw [← Polynomial.coeff_zero_eq_eval_zero g]
  exact IsLocalRing.residue_eq_zero_iff _

/-- A polynomial `g : Polynomial R` avoids `originMaximalIdeal R` iff its constant term is a
unit in `R`. -/
lemma notMem_originMaximalIdeal_iff_isUnit {R : Type u} [CommRing R] [IsLocalRing R]
    (g : Polynomial R) :
    g ∉ originMaximalIdeal R ↔ IsUnit (g.coeff 0) := by
  rw [mem_originMaximalIdeal_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

/-- The ideal `originMaximalIdeal R` is maximal in `Polynomial R`. -/
instance originMaximalIdeal_isMaximal (R : Type u) [CommRing R] [IsLocalRing R] :
    (originMaximalIdeal R).IsMaximal := by
  let κ := IsLocalRing.ResidueField R
  let φ : Polynomial R →+* κ := (IsLocalRing.residue R).comp (Polynomial.evalRingHom 0)
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := R) y
    exact ⟨Polynomial.C r, by simp [φ]⟩
  exact RingHom.ker_isMaximal_of_surjective φ hsurj

/-- The local ring `A = R[X]_{(X, m_R)}`. -/
abbrev LocalPolyOrigin (R : Type u) [CommRing R] [IsLocalRing R] : Type u :=
  Localization.AtPrime (originMaximalIdeal R)

/-- When `R` is an integrally closed local domain, `LocalPolyOrigin R` is integrally closed. -/
instance isIntegrallyClosed_localPolyOrigin (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsLocalRing R] :
    IsIntegrallyClosed (LocalPolyOrigin R) :=
  isIntegrallyClosed_of_isLocalization (M := (originMaximalIdeal R).primeCompl)
    (S := LocalPolyOrigin R) (originMaximalIdeal R).primeCompl_le_nonZeroDivisors

/-- The Henselization `A_H` of `R[X]_{(X, m_R)}` at its maximal ideal. -/
abbrev HenselianPolyOrigin (R : Type u) [CommRing R] [IsLocalRing R] : Type u :=
  TauCeti.Henselization.algebra (IsLocalRing.maximalIdeal (LocalPolyOrigin R))

/-- When `R` is an integrally closed local domain, `HenselianPolyOrigin R` is an integral
domain. -/
instance isDomain_henselianPolyOrigin (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsLocalRing R] :
    IsDomain (HenselianPolyOrigin R) :=
  TauCeti.Henselization.isDomain_maximalIdeal

/-- When `R` is an integrally closed local domain, `HenselianPolyOrigin R` is integrally
closed. -/
instance isIntegrallyClosed_henselianPolyOrigin (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsLocalRing R] :
    IsIntegrallyClosed (HenselianPolyOrigin R) :=
  TauCeti.Henselization.isIntegrallyClosed_maximalIdeal

/-- `HenselianPolyOrigin R` is a Henselian local ring (and in particular a local ring). -/
instance henselianLocalRing_henselianPolyOrigin (R : Type u) [CommRing R] [IsLocalRing R] :
    HenselianLocalRing (HenselianPolyOrigin R) :=
  inferInstance

/-- The Henselization `HenselianPolyOrigin R` is flat over `LocalPolyOrigin R`. -/
instance flat_localPolyOrigin_henselianPolyOrigin (R : Type u) [CommRing R] [IsLocalRing R] :
    Module.Flat (LocalPolyOrigin R) (HenselianPolyOrigin R) :=
  inferInstance

/-- The ideal `(X)` in `LocalPolyOrigin R`. -/
@[expose] def localPolyOriginIdealX (R : Type u) [CommRing R] [IsLocalRing R] :
    Ideal (LocalPolyOrigin R) :=
  Ideal.span (Set.singleton (algebraMap (Polynomial R) (LocalPolyOrigin R) Polynomial.X))

/-- The ideal `(X)` in `HenselianPolyOrigin R`. -/
@[expose] def henselianPolyOriginIdealX (R : Type u) [CommRing R] [IsLocalRing R] :
    Ideal (HenselianPolyOrigin R) :=
  Ideal.span (Set.singleton (algebraMap (LocalPolyOrigin R) (HenselianPolyOrigin R)
    (algebraMap (Polynomial R) (LocalPolyOrigin R) Polynomial.X)))

private lemma localPolyOrigin_unit_eval_zero {R : Type u} [CommRing R] [IsLocalRing R]
    (s : (originMaximalIdeal R).primeCompl) :
    IsUnit (Polynomial.evalRingHom (0 : R) s.val) := by
  have hev : Polynomial.evalRingHom (0 : R) s.val = s.val.coeff 0 :=
    (Polynomial.coeff_zero_eq_eval_zero s.val).symm
  rw [hev]
  exact (notMem_originMaximalIdeal_iff_isUnit s.val).mp s.property

private def localPolyOriginToBase (R : Type u) [CommRing R] [IsLocalRing R] :
    LocalPolyOrigin R →+* R :=
  IsLocalization.lift (localPolyOrigin_unit_eval_zero (R := R))

private lemma localPolyOriginIdealX_le_ker (R : Type u) [CommRing R] [IsLocalRing R] :
    localPolyOriginIdealX R ≤ RingHom.ker (localPolyOriginToBase R) := by
  dsimp only [localPolyOriginIdealX]
  rw [Ideal.span_le]
  intro x hx
  change x = _ at hx
  subst hx
  change localPolyOriginToBase R (algebraMap (Polynomial R) (LocalPolyOrigin R) Polynomial.X) = 0
  dsimp only [localPolyOriginToBase]
  rw [IsLocalization.lift_eq]
  simp

private def localPolyOriginModXEquiv (R : Type u) [CommRing R] [IsLocalRing R] :
    (LocalPolyOrigin R ⧸ localPolyOriginIdealX R) ≃+* R := by
  classical
  let A := LocalPolyOrigin R
  let Jt := localPolyOriginIdealX R
  let fA : A →+* R := localPolyOriginToBase R
  let toR : A ⧸ Jt →+* R := Ideal.Quotient.lift Jt fA (localPolyOriginIdealX_le_ker R)
  let fromR : R →+* A ⧸ Jt := (Ideal.Quotient.mk Jt).comp (algebraMap R A)
  have hleft : ∀ x : A ⧸ Jt, fromR (toR x) = x := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (originMaximalIdeal R).primeCompl a
    change fromR (fA (IsLocalization.mk' A p s)) = Ideal.Quotient.mk Jt (IsLocalization.mk' A p s)
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    have hmul : Ideal.Quotient.mk Jt (algebraMap (Polynomial R) A p) =
        Ideal.Quotient.mk Jt (algebraMap R A (p.coeff 0)) := by
      rw [Ideal.Quotient.eq, IsScalarTower.algebraMap_apply R (Polynomial R) A]
      have hp : p - Polynomial.C (p.coeff 0) = Polynomial.X * p.divX := by
        have h := Polynomial.divX_mul_X_add p
        linear_combination -h
      have hmap := congrArg (algebraMap (Polynomial R) A) hp
      rw [map_sub, map_mul] at hmap
      change algebraMap (Polynomial R) A p -
        algebraMap (Polynomial R) A (Polynomial.C (p.coeff 0)) ∈ Jt
      rw [hmap]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hs_mk : Ideal.Quotient.mk Jt (algebraMap (Polynomial R) A s.val) =
        Ideal.Quotient.mk Jt (algebraMap R A (s.val.coeff 0)) := by
      rw [Ideal.Quotient.eq, IsScalarTower.algebraMap_apply R (Polynomial R) A]
      have hs : s.val - Polynomial.C (s.val.coeff 0) = Polynomial.X * s.val.divX := by
        have h := Polynomial.divX_mul_X_add s.val
        linear_combination -h
      have hmap := congrArg (algebraMap (Polynomial R) A) hs
      rw [map_sub, map_mul] at hmap
      change algebraMap (Polynomial R) A s.val -
        algebraMap (Polynomial R) A (Polynomial.C (s.val.coeff 0)) ∈ Jt
      rw [hmap]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hmk1 : fromR (fA (IsLocalization.mk' A 1 s)) =
        Ideal.Quotient.mk Jt (IsLocalization.mk' A 1 s) := by
      apply (IsLocalization.map_units A s |>.map (Ideal.Quotient.mk Jt)).mul_left_cancel
      rw [← map_mul, IsLocalization.mk'_spec' A 1 s, map_one, hs_mk]
      have heval_s : Polynomial.evalRingHom (0 : R) s.val = s.val.coeff 0 :=
        (Polynomial.coeff_zero_eq_eval_zero s.val).symm
      have hu := localPolyOrigin_unit_eval_zero (R := R) s
      have hf1 : fA (IsLocalization.mk' A 1 s) = hu.unit⁻¹.val := by
        dsimp only [fA, localPolyOriginToBase]
        rw [IsLocalization.lift_mk'_spec, map_one]
        exact hu.mul_left_inj.mp (by rw [hu.mul_val_inv])
      rw [hf1]
      change Ideal.Quotient.mk Jt (algebraMap R A (s.val.coeff 0)) *
        Ideal.Quotient.mk Jt (algebraMap R A hu.unit⁻¹.val) = 1
      rw [← map_mul, ← map_mul, ← heval_s, hu.mul_val_inv, map_one, map_one]
    have hfp : fromR (fA (algebraMap (Polynomial R) A p)) =
        Ideal.Quotient.mk Jt (algebraMap (Polynomial R) A p) := by
      dsimp only [fA, localPolyOriginToBase]
      rw [IsLocalization.lift_eq, hmul]
      change fromR (Polynomial.eval 0 p) = _
      rw [← Polynomial.coeff_zero_eq_eval_zero p]
      rfl
    rw [map_mul, map_mul, map_mul, hfp, hmk1, ← map_mul]
  have hright : ∀ r : R, toR (fromR r) = r := fun r ↦ by
    change fA (algebraMap R A r) = r
    change fA (algebraMap (Polynomial R) A (Polynomial.C r)) = r
    dsimp only [fA, localPolyOriginToBase]
    rw [IsLocalization.lift_eq]
    simp
  exact RingEquiv.ofRingHom toR fromR (RingHom.ext hright) (RingHom.ext hleft)

private lemma localPolyOriginModXEquiv_apply_C {R : Type u} [CommRing R] [IsLocalRing R] (r : R) :
    localPolyOriginModXEquiv R
      (Ideal.Quotient.mk (localPolyOriginIdealX R) (algebraMap R (LocalPolyOrigin R) r)) = r := by
  change localPolyOriginToBase R
    (algebraMap (Polynomial R) (LocalPolyOrigin R) (Polynomial.C r)) = r
  dsimp only [localPolyOriginToBase]
  rw [IsLocalization.lift_eq]
  simp

private lemma localPolyOriginModXEquiv_max (R : Type u) [CommRing R] [IsLocalRing R] :
    (IsLocalRing.maximalIdeal (LocalPolyOrigin R)).map
        (Ideal.Quotient.mk (localPolyOriginIdealX R)) =
      (IsLocalRing.maximalIdeal R).comap (localPolyOriginModXEquiv R).toRingHom := by
  classical
  let A := LocalPolyOrigin R
  let Jt := localPolyOriginIdealX R
  let fA : A →+* R := localPolyOriginToBase R
  let e := localPolyOriginModXEquiv R
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (originMaximalIdeal R).primeCompl a
    have hp : p ∈ originMaximalIdeal R := by
      have hmk := (IsLocalization.AtPrime.to_map_mem_maximal_iff A (originMaximalIdeal R) p).mp
      apply hmk
      have hmul := Ideal.mul_mem_right (algebraMap (Polynomial R) A s.val) _ ha
      change IsLocalization.mk' A p s * algebraMap (Polynomial R) A s.val ∈
        IsLocalRing.maximalIdeal A at hmul
      rwa [IsLocalization.mk'_spec A p s] at hmul
    change e (Ideal.Quotient.mk Jt (IsLocalization.mk' A p s)) ∈ IsLocalRing.maximalIdeal R
    change fA (IsLocalization.mk' A p s) ∈ IsLocalRing.maximalIdeal R
    have hp0 : p.coeff 0 ∈ IsLocalRing.maximalIdeal R := (mem_originMaximalIdeal_iff p).mp hp
    have hu := localPolyOrigin_unit_eval_zero (R := R) s
    have hmul_inv : fA (IsLocalization.mk' A p s) = p.coeff 0 * hu.unit⁻¹.val := by
      have h1 : fA (IsLocalization.mk' A p s) * Polynomial.evalRingHom (0 : R) s.val =
          p.coeff 0 := by
        have hsp := congrArg fA (IsLocalization.mk'_spec A p s)
        dsimp only [fA, localPolyOriginToBase] at hsp ⊢
        rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hsp
        change fA (IsLocalization.mk' A p s) * Polynomial.eval 0 s.val = Polynomial.eval 0 p at hsp
        rwa [← Polynomial.coeff_zero_eq_eval_zero p] at hsp
      calc fA (IsLocalization.mk' A p s)
          = fA (IsLocalization.mk' A p s) *
              (Polynomial.evalRingHom (0 : R) s.val * hu.unit⁻¹.val) := by
            rw [hu.mul_val_inv, mul_one]
        _ = (fA (IsLocalization.mk' A p s) * Polynomial.evalRingHom (0 : R) s.val) *
              hu.unit⁻¹.val := by ring
        _ = p.coeff 0 * hu.unit⁻¹.val := by rw [h1]
    rw [hmul_inv]
    exact Ideal.mul_mem_right _ _ hp0
  · intro x hx
    change e x ∈ IsLocalRing.maximalIdeal R at hx
    have hx' : Ideal.Quotient.mk Jt (algebraMap R A (e x)) = x := by
      apply e.injective
      rw [localPolyOriginModXEquiv_apply_C]
    rw [← hx']
    refine Ideal.mem_map_of_mem _ ?_
    change algebraMap (Polynomial R) A (Polynomial.C (e x)) ∈ IsLocalRing.maximalIdeal A
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff A (originMaximalIdeal R),
      mem_originMaximalIdeal_iff, Polynomial.coeff_C_zero]
    exact hx

private lemma henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R]
    [HenselianLocalRing R] [CommRing S] [IsDomain S] (e : S ≃+* R) :
    HenselianLocalRing S := by
  refine TauCeti.HenselianLocalRing.henselianLocalRing_of_forall_finite_isDomain_isLocalRing
    fun T _ _ _ _ ↦ ?_
  let _ : Algebra R T := ((algebraMap S T).comp e.symm.toRingHom).toAlgebra
  have _ : Module.Finite R T := by
    obtain ⟨s, hs⟩ := ‹Module.Finite S T›
    refine ⟨⟨s, eq_top_iff.mpr fun t _ ↦ ?_⟩⟩
    have ht : t ∈ Submodule.span S (s : Set T) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction (fun _ hx ↦ Submodule.subset_span hx)
      (Submodule.zero_mem _) (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ ?_) ht
    rw [Algebra.smul_def, ← e.symm_apply_apply r]
    change (algebraMap R T (e r)) * x ∈ Submodule.span R (s : Set T)
    exact Submodule.smul_mem _ (e r) hx
  have _ : Algebra.IsIntegral R T := Algebra.IsIntegral.of_finite R T
  exact TauCeti.HenselianLocalRing.isLocalRing_of_isIntegral_of_isDomain R T

private lemma henselianPolyOriginIdealX_eq_map (R : Type u) [CommRing R] [IsLocalRing R] :
    (localPolyOriginIdealX R).map
        (algebraMap (LocalPolyOrigin R) (HenselianPolyOrigin R)) =
      henselianPolyOriginIdealX R := by
  change Ideal.map (algebraMap (LocalPolyOrigin R) (HenselianPolyOrigin R)) (Ideal.span {_}) =
    Ideal.span {_}
  rw [Ideal.map_span, Set.image_singleton]

private lemma henselianRing_localPolyOrigin_mod_X (R : Type u) [CommRing R] [IsDomain R]
    [HenselianLocalRing R] :
    HenselianRing (LocalPolyOrigin R ⧸ localPolyOriginIdealX R)
      ((IsLocalRing.maximalIdeal (LocalPolyOrigin R)).map
        (Ideal.Quotient.mk (localPolyOriginIdealX R))) := by
  let A := LocalPolyOrigin R
  let Jt := localPolyOriginIdealX R
  let e0 := localPolyOriginModXEquiv R
  have he0_max := localPolyOriginModXEquiv_max R
  have _ : Nontrivial (A ⧸ Jt) := e0.toRingHom.domain_nontrivial
  have _ : NoZeroDivisors (A ⧸ Jt) := ⟨fun {a b} hab ↦ by
    have h1 : e0 a * e0 b = 0 := by rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp h1 with h | h
    · exact .inl (e0.injective (h.trans (map_zero e0).symm))
    · exact .inr (e0.injective (h.trans (map_zero e0).symm))⟩
  have _ : IsDomain (A ⧸ Jt) := NoZeroDivisors.to_isDomain _
  have _ : IsLocalRing (A ⧸ Jt) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk Jt) Ideal.Quotient.mk_surjective
  have hmax0 : (IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk Jt) =
      IsLocalRing.maximalIdeal (A ⧸ Jt) := by
    rw [he0_max]
    ext x
    change e0 x ∈ IsLocalRing.maximalIdeal R ↔ x ∈ IsLocalRing.maximalIdeal (A ⧸ Jt)
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff, not_iff_not]
    exact ⟨fun h ↦ e0.symm_apply_apply x ▸ h.map e0.symm.toRingHom, fun h ↦ h.map e0.toRingHom⟩
  rw [hmax0]
  have _ : HenselianLocalRing (A ⧸ Jt) := henselianLocalRing_of_ringEquiv e0
  exact inferInstance

/-- Canonical ring isomorphism `HenselianPolyOrigin R ⧸ (X) ≃+* R` when `R` is a Henselian
local domain. -/
def henselianPolyOriginModXEquiv (R : Type u) [CommRing R] [IsDomain R] [HenselianLocalRing R] :
    (HenselianPolyOrigin R ⧸ henselianPolyOriginIdealX R) ≃+* R :=
  let A := LocalPolyOrigin R
  let Jt := localPolyOriginIdealX R
  have _ : HenselianRing (A ⧸ Jt) ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk Jt)) :=
    henselianRing_localPolyOrigin_mod_X R
  let e1 : (HenselianPolyOrigin R ⧸ henselianPolyOriginIdealX R) ≃+*
      (HenselianPolyOrigin R ⧸ Jt.map (algebraMap A (HenselianPolyOrigin R))) :=
    Ideal.quotEquivOfEq (henselianPolyOriginIdealX_eq_map R).symm
  let e2 : (HenselianPolyOrigin R ⧸ Jt.map (algebraMap A (HenselianPolyOrigin R))) ≃+*
      TauCeti.Henselization.algebra ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk Jt)) :=
    TauCeti.Henselization.quotientBaseChangeEquiv (IsLocalRing.maximalIdeal A) Jt
  let e3 :
      TauCeti.Henselization.algebra ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk Jt)) ≃+*
        (A ⧸ Jt) :=
    (TauCeti.Henselization.algEquivOfHenselianRing (R := A ⧸ Jt)
      (I := (IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk Jt))).toRingEquiv
  (e1.trans (e2.trans e3)).trans (localPolyOriginModXEquiv R)

/-- `henselianPolyOriginModXEquiv R` sends the residue class of `r : R` to `r`. -/
lemma henselianPolyOriginModXEquiv_apply_C {R : Type u} [CommRing R] [IsDomain R]
    [HenselianLocalRing R] (r : R) :
    henselianPolyOriginModXEquiv R
      (Ideal.Quotient.mk (henselianPolyOriginIdealX R)
        (algebraMap (LocalPolyOrigin R) (HenselianPolyOrigin R)
          (algebraMap R (LocalPolyOrigin R) r))) = r := by
  have _ : HenselianRing (LocalPolyOrigin R ⧸ localPolyOriginIdealX R)
      ((IsLocalRing.maximalIdeal (LocalPolyOrigin R)).map
        (Ideal.Quotient.mk (localPolyOriginIdealX R))) :=
    henselianRing_localPolyOrigin_mod_X R
  dsimp only [henselianPolyOriginModXEquiv]
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply]
  rw [Ideal.quotEquivOfEq_mk, TauCeti.Henselization.quotientBaseChangeEquiv_mk,
    TauCeti.Henselization.map_algebraMap]
  change (localPolyOriginModXEquiv R)
    ((TauCeti.Henselization.algEquivOfHenselianRing
      (R := LocalPolyOrigin R ⧸ localPolyOriginIdealX R)
      (I := (IsLocalRing.maximalIdeal (LocalPolyOrigin R)).map
        (Ideal.Quotient.mk (localPolyOriginIdealX R))))
      (algebraMap (LocalPolyOrigin R ⧸ localPolyOriginIdealX R) _
        (Ideal.Quotient.mk (localPolyOriginIdealX R) (algebraMap R (LocalPolyOrigin R) r)))) = r
  rw [AlgEquiv.commutes]
  exact localPolyOriginModXEquiv_apply_C r

/-- When `R` is a Henselian local domain, `henselianPolyOriginIdealX R` is a prime ideal of
`HenselianPolyOrigin R`. -/
lemma isDomain_henselianPolyOrigin_mod_X (R : Type u) [CommRing R] [IsDomain R]
    [HenselianLocalRing R] :
    (henselianPolyOriginIdealX R).IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  let e := henselianPolyOriginModXEquiv R
  have _ : Nontrivial (HenselianPolyOrigin R ⧸ henselianPolyOriginIdealX R) :=
    e.toRingHom.domain_nontrivial
  have _ : NoZeroDivisors (HenselianPolyOrigin R ⧸ henselianPolyOriginIdealX R) :=
    ⟨fun {a b} hab ↦ by
      have h1 : e a * e b = 0 := by rw [← map_mul, hab, map_zero]
      rcases mul_eq_zero.mp h1 with h | h
      · exact .inl (e.injective (h.trans (map_zero e).symm))
      · exact .inr (e.injective (h.trans (map_zero e).symm))⟩
  exact NoZeroDivisors.to_isDomain _

/-- The origin maximal ideal `(X)` in `κ[X]` for the residue field `κ` of `R`. -/
@[expose] def kappaOriginIdeal (R : Type u) [CommRing R] [IsLocalRing R] :
    Ideal (Polynomial (IsLocalRing.ResidueField R)) :=
  Ideal.span {Polynomial.X}

/-- The ideal `kappaOriginIdeal R` is maximal in `Polynomial (IsLocalRing.ResidueField R)`. -/
instance kappaOriginIdeal_isMaximal (R : Type u) [CommRing R] [IsLocalRing R] :
    (kappaOriginIdeal R).IsMaximal := by
  let κ := IsLocalRing.ResidueField R
  have hker : RingHom.ker (Polynomial.evalRingHom (0 : κ)) = kappaOriginIdeal R := by
    apply le_antisymm
    · intro p hp
      have hp0 : p.coeff 0 = 0 := by
        change Polynomial.eval 0 p = 0 at hp
        rwa [← Polynomial.coeff_zero_eq_eval_zero p] at hp
      have hdiv : p = p.divX * Polynomial.X := by
        have h := Polynomial.divX_mul_X_add p
        rw [hp0, map_zero, add_zero] at h
        exact h.symm
      rw [hdiv]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [kappaOriginIdeal, Ideal.span_le]
      intro x hx
      change x = Polynomial.X at hx
      subst hx
      simp [RingHom.mem_ker]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨Polynomial.C a, by simp⟩

/-- The localization of `κ[X]` at the maximal ideal `(X)`. -/
abbrev LocalPolyKappa (R : Type u) [CommRing R] [IsLocalRing R] : Type u :=
  Localization.AtPrime (kappaOriginIdeal R)

/-- `LocalPolyKappa R` is Noetherian. -/
instance isNoetherianRing_localPolyKappa (R : Type u) [CommRing R] [IsLocalRing R] :
    IsNoetherianRing (LocalPolyKappa R) :=
  IsLocalization.isNoetherianRing (kappaOriginIdeal R).primeCompl _ inferInstance

/-- `LocalPolyKappa R` is integrally closed. -/
instance isIntegrallyClosed_localPolyKappa (R : Type u) [CommRing R] [IsLocalRing R] :
    IsIntegrallyClosed (LocalPolyKappa R) :=
  isIntegrallyClosed_of_isLocalization (M := (kappaOriginIdeal R).primeCompl)
    (S := LocalPolyKappa R) (kappaOriginIdeal R).primeCompl_le_nonZeroDivisors

/-- The Henselization of `LocalPolyKappa R` at its maximal ideal. -/
abbrev HenselianPolyKappa (R : Type u) [CommRing R] [IsLocalRing R] : Type u :=
  TauCeti.Henselization.algebra (IsLocalRing.maximalIdeal (LocalPolyKappa R))

/-- `HenselianPolyKappa R` is an integral domain. -/
instance isDomain_henselianPolyKappa (R : Type u) [CommRing R] [IsLocalRing R] :
    IsDomain (HenselianPolyKappa R) :=
  TauCeti.Henselization.isDomain_maximalIdeal

/-- `HenselianPolyKappa R` is Noetherian. -/
instance isNoetherianRing_henselianPolyKappa (R : Type u) [CommRing R] [IsLocalRing R] :
    IsNoetherianRing (HenselianPolyKappa R) :=
  inferInstance

/-- `HenselianPolyKappa R` is a Henselian local ring (and in particular a local ring). -/
instance henselianLocalRing_henselianPolyKappa (R : Type u) [CommRing R] [IsLocalRing R] :
    HenselianLocalRing (HenselianPolyKappa R) :=
  inferInstance

/-- The ideal `m_R A` inside `LocalPolyOrigin R`. -/
@[expose] def localPolyOriginIdealMax (R : Type u) [CommRing R] [IsLocalRing R] :
    Ideal (LocalPolyOrigin R) :=
  (IsLocalRing.maximalIdeal R).map (algebraMap R (LocalPolyOrigin R))

/-- The ideal `m_R A_H` inside `HenselianPolyOrigin R`. -/
@[expose] def henselianPolyOriginIdealMax (R : Type u) [CommRing R] [IsLocalRing R] :
    Ideal (HenselianPolyOrigin R) :=
  (IsLocalRing.maximalIdeal R).map
    ((algebraMap (LocalPolyOrigin R) (HenselianPolyOrigin R)).comp
      (algebraMap R (LocalPolyOrigin R)))

private lemma localPolyOriginToKappa_unit (R : Type u) [CommRing R] [IsLocalRing R]
    (s : (originMaximalIdeal R).primeCompl) :
    IsUnit (algebraMap (Polynomial (IsLocalRing.ResidueField R)) (LocalPolyKappa R)
      (Polynomial.mapRingHom (IsLocalRing.residue R) s.val)) := by
  let redPoly := Polynomial.mapRingHom (IsLocalRing.residue R)
  have hnot : redPoly s.val ∉ kappaOriginIdeal R := fun hmem ↦ by
    have hs0 : IsUnit (s.val.coeff 0) :=
      (notMem_originMaximalIdeal_iff_isUnit s.val).mp s.property
    have hcoeff0 : (redPoly s.val).coeff 0 = IsLocalRing.residue R (s.val.coeff 0) :=
      Polynomial.coeff_map _ 0
    have hres0 : IsLocalRing.residue R (s.val.coeff 0) = 0 := by
      rw [← hcoeff0, Polynomial.coeff_zero_eq_eval_zero]
      dsimp only [kappaOriginIdeal] at hmem
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      rw [hq, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
    have hmemR : s.val.coeff 0 ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.residue_eq_zero_iff _).mp hres0
    exact (IsLocalRing.mem_maximalIdeal _).mp hmemR hs0
  exact IsLocalization.map_units (LocalPolyKappa R)
    (⟨redPoly s.val, hnot⟩ : (kappaOriginIdeal R).primeCompl)

private def localPolyOriginToKappa (R : Type u) [CommRing R] [IsLocalRing R] :
    LocalPolyOrigin R →+* LocalPolyKappa R :=
  IsLocalization.lift
    (g := (algebraMap (Polynomial (IsLocalRing.ResidueField R)) (LocalPolyKappa R)).comp
      (Polynomial.mapRingHom (IsLocalRing.residue R)))
    (localPolyOriginToKappa_unit R)

private lemma localPolyOriginIdealMax_le_ker (R : Type u) [CommRing R] [IsLocalRing R] :
    localPolyOriginIdealMax R ≤ RingHom.ker (localPolyOriginToKappa R) := by
  dsimp only [localPolyOriginIdealMax]
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  rw [Ideal.mem_comap, RingHom.mem_ker]
  change localPolyOriginToKappa R
    (algebraMap (Polynomial R) (LocalPolyOrigin R) (Polynomial.C r)) = 0
  dsimp only [localPolyOriginToKappa]
  rw [IsLocalization.lift_eq]
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
  rw [(IsLocalRing.residue_eq_zero_iff _).mpr hr, map_zero, map_zero]

private def localPolyOriginQuotMaxToKappa (R : Type u) [CommRing R] [IsLocalRing R] :
    (LocalPolyOrigin R ⧸ localPolyOriginIdealMax R) →+* LocalPolyKappa R :=
  Ideal.Quotient.lift (localPolyOriginIdealMax R) (localPolyOriginToKappa R)
    (localPolyOriginIdealMax_le_ker R)

private def localPolyOriginQuotMaxBaseMap (R : Type u) [CommRing R] [IsLocalRing R] :
    IsLocalRing.ResidueField R →+* (LocalPolyOrigin R ⧸ localPolyOriginIdealMax R) :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
    ((Ideal.Quotient.mk (localPolyOriginIdealMax R)).comp (algebraMap R (LocalPolyOrigin R)))
    fun r hr ↦ by
      change Ideal.Quotient.mk (localPolyOriginIdealMax R)
        (algebraMap R (LocalPolyOrigin R) r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)

private lemma localPolyOriginQuotMaxBaseMap_residue (R : Type u) [CommRing R] [IsLocalRing R]
    (r : R) :
    localPolyOriginQuotMaxBaseMap R (IsLocalRing.residue R r) =
      Ideal.Quotient.mk (localPolyOriginIdealMax R) (algebraMap R (LocalPolyOrigin R) r) :=
  rfl

private def kappaPolyToOriginQuotMax (R : Type u) [CommRing R] [IsLocalRing R] :
    Polynomial (IsLocalRing.ResidueField R) →+*
      (LocalPolyOrigin R ⧸ localPolyOriginIdealMax R) :=
  Polynomial.eval₂RingHom (localPolyOriginQuotMaxBaseMap R)
    (Ideal.Quotient.mk (localPolyOriginIdealMax R)
      (algebraMap (Polynomial R) (LocalPolyOrigin R) Polynomial.X))

private lemma kappaPolyToOriginQuotMax_unit (R : Type u) [CommRing R] [IsLocalRing R]
    (s : (kappaOriginIdeal R).primeCompl) :
    IsUnit (kappaPolyToOriginQuotMax R s.val) := by
  let A := LocalPolyOrigin R
  let Jm := localPolyOriginIdealMax R
  let toK := localPolyOriginQuotMaxToKappa R
  have _ : Nontrivial (A ⧸ Jm) := toK.domain_nontrivial
  have _ : IsLocalRing (A ⧸ Jm) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk Jm) Ideal.Quotient.mk_surjective
  let xQ : A ⧸ Jm := Ideal.Quotient.mk Jm (algebraMap (Polynomial R) A Polynomial.X)
  have hxQ_val : toK xQ =
      algebraMap (Polynomial (IsLocalRing.ResidueField R)) (LocalPolyKappa R) Polynomial.X := by
    change localPolyOriginToKappa R (algebraMap (Polynomial R) A Polynomial.X) = _
    dsimp only [localPolyOriginToKappa]
    rw [IsLocalization.lift_eq]
    simp
  have hxQ_max : xQ ∈ IsLocalRing.maximalIdeal (A ⧸ Jm) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hux
    have huk : IsUnit (toK xQ) := hux.map toK
    rw [hxQ_val] at huk
    have hX_mem : algebraMap (Polynomial (IsLocalRing.ResidueField R)) (LocalPolyKappa R)
        Polynomial.X ∈ IsLocalRing.maximalIdeal (LocalPolyKappa R) := by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalPolyKappa R) (kappaOriginIdeal R)]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact (IsLocalRing.mem_maximalIdeal _).mp hX_mem huk
  have hs0 : s.val.coeff 0 ≠ 0 := fun h0 ↦ by
    have hdiv : s.val = Polynomial.X * s.val.divX := by
      have h := Polynomial.divX_mul_X_add s.val
      rw [h0, map_zero, add_zero, mul_comm] at h
      exact h.symm
    have hmem : s.val ∈ kappaOriginIdeal R := by
      change s.val ∈ Ideal.span {Polynomial.X}
      rw [Ideal.mem_span_singleton]
      exact ⟨s.val.divX, hdiv⟩
    exact s.property hmem
  have hsplit : s.val = Polynomial.C (s.val.coeff 0) + Polynomial.X * s.val.divX := by
    have h := Polynomial.divX_mul_X_add s.val
    linear_combination -h
  have hC : kappaPolyToOriginQuotMax R (Polynomial.C (s.val.coeff 0)) =
      localPolyOriginQuotMaxBaseMap R (s.val.coeff 0) := by
    dsimp only [kappaPolyToOriginQuotMax]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hX : kappaPolyToOriginQuotMax R Polynomial.X = xQ := by
    dsimp only [kappaPolyToOriginQuotMax]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hev : kappaPolyToOriginQuotMax R s.val =
      localPolyOriginQuotMaxBaseMap R (s.val.coeff 0) +
        xQ * kappaPolyToOriginQuotMax R s.val.divX := by
    conv_lhs => rw [hsplit]
    rw [map_add, map_mul, hC, hX]
  rw [hev]
  have hu0 : IsUnit (localPolyOriginQuotMaxBaseMap R (s.val.coeff 0)) :=
    (IsUnit.mk0 _ hs0).map (localPolyOriginQuotMaxBaseMap R)
  have hprod_max : xQ * kappaPolyToOriginQuotMax R s.val.divX ∈ IsLocalRing.maximalIdeal (A ⧸ Jm) :=
    Ideal.mul_mem_right _ _ hxQ_max
  by_contra hnu
  have hmem : localPolyOriginQuotMaxBaseMap R (s.val.coeff 0) +
      xQ * kappaPolyToOriginQuotMax R s.val.divX ∈ IsLocalRing.maximalIdeal (A ⧸ Jm) :=
    (IsLocalRing.mem_maximalIdeal _).mpr hnu
  have hsub : localPolyOriginQuotMaxBaseMap R (s.val.coeff 0) ∈
      IsLocalRing.maximalIdeal (A ⧸ Jm) := by
    have heq : localPolyOriginQuotMaxBaseMap R (s.val.coeff 0) =
        (localPolyOriginQuotMaxBaseMap R (s.val.coeff 0) +
          xQ * kappaPolyToOriginQuotMax R s.val.divX) -
          xQ * kappaPolyToOriginQuotMax R s.val.divX := by ring
    rw [heq]
    exact Ideal.sub_mem _ hmem hprod_max
  exact (IsLocalRing.mem_maximalIdeal _).mp hsub hu0

private def kappaToLocalPolyOriginQuotMax (R : Type u) [CommRing R] [IsLocalRing R] :
    LocalPolyKappa R →+* (LocalPolyOrigin R ⧸ localPolyOriginIdealMax R) :=
  IsLocalization.lift (kappaPolyToOriginQuotMax_unit R)

private lemma localPolyOriginModMax_left (R : Type u) [CommRing R] [IsLocalRing R] :
    (localPolyOriginQuotMaxToKappa R).comp (kappaToLocalPolyOriginQuotMax R) =
      RingHom.id (LocalPolyKappa R) := by
  let toK := localPolyOriginQuotMaxToKappa R
  let fromK := kappaToLocalPolyOriginQuotMax R
  have hfromK : ∀ p, fromK (algebraMap (Polynomial (IsLocalRing.ResidueField R))
      (LocalPolyKappa R) p) = kappaPolyToOriginQuotMax R p :=
    fun p ↦ IsLocalization.lift_eq (kappaPolyToOriginQuotMax_unit R) p
  apply IsLocalization.ringHom_ext (kappaOriginIdeal R).primeCompl
  apply Polynomial.ringHom_ext
  · intro a
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := R) a
    change toK (fromK (algebraMap (Polynomial (IsLocalRing.ResidueField R)) (LocalPolyKappa R)
      (Polynomial.C (IsLocalRing.residue R r)))) = _
    rw [hfromK]
    have hC : kappaPolyToOriginQuotMax R (Polynomial.C (IsLocalRing.residue R r)) =
        Ideal.Quotient.mk (localPolyOriginIdealMax R) (algebraMap R (LocalPolyOrigin R) r) := by
      dsimp only [kappaPolyToOriginQuotMax]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact localPolyOriginQuotMaxBaseMap_residue R r
    rw [hC]
    change localPolyOriginToKappa R
      (algebraMap (Polynomial R) (LocalPolyOrigin R) (Polynomial.C r)) = _
    dsimp only [localPolyOriginToKappa]
    rw [IsLocalization.lift_eq]
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, RingHom.id_apply]
  · change toK (fromK (algebraMap (Polynomial (IsLocalRing.ResidueField R)) (LocalPolyKappa R)
      Polynomial.X)) = _
    rw [hfromK]
    have hX : kappaPolyToOriginQuotMax R Polynomial.X =
        Ideal.Quotient.mk (localPolyOriginIdealMax R)
          (algebraMap (Polynomial R) (LocalPolyOrigin R) Polynomial.X) := by
      dsimp only [kappaPolyToOriginQuotMax]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hX]
    change localPolyOriginToKappa R
      (algebraMap (Polynomial R) (LocalPolyOrigin R) Polynomial.X) = _
    dsimp only [localPolyOriginToKappa]
    rw [IsLocalization.lift_eq]
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, RingHom.id_apply]

private lemma localPolyOriginModMax_right (R : Type u) [CommRing R] [IsLocalRing R] :
    (kappaToLocalPolyOriginQuotMax R).comp (localPolyOriginQuotMaxToKappa R) =
      RingHom.id (LocalPolyOrigin R ⧸ localPolyOriginIdealMax R) := by
  let toK := localPolyOriginQuotMaxToKappa R
  let fromK := kappaToLocalPolyOriginQuotMax R
  have hfromK : ∀ p, fromK (algebraMap (Polynomial (IsLocalRing.ResidueField R))
      (LocalPolyKappa R) p) = kappaPolyToOriginQuotMax R p :=
    fun p ↦ IsLocalization.lift_eq (kappaPolyToOriginQuotMax_unit R) p
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (originMaximalIdeal R).primeCompl
  apply Polynomial.ringHom_ext
  · intro r
    change fromK (localPolyOriginToKappa R
      (algebraMap (Polynomial R) (LocalPolyOrigin R) (Polynomial.C r))) = _
    dsimp only [localPolyOriginToKappa]
    rw [IsLocalization.lift_eq]
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
    rw [hfromK]
    dsimp only [kappaPolyToOriginQuotMax]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact localPolyOriginQuotMaxBaseMap_residue R r
  · change fromK (localPolyOriginToKappa R
      (algebraMap (Polynomial R) (LocalPolyOrigin R) Polynomial.X)) = _
    dsimp only [localPolyOriginToKappa]
    rw [IsLocalization.lift_eq]
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
    rw [hfromK]
    dsimp only [kappaPolyToOriginQuotMax]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rfl

private def localPolyOriginModMaxEquiv (R : Type u) [CommRing R] [IsLocalRing R] :
    (LocalPolyOrigin R ⧸ localPolyOriginIdealMax R) ≃+* LocalPolyKappa R :=
  RingEquiv.ofRingHom (localPolyOriginQuotMaxToKappa R) (kappaToLocalPolyOriginQuotMax R)
    (localPolyOriginModMax_left R) (localPolyOriginModMax_right R)

private lemma localPolyOriginModMaxEquiv_apply_X (R : Type u) [CommRing R] [IsLocalRing R] :
    localPolyOriginModMaxEquiv R
      (Ideal.Quotient.mk (localPolyOriginIdealMax R)
        (algebraMap (Polynomial R) (LocalPolyOrigin R) Polynomial.X)) =
      algebraMap (Polynomial (IsLocalRing.ResidueField R)) (LocalPolyKappa R) Polynomial.X := by
  change localPolyOriginToKappa R (algebraMap (Polynomial R) (LocalPolyOrigin R) Polynomial.X) = _
  dsimp only [localPolyOriginToKappa]
  rw [IsLocalization.lift_eq]
  simp

private lemma localPolyOriginModMaxEquiv_max (R : Type u) [CommRing R] [IsLocalRing R] :
    (IsLocalRing.maximalIdeal (LocalPolyOrigin R)).map
        (Ideal.Quotient.mk (localPolyOriginIdealMax R)) =
      (IsLocalRing.maximalIdeal (LocalPolyKappa R)).comap
        (localPolyOriginModMaxEquiv R).toRingHom := by
  classical
  let A := LocalPolyOrigin R
  let Jm := localPolyOriginIdealMax R
  let Aκ := LocalPolyKappa R
  let e := localPolyOriginModMaxEquiv R
  have _ : Nontrivial (A ⧸ Jm) := e.toRingHom.domain_nontrivial
  have _ : IsLocalRing (A ⧸ Jm) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk Jm) Ideal.Quotient.mk_surjective
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap]
    change e (Ideal.Quotient.mk Jm a) ∈ IsLocalRing.maximalIdeal Aκ
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have hinv : IsUnit (Ideal.Quotient.mk Jm a) := by
      have h1 : IsUnit (e.symm (e (Ideal.Quotient.mk Jm a))) := hu.map e.symm.toRingHom
      rwa [e.symm_apply_apply] at h1
    have hna : a ∉ IsLocalRing.maximalIdeal A := fun h ↦ by
      obtain ⟨b, hb⟩ := hinv.exists_right_inv
      obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, ← map_one (Ideal.Quotient.mk Jm), Ideal.Quotient.eq] at hb
      have hJm_le : Jm ≤ IsLocalRing.maximalIdeal A := by
        dsimp only [Jm, localPolyOriginIdealMax]
        rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap]
        change algebraMap (Polynomial R) A (Polynomial.C r) ∈ IsLocalRing.maximalIdeal A
        rw [IsLocalization.AtPrime.to_map_mem_maximal_iff A (originMaximalIdeal R),
          mem_originMaximalIdeal_iff, Polynomial.coeff_C_zero]
        exact hr
      have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
        have heq1 : (1 : A) = a * b₀ - (a * b₀ - 1) := by ring
        rw [heq1]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ ha) (hJm_le hb)
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact hna ha
  · intro x hx
    change e x ∈ IsLocalRing.maximalIdeal Aκ at hx
    have hnu : ¬ IsUnit x := fun hu ↦
      (IsLocalRing.mem_maximalIdeal _).mp hx (hu.map e.toRingHom)
    have hx_max : x ∈ IsLocalRing.maximalIdeal (A ⧸ Jm) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.mem_map_of_mem _ ?_
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    exact (IsLocalRing.mem_maximalIdeal _).mp hx_max (hu.map (Ideal.Quotient.mk Jm))

private lemma henselianPolyOriginIdealMax_eq_map (R : Type u) [CommRing R] [IsLocalRing R] :
    (localPolyOriginIdealMax R).map
        (algebraMap (LocalPolyOrigin R) (HenselianPolyOrigin R)) =
      henselianPolyOriginIdealMax R := by
  dsimp only [localPolyOriginIdealMax, henselianPolyOriginIdealMax]
  rw [Ideal.map_map]

private lemma henselianPolyOriginModMaxEquiv_max_map (R : Type u) [CommRing R] [IsLocalRing R] :
    ((IsLocalRing.maximalIdeal (LocalPolyOrigin R)).map
        (Ideal.Quotient.mk (localPolyOriginIdealMax R))).map
        (localPolyOriginModMaxEquiv R).toRingHom =
      IsLocalRing.maximalIdeal (LocalPolyKappa R) := by
  rw [localPolyOriginModMaxEquiv_max]
  exact Ideal.map_comap_of_surjective _ (localPolyOriginModMaxEquiv R).surjective _

private lemma henselianPolyOriginModMaxEquiv_max_map_symm (R : Type u) [CommRing R]
    [IsLocalRing R] :
    (IsLocalRing.maximalIdeal (LocalPolyKappa R)).map
        (localPolyOriginModMaxEquiv R).symm.toRingHom ≤
      (IsLocalRing.maximalIdeal (LocalPolyOrigin R)).map
        (Ideal.Quotient.mk (localPolyOriginIdealMax R)) := by
  rw [localPolyOriginModMaxEquiv_max, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap]
  change localPolyOriginModMaxEquiv R ((localPolyOriginModMaxEquiv R).symm x) ∈
    IsLocalRing.maximalIdeal (LocalPolyKappa R)
  rwa [(localPolyOriginModMaxEquiv R).apply_symm_apply]

private lemma henselian_map_comp_eq_id {R S : Type*} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} (f : R →+* S) (g : S →+* R)
    (hf : Ideal.map f I ≤ J) (hg : Ideal.map g J ≤ I) (hfg : g.comp f = RingHom.id R) :
    (TauCeti.Henselization.map g hg).comp (TauCeti.Henselization.map f hf) = RingHom.id _ := by
  rw [← TauCeti.Henselization.map_comp g f hg hf]
  have aux (φ : R →+* R) (hφ : Ideal.map φ I ≤ I) (h : φ = RingHom.id R) :
      TauCeti.Henselization.map φ hφ = RingHom.id _ := by
    subst h
    exact TauCeti.Henselization.map_id
  exact aux (g.comp f) _ hfg

private def ringEquivToHenselizationEquiv {R S : Type*} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} (e : R ≃+* S)
    (hf : Ideal.map e.toRingHom I ≤ J) (hg : Ideal.map e.symm.toRingHom J ≤ I) :
    TauCeti.Henselization.algebra I ≃+* TauCeti.Henselization.algebra J :=
  RingEquiv.ofRingHom
    (TauCeti.Henselization.map e.toRingHom hf)
    (TauCeti.Henselization.map e.symm.toRingHom hg)
    (henselian_map_comp_eq_id e.symm.toRingHom e.toRingHom hg hf
      (RingHom.ext fun x ↦ e.apply_symm_apply x))
    (henselian_map_comp_eq_id e.toRingHom e.symm.toRingHom hf hg
      (RingHom.ext fun x ↦ e.symm_apply_apply x))

private lemma ringEquivToHenselizationEquiv_algebraMap {R S : Type*} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} (e : R ≃+* S)
    (hf : Ideal.map e.toRingHom I ≤ J) (hg : Ideal.map e.symm.toRingHom J ≤ I) (r : R) :
    ringEquivToHenselizationEquiv e hf hg
        (algebraMap R (TauCeti.Henselization.algebra I) r) =
      algebraMap S (TauCeti.Henselization.algebra J) (e r) :=
  TauCeti.Henselization.map_algebraMap e.toRingHom hf r

/-- Canonical ring isomorphism `HenselianPolyOrigin R ⧸ m_R A_H ≃+* HenselianPolyKappa R`. -/
def henselianPolyOriginModMaxEquiv (R : Type u) [CommRing R] [IsLocalRing R] :
    (HenselianPolyOrigin R ⧸ henselianPolyOriginIdealMax R) ≃+* HenselianPolyKappa R :=
  let A := LocalPolyOrigin R
  let Jm := localPolyOriginIdealMax R
  let e1 : (HenselianPolyOrigin R ⧸ henselianPolyOriginIdealMax R) ≃+*
      (HenselianPolyOrigin R ⧸ Jm.map (algebraMap A (HenselianPolyOrigin R))) :=
    Ideal.quotEquivOfEq (henselianPolyOriginIdealMax_eq_map R).symm
  let e2 : (HenselianPolyOrigin R ⧸ Jm.map (algebraMap A (HenselianPolyOrigin R))) ≃+*
      TauCeti.Henselization.algebra ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk Jm)) :=
    TauCeti.Henselization.quotientBaseChangeEquiv (IsLocalRing.maximalIdeal A) Jm
  let e3 :
      TauCeti.Henselization.algebra ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk Jm)) ≃+*
        HenselianPolyKappa R :=
    ringEquivToHenselizationEquiv (localPolyOriginModMaxEquiv R)
      (henselianPolyOriginModMaxEquiv_max_map R).le
      (henselianPolyOriginModMaxEquiv_max_map_symm R)
  e1.trans (e2.trans e3)

/-- `henselianPolyOriginModMaxEquiv R` sends the residue class of `X` to the image of `X` in
`HenselianPolyKappa R`. -/
lemma henselianPolyOriginModMaxEquiv_apply_X (R : Type u) [CommRing R] [IsLocalRing R] :
    henselianPolyOriginModMaxEquiv R
      (Ideal.Quotient.mk (henselianPolyOriginIdealMax R)
        (algebraMap (LocalPolyOrigin R) (HenselianPolyOrigin R)
          (algebraMap (Polynomial R) (LocalPolyOrigin R) Polynomial.X))) =
      algebraMap (LocalPolyKappa R) (HenselianPolyKappa R)
        (algebraMap (Polynomial (IsLocalRing.ResidueField R)) (LocalPolyKappa R) Polynomial.X) := by
  dsimp only [henselianPolyOriginModMaxEquiv]
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply]
  rw [Ideal.quotEquivOfEq_mk, TauCeti.Henselization.quotientBaseChangeEquiv_mk,
    TauCeti.Henselization.map_algebraMap]
  rw [ringEquivToHenselizationEquiv_algebraMap, localPolyOriginModMaxEquiv_apply_X]

/-- The ideal `henselianPolyOriginIdealMax R` is prime in `HenselianPolyOrigin R`. -/
lemma isPrime_henselianPolyOriginIdealMax (R : Type u) [CommRing R] [IsLocalRing R] :
    (henselianPolyOriginIdealMax R).IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  let e := henselianPolyOriginModMaxEquiv R
  have _ : Nontrivial (HenselianPolyOrigin R ⧸ henselianPolyOriginIdealMax R) :=
    e.toRingHom.domain_nontrivial
  have _ : NoZeroDivisors (HenselianPolyOrigin R ⧸ henselianPolyOriginIdealMax R) :=
    ⟨fun {a b} hab ↦ by
      have h1 : e a * e b = 0 := by rw [← map_mul, hab, map_zero]
      rcases mul_eq_zero.mp h1 with h | h
      · exact .inl (e.injective (h.trans (map_zero e).symm))
      · exact .inr (e.injective (h.trans (map_zero e).symm))⟩
  exact NoZeroDivisors.to_isDomain _

end HenselianQuotients

section GaussPrime

/-- The prime ideal `m_R · R[X]` of `R[X]`, consisting of polynomials all of whose coefficients lie
in `m_R`. Over a valuation domain `R`, its localization is a valuation ring. -/
@[expose] def polyGaussPrime (R : Type u) [CommRing R] [IsLocalRing R] : Ideal (Polynomial R) :=
  (IsLocalRing.maximalIdeal R).map Polynomial.C

/-- A polynomial `P : Polynomial R` lies in `polyGaussPrime R` iff every coefficient of `P` lies in
the maximal ideal of `R`. -/
lemma mem_polyGaussPrime_iff {R : Type u} [CommRing R] [IsLocalRing R] (P : Polynomial R) :
    P ∈ polyGaussPrime R ↔ ∀ i : ℕ, P.coeff i ∈ IsLocalRing.maximalIdeal R := by
  let κ := IsLocalRing.ResidueField R
  let red : Polynomial R →+* Polynomial κ := Polynomial.mapRingHom (IsLocalRing.residue R)
  have hker : RingHom.ker red = polyGaussPrime R := by
    apply le_antisymm
    · intro Q hQ
      rw [RingHom.mem_ker] at hQ
      change Polynomial.map (IsLocalRing.residue R) Q = 0 at hQ
      have hcoeff : ∀ i, Q.coeff i ∈ IsLocalRing.maximalIdeal R := fun i ↦ by
        rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map, hQ, Polynomial.coeff_zero]
      rw [Polynomial.as_sum_range_C_mul_X_pow Q]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hcoeff i))
    · rw [polyGaussPrime, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change Polynomial.map (IsLocalRing.residue R) (Polynomial.C r) = 0
      rw [Polynomial.map_C, (IsLocalRing.residue_eq_zero_iff _).mpr hr, Polynomial.C_0]
  rw [← hker, RingHom.mem_ker, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  refine forall_congr' fun i ↦ ?_
  change (Polynomial.map (IsLocalRing.residue R) P).coeff i = 0 ↔ _
  rw [Polynomial.coeff_map, IsLocalRing.residue_eq_zero_iff]

/-- The ideal `polyGaussPrime R` is prime in `Polynomial R`. -/
instance isPrime_polyGaussPrime (R : Type u) [CommRing R] [IsLocalRing R] :
    (polyGaussPrime R).IsPrime := by
  let κ := IsLocalRing.ResidueField R
  let red : Polynomial R →+* Polynomial κ := Polynomial.mapRingHom (IsLocalRing.residue R)
  have hker : RingHom.ker red = polyGaussPrime R := by
    apply le_antisymm
    · intro Q hQ
      rw [RingHom.mem_ker] at hQ
      change Polynomial.map (IsLocalRing.residue R) Q = 0 at hQ
      have hcoeff : ∀ i, Q.coeff i ∈ IsLocalRing.maximalIdeal R := fun i ↦ by
        rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map, hQ, Polynomial.coeff_zero]
      rw [Polynomial.as_sum_range_C_mul_X_pow Q]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hcoeff i))
    · rw [polyGaussPrime, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change Polynomial.map (IsLocalRing.residue R) (Polynomial.C r) = 0
      rw [Polynomial.map_C, (IsLocalRing.residue_eq_zero_iff _).mpr hr, Polynomial.C_0]
  rw [← hker]
  exact RingHom.ker_isPrime red

/-- For any valuation domain `R`, the localization of `R[X]` at `polyGaussPrime R` is a valuation
ring. -/
instance valuationRing_localization_polyGaussPrime (R : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] :
    ValuationRing (Localization.AtPrime (polyGaussPrime R)) := by
  classical
  let V := Localization.AtPrime (polyGaussPrime R)
  have _ : PreValuationRing V := ⟨fun x y ↦ by
    obtain ⟨⟨P, s⟩, rfl⟩ := IsLocalization.mk'_surjective (polyGaussPrime R).primeCompl x
    obtain ⟨⟨Q, t⟩, rfl⟩ := IsLocalization.mk'_surjective (polyGaussPrime R).primeCompl y
    change ∃ c, IsLocalization.mk' V P s * c = IsLocalization.mk' V Q t ∨
      IsLocalization.mk' V Q t * c = IsLocalization.mk' V P s
    by_cases hP0 : P = 0
    · refine ⟨0, .inr ?_⟩; subst hP0; simp
    by_cases hQ0 : Q = 0
    · refine ⟨0, .inl ?_⟩; subst hQ0; simp
    have hsplit : ∀ F : Polynomial R, F ≠ 0 →
        ∃ (iF : ℕ) (F₀ : Polynomial R),
          F = Polynomial.C (F.coeff iF) * F₀ ∧ F₀ ∉ polyGaussPrime R := by
      intro F hF
      have hsupp : F.support.Nonempty := Polynomial.support_nonempty.mpr hF
      obtain ⟨iF, hiF, hiF_dvd⟩ :=
        PaperLib.ValuationRing.exists_dvd_forall_mem F.support hsupp F.coeff
      have hall : ∀ j : ℕ, F.coeff iF ∣ F.coeff j := fun j ↦ by
        by_cases hj : j ∈ F.support
        · exact hiF_dvd j hj
        · rw [Polynomial.notMem_support_iff.mp hj]
          exact dvd_zero _
      choose w hw using hall
      have hwiF : w iF = 1 := by
        apply mul_left_cancel₀ (Polynomial.mem_support_iff.mp hiF)
        rw [← hw iF, mul_one]
      let F₀ : Polynomial R := ∑ j ∈ F.support, Polynomial.monomial j (w j)
      have hF₀_coeff : ∀ j : ℕ, F₀.coeff j = if j ∈ F.support then w j else 0 := fun j ↦ by
        change (Polynomial.lcoeff R j) F₀ = _
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
        rw [Finset.sum_ite_eq']
      refine ⟨iF, F₀, ?_, ?_⟩
      · ext j
        rw [Polynomial.coeff_C_mul, hF₀_coeff j]
        by_cases hj : j ∈ F.support
        · simp only [hj, ↓reduceIte, ← hw j]
        · simp only [hj, ↓reduceIte, mul_zero, Polynomial.notMem_support_iff.mp hj]
      · intro hmem
        have h1 : F₀.coeff iF = 1 := by simp only [hF₀_coeff iF, hiF, ↓reduceIte, hwiF]
        have hmem1 := (mem_polyGaussPrime_iff F₀).mp hmem iF
        rw [h1] at hmem1
        exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ hmem1 isUnit_one)
    obtain ⟨iP, P₀, hPP₀, hP₀_not⟩ := hsplit P hP0
    obtain ⟨iQ, Q₀, hQQ₀, hQ₀_not⟩ := hsplit Q hQ0
    let sP₀ : (polyGaussPrime R).primeCompl := ⟨P₀, hP₀_not⟩
    let sQ₀ : (polyGaussPrime R).primeCompl := ⟨Q₀, hQ₀_not⟩
    rcases ValuationRing.dvd_total (P.coeff iP) (Q.coeff iQ) with ⟨d, hd⟩ | ⟨d, hd⟩
    · refine ⟨IsLocalization.mk' V (Polynomial.C d * Q₀ * s.val) (t * sP₀), .inl ?_⟩
      rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul]
      calc algebraMap (Polynomial R) V (P * (Polynomial.C d * Q₀ * s.val))
          = algebraMap (Polynomial R) V (Q * s.val * P₀) := by
            congr 1; rw [hPP₀, hQQ₀, hd, Polynomial.C_mul]; ring
        _ = (IsLocalization.mk' V Q t * algebraMap (Polynomial R) V t.val) *
              algebraMap (Polynomial R) V s.val * algebraMap (Polynomial R) V P₀ := by
            rw [IsLocalization.mk'_spec V Q t, map_mul, map_mul]
        _ = IsLocalization.mk' V Q t * algebraMap (Polynomial R) V ↑(s * (t * sP₀)) := by
            simp only [Submonoid.coe_mul, map_mul, sP₀]; ring
    · refine ⟨IsLocalization.mk' V (Polynomial.C d * P₀ * t.val) (s * sQ₀), .inr ?_⟩
      rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul]
      calc algebraMap (Polynomial R) V (Q * (Polynomial.C d * P₀ * t.val))
          = algebraMap (Polynomial R) V (P * t.val * Q₀) := by
            congr 1; rw [hPP₀, hQQ₀, hd, Polynomial.C_mul]; ring
        _ = (IsLocalization.mk' V P s * algebraMap (Polynomial R) V s.val) *
              algebraMap (Polynomial R) V t.val * algebraMap (Polynomial R) V Q₀ := by
            rw [IsLocalization.mk'_spec V P s, map_mul, map_mul]
        _ = IsLocalization.mk' V P s * algebraMap (Polynomial R) V ↑(t * (s * sQ₀)) := by
            simp only [Submonoid.coe_mul, map_mul, sQ₀]; ring⟩
  exact ⟨⟩

end GaussPrime

end PaperLib.RingTheory
