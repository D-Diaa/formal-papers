/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ConstExtDivisor
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.FormalTubeLifting
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.PrincipalDivisorSpecialization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth-Model Divisor Reduction and Residue-Disc Specialization over `FormalLaurentCharZero`

This module composes the two-chart good-reduction divisor specialization
`GoodReductionAtlas.divisorSpecHom` (`PrincipalDivisorSpecialization`) with transport along
function-field isomorphisms and constant extensions (`ConstExtDivisor`) to build the
transcendental divisor reduction homomorphism
`laurentDivisorRed : Divisor (FormalLaurentCharZero L) E_K →+ Divisor (FormalLaurentMod ℓ) E_mod`
and prove its forward and reverse residue-disc specialization properties under standard Lean
axioms:

1. **Transport of places and divisors along function-field equivalences**
   (`placeEquivOfRingEquiv`, `divisorEquivOfRingEquiv`, `divisorEquivOfRingEquiv_principal`):
   pushes places and Weil divisors forward along compatible ring equivalences
   `(e_k : k₁ ≃+* k₂, e_E : E₁ ≃+* E₂)`, preserving valuation rings, orders, positivity, and
   principal divisors.
2. **Transcendental divisor reduction `laurentDivisorRed` and `laurentDivisorRedOfGeom`**:
   constructs `red : Divisor (FormalLaurentCharZero L) E_K →+ Divisor (FormalLaurentMod ℓ) E_mod`
   satisfying both `hred_nonneg : ∀ C, 0 ≤ C → 0 ≤ red C` and
   `hred_prin : ∀ u, ∃ u', Divisor.principal _ u' = red (Divisor.principal hFE₀ u)` as required by
   `FormalTubeLifting.coleman_edixhoven_weight_two_of_laurent_kaehler`.
3. **Forward and reverse residue-disc specialization** (`specPlace_eq_of_powerSeriesPoint`,
   `exists_place_of_affPoint`, `exists_constLift_divisor_of_nonspecial`,
   `exists_prime_shift_of_red_constExt`): shows that `W⟦X⟧`-valued points in the residue disc of a
   smooth `W`-point `P_lift` specialize to the corresponding reduced place, constructs horizontal
   constant-lift divisors `B_lift` of degree `g`, and proves conversely that any `W⟦X⟧`-centered
   place specializing to a constant `𝔽̄_ℓ`-place lifted by `P_lift` satisfies both the
   constant-term congruence `mk I (constantCoeff (φ_Q a)) = mk I (P_lift a)` and the `π`-adic
   shift `φ_Q x = C (P_lift x) + π • U_Q` (in particular with `π = ℓ` when `𝔪_W = (ℓ)`).

## References

* M. Deuring, *Reduktion algebraischer Funktionenkörper nach Primdivisoren des Konstantenkörpers*,
  Math. Z. **47** (1942), 643–654.
* R. F. Coleman and B. Edixhoven, *On the semi-simplicity of the `U_p`-operator on modular forms*,
  Math. Ann. **310** (1998), 119–127.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Ch. 3.
-/

public section

open IsLocalRing Polynomial PowerSeries TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.FormalTubeLifting
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open scoped BigOperators IntermediateField TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization

/-! ### 1. Transport of Places and Divisors Along Function-Field Equivalences -/

section FunctionFieldTransport

variable {k₁ E₁ k₂ E₂ : Type*} [Field k₁] [Field E₁] [Algebra k₁ E₁]
  [Field k₂] [Field E₂] [Algebra k₂ E₂]

/-- Pushforward of a place `P : Place k₁ E₁` along a compatible pair of ring equivalences
`(e_k : k₁ ≃+* k₂, e_E : E₁ ≃+* E₂)`. -/
noncomputable def placeMapOfRingEquiv
    (hF₂ : IsFunctionField k₂ E₂)
    (e_k : k₁ ≃+* k₂) (e_E : E₁ ≃+* E₂)
    (hcompat : ∀ c : k₁, e_E (algebraMap k₁ E₁ c) = algebraMap k₂ E₂ (e_k c))
    (P : Place k₁ E₁) : Place k₂ E₂ :=
  Place.ofValuationSubring hF₂
    (A := P.integers.comap e_E.symm.toRingHom)
    (fun c ↦ by
      change e_E.symm (algebraMap k₂ E₂ c) ∈ P.integers
      have h : e_E.symm (algebraMap k₂ E₂ c) = algebraMap k₁ E₁ (e_k.symm c) :=
        e_E.injective (by rw [e_E.apply_symm_apply, hcompat, e_k.apply_symm_apply])
      rw [h]
      exact P.algebraMap_mem_integers _)
    (by
      intro htop
      obtain ⟨t, _ht0, ht⟩ := P.exists_ne_zero_ord_eq 1
      have hinv : e_E t⁻¹ ∈ P.integers.comap e_E.symm.toRingHom := by rw [htop]; trivial
      change e_E.symm (e_E t⁻¹) ∈ P.integers at hinv
      rw [e_E.symm_apply_apply] at hinv
      have hnn := P.mem_integers_iff_ord_nonneg.mp hinv
      rw [P.ord_inv t, ht] at hnn
      omega)

theorem placeMapOfRingEquiv_integers
    (hF₂ : IsFunctionField k₂ E₂)
    (e_k : k₁ ≃+* k₂) (e_E : E₁ ≃+* E₂)
    (hcompat : ∀ c : k₁, e_E (algebraMap k₁ E₁ c) = algebraMap k₂ E₂ (e_k c))
    (P : Place k₁ E₁) :
    (placeMapOfRingEquiv hF₂ e_k e_E hcompat P).integers =
      P.integers.comap e_E.symm.toRingHom :=
  Place.integers_ofValuationSubring hF₂ _ _

theorem mem_integers_placeMapOfRingEquiv_iff
    (hF₂ : IsFunctionField k₂ E₂)
    (e_k : k₁ ≃+* k₂) (e_E : E₁ ≃+* E₂)
    (hcompat : ∀ c : k₁, e_E (algebraMap k₁ E₁ c) = algebraMap k₂ E₂ (e_k c))
    (P : Place k₁ E₁) (x : E₁) :
    e_E x ∈ (placeMapOfRingEquiv hF₂ e_k e_E hcompat P).integers ↔ x ∈ P.integers := by
  rw [placeMapOfRingEquiv_integers]
  change e_E.symm (e_E x) ∈ P.integers ↔ x ∈ P.integers
  rw [e_E.symm_apply_apply]

theorem valuation_lt_one_placeMapOfRingEquiv_iff
    (hF₂ : IsFunctionField k₂ E₂)
    (e_k : k₁ ≃+* k₂) (e_E : E₁ ≃+* E₂)
    (hcompat : ∀ c : k₁, e_E (algebraMap k₁ E₁ c) = algebraMap k₂ E₂ (e_k c))
    (P : Place k₁ E₁) (x : E₁) :
    (placeMapOfRingEquiv hF₂ e_k e_E hcompat P).valuation (e_E x) < 1 ↔
      P.valuation x < 1 := by
  let P' := placeMapOfRingEquiv hF₂ e_k e_E hcompat P
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hex : e_E x ≠ 0 := (map_ne_zero_iff e_E e_E.injective).mpr hx0
  have hiff : ∀ (Q : Place k₁ E₁) {y : E₁}, y ≠ 0 →
      (Q.valuation y < 1 ↔ y⁻¹ ∉ Q.integers) := fun Q {y} hy ↦ by
    rw [Place.mem_integers_iff, map_inv₀, not_le, one_lt_inv₀
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy))]
  have hiff2 : P'.valuation (e_E x) < 1 ↔ (e_E x)⁻¹ ∉ P'.integers := by
    rw [Place.mem_integers_iff, map_inv₀, not_le, one_lt_inv₀
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hex))]
  rw [hiff2, hiff P hx0, ← map_inv₀, mem_integers_placeMapOfRingEquiv_iff]

theorem ord_placeMapOfRingEquiv
    (hF₂ : IsFunctionField k₂ E₂)
    (e_k : k₁ ≃+* k₂) (e_E : E₁ ≃+* E₂)
    (hcompat : ∀ c : k₁, e_E (algebraMap k₁ E₁ c) = algebraMap k₂ E₂ (e_k c))
    (P : Place k₁ E₁) (x : E₁) :
    (placeMapOfRingEquiv hF₂ e_k e_E hcompat P).ord (e_E x) = P.ord x := by
  let P' := placeMapOfRingEquiv hF₂ e_k e_E hcompat P
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero, Place.ord_zero, Place.ord_zero]
  obtain ⟨t, ht0, ht⟩ := P.exists_ne_zero_ord_eq 1
  have het0 : e_E t ≠ 0 := (map_ne_zero_iff e_E e_E.injective).mpr ht0
  have ht_lt : P'.valuation (e_E t) < 1 :=
    (valuation_lt_one_placeMapOfRingEquiv_iff hF₂ e_k e_E hcompat P t).mpr
      ((P.valuation_lt_one_iff_ord_pos ht0).mpr (by omega))
  have ht_pos : 0 < P'.ord (e_E t) := (P'.valuation_lt_one_iff_ord_pos het0).mp ht_lt
  -- Any uniformizer `s` of `P'` satisfies `P'.ord s = 1`, hence `P.ord (e_E.symm s) ≥ 1`, so
  -- `e_E.symm s / t ∈ P.integers`, hence `s / e_E t ∈ P'.integers`, forcing `P'.ord (e_E t) = 1`!
  obtain ⟨s, hs0, hs⟩ := P'.exists_ne_zero_ord_eq 1
  have hes0 : e_E.symm s ≠ 0 := (map_ne_zero_iff e_E.symm e_E.symm.injective).mpr hs0
  have hes_lt : P.valuation (e_E.symm s) < 1 := by
    rw [← valuation_lt_one_placeMapOfRingEquiv_iff hF₂ e_k e_E hcompat P, e_E.apply_symm_apply]
    exact (P'.valuation_lt_one_iff_ord_pos hs0).mpr (by omega)
  have hes_pos : 0 < P.ord (e_E.symm s) := (P.valuation_lt_one_iff_ord_pos hes0).mp hes_lt
  have hdiv_int : e_E.symm s / t ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_div hes0 ht0, ht]; omega
  have hdiv_int' : s / e_E t ∈ P'.integers := by
    have h := (mem_integers_placeMapOfRingEquiv_iff hF₂ e_k e_E hcompat P (e_E.symm s / t)).mpr
      hdiv_int
    rwa [map_div₀, e_E.apply_symm_apply] at h
  have hdiv_nn := P'.mem_integers_iff_ord_nonneg.mp hdiv_int'
  rw [P'.ord_div hs0 het0, hs] at hdiv_nn
  have het_ord : P'.ord (e_E t) = 1 := by omega
  -- Factor `x = u * t ^ (P.ord x)` with `P.ord u = 0`.
  let u : E₁ := x / t ^ P.ord x
  have hu0 : u ≠ 0 := div_ne_zero hx0 (zpow_ne_zero _ ht0)
  have hu_ord : P.ord u = 0 := by
    dsimp only [u]; rw [P.ord_div hx0 (zpow_ne_zero _ ht0), P.ord_zpow, ht, mul_one, sub_self]
  have hu_int : u ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hu_inv_int : u⁻¹ ∈ P.integers :=
    P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv u, hu_ord]; omega)
  have heu_nn : 0 ≤ P'.ord (e_E u) := P'.mem_integers_iff_ord_nonneg.mp
    ((mem_integers_placeMapOfRingEquiv_iff hF₂ e_k e_E hcompat P u).mpr hu_int)
  have heu_inv_nn : 0 ≤ P'.ord (e_E u)⁻¹ := by
    rw [← map_inv₀]
    exact P'.mem_integers_iff_ord_nonneg.mp
      ((mem_integers_placeMapOfRingEquiv_iff hF₂ e_k e_E hcompat P u⁻¹).mpr hu_inv_int)
  have heu0 : e_E u ≠ 0 := (map_ne_zero_iff e_E e_E.injective).mpr hu0
  rw [P'.ord_inv (e_E u)] at heu_inv_nn
  have heu_ord : P'.ord (e_E u) = 0 := by omega
  have hx_eq : x = u * t ^ P.ord x := (div_mul_cancel₀ x (zpow_ne_zero _ ht0)).symm
  have hex_eq : e_E x = e_E u * (e_E t) ^ P.ord x := by
    conv_lhs => rw [hx_eq]
    rw [map_mul, map_zpow₀]
  rw [hex_eq, P'.ord_mul heu0 (zpow_ne_zero _ het0), heu_ord, zero_add, P'.ord_zpow, het_ord,
    mul_one]

/-- Equivalence `Place k₁ E₁ ≃ Place k₂ E₂` induced by compatible ring equivalences `(e_k, e_E)`. -/
noncomputable def placeEquivOfRingEquiv
    (hF₁ : IsFunctionField k₁ E₁) (hF₂ : IsFunctionField k₂ E₂)
    (e_k : k₁ ≃+* k₂) (e_E : E₁ ≃+* E₂)
    (hcompat : ∀ c : k₁, e_E (algebraMap k₁ E₁ c) = algebraMap k₂ E₂ (e_k c)) :
    Place k₁ E₁ ≃ Place k₂ E₂ where
  toFun := placeMapOfRingEquiv hF₂ e_k e_E hcompat
  invFun := placeMapOfRingEquiv hF₁ e_k.symm e_E.symm fun c ↦
    e_E.injective (by rw [e_E.apply_symm_apply, hcompat, e_k.apply_symm_apply])
  left_inv P := by
    apply Place.integers_injective
    ext x
    have h1 := mem_integers_placeMapOfRingEquiv_iff hF₁ e_k.symm e_E.symm
      (fun c ↦ e_E.injective (by rw [e_E.apply_symm_apply, hcompat, e_k.apply_symm_apply]))
      (placeMapOfRingEquiv hF₂ e_k e_E hcompat P) (e_E x)
    rw [e_E.symm_apply_apply] at h1
    exact h1.trans (mem_integers_placeMapOfRingEquiv_iff hF₂ e_k e_E hcompat P x)
  right_inv P := by
    apply Place.integers_injective
    ext y
    have h1 := mem_integers_placeMapOfRingEquiv_iff hF₂ e_k e_E hcompat
      (placeMapOfRingEquiv hF₁ e_k.symm e_E.symm
        (fun c ↦ e_E.injective (by rw [e_E.apply_symm_apply, hcompat, e_k.apply_symm_apply])) P)
      (e_E.symm y)
    rw [e_E.apply_symm_apply] at h1
    rw [h1]
    have h2 := mem_integers_placeMapOfRingEquiv_iff hF₁ e_k.symm e_E.symm
      (fun c ↦ e_E.injective (by rw [e_E.apply_symm_apply, hcompat, e_k.apply_symm_apply])) P y
    exact h2

theorem placeEval_placeMapOfRingEquiv
    (hF₂ : IsFunctionField k₂ E₂)
    (e_k : k₁ ≃+* k₂) (e_E : E₁ ≃+* E₂)
    (hcompat : ∀ c : k₁, e_E (algebraMap k₁ E₁ c) = algebraMap k₂ E₂ (e_k c))
    {P : Place k₁ E₁} (hP : P.degree = 1)
    (hP' : (placeMapOfRingEquiv hF₂ e_k e_E hcompat P).degree = 1)
    {x : E₁} (hx : x ∈ P.integers) :
    placeEval hP'
        ⟨e_E x, (mem_integers_placeMapOfRingEquiv_iff hF₂ e_k e_E hcompat P x).mpr hx⟩ =
      e_k (placeEval hP ⟨x, hx⟩) := by
  rw [placeEval_eq_iff]
  change (placeMapOfRingEquiv hF₂ e_k e_E hcompat P).valuation
    (e_E x - algebraMap k₂ E₂ (e_k (placeEval hP ⟨x, hx⟩))) < 1
  rw [← hcompat, ← map_sub, valuation_lt_one_placeMapOfRingEquiv_iff]
  exact placeEval_sub_valuation_lt_one hP ⟨x, hx⟩

/-- Pushforward of Weil divisors along compatible ring equivalences `(e_k, e_E)`. -/
noncomputable def divisorMapOfRingEquiv
    (hF₂ : IsFunctionField k₂ E₂)
    (e_k : k₁ ≃+* k₂) (e_E : E₁ ≃+* E₂)
    (hcompat : ∀ c : k₁, e_E (algebraMap k₁ E₁ c) = algebraMap k₂ E₂ (e_k c)) :
    Divisor k₁ E₁ →+ Divisor k₂ E₂ :=
  Finsupp.mapDomain.addMonoidHom (placeMapOfRingEquiv hF₂ e_k e_E hcompat)

@[simp]
theorem divisorMapOfRingEquiv_ofPoint
    (hF₂ : IsFunctionField k₂ E₂)
    (e_k : k₁ ≃+* k₂) (e_E : E₁ ≃+* E₂)
    (hcompat : ∀ c : k₁, e_E (algebraMap k₁ E₁ c) = algebraMap k₂ E₂ (e_k c))
    (P : Place k₁ E₁) :
    divisorMapOfRingEquiv hF₂ e_k e_E hcompat (WeilDivisor.ofPoint P) =
      WeilDivisor.ofPoint (placeMapOfRingEquiv hF₂ e_k e_E hcompat P) := by
  classical
  refine WeilDivisor.ext fun Q ↦ ?_
  change (Finsupp.mapDomain (placeMapOfRingEquiv hF₂ e_k e_E hcompat) (WeilDivisor.ofPoint P)) Q =
    (WeilDivisor.ofPoint (placeMapOfRingEquiv hF₂ e_k e_E hcompat P)).coeff Q
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  have hsupp : (WeilDivisor.ofPoint P).support = {P} := by
    ext R; simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
    change (WeilDivisor.ofPoint P).coeff R ≠ 0 ↔ R = P
    by_cases hRP : R = P
    · subst hRP; simp [WeilDivisor.coeff_ofPoint_self]
    · simp [WeilDivisor.coeff_ofPoint_of_ne hRP, hRP]
  rw [hsupp, Finset.sum_singleton]
  change (Finsupp.single (placeMapOfRingEquiv hF₂ e_k e_E hcompat P)
    ((WeilDivisor.ofPoint P).coeff P)) Q = _
  rw [WeilDivisor.coeff_ofPoint_self, Finsupp.single_apply]
  by_cases hQ : placeMapOfRingEquiv hF₂ e_k e_E hcompat P = Q
  · subst hQ; simp [WeilDivisor.coeff_ofPoint_self]
  · simp [hQ, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hQ)]

theorem divisorMapOfRingEquiv_nonneg
    (hF₂ : IsFunctionField k₂ E₂)
    (e_k : k₁ ≃+* k₂) (e_E : E₁ ≃+* E₂)
    (hcompat : ∀ c : k₁, e_E (algebraMap k₁ E₁ c) = algebraMap k₂ E₂ (e_k c))
    {D : Divisor k₁ E₁} (hD : 0 ≤ D) :
    0 ≤ divisorMapOfRingEquiv hF₂ e_k e_E hcompat D := by
  classical
  intro P
  change 0 ≤ (Finsupp.mapDomain (placeMapOfRingEquiv hF₂ e_k e_E hcompat) D) P
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun Q _ ↦ by
    rw [Finsupp.single_apply]; split_ifs; · exact hD Q
    · exact le_rfl

theorem divisorMapOfRingEquiv_principal
    (hF₁ : IsFunctionField k₁ E₁) (hF₂ : IsFunctionField k₂ E₂)
    (e_k : k₁ ≃+* k₂) (e_E : E₁ ≃+* E₂)
    (hcompat : ∀ c : k₁, e_E (algebraMap k₁ E₁ c) = algebraMap k₂ E₂ (e_k c))
    (u : E₁ˣ) :
    Divisor.principal hF₂ (Units.map e_E.toMonoidHom u) =
      divisorMapOfRingEquiv hF₂ e_k e_E hcompat (Divisor.principal hF₁ u) := by
  classical
  let eP := placeEquivOfRingEquiv hF₁ hF₂ e_k e_E hcompat
  refine WeilDivisor.ext fun P' ↦ ?_
  rw [Divisor.coeff_principal]
  change P'.ord (e_E u.1) = (Finsupp.mapDomain eP (Divisor.principal hF₁ u)) P'
  have hmap : (Finsupp.mapDomain eP (Divisor.principal hF₁ u)) P' =
      (Divisor.principal hF₁ u) (eP.symm P') := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    by_cases hm : eP.symm P' ∈ (Divisor.principal hF₁ u).support
    · rw [Finset.sum_eq_single (eP.symm P')]
      · rw [eP.apply_symm_apply, Finsupp.single_eq_same]
      · intro Q _ hQne
        exact Finsupp.single_eq_of_ne fun h ↦
          hQne (eP.injective (h.symm.trans (eP.apply_symm_apply P').symm))
      · intro hnot; exact absurd hm hnot
    · rw [Finsupp.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun Q hQ ↦ Finsupp.single_eq_of_ne fun h ↦ hm ?_
      have hEq : Q = eP.symm P' := eP.injective (h.symm.trans (eP.apply_symm_apply P').symm)
      exact hEq ▸ hQ
  rw [hmap]
  change P'.ord (e_E u.1) = (Divisor.principal hF₁ u).coeff (eP.symm P')
  rw [Divisor.coeff_principal]
  have h1 := ord_placeMapOfRingEquiv hF₂ e_k e_E hcompat (eP.symm P') u.1
  have h2 : placeMapOfRingEquiv hF₂ e_k e_E hcompat (eP.symm P') = P' := eP.apply_symm_apply P'
  rwa [h2] at h1

end FunctionFieldTransport

/-! ### 2. Transcendental Divisor Reduction `laurentDivisorRed` -/

section TranscendentalDivisorReduction

/-- **Transcendental Divisor Reduction (`laurentDivisorRed`)**: given a two-chart good-reduction
model `M` over a valuation subring `V : ValuationSubring (FormalLaurentCharZero L)` and a
compatible identification `(e_res : ResidueField V ≃+* FormalLaurentMod ℓ, e_bar : E_bar ≃+* E_mod)`
with the mod-`ℓ` transcendental curve function field, produces the divisor reduction homomorphism
`Divisor (FormalLaurentCharZero L) E_K →+ Divisor (FormalLaurentMod ℓ) E_mod`. -/
noncomputable def laurentDivisorRed
    {ℓ : ℕ} [Fact ℓ.Prime] {L F₀ F_mod E_bar : Type}
    [Field L] [Field F₀] [Algebra L F₀] [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    {V : ValuationSubring (FormalLaurentCharZero L)}
    {hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    [Field E_bar] [Algebra (ResidueField V) E_bar]
    {hFE_bar : IsFunctionField (ResidueField V) E_bar}
    [Field F_mod] [Algebra (ZMod ℓ) F_mod] [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (M : GoodReductionAtlas V hFE₀ hFE_bar)
    (e_res : ResidueField V ≃+* FormalLaurentMod ℓ)
    (e_bar : E_bar ≃+* FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
    (hcompat : ∀ c : ResidueField V,
      e_bar (algebraMap (ResidueField V) E_bar c) =
        algebraMap (FormalLaurentMod ℓ) _ (e_res c)) :
    Divisor (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) →+
      Divisor (FormalLaurentMod ℓ) (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)) :=
  (divisorMapOfRingEquiv (isFunctionField_fractionRing_tensorProduct hF_mod (FormalLaurentMod ℓ))
    e_res e_bar hcompat).comp M.divisorSpecHom

@[simp]
theorem laurentDivisorRed_ofPoint
    {ℓ : ℕ} [Fact ℓ.Prime] {L F₀ F_mod E_bar : Type}
    [Field L] [Field F₀] [Algebra L F₀] [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    {V : ValuationSubring (FormalLaurentCharZero L)}
    {hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    [Field E_bar] [Algebra (ResidueField V) E_bar]
    {hFE_bar : IsFunctionField (ResidueField V) E_bar}
    [Field F_mod] [Algebra (ZMod ℓ) F_mod] [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (M : GoodReductionAtlas V hFE₀ hFE_bar)
    (e_res : ResidueField V ≃+* FormalLaurentMod ℓ)
    (e_bar : E_bar ≃+* FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
    (hcompat : ∀ c : ResidueField V,
      e_bar (algebraMap (ResidueField V) E_bar c) =
        algebraMap (FormalLaurentMod ℓ) _ (e_res c))
    (Q : Place (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))) :
    laurentDivisorRed hF_mod M e_res e_bar hcompat (WeilDivisor.ofPoint Q) =
      WeilDivisor.ofPoint (placeMapOfRingEquiv
        (isFunctionField_fractionRing_tensorProduct hF_mod (FormalLaurentMod ℓ))
        e_res e_bar hcompat (M.specPlace Q)) := by
  change divisorMapOfRingEquiv _ e_res e_bar hcompat (M.divisorSpecHom (WeilDivisor.ofPoint Q)) = _
  rw [M.divisorSpecHom_ofPoint, divisorMapOfRingEquiv_ofPoint]

theorem laurentDivisorRed_nonneg
    {ℓ : ℕ} [Fact ℓ.Prime] {L F₀ F_mod E_bar : Type}
    [Field L] [Field F₀] [Algebra L F₀] [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    {V : ValuationSubring (FormalLaurentCharZero L)}
    {hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    [Field E_bar] [Algebra (ResidueField V) E_bar]
    {hFE_bar : IsFunctionField (ResidueField V) E_bar}
    [Field F_mod] [Algebra (ZMod ℓ) F_mod] [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (M : GoodReductionAtlas V hFE₀ hFE_bar)
    (e_res : ResidueField V ≃+* FormalLaurentMod ℓ)
    (e_bar : E_bar ≃+* FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
    (hcompat : ∀ c : ResidueField V,
      e_bar (algebraMap (ResidueField V) E_bar c) =
        algebraMap (FormalLaurentMod ℓ) _ (e_res c))
    {C : Divisor (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    (hC : 0 ≤ C) :
    0 ≤ laurentDivisorRed hF_mod M e_res e_bar hcompat C :=
  divisorMapOfRingEquiv_nonneg _ e_res e_bar hcompat (M.divisorSpecHom_nonneg hC)

theorem laurentDivisorRed_principal
    {ℓ : ℕ} [Fact ℓ.Prime] {L F₀ F_mod E_bar : Type}
    [Field L] [Field F₀] [Algebra L F₀] [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    {V : ValuationSubring (FormalLaurentCharZero L)}
    {hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    [Field E_bar] [Algebra (ResidueField V) E_bar]
    {hFE_bar : IsFunctionField (ResidueField V) E_bar}
    [Field F_mod] [Algebra (ZMod ℓ) F_mod] [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (M : GoodReductionAtlas V hFE₀ hFE_bar)
    (e_res : ResidueField V ≃+* FormalLaurentMod ℓ)
    (e_bar : E_bar ≃+* FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
    (hcompat : ∀ c : ResidueField V,
      e_bar (algebraMap (ResidueField V) E_bar c) =
        algebraMap (FormalLaurentMod ℓ) _ (e_res c))
    (u : (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))ˣ) :
    ∃ u' : (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))ˣ,
      Divisor.principal
        (isFunctionField_fractionRing_tensorProduct hF_mod (FormalLaurentMod ℓ)) u' =
        laurentDivisorRed hF_mod M e_res e_bar hcompat (Divisor.principal hFE₀ u) := by
  obtain ⟨u₀, hu₀⟩ := M.divisorSpecHom_principal u
  refine ⟨Units.map e_bar.toMonoidHom u₀, ?_⟩
  change _ = divisorMapOfRingEquiv _ e_res e_bar hcompat
    (M.divisorSpecHom (Divisor.principal hFE₀ u))
  rw [← hu₀, divisorMapOfRingEquiv_principal hFE_bar
    (isFunctionField_fractionRing_tensorProduct hF_mod (FormalLaurentMod ℓ)) e_res e_bar hcompat]

/-- **Geometric-Fiber Variant (`laurentDivisorRedOfGeom`)**: composes `M.divisorSpecHom` with
transport to `GeomFunctionField (ZMod ℓ) F_mod` and `constExtDivisorMapMod`, preserving
nonnegativity and principal divisors. -/
noncomputable def laurentDivisorRedOfGeom
    {ℓ : ℕ} [Fact ℓ.Prime] {L F₀ F_mod E_bar : Type}
    [Field L] [Field F₀] [Algebra L F₀] [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    {V : ValuationSubring (FormalLaurentCharZero L)}
    {hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    [Field E_bar] [Algebra (ResidueField V) E_bar]
    {hFE_bar : IsFunctionField (ResidueField V) E_bar}
    [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    [IsDomain (AlgebraicClosure (ZMod ℓ) ⊗[ZMod ℓ] F_mod)]
    [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (M : GoodReductionAtlas V hFE₀ hFE_bar)
    (e_res : ResidueField V ≃+* AlgebraicClosure (ZMod ℓ))
    (e_bar : E_bar ≃+* FractionRing (AlgebraicClosure (ZMod ℓ) ⊗[ZMod ℓ] F_mod))
    (hcompat : ∀ c : ResidueField V,
      e_bar (algebraMap (ResidueField V) E_bar c) =
        algebraMap (AlgebraicClosure (ZMod ℓ)) _ (e_res c)) :
    Divisor (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) →+
      Divisor (FormalLaurentMod ℓ) (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)) :=
  (constExtDivisorMapMod hF_mod (AlgebraicClosure (ZMod ℓ)) (FormalLaurentMod ℓ)).comp
    ((divisorMapOfRingEquiv
      (isFunctionField_fractionRing_tensorProduct hF_mod (AlgebraicClosure (ZMod ℓ)))
      e_res e_bar hcompat).comp M.divisorSpecHom)

theorem laurentDivisorRedOfGeom_nonneg
    {ℓ : ℕ} [Fact ℓ.Prime] {L F₀ F_mod E_bar : Type}
    [Field L] [Field F₀] [Algebra L F₀] [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    {V : ValuationSubring (FormalLaurentCharZero L)}
    {hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    [Field E_bar] [Algebra (ResidueField V) E_bar]
    {hFE_bar : IsFunctionField (ResidueField V) E_bar}
    [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    [IsDomain (AlgebraicClosure (ZMod ℓ) ⊗[ZMod ℓ] F_mod)]
    [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (M : GoodReductionAtlas V hFE₀ hFE_bar)
    (e_res : ResidueField V ≃+* AlgebraicClosure (ZMod ℓ))
    (e_bar : E_bar ≃+* FractionRing (AlgebraicClosure (ZMod ℓ) ⊗[ZMod ℓ] F_mod))
    (hcompat : ∀ c : ResidueField V,
      e_bar (algebraMap (ResidueField V) E_bar c) =
        algebraMap (AlgebraicClosure (ZMod ℓ)) _ (e_res c))
    {C : Divisor (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    (hC : 0 ≤ C) :
    0 ≤ laurentDivisorRedOfGeom hF_mod M e_res e_bar hcompat C :=
  constExtDivisorMapMod_nonneg hF_mod (AlgebraicClosure (ZMod ℓ)) (FormalLaurentMod ℓ)
    (divisorMapOfRingEquiv_nonneg _ e_res e_bar hcompat (M.divisorSpecHom_nonneg hC))

theorem laurentDivisorRedOfGeom_principal
    {ℓ : ℕ} [Fact ℓ.Prime] {L F₀ F_mod E_bar : Type}
    [Field L] [Field F₀] [Algebra L F₀] [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    {V : ValuationSubring (FormalLaurentCharZero L)}
    {hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    [Field E_bar] [Algebra (ResidueField V) E_bar]
    {hFE_bar : IsFunctionField (ResidueField V) E_bar}
    [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    [IsDomain (AlgebraicClosure (ZMod ℓ) ⊗[ZMod ℓ] F_mod)]
    [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (M : GoodReductionAtlas V hFE₀ hFE_bar)
    (e_res : ResidueField V ≃+* AlgebraicClosure (ZMod ℓ))
    (e_bar : E_bar ≃+* FractionRing (AlgebraicClosure (ZMod ℓ) ⊗[ZMod ℓ] F_mod))
    (hcompat : ∀ c : ResidueField V,
      e_bar (algebraMap (ResidueField V) E_bar c) =
        algebraMap (AlgebraicClosure (ZMod ℓ)) _ (e_res c))
    (u : (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))ˣ) :
    ∃ u' : (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))ˣ,
      Divisor.principal
        (isFunctionField_fractionRing_tensorProduct hF_mod (FormalLaurentMod ℓ)) u' =
        laurentDivisorRedOfGeom hF_mod M e_res e_bar hcompat
          (Divisor.principal hFE₀ u) := by
  obtain ⟨u₀, hu₀⟩ := M.divisorSpecHom_principal u
  obtain ⟨u', hu'⟩ :=
    constExtDivisorMapMod_principal hF_mod (AlgebraicClosure (ZMod ℓ)) (FormalLaurentMod ℓ)
      (Units.map e_bar.toMonoidHom u₀)
  refine ⟨u', ?_⟩
  change _ = constExtDivisorMapMod hF_mod (AlgebraicClosure (ZMod ℓ)) (FormalLaurentMod ℓ)
    (divisorMapOfRingEquiv _ e_res e_bar hcompat (M.divisorSpecHom (Divisor.principal hFE₀ u)))
  rw [← hu₀, ← divisorMapOfRingEquiv_principal hFE_bar
    (isFunctionField_fractionRing_tensorProduct hF_mod (AlgebraicClosure (ZMod ℓ)))
    e_res e_bar hcompat, hu']

end TranscendentalDivisorReduction

/-! ### 3. Forward and Reverse Residue-Disc Specialization -/

section ResidueDiscSpecialization

/-- **Forward Residue-Disc Specialization**: if a degree-1 place `Q` of `E_K` is centered at a
`W⟦X⟧`-valued point `φ_Q : A_mod →ₐ[R] W⟦X⟧` reducing modulo `𝔪_W` to a constant `𝔽̄_ℓ`-point
`P₀`, then `placeMapOfRingEquiv ... (M.specPlace Q)` evaluates every `ι_mod a` to `P₀ a` (and
therefore equals the unique place `P_K` centered at `P₀`). -/
theorem specPlace_eval_of_powerSeriesPoint
    {ℓ : ℕ} [Fact ℓ.Prime] {R W A_mod : Type*} {L F₀ F_mod E_bar : Type}
    [CommRing R] [CommRing W] [IsLocalRing W] [CommRing A_mod]
    [Algebra R W] [Algebra R A_mod]
    [Field L] [Field F₀] [Algebra L F₀] [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    {V : ValuationSubring (FormalLaurentCharZero L)}
    {hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    [Field E_bar] [Algebra (ResidueField V) E_bar]
    {hFE_bar : IsFunctionField (ResidueField V) E_bar}
    [Field F_mod] [Algebra (ZMod ℓ) F_mod] [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (M : GoodReductionAtlas V hFE₀ hFE_bar)
    (e_res : ResidueField V ≃+* FormalLaurentMod ℓ)
    (e_bar : E_bar ≃+* FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
    (hcompat : ∀ c : ResidueField V,
      e_bar (algebraMap (ResidueField V) E_bar c) =
        algebraMap (FormalLaurentMod ℓ) _ (e_res c))
    (φ_W : W →+* L)
    (ι_res : (W ⧸ IsLocalRing.maximalIdeal W) →+* AlgebraicClosure (ZMod ℓ))
    (embL : L⟦X⟧ →+* FormalLaurentCharZero L)
    (hPmem : ∀ P : W⟦X⟧, embL (PowerSeries.map φ_W P) ∈ V)
    (hPred : ∀ (P : W⟦X⟧) (hP : embL (PowerSeries.map φ_W P) ∈ V),
      e_res (IsLocalRing.residue V ⟨_, hP⟩) =
        algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
          (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure (ZMod ℓ))
            (PowerSeries.map (ι_res.comp (IsLocalRing.residue W)) P)))
    (ι_E : A_mod →+* FractionRing (FormalLaurentCharZero L ⊗[L] F₀))
    (ι_mod : A_mod →+* FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
    (hchart_A : ∀ a : A_mod, ι_E a ∈ M.chart0Set)
    (hred_A : ∀ a : A_mod,
      e_bar (M.redMap ⟨ι_E a, M.chart0Set_subset_W_E (hchart_A a)⟩) = ι_mod a)
    (x : A_mod) (hx_eq : ι_E x = M.x)
    (φ_Q : A_mod →ₐ[R] W⟦X⟧)
    (Q : Place (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)))
    (hQ_center : ∀ a : A_mod,
      ∃ haQ : ι_E a ∈ Q.integers,
        placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) ⟨ι_E a, haQ⟩ =
          embL (PowerSeries.map φ_W (φ_Q a))) :
    let hFE_mod := isFunctionField_fractionRing_tensorProduct hF_mod (FormalLaurentMod ℓ)
    let P_spec := placeMapOfRingEquiv hFE_mod e_res e_bar hcompat (M.specPlace Q)
    ∀ a : A_mod, ∃ haP : ι_mod a ∈ P_spec.integers,
      placeEval (P_spec.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_mod)
          ⟨ι_mod a, haP⟩ =
        algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
          (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure (ZMod ℓ))
            (PowerSeries.map (ι_res.comp (IsLocalRing.residue W)) (φ_Q a))) := by
  dsimp only
  let hFE_mod := isFunctionField_fractionRing_tensorProduct hF_mod (FormalLaurentMod ℓ)
  let hQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀
  obtain ⟨hxQ_int, hxQ_ev⟩ := hQ_center x
  have hxQ : M.x ∈ placeCompositeValSubring V hQ := by
    refine ⟨hx_eq ▸ hxQ_int, ?_⟩
    have hsub : (⟨M.x, hx_eq ▸ hxQ_int⟩ : Q.integers) = ⟨ι_E x, hxQ_int⟩ := Subtype.ext hx_eq.symm
    rw [hsub, hxQ_ev]
    exact hPmem (φ_Q x)
  intro a
  have ha_bar : M.redMap ⟨ι_E a, M.chart0Set_subset_W_E (hchart_A a)⟩ ∈ (M.specPlace Q).integers :=
    coe_holomorphyRing_subset_integers (M.specPlace_chart0_mem_integers hxQ)
      (M.redMap_chart0_mem_bar0 (hchart_A a))
  have haP : ι_mod a ∈
      (placeMapOfRingEquiv hFE_mod e_res e_bar hcompat (M.specPlace Q)).integers := by
    rw [← hred_A a]
    exact (mem_integers_placeMapOfRingEquiv_iff hFE_mod e_res e_bar hcompat
      (M.specPlace Q) _).mpr ha_bar
  refine ⟨haP, ?_⟩
  have hsub1 : (⟨ι_mod a, haP⟩ :
        (placeMapOfRingEquiv hFE_mod e_res e_bar hcompat (M.specPlace Q)).integers) =
      ⟨e_bar (M.redMap ⟨ι_E a, M.chart0Set_subset_W_E (hchart_A a)⟩),
        (mem_integers_placeMapOfRingEquiv_iff hFE_mod e_res e_bar hcompat
          (M.specPlace Q) _).mpr ha_bar⟩ := Subtype.ext (hred_A a).symm
  rw [hsub1, placeEval_placeMapOfRingEquiv hFE_mod e_res e_bar hcompat
      (M.place_bar_degree_one (M.specPlace Q)) _ ha_bar,
    M.specPlace_chart0_eval hxQ (hchart_A a)]
  obtain ⟨_haQ_int, haQ_ev⟩ := hQ_center a
  have hsub2 : (⟨placeEval hQ ⟨ι_E a, (M.chart0Set_subset_composite hQ hxQ (hchart_A a)).1⟩,
        (M.chart0Set_subset_composite hQ hxQ (hchart_A a)).2⟩ : V) =
      ⟨embL (PowerSeries.map φ_W (φ_Q a)), hPmem (φ_Q a)⟩ := Subtype.ext haQ_ev
  rw [hsub2, hPred (φ_Q a) (hPmem (φ_Q a))]

/-- **Reverse Residue-Disc Congruence and `π`-Adic Shift**: if a degree-1 place `Q` of `E_K` is
centered at a `W⟦X⟧`-valued point `φ_Q : A_mod →ₐ[R] W⟦X⟧` and its specialization under
`M.specPlace` evaluates every `ι_mod a` to the constant `𝔽̄_ℓ`-value `ι_res (residue W (P_lift a))`
of a `W`-point `P_lift : A_mod →ₐ[R] W`, then:
1. For EVERY `a : A_mod` and EVERY `k : ℕ`,
   `PowerSeries.coeff k (φ_Q a - PowerSeries.C (P_lift a)) ∈ IsLocalRing.maximalIdeal W`;
2. In particular `Ideal.Quotient.mk (maximalIdeal W) (constantCoeff (φ_Q a)) = mk _ (P_lift a)`;
3. If `IsLocalRing.maximalIdeal W = Ideal.span {π}` (for instance `π = (ℓ : W)` when `W` is
   unramified over `(ℓ)`), then for EVERY `a : A_mod` there exists `U_Q : W⟦X⟧` with
   `φ_Q a = PowerSeries.C (P_lift a) + π • U_Q`. -/
theorem exists_prime_shift_of_red_constExt
    {ℓ : ℕ} [Fact ℓ.Prime] {R W A_mod : Type*} {L F₀ F_mod E_bar : Type}
    [CommRing R] [CommRing W] [IsLocalRing W] [CommRing A_mod]
    [Algebra R W] [Algebra R A_mod]
    [Field L] [Field F₀] [Algebra L F₀] [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    {V : ValuationSubring (FormalLaurentCharZero L)}
    {hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))}
    [Field E_bar] [Algebra (ResidueField V) E_bar]
    {hFE_bar : IsFunctionField (ResidueField V) E_bar}
    [Field F_mod] [Algebra (ZMod ℓ) F_mod] [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (M : GoodReductionAtlas V hFE₀ hFE_bar)
    (e_res : ResidueField V ≃+* FormalLaurentMod ℓ)
    (e_bar : E_bar ≃+* FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
    (hcompat : ∀ c : ResidueField V,
      e_bar (algebraMap (ResidueField V) E_bar c) =
        algebraMap (FormalLaurentMod ℓ) _ (e_res c))
    (φ_W : W →+* L)
    (ι_res : (W ⧸ IsLocalRing.maximalIdeal W) →+* AlgebraicClosure (ZMod ℓ))
    (embL : L⟦X⟧ →+* FormalLaurentCharZero L)
    (hPmem : ∀ P : W⟦X⟧, embL (PowerSeries.map φ_W P) ∈ V)
    (hPred : ∀ (P : W⟦X⟧) (hP : embL (PowerSeries.map φ_W P) ∈ V),
      e_res (IsLocalRing.residue V ⟨_, hP⟩) =
        algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
          (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure (ZMod ℓ))
            (PowerSeries.map (ι_res.comp (IsLocalRing.residue W)) P)))
    (ι_E : A_mod →+* FractionRing (FormalLaurentCharZero L ⊗[L] F₀))
    (ι_mod : A_mod →+* FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
    (hchart_A : ∀ a : A_mod, ι_E a ∈ M.chart0Set)
    (hred_A : ∀ a : A_mod,
      e_bar (M.redMap ⟨ι_E a, M.chart0Set_subset_W_E (hchart_A a)⟩) = ι_mod a)
    (x : A_mod) (hx_eq : ι_E x = M.x)
    (P_lift : A_mod →ₐ[R] W) (φ_Q : A_mod →ₐ[R] W⟦X⟧)
    (Q : Place (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)))
    (hQ_center : ∀ a : A_mod,
      ∃ haQ : ι_E a ∈ Q.integers,
        placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) ⟨ι_E a, haQ⟩ =
          embL (PowerSeries.map φ_W (φ_Q a)))
    (hspec_const :
      let hFE_mod := isFunctionField_fractionRing_tensorProduct hF_mod (FormalLaurentMod ℓ)
      let P_spec := placeMapOfRingEquiv hFE_mod e_res e_bar hcompat (M.specPlace Q)
      ∀ (a : A_mod) (haP : ι_mod a ∈ P_spec.integers),
        placeEval (P_spec.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_mod)
            ⟨ι_mod a, haP⟩ =
          algebraMap (AlgebraicClosure (ZMod ℓ)) (FormalLaurentMod ℓ)
            (ι_res (IsLocalRing.residue W (P_lift a)))) :
    (∀ (a : A_mod) (k : ℕ),
      PowerSeries.coeff k (φ_Q a - PowerSeries.C (P_lift a)) ∈ IsLocalRing.maximalIdeal W) ∧
    (∀ a : A_mod,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal W) (PowerSeries.constantCoeff (φ_Q a)) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal W) (P_lift a)) ∧
    (∀ (π : W), IsLocalRing.maximalIdeal W = Ideal.span {π} →
      ∀ a : A_mod, ∃ U_Q : W⟦X⟧, φ_Q a = PowerSeries.C (P_lift a) + π • U_Q) := by
  have hspec_ev := specPlace_eval_of_powerSeriesPoint hF_mod M e_res e_bar hcompat φ_W ι_res embL
    hPmem hPred ι_E ι_mod hchart_A hred_A x hx_eq φ_Q Q hQ_center
  have hcoeff_max : ∀ (a : A_mod) (k : ℕ),
      PowerSeries.coeff k (φ_Q a - PowerSeries.C (P_lift a)) ∈ IsLocalRing.maximalIdeal W := by
    intro a k
    obtain ⟨haP, hev⟩ := hspec_ev a
    have heq := hev.symm.trans (hspec_const a haP)
    have hC : algebraMap (AlgebraicClosure (ZMod ℓ)) (FormalLaurentMod ℓ)
          (ι_res (IsLocalRing.residue W (P_lift a))) =
        algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
          (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure (ZMod ℓ))
            (PowerSeries.C (ι_res (IsLocalRing.residue W (P_lift a))))) := by
      rw [IsScalarTower.algebraMap_apply (AlgebraicClosure (ZMod ℓ))
        (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)]
      rfl
    rw [hC] at heq
    have hL_eq : HahnSeries.ofPowerSeries ℤ (AlgebraicClosure (ZMod ℓ))
          (PowerSeries.map (ι_res.comp (IsLocalRing.residue W)) (φ_Q a)) =
        HahnSeries.ofPowerSeries ℤ (AlgebraicClosure (ZMod ℓ))
          (PowerSeries.C (ι_res (IsLocalRing.residue W (P_lift a)))) :=
      (algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)).injective heq
    have hcoeff_k := congrArg (fun S : LaurentSeries (AlgebraicClosure (ZMod ℓ)) ↦ S.coeff (k : ℤ))
      hL_eq
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_C] at hcoeff_k
    change ι_res (IsLocalRing.residue W (PowerSeries.coeff k (φ_Q a))) = _ at hcoeff_k
    have hres_sub : Ideal.Quotient.mk (IsLocalRing.maximalIdeal W)
        (PowerSeries.coeff k (φ_Q a - PowerSeries.C (P_lift a))) = 0 := by
      let _ : Field (W ⧸ IsLocalRing.maximalIdeal W) :=
        Ideal.Quotient.field (IsLocalRing.maximalIdeal W)
      rw [map_sub, map_sub, PowerSeries.coeff_C]
      apply ι_res.injective
      rw [map_zero, map_sub]
      change ι_res (IsLocalRing.residue W (PowerSeries.coeff k (φ_Q a))) -
        ι_res (Ideal.Quotient.mk (IsLocalRing.maximalIdeal W) (if k = 0 then P_lift a else 0)) = 0
      rw [hcoeff_k]
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact sub_self _
      · simp only [hk, ↓reduceIte, map_zero, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hres_sub
  refine ⟨hcoeff_max, fun a ↦ ?_, fun π hπ a ↦ ?_⟩
  · have h0 := hcoeff_max a 0
    rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C] at h0
    have hmk : Ideal.Quotient.mk (IsLocalRing.maximalIdeal W)
        (PowerSeries.constantCoeff (φ_Q a) - P_lift a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr h0
    rw [map_sub, sub_eq_zero] at hmk
    exact hmk
  · have hdiv : ∀ k : ℕ, ∃ u : W, PowerSeries.coeff k (φ_Q a - PowerSeries.C (P_lift a)) = π * u :=
      fun k ↦ by
        have hk : PowerSeries.coeff k (φ_Q a - PowerSeries.C (P_lift a)) ∈ Ideal.span {π} :=
          hπ ▸ hcoeff_max a k
        exact Ideal.mem_span_singleton.mp hk
    choose u hu using hdiv
    refine ⟨PowerSeries.mk u, ?_⟩
    ext k
    rw [map_add, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mk, ← hu k, map_sub]
    ring

/-- **Constant-Lift Divisor Construction (`B_lift`)**: given a finite set `S₀` of `𝔽̄_ℓ`-places
with constant-extension image `S_K`, lifting each `P₀ ∈ S₀` to a degree-1 place `Q_lift P₀` whose
local coordinate `a_unif (Q_lift P₀)` is horizontally constant (`derK (a_unif _) = 0`) and whose
reduction is `geomPlaceToConstExt ... P₀`, the effective divisor
`B_lift := ∑ P₀ ∈ S₀, ofPoint (Q_lift P₀)` has degree `S₀.card`, constant centers everywhere on its
support, and `red B_lift = ofFinset S_K`. -/
theorem exists_constLift_divisor_of_nonspecial
    {ℓ : ℕ} [Fact ℓ.Prime] {L F₀ F_mod : Type}
    [Field L] [CharZero L] [Field F₀] [Algebra L F₀] [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    [Field F_mod] [Algebra (ZMod ℓ) F_mod] [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    (hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)))
    (a_unif : Place (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) → FormalLaurentCharZero L)
    (red : Divisor (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) →+
      Divisor (FormalLaurentMod ℓ) (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)))
    (S₀ : Finset (Place (AlgebraicClosure (ZMod ℓ))
      (GeomFunctionField (ZMod ℓ) F_mod hF_mod hex_mod)))
    (S_K : Finset (Place (FormalLaurentMod ℓ)
      (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))))
    (hS₀_img : ∀ Q, Q ∈ S_K ↔
      ∃ P₀ ∈ S₀, geomPlaceToConstExt hF_mod hex_mod (FormalLaurentMod ℓ) P₀ = Q)
    (hS₀_card : (S₀.card : ℤ) =
      genus (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)))
    (hlift : ∀ P₀ ∈ S₀,
      ∃ Q : Place (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)),
        formalLaurentCharZeroDeriv L (a_unif Q) = 0 ∧
        red (WeilDivisor.ofPoint Q) =
          WeilDivisor.ofPoint (geomPlaceToConstExt hF_mod hex_mod (FormalLaurentMod ℓ) P₀)) :
    ∃ B_lift : Divisor (FormalLaurentCharZero L)
        (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)),
      Divisor.degree B_lift =
        genus (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) ∧
      (∀ Q ∈ B_lift.support, formalLaurentCharZeroDeriv L (a_unif Q) = 0) ∧
      red B_lift = WeilDivisor.ofFinset S_K := by
  classical
  let B_lift : Divisor (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) :=
    ∑ P₀ ∈ S₀.attach, WeilDivisor.ofPoint (hlift P₀.1 P₀.2).choose
  have hdeg : Divisor.degree B_lift =
      genus (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) := by
    dsimp only [B_lift]
    rw [map_sum]
    have hterm : ∀ P₀ ∈ S₀.attach,
        Divisor.degree (WeilDivisor.ofPoint (hlift P₀.1 P₀.2).choose) = 1 := fun P₀ _ ↦ by
      rw [Divisor.degree_ofPoint,
        (hlift P₀.1 P₀.2).choose.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀]
      norm_cast
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one,
      hS₀_card]
  have hconst : ∀ Q ∈ B_lift.support, formalLaurentCharZeroDeriv L (a_unif Q) = 0 := by
    intro Q hQ
    have hQ_ne : B_lift.coeff Q ≠ 0 := Finsupp.mem_support_iff.mp hQ
    have hex : ∃ P₀ ∈ S₀.attach, (hlift P₀.1 P₀.2).choose = Q := by
      by_contra hnone
      push Not at hnone
      apply hQ_ne
      dsimp only [B_lift]
      have hsum_apply : ∀ (t : Finset {x // x ∈ S₀}),
          (∑ P₀ ∈ t, WeilDivisor.ofPoint (hlift P₀.1 P₀.2).choose).coeff Q =
            ∑ P₀ ∈ t, (WeilDivisor.ofPoint (hlift P₀.1 P₀.2).choose).coeff Q := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, WeilDivisor.coeff_add, ih]
      rw [hsum_apply]
      refine Finset.sum_eq_zero fun P₀ hP₀ ↦ ?_
      exact WeilDivisor.coeff_ofPoint_of_ne (Ne.symm (hnone P₀ hP₀))
    obtain ⟨P₀, _, rfl⟩ := hex
    exact (hlift P₀.1 P₀.2).choose_spec.1
  have hred : red B_lift = WeilDivisor.ofFinset S_K := by
    dsimp only [B_lift]
    rw [map_sum]
    have hterm : ∀ P₀ ∈ S₀.attach,
        red (WeilDivisor.ofPoint (hlift P₀.1 P₀.2).choose) =
          WeilDivisor.ofPoint (geomPlaceToConstExt hF_mod hex_mod (FormalLaurentMod ℓ) P₀.1) :=
      fun P₀ _ ↦ (hlift P₀.1 P₀.2).choose_spec.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_attach S₀
      (fun P₀ ↦ WeilDivisor.ofPoint
        (geomPlaceToConstExt hF_mod hex_mod (FormalLaurentMod ℓ) P₀))]
    have hSK_eq : S_K = S₀.image (geomPlaceToConstExt hF_mod hex_mod (FormalLaurentMod ℓ)) := by
      ext Q; rw [hS₀_img, Finset.mem_image]
    rw [hSK_eq]
    have hofFinset : WeilDivisor.ofFinset
          (S₀.image (geomPlaceToConstExt hF_mod hex_mod (FormalLaurentMod ℓ))) =
        ∑ Q ∈ S₀.image (geomPlaceToConstExt hF_mod hex_mod (FormalLaurentMod ℓ)),
          WeilDivisor.ofPoint Q := by
      refine WeilDivisor.ext fun P ↦ ?_
      rw [WeilDivisor.coeff_ofFinset]
      have hsum_apply : ∀ (t : Finset (Place (FormalLaurentMod ℓ)
            (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)))),
          (∑ Q ∈ t, WeilDivisor.ofPoint Q).coeff P = ∑ Q ∈ t, (WeilDivisor.ofPoint Q).coeff P :=
        fun t ↦ by
          induction t using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, WeilDivisor.coeff_add, ih]
      rw [hsum_apply]
      by_cases hP : P ∈ S₀.image (geomPlaceToConstExt hF_mod hex_mod (FormalLaurentMod ℓ))
      · rw [Finset.sum_eq_single P
          (fun Q _ hQP ↦ WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hQP))
          (fun h ↦ absurd hP h)]
        simp [hP, WeilDivisor.coeff_ofPoint_self]
      · rw [Finset.sum_eq_zero fun Q hQ ↦
          WeilDivisor.coeff_ofPoint_of_ne (fun h : P = Q ↦ hP (h ▸ hQ))]
        simp [hP]
    rw [hofFinset, Finset.sum_image fun P₁ _ P₂ _ h ↦
      geomPlaceToConstExt_injective hF_mod hex_mod (FormalLaurentMod ℓ) h]
  exact ⟨B_lift, hdeg, hconst, hred⟩

/-- **Existence of an Affine Degree-One Place From a Point of a Chart Holomorphy Ring**:
for an algebraically closed field `K`, a transcendental function `x : E`, and any `K`-algebra
homomorphism `ψ : holomorphyRing {Q | x ∈ Q.integers} →ₐ[K] K`, there exists a degree-one place
`Q : Place K E` with `x ∈ Q.integers` such that `placeEval _ y = ψ y` for every `y` in the
holomorphy ring. -/
theorem exists_place_of_holomorphyRing_hom
    {K E : Type*} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
    (hFE : IsFunctionField K E) {x : E} (hx : Transcendental K x)
    (ψ : holomorphyRing ({Q : Place K E | x ∈ Q.integers}) →ₐ[K] K) :
    ∃ Q : Place K E, ∃ hxQ : x ∈ Q.integers,
      ∀ y : holomorphyRing ({Q : Place K E | x ∈ Q.integers}),
        placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
          ⟨y.1, coe_holomorphyRing_subset_integers hxQ y.2⟩ = ψ y := by
  let B := holomorphyRing ({Q : Place K E | x ∈ Q.integers})
  let ψR : B.toSubring →+* K := ψ.toRingHom
  have hψ_surj : Function.Surjective ψR := fun c ↦
    ⟨⟨algebraMap K E c, B.algebraMap_mem c⟩, ψ.commutes c⟩
  have hker_max : (RingHom.ker ψR).IsMaximal := RingHom.ker_isMaximal_of_surjective ψR hψ_surj
  obtain ⟨W_Q, hBW, hker_non⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψR) hker_max.isPrime.ne_top
  have hK_le : ∀ c : K, algebraMap K E c ∈ W_Q := fun c ↦ hBW (B.algebraMap_mem c)
  have hxB : x ∈ B := mem_holomorphyRing_iff.mpr fun _ hQ ↦ hQ
  let α : K := ψ ⟨x, hxB⟩
  let a₀ : B.toSubring := ⟨x, hxB⟩ - ⟨algebraMap K E α, B.algebraMap_mem α⟩
  have ha₀_ker : a₀ ∈ RingHom.ker ψR := by
    rw [RingHom.mem_ker, map_sub]
    change ψ ⟨x, hxB⟩ - ψ (algebraMap K B α) = 0
    have hcomm : ψ (algebraMap K B α) = α := ψ.commutes α
    rw [hcomm, sub_self]
  have ha₀_ne : (a₀ : E) ≠ 0 := fun h0 ↦ by
    have hlin : Polynomial.aeval x (Polynomial.X - Polynomial.C α) = 0 := by
      simpa [a₀, map_sub] using h0
    exact hx ⟨Polynomial.X - Polynomial.C α, Polynomial.X_sub_C_ne_zero α, hlin⟩
  have hWQ_ne_top : W_Q ≠ ⊤ := by
    intro htop
    have hnon : (a₀ : E) ∈ W_Q.nonunits := hker_non ⟨a₀, ha₀_ker, rfl⟩
    rcases W_Q.mem_nonunits_iff_or.mp hnon with h0 | hnot
    · exact ha₀_ne h0
    · exact hnot (by rw [htop]; trivial)
  let Q : Place K E := Place.ofValuationSubring hFE hK_le hWQ_ne_top
  have hxQ : x ∈ Q.integers := by rw [Place.integers_ofValuationSubring]; exact hBW hxB
  refine ⟨Q, hxQ, fun y ↦ ?_⟩
  rw [placeEval_eq_iff]
  let d : B.toSubring := ⟨y.1, y.2⟩ - ⟨algebraMap K E (ψ y), B.algebraMap_mem (ψ y)⟩
  have hd_ker : d ∈ RingHom.ker ψR := by
    rw [RingHom.mem_ker, map_sub]
    change ψ y - ψ (algebraMap K B (ψ y)) = 0
    have hcomm : ψ (algebraMap K B (ψ y)) = ψ y := ψ.commutes (ψ y)
    rw [hcomm, sub_self]
  have hnon : (d : E) ∈ W_Q.nonunits := hker_non ⟨d, hd_ker, rfl⟩
  change Q.valuation (d : E) < 1
  rcases W_Q.mem_nonunits_iff_or.mp hnon with h0 | hnot
  · rw [h0, map_zero]; exact zero_lt_one
  · have hv_le : Q.valuation (d : E) ≤ 1 := by
      rw [← Place.mem_integers_iff, Place.integers_ofValuationSubring]; exact hBW d.2
    refine lt_of_le_of_ne hv_le fun hv1 ↦ hnot ?_
    rw [← Place.integers_ofValuationSubring hFE hK_le hWQ_ne_top, Place.mem_integers_iff,
      map_inv₀, hv1, inv_one]

end ResidueDiscSpecialization

end PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization
