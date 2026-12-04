/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Conductor
public import TauCeti.RingTheory.Japanese

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Permanence of Integral Closure, Power Series Constants, and Conductor Criteria for N-1 Domains

This module develops permanence properties of relative integral closure and relative integral
closedness across arbitrary intersections, polynomial and multivariate polynomial algebras, binary
and indexed products, and formal power series rings, together with conductor criteria for N-1
domains and sharpness counterexamples. All results are proved under standard Lean axioms.

1. **Intersections and polynomials**: Intersections (`⊓`, `⨅`, `sInf`) of integrally closed
   subrings or subalgebras remain integrally closed; `Polynomial.integralClosureAlgEquiv` and
   `MvPolynomial.integralClosureAlgEquiv` identify polynomial integral closures and yield
   `Polynomial.isIntegrallyClosedIn_iff` and `MvPolynomial.isIntegrallyClosedIn_iff` for all `σ`.
2. **Products and infinite-product sharpness**: Complementing `TauCeti.isIntegral_pi_iff` and
   `TauCeti.integralClosurePiAlgEquiv` (in `TauCeti.RingTheory.IntegralClosure.Pi`), we provide
   `isIntegral_prod_iff`, `integralClosureProdAlgEquiv`, `Prod.algebraProd`, `Pi.algebra'`,
   product closedness criteria (`Prod.isIntegrallyClosedIn_iff`, `Prod.isIntegrallyClosed_iff`,
   `Pi.isIntegrallyClosedIn_iff`, `Pi.isIntegrallyClosed_iff`), and the sharpness example
   `Ring.infiniteNilpotentTuple`.
3. **Power series constants**: Extending `PowerSeries.isIntegrallyClosedIn` over fields, `R` is
   integrally closed in `R⟦X⟧` iff `IsReduced R` (`PowerSeries.isIntegrallyClosedIn_iff_isReduced`),
   with explicit witnesses on `ℤ` and `ZMod 4`.
4. **Conductor criteria for N-1 domains**: Every N-1 domain has nonzero conductor in its integral
   closure (`Ring.conductor_ne_bot_of_isN1`), characterizing N-1 among Noetherian domains
   (`Ring.isN1_iff_conductor_ne_bot`), while `Ring.algClosureConstRatSubring` has nonzero conductor
   yet fails `TauCeti.Ring.IsN1` and `IsNoetherianRing`.

## Main definitions

* `Subring.isIntegrallyClosedIn_inf`, `Subring.isIntegrallyClosedIn_iInf`: indexed and binary
  intersections of integrally closed subrings remain integrally closed.
* `Subalgebra.isIntegrallyClosedIn_inf`, `Subalgebra.isIntegrallyClosedIn_iInf`: indexed and binary
  intersections of integrally closed subalgebras remain integrally closed.
* `Polynomial.integralClosureAlgEquiv`, `MvPolynomial.integralClosureAlgEquiv`: canonical algebra
  isomorphisms identifying the integral closure of `R[X]` (resp. `MvPolynomial σ R`) in `S[X]`
  (resp. `MvPolynomial σ S`) with polynomial rings over `integralClosure R S`.
* `integralClosureProdAlgEquiv`: canonical `R`-algebra isomorphism between
  `integralClosure R (A × B)` and `integralClosure R A × integralClosure R B`.
* `Pi.algebra'`, `Prod.algebraProd`: componentwise product algebra structures.
* `Ring.infiniteNilpotentTuple`: infinite tuple with nilpotent coordinates over `ℚ` that is not
  globally integral.
* `Ring.algClosureConstRatSubring`: subring `{f ∈ (AlgebraicClosure ℚ)[X] | f(0) ∈ ℚ}`.

## Main results

* `Subring.isIntegrallyClosedIn_sInf`, `Subalgebra.isIntegrallyClosedIn_sInf`
* `Polynomial.isIntegrallyClosedIn_iff`, `MvPolynomial.isIntegrallyClosedIn_iff`
* `isIntegral_prod_iff`, `Prod.isIntegrallyClosedIn_iff`, `Prod.isIntegrallyClosed_iff`,
  `Pi.isIntegrallyClosedIn_iff`, `Pi.isIntegrallyClosed_iff`
* `Ring.pow_infiniteNilpotentTuple_succ`, `Ring.isNilpotent_infiniteNilpotentTuple`,
  `Ring.isIntegral_infiniteNilpotentTuple_apply`, `Ring.not_isIntegral_infiniteNilpotentTuple`
* `PowerSeries.isIntegrallyClosedIn_iff_isReduced`, `PowerSeries.isIntegrallyClosedIn_of_isReduced`,
  `PowerSeries.isIntegrallyClosedIn_int`, `PowerSeries.not_isIntegrallyClosedIn_zmod_four`
* `AlgEquiv.conductor_eq`, `Ring.conductor_ne_bot_of_isN1`,
  `Ring.conductor_fractionRing_ne_bot_of_isN1`, `Ring.isN1_of_conductor_ne_bot`,
  `Ring.isN1_iff_conductor_ne_bot`, `Ring.isN1_iff_conductor_fractionRing_ne_bot`
* `Ring.isDomain_algClosureConstRatSubring`, `Ring.conductor_algClosureConstRatSubring_ne_bot`,
  `Ring.not_isN1_algClosureConstRatSubring`, `Ring.not_isNoetherianRing_algClosureConstRatSubring`

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*, Addison-Wesley, 1969.
* N. Bourbaki, *Commutative algebra. Chapters 1–7*, Springer-Verlag, 1989.
* C. Huneke and I. Swanson, *Integral closure of ideals, rings, and modules*, Cambridge University
  Press, 2006.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  DOI `10.1017/cbo9781139171762`.

## Tags

integral closure, integrally closed, polynomial ring, power series, conductor, N-1 domain
-/

public section

open scoped nonZeroDivisors Polynomial PowerSeries IntermediateField

/-! ### Arbitrary intersections of integrally closed subrings and subalgebras -/

namespace Subring

variable {S : Type*} [CommRing S]

/-- The binary intersection of two subrings integrally closed in `S` is integrally closed in `S`. -/
scoped instance isIntegrallyClosedIn_inf (A B : Subring S) [hA : IsIntegrallyClosedIn A S]
    [hB : IsIntegrallyClosedIn B S] : IsIntegrallyClosedIn ↥(A ⊓ B) S :=
  Subring.isIntegrallyClosedIn_iff.mpr fun _ hx ↦
    ⟨Subring.isIntegrallyClosedIn_iff.mp hA
        (hx.map_of_comp_eq (Subring.inclusion inf_le_left) (RingHom.id S) rfl),
      Subring.isIntegrallyClosedIn_iff.mp hB
        (hx.map_of_comp_eq (Subring.inclusion inf_le_right) (RingHom.id S) rfl)⟩

/-- Any indexed intersection of subrings each integrally closed in `S` is integrally closed in
`S`. -/
scoped instance isIntegrallyClosedIn_iInf {ι : Sort*} (A : ι → Subring S)
    [hA : ∀ i, IsIntegrallyClosedIn (A i) S] : IsIntegrallyClosedIn ↥(⨅ i, A i) S :=
  Subring.isIntegrallyClosedIn_iff.mpr fun _ hx ↦ Subring.mem_iInf.mpr fun i ↦
    Subring.isIntegrallyClosedIn_iff.mp (hA i)
      (hx.map_of_comp_eq (Subring.inclusion (iInf_le A i)) (RingHom.id S) rfl)

/-- The intersection of any set of subrings each integrally closed in `S` is integrally closed in
`S`. -/
theorem isIntegrallyClosedIn_sInf {s : Set (Subring S)}
    (h : ∀ A ∈ s, IsIntegrallyClosedIn A S) : IsIntegrallyClosedIn ↥(sInf s) S :=
  Subring.isIntegrallyClosedIn_iff.mpr fun _ hx ↦ Subring.mem_sInf.mpr fun A hA ↦
    Subring.isIntegrallyClosedIn_iff.mp (h A hA)
      (hx.map_of_comp_eq (Subring.inclusion (sInf_le hA)) (RingHom.id S) rfl)

end Subring

namespace Subalgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The binary intersection of two `R`-subalgebras integrally closed in `S` is integrally closed in
`S`. -/
scoped instance isIntegrallyClosedIn_inf (A B : Subalgebra R S) [hA : IsIntegrallyClosedIn A S]
    [hB : IsIntegrallyClosedIn B S] : IsIntegrallyClosedIn ↥(A ⊓ B) S :=
  Subring.isIntegrallyClosedIn_iff.mpr fun _ hx ↦
    ⟨Subring.isIntegrallyClosedIn_iff.mp hA
        (hx.map_of_comp_eq (Subalgebra.inclusion inf_le_left).toRingHom (RingHom.id S) rfl),
      Subring.isIntegrallyClosedIn_iff.mp hB
        (hx.map_of_comp_eq (Subalgebra.inclusion inf_le_right).toRingHom (RingHom.id S) rfl)⟩

/-- Any indexed intersection of `R`-subalgebras each integrally closed in `S` is integrally closed
in `S`. -/
scoped instance isIntegrallyClosedIn_iInf {ι : Sort*} (A : ι → Subalgebra R S)
    [hA : ∀ i, IsIntegrallyClosedIn (A i) S] : IsIntegrallyClosedIn ↥(⨅ i, A i) S :=
  Subring.isIntegrallyClosedIn_iff.mpr fun _ hx ↦
    Set.singleton_subset_iff.mp <| Algebra.adjoin_le_iff.mp <|
      le_iInf fun i ↦ Algebra.adjoin_le_iff.mpr <| Set.singleton_subset_iff.mpr <|
        Subring.isIntegrallyClosedIn_iff.mp (hA i)
          (hx.map_of_comp_eq (Subalgebra.inclusion (iInf_le A i)).toRingHom (RingHom.id S) rfl)

/-- The intersection of any set of `R`-subalgebras each integrally closed in `S` is integrally
closed in `S`. -/
theorem isIntegrallyClosedIn_sInf {s : Set (Subalgebra R S)}
    (h : ∀ A ∈ s, IsIntegrallyClosedIn A S) : IsIntegrallyClosedIn ↥(sInf s) S :=
  Subring.isIntegrallyClosedIn_iff.mpr fun _ hx ↦
    Set.singleton_subset_iff.mp <| Algebra.adjoin_le_iff.mp <|
      le_sInf fun A hA ↦ Algebra.adjoin_le_iff.mpr <| Set.singleton_subset_iff.mpr <|
        Subring.isIntegrallyClosedIn_iff.mp (h A hA)
          (hx.map_of_comp_eq (Subalgebra.inclusion (sInf_le hA)).toRingHom (RingHom.id S) rfl)

end Subalgebra

/-! ### Polynomial and multivariate polynomial integral closure equivalences -/

namespace Polynomial

section IntegralClosure

attribute [local instance] Polynomial.algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private lemma coeff_sum_monomial_integralClosure (f : integralClosure R[X] S[X]) (n : ℕ) :
    (∑ k ∈ f.1.support,
        monomial k (⟨f.1.coeff k, Polynomial.isIntegral_iff_isIntegral_coeff.mp f.2 k⟩ :
          integralClosure R S)).coeff n =
      ⟨f.1.coeff n, Polynomial.isIntegral_iff_isIntegral_coeff.mp f.2 n⟩ := by
  classical
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial_apply, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h; · rfl
  · push Not at h; exact Subtype.ext h.symm

variable (R S) in
/-- Canonical `R[X]`-algebra isomorphism between the integral closure of `R[X]` in `S[X]` and the
polynomial ring `(integralClosure R S)[X]` over the integral closure of `R` in `S`. -/
noncomputable def integralClosureAlgEquiv :
    integralClosure R[X] S[X] ≃ₐ[R[X]] (integralClosure R S)[X] :=
  AlgEquiv.symm
    { toFun := fun g ↦ ⟨g.map (integralClosure R S).val.toRingHom,
        Polynomial.isIntegral_iff_isIntegral_coeff.mpr fun n ↦ by
          rw [coeff_map]; exact (g.coeff n).2⟩
      invFun := fun f ↦ ∑ k ∈ f.1.support,
        monomial k ⟨f.1.coeff k, Polynomial.isIntegral_iff_isIntegral_coeff.mp f.2 k⟩
      left_inv := fun g ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
        rw [coeff_sum_monomial_integralClosure]; exact Subtype.ext (coeff_map _ _)
      right_inv := fun f ↦ Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
        change (Polynomial.map (integralClosure R S).val.toRingHom _).coeff n = f.1.coeff n
        rw [coeff_map, coeff_sum_monomial_integralClosure]; rfl
      map_mul' := fun _ _ ↦ Subtype.ext (Polynomial.map_mul _)
      map_add' := fun _ _ ↦ Subtype.ext (Polynomial.map_add _)
      commutes' := fun p ↦ Subtype.ext <| by
        simp only [Subalgebra.coe_algebraMap, Polynomial.algebraMap_def, coe_mapRingHom,
          Polynomial.map_map]; rfl }

/-- Definitional unfolding of `Polynomial.integralClosureAlgEquiv`. -/
theorem integralClosureAlgEquiv_def (f : integralClosure R[X] S[X]) :
    integralClosureAlgEquiv R S f = ∑ k ∈ f.1.support,
      monomial k ⟨f.1.coeff k, Polynomial.isIntegral_iff_isIntegral_coeff.mp f.2 k⟩ := (rfl)

/-- The `n`-th coefficient of `Polynomial.integralClosureAlgEquiv R S f` is `f.1.coeff n` viewed in
`integralClosure R S`. -/
@[simp, grind =]
theorem coeff_integralClosureAlgEquiv_apply (f : integralClosure R[X] S[X]) (n : ℕ) :
    (integralClosureAlgEquiv R S f).coeff n =
      ⟨f.1.coeff n, Polynomial.isIntegral_iff_isIntegral_coeff.mp f.2 n⟩ :=
  coeff_sum_monomial_integralClosure f n

/-- Coercing the `n`-th coefficient of `Polynomial.integralClosureAlgEquiv R S f` to `S` gives
`f.1.coeff n`. -/
theorem coe_coeff_integralClosureAlgEquiv_apply (f : integralClosure R[X] S[X]) (n : ℕ) :
    ((integralClosureAlgEquiv R S f).coeff n : S) = f.1.coeff n := by simp

/-- The inverse of `Polynomial.integralClosureAlgEquiv R S` maps coefficients along the inclusion
`integralClosure R S →+* S`. -/
@[simp, grind =]
theorem coe_integralClosureAlgEquiv_symm_apply (g : (integralClosure R S)[X]) :
    ((integralClosureAlgEquiv R S).symm g : S[X]) = g.map (integralClosure R S).val.toRingHom :=
  (rfl)

/-- For any commutative `R`-algebra `S`, `R[X]` is integrally closed in `S[X]` if and only if `R`
is integrally closed in `S`. -/
protected theorem isIntegrallyClosedIn_iff :
    IsIntegrallyClosedIn R[X] S[X] ↔ IsIntegrallyClosedIn R S := by
  simp only [isIntegrallyClosedIn_iff]
  refine ⟨fun ⟨hinj, hint⟩ ↦ ⟨fun r₁ r₂ hr ↦
      C_injective (hinj (by simp [Polynomial.algebraMap_def, hr])), fun {s} hs ↦ ?_⟩,
    fun ⟨hinj, hint⟩ ↦ ⟨Polynomial.map_injective _ hinj, fun {f} hf ↦
      (lifts_iff_coeff_lifts _).mpr fun n ↦
        hint (Polynomial.isIntegral_iff_isIntegral_coeff.mp hf n)⟩⟩
  have hCs : IsIntegral R[X] (C s : S[X]) := Polynomial.isIntegral_iff_isIntegral_coeff.mpr
    fun n ↦ by rw [coeff_C]; split_ifs; exacts [hs, isIntegral_zero]
  obtain ⟨q, hq⟩ := hint hCs
  exact ⟨q.coeff 0, by simpa [Polynomial.algebraMap_def] using congr_arg (fun p ↦ p.coeff 0) hq⟩

end IntegralClosure

end Polynomial

namespace MvPolynomial

section IntegralClosure

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private lemma coeff_sum_monomial_integralClosure
    (f : integralClosure (MvPolynomial σ R) (MvPolynomial σ S)) (d : σ →₀ ℕ) :
    (∑ m ∈ f.1.support,
        monomial m (⟨f.1.coeff m, MvPolynomial.isIntegral_iff_isIntegral_coeff.mp f.2 m⟩ :
          integralClosure R S)).coeff d =
      ⟨f.1.coeff d, MvPolynomial.isIntegral_iff_isIntegral_coeff.mp f.2 d⟩ := by
  classical
  rw [coeff_sum]; simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h; · rfl
  · push Not at h; exact Subtype.ext h.symm

variable (σ R S) in
/-- Canonical `(MvPolynomial σ R)`-algebra isomorphism between the integral closure of
`MvPolynomial σ R` in `MvPolynomial σ S` and `MvPolynomial σ (integralClosure R S)` for an
arbitrary variable index type `σ`. -/
noncomputable def integralClosureAlgEquiv :
    integralClosure (MvPolynomial σ R) (MvPolynomial σ S) ≃ₐ[MvPolynomial σ R]
      MvPolynomial σ (integralClosure R S) :=
  AlgEquiv.symm
    { toFun := fun g ↦ ⟨MvPolynomial.map (integralClosure R S).val.toRingHom g,
        MvPolynomial.isIntegral_iff_isIntegral_coeff.mpr fun d ↦ by
          rw [coeff_map]; exact (g.coeff d).2⟩
      invFun := fun f ↦ ∑ m ∈ f.1.support,
        monomial m ⟨f.1.coeff m, MvPolynomial.isIntegral_iff_isIntegral_coeff.mp f.2 m⟩
      left_inv := fun g ↦ by
        ext d : 1; rw [coeff_sum_monomial_integralClosure]; exact Subtype.ext (coeff_map _ _ _)
      right_inv := fun f ↦ Subtype.ext <| MvPolynomial.ext _ _ fun d ↦ by
        change (MvPolynomial.map (integralClosure R S).val.toRingHom _).coeff d = f.1.coeff d
        rw [coeff_map, coeff_sum_monomial_integralClosure]; rfl
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun p ↦ Subtype.ext <| by
        simp only [Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_def, MvPolynomial.map_map]
        rfl }

/-- Definitional unfolding of `MvPolynomial.integralClosureAlgEquiv`. -/
theorem integralClosureAlgEquiv_def
    (f : integralClosure (MvPolynomial σ R) (MvPolynomial σ S)) :
    integralClosureAlgEquiv σ R S f = ∑ m ∈ f.1.support,
      monomial m ⟨f.1.coeff m, MvPolynomial.isIntegral_iff_isIntegral_coeff.mp f.2 m⟩ := (rfl)

/-- The `d`-th coefficient of `MvPolynomial.integralClosureAlgEquiv σ R S f` is `f.1.coeff d`
viewed in `integralClosure R S`. -/
@[simp, grind =]
theorem coeff_integralClosureAlgEquiv_apply
    (f : integralClosure (MvPolynomial σ R) (MvPolynomial σ S)) (d : σ →₀ ℕ) :
    (integralClosureAlgEquiv σ R S f).coeff d =
      ⟨f.1.coeff d, MvPolynomial.isIntegral_iff_isIntegral_coeff.mp f.2 d⟩ :=
  coeff_sum_monomial_integralClosure f d

/-- Coercing the `d`-th coefficient of `MvPolynomial.integralClosureAlgEquiv σ R S f` to `S` gives
`f.1.coeff d`. -/
theorem coe_coeff_integralClosureAlgEquiv_apply
    (f : integralClosure (MvPolynomial σ R) (MvPolynomial σ S)) (d : σ →₀ ℕ) :
    ((integralClosureAlgEquiv σ R S f).coeff d : S) = f.1.coeff d := by simp

/-- The inverse of `MvPolynomial.integralClosureAlgEquiv σ R S` maps coefficients along the
inclusion `integralClosure R S →+* S`. -/
@[simp, grind =]
theorem coe_integralClosureAlgEquiv_symm_apply (g : MvPolynomial σ (integralClosure R S)) :
    ((integralClosureAlgEquiv σ R S).symm g : MvPolynomial σ S) =
      MvPolynomial.map (integralClosure R S).val.toRingHom g :=
  (rfl)

/-- For any commutative `R`-algebra `S` and any index type `σ`, `MvPolynomial σ R` is integrally
closed in `MvPolynomial σ S` if and only if `R` is integrally closed in `S`. -/
protected theorem isIntegrallyClosedIn_iff :
    IsIntegrallyClosedIn (MvPolynomial σ R) (MvPolynomial σ S) ↔ IsIntegrallyClosedIn R S := by
  simp only [isIntegrallyClosedIn_iff]
  refine ⟨fun ⟨hinj, hint⟩ ↦ ⟨fun r₁ r₂ hr ↦ ?_, fun {s} hs ↦ ?_⟩,
    fun ⟨hinj, hint⟩ ↦ ⟨MvPolynomial.map_injective _ hinj, fun {f} hf ↦ ?_⟩⟩
  · exact C_injective σ R (hinj (by rw [MvPolynomial.algebraMap_def, map_C, map_C, hr]))
  · have hCs : IsIntegral (MvPolynomial σ R) (C s : MvPolynomial σ S) := by
      classical
      exact MvPolynomial.isIntegral_iff_isIntegral_coeff.mpr fun d ↦ by
        rw [coeff_C]; split_ifs; exacts [hs, isIntegral_zero]
    obtain ⟨q, hq⟩ := hint hCs
    exact ⟨q.coeff 0,
      by simpa [MvPolynomial.algebraMap_def, coeff_map] using congr_arg (fun p ↦ p.coeff 0) hq⟩
  · obtain ⟨q, hq⟩ : f ∈ RingHom.range (MvPolynomial.map (algebraMap R S)) :=
      mem_range_map_iff_coeffs_subset.mpr fun c hc ↦ by
        obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.mp hc
        exact hint (MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hf d)
    exact ⟨q, hq⟩

end IntegralClosure

end MvPolynomial

/-! ### Products of integral closures and infinite-product sharpness -/

section BinaryProdIntegralClosure

/-- A pair `(x.1, x.2)` in a binary product of `R`-algebras is integral over `R` if and only if
both coordinates are integral over `R`. -/
theorem isIntegral_prod_iff {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A]
    [Algebra R B] {x : A × B} :
    IsIntegral R x ↔ IsIntegral R x.1 ∧ IsIntegral R x.2 := by
  refine ⟨fun hx ↦ ⟨hx.map (AlgHom.fst R A B), hx.map (AlgHom.snd R A B)⟩, ?_⟩
  rintro ⟨⟨p, hp, hpa⟩, ⟨q, hq, hqb⟩⟩
  refine ⟨p * q, hp.mul hq, Prod.ext ?_ ?_⟩
  · refine (Polynomial.aeval_algHom_apply (AlgHom.fst R A B) x (p * q)).symm.trans ?_
    rw [map_mul, AlgHom.fst_apply, Polynomial.aeval_def, hpa, zero_mul]; rfl
  · refine (Polynomial.aeval_algHom_apply (AlgHom.snd R A B) x (p * q)).symm.trans ?_
    rw [map_mul, AlgHom.snd_apply, Polynomial.aeval_def x.2 p, Polynomial.aeval_def x.2 q, hqb,
      mul_zero]; rfl

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

variable (R A B) in
/-- Canonical `R`-algebra isomorphism identifying the integral closure of `R` in `A × B` with
`integralClosure R A × integralClosure R B`; see `TauCeti.integralClosurePiAlgEquiv` for the
indexed finite-product counterpart. -/
def integralClosureProdAlgEquiv :
    integralClosure R (A × B) ≃ₐ[R] integralClosure R A × integralClosure R B where
  toFun x := (⟨x.1.1, (isIntegral_prod_iff.mp x.2).1⟩, ⟨x.1.2, (isIntegral_prod_iff.mp x.2).2⟩)
  invFun y := ⟨(y.1.1, y.2.1), isIntegral_prod_iff.mpr ⟨y.1.2, y.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Definitional unfolding of `integralClosureProdAlgEquiv`. -/
theorem integralClosureProdAlgEquiv_def (x : integralClosure R (A × B)) :
    integralClosureProdAlgEquiv R A B x =
      (⟨x.1.1, (isIntegral_prod_iff.mp x.2).1⟩, ⟨x.1.2, (isIntegral_prod_iff.mp x.2).2⟩) := (rfl)

/-- First projection of `integralClosureProdAlgEquiv R A B x`. -/
@[simp, grind =]
theorem fst_integralClosureProdAlgEquiv_apply (x : integralClosure R (A × B)) :
    (integralClosureProdAlgEquiv R A B x).1 = ⟨x.1.1, (isIntegral_prod_iff.mp x.2).1⟩ := (rfl)

/-- Second projection of `integralClosureProdAlgEquiv R A B x`. -/
@[simp, grind =]
theorem snd_integralClosureProdAlgEquiv_apply (x : integralClosure R (A × B)) :
    (integralClosureProdAlgEquiv R A B x).2 = ⟨x.1.2, (isIntegral_prod_iff.mp x.2).2⟩ := (rfl)

/-- Coercing the inverse image `(integralClosureProdAlgEquiv R A B).symm y` to `A × B` yields
`(y.1.1, y.2.1)`. -/
@[simp, grind =]
theorem coe_integralClosureProdAlgEquiv_symm_apply (y : integralClosure R A × integralClosure R B) :
    ((integralClosureProdAlgEquiv R A B).symm y : A × B) = (y.1.1, y.2.1) := (rfl)

end BinaryProdIntegralClosure

namespace Pi

/-- Componentwise `(∀ i, R i)`-algebra structure on `∀ i, A i` compatible with `Pi.smul'`. Defined
as a reducible `def` rather than a global instance to avoid diamonds with `Pi.algebra`. -/
@[expose, instance_reducible]
def algebra' {ι : Type*} (R A : ι → Type*) [∀ i, CommSemiring (R i)] [∀ i, Semiring (A i)]
    [∀ i, Algebra (R i) (A i)] :
    Algebra (∀ i, R i) (∀ i, A i) where
  smul := (· • ·)
  algebraMap := RingHom.pi fun i ↦ (algebraMap (R i) (A i)).comp (Pi.evalRingHom R i)
  commutes' r a := funext fun i ↦ Algebra.commutes (r i) (a i)
  smul_def' r a := funext fun i ↦ Algebra.smul_def (r i) (a i)

/-- Definitional unfolding of the structure map of `Pi.algebra'`. -/
theorem algebra'_def {ι : Type*} (R A : ι → Type*) [∀ i, CommSemiring (R i)] [∀ i, Semiring (A i)]
    [∀ i, Algebra (R i) (A i)] :
    @algebraMap (∀ i, R i) (∀ i, A i) _ _ (Pi.algebra' R A) =
      RingHom.pi fun i ↦ (algebraMap (R i) (A i)).comp (Pi.evalRingHom R i) := rfl

/-- Evaluating the structure map of `Pi.algebra'` at coordinate `i` applies
`algebraMap (R i) (A i)`. -/
@[simp]
theorem algebraMap_algebra'_apply {ι : Type*} {R A : ι → Type*} [∀ i, CommSemiring (R i)]
    [∀ i, Semiring (A i)] [∀ i, Algebra (R i) (A i)] (r : ∀ i, R i) (i : ι) :
    @algebraMap (∀ j, R j) (∀ j, A j) _ _ (Pi.algebra' R A) r i = algebraMap (R i) (A i) (r i) :=
  rfl

section IntegrallyClosed

attribute [local instance] Pi.algebra'

private lemma isIntegral_single_of_isIntegral {ι : Type*} {R A : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, CommRing (A i)] [∀ i, Algebra (R i) (A i)]
    [DecidableEq ι] (i : ι) {a : A i} (P : (R i)[X]) (hPmonic : P.Monic)
    (hP : Polynomial.eval₂ (algebraMap (R i) (A i)) a P = 0) (hd : P.natDegree ≠ 0) :
    IsIntegral (∀ j, R j) (Pi.single i a) := by
  have : Nontrivial (∀ j, R j) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    let instSubR : Subsingleton (R i) := ⟨fun x y ↦ by
      simpa using congr_fun (Subsingleton.elim (Pi.single i x) (Pi.single i y)) i⟩
    exact hd (Subsingleton.elim P 1 ▸ Polynomial.natDegree_one)
  -- Step 1: Lift `P` to a monic polynomial `Q` over `∀ j, R j` supported in coordinate `i`
  let Q : (∀ j, R j)[X] := Polynomial.X ^ P.natDegree +
    ∑ k ∈ Finset.range P.natDegree, Polynomial.C (Pi.single i (P.coeff k)) * Polynomial.X ^ k
  have hQmonic : Q.Monic := (Polynomial.monic_X_pow P.natDegree).add_of_left <| by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe P.natDegree)).mpr fun k hk ↦
        lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k _)
          (Nat.cast_lt.mpr (Finset.mem_range.mp hk)))
  -- Step 2: Check coordinatewise that `Q` vanishes at `Pi.single i a`
  have hQeval : Polynomial.eval₂ (algebraMap (∀ j, R j) (∀ j, A j)) (Pi.single i a) Q = 0 := by
    ext j
    change (Pi.evalRingHom A j) (Polynomial.eval₂ _ _ Q) = 0
    rw [Polynomial.hom_eval₂, show (Pi.evalRingHom A j).comp
        (algebraMap (∀ k, R k) (∀ k, A k)) = (algebraMap (R j) (A j)).comp (Pi.evalRingHom R j)
        from rfl, ← Polynomial.eval₂_map]
    by_cases hij : j = i
    · subst hij
      have hmap : Q.map (Pi.evalRingHom R j) = P := by
        simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Pi.evalRingHom_apply,
          Pi.single_eq_same]
        conv_rhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_range_succ]
        rw [hPmonic.coeff_natDegree, map_one, one_mul, add_comm]
      rw [hmap]
      simpa using hP
    · have hmap : Q.map (Pi.evalRingHom R j) = Polynomial.X ^ P.natDegree := by
        simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Pi.evalRingHom_apply]
        rw [Finset.sum_eq_zero fun x _ ↦ by
          simp only [Pi.single_eq_of_ne hij, Polynomial.C_0, zero_mul], add_zero]
      rw [hmap]
      simpa [Pi.single_eq_of_ne hij] using zero_pow hd
  exact ⟨Q, hQmonic, hQeval⟩

/-- For any indexed family of commutative ring extensions `(R i → A i)`, `∀ i, R i` is integrally
closed in `∀ i, A i` if and only if `R i` is integrally closed in `A i` for every `i`. In
particular, this holds whenever the index type `ι` is finite. -/
protected theorem isIntegrallyClosedIn_iff {ι : Type*} {R A : ι → Type*} [∀ i, CommRing (R i)]
    [∀ i, CommRing (A i)] [∀ i, Algebra (R i) (A i)] :
    IsIntegrallyClosedIn (∀ i, R i) (∀ i, A i) ↔ ∀ i, IsIntegrallyClosedIn (R i) (A i) := by
  classical
  simp only [isIntegrallyClosedIn_iff]
  refine ⟨fun ⟨hinj, hint⟩ i ↦ ⟨fun r₁ r₂ hr ↦ ?_, fun {a} ⟨P, hPmonic, hP⟩ ↦ ?_⟩,
    fun h ↦ ⟨fun r₁ r₂ hr ↦ funext fun i ↦ (h i).1 (congr_fun hr i), fun {x} hx ↦ ?_⟩⟩
  -- Step 1: Forward direction — restrict injectivity and integral closure to coordinate `i`
  · have hsingle : algebraMap (∀ j, R j) (∀ j, A j) (Pi.single i r₁) =
        algebraMap (∀ j, R j) (∀ j, A j) (Pi.single i r₂) :=
      funext fun j ↦ by
        by_cases hij : j = i
        · subst hij; simpa [algebraMap_algebra'_apply] using hr
        · simp [algebraMap_algebra'_apply, hij]
    simpa using congr_fun (hinj hsingle) i
  · by_cases hd : P.natDegree = 0
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hPmonic hd, Polynomial.eval₂_one] at hP
      let instSubA : Subsingleton (A i) := subsingleton_of_zero_eq_one hP.symm
      exact ⟨0, Subsingleton.elim _ _⟩
    · obtain ⟨r, hr⟩ := hint (isIntegral_single_of_isIntegral i P hPmonic hP hd)
      exact ⟨r i, by simpa [algebraMap_algebra'_apply] using congr_fun hr i⟩
  -- Step 2: Backward direction — solve coordinatewise and reassemble the global preimage
  · choose r hr using fun i ↦
      (h i).2 (hx.map_of_comp_eq (Pi.evalRingHom R i) (Pi.evalRingHom A i) rfl)
    exact ⟨r, funext hr⟩

private lemma isFractionRing_pi_fractionRing {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] :
    IsFractionRing (∀ i, R i) (∀ i, FractionRing (R i)) := by
  classical
  have hmem_nzd : ∀ {s : ∀ i, R i}, s ∈ (∀ i, R i)⁰ ↔ ∀ i, s i ∈ (R i)⁰ := fun {s} ↦ by
    simp only [mem_nonZeroDivisors_iff_right]
    refine ⟨fun hs i x hx ↦ ?_, fun hs x hx ↦ funext fun i ↦ hs i (x i) (congr_fun hx i)⟩
    have hmul : Pi.single i x * s = 0 := funext fun j ↦ by
      by_cases hij : j = i; · subst hij; simpa using hx
      · simp [hij]
    simpa using congr_fun (hs (Pi.single i x) hmul) i
  refine
    { map_units := fun ⟨s, hs⟩ ↦ Pi.isUnit_iff.mpr fun i ↦
        IsLocalization.map_units (FractionRing (R i)) ⟨s i, hmem_nzd.mp hs i⟩
      surj := fun z ↦ ?_
      exists_of_eq := fun {x y} hxy ↦ ?_ }
  · choose p hp using fun i ↦ IsLocalization.surj (R i)⁰ (z i)
    exact ⟨(fun i ↦ (p i).1, ⟨fun i ↦ (p i).2.1, hmem_nzd.mpr fun i ↦ (p i).2.2⟩), funext hp⟩
  · choose c hc using fun i ↦
      (IsLocalization.eq_iff_exists (R i)⁰ (FractionRing (R i))).mp (congr_fun hxy i)
    exact ⟨⟨fun i ↦ (c i).1, hmem_nzd.mpr fun i ↦ (c i).2⟩, funext hc⟩

/-- An indexed product `∀ i, R i` of commutative rings is integrally closed in its total ring of
fractions if and only if each factor `R i` is integrally closed. -/
protected theorem isIntegrallyClosed_iff {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] :
    IsIntegrallyClosed (∀ i, R i) ↔ ∀ i, IsIntegrallyClosed (R i) := by
  have instFrac := isFractionRing_pi_fractionRing R
  rw [isIntegrallyClosed_iff_isIntegrallyClosedIn (∀ i, FractionRing (R i)),
    Pi.isIntegrallyClosedIn_iff]

end IntegrallyClosed

end Pi

namespace Prod

/-- Componentwise `(R₁ × R₂)`-algebra structure on `A₁ × A₂` induced by `[Algebra R₁ A₁]` and
`[Algebra R₂ A₂]`. Defined as a reducible `def` rather than a global instance to avoid diamonds with
`Prod.algebra`. -/
@[expose, instance_reducible]
def algebraProd (R₁ R₂ A₁ A₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] [Semiring A₁]
    [Semiring A₂] [Algebra R₁ A₁] [Algebra R₂ A₂] :
    Algebra (R₁ × R₂) (A₁ × A₂) where
  smul r a := (r.1 • a.1, r.2 • a.2)
  algebraMap := (algebraMap R₁ A₁).prodMap (algebraMap R₂ A₂)
  commutes' r a := Prod.ext (Algebra.commutes r.1 a.1) (Algebra.commutes r.2 a.2)
  smul_def' r a := Prod.ext (Algebra.smul_def r.1 a.1) (Algebra.smul_def r.2 a.2)

/-- Definitional unfolding of the structure map of `Prod.algebraProd`. -/
theorem algebraProd_def (R₁ R₂ A₁ A₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] [Semiring A₁]
    [Semiring A₂] [Algebra R₁ A₁] [Algebra R₂ A₂] :
    @algebraMap (R₁ × R₂) (A₁ × A₂) _ _ (Prod.algebraProd R₁ R₂ A₁ A₂) =
      (algebraMap R₁ A₁).prodMap (algebraMap R₂ A₂) := rfl

/-- Evaluating the structure map of `Prod.algebraProd` applies `algebraMap` coordinatewise. -/
@[simp]
theorem algebraMap_algebraProd_apply {R₁ R₂ A₁ A₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    [Semiring A₁] [Semiring A₂] [Algebra R₁ A₁] [Algebra R₂ A₂] (r : R₁ × R₂) :
    @algebraMap (R₁ × R₂) (A₁ × A₂) _ _ (Prod.algebraProd R₁ R₂ A₁ A₂) r =
      (algebraMap R₁ A₁ r.1, algebraMap R₂ A₂ r.2) := rfl

section IntegrallyClosed

attribute [local instance] Prod.algebraProd

private abbrev BoolFam.{u₁, u₂} (R₁ : Type u₁) (R₂ : Type u₂) : Bool → Type (max u₁ u₂)
  | true => ULift.{u₂} R₁
  | false => ULift.{u₁} R₂

private instance instCommRingBoolFam.{u₁, u₂} (R₁ : Type u₁) (R₂ : Type u₂) [CommRing R₁]
    [CommRing R₂] : ∀ b, CommRing (BoolFam R₁ R₂ b)
  | true => inferInstanceAs (CommRing (ULift R₁))
  | false => inferInstanceAs (CommRing (ULift R₂))

private def prodToBoolFam.{u₁, u₂} (R₁ : Type u₁) (R₂ : Type u₂) [CommRing R₁] [CommRing R₂] :
    R₁ × R₂ ≃+* ∀ b, BoolFam R₁ R₂ b where
  toFun r | true => .up r.1 | false => .up r.2
  invFun f := ((f true).down, (f false).down)
  left_inv _ := rfl
  right_inv f := funext fun b ↦ by cases b <;> rfl
  map_mul' _ _ := funext fun b ↦ by cases b <;> rfl
  map_add' _ _ := funext fun b ↦ by cases b <;> rfl

@[instance_reducible]
private def uliftAlgebra.{u₁, u₂, u₃, u₄} {R : Type u₁} {A : Type u₃} [CommRing R] [CommRing A]
    [Algebra R A] : Algebra (ULift.{u₂} R) (ULift.{u₄} A) :=
  ((ULift.ringEquiv : ULift A ≃+* A).symm.toRingHom.comp
    ((algebraMap R A).comp (ULift.ringEquiv : ULift R ≃+* R).toRingHom)).toAlgebra

/-- For commutative ring extensions `R₁ → A₁` and `R₂ → A₂`, `R₁ × R₂` is integrally closed in
`A₁ × A₂` if and only if `R₁` is integrally closed in `A₁` and `R₂` is integrally closed in
`A₂`. -/
protected theorem isIntegrallyClosedIn_iff.{u₁, u₂, u₃, u₄} {R₁ : Type u₁} {R₂ : Type u₂}
    {A₁ : Type u₃} {A₂ : Type u₄} [CommRing R₁] [CommRing R₂] [CommRing A₁] [CommRing A₂]
    [Algebra R₁ A₁] [Algebra R₂ A₂] :
    IsIntegrallyClosedIn (R₁ × R₂) (A₁ × A₂) ↔
      IsIntegrallyClosedIn R₁ A₁ ∧ IsIntegrallyClosedIn R₂ A₂ := by
  let algB : ∀ b, Algebra (BoolFam R₁ R₂ b) (BoolFam A₁ A₂ b)
    | true => uliftAlgebra.{u₁, u₂, u₃, u₄}
    | false => uliftAlgebra.{u₂, u₁, u₄, u₃}
  let instPi : Algebra (∀ b, BoolFam R₁ R₂ b) (∀ b, BoolFam A₁ A₂ b) := Pi.algebra' _ _
  have hpi : IsIntegrallyClosedIn (R₁ × R₂) (A₁ × A₂) ↔
      IsIntegrallyClosedIn (∀ b, BoolFam R₁ R₂ b) (∀ b, BoolFam A₁ A₂ b) :=
    ⟨fun h ↦ h.of_ringEquiv (prodToBoolFam R₁ R₂) (prodToBoolFam A₁ A₂)
        fun _ ↦ funext fun b ↦ by cases b <;> rfl,
      fun h ↦ h.of_ringEquiv (prodToBoolFam R₁ R₂).symm (prodToBoolFam A₁ A₂).symm fun _ ↦ rfl⟩
  have hulift₁ : @IsIntegrallyClosedIn _ _ _ _ (algB true) ↔ IsIntegrallyClosedIn R₁ A₁ :=
    ⟨fun h ↦ h.of_ringEquiv ULift.ringEquiv ULift.ringEquiv fun _ ↦ rfl,
      fun h ↦ h.of_ringEquiv ULift.ringEquiv.symm ULift.ringEquiv.symm fun _ ↦ rfl⟩
  have hulift₂ : @IsIntegrallyClosedIn _ _ _ _ (algB false) ↔ IsIntegrallyClosedIn R₂ A₂ :=
    ⟨fun h ↦ h.of_ringEquiv ULift.ringEquiv ULift.ringEquiv fun _ ↦ rfl,
      fun h ↦ h.of_ringEquiv ULift.ringEquiv.symm ULift.ringEquiv.symm fun _ ↦ rfl⟩
  rw [hpi, Pi.isIntegrallyClosedIn_iff, Bool.forall_bool, hulift₁, hulift₂, and_comm]

/-- A binary product `R₁ × R₂` of commutative rings is integrally closed in its total ring of
fractions if and only if both `R₁` and `R₂` are integrally closed. -/
protected theorem isIntegrallyClosed_iff.{u₁, u₂} {R₁ : Type u₁} {R₂ : Type u₂} [CommRing R₁]
    [CommRing R₂] :
    IsIntegrallyClosed (R₁ × R₂) ↔ IsIntegrallyClosed R₁ ∧ IsIntegrallyClosed R₂ := by
  have heq : IsIntegrallyClosed (R₁ × R₂) ↔ IsIntegrallyClosed (∀ b, BoolFam R₁ R₂ b) :=
    ⟨fun _ ↦ IsIntegrallyClosed.of_equiv (prodToBoolFam R₁ R₂),
      fun _ ↦ IsIntegrallyClosed.of_equiv (prodToBoolFam R₁ R₂).symm⟩
  have hu₁ : IsIntegrallyClosed (ULift.{u₂} R₁) ↔ IsIntegrallyClosed R₁ :=
    ⟨fun _ ↦ IsIntegrallyClosed.of_equiv ULift.ringEquiv,
      fun _ ↦ IsIntegrallyClosed.of_equiv ULift.ringEquiv.symm⟩
  have hu₂ : IsIntegrallyClosed (ULift.{u₁} R₂) ↔ IsIntegrallyClosed R₂ :=
    ⟨fun _ ↦ IsIntegrallyClosed.of_equiv ULift.ringEquiv,
      fun _ ↦ IsIntegrallyClosed.of_equiv ULift.ringEquiv.symm⟩
  rw [heq, Pi.isIntegrallyClosed_iff, Bool.forall_bool]
  exact and_comm.trans (and_congr hu₁ hu₂)

end IntegrallyClosed

end Prod

namespace Ring

/-- The tuple `(X mod X ^ (n + 1))_{n ∈ ℕ}` in the infinite product
`∀ n : ℕ, ℚ[X] ⧸ Ideal.span {X ^ (n + 1)}`, witnessing that coordinatewise integrality does not
imply integrality of an infinite tuple. -/
noncomputable def infiniteNilpotentTuple :
    ∀ n : ℕ, ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ (n + 1)} :=
  fun n ↦ Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℚ[X]) ^ (n + 1)}) Polynomial.X

/-- Definitional unfolding of `Ring.infiniteNilpotentTuple`. -/
theorem infiniteNilpotentTuple_def :
    infiniteNilpotentTuple =
      fun n : ℕ ↦ Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℚ[X]) ^ (n + 1)}) Polynomial.X :=
  (rfl)

/-- Evaluating `Ring.infiniteNilpotentTuple` at `n` yields `X` modulo `(X ^ (n + 1))`. -/
theorem infiniteNilpotentTuple_apply (n : ℕ) :
    infiniteNilpotentTuple n =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℚ[X]) ^ (n + 1)}) Polynomial.X := (rfl)

/-- Coordinate `n` of `Ring.infiniteNilpotentTuple` vanishes at the `(n + 1)`-st power. -/
theorem pow_infiniteNilpotentTuple_succ (n : ℕ) : infiniteNilpotentTuple n ^ (n + 1) = 0 := by
  rw [infiniteNilpotentTuple_apply, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- Every coordinate of `Ring.infiniteNilpotentTuple` is nilpotent. -/
theorem isNilpotent_infiniteNilpotentTuple (n : ℕ) : IsNilpotent (infiniteNilpotentTuple n) :=
  ⟨n + 1, pow_infiniteNilpotentTuple_succ n⟩

/-- Every coordinate of `Ring.infiniteNilpotentTuple` is integral over `ℚ`. -/
theorem isIntegral_infiniteNilpotentTuple_apply (n : ℕ) :
    IsIntegral ℚ (infiniteNilpotentTuple n) :=
  ⟨Polynomial.X ^ (n + 1), Polynomial.monic_X_pow (n + 1), by
    rw [Polynomial.eval₂_X_pow, pow_infiniteNilpotentTuple_succ]⟩

/-- Despite having every coordinate nilpotent and integral over `ℚ`, `Ring.infiniteNilpotentTuple`
is not integral over `ℚ` in `∀ n : ℕ, ℚ[X] ⧸ Ideal.span {X ^ (n + 1)}`. -/
theorem not_isIntegral_infiniteNilpotentTuple : ¬ IsIntegral ℚ infiniteNilpotentTuple := by
  rintro ⟨P, hPmonic, hP⟩
  let d := P.natDegree
  have hd : Polynomial.aeval (infiniteNilpotentTuple d) P = 0 := by
    have heval := Polynomial.aeval_algHom_apply
      (Pi.evalAlgHom ℚ (fun n : ℕ ↦ ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ (n + 1)}) d)
      infiniteNilpotentTuple P
    rwa [Pi.evalAlgHom_apply, Polynomial.aeval_def infiniteNilpotentTuple, hP, map_zero] at heval
  have hmk : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℚ[X]) ^ (d + 1)}) P = 0 := by
    rw [← Polynomial.aeval_X_left_apply P]
    simpa [Ideal.Quotient.mkₐ_eq_mk] using
      (Polynomial.aeval_algHom_apply
        (Ideal.Quotient.mkₐ ℚ (Ideal.span {(Polynomial.X : ℚ[X]) ^ (d + 1)}))
        Polynomial.X P).symm.trans hd
  have hdvd : (Polynomial.X : ℚ[X]) ^ (d + 1) ∣ P :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
  have hle := Polynomial.natDegree_le_of_dvd hdvd hPmonic.ne_zero
  rw [Polynomial.natDegree_X_pow] at hle
  omega

end Ring

/-! ### Constant subring integral closedness in formal power series -/

namespace PowerSeries

/-- For any commutative ring `R`, `R` is integrally closed in the formal power series ring `R⟦X⟧`
(via the constant-series embedding) if and only if `R` is reduced. -/
theorem isIntegrallyClosedIn_iff_isReduced (R : Type*) [CommRing R] :
    IsIntegrallyClosedIn R R⟦X⟧ ↔ IsReduced R := by
  refine ⟨fun h ↦ ⟨fun r ⟨n, hrn⟩ ↦ ?_⟩, fun hred ↦
    isIntegrallyClosedIn_iff.mpr ⟨C_injective, fun {f} hf ↦ ⟨constantCoeff f, ?_⟩⟩⟩
  -- Step 1: Forward direction — test integral closedness on `r * X` for nilpotent `r`
  · rcases eq_or_ne n 0 with rfl | hn
    · let instSubR : Subsingleton R := subsingleton_of_zero_eq_one (pow_zero r ▸ hrn).symm
      exact Subsingleton.elim _ _
    · have hpow : (C r * X : R⟦X⟧) ^ n = 0 := by rw [mul_pow, ← map_pow, hrn, map_zero, zero_mul]
      obtain ⟨s, hs⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow (R := R)
        (Nat.pos_of_ne_zero hn) (hpow ▸ isIntegral_zero)
      exact (by simpa using congr_arg (coeff 1) hs : s * 0 = r).symm.trans (mul_zero s)
  -- Step 2: Backward direction — kill positive-degree coefficients modulo every prime `p`
  · ext m
    rcases eq_or_ne m 0 with rfl | hm; · simp
    simp only [algebraMap_apply, coeff_C, hm, ↓reduceIte]
    refine (IsNilpotent.eq_zero ?_).symm
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    have instPrime : p.IsPrime := hp
    let φ : R →+* FractionRing (R ⧸ p) :=
      (algebraMap (R ⧸ p) (FractionRing (R ⧸ p))).comp (Ideal.Quotient.mk p)
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
      (hf.map_of_comp_eq φ (PowerSeries.map φ) (RingHom.ext fun r ↦ by
        simp only [algebraMap_apply, RingHom.comp_apply, map_C, Algebra.algebraMap_self,
          RingHom.id_apply]))
    have hcm := congr_arg (coeff m) hc
    simp only [algebraMap_apply, coeff_C, hm, ↓reduceIte, coeff_map, φ, RingHom.comp_apply] at hcm
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((injective_iff_map_eq_zero _).mp
      (IsFractionRing.injective (R ⧸ p) (FractionRing (R ⧸ p))) _ hcm.symm)

/-- Every reduced commutative ring `R` is integrally closed in `R⟦X⟧`. -/
theorem isIntegrallyClosedIn_of_isReduced (R : Type*) [CommRing R] [IsReduced R] :
    IsIntegrallyClosedIn R R⟦X⟧ := (isIntegrallyClosedIn_iff_isReduced R).mpr inferInstance

/-- Non-field positive witness: `ℤ` is integrally closed in `ℤ⟦X⟧`. -/
theorem isIntegrallyClosedIn_int : IsIntegrallyClosedIn ℤ ℤ⟦X⟧ :=
  isIntegrallyClosedIn_of_isReduced ℤ

/-- Nontrivial negative witness: `ZMod 4` is not integrally closed in `(ZMod 4)⟦X⟧`. -/
theorem not_isIntegrallyClosedIn_zmod_four : ¬ IsIntegrallyClosedIn (ZMod 4) (ZMod 4)⟦X⟧ := by
  rw [isIntegrallyClosedIn_iff_isReduced]
  intro hred
  have hzero : (2 : ZMod 4) = 0 := IsNilpotent.eq_zero ⟨2, by decide⟩
  revert hzero; decide

end PowerSeries

/-! ### Conductor criterion for N-1 domains and non-Noetherian sharpness -/

/-- Any `R`-algebra isomorphism `B₁ ≃ₐ[R] B₂` preserves the conductor ideal over `R`. -/
theorem AlgEquiv.conductor_eq {R B₁ B₂ : Type*} [CommRing R] [Ring B₁] [Ring B₂] [Algebra R B₁]
    [Algebra R B₂] (e : B₁ ≃ₐ[R] B₂) :
    TauCeti.Algebra.conductor R B₁ = TauCeti.Algebra.conductor R B₂ := by
  ext r
  simp only [TauCeti.Algebra.mem_conductor_iff]
  exact ⟨fun h b₂ ↦ let ⟨c, hc⟩ := h (e.symm b₂); ⟨c, by simpa using congr_arg e hc⟩,
    fun h b₁ ↦ let ⟨c, hc⟩ := h (e b₁); ⟨c, by simpa using congr_arg e.symm hc⟩⟩

namespace Ring

section ConductorCriterion

/-- For any N-1 integral domain `R` and any model `K` of its fraction field, the conductor of `R`
in `integralClosure R K` is nonzero. -/
theorem conductor_ne_bot_of_isN1 {R : Type*} [CommRing R] [IsDomain R] [TauCeti.Ring.IsN1 R]
    (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K] :
    TauCeti.Algebra.conductor R (integralClosure R K) ≠ ⊥ := by
  classical
  obtain ⟨s, hs⟩ := (TauCeti.Ring.IsN1.finite_integralClosure (R := R) K).fg_top
  choose p hp using fun y : integralClosure R K ↦ IsLocalization.surj R⁰ y.1
  let c : R⁰ := ∏ y ∈ s, (p y).2
  have hc_mem : (c : R) ∈ TauCeti.Algebra.conductor R (integralClosure R K) := by
    rw [TauCeti.Algebra.mem_conductor_iff]
    let M : Submodule R (integralClosure R K) :=
      (1 : Submodule R (integralClosure R K)).comap
        (LinearMap.lsmul R (integralClosure R K) (c : R))
    have hsM : (s : Set (integralClosure R K)) ⊆ M := fun y hy ↦ by
      rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_one]
      refine ⟨(∏ z ∈ s.erase y, ((p z).2 : R)) * (p y).1, Subtype.ext ?_⟩
      simp only [Subalgebra.coe_algebraMap, LinearMap.lsmul_apply, Algebra.smul_def,
        Subalgebra.coe_mul]
      have hc_eq : (c : R) = (∏ z ∈ s.erase y, ((p z).2 : R)) * ((p y).2 : R) := by
        simpa [c, mul_comm] using (Finset.mul_prod_erase s (fun z ↦ ((p z).2 : R)) hy).symm
      rw [map_mul, ← hp y, hc_eq, map_mul, mul_assoc, mul_comm _ y.1]
    have htop : M = ⊤ := top_unique (hs ▸ Submodule.span_le.mpr hsM)
    exact fun z ↦ by simpa [M, Submodule.mem_comap, Submodule.mem_one, Algebra.smul_def] using
      (htop ▸ Submodule.mem_top : z ∈ M)
  exact fun hbot ↦ nonZeroDivisors.ne_zero c.2 (Ideal.mem_bot.mp (hbot ▸ hc_mem))

/-- For any N-1 integral domain `R`, the conductor of `R` in `integralClosure R (FractionRing R)`
is nonzero. -/
theorem conductor_fractionRing_ne_bot_of_isN1 (R : Type*) [CommRing R] [IsDomain R]
    [TauCeti.Ring.IsN1 R] :
    TauCeti.Algebra.conductor R (integralClosure R (FractionRing R)) ≠ ⊥ :=
  conductor_ne_bot_of_isN1 (FractionRing R)

/-- A Noetherian integral domain `R` whose conductor in `integralClosure R K` is nonzero is an N-1
domain. -/
theorem isN1_of_conductor_ne_bot {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K]
    (h : TauCeti.Algebra.conductor R (integralClosure R K) ≠ ⊥) : TauCeti.Ring.IsN1 R := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let B := integralClosure R K
  let f : B →ₗ[R] ↥(1 : Submodule R B) :=
    (LinearMap.lsmul R B c).codRestrict (1 : Submodule R B) fun b ↦ by
      rw [Submodule.mem_one]
      simpa [Algebra.smul_def] using TauCeti.Algebra.mem_conductor_iff.mp hc b
  have hfinj : Function.Injective f := fun x y hxy ↦ by
    have hK : algebraMap R K c * x.1 = algebraMap R K c * y.1 := by
      simpa [f, Algebra.smul_def] using congr_arg (fun z : ↥(1 : Submodule R B) ↦ (z.1 : K)) hxy
    obtain ⟨u, hu⟩ := IsLocalization.map_units K (⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩ : R⁰)
    exact Subtype.ext ((Units.mul_right_inj u).mp (hu ▸ hK))
  have instFin1 : Module.Finite R ↥(1 : Submodule R B) := by
    rw [Submodule.one_eq_range]; infer_instance
  have instFinB : Module.Finite R B := Module.Finite.of_injective f hfinj
  exact TauCeti.Ring.IsN1.of_finite_integralClosure K

/-- A Noetherian integral domain `R` is an N-1 domain if and only if the conductor of `R` in
`integralClosure R K` is nonzero, for any model `K` of its fraction field. -/
theorem isN1_iff_conductor_ne_bot {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K] :
    TauCeti.Ring.IsN1 R ↔ TauCeti.Algebra.conductor R (integralClosure R K) ≠ ⊥ :=
  ⟨fun _ ↦ conductor_ne_bot_of_isN1 K, isN1_of_conductor_ne_bot K⟩

/-- A Noetherian integral domain `R` is an N-1 domain if and only if the conductor of `R` in
`integralClosure R (FractionRing R)` is nonzero. -/
theorem isN1_iff_conductor_fractionRing_ne_bot (R : Type*) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] :
    TauCeti.Ring.IsN1 R ↔
      TauCeti.Algebra.conductor R (integralClosure R (FractionRing R)) ≠ ⊥ :=
  isN1_iff_conductor_ne_bot (FractionRing R)

end ConductorCriterion

section NonNoetherianSharpness

/-- The subring `{f ∈ (AlgebraicClosure ℚ)[X] | f.eval 0 ∈ Set.range (algebraMap ℚ _)}` of
polynomials over `AlgebraicClosure ℚ` with rational constant term, witnessing that a non-Noetherian
domain may have nonzero conductor in its integral closure without being an N-1 domain. -/
noncomputable def algClosureConstRatSubring : Subring (AlgebraicClosure ℚ)[X] :=
  (algebraMap ℚ (AlgebraicClosure ℚ)).range.comap (Polynomial.evalRingHom 0)

/-- Definitional unfolding of `Ring.algClosureConstRatSubring`. -/
theorem algClosureConstRatSubring_def :
    algClosureConstRatSubring =
      (algebraMap ℚ (AlgebraicClosure ℚ)).range.comap (Polynomial.evalRingHom 0) := (rfl)

/-- Membership characterization for `Ring.algClosureConstRatSubring`. -/
@[simp, grind =]
theorem mem_algClosureConstRatSubring_iff {f : (AlgebraicClosure ℚ)[X]} :
    f ∈ algClosureConstRatSubring ↔
      f.eval 0 ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := Iff.rfl

/-- `Ring.algClosureConstRatSubring` is an integral domain. -/
theorem isDomain_algClosureConstRatSubring : IsDomain ↥algClosureConstRatSubring := inferInstance

private lemma mul_X_mem_algClosureConstRatSubring (f : (AlgebraicClosure ℚ)[X]) :
    f * Polynomial.X ∈ algClosureConstRatSubring := ⟨0, by simp⟩

private lemma isFractionRing_algClosureConstRatSubring :
    IsFractionRing ↥algClosureConstRatSubring (FractionRing (AlgebraicClosure ℚ)[X]) := by
  let R := ↥algClosureConstRatSubring
  let A := (AlgebraicClosure ℚ)[X]
  let K := FractionRing A
  refine
    { map_units := fun ⟨s, hs⟩ ↦ by
        rw [IsScalarTower.algebraMap_apply R A K]
        exact IsLocalization.map_units K ⟨s.1,
          mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero hs (Subtype.ext h0)⟩
      surj := fun z ↦ by
        obtain ⟨⟨f, g⟩, hfg⟩ := IsLocalization.surj A⁰ z
        have hgX0 : (g.1 * Polynomial.X : A) ≠ 0 :=
          mul_ne_zero (nonZeroDivisors.ne_zero g.2) Polynomial.X_ne_zero
        refine ⟨(⟨f * Polynomial.X, mul_X_mem_algClosureConstRatSubring f⟩,
          ⟨⟨g.1 * Polynomial.X, mul_X_mem_algClosureConstRatSubring g.1⟩,
            mem_nonZeroDivisors_of_ne_zero fun h ↦ hgX0 (congr_arg Subtype.val h)⟩), ?_⟩
        rw [IsScalarTower.algebraMap_apply R A K, IsScalarTower.algebraMap_apply R A K]
        change z * algebraMap A K (g.1 * Polynomial.X) = algebraMap A K (f * Polynomial.X)
        rw [map_mul, map_mul, ← mul_assoc, hfg]
      exists_of_eq := fun {x y} hxy ↦ by
        rw [IsScalarTower.algebraMap_apply R A K, IsScalarTower.algebraMap_apply R A K] at hxy
        exact ⟨1, by simp [Subtype.ext (IsFractionRing.injective A K hxy)]⟩ }

private lemma isIntegral_algClosureConstRatSubring :
    Algebra.IsIntegral ↥algClosureConstRatSubring (AlgebraicClosure ℚ)[X] := by
  let instAlg : Algebra ℚ ↥algClosureConstRatSubring :=
    ((Polynomial.C.comp (algebraMap ℚ (AlgebraicClosure ℚ))).codRestrict
      algClosureConstRatSubring fun q ↦ by simp).toAlgebra
  have instTower : IsScalarTower ℚ ↥algClosureConstRatSubring (AlgebraicClosure ℚ)[X] :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨fun f ↦ Polynomial.induction_on' f (fun _ _ hp hq ↦ hp.add hq) fun n α ↦ ?_⟩
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  exact IsIntegral.mul
    (((Algebra.IsIntegral.isIntegral (R := ℚ) α).map
      (Polynomial.CAlgHom (R := ℚ) (A := AlgebraicClosure ℚ))).tower_top)
    (.pow (isIntegral_algebraMap
      (x := (⟨Polynomial.X, by simp⟩ : ↥algClosureConstRatSubring))) n)

private noncomputable def algClosureConstRatIntegralClosureEquiv :
    (AlgebraicClosure ℚ)[X] ≃ₐ[↥algClosureConstRatSubring]
      integralClosure ↥algClosureConstRatSubring (FractionRing (AlgebraicClosure ℚ)[X]) := by
  have : IsFractionRing ↥algClosureConstRatSubring (FractionRing (AlgebraicClosure ℚ)[X]) :=
    isFractionRing_algClosureConstRatSubring
  have : Algebra.IsIntegral ↥algClosureConstRatSubring (AlgebraicClosure ℚ)[X] :=
    isIntegral_algClosureConstRatSubring
  have : IsIntegralClosure (AlgebraicClosure ℚ)[X] ↥algClosureConstRatSubring
      (FractionRing (AlgebraicClosure ℚ)[X]) :=
    IsIntegralClosure.of_isIntegrallyClosed (AlgebraicClosure ℚ)[X]
      ↥algClosureConstRatSubring (FractionRing (AlgebraicClosure ℚ)[X])
  exact IsIntegralClosure.equiv _ _ (FractionRing (AlgebraicClosure ℚ)[X]) _

/-- The conductor of `Ring.algClosureConstRatSubring` in its integral closure in its fraction field
is nonzero (containing `Polynomial.X`). -/
theorem conductor_algClosureConstRatSubring_ne_bot :
    TauCeti.Algebra.conductor ↥algClosureConstRatSubring
      (integralClosure ↥algClosureConstRatSubring
        (FractionRing ↥algClosureConstRatSubring)) ≠ ⊥ := by
  let R := ↥algClosureConstRatSubring
  have instFrac := isFractionRing_algClosureConstRatSubring
  let e : (AlgebraicClosure ℚ)[X] ≃ₐ[R] integralClosure R (FractionRing R) :=
    algClosureConstRatIntegralClosureEquiv.trans
      (FractionRing.algEquiv R (FractionRing (AlgebraicClosure ℚ)[X])).mapIntegralClosure.symm
  let xR : R := ⟨Polynomial.X, by simp⟩
  have hx0 : xR ≠ 0 := fun h ↦ Polynomial.X_ne_zero (congr_arg Subtype.val h)
  have hx_mem : xR ∈ TauCeti.Algebra.conductor R (integralClosure R (FractionRing R)) := by
    rw [TauCeti.Algebra.mem_conductor_iff]
    intro b
    refine ⟨⟨e.symm b * Polynomial.X, mul_X_mem_algClosureConstRatSubring (e.symm b)⟩,
      e.symm.injective ?_⟩
    rw [map_mul, AlgEquiv.commutes, AlgEquiv.commutes]
    exact mul_comm (e.symm b) Polynomial.X
  exact fun hbot ↦ hx0 (Ideal.mem_bot.mp (hbot ▸ hx_mem))

/-- `Ring.algClosureConstRatSubring` is not an N-1 domain, showing that the Noetherian hypothesis
in `Ring.isN1_iff_conductor_ne_bot` cannot be omitted. -/
theorem not_isN1_algClosureConstRatSubring : ¬ TauCeti.Ring.IsN1 ↥algClosureConstRatSubring := by
  intro hN1
  let R := ↥algClosureConstRatSubring
  let A := (AlgebraicClosure ℚ)[X]
  -- Step 1: Identify `integralClosure R (FractionRing A)` with `A` as a finite `R`-module
  have instFrac := isFractionRing_algClosureConstRatSubring
  have instFinIC : Module.Finite R (integralClosure R (FractionRing A)) :=
    TauCeti.Ring.IsN1.finite_integralClosure (FractionRing A)
  obtain ⟨s, hs⟩ :=
    (Module.Finite.equiv algClosureConstRatIntegralClosureEquiv.symm.toLinearEquiv).fg_top
  -- Step 2: Evaluate at `0` to deduce `AlgebraicClosure ℚ` is finite-dimensional over `ℚ`
  classical
  have hfgQ : (⊤ : Submodule ℚ (AlgebraicClosure ℚ)).FG := by
    refine ⟨s.image (Polynomial.eval 0), le_antisymm le_top fun α _ ↦ ?_⟩
    obtain ⟨μ, -, hμ⟩ := Submodule.mem_span_finset.mp (hs ▸ Submodule.mem_top : Polynomial.C α ∈ _)
    have heval := congr_arg (Polynomial.evalRingHom (0 : AlgebraicClosure ℚ)) hμ.symm
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_C, ← Polynomial.coe_evalRingHom,
      map_sum] at heval
    choose q hq using fun g : A ↦
      (mem_algClosureConstRatSubring_iff.mp (μ g).2 :
        ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = (μ g).1.eval 0)
    rw [heval]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    have hterm : Polynomial.evalRingHom 0 (μ g • g : A) = q g • g.eval 0 := by
      change ((μ g).1 * g).eval 0 = q g • g.eval 0
      rw [Polynomial.eval_mul, ← hq g, Algebra.smul_def]
    exact hterm ▸ Submodule.smul_mem _ (q g)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg)))
  -- Step 3: Contradict unbounded degrees of cyclotomic extensions inside `AlgebraicClosure ℚ`
  have instFinQ : Module.Finite ℚ (AlgebraicClosure ℚ) := Module.finite_def.mpr hfgQ
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (Module.finrank ℚ (AlgebraicClosure ℚ) + 2)
  have hdeg0 : (Polynomial.cyclotomic p ℚ).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]; omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
    (Polynomial.cyclotomic p ℚ) (Polynomial.degree_ne_of_natDegree_ne hdeg0)
  have hmin : minpoly ℚ α = Polynomial.cyclotomic p ℚ :=
    (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hp.pos) hα
      (Polynomial.cyclotomic.monic p ℚ)).symm
  have hle : p - 1 ≤ Module.finrank ℚ (AlgebraicClosure ℚ) := by
    simpa [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hmin,
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hp] using
      Submodule.finrank_le ℚ⟮α⟯.toSubmodule
  omega

/-- `Ring.algClosureConstRatSubring` is not a Noetherian ring. -/
theorem not_isNoetherianRing_algClosureConstRatSubring :
    ¬ IsNoetherianRing ↥algClosureConstRatSubring := fun _ ↦
  not_isN1_algClosureConstRatSubring ((isN1_iff_conductor_fractionRing_ne_bot _).mpr
    conductor_algClosureConstRatSubring_ne_bot)

end NonNoetherianSharpness

end Ring
