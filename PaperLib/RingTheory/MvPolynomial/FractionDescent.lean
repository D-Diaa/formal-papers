/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Fraction-Field Descent and Polynomial Factorization Helpers

This module provides four textbook algebraic results for multivariate and univariate polynomial
rings, proved unconditionally under standard Lean axioms:

1. Linear-retraction descent of multivariate polynomials from an extension of rational function
   fields (`FractionRing (MvPolynomial β E)` to `FractionRing (MvPolynomial β Ω)`).
2. Divisibility of a univariate polynomial over an integral domain by a product of distinct linear
   factors corresponding to roots.
3. Constancy of multivariate polynomial divisors of nonzero constants over an integral domain.
4. Cancellation of nonzero scalar factors in `MvPolynomial.IsHomogeneous`.

## Main results

* `PaperLib.RingTheory.MvPolynomial.mvPoly_descent_of_frac_eq`: if a fraction-field element
  `f : FractionRing (MvPolynomial β E)` maps to a polynomial `P : MvPolynomial β Ω` under a
  compatible homomorphism `φ`, then `f` is already the image of a polynomial `P₀ : MvPolynomial β E`
  mapping to `P`.
* `PaperLib.RingTheory.MvPolynomial.prod_X_sub_C_dvd_of_isRoot`: over an integral domain `F`, if
  `f` is injective on `S` and every `f a` (`a ∈ S`) is a root of `P`, then
  `∏ a ∈ S, (Polynomial.X - Polynomial.C (f a)) ∣ P`.
* `PaperLib.RingTheory.MvPolynomial.exists_eq_C_of_dvd_C`: over an integral domain `R`, any divisor
  of a nonzero constant `C D` in `MvPolynomial β R` is a nonzero constant `C c₀`.
* `PaperLib.RingTheory.MvPolynomial.isHomogeneous_of_C_mul`: over an integral domain `R`, if
  `c ≠ 0` and `C c * p` is homogeneous of degree `d`, then `p` is homogeneous of degree `d`.

## References

* David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, DOI `10.1007/978-1-4612-5350-1`, ISBN `978-0-387-94268-1`.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, 1987, DOI `10.1017/cbo9781139171762`, ISBN `978-0-521-36764-6`.

## Tags

multivariate polynomial, fraction field, descent, homogeneous polynomial, linear factors
-/

public section

open MvPolynomial

namespace PaperLib.RingTheory.MvPolynomial

/-! ### Linear-retraction descent from rational function fields -/

section FractionDescent

/-- Coefficientwise application of an `E`-linear map `π : Ω →ₗ[E] E` to a multivariate polynomial
in `MvPolynomial β Ω`. -/
private noncomputable def mapLinearCoeff {E Ω β : Type*} [CommSemiring E] [CommSemiring Ω]
    [Algebra E Ω] (π : Ω →ₗ[E] E) (Q : MvPolynomial β Ω) : MvPolynomial β E :=
  ∑ d ∈ Q.support, monomial d (π (Q.coeff d))

private lemma coeff_mapLinearCoeff {E Ω β : Type*} [CommSemiring E] [CommSemiring Ω]
    [Algebra E Ω] (π : Ω →ₗ[E] E) (Q : MvPolynomial β Ω) (m : β →₀ ℕ) :
    (mapLinearCoeff π Q).coeff m = π (Q.coeff m) := by
  classical
  unfold mapLinearCoeff
  rw [coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]

private lemma mapLinearCoeff_map {E Ω β : Type*} [CommSemiring E] [CommSemiring Ω]
    [Algebra E Ω] {π : Ω →ₗ[E] E} (hπ : ∀ x : E, π (algebraMap E Ω x) = x)
    (p : MvPolynomial β E) :
    mapLinearCoeff π (MvPolynomial.map (algebraMap E Ω) p) = p := by
  ext m
  rw [coeff_mapLinearCoeff, MvPolynomial.coeff_map, hπ]

private lemma mapLinearCoeff_map_mul {E Ω β : Type*} [CommSemiring E] [CommSemiring Ω]
    [Algebra E Ω] (π : Ω →ₗ[E] E) (p : MvPolynomial β E) (Q : MvPolynomial β Ω) :
    mapLinearCoeff π (MvPolynomial.map (algebraMap E Ω) p * Q) = p * mapLinearCoeff π Q := by
  classical
  ext m
  rw [coeff_mapLinearCoeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  rw [MvPolynomial.coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, coeff_mapLinearCoeff]

/-- **Polynomial descent from an extension of fraction fields**: if
`φ : FractionRing (MvPolynomial β E) →+* FractionRing (MvPolynomial β Ω)` is compatible with
coefficient base change along `algebraMap E Ω`, and `φ f` lies in the polynomial subring
`MvPolynomial β Ω` as the image of `P`, then `f` already descends to a polynomial
`P₀ : MvPolynomial β E` with `MvPolynomial.map (algebraMap E Ω) P₀ = P`. -/
theorem mvPoly_descent_of_frac_eq {E Ω β : Type*} [Field E] [Field Ω] [Algebra E Ω]
    (φ : FractionRing (MvPolynomial β E) →+* FractionRing (MvPolynomial β Ω))
    (hφ : ∀ p : MvPolynomial β E,
      φ (algebraMap (MvPolynomial β E) (FractionRing (MvPolynomial β E)) p) =
        algebraMap (MvPolynomial β Ω) (FractionRing (MvPolynomial β Ω))
          (MvPolynomial.map (algebraMap E Ω) p))
    (f : FractionRing (MvPolynomial β E)) (P : MvPolynomial β Ω)
    (hf : φ f = algebraMap (MvPolynomial β Ω) (FractionRing (MvPolynomial β Ω)) P) :
    ∃ P₀ : MvPolynomial β E,
      f = algebraMap (MvPolynomial β E) (FractionRing (MvPolynomial β E)) P₀ ∧
      MvPolynomial.map (algebraMap E Ω) P₀ = P := by
  -- Step 1: Clear the denominator of `f` in `FractionRing (MvPolynomial β E)`.
  obtain ⟨⟨u, d⟩, hfd⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial β E)) f
  have hd : (d : MvPolynomial β E) ≠ 0 := nonZeroDivisors.ne_zero d.property
  -- Step 2: Transfer `f * d = u` via `φ` to the polynomial identity `map d * P = map u`.
  have hpoly : MvPolynomial.map (algebraMap E Ω) (d : MvPolynomial β E) * P =
      MvPolynomial.map (algebraMap E Ω) u := by
    apply IsFractionRing.injective (MvPolynomial β Ω) (FractionRing (MvPolynomial β Ω))
    rw [map_mul, ← hf, ← hφ d, ← map_mul, mul_comm (algebraMap _ _ _), hfd, hφ u]
  -- Step 3: Choose an `E`-linear retraction `π : Ω →ₗ[E] E` of `algebraMap E Ω`.
  have hinj : Function.Injective (Algebra.linearMap E Ω) :=
    (algebraMap E Ω).injective
  obtain ⟨π, hπ_comp⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  have hπ : ∀ x : E, π (algebraMap E Ω x) = x := fun x ↦ by
    have := LinearMap.congr_fun hπ_comp x
    simpa [Algebra.linearMap_apply] using this
  -- Step 4: Apply `π` coefficientwise to obtain `P₀` with `d * P₀ = u`.
  have hmul : (d : MvPolynomial β E) * mapLinearCoeff π P = u := by
    calc (d : MvPolynomial β E) * mapLinearCoeff π P
        = mapLinearCoeff π (MvPolynomial.map (algebraMap E Ω) (d : MvPolynomial β E) * P) :=
          (mapLinearCoeff_map_mul π (d : MvPolynomial β E) P).symm
      _ = mapLinearCoeff π (MvPolynomial.map (algebraMap E Ω) u) := by rw [hpoly]
      _ = u := mapLinearCoeff_map hπ u
  refine ⟨mapLinearCoeff π P, ?_, ?_⟩
  · have hd_frac : algebraMap (MvPolynomial β E) (FractionRing (MvPolynomial β E))
        (d : MvPolynomial β E) ≠ 0 := by
      intro h0
      exact hd (IsFractionRing.injective (MvPolynomial β E) (FractionRing (MvPolynomial β E))
        (by rw [map_zero]; exact h0))
    apply mul_left_cancel₀ hd_frac
    calc algebraMap (MvPolynomial β E) (FractionRing (MvPolynomial β E)) d * f
        = f * algebraMap (MvPolynomial β E) (FractionRing (MvPolynomial β E)) d := mul_comm _ _
      _ = algebraMap (MvPolynomial β E) (FractionRing (MvPolynomial β E)) u := hfd
      _ = algebraMap (MvPolynomial β E) (FractionRing (MvPolynomial β E))
            ((d : MvPolynomial β E) * mapLinearCoeff π P) := by rw [hmul]
      _ = algebraMap (MvPolynomial β E) (FractionRing (MvPolynomial β E)) d *
            algebraMap (MvPolynomial β E) (FractionRing (MvPolynomial β E))
              (mapLinearCoeff π P) := map_mul _ _ _
  · have hd_map : MvPolynomial.map (algebraMap E Ω) (d : MvPolynomial β E) ≠ 0 := by
      intro h0
      exact hd (MvPolynomial.map_injective (algebraMap E Ω) (algebraMap E Ω).injective
        (by rw [map_zero]; exact h0))
    apply mul_left_cancel₀ hd_map
    rw [← map_mul, hmul, hpoly]

end FractionDescent

/-! ### Divisibility by distinct linear factors -/

section PolynomialFactorization

/-- Over an integral domain `F`, if `f` is injective on a finite set `S` and every `f a` (`a ∈ S`)
is a root of `P : Polynomial F`, then `∏ a ∈ S, (Polynomial.X - Polynomial.C (f a))` divides `P`. -/
theorem prod_X_sub_C_dvd_of_isRoot {F α : Type*} [CommRing F] [IsDomain F] (S : Finset α)
    (f : α → F) (P : Polynomial F) (hinj : Set.InjOn f S)
    (hroot : ∀ a ∈ S, P.IsRoot (f a)) :
    (∏ a ∈ S, (Polynomial.X - Polynomial.C (f a))) ∣ P := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hroot_a : P.IsRoot (f a) := hroot a (Finset.mem_insert_self a S)
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_a
    refine mul_dvd_mul_left _ (ih Q ?_ ?_)
    · exact hinj.mono (by simp)
    · intro b hb
      have hb_ins : b ∈ insert a S := Finset.mem_insert_of_mem hb
      have hne : f b ≠ f a := fun heq ↦ ha (by
        have := hinj hb_ins (Finset.mem_insert_self a S) heq
        rwa [← this])
      have hPb : ((Polynomial.X - Polynomial.C (f a)) * Q).IsRoot (f b) := hroot b hb_ins
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hPb
      exact (mul_eq_zero.mp hPb).resolve_left (sub_ne_zero.mpr hne)

end PolynomialFactorization

/-! ### Constant divisors and scalar homogeneity cancellation -/

section HomogeneousCancellation

private lemma homogeneousComponent_add_mul {R β : Type*} [CommRing R] (c u : MvPolynomial β R) :
    homogeneousComponent (c.totalDegree + u.totalDegree) (c * u) =
      homogeneousComponent c.totalDegree c * homogeneousComponent u.totalDegree u := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : Finsupp.degree m = c.totalDegree + u.totalDegree
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim), MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases hc : c.coeff a = 0
    · simp [hc]
    · by_cases hu : u.coeff b = 0
      · simp [hu]
      · have hle1 : Finsupp.degree a ≤ c.totalDegree := by
          rw [Finsupp.degree_apply]
          exact Finset.le_sup (f := fun s : β →₀ ℕ ↦ s.sum fun _ e ↦ e)
            (MvPolynomial.mem_support_iff.mpr hc)
        have hle2 : Finsupp.degree b ≤ u.totalDegree := by
          rw [Finsupp.degree_apply]
          exact Finset.le_sup (f := fun s : β →₀ ℕ ↦ s.sum fun _ e ↦ e)
            (MvPolynomial.mem_support_iff.mpr hu)
        have hsum : Finsupp.degree a + Finsupp.degree b = c.totalDegree + u.totalDegree := by
          rw [← map_add Finsupp.degree, hab, hm]
        have h1 : Finsupp.degree a = c.totalDegree := by omega
        have h2 : Finsupp.degree b = u.totalDegree := by omega
        simp [h1, h2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]
    have hprod : (homogeneousComponent c.totalDegree c *
        homogeneousComponent u.totalDegree u).IsHomogeneous (c.totalDegree + u.totalDegree) :=
      (homogeneousComponent_isHomogeneous c.totalDegree c).mul
        (homogeneousComponent_isHomogeneous u.totalDegree u)
    exact (hprod.coeff_eq_zero hm).symm

/-- Over an integral domain `R`, every divisor of a nonzero constant `C D` in `MvPolynomial β R`
is itself a nonzero constant `C c₀`. -/
theorem exists_eq_C_of_dvd_C {R β : Type*} [CommRing R] [IsDomain R] {c : MvPolynomial β R}
    {D : R} (hD : D ≠ 0) (hdvd : c ∣ C D) :
    ∃ c₀ : R, c₀ ≠ 0 ∧ c = C c₀ := by
  classical
  obtain ⟨u, hu⟩ := hdvd
  have hCD : (C D : MvPolynomial β R) ≠ 0 := by
    intro h0
    exact hD (C_injective β R (by rw [map_zero]; exact h0))
  have hc : c ≠ 0 := fun h0 ↦ hCD (by rw [hu, h0, zero_mul])
  have hu_ne : u ≠ 0 := fun h0 ↦ hCD (by rw [hu, h0, mul_zero])
  have htop_ne : homogeneousComponent (c.totalDegree + u.totalDegree) (c * u) ≠ 0 := by
    rw [homogeneousComponent_add_mul]
    exact mul_ne_zero (MvPolynomial.homogeneousComponent_totalDegree_ne_zero c hc)
      (MvPolynomial.homogeneousComponent_totalDegree_ne_zero u hu_ne)
  have hdeg_zero : c.totalDegree + u.totalDegree = 0 := by
    by_contra hne
    rw [← hu] at htop_ne
    have hzero : homogeneousComponent (c.totalDegree + u.totalDegree) (C D : MvPolynomial β R) =
        0 := by
      ext m
      rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with hm
      · rw [coeff_C]
        split_ifs with hm0
        · exfalso
          subst hm0
          exact hne (by simpa using hm.symm)
        · rfl
      · rfl
    exact htop_ne hzero
  have hc_deg : c.totalDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg_zero
  have hc_eq : c = C (c.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hc_deg
  refine ⟨c.coeff 0, ?_, hc_eq⟩
  intro h0
  apply hc
  rw [hc_eq, h0, map_zero]

/-- Over an integral domain `R`, if `c ≠ 0` and `C c * p` is homogeneous of degree `d`, then `p`
is homogeneous of degree `d`. -/
theorem isHomogeneous_of_C_mul {R β : Type*} [CommRing R] [IsDomain R] {c : R} (hc : c ≠ 0)
    {p : MvPolynomial β R} {d : ℕ} (h : (C c * p).IsHomogeneous d) :
    p.IsHomogeneous d := by
  intro m hm
  apply h
  rw [coeff_C_mul]
  exact mul_ne_zero hc hm

end HomogeneousCancellation

/-! ### Non-vacuity and sharpness examples -/

section Examples

-- Positive check: `mvPoly_descent_of_frac_eq` over `ℚ ⊆ ℚ` with the identity homomorphism.
example :
    ∃ P₀ : MvPolynomial (Fin 1) ℚ,
      algebraMap (MvPolynomial (Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1) ℚ)) (X 0) =
        algebraMap (MvPolynomial (Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1) ℚ)) P₀ ∧
      MvPolynomial.map (algebraMap ℚ ℚ) P₀ = X 0 :=
  mvPoly_descent_of_frac_eq (RingHom.id _) (fun p ↦ by simp [MvPolynomial.map_id])
    (algebraMap (MvPolynomial (Fin 1) ℚ) _ (X 0)) (X 0) (by simp)

-- Positive check: `exists_eq_C_of_dvd_C` and `isHomogeneous_of_C_mul` over `ℤ`.
example : ∃ c₀ : ℤ, c₀ ≠ 0 ∧ (C (2 : ℤ) : MvPolynomial (Fin 1) ℤ) = C c₀ :=
  exists_eq_C_of_dvd_C (D := (4 : ℤ)) (by decide) ⟨C 2, by rw [← map_mul]; norm_num⟩

example : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ).IsHomogeneous 1 :=
  isHomogeneous_of_C_mul (c := (2 : ℤ)) (by decide)
    (by
      have h := (isHomogeneous_C (Fin 1) (2 : ℤ)).mul (isHomogeneous_X ℤ (0 : Fin 1))
      simpa using h)

-- Positive check: `prod_X_sub_C_dvd_of_isRoot` over `ℤ`.
example :
    (∏ a ∈ (Finset.univ : Finset (Fin 1)), (Polynomial.X - Polynomial.C (a.val : ℤ))) ∣
      (Polynomial.X : Polynomial ℤ) :=
  prod_X_sub_C_dvd_of_isRoot Finset.univ (fun a : Fin 1 ↦ (a.val : ℤ)) Polynomial.X
    (fun a _ b _ h ↦ Fin.ext (Int.ofNat.inj h))
    (fun a _ ↦ by
      have ha : a = 0 := Subsingleton.elim a 0
      subst ha
      simp)

-- Negative sharpness check: `[IsDomain R]` cannot be dropped in `exists_eq_C_of_dvd_C`,
-- since `(2 * X 0 + 1) ^ 2 = C 1` in `MvPolynomial (Fin 1) (ZMod 4)`.
example :
    let c : MvPolynomial (Fin 1) (ZMod 4) := 2 * X 0 + 1
    c ∣ C (1 : ZMod 4) ∧ ¬ ∃ c₀ : ZMod 4, c = C c₀ := by
  refine ⟨⟨2 * X 0 + 1, ?_⟩, ?_⟩
  · have h22_zmod : (2 : ZMod 4) * 2 = 0 := by decide
    have h4_zmod : (2 : ZMod 4) + 2 = 0 := by decide
    have h22 : (2 : MvPolynomial (Fin 1) (ZMod 4)) * 2 = 0 := by
      rw [← map_ofNat C 2, ← map_mul, h22_zmod, map_zero]
    have h4 : (2 : MvPolynomial (Fin 1) (ZMod 4)) + 2 = 0 := by
      rw [← map_ofNat C 2, ← map_add, h4_zmod, map_zero]
    calc (C (1 : ZMod 4) : MvPolynomial (Fin 1) (ZMod 4))
        = 1 := map_one C
      _ = (2 * X 0 + 1) * (2 * X 0 + 1) := by
          have : (2 * X 0 + 1 : MvPolynomial (Fin 1) (ZMod 4)) * (2 * X 0 + 1) =
              (2 * 2) * (X 0 * X 0) + (2 + 2) * X 0 + 1 := by ring
          rw [this, h22, h4]
          ring
  · rintro ⟨c₀, hc⟩
    have hcoeff := congr_arg (fun q : MvPolynomial (Fin 1) (ZMod 4) ↦
      q.coeff (Finsupp.single (0 : Fin 1) 1)) hc
    have h2 : (2 : MvPolynomial (Fin 1) (ZMod 4)) = C 2 := (map_ofNat C 2).symm
    rw [h2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X, coeff_one,
      coeff_C] at hcoeff
    have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single (0 : Fin 1) 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp only [hne, ↓reduceIte, mul_one, add_zero] at hcoeff
    exact (by decide : (2 : ZMod 4) ≠ 0) hcoeff

-- Negative sharpness check: `[IsDomain R]` cannot be dropped in `isHomogeneous_of_C_mul`,
-- since `C 2 * (2 * X 0 + 1) = C 2` in `MvPolynomial (Fin 1) (ZMod 4)`.
example :
    let p : MvPolynomial (Fin 1) (ZMod 4) := 2 * X 0 + 1
    (C (2 : ZMod 4) * p).IsHomogeneous 0 ∧ ¬ p.IsHomogeneous 0 := by
  refine ⟨?_, ?_⟩
  · have hmul : C (2 : ZMod 4) * (2 * X 0 + 1 : MvPolynomial (Fin 1) (ZMod 4)) = C 2 := by
      have h22_zmod : (2 : ZMod 4) * 2 = 0 := by decide
      have h22 : (C (2 : ZMod 4) : MvPolynomial (Fin 1) (ZMod 4)) * 2 = 0 := by
        rw [← map_ofNat C 2, ← map_mul, h22_zmod, map_zero]
      calc (C (2 : ZMod 4) : MvPolynomial (Fin 1) (ZMod 4)) * (2 * X 0 + 1)
          = ((C (2 : ZMod 4) : MvPolynomial (Fin 1) (ZMod 4)) * 2) * X 0 + C 2 := by ring
        _ = C 2 := by rw [h22, zero_mul, zero_add]
    rw [hmul]
    exact isHomogeneous_C (Fin 1) (2 : ZMod 4)
  · intro h
    have hcoeff : (2 * X 0 + 1 : MvPolynomial (Fin 1) (ZMod 4)).coeff
        (Finsupp.single (0 : Fin 1) 1) ≠ 0 := by
      have h2 : (2 : MvPolynomial (Fin 1) (ZMod 4)) = C 2 := (map_ofNat C 2).symm
      rw [h2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X, coeff_one]
      have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single (0 : Fin 1) 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [hne, ↓reduceIte, mul_one, add_zero]
      decide
    have hdeg := h hcoeff
    simp [Finsupp.weight_apply] at hdeg

-- Negative sharpness check: `Set.InjOn f S` cannot be dropped in `prod_X_sub_C_dvd_of_isRoot`,
-- since over `ℤ`, `P = X` vanishes on `f 0 = f 1 = 0` while `(X - 0) * (X - 0) = X ^ 2 ∤ X`.
example :
    let S : Finset (Fin 2) := Finset.univ
    let f : Fin 2 → ℤ := fun _ ↦ 0
    (∀ a ∈ S, (Polynomial.X : Polynomial ℤ).IsRoot (f a)) ∧
      ¬ ((∏ a ∈ S, (Polynomial.X - Polynomial.C (f a))) ∣ (Polynomial.X : Polynomial ℤ)) := by
  refine ⟨fun _ _ ↦ by simp, ?_⟩
  intro ⟨Q, hQ⟩
  have hprod : (∏ _a ∈ (Finset.univ : Finset (Fin 2)),
      (Polynomial.X - Polynomial.C (0 : ℤ))) = Polynomial.X ^ 2 := by
    simp [sq]
  rw [hprod, sq, mul_assoc] at hQ
  have hcoeff := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 1) hQ
  rw [Polynomial.coeff_X_one, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero] at hcoeff
  norm_num at hcoeff

end Examples

end PaperLib.RingTheory.MvPolynomial
