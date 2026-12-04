/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Generalized Eisenstein Criterion via Resultants

This module establishes a resultant-based generalized Eisenstein irreducibility criterion for monic
polynomials over integral domains, its fraction-field lifting over GCD domains (in particular UFDs),
and concrete univariate and bivariate specializations over `ℤ` and `ℚ` via reduction modulo a prime
`p`.

Suppose `R` is an integral domain, `S` is a unique factorization domain, and `φ : R →+* S` is a
ring homomorphism with principal kernel `RingHom.ker φ = Ideal.span {p}`. If `g, h : R[X]` are
monic polynomials with `0 < g.natDegree`, `g.map φ = (h.map φ) ^ n` for some `n : ℕ`,
`Irreducible (h.map φ)`, and `¬ p ^ (2 * h.natDegree) ∣ g.resultant h`, then `g` is irreducible in
`R[X]` (`PaperLib.Polynomial.irreducible_of_resultant_not_dvd_pow`). When `R` is additionally a GCD
domain (for instance any UFD), Gauss's lemma lifts irreducibility of `g` to the fraction field
`K = FractionRing R` (`PaperLib.Polynomial.irreducible_map_fractionRing_of_resultant`).

Specializing to `ℤ →+* ZMod p` yields an irreducibility test in `ℚ[X]`
(`PaperLib.Polynomial.irreducible_map_rat_of_resultant_zmod`), and specializing to
`ℤ[X] →+* (ZMod p)[X]` combined with `Polynomial.Bivariate.equivMvPolynomial` yields a bivariate
criterion in `ℚ[X, Y]` (`PaperLib.MvPolynomial.irreducible_map_rat_of_resultant_zmod`).

## Main results

- `PaperLib.Polynomial.resultant_C_add_mul`: explicit formula for the resultant of `C c + h * q`
  with a monic polynomial `h`.
- `PaperLib.Polynomial.irreducible_of_resultant_not_dvd_pow`: resultant-based generalized
  Eisenstein criterion in `R[X]` over an integral domain `R` reducing to a UFD `S` with principal
  kernel `(p)`.
- `PaperLib.Polynomial.irreducible_map_fractionRing_of_resultant`: fraction-field irreducibility
  corollary in `K[X]` over a GCD domain `R` with fraction field `K`.
- `PaperLib.Polynomial.irreducible_map_rat_of_resultant_zmod`: univariate specialization over `ℤ`
  certifying irreducibility in `ℚ[X]` via reduction modulo a prime `p`.
- `PaperLib.MvPolynomial.irreducible_map_rat_of_resultant_zmod`: bivariate specialization over `ℤ`
  certifying irreducibility in `MvPolynomial (Fin 2) ℚ` via reduction modulo a prime `p`.

## References

- [S. Lang, *Algebra*][lang2002] (2002), Revised 3rd ed., Springer, Graduate Texts in
  Mathematics 211, Chapter IV, ISBN 978-0-387-95385-4, DOI 10.1007/978-1-4613-0041-0.
- [D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*][cox2007] (2007), 3rd ed.,
  Springer, Chapter 3, ISBN 978-0-387-35650-1, DOI 10.1007/978-0-387-35651-8.

## Tags

Eisenstein criterion, resultant, irreducibility, polynomial, Gauss lemma
-/

public section

open scoped Polynomial Polynomial.Bivariate

namespace PaperLib

namespace Polynomial

open _root_.Polynomial

section Abstract

private lemma eq_pow_of_monic_dvd_map_pow
    {R S : Type*} [CommRing R]
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]
    {φ : R →+* S} {f h : R[X]} (hf : f.Monic) (hh : h.Monic) (hf_deg : 0 < f.natDegree)
    {n : ℕ} (hdvd : f.map φ ∣ (h.map φ) ^ n) (hh_irr : Irreducible (h.map φ)) :
    ∃ k, 1 ≤ k ∧ f.map φ = (h.map φ) ^ k := by
  obtain ⟨k, -, hk⟩ := (dvd_prime_pow hh_irr.prime n).mp hdvd
  have hfeq : f.map φ = (h.map φ) ^ k :=
    eq_of_monic_of_associated (hf.map φ) ((hh.map φ).pow k) hk
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    subst hkz
    simp only [pow_zero] at hfeq
    have hdeg := hf.natDegree_map φ
    rw [hfeq, natDegree_one] at hdeg
    omega
  exact ⟨k, hk1, hfeq⟩

private lemma pow_natDegree_dvd_resultant_of_map_eq_pow
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    {φ : R →+* S} {p : R} (hker : RingHom.ker φ = Ideal.span {p})
    {f h : R[X]} (hf : f.Monic) (hh : h.Monic) {k : ℕ} (hk : 1 ≤ k)
    (hmap : f.map φ = (h.map φ) ^ k) :
    p ^ h.natDegree ∣ f.resultant h := by
  have hsub : (f - h ^ k).map φ = 0 := by
    simp [hmap]
  have hdvd : C p ∣ f - h ^ k := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have hmem : (f - h ^ k).coeff i ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, ← coeff_map, hsub, coeff_zero]
    rwa [hker, Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hdvd
  have hf_eq : f = C p * r + h * h ^ (k - 1) := by
    have hk' : h ^ k = h * h ^ (k - 1) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hk, pow_add, pow_one]
    calc f = (f - h ^ k) + h ^ k := (sub_add_cancel f _).symm
      _ = C p * r + h * h ^ (k - 1) := by rw [hr, hk']
  have hdeg : (h ^ (k - 1)).natDegree + h.natDegree ≤ f.natDegree := by
    have hfk : f.natDegree = k * h.natDegree := by
      rw [← hf.natDegree_map φ, hmap, (hh.map φ).natDegree_pow, hh.natDegree_map φ]
    rw [hh.natDegree_pow, hfk]
    have hmul : (k - 1) * h.natDegree + h.natDegree = k * h.natDegree := by
      calc (k - 1) * h.natDegree + h.natDegree
          = (k - 1 + 1) * h.natDegree := by ring
        _ = k * h.natDegree := by rw [Nat.sub_add_cancel hk]
    exact hmul.le
  have hres_eq : f.resultant h = p ^ h.natDegree * r.resultant h f.natDegree h.natDegree := by
    calc f.resultant h
        = (C p * r + h * h ^ (k - 1)).resultant h f.natDegree h.natDegree := by
          exact congrArg (fun q ↦ q.resultant h f.natDegree h.natDegree) hf_eq
      _ = (C p * r).resultant h f.natDegree h.natDegree :=
          resultant_add_mul_left (C p * r) h (h ^ (k - 1)) f.natDegree h.natDegree hdeg le_rfl
      _ = p ^ h.natDegree * r.resultant h f.natDegree h.natDegree :=
          resultant_C_mul_left r h f.natDegree h.natDegree p
  exact ⟨r.resultant h f.natDegree h.natDegree, hres_eq⟩

/-- **Generalized Eisenstein criterion via resultants**: let `R` be an integral domain, `S` a
unique factorization domain, and `φ : R →+* S` a ring homomorphism with principal kernel
`Ideal.span {p}`. If monic polynomials `g, h : R[X]` satisfy `0 < g.natDegree`,
`g.map φ = (h.map φ) ^ n`, `Irreducible (h.map φ)`, and
`¬ p ^ (2 * h.natDegree) ∣ g.resultant h`, then `g` is irreducible in `R[X]`. -/
theorem irreducible_of_resultant_not_dvd_pow
    {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]
    {φ : R →+* S} {p : R} (hker : RingHom.ker φ = Ideal.span {p})
    {g h : R[X]} (hg : g.Monic) (hh : h.Monic) (hg_deg : 0 < g.natDegree)
    {n : ℕ} (hmod : g.map φ = (h.map φ) ^ n) (hh_irr : Irreducible (h.map φ))
    (hres : ¬ p ^ (2 * h.natDegree) ∣ g.resultant h) :
    Irreducible g := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg0 : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hnot
    push Not at hnot
    obtain ⟨ha, hb⟩ := hnot
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hab, hg.leadingCoeff]
    let u : Rˣ := Units.mkOfMulEqOne a.leadingCoeff b.leadingCoeff hlc
    have hu_val : (u : R) = a.leadingCoeff := rfl
    have hu_inv : ((u⁻¹ : Rˣ) : R) = b.leadingCoeff := by
      apply mul_left_cancel₀ (a := a.leadingCoeff)
      · intro ha0
        rw [ha0, zero_mul] at hlc
        exact zero_ne_one hlc
      · rw [hlc, ← hu_val, Units.mul_inv]
    let g₁ : R[X] := C ((u⁻¹ : Rˣ) : R) * a
    let g₂ : R[X] := C (u : R) * b
    have hg₁_monic : g₁.Monic := by
      change g₁.leadingCoeff = 1
      rw [leadingCoeff_mul, leadingCoeff_C, hu_inv, mul_comm, hlc]
    have hg₂_monic : g₂.Monic := by
      change g₂.leadingCoeff = 1
      rw [leadingCoeff_mul, leadingCoeff_C, hu_val, hlc]
    have hg_eq : g = g₁ * g₂ := by
      calc g = a * b := hab
        _ = C (((u⁻¹ : Rˣ) : R) * (u : R)) * (a * b) := by simp
        _ = g₁ * g₂ := by
          simp only [g₁, g₂, map_mul]
          ring
    have hg₁_deg : 0 < g₁.natDegree := by
      by_contra h0
      have h1 : g₁ = 1 := hg₁_monic.natDegree_eq_zero.mp (by omega)
      exact ha (isUnit_iff_exists_inv'.mpr ⟨C ((u⁻¹ : Rˣ) : R), h1⟩)
    have hg₂_deg : 0 < g₂.natDegree := by
      by_contra h0
      have h1 : g₂ = 1 := hg₂_monic.natDegree_eq_zero.mp (by omega)
      exact hb (isUnit_iff_exists_inv'.mpr ⟨C (u : R), h1⟩)
    have hmul_map : g₁.map φ * g₂.map φ = (h.map φ) ^ n := by
      rw [← _root_.Polynomial.map_mul, ← hg_eq, hmod]
    obtain ⟨n₁, hn₁, hg₁_map⟩ := eq_pow_of_monic_dvd_map_pow hg₁_monic hh hg₁_deg
      ⟨g₂.map φ, hmul_map.symm⟩ hh_irr
    obtain ⟨n₂, hn₂, hg₂_map⟩ := eq_pow_of_monic_dvd_map_pow hg₂_monic hh hg₂_deg
      ⟨g₁.map φ, by rw [mul_comm, hmul_map]⟩ hh_irr
    have hdvd₁ : p ^ h.natDegree ∣ g₁.resultant h :=
      pow_natDegree_dvd_resultant_of_map_eq_pow hker hg₁_monic hh hn₁ hg₁_map
    have hdvd₂ : p ^ h.natDegree ∣ g₂.resultant h :=
      pow_natDegree_dvd_resultant_of_map_eq_pow hker hg₂_monic hh hn₂ hg₂_map
    have hres_mul : g.resultant h = g₁.resultant h * g₂.resultant h := by
      calc g.resultant h
          = (g₁ * g₂).resultant h (g₁.natDegree + g₂.natDegree) h.natDegree := by
            rw [hg_eq, hg₁_monic.natDegree_mul hg₂_monic]
        _ = g₁.resultant h * g₂.resultant h :=
            resultant_mul_left g₁ g₂ h h.natDegree le_rfl
    apply hres
    rw [two_mul, pow_add, hres_mul]
    exact mul_dvd_mul hdvd₁ hdvd₂

/-- Fraction-field corollary of the resultant-based generalized Eisenstein criterion: under the
hypotheses of `PaperLib.Polynomial.irreducible_of_resultant_not_dvd_pow` over a GCD domain `R` with
fraction field `K`, the mapped polynomial `g.map (algebraMap R K)` is irreducible in `K[X]`. -/
theorem irreducible_map_fractionRing_of_resultant
    {R S K : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {φ : R →+* S} {p : R} (hker : RingHom.ker φ = Ideal.span {p})
    {g h : R[X]} (hg : g.Monic) (hh : h.Monic) (hg_deg : 0 < g.natDegree)
    {n : ℕ} (hmod : g.map φ = (h.map φ) ^ n) (hh_irr : Irreducible (h.map φ))
    (hres : ¬ p ^ (2 * h.natDegree) ∣ g.resultant h) :
    Irreducible (g.map (algebraMap R K)) :=
  (hg.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
    (irreducible_of_resultant_not_dvd_pow hker hg hh hg_deg hmod hh_irr hres)

/-- For a monic polynomial `h` over a commutative ring `R`, if `(C c + h * q).natDegree = d` and
`q.natDegree + h.natDegree ≤ d`, then
`(C c + h * q).resultant h = (-1) ^ (d * h.natDegree) * c ^ h.natDegree`. -/
lemma resultant_C_add_mul {R : Type*} [CommRing R] {c : R} {h q : R[X]}
    (hh : h.Monic) {d : ℕ} (hd : (C c + h * q).natDegree = d)
    (hq : q.natDegree + h.natDegree ≤ d) :
    (C c + h * q).resultant h = (-1) ^ (d * h.natDegree) * c ^ h.natDegree := by
  calc (C c + h * q).resultant h
      = (C c + h * q).resultant h d h.natDegree := by rw [hd]
    _ = (C c).resultant h d h.natDegree :=
        resultant_add_mul_left (C c) h q d h.natDegree hq le_rfl
    _ = (-1) ^ (d * h.natDegree) * h.coeff h.natDegree ^ d * c ^ h.natDegree :=
        resultant_C_left h d h.natDegree c
    _ = (-1) ^ (d * h.natDegree) * c ^ h.natDegree := by
        rw [coeff_natDegree, hh.leadingCoeff, one_pow, mul_one]

end Abstract

section RatSpecialization

/-- Univariate specialization of the resultant-based generalized Eisenstein criterion over `ℤ`:
if monic polynomials `g, h : ℤ[X]` satisfy `0 < g.natDegree`, reduce modulo a prime `p` to
`g ≡ h ^ n (mod p)` with `h` irreducible modulo `p`, and satisfy
`¬ (p : ℤ) ^ (2 * h.natDegree) ∣ g.resultant h`, then `g.map (Int.castRingHom ℚ)` is irreducible
in `ℚ[X]`. -/
theorem irreducible_map_rat_of_resultant_zmod
    {p : ℕ} [Fact p.Prime] {g h : ℤ[X]} (hg : g.Monic) (hh : h.Monic)
    (hg_deg : 0 < g.natDegree) {n : ℕ}
    (hmod : g.map (Int.castRingHom (ZMod p)) = (h.map (Int.castRingHom (ZMod p))) ^ n)
    (hh_irr : Irreducible (h.map (Int.castRingHom (ZMod p))))
    (hres : ¬ (p : ℤ) ^ (2 * h.natDegree) ∣ g.resultant h) :
    Irreducible (g.map (Int.castRingHom ℚ)) :=
  irreducible_map_fractionRing_of_resultant (K := ℚ) (ZMod.ker_intCastRingHom p) hg hh hg_deg
    hmod hh_irr hres

end RatSpecialization

section Examples

private lemma irreducible_X_sq_add_one_zmod_three :
    Irreducible ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 3))) := by
  have hneq : ∀ y : ZMod 3, y ^ 2 + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmap : (X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = (X ^ 2 + 1 : (ZMod 3)[X]) := by
    simp
  rw [hmap]
  refine irreducible_of_degree_le_three_of_not_isRoot (p := (X ^ 2 + 1 : (ZMod 3)[X])) ?_
    fun x hx ↦ ?_
  · have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    simp [hdeg]
  · rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hx
    exact hneq x hx

/-- Concrete irreducibility example: `((X ^ 2 + 1) ^ 2 + 3 : ℤ[X])` maps to an irreducible
polynomial in `ℚ[X]`, certified via `p = 3`, `h = X ^ 2 + 1`, and `resultant = 9` (not divisible
by `3 ^ 4 = 81`). -/
theorem irreducible_X_sq_add_one_sq_add_three_rat :
    Irreducible ((((X ^ 2 + 1) ^ 2 + 3 : ℤ[X])).map (Int.castRingHom ℚ)) := by
  have h3z : (Int.castRingHom (ZMod 3)) 3 = 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set g : ℤ[X] := (X ^ 2 + 1) ^ 2 + 3
  set h : ℤ[X] := X ^ 2 + 1
  have hh : h.Monic := by
    change (X ^ 2 + C (1 : ℤ)).Monic
    exact monic_X_pow_add_C 1 (by decide)
  have hh_deg : h.natDegree = 2 := by
    change (X ^ 2 + 1 : ℤ[X]).natDegree = 2
    compute_degree!
  have hg_deg : g.natDegree = 4 := by
    have : g = X ^ 4 + 2 * X ^ 2 + 4 := by ring
    rw [this]
    compute_degree!
  have hg : g.Monic := by
    have hsq : (h ^ 2).Monic := hh.pow 2
    have hdeg_lt : (3 : ℤ[X]).degree < (h ^ 2).degree := by
      have h1 : (h ^ 2).natDegree = 4 := by rw [hh.natDegree_pow, hh_deg]
      rw [degree_eq_natDegree hsq.ne_zero, h1]
      exact (degree_C_le (a := (3 : ℤ))).trans_lt (by decide)
    exact hsq.add_of_left hdeg_lt
  have hmod : g.map (Int.castRingHom (ZMod 3)) = (h.map (Int.castRingHom (ZMod 3))) ^ 2 := by
    have h3 : (3 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = 0 := by
      change (C (3 : ℤ)).map (Int.castRingHom (ZMod 3)) = 0
      rw [map_C, h3z, map_zero]
    have hg' : g = h ^ 2 + 3 := rfl
    rw [hg', _root_.Polynomial.map_add, _root_.Polynomial.map_pow, h3, add_zero]
  have hres_val : g.resultant h = 9 := by
    have hg_eq : g = C (3 : ℤ) + h * h := by
      simp only [g, h, map_ofNat]
      ring
    rw [hg_eq, resultant_C_add_mul hh (hg_eq ▸ hg_deg) (by omega), hh_deg]
    norm_num
  have hres : ¬ (3 : ℤ) ^ (2 * h.natDegree) ∣ g.resultant h := by
    rw [hres_val, hh_deg]
    norm_num
  exact irreducible_map_rat_of_resultant_zmod (p := 3) hg hh (by omega) hmod
    irreducible_X_sq_add_one_zmod_three hres

end Examples

end Polynomial

namespace MvPolynomial

open _root_.MvPolynomial

private lemma equivMvPolynomial_symm_map {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (q : MvPolynomial (Fin 2) A) :
    (_root_.Polynomial.Bivariate.equivMvPolynomial B).symm (q.map f) =
      ((_root_.Polynomial.Bivariate.equivMvPolynomial A).symm q).map
        (_root_.Polynomial.mapRingHom f) := by
  change ((_root_.Polynomial.Bivariate.equivMvPolynomial B).symm.toRingHom.comp
      (_root_.MvPolynomial.map f)) q =
    ((_root_.Polynomial.mapRingHom (_root_.Polynomial.mapRingHom f)).comp
      (_root_.Polynomial.Bivariate.equivMvPolynomial A).symm.toRingHom) q
  congr 1
  apply _root_.MvPolynomial.ringHom_ext
  · intro a
    simp
  · intro i
    fin_cases i <;> simp

private lemma ker_mapRingHom_intCast_zmod (p : ℕ) :
    RingHom.ker (_root_.Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      Ideal.span {_root_.Polynomial.C (p : ℤ)} := by
  ext q
  rw [RingHom.mem_ker, _root_.Polynomial.coe_mapRingHom, Ideal.mem_span_singleton,
    _root_.Polynomial.C_dvd_iff_dvd_coeff, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  simp only [_root_.Polynomial.coeff_map, _root_.Polynomial.coeff_zero]
  refine forall_congr' fun i ↦ ?_
  rw [← RingHom.mem_ker, ZMod.ker_intCastRingHom, Ideal.mem_span_singleton]

private lemma irreducible_map_rat_of_irreducible_int_bivariate {g' : ℤ[X][Y]}
    (hg' : g'.Monic) (hirr : Irreducible g') :
    Irreducible (g'.map (_root_.Polynomial.mapRingHom (Int.castRingHom ℚ))) := by
  let K := FractionRing ℤ[X]
  have hirrK : Irreducible (g'.map (algebraMap ℤ[X] K)) :=
    (hg'.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hirr
  let f₀ : ℤ →+* K := (algebraMap ℤ[X] K).comp _root_.Polynomial.C
  have hf₀_inj : Function.Injective f₀ :=
    (IsFractionRing.injective ℤ[X] K).comp _root_.Polynomial.C_injective
  let ψ₀ : ℚ →+* K := IsFractionRing.lift (g := f₀) hf₀_inj
  let ψ : ℚ[X] →+* K := _root_.Polynomial.eval₂RingHom ψ₀ (algebraMap ℤ[X] K _root_.Polynomial.X)
  have hcomp :
      ψ.comp (_root_.Polynomial.mapRingHom (Int.castRingHom ℚ)) = algebraMap ℤ[X] K := by
    apply _root_.Polynomial.ringHom_ext
    · intro a
      simp [ψ, ψ₀, f₀]
    · simp [ψ]
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨d, hd, hqd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
    set q₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q
    have hq₀_eq : q₀.map (Int.castRingHom ℚ) = _root_.Polynomial.C (d : ℚ) * q := by
      simpa [Algebra.smul_def, _root_.Polynomial.algebraMap_apply] using hqd
    have hq₀_zero : algebraMap ℤ[X] K q₀ = 0 := by
      rw [← hcomp, RingHom.comp_apply, _root_.Polynomial.coe_mapRingHom, hq₀_eq, map_mul, hq,
        mul_zero]
    have hq₀ : q₀ = 0 := IsFractionRing.injective ℤ[X] K (by simpa using hq₀_zero)
    have hCmul : _root_.Polynomial.C (d : ℚ) * q = 0 := by
      rw [← hq₀_eq, hq₀, _root_.Polynomial.map_zero]
    have hd0 : (d : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hd)
    exact (mul_eq_zero.mp hCmul).resolve_left (_root_.Polynomial.C_ne_zero.mpr hd0)
  have hmap_eq :
      (g'.map (_root_.Polynomial.mapRingHom (Int.castRingHom ℚ))).map ψ =
        g'.map (algebraMap ℤ[X] K) := by
    rw [_root_.Polynomial.map_map, hcomp]
  exact (hg'.map _).isPrimitive.irreducible_of_irreducible_map_of_injective hψ_inj
    (hmap_eq ▸ hirrK)

/-- Bivariate specialization of the resultant-based generalized Eisenstein criterion over `ℤ`:
for `g, h : MvPolynomial (Fin 2) ℤ`, writing `g'` and `h'` for their images in `ℤ[X][Y]` under
`(Polynomial.Bivariate.equivMvPolynomial ℤ).symm`, if `g'` and `h'` are monic with
`0 < g'.natDegree`, `g` reduces modulo a prime `p` to `h ^ n` with `h` irreducible modulo `p`, and
`¬ Polynomial.C ((p : ℤ) ^ (2 * h'.natDegree)) ∣ g'.resultant h'`, then
`g.map (Int.castRingHom ℚ)` is irreducible in `MvPolynomial (Fin 2) ℚ`. -/
theorem irreducible_map_rat_of_resultant_zmod
    {p : ℕ} [Fact p.Prime] {g h : MvPolynomial (Fin 2) ℤ}
    (hg : ((_root_.Polynomial.Bivariate.equivMvPolynomial ℤ).symm g).Monic)
    (hh : ((_root_.Polynomial.Bivariate.equivMvPolynomial ℤ).symm h).Monic)
    (hg_deg : 0 < ((_root_.Polynomial.Bivariate.equivMvPolynomial ℤ).symm g).natDegree)
    {n : ℕ}
    (hmod : g.map (Int.castRingHom (ZMod p)) = (h.map (Int.castRingHom (ZMod p))) ^ n)
    (hh_irr : Irreducible (h.map (Int.castRingHom (ZMod p))))
    (hres : ¬ _root_.Polynomial.C ((p : ℤ) ^
      (2 * ((_root_.Polynomial.Bivariate.equivMvPolynomial ℤ).symm h).natDegree)) ∣
      ((_root_.Polynomial.Bivariate.equivMvPolynomial ℤ).symm g).resultant
        ((_root_.Polynomial.Bivariate.equivMvPolynomial ℤ).symm h)) :
    Irreducible (g.map (Int.castRingHom ℚ)) := by
  set g' := (_root_.Polynomial.Bivariate.equivMvPolynomial ℤ).symm g
  set h' := (_root_.Polynomial.Bivariate.equivMvPolynomial ℤ).symm h
  let φ : ℤ[X] →+* (ZMod p)[X] := _root_.Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  have hg'_mod : g'.map φ = (h'.map φ) ^ n := by
    rw [← equivMvPolynomial_symm_map (Int.castRingHom (ZMod p)) g, hmod, map_pow,
      equivMvPolynomial_symm_map]
  have hh'_irr : Irreducible (h'.map φ) := by
    rw [← equivMvPolynomial_symm_map (Int.castRingHom (ZMod p)) h]
    exact (MulEquiv.irreducible_iff
      (f := (_root_.Polynomial.Bivariate.equivMvPolynomial (ZMod p)).symm.toMulEquiv)).mpr hh_irr
  have hres' : ¬ (_root_.Polynomial.C (p : ℤ)) ^ (2 * h'.natDegree) ∣ g'.resultant h' := by
    rwa [← map_pow]
  have hirr_int : Irreducible g' :=
    PaperLib.Polynomial.irreducible_of_resultant_not_dvd_pow (ker_mapRingHom_intCast_zmod p)
      hg hh hg_deg hg'_mod hh'_irr hres'
  have hirr_rat : Irreducible (g'.map (_root_.Polynomial.mapRingHom (Int.castRingHom ℚ))) :=
    irreducible_map_rat_of_irreducible_int_bivariate hg hirr_int
  rw [← equivMvPolynomial_symm_map (Int.castRingHom ℚ) g] at hirr_rat
  exact (MulEquiv.irreducible_iff
    (f := (_root_.Polynomial.Bivariate.equivMvPolynomial ℚ).symm.toMulEquiv)).mp hirr_rat

end MvPolynomial

end PaperLib
