/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.KummerDedekind.InessentialDivisorOre.PhiNewtonPolygon
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.NumberField.Index.CommonIndexDivisor

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.NatCastValuation
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.RingTheory.Valuation.ValuationRing

/-!
# Local-Field Lifting and Matching for Ore's `Φ`-Newton Polygon Theorem

This module provides the Dedekind-domain ideal valuation API and the nonarchimedean local-field
lifting machinery underlying the surjectivity and uniqueness steps of Ore's prime ideal
factorization theorem, proved entirely under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.RamanujanOreDumas.liftMonicInt`: canonical monic integer lift of a
  polynomial in `(ZMod p)[X]`.
* `PaperLib.NumberTheory.RamanujanOreDumas.idealVal`: prime-ideal valuation multiplicity of an
  element in a Dedekind domain.

## Main results

* `PaperLib.NumberTheory.RamanujanOreDumas.liftMonicInt_monic`,
  `PaperLib.NumberTheory.RamanujanOreDumas.liftMonicInt_map`,
  `PaperLib.NumberTheory.RamanujanOreDumas.aeval_add_taylor`: polynomial lifts and Taylor
  expansion.
* `PaperLib.NumberTheory.RamanujanOreDumas.mem_prime_pow_iff_le_idealVal`,
  `PaperLib.NumberTheory.RamanujanOreDumas.idealVal_mul`,
  `PaperLib.NumberTheory.RamanujanOreDumas.idealVal_pow`,
  `PaperLib.NumberTheory.RamanujanOreDumas.span_sup_prime_pow_succ_of_idealVal_eq`,
  `PaperLib.NumberTheory.RamanujanOreDumas.exists_mem_notMem_sq`,
  `PaperLib.NumberTheory.RamanujanOreDumas.primeOver_basic`: Dedekind-domain ideal valuation API.
* `PaperLib.NumberTheory.RamanujanOreDumas.ore_residue_field_data`,
  `PaperLib.NumberTheory.RamanujanOreDumas.ore_splits_rootsO`,
  `PaperLib.NumberTheory.RamanujanOreDumas.ore_local_root_exists`,
  `PaperLib.NumberTheory.RamanujanOreDumas.ore_match_factor_of_local_root`: residue-field data,
  splitting over finite `p`-adic extensions, local root extraction, and Ore-triple matching.

## References

* J. Montes, E. Nart, *On a theorem of Ore*, J. Algebra 146 (1992), 318--334,
  doi:10.1016/0021-8693(92)90071-s.
* J. Guàrdia, J. Montes, E. Nart, *Newton polygons of higher order in algebraic number theory*,
  Trans. Amer. Math. Soc. 364 (2012), 361--416, doi:10.1090/s0002-9947-2011-05442-5.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Springer,
  doi:10.1007/978-3-662-03983-0.
* J.-P. Serre, *Local Fields* (1979), Springer, doi:10.1007/978-1-4757-5673-9.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Springer,
  doi:10.1007/978-3-662-02945-9.
-/

open scoped Polynomial NumberField ValuativeRel IsNonarchimedeanLocalField
open Polynomial (X C aeval eval eval₂)
open UniqueFactorizationMonoid (normalizedFactors)

namespace PaperLib.NumberTheory.RamanujanOreDumas

public section

private noncomputable abbrev modP (p : ℕ) (q : ℤ[X]) : (ZMod p)[X] :=
  q.map (Int.castRingHom (ZMod p))

private abbrev ResField (p : ℕ) (Φ : ℤ[X]) :=
  (ZMod p)[X] ⧸ Ideal.span {Φ.map (Int.castRingHom (ZMod p))}

/-- Canonical monic integer lift of a polynomial `g ∈ (ZMod p)[X]`. -/
noncomputable def liftMonicInt {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range g.natDegree, C ((g.coeff i).val : ℤ) * X ^ i + X ^ g.natDegree

/-- `liftMonicInt g` is always monic over `ℤ`. -/
theorem liftMonicInt_monic {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} :
    (liftMonicInt g).Monic :=
  (Polynomial.monic_X_pow g.natDegree).add_of_right <|
    (Polynomial.degree_sum_le _ _).trans_lt <| by
      rw [Polynomial.degree_X_pow, Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      exact fun i hi ↦ (Polynomial.degree_C_mul_X_pow_le i _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))

/-- Reducing `liftMonicInt g` modulo `p` recovers `g` whenever `g` is monic. -/
theorem liftMonicInt_map {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} (hg : g.Monic) :
    (liftMonicInt g).map (Int.castRingHom (ZMod p)) = g := by
  unfold liftMonicInt
  have hsum : (∑ i ∈ Finset.range g.natDegree, C ((g.coeff i).val : ℤ) * X ^ i).map
      (Int.castRingHom (ZMod p)) = ∑ i ∈ Finset.range g.natDegree, C (g.coeff i) * X ^ i := by
    rw [Polynomial.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [Polynomial.map_add, hsum, Polynomial.map_pow, Polynomial.map_X,
    show (X : (ZMod p)[X]) ^ g.natDegree = C (g.coeff g.natDegree) * X ^ g.natDegree by
      rw [hg.coeff_natDegree, map_one, one_mul],
    ← Finset.sum_range_succ, ← Polynomial.as_sum_range_C_mul_X_pow g]

/-- First-order Taylor expansion with quadratic remainder for integer polynomials evaluated in any
commutative ring `R`. -/
theorem aeval_add_taylor {R : Type*} [CommRing R] (G : ℤ[X]) (a h : R) :
    ∃ r : R, aeval (a + h) G = aeval a G + aeval a G.derivative * h + h ^ 2 * r := by
  induction G using Polynomial.induction_on' with
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨r₁, hr₁⟩; rcases ih₂ with ⟨r₂, hr₂⟩
    exact ⟨r₁ + r₂, by simp only [map_add, hr₁, hr₂]; ring⟩
  | monomial n c =>
    have hpow : ∀ m : ℕ, ∃ r : R,
        (a + h) ^ m = a ^ m + (m : R) * a ^ (m - 1) * h + h ^ 2 * r := fun m ↦ by
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        rcases ih with ⟨r, hr⟩; rcases m with _ | j
        · exact ⟨0, by simp⟩
        · exact ⟨((j + 1 : ℕ) : R) * a ^ j + (a + h) * r, by
            rw [show (a + h) ^ (j + 2) = (a + h) * (a + h) ^ (j + 1) by ring, hr]; push_cast; ring⟩
    rcases n with _ | k
    · exact ⟨0, by simp⟩
    · rcases hpow (k + 1) with ⟨r, hr⟩; exact ⟨(c : R) * r, by simp [hr]; ring⟩

/-- Multiplicity of a prime ideal `P` in the prime ideal factorization of the principal ideal
`Ideal.span {a}` in a Dedekind domain `R`. -/
noncomputable def idealVal {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) (a : R) : ℕ :=
  let _ := Classical.decEq (Ideal R); (normalizedFactors (Ideal.span {a})).count P

/-- For a nonzero prime ideal `P` and nonzero `a`, `a ∈ P ^ k` iff `k ≤ idealVal P a`. -/
theorem mem_prime_pow_iff_le_idealVal {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) {a : R} (ha0 : a ≠ 0) (k : ℕ) :
    a ∈ P ^ k ↔ k ≤ idealVal P a := by
  classical
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero k hP0) (by simpa [Ideal.span_singleton_eq_bot] using ha0),
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (Ideal.prime_of_isPrime hP0 hP).irreducible, normalize_eq, Multiset.le_iff_count]
  refine ⟨fun h ↦ ?_, fun hk Q ↦ ?_⟩
  · have hP' := h P; simp only [Multiset.count_nsmul, Multiset.count_singleton_self,
      mul_one] at hP'; unfold idealVal; convert hP'
  · by_cases hQP : Q = P
    · subst hQP; simp only [Multiset.count_nsmul, Multiset.count_singleton_self,
        mul_one]; unfold idealVal at hk; convert hk
    · simp [hQP]

/-- Additivity of `idealVal` on products of nonzero elements in a Dedekind domain. -/
theorem idealVal_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    idealVal P (a * b) = idealVal P a + idealVal P b := by
  unfold idealVal
  rw [← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul (x := Ideal.span {a}) (y := Ideal.span {b})
      (by simpa [Ideal.span_singleton_eq_bot] using ha)
      (by simpa [Ideal.span_singleton_eq_bot] using hb), Multiset.count_add]

/-- Power law `idealVal P (a ^ k) = k * idealVal P a` in a Dedekind domain. -/
theorem idealVal_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) {a : R} (k : ℕ) : idealVal P (a ^ k) = k * idealVal P a := by
  simp only [idealVal, ← Ideal.span_singleton_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]

/-- If `idealVal P a = n` for a nonzero prime `P` and `a ≠ 0`, then
`Ideal.span {a} ⊔ P ^ (n + 1) = P ^ n`. -/
theorem span_sup_prime_pow_succ_of_idealVal_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) {a : R} (ha0 : a ≠ 0) {n : ℕ}
    (hval : idealVal P a = n) : Ideal.span {a} ⊔ P ^ (n + 1) = P ^ n := by
  classical
  have hP' := Ideal.prime_of_isPrime hP0 hP
  have hle : Ideal.span {a} ⊔ P ^ (n + 1) ≤ P ^ n := sup_le
    ((Ideal.span_singleton_le_iff_mem _).mpr
      ((mem_prime_pow_iff_le_idealVal hP hP0 ha0 n).mpr hval.ge))
    (Ideal.pow_le_pow_right (Nat.le_succ n))
  set I := Ideal.span {a} ⊔ P ^ (n + 1)
  have hI0 : I ≠ ⊥ := fun h ↦ pow_ne_zero (n + 1) hP0 (le_bot_iff.mp (le_sup_right.trans h.le))
  have hnf : normalizedFactors I ≤ (n + 1) • {P} := by
    have h1 := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hI0 (pow_ne_zero (n + 1) hP0)).mp (Ideal.dvd_iff_le.mpr le_sup_right)
    rwa [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hP'.irreducible, normalize_eq] at h1
  set m := (normalizedFactors I).card
  have hI_eq : I = P ^ m := by
    rw [← Ideal.prod_normalizedFactors_eq_self hI0,
      Multiset.eq_replicate_of_mem (s := normalizedFactors I) (a := P) fun Q hQ ↦ by
        simpa using Multiset.mem_of_le hnf hQ,
      Multiset.prod_replicate]
  have hm_le : m ≤ n + 1 := by simpa [m] using Multiset.card_le_card hnf
  have hm_ne : m ≠ n + 1 := fun hm ↦ by
    have := (mem_prime_pow_iff_le_idealVal hP hP0 ha0 (n + 1)).mp
      (hm ▸ hI_eq ▸ (le_sup_left : Ideal.span {a} ≤ I) (Ideal.subset_span rfl))
    omega
  have hn_le : n ≤ m := by
    have hc := Multiset.count_le_of_le P
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero n hP0) (pow_ne_zero m hP0)).mp (Ideal.dvd_iff_le.mpr (hI_eq ▸ hle)))
    simpa [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hP'.irreducible] using hc
  rw [hI_eq, show m = n by omega]

/-- Every nonzero prime ideal `P` of a Dedekind domain contains a local uniformizer
`π ∈ P \ P ^ 2`. -/
theorem exists_mem_notMem_sq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) : ∃ π ∈ P, π ∉ P ^ 2 := by
  classical
  refine IsConcreteLE.exists_of_lt (lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) fun heq ↦ ?_)
  have h := congrArg (fun I : Ideal R ↦ (normalizedFactors I).count P) heq
  simp [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (Ideal.prime_of_isPrime hP0 hP).irreducible] at h

/-- Basic invariants of a prime ideal `P` of `𝓞 K` lying over `(p)`: `P` is nonzero and maximal,
`idealVal P p = e(P / p)`, and `Nat.card (𝓞 K ⧸ P) = p ^ f(P / p)`. -/
theorem primeOver_basic {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    P.1 ≠ ⊥ ∧ P.1.IsMaximal ∧ idealVal P.1 (p : 𝓞 K) = P.1.ramificationIdx ℤ ∧
    Nat.card (𝓞 K ⧸ P.1) = p ^ P.1.inertiaDeg ℤ := by
  classical
  have : P.1.IsPrime := P.2.1; have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
  have : Infinite (𝓞 K) :=
    Infinite.of_injective (algebraMap ℤ (𝓞 K)) (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
  have hp_mem : (p : 𝓞 K) ∈ P.1 := by
    have : (p : ℤ) ∈ P.1.under ℤ := by
      rw [← Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := P.1)]
      exact Ideal.subset_span rfl
    simpa [Ideal.under] using this
  have hP0 : P.1 ≠ ⊥ := fun h ↦
    Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero (by rwa [h, Ideal.mem_bot] at hp_mem)
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) = Ideal.span {(p : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hvalp : idealVal P.1 (p : 𝓞 K) = P.1.ramificationIdx ℤ := by
    have hram := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (p := Ideal.span {(p : ℤ)}) (q := P.1)
      (by rw [hmap]; simpa [Ideal.span_singleton_eq_bot] using (Fact.out : p.Prime).ne_zero)
    rw [hmap] at hram; rw [hram]; unfold idealVal; congr 1
  exact ⟨hP0, P.2.1.isMaximal hP0, hvalp,
    by rw [Ideal.pow_inertiaDeg p P.1, Ideal.absNorm_apply]; rfl⟩

/-- Finite residue-field data for an Ore triple `ω`: constructs a monic positive-degree
polynomial `g ∈ (ZMod p)[X]` such that any field `k` of characteristic `p` containing a root of
`g` carries an embedding `τφ : (ZMod p)[X] ⧸ ⟨Φ ω.φ mod p⟩ →+* k` and elements `βbar, γbar, z₀`
with `(φ'(βbar) * z₀) ^ e = γbar` and `ψ(γbar) = 0`. -/
theorem ore_residue_field_data {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    {Φ : (ZMod p)[X] → ℤ[X]} (hreg : IsPRegular p f Φ) (ω : OreFactorTriple p f Φ) :
    ∃ g : (ZMod p)[X], g.Monic ∧ 0 < g.natDegree ∧
      ∀ (k : Type*) [Field k] [CharP k p] (r : k), eval₂ (ZMod.castHom dvd_rfl k) r g = 0 →
        ∃ (τφ : ((ZMod p)[X] ⧸ Ideal.span {(Φ ω.φ).map (Int.castRingHom (ZMod p))}) →+* k)
          (βbar γbar z₀ : k),
          τφ (Ideal.Quotient.mk _ X) = βbar ∧
          (∀ q : ℤ[X], τφ (Ideal.Quotient.mk _ (q.map (Int.castRingHom (ZMod p)))) =
            eval₂ (ZMod.castHom dvd_rfl k) βbar (q.map (Int.castRingHom (ZMod p)))) ∧
          z₀ ≠ 0 ∧ eval₂ (ZMod.castHom dvd_rfl k) βbar ω.φ.derivative ≠ 0 ∧
          (eval₂ (ZMod.castHom dvd_rfl k) βbar ω.φ.derivative * z₀) ^ ω.side.e = γbar ∧
          eval₂ τφ γbar ω.ψ = 0 := by
  classical
  obtain ⟨hΦ_mon, hΦ_map, _, _⟩ := (isPRegular_iff p f Φ).mp hreg ω.φ ω.φ_monic ω.φ_irred ω.φ_dvd
  have hΦ_deg : 0 < (Φ ω.φ).natDegree := by
    rw [← hΦ_mon.natDegree_map (Int.castRingHom (ZMod p)), hΦ_map]; exact ω.φ_irred.natDegree_pos
  have hφ_irr' : Irreducible (modP p (Φ ω.φ)) := by simpa [modP, hΦ_map] using ω.φ_irred
  have : (Ideal.span {modP p (Φ ω.φ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hφ_irr'
  let _ : Field (ResField p (Φ ω.φ)) := Ideal.Quotient.field _
  have : Fact (Irreducible (modP p (Φ ω.φ))) := ⟨hφ_irr'⟩
  have : Module.Finite (ZMod p) (ResField p (Φ ω.φ)) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hφ_irr'.ne_zero).basis
  let u₁ : ResField p (Φ ω.φ) := Ideal.Quotient.mk _ ω.φ.derivative
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by
    rcases PerfectField.separable_of_irreducible ω.φ_irred with ⟨s, t, hst⟩
    have h1 := congrArg (Ideal.Quotient.mk (Ideal.span {modP p (Φ ω.φ)})) hst
    have hφ0 : Ideal.Quotient.mk (Ideal.span {modP p (Φ ω.φ)}) ω.φ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [modP, hΦ_map]; exact Ideal.subset_span rfl)
    simp only [map_add, map_mul, map_one, hφ0, show Ideal.Quotient.mk _ ω.φ.derivative = 0 from h0,
      mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have : Fact (Irreducible ω.ψ) := ⟨ω.ψ_irred⟩; let L := AdjoinRoot ω.ψ
  have : Module.Finite (ResField p (Φ ω.φ)) L :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis ω.ψ_irred.ne_zero).basis
  let γL : L := AdjoinRoot.root ω.ψ
  have hγL_ne : γL ≠ 0 := fun h0 ↦ by
    have hψ0 : ω.ψ.coeff 0 = 0 := by
      have h := AdjoinRoot.eval₂_root ω.ψ
      rwa [show AdjoinRoot.root ω.ψ = 0 from h0, Polynomial.eval₂_at_zero, map_eq_zero] at h
    rcases ω.ψ_dvd with ⟨t, ht⟩
    have hc0 := congrArg (fun q : (ResField p (Φ ω.φ))[X] ↦ q.coeff 0) ht
    rw [Polynomial.mul_coeff_zero, hψ0, zero_mul] at hc0
    exact (phiResidualPoly_endpoint_coeffs hΦ_mon hΦ_deg ω.side).1 hc0
  let Pz : L[X] := X ^ ω.side.e - C (γL * (AdjoinRoot.of ω.ψ u₁ ^ ω.side.e)⁻¹)
  have hPz_deg : Pz.natDegree = ω.side.e := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact ω.side.e_pos),
      Polynomial.natDegree_X_pow]
  rcases WfDvdMonoid.exists_irreducible_factor (a := Pz)
    (fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; have := ω.side.e_pos; omega)
    (fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hPz_deg; have := ω.side.e_pos; omega) with
    ⟨qz, hqz_irr, hqz_dvd⟩
  have : Fact (Irreducible qz) := ⟨hqz_irr⟩; let L' := AdjoinRoot qz
  have : Module.Finite L L' := Module.Finite.of_basis (AdjoinRoot.powerBasis hqz_irr.ne_zero).basis
  have : Module.Finite (ZMod p) L := Module.Finite.trans (ResField p (Φ ω.φ)) L
  have : Module.Finite (ZMod p) L' := Module.Finite.trans L L'
  have : Finite L' := Module.finite_of_finite (ZMod p)
  rcases Field.exists_primitive_element (ZMod p) L' with ⟨η, hη⟩
  let g : (ZMod p)[X] := minpoly (ZMod p) η
  refine ⟨g, minpoly.monic (IsIntegral.of_finite (ZMod p) η),
    minpoly.natDegree_pos (IsIntegral.of_finite (ZMod p) η), fun k _ _ r hr ↦ ?_⟩
  let _ : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  let pb := PowerBasis.ofAdjoinEqTop (K := ZMod p) (S := L') (IsIntegral.of_finite (ZMod p) η)
    ((IntermediateField.adjoin_eq_top_iff (F := ZMod p) (E := L')).mp hη)
  let σ : L' →ₐ[ZMod p] k := pb.lift r (by rw [Polynomial.aeval_def]; exact hr)
  let ιF : ResField p (Φ ω.φ) →+* L' := (AdjoinRoot.of qz).comp (AdjoinRoot.of ω.ψ)
  let τφ : ResField p (Φ ω.φ) →+* k := σ.toRingHom.comp ιF
  let βbar : k := τφ (Ideal.Quotient.mk _ X)
  let γbar : k := σ (AdjoinRoot.of qz γL); let z₀ : k := σ (AdjoinRoot.root qz)
  have hzL_pow : (ιF u₁ * AdjoinRoot.root qz) ^ ω.side.e = AdjoinRoot.of qz γL := by
    have hroot : eval₂ (AdjoinRoot.of qz) (AdjoinRoot.root qz) Pz = 0 := by
      rcases hqz_dvd with ⟨t, ht⟩; rw [ht, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
    simp only [Pz, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      sub_eq_zero] at hroot
    rw [mul_pow, hroot]; dsimp [ιF]
    rw [map_mul, map_inv₀, map_pow, mul_comm, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ ((map_ne_zero _).mpr ((map_ne_zero _).mpr hu₁_ne))), mul_one]
  have hτ_eval : ∀ q : (ZMod p)[X],
      τφ (Ideal.Quotient.mk _ q) = eval₂ (ZMod.castHom dvd_rfl k) βbar q := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      congr 1
      exact (show algebraMap (ZMod p) k = ZMod.castHom dvd_rfl k from Subsingleton.elim _ _) ▸
        σ.commutes a
  refine ⟨τφ, βbar, γbar, z₀, rfl, fun q ↦ hτ_eval _, ?_, ?_, ?_, ?_⟩
  · intro hz0; apply (map_ne_zero (AdjoinRoot.of qz)).mpr hγL_ne
    apply σ.injective; rw [map_zero, ← hzL_pow, map_pow, map_mul]
    change (τφ u₁ * z₀) ^ ω.side.e = 0; rw [hz0, mul_zero, zero_pow ω.side.e_pos.ne']
  · rw [← hτ_eval ω.φ.derivative]; exact (map_ne_zero τφ).mpr hu₁_ne
  · have h := congrArg σ hzL_pow; rw [map_pow, map_mul] at h
    change (τφ u₁ * z₀) ^ ω.side.e = γbar at h; rwa [hτ_eval ω.φ.derivative] at h
  · have hψ : eval₂ ιF (AdjoinRoot.of qz γL) ω.ψ = 0 := by
      dsimp [ιF]; rw [← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    have h1 := congrArg σ.toRingHom hψ; rwa [Polynomial.hom_eval₂, map_zero] at h1

section LocalField
variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

private noncomputable def vE (x : 𝒪[E]) : ℤ :=
  let _ := Classical.decEq E
  if h : (x : E) = 0 then 0 else (TauCeti.normalizedValuation E (Units.mk0 (x : E) h)).toAdd

private lemma vE_mul {a b : 𝒪[E]} (ha : (a : E) ≠ 0) (hb : (b : E) ≠ 0) :
    vE (a * b) = vE a + vE b := by
  have hab : ((a * b : 𝒪[E]) : E) ≠ 0 := by push_cast; exact mul_ne_zero ha hb
  simp only [vE, ha, hb, hab, ↓reduceDIte]
  rw [show Units.mk0 ((a * b : 𝒪[E]) : E) hab = Units.mk0 (a : E) ha * Units.mk0 (b : E) hb by
    ext; simp, map_mul, toAdd_mul]

private lemma vE_pow {a : 𝒪[E]} (ha : (a : E) ≠ 0) (n : ℕ) : vE (a ^ n) = (n : ℤ) * vE a := by
  have han : ((a ^ n : 𝒪[E]) : E) ≠ 0 := by push_cast; exact pow_ne_zero n ha
  simp only [vE, ha, han, ↓reduceDIte]
  rw [show Units.mk0 ((a ^ n : 𝒪[E]) : E) han = (Units.mk0 (a : E) ha) ^ n by ext; simp,
    map_pow, toAdd_pow, nsmul_eq_mul]

private lemma vE_of_isUnit {u : 𝒪[E]} (hu : IsUnit u) : vE u = 0 := by
  have hu_ne : (u : E) ≠ 0 := fun h0 ↦ hu.ne_zero (Subtype.ext h0)
  simp only [vE, hu_ne, ↓reduceDIte]
  have h1 := TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one.mp hu
  rw [show (u : E) = (Units.mk0 (u : E) hu_ne : E) from rfl,
    TauCeti.normalizedValuationWithZero_coe] at h1
  rw [WithZero.coe_inj.mp h1]; rfl

private lemma vE_nonneg (x : 𝒪[E]) : 0 ≤ vE x := by
  by_cases hx : (x : E) = 0
  · simp [vE, hx]
  · simp only [vE, hx, ↓reduceDIte]
    exact (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp x.2

private lemma vE_dvd_iff {a b : 𝒪[E]} (ha : (a : E) ≠ 0) (hb : (b : E) ≠ 0) :
    a ∣ b ↔ vE a ≤ vE b := by
  simp only [vE, ha, hb, ↓reduceDIte]; exact TauCeti.dvd_iff_toAdd_normalizedValuation_le ha hb

private lemma res_eq_zero_of_vE_pos {x : 𝒪[E]} (hpos : 0 < vE x) :
    IsLocalRing.residue 𝒪[E] x = 0 := by
  change Ideal.Quotient.mk 𝓂[E] x = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu; have := vE_of_isUnit hu; omega

private lemma vE_natCast_prime (p : ℕ) [Fact p.Prime] [TauCeti.FinitePadicExtension E p] :
    vE (p : 𝒪[E]) = TauCeti.absoluteRamificationIndex E p := by
  have : CharZero E := TauCeti.FinitePadicExtension.charZero E p
  have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpO : ((p : 𝒪[E]) : E) ≠ 0 := by simpa using hpE
  simp only [vE, hpO, ↓reduceDIte]
  rw [show Units.mk0 ((p : 𝒪[E]) : E) hpO = Units.mk0 (p : E) hpE by ext; simp,
    TauCeti.toAdd_normalizedValuation_natCast,
      ← TauCeti.absoluteRamificationIndex_eq_natCastValuation]

private lemma vE_pi_pow {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension E p]
    {e h : ℕ} (he : 0 < e) (hh : 0 < h) {π : 𝒪[E]} (hπ : π ^ e = (p : 𝒪[E]) ^ h) :
    (π : E) ≠ 0 ∧ (e : ℤ) * vE π = (h : ℤ) * vE (p : 𝒪[E]) ∧ IsLocalRing.residue 𝒪[E] π = 0 := by
  have : CharZero E := TauCeti.FinitePadicExtension.charZero E p
  have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpO : ((p : 𝒪[E]) : E) ≠ 0 := by simpa using hpE
  have hπE : (π : E) ≠ 0 := fun h0 ↦ pow_ne_zero h hpE <| by
    have h1 := congrArg (fun x : 𝒪[E] ↦ (x : E)) hπ
    push_cast at h1; rw [h0, zero_pow he.ne'] at h1; exact h1.symm
  have hveq : (e : ℤ) * vE π = (h : ℤ) * vE (p : 𝒪[E]) := by
    have := congrArg vE hπ; rwa [vE_pow hπE, vE_pow hpO] at this
  have hvp : 0 < vE (p : 𝒪[E]) := by
    rw [vE_natCast_prime p]; exact_mod_cast TauCeti.absoluteRamificationIndex_pos E p
  exact ⟨hπE, hveq, res_eq_zero_of_vE_pos (by nlinarith)⟩

private lemma res_comp_intCast (p : ℕ) [CharP 𝓀[E] p] :
    (IsLocalRing.residue 𝒪[E]).comp (algebraMap ℤ 𝒪[E]) =
      (ZMod.castHom dvd_rfl 𝓀[E]).comp (Int.castRingHom (ZMod p)) := by ext; simp

private lemma res_aeval_int {p : ℕ} [CharP 𝓀[E] p] (β : 𝒪[E]) (q : ℤ[X]) :
    IsLocalRing.residue 𝒪[E] (aeval β q) =
      eval₂ (ZMod.castHom dvd_rfl 𝓀[E]) (IsLocalRing.residue 𝒪[E] β) (modP p q) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, modP, Polynomial.eval₂_map, res_comp_intCast]

/-- Any monic integer polynomial splitting over a finite `p`-adic extension `E` factors into
linear factors over the ring of integers `𝒪[E]`. -/
theorem ore_splits_rootsO {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension E p]
    {h : ℤ[X]} (hh : h.Monic) (hsp : Polynomial.Splits (h.map (algebraMap ℤ E))) :
    ∃ R : Multiset 𝒪[E], h.map (algebraMap ℤ 𝒪[E]) = (R.map fun r ↦ X - C r).prod := by
  have hmem : ∀ r ∈ (h.map (algebraMap ℤ E)).roots, r ∈ 𝒪[E] := fun r hr ↦ by
    rw [TauCeti.integerRing_eq_integralClosure ℚ_[p] E]
    refine ⟨h.map (algebraMap ℤ 𝒪[ℚ_[p]]), hh.map _, ?_⟩
    rw [Polynomial.eval₂_map, show (algebraMap 𝒪[ℚ_[p]] E).comp (algebraMap ℤ 𝒪[ℚ_[p]]) =
      algebraMap ℤ E from Subsingleton.elim _ _, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots (hh.map (algebraMap ℤ E)).ne_zero).mp hr
  refine ⟨(h.map (algebraMap ℤ E)).roots.pmap (fun r hr ↦ ⟨r, hr⟩) hmem, ?_⟩
  apply Polynomial.map_injective (algebraMap 𝒪[E] E) Subtype.val_injective
  rw [Polynomial.map_map, show (algebraMap 𝒪[E] E).comp (algebraMap ℤ 𝒪[E]) = algebraMap ℤ E from
    Subsingleton.elim _ _, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_pmap]
  conv_lhs => rw [Polynomial.Splits.eq_prod_roots_of_monic hsp (hh.map (algebraMap ℤ E))]
  congr 1
  rw [show (fun (a : E) (ha : a ∈ 𝒪[E]) ↦
      ((Polynomial.map (algebraMap 𝒪[E] E)) ∘ fun r ↦ X - C r) ⟨a, ha⟩) =
      fun a _ ↦ X - C a from funext fun _ ↦ funext fun _ ↦ by simp; rfl, Multiset.pmap_eq_map]

private lemma ore_local_term_div {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension E p]
    {f Φ_φ : ℤ[X]} (hΦ_mon : Φ_φ.Monic) (hΦ_deg : 0 < Φ_φ.natDegree)
    (S : PhiNewtonSide p Φ_φ f) {π : 𝒪[E]} (hπ_pow : π ^ S.e = (p : 𝒪[E]) ^ S.h) :
    let c_min : 𝒪[E] := (p : 𝒪[E]) ^ S.y₀ * π ^ S.x₀
    IsLocalRing.residue 𝒪[E] π = 0 ∧
    ∃ dj : ℕ → 𝒪[E], ∀ j : ℕ, (phiAdicCoeff Φ_φ f j = 0 → dj j = 0) ∧
      (phiAdicCoeff Φ_φ f j ≠ 0 →
        (p : 𝒪[E]) ^ gaussPadicValNat p (phiAdicCoeff Φ_φ f j) * π ^ j = c_min * dj j ∧
        (∀ r ≤ S.deg, j = S.x₀ + r * S.e →
          gaussPadicValNat p (phiAdicCoeff Φ_φ f j) = S.y₀ - r * S.h → dj j = 1) ∧
        (S.e * S.y₀ + S.h * S.x₀ < S.e * gaussPadicValNat p (phiAdicCoeff Φ_φ f j) + S.h * j →
          IsLocalRing.residue 𝒪[E] (dj j) = 0)) := by
  classical
  have : CharZero E := TauCeti.FinitePadicExtension.charZero E p
  have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpO : ((p : 𝒪[E]) : E) ≠ 0 := by simpa using hpE
  have ⟨hπE, hvE_π, hπ_res⟩ := vE_pi_pow S.e_pos S.h_pos hπ_pow
  have hvp_pos : 0 < vE (p : 𝒪[E]) := by
    rw [vE_natCast_prime p]; exact_mod_cast TauCeti.absoluteRamificationIndex_pos E p
  let c_min : 𝒪[E] := (p : 𝒪[E]) ^ S.y₀ * π ^ S.x₀
  have hcmin_ne : (c_min : E) ≠ 0 := mul_ne_zero (pow_ne_zero _ hpE) (pow_ne_zero _ hπE)
  have hval_mon : ∀ a b : ℕ, (S.e : ℤ) * vE ((p : 𝒪[E]) ^ a * π ^ b) =
      ((S.e * a + S.h * b : ℕ) : ℤ) * vE (p : 𝒪[E]) := fun a b ↦ by
    rw [vE_mul (by push_cast; exact pow_ne_zero _ hpE) (by push_cast; exact pow_ne_zero _ hπE),
      vE_pow hpO, vE_pow hπE]; push_cast; linear_combination b * hvE_π
  refine ⟨hπ_res, ?_⟩
  have hex : ∀ j : ℕ, ∃ d_j : 𝒪[E], (phiAdicCoeff Φ_φ f j = 0 → d_j = 0) ∧
      (phiAdicCoeff Φ_φ f j ≠ 0 →
        (p : 𝒪[E]) ^ gaussPadicValNat p (phiAdicCoeff Φ_φ f j) * π ^ j = c_min * d_j ∧
        (∀ r ≤ S.deg, j = S.x₀ + r * S.e →
          gaussPadicValNat p (phiAdicCoeff Φ_φ f j) = S.y₀ - r * S.h → d_j = 1) ∧
        (S.e * S.y₀ + S.h * S.x₀ < S.e * gaussPadicValNat p (phiAdicCoeff Φ_φ f j) + S.h * j →
          IsLocalRing.residue 𝒪[E] d_j = 0)) := fun j ↦ by
    by_cases hj : phiAdicCoeff Φ_φ f j = 0
    · exact ⟨0, fun _ ↦ rfl, fun h ↦ absurd hj h⟩
    · let vj := gaussPadicValNat p (phiAdicCoeff Φ_φ f j)
      let cj : 𝒪[E] := (p : 𝒪[E]) ^ vj * π ^ j
      have hcj_ne : (cj : E) ≠ 0 := mul_ne_zero (pow_ne_zero _ hpE) (pow_ne_zero _ hπE)
      have hvcmin := hval_mon S.y₀ S.x₀; have hvcj := hval_mon vj j
      have : ((S.e * S.y₀ + S.h * S.x₀ : ℕ) : ℤ) ≤ ((S.e * vj + S.h * j : ℕ) : ℤ) := by
        exact_mod_cast (phiNewtonSide_supporting_line hΦ_mon hΦ_deg S j hj).1
      have : (0 : ℤ) < S.e := by exact_mod_cast S.e_pos
      rcases (vE_dvd_iff hcmin_ne hcj_ne).mpr (by nlinarith) with ⟨d_j, hd_j⟩
      refine ⟨d_j, fun h ↦ absurd h hj, fun _ ↦ ⟨hd_j, fun r hr hjeq hvjeq ↦ ?_, fun hlt_nat ↦ ?_⟩⟩
      · have hry : r * S.h ≤ S.y₀ := by
          have := (phiNewtonSide_props hΦ_mon hΦ_deg S).2.2.2.1; nlinarith
        have hcj_eq : cj = c_min := by
          dsimp [cj, c_min, vj]
          rw [hvjeq, hjeq, pow_add, mul_comm r S.e, pow_mul, hπ_pow, ← pow_mul, mul_comm S.h r,
            show (p : 𝒪[E]) ^ (S.y₀ - r * S.h) * (π ^ S.x₀ * (p : 𝒪[E]) ^ (r * S.h)) =
              ((p : 𝒪[E]) ^ (S.y₀ - r * S.h) * (p : 𝒪[E]) ^ (r * S.h)) * π ^ S.x₀ by ring,
            ← pow_add, show (S.y₀ - r * S.h) + r * S.h = S.y₀ by omega]
        exact mul_left_cancel₀ (fun (h0 : c_min = 0) ↦ hcmin_ne (by rw [h0]; rfl))
          (by rw [← hd_j, hcj_eq, mul_one] : c_min * d_j = c_min * 1)
      · have hd_ne : (d_j : E) ≠ 0 := fun h0 ↦ hcj_ne <|
          (congrArg (algebraMap 𝒪[E] E) hd_j).trans (by
            change (c_min : E) * (d_j : E) = 0; rw [h0, mul_zero])
        have hvd : vE cj = vE c_min + vE d_j := hd_j ▸ vE_mul hcmin_ne hd_ne
        have : ((S.e * S.y₀ + S.h * S.x₀ : ℕ) : ℤ) < ((S.e * vj + S.h * j : ℕ) : ℤ) := by
          exact_mod_cast hlt_nat
        exact res_eq_zero_of_vE_pos (by nlinarith)
  choose dj hdj using hex; exact ⟨dj, hdj⟩

private lemma ore_local_H_poly {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension E p]
    {f Φ_φ : ℤ[X]} (hΦ_mon : Φ_φ.Monic) (hΦ_deg : 0 < Φ_φ.natDegree)
    (S : PhiNewtonSide p Φ_φ f) {β π : 𝒪[E]} (hβ_root : aeval β Φ_φ = 0)
    (hπ_pow : π ^ S.e = (p : 𝒪[E]) ^ S.h) (τφ : ResField p Φ_φ →+* 𝓀[E])
    (hτq : ∀ q : ℤ[X], τφ (Ideal.Quotient.mk _ (modP p q)) =
      IsLocalRing.residue 𝒪[E] (aeval β q)) :
    let lin : 𝒪[E][X] := C β + C π * X; let c_min : 𝒪[E] := (p : 𝒪[E]) ^ S.y₀ * π ^ S.x₀
    let u1O : 𝒪[E] := aeval β Φ_φ.derivative
    ∃ H : 𝒪[E][X], (f.map (algebraMap ℤ 𝒪[E])).comp lin = C c_min * H ∧
      H.map (IsLocalRing.residue 𝒪[E]) = (C (IsLocalRing.residue 𝒪[E] u1O) * X) ^ S.x₀ *
        ((phiResidualPoly p Φ_φ f S).map τφ).comp ((C (IsLocalRing.residue 𝒪[E] u1O) * X) ^ S.e)
          := by
  classical
  let res : 𝒪[E] →+* 𝓀[E] := IsLocalRing.residue 𝒪[E]
  rcases ore_local_term_div hΦ_mon hΦ_deg S hπ_pow with ⟨hπ_res, dj, hdj⟩
  let lin : 𝒪[E][X] := C β + C π * X; let c_min : 𝒪[E] := (p : 𝒪[E]) ^ S.y₀ * π ^ S.x₀
  let u1O : 𝒪[E] := aeval β Φ_φ.derivative; let ac := phiAdicCoeff Φ_φ f
  let vp := gaussPadicValNat p
  have hlin_res : lin.map res = C (res β) := by simp [lin, res, hπ_res]
  have hcomp_res : ∀ q : ℤ[X],
      ((q.map (algebraMap ℤ 𝒪[E])).comp lin).map res = C (res (aeval β q)) := fun q ↦ by
    rw [Polynomial.map_comp, hlin_res, Polynomial.comp_C, Polynomial.map_map,
      Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]
  rcases aeval_add_taylor Φ_φ (C β) (C π * X) with ⟨R_t, hR_t⟩
  let U : 𝒪[E][X] := C u1O * X + C π * X ^ 2 * R_t
  have hΦ_comp : (Φ_φ.map (algebraMap ℤ 𝒪[E])).comp lin = C π * U := by
    have haeval_eq : ∀ q : ℤ[X], (q.map (algebraMap ℤ 𝒪[E])).comp lin = aeval lin q := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add _ _ ih₁ ih₂ => rw [Polynomial.map_add, Polynomial.add_comp, map_add, ih₁, ih₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X]
        congr 1
    have hC_eval : ∀ q : ℤ[X], aeval (C β : 𝒪[E][X]) q = C (aeval β q) := fun q ↦ by
      rw [Polynomial.aeval_def, Polynomial.aeval_def,
        show algebraMap ℤ 𝒪[E][X] = C.comp (algebraMap ℤ 𝒪[E]) from Subsingleton.elim _ _,
        ← Polynomial.hom_eval₂]
    have hR_t' : aeval lin Φ_φ =
        aeval (C β) Φ_φ + aeval (C β) Φ_φ.derivative * (C π * X) + (C π * X) ^ 2 * R_t := by
      simp only [Polynomial.aeval_def] at hR_t ⊢
      have hmap1 : @algebraMap ℤ 𝒪[E][X] _ _ (Ring.toIntAlgebra _) = Int.castRingHom _ :=
        Subsingleton.elim _ _
      have hmap2 : algebraMap ℤ 𝒪[E][X] = Int.castRingHom _ := Subsingleton.elim _ _
      rw [hmap1] at hR_t; rw [hmap2]; exact hR_t
    rw [haeval_eq Φ_φ, hR_t', hC_eval Φ_φ,
      hC_eval Φ_φ.derivative, hβ_root, map_zero, zero_add]; dsimp [U, u1O]; ring
  have hU_map : U.map res = C (res u1O) * X := by simp [U, res, hπ_res]
  let bj : ℕ → ℤ[X] := fun j ↦ divPowPrime p (vp (ac j)) (ac j)
  let H : 𝒪[E][X] := ∑ j ∈ Finset.range (f.natDegree + 1),
    C (dj j) * ((bj j).map (algebraMap ℤ 𝒪[E])).comp lin * U ^ j
  refine ⟨H, ?_, ?_⟩
  · have hsum := congrArg (fun q : ℤ[X] ↦ (q.map (algebraMap ℤ 𝒪[E])).comp lin)
      (sum_phiAdicCoeff_mul_pow hΦ_mon hΦ_deg f).symm
    rw [hsum, Polynomial.map_sum, Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.mul_comp, Polynomial.pow_comp,
      hΦ_comp, mul_pow, ← map_pow]
    by_cases hj : ac j = 0
    · rw [(hdj j).1 hj, show phiAdicCoeff Φ_φ f j = 0 from hj]; simp
    · have hdiv := congrArg (fun q : ℤ[X] ↦ (q.map (algebraMap ℤ 𝒪[E])).comp lin)
        (C_pow_mul_divPowPrime (p := p) (g := ac j) (m := vp (ac j)) (fun _ ↦ le_rfl)).symm
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.mul_comp, Polynomial.C_comp] at hdiv
      rw [show phiAdicCoeff Φ_φ f j = ac j from rfl, hdiv,
        show algebraMap ℤ 𝒪[E] ((p : ℤ) ^ vp (ac j)) = (p : 𝒪[E]) ^ vp (ac j) by simp]
      calc C ((p : 𝒪[E]) ^ vp (ac j)) * ((bj j).map (algebraMap ℤ 𝒪[E])).comp lin *
              (C (π ^ j) * U ^ j)
          = C ((p : 𝒪[E]) ^ vp (ac j) * π ^ j) *
              (((bj j).map (algebraMap ℤ 𝒪[E])).comp lin * U ^ j) := by rw [map_mul]; ring
        _ = C c_min * (C (dj j) * ((bj j).map (algebraMap ℤ 𝒪[E])).comp lin * U ^ j) := by
              rw [((hdj j).2 hj).1, map_mul]; ring
  · let S_idx : Finset ℕ := (Finset.range (S.deg + 1)).image fun r ↦ S.x₀ + r * S.e
    have hHmap : H.map res = ∑ j ∈ Finset.range (f.natDegree + 1),
        C (res (dj j)) * C (res (aeval β (bj j))) * (C (res u1O) * X) ^ j := by
      dsimp [H]; rw [Polynomial.map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
          show Int.castRingHom 𝒪[E] = algebraMap ℤ 𝒪[E] from Subsingleton.elim _ _,
          hcomp_res, Polynomial.map_pow, hU_map]
    change H.map res = _; rw [hHmap, ← Finset.sum_sdiff (side_idx_subset hΦ_mon hΦ_deg S)]
    have hrest0 : ∑ j ∈ (Finset.range (f.natDegree + 1)) \ S_idx,
        C (res (dj j)) * C (res (aeval β (bj j))) * (C (res u1O) * X) ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_sdiff] at hj
        by_cases ha_j : ac j = 0
        · rw [(hdj j).1 ha_j, map_zero, map_zero, zero_mul, zero_mul]
        · have hsup := phiNewtonSide_supporting_line hΦ_mon hΦ_deg S j ha_j
          have hgt : S.e * S.y₀ + S.h * S.x₀ < S.e * vp (ac j) + S.h * j :=
            lt_of_le_of_ne hsup.1 fun heq ↦ by
              rcases hsup.2.mp heq.symm with ⟨r, hr, hjeq, _⟩
              exact hj.2 (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), hjeq.symm⟩)
          rw [show res (dj j) = 0 from ((hdj j).2 ha_j).2.2 hgt, map_zero, zero_mul, zero_mul]
    rw [hrest0, zero_add, Finset.sum_image fun _ _ _ _ h ↦
      Nat.eq_of_mul_eq_mul_right S.e_pos (by omega)]
    rw [phiResidualPoly_def, Polynomial.map_sum, Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ S.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      hτq, pow_add, pow_mul]
    by_cases ha_r : ac (S.x₀ + r * S.e) = 0
    · rw [(hdj _).1 ha_r, show phiAdicCoeff Φ_φ f _ = 0 from ha_r]
      have hdiv0 : divPowPrime p (S.y₀ - r * S.h) 0 = 0 := by
        ext k; simp [divPowPrime_coeff]
      simp [hdiv0]
    · have hle := (phiNewtonSide_supporting_line hΦ_mon hΦ_deg S (S.x₀ + r * S.e) ha_r).1
      have hry : r * S.h ≤ S.y₀ := by
        have := (phiNewtonSide_props hΦ_mon hΦ_deg S).2.2.2.1; nlinarith
      have hv_ge : S.y₀ - r * S.h ≤ vp (ac (S.x₀ + r * S.e)) :=
        Nat.le_of_mul_le_mul_left (by zify [hry] at hle ⊢; nlinarith) S.e_pos
      by_cases hveq : vp (ac (S.x₀ + r * S.e)) = S.y₀ - r * S.h
      · rw [((hdj _).2 ha_r).2.1 r hr_le rfl hveq, map_one, map_one, one_mul]
        dsimp [bj]; rw [hveq]; ring
      · have hlt_v : S.y₀ - r * S.h < vp (ac (S.x₀ + r * S.e)) := by omega
        have hgt : S.e * S.y₀ + S.h * S.x₀ <
            S.e * vp (ac (S.x₀ + r * S.e)) + S.h * (S.x₀ + r * S.e) := by
          have : (0 : ℤ) < S.e := by exact_mod_cast S.e_pos
          zify [hry] at hlt_v ⊢; nlinarith
        have hd0 : res (dj (S.x₀ + r * S.e)) = 0 := ((hdj _).2 ha_r).2.2 hgt
        have hrhs0 : IsLocalRing.residue 𝒪[E] (aeval β (divPowPrime p (S.y₀ - r * S.h)
            (ac (S.x₀ + r * S.e)))) = 0 := by
          rw [← hτq, modP, divPowPrime_map_eq_zero_of_lt ha_r hlt_v, map_zero, map_zero]
        rw [hd0, show IsLocalRing.residue 𝒪[E] (aeval β (divPowPrime p _ _)) = 0 from hrhs0,
          map_zero, zero_mul, zero_mul, zero_mul, mul_zero]

/-- Local root extraction for Ore's theorem: given a splitting `Rf` of `f` over `𝒪[E]`, a root
`β ∈ 𝒪[E]` of `Φ_φ`, an element `π ∈ 𝒪[E]` with `π ^ S.e = p ^ S.h`, and a residual root `z₀`
satisfying `(Φ_φ'(β) * z₀) ^ S.e = γbar` with `R_S(γbar) = 0`, there exists a root `α ∈ Rf` of
the form `α = β + π * w_α` with `residue w_α = z₀`. -/
theorem ore_local_root_exists {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension E p]
    {f Φ_φ : ℤ[X]} (hΦ_mon : Φ_φ.Monic) (hΦ_deg : 0 < Φ_φ.natDegree)
    (hImax : (Ideal.span {Φ_φ.map (Int.castRingHom (ZMod p))}).IsMaximal)
    (S : PhiNewtonSide p Φ_φ f) {Rf : Multiset 𝒪[E]}
    (hRf : f.map (algebraMap ℤ 𝒪[E]) = (Rf.map fun r ↦ X - C r).prod)
    {β π : 𝒪[E]} (hβ_root : aeval β Φ_φ = 0) (hπ_pow : π ^ S.e = (p : 𝒪[E]) ^ S.h)
    (τφ : ((ZMod p)[X] ⧸ Ideal.span {Φ_φ.map (Int.castRingHom (ZMod p))}) →+* 𝓀[E])
    (hτq : ∀ q : ℤ[X], τφ (Ideal.Quotient.mk _ (q.map (Int.castRingHom (ZMod p)))) =
      IsLocalRing.residue 𝒪[E] (aeval β q))
    {γbar z₀ : 𝓀[E]} (hu1_ne : IsLocalRing.residue 𝒪[E] (aeval β Φ_φ.derivative) ≠ 0)
    (hγ_eq : (IsLocalRing.residue 𝒪[E] (aeval β Φ_φ.derivative) * z₀) ^ S.e = γbar)
    (hR_root : eval₂ τφ γbar (phiResidualPoly p Φ_φ f S) = 0) :
    ∃ α ∈ Rf, ∃ w_α : 𝒪[E], α = β + π * w_α ∧ IsLocalRing.residue 𝒪[E] w_α = z₀ := by
  classical
  have : CharZero E := TauCeti.FinitePadicExtension.charZero E p
  let res : 𝒪[E] →+* 𝓀[E] := IsLocalRing.residue 𝒪[E]
  have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ⟨hπE, _, _⟩ := vE_pi_pow S.e_pos S.h_pos hπ_pow
  let lin : 𝒪[E][X] := C β + C π * X; let c_min : 𝒪[E] := (p : 𝒪[E]) ^ S.y₀ * π ^ S.x₀
  have hcmin_ne : (c_min : E) ≠ 0 := mul_ne_zero (pow_ne_zero _ hpE) (pow_ne_zero _ hπE)
  rcases ore_local_H_poly hΦ_mon hΦ_deg S hβ_root hπ_pow τφ hτq with ⟨H, hf_eq_H, hH_map⟩
  have hH_ne : H.map res ≠ 0 := by
    rw [hH_map]; refine mul_ne_zero (pow_ne_zero _ ?_) ?_
    · intro h0; have := congrArg (fun q : 𝓀[E][X] ↦ q.coeff 1) h0; simp [hu1_ne] at this
    · let _ : Field (ResField p Φ_φ) := Ideal.Quotient.field _
      have hcd : (((phiResidualPoly p Φ_φ f S).map τφ).comp
          ((C (res (aeval β Φ_φ.derivative)) * X) ^ S.e)).natDegree = S.deg * S.e := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_map_eq_of_injective τφ.injective,
          phiResidualPoly_natDegree hΦ_mon hΦ_deg S, Polynomial.natDegree_pow,
          Polynomial.natDegree_C_mul_X _ hu1_ne, mul_one]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hcd
      have := (phiNewtonSide_props hΦ_mon hΦ_deg S).2.1; have := S.e_pos; nlinarith
  have hH_z0 : (H.map res).eval z₀ = 0 := by
    rw [hH_map]; simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, hγ_eq, ← Polynomial.eval₂_eq_eval_map, hR_root,
      mul_zero]
  have hlin_fac : ∀ α : 𝒪[E], ∃ c_α : 𝒪[E], ∃ p_α : 𝒪[E][X],
      (X - C α).comp lin = C c_α * p_α ∧ (c_α : E) ≠ 0 ∧ (p_α.map res).Monic ∧
      ((p_α.map res).eval z₀ = 0 → ∃ w_α : 𝒪[E], α = β + π * w_α ∧ res w_α = z₀) := fun α ↦ by
    by_cases hdiv : π ∣ α - β
    · rcases hdiv with ⟨w_α, hw_α⟩
      refine ⟨π, X - C w_α, ?_, hπE, by simp [Polynomial.monic_X_sub_C],
        fun hz ↦ ⟨w_α, by linear_combination hw_α, (sub_eq_zero.mp (by simpa using hz)).symm⟩⟩
      simp only [lin, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← map_mul]
      rw [show C β + C π * X - C α = C π * X + C (β - α) by simp [map_sub]; ring,
        show β - α = -(π * w_α) by linear_combination -hw_α, map_neg]; ring
    · have hne : ((α - β : 𝒪[E]) : E) ≠ 0 := fun h0 ↦
        hdiv ⟨0, by rw [mul_zero]; exact Subtype.ext h0⟩
      have hlt : vE (α - β) < vE π := by
        by_contra hge; push Not at hge; exact hdiv ((vE_dvd_iff hπE hne).mpr hge)
      rcases (vE_dvd_iff hne hπE).mpr hlt.le with ⟨t, ht⟩
      have ht_ne : (t : E) ≠ 0 := fun h0 ↦ hπE <|
        (congrArg (algebraMap 𝒪[E] E) ht).trans (by
          change ((α - β : 𝒪[E]) : E) * (t : E) = 0; rw [h0, mul_zero])
      have ht_res : res t = 0 := res_eq_zero_of_vE_pos (by have := ht ▸ vE_mul hne ht_ne; omega)
      refine ⟨β - α, 1 - C t * X, ?_, fun h0 ↦ hne (by
        have h1 : (β : E) - (α : E) = 0 := h0
        change (α : E) - (β : E) = 0; linear_combination -h1),
        by simp [ht_res], fun hz ↦ by simp [ht_res] at hz⟩
      simp only [lin, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, mul_one]
      rw [← mul_assoc, ← map_mul, show (β - α) * t = -π by linear_combination ht,
        map_neg, map_sub]; ring
  choose cα pα hfac hcα_ne hpα_mon hpα_root using hlin_fac
  let c_prod : 𝒪[E] := (Rf.map cα).prod; let P_poly : 𝒪[E][X] := (Rf.map pα).prod
  have hf_eq_P : (f.map (algebraMap ℤ 𝒪[E])).comp lin = C c_prod * P_poly := by
    rw [hRf, Polynomial.multiset_prod_comp, Multiset.map_map]
    have h1 : (Rf.map fun r ↦ (X - C r : 𝒪[E][X]).comp lin) = Rf.map fun r ↦ C (cα r) * pα r :=
      Multiset.map_congr rfl fun r _ ↦ hfac r
    change (Rf.map fun r ↦ (X - C r : 𝒪[E][X]).comp lin).prod = _
    rw [h1, Multiset.prod_map_mul, map_multiset_prod C, Multiset.map_map]; rfl
  have hcprod_ne : (c_prod : E) ≠ 0 := by
    dsimp [c_prod]; change (algebraMap 𝒪[E] E) (Rf.map cα).prod ≠ 0; rw [map_multiset_prod]
    exact Multiset.prod_ne_zero fun h0 ↦ by
      rcases Multiset.mem_map.mp h0 with ⟨_, h1, h2⟩
      rcases Multiset.mem_map.mp h1 with ⟨α, _, rfl⟩; exact hcα_ne α h2
  have hP_mon : ((Rf.map pα).prod.map res).Monic :=
    Multiset.induction_on Rf (by simp) fun a s ih ↦ by
      simpa [Polynomial.map_mul] using (hpα_mon a).mul ih
  have hcmH_eq : C c_min * H = C c_prod * P_poly := hf_eq_H.symm.trans hf_eq_P
  have hlt_abs : ∀ {a b : 𝒪[E]} {A B : 𝒪[E][X]}, (a : E) ≠ 0 → (b : E) ≠ 0 →
      C a * A = C b * B → vE a < vE b → A.map res = 0 := by
    intro a b A B ha hb heq hlt
    rcases (vE_dvd_iff ha hb).mpr hlt.le with ⟨t, ht⟩
    have hA : A = C t * B := mul_left_cancel₀
      (Polynomial.C_ne_zero.mpr fun (h0 : a = 0) ↦ ha (by rw [h0]; rfl))
      (by rw [heq, ht, map_mul, mul_assoc])
    have ht_ne : (t : E) ≠ 0 := fun h0 ↦ hb <|
      (congrArg (algebraMap 𝒪[E] E) ht).trans (by
        change (a : E) * (t : E) = 0; rw [h0, mul_zero])
    rw [hA, Polynomial.map_mul, Polynomial.map_C,
      res_eq_zero_of_vE_pos (by have := ht ▸ vE_mul ha ht_ne; omega), map_zero, zero_mul]
  have hveq_c : vE c_min = vE c_prod := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hH_ne (hlt_abs hcmin_ne hcprod_ne hcmH_eq hlt)
    · exact hP_mon.ne_zero (hlt_abs hcprod_ne hcmin_ne hcmH_eq.symm hgt)
  rcases (vE_dvd_iff hcmin_ne hcprod_ne).mpr hveq_c.le with ⟨u, hu⟩
  have hH_eq : H = C u * P_poly := mul_left_cancel₀
    (Polynomial.C_ne_zero.mpr fun (h0 : c_min = 0) ↦ hcmin_ne (by rw [h0]; rfl))
    (by rw [hcmH_eq, hu, map_mul, mul_assoc])
  have hu_res : res u ≠ 0 := fun hu0 ↦
    hH_ne (by rw [hH_eq, Polynomial.map_mul, Polynomial.map_C, hu0, map_zero, zero_mul])
  have hPz0 : (P_poly.map res).eval z₀ = 0 := by
    rw [hH_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_C] at hH_z0
    exact (mul_eq_zero.mp hH_z0).resolve_left hu_res
  dsimp [P_poly] at hPz0
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.eval_multiset_prod,
    Multiset.map_map, Multiset.prod_eq_zero_iff] at hPz0
  rcases Multiset.mem_map.mp hPz0 with ⟨α, hα_mem, hα0⟩
  rcases hpα_root α hα0 with ⟨w_α, hw_eq, hw_res⟩; exact ⟨α, hα_mem, w_α, hw_eq, hw_res⟩

private lemma ore_pullback_val_ratio {K : Type*} [Field K] [NumberField K]
    (ι_int : 𝓞 K →+* 𝒪[E]) (hι_inj : Function.Injective ι_int)
    {P : Ideal (𝓞 K)} (hP : P = Ideal.comap ι_int 𝓂[E]) (hP0 : P ≠ ⊥) :
    ∃ v0 : ℤ, 0 < v0 ∧ ∀ x : 𝓞 K, (ι_int x : E) ≠ 0 →
      vE (ι_int x) = (idealVal P x : ℤ) * v0 := by
  classical
  have hPprime : P.IsPrime := hP ▸ Ideal.IsPrime.comap ι_int
  rcases exists_mem_notMem_sq hPprime hP0 with ⟨πP, hπP_mem, hπP_notSq⟩
  have hπP0 : πP ≠ 0 := fun h ↦ hπP_notSq (h ▸ Ideal.zero_mem _)
  have hπP_val1 : idealVal P πP = 1 := by
    have := (mem_prime_pow_iff_le_idealVal hPprime hP0 hπP0 1).mp (by simpa)
    have := not_le.mp ((mem_prime_pow_iff_le_idealVal hPprime hP0 hπP0 2).not.mp hπP_notSq); omega
  have hιπ_ne : (ι_int πP : E) ≠ 0 := fun h0 ↦
    hπP0 (hι_inj ((Subtype.ext h0).trans (map_zero _).symm))
  let v0 : ℤ := vE (ι_int πP)
  have hv0_pos : 0 < v0 := lt_of_le_of_ne (vE_nonneg _) fun h0 ↦ by
    have hmem_m : ι_int πP ∈ 𝓂[E] := by rwa [hP, Ideal.mem_comap] at hπP_mem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem_m
    apply hmem_m; rw [TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one,
      show (ι_int πP : E) = (Units.mk0 (ι_int πP : E) hιπ_ne : E) from rfl,
      TauCeti.normalizedValuationWithZero_coe]
    have hv : (TauCeti.normalizedValuation E (Units.mk0 (ι_int πP : E) hιπ_ne)).toAdd = 0 := by
      simpa [v0, vE, hιπ_ne] using h0.symm
    rw [Multiplicative.toAdd.injective (show (TauCeti.normalizedValuation E _).toAdd =
      Multiplicative.toAdd 1 from hv)]; rfl
  have hP_sup : ∀ k : ℕ, P = Ideal.span {πP} ⊔ P ^ (k + 1) := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_one]; exact (sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hπP_mem)).symm
    | succ k ih =>
      have h2 := span_sup_prime_pow_succ_of_idealVal_eq hPprime hP0 hπP0 hπP_val1
      rw [pow_one] at h2
      refine le_antisymm ?_ (sup_le ((Ideal.span_singleton_le_iff_mem P).mpr hπP_mem)
        (Ideal.pow_le_self (Nat.succ_ne_zero _)))
      conv_lhs => rw [ih]
      refine sup_le le_sup_left ?_
      calc P ^ (k + 1) = P ^ k * (Ideal.span {πP} ⊔ P ^ 2) := by rw [pow_succ, h2]
        _ = P ^ k * Ideal.span {πP} ⊔ P ^ k * P ^ 2 := Ideal.mul_sup _ _ _
        _ ≤ Ideal.span {πP} ⊔ P ^ (k + 2) :=
            sup_le (Ideal.mul_le_right.trans le_sup_left) (by rw [← pow_add]; exact le_sup_right)
  have hpow_comap : ∀ m : ℕ, P ^ m ≤ Ideal.comap ι_int (𝓂[E] ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact Ideal.mul_le.mpr fun a ha b hb ↦ by
        rw [Ideal.mem_comap, map_mul]
        exact Ideal.mul_mem_mul (ih ha) (by rwa [hP, Ideal.mem_comap] at hb)
  have hdiv1 : ∀ y ∈ P, ι_int πP ∣ ι_int y := fun y hy ↦ by
    rcases TauCeti.exists_isUniformizer (K := E) with ⟨ϖu, hϖu⟩
    rcases (TauCeti.isUniformizer_iff_exists_irreducible E ϖu).mp hϖu with ⟨ϖ, hϖ_irr, _⟩
    have hy_sup : y ∈ Ideal.span {πP} ⊔ P ^ (v0.toNat + 1) := (hP_sup v0.toNat) ▸ hy
    rw [Submodule.mem_sup] at hy_sup; rcases hy_sup with ⟨u, hu, z, hz, rfl⟩
    rcases Ideal.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [map_add, map_mul]; refine dvd_add (dvd_mul_right _ _) ?_
    by_cases hz0 : (ι_int z : E) = 0
    · rw [show ι_int z = 0 from Subtype.ext hz0]; exact dvd_zero _
    · rcases (hϖ_irr.image_maximalIdeal_pow_eq_smul (v0.toNat + 1)).subset
        ⟨ι_int z, hpow_comap _ hz, rfl⟩ with ⟨w, hw, hweq⟩
      have hzw : ι_int z = ϖ ^ (v0.toNat + 1) * ⟨w, hw⟩ := Subtype.ext hweq.symm
      have hw_ne : (⟨w, hw⟩ : 𝒪[E]).1 ≠ 0 := fun h0 ↦ hz0 (by
        have := congrArg (algebraMap 𝒪[E] E) hzw
        change (ι_int z : E) = ((ϖ ^ (v0.toNat + 1) : 𝒪[E]) : E) * (⟨w, hw⟩ : 𝒪[E]).1 at this
        rw [h0, mul_zero] at this; exact this)
      have hϖ_ne : (ϖ : E) ≠ 0 := fun h0 ↦ hϖ_irr.ne_zero (Subtype.ext h0)
      have h1 : vE (ι_int z) = (v0.toNat + 1 : ℕ) * vE ϖ + vE ⟨w, hw⟩ := by
        rw [hzw, vE_mul (by push_cast; exact pow_ne_zero _ hϖ_ne) hw_ne, vE_pow hϖ_ne]
      have hvϖ : vE ϖ = 1 := by
        simp only [vE, hϖ_ne, ↓reduceDIte, TauCeti.normalizedValuation_irreducible hϖ_irr]; rfl
      refine (vE_dvd_iff hιπ_ne hz0).mpr ?_
      have := vE_nonneg (⟨w, hw⟩ : 𝒪[E]); change v0 ≤ _; rw [h1, hvϖ]; omega
  have hdiv_pow : ∀ (m : ℕ) (z : 𝓞 K), z ∈ P ^ m → ι_int πP ^ m ∣ ι_int z := fun m ↦ by
    induction m with
    | zero => intro z _; simp
    | succ m ih =>
      intro z hz; rw [pow_succ] at hz ⊢
      exact Submodule.mul_induction_on hz
        (fun a ha b hb ↦ by rw [map_mul]; exact mul_dvd_mul (ih a ha) (hdiv1 b hb))
        (fun _ _ ha hb ↦ by rw [map_add]; exact dvd_add ha hb)
  refine ⟨v0, hv0_pos, fun x hx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h0 ↦ hx (by rw [h0, map_zero]; rfl); let n := idealVal P x
  have hx_mem : x ∈ Ideal.span {πP ^ n} ⊔ P ^ (n + 1) := by
    rw [span_sup_prime_pow_succ_of_idealVal_eq hPprime hP0 (pow_ne_zero n hπP0)
      (by rw [idealVal_pow, hπP_val1, mul_one])]
    exact (mem_prime_pow_iff_le_idealVal hPprime hP0 hx0 n).mpr le_rfl
  rw [Submodule.mem_sup] at hx_mem; rcases hx_mem with ⟨u, hu, z, hz, hxz⟩
  rcases Ideal.mem_span_singleton.mp hu with ⟨c, rfl⟩
  have hc_notMem : c ∉ P := fun hcm ↦ by
    have h1 : x ∈ P ^ (n + 1) := hxz ▸ (P ^ (n + 1)).add_mem
      (by rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπP_mem n) hcm) hz
    have := (mem_prime_pow_iff_le_idealVal hPprime hP0 hx0 (n + 1)).mp h1; omega
  rcases hdiv_pow (n + 1) z hz with ⟨t, ht⟩
  have hιx : ι_int x = ι_int πP ^ n * (ι_int c + ι_int πP * t) := by
    rw [← hxz, map_add, map_mul, map_pow, ht, pow_succ]; ring
  have hunit : IsUnit (ι_int c + ι_int πP * t) := IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ by
    have hπm : ι_int πP ∈ 𝓂[E] := by rwa [hP, Ideal.mem_comap] at hπP_mem
    exact hc_notMem (by
      rw [hP, Ideal.mem_comap]; simpa using 𝓂[E].sub_mem hmem (𝓂[E].mul_mem_right t hπm))
  have hu_ne : ((ι_int c + ι_int πP * t : 𝒪[E]) : E) ≠ 0 := fun h0 ↦ hunit.ne_zero (Subtype.ext h0)
  rw [hιx, vE_mul (by push_cast; exact pow_ne_zero _ hιπ_ne) hu_ne, vE_pow hιπ_ne,
    vE_of_isUnit hunit, add_zero]

private lemma eq_of_monic_irred_eval_zero {F L : Type*} [Field F] [Field L] {f : F →+* L} {a : L}
    {p q : F[X]} (hpm : p.Monic) (hpi : Irreducible p) (hqm : q.Monic) (hqi : Irreducible q)
    (hp : eval₂ f a p = 0) (hq : eval₂ f a q = 0) : p = q := by
  let _ : Algebra F L := f.toAlgebra
  rcases hpi.dvd_iff.mp
    ((minpoly.eq_of_irreducible_of_monic hqi hq hqm).symm ▸ minpoly.dvd F a hp) with hu | hassoc
  · exact absurd hu hqi.not_isUnit
  · exact Polynomial.eq_of_monic_of_associated hpm hqm hassoc

/-- Ore-triple matching for a pulled-back prime: if `ι_int : 𝓞 K →+* 𝒪[E]` embeds `θ` as
`β + π * w_α` attached to an Ore triple `ω` and `P = comap ι_int 𝓂[E]` is attached to `ωP`, then
`ωP = ω`. -/
theorem ore_match_factor_of_local_root {K : Type*} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension E p] [CharP 𝓀[E] p]
    {θ : 𝓞 K} {Φ : (ZMod p)[X] → ℤ[X]} (hreg : IsPRegular p (minpoly ℤ θ) Φ)
    (ω ωP : OreFactorTriple p (minpoly ℤ θ) Φ) (ι_int : 𝓞 K →+* 𝒪[E])
    (hι_inj : Function.Injective ι_int)
    {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)} (hP : P.1 = Ideal.comap ι_int 𝓂[E])
    {β π w_α : 𝒪[E]} (hβ_root : aeval β (Φ ω.φ) = 0)
    (hπ_pow : π ^ ω.side.e = (p : 𝒪[E]) ^ ω.side.h) (hι_θ : ι_int θ = β + π * w_α)
    (τφ : ((ZMod p)[X] ⧸ Ideal.span {(Φ ω.φ).map (Int.castRingHom (ZMod p))}) →+* 𝓀[E])
    {βbar γbar z₀ : 𝓀[E]} (hβ_res : IsLocalRing.residue 𝒪[E] β = βbar)
    (hwα_res : IsLocalRing.residue 𝒪[E] w_α = z₀) (hz₀_ne : z₀ ≠ 0)
    (hτq : ∀ q : ℤ[X], τφ (Ideal.Quotient.mk _ (q.map (Int.castRingHom (ZMod p)))) =
      eval₂ (ZMod.castHom dvd_rfl 𝓀[E]) βbar (q.map (Int.castRingHom (ZMod p))))
    (hu1_ne : eval₂ (ZMod.castHom dvd_rfl 𝓀[E]) βbar ω.φ.derivative ≠ 0)
    (hγ_eq : (eval₂ (ZMod.castHom dvd_rfl 𝓀[E]) βbar ω.φ.derivative * z₀) ^ ω.side.e = γbar)
    (hψ_root : eval₂ τφ γbar ω.ψ = 0) (hΦP_mem : aeval θ (Φ ωP.φ) ∈ P.1)
    (hheP : ωP.side.h * P.1.ramificationIdx ℤ = idealVal P.1 (aeval θ (Φ ωP.φ)) * ωP.side.e)
    {g_lift z : 𝓞 K} (hz : z ∈ P.1 ^ (ωP.side.h * P.1.ramificationIdx ℤ + 1))
    (hstep : (aeval θ (Φ ωP.φ)) ^ ωP.side.e = g_lift * (p : 𝓞 K) ^ ωP.side.h + z)
    (hψP_kill : ∀ (σ : 𝓞 K ⧸ P.1 →+* 𝓀[E])
      (τ : ((ZMod p)[X] ⧸ Ideal.span {(Φ ωP.φ).map (Int.castRingHom (ZMod p))}) →+* 𝓀[E]),
      (∀ q : ℤ[X], τ (Ideal.Quotient.mk _ (q.map (Int.castRingHom (ZMod p)))) =
        σ (Ideal.Quotient.mk P.1 (aeval θ q))) →
      eval₂ τ (σ (Ideal.Quotient.mk P.1 g_lift)) ωP.ψ = 0) : ωP = ω := by
  classical
  have : CharZero E := TauCeti.FinitePadicExtension.charZero E p
  let res : 𝒪[E] →+* 𝓀[E] := IsLocalRing.residue 𝒪[E]
  obtain ⟨_, hΦ_map, _, _⟩ :=
    (isPRegular_iff p (minpoly ℤ θ) Φ).mp hreg ω.φ ω.φ_monic ω.φ_irred ω.φ_dvd
  have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpO : ((p : 𝒪[E]) : E) ≠ 0 := by simpa using hpE
  have ⟨hπE, hv_πp, hπ_res⟩ := vE_pi_pow ω.side.e_pos ω.side.h_pos hπ_pow
  have hα_res : res (ι_int θ) = βbar := by
    rw [hι_θ, map_add, map_mul, hπ_res, zero_mul, add_zero, hβ_res]
  let σ : 𝓞 K ⧸ P.1 →+* 𝓀[E] := Ideal.Quotient.lift P.1 (res.comp ι_int) fun x hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rwa [hP, Ideal.mem_comap] at hx)
  have hσ_aeval : ∀ q : ℤ[X], σ (Ideal.Quotient.mk P.1 (aeval θ q)) =
      eval₂ (ZMod.castHom dvd_rfl 𝓀[E]) βbar (q.map (Int.castRingHom (ZMod p))) := fun q ↦ by
    change res (ι_int (aeval θ q)) = _
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hα_res,
      Polynomial.eval₂_map]
    congr 1; ext; simp [res]
  have hφ_eq : ωP.φ = ω.φ := eq_of_monic_irred_eval_zero ωP.φ_monic ωP.φ_irred ω.φ_monic ω.φ_irred
    (by rw [← ((isPRegular_iff p (minpoly ℤ θ) Φ).mp hreg ωP.φ ωP.φ_monic ωP.φ_irred ωP.φ_dvd).2.1,
      ← hσ_aeval, Ideal.Quotient.eq_zero_iff_mem.mpr hΦP_mem, map_zero])
    (by rw [← hΦ_map, ← hτq (Φ ω.φ), Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
      map_zero])
  cases ωP with | mk φP hφP_mon hφP_irr hφP_dvd SP ψP hψP_mon hψP_irr hψP_dvd =>
  cases ω with | mk φ₀ hφ₀_mon hφ₀_irr hφ₀_dvd S₀ ψ₀ hψ₀_mon hψ₀_irr hψ₀_dvd =>
  dsimp at hφ_eq; subst hφ_eq
  rcases ore_pullback_val_ratio ι_int hι_inj hP (primeOver_basic P).1 with ⟨v0, hv0_pos, hv_ratio⟩
  rcases aeval_add_taylor (Φ φP) β (π * w_α) with ⟨r_t, hr_t⟩
  let u_α : 𝒪[E] := aeval β (Φ φP).derivative * w_α + π * w_α ^ 2 * r_t
  have hΦα_eq : ι_int (aeval θ (Φ φP)) = π * u_α := by
    have h1 : ι_int (aeval θ (Φ φP)) = aeval (ι_int θ) (Φ φP) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def]
      congr 1; exact Subsingleton.elim _ _
    rw [h1, hι_θ, hr_t, hβ_root, zero_add]; dsimp [u_α]; ring
  have huα_res : res u_α = eval₂ (ZMod.castHom dvd_rfl 𝓀[E]) βbar φP.derivative * z₀ := by
    dsimp [u_α]; rw [map_add, map_mul, map_mul, map_mul, hπ_res, zero_mul, zero_mul, add_zero,
      hwα_res, show res (aeval β (Φ φP).derivative) = _ from hβ_res ▸ res_aeval_int β _,
      modP, ← Polynomial.derivative_map, hΦ_map]
  have huα_unit : IsUnit u_α := IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦
    mul_ne_zero hu1_ne hz₀_ne (huα_res ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have huα_ne : (u_α : E) ≠ 0 := fun h0 ↦ huα_unit.ne_zero (Subtype.ext h0)
  have hΦα_ne : (ι_int (aeval θ (Φ φP)) : E) ≠ 0 := hΦα_eq ▸ mul_ne_zero hπE huα_ne
  have hv_Φα : vE (ι_int (aeval θ (Φ φP))) = vE π := by
    rw [hΦα_eq, vE_mul hπE huα_ne, vE_of_isUnit huα_unit, add_zero]
  have hv_p : vE (p : 𝒪[E]) = (P.1.ramificationIdx ℤ : ℤ) * v0 := by
    have h := hv_ratio (p : 𝓞 K) (by simpa using hpO)
    rwa [(primeOver_basic P).2.2.1, map_natCast] at h
  have hS_eq : SP = S₀ := by
    have hv1 := hv_ratio (aeval θ (Φ φP)) hΦα_ne; rw [hv_Φα] at hv1
    have hcross : (S₀.e : ℤ) * idealVal P.1 (aeval θ (Φ φP)) =
        (S₀.h : ℤ) * P.1.ramificationIdx ℤ :=
      mul_right_cancel₀ hv0_pos.ne' (by
        have : (S₀.e : ℤ) * ((idealVal P.1 (aeval θ (Φ φP)) : ℤ) * v0) =
            (S₀.h : ℤ) * ((P.1.ramificationIdx ℤ : ℤ) * v0) := by rw [← hv1, ← hv_p, hv_πp]
        linarith)
    apply phiNewtonSide_eq_of_slope
    have h1 : (SP.h : ℝ) * P.1.ramificationIdx ℤ = idealVal P.1 (aeval θ (Φ φP)) * SP.e := by
      exact_mod_cast hheP
    have h2 : (S₀.e : ℝ) * idealVal P.1 (aeval θ (Φ φP)) = S₀.h * P.1.ramificationIdx ℤ := by
      exact_mod_cast hcross
    have : P.1.IsPrime := P.2.1; have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
    have hposP : (0 : ℝ) < P.1.ramificationIdx ℤ :=
      Nat.cast_pos.mpr (Ideal.ramificationIdx_pos (R := ℤ) (q := P.1))
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr SP.e_pos.ne') (Nat.cast_ne_zero.mpr S₀.e_pos.ne')]
    have hmulP : ((SP.h : ℝ) * S₀.e - S₀.h * SP.e) * P.1.ramificationIdx ℤ = 0 := by
      linear_combination S₀.e * h1 + SP.e * h2
    have := (mul_eq_zero.mp hmulP).resolve_right hposP.ne'; linarith
  subst hS_eq
  have hglift_res : res (ι_int g_lift) = γbar := by
    have hstep_E := congrArg ι_int hstep
    rw [map_pow, map_add, map_mul, map_pow, map_natCast, hΦα_eq, mul_pow, hπ_pow] at hstep_E
    have hdiff_eq : (p : 𝒪[E]) ^ SP.h * (u_α ^ SP.e - ι_int g_lift) = ι_int z := by
      linear_combination hstep_E
    have hdiff_mem : u_α ^ SP.e - ι_int g_lift ∈ 𝓂[E] := by
      by_contra hnot
      have hu_d : IsUnit (u_α ^ SP.e - ι_int g_lift) := IsLocalRing.notMem_maximalIdeal.mp hnot
      have hd_ne : ((u_α ^ SP.e - ι_int g_lift : 𝒪[E]) : E) ≠ 0 := fun h0 ↦
        hu_d.ne_zero (Subtype.ext h0)
      have hz_ne : (ι_int z : E) ≠ 0 := by
        rw [← congrArg Subtype.val hdiff_eq]; push_cast
        exact mul_ne_zero (pow_ne_zero SP.h hpE) hd_ne
      have hz0 : z ≠ 0 := fun h0 ↦ hz_ne (by rw [h0, map_zero]; rfl)
      have hvz_ge : ((SP.h * P.1.ramificationIdx ℤ + 1 : ℕ) : ℤ) * v0 ≤ vE (ι_int z) := by
        rw [hv_ratio z hz_ne]
        have : ((SP.h * P.1.ramificationIdx ℤ + 1 : ℕ) : ℤ) ≤ idealVal P.1 z := by
          exact_mod_cast (mem_prime_pow_iff_le_idealVal P.2.1 (primeOver_basic P).1 hz0 _).mp hz
        nlinarith
      have hvz_eq : vE (ι_int z) = (SP.h : ℤ) * (P.1.ramificationIdx ℤ * v0) := by
        rw [← hdiff_eq, vE_mul (by push_cast; exact pow_ne_zero _ hpE) hd_ne, vE_pow hpO,
          vE_of_isUnit hu_d, add_zero, hv_p]
      push_cast at hvz_ge; nlinarith
    have h0 : res (u_α ^ SP.e - ι_int g_lift) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff_mem
    rw [map_sub, map_pow, huα_res, hγ_eq, sub_eq_zero] at h0; exact h0.symm
  have : (Ideal.span {modP p (Φ φP)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (by simpa [modP, hΦ_map] using hφP_irr)
  let _ : Field (ResField p (Φ φP)) := Ideal.Quotient.field _
  exact oreFactorTriple_ext rfl rfl (heq_of_eq <| eq_of_monic_irred_eval_zero hψP_mon hψP_irr
    hψ₀_mon hψ₀_irr (by
      have h := hψP_kill σ τφ fun q ↦ (hτq q).trans (hσ_aeval q).symm
      change eval₂ τφ (res (ι_int g_lift)) ψP = 0 at h; rwa [hglift_res] at h) hψ_root)

end LocalField

end

end PaperLib.NumberTheory.RamanujanOreDumas
