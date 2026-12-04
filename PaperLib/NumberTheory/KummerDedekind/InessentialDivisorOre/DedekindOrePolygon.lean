/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.KummerDedekind.InessentialDivisorOre.PhiNewtonPolygon
public import TauCeti.NumberTheory.NumberField.Index.CommonIndexDivisor

import PaperLib.FieldTheory.Finite.IrreducibleCount
import PaperLib.NumberTheory.NumberField.IndexForm.FieldIndex
import PaperLib.NumberTheory.KummerDedekind.InessentialDivisorOre.OreLocalLifting
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.WorkedExamples.DedekindCubic.PrimesOverTwo

/-!
# Dedekind's Common Index Divisor Criterion, Cubic Example, and Ore's Newton Polygon Theorem

This module proves three foundational results in algebraic number theory, building on the
`Φ`-Newton polygon API in `PhiNewtonPolygon` and the local-field lifting machinery in
`OreLocalLifting`:

1. **Dedekind's prime-splitting criterion and degree bound**: a rational prime `p` is a common index
   divisor of `K` iff some `d > 0` has more primes of `𝓞 K` above `p` of inertia degree `d` than
   monic irreducibles of degree `d` over `ZMod p`; in particular `p < [K : ℚ]`.
2. **Dedekind's non-monogenic cubic field**: for `K = ℚ(θ)` with minimal polynomial
   `X³ - X² - 2X - 8`, `2` is a common index divisor and `𝓞 K` has no power integral basis.
3. **Ore's `Φ`-Newton polygon prime ideal factorization theorem**: for `p`-regular `minpoly ℤ θ`,
   primes of `𝓞 K` over `p` biject with Ore triples `(φ, S, ψ)` satisfying `e = S.e` and
   `f = deg(φ) * deg(ψ)`.

## Main results

* `PaperLib.NumberTheory.KummerDedekind.dedekind_commonIndexDivisor_splittingCriterion`:
  Dedekind–Hensel prime-splitting characterization of common index divisors.
* `PaperLib.NumberTheory.KummerDedekind.lt_finrank_of_isCommonIndexDivisor`: degree bound
  `p < [K : ℚ]` for any common index divisor `p`.
* `PaperLib.NumberTheory.KummerDedekind.dedekindCubic_twoIsCommonIndexDivisor`: in Dedekind's cubic
  field defined by `X³ - X² - 2X - 8`, `2` is a common index divisor and no power integral basis
  exists.
* `PaperLib.NumberTheory.KummerDedekind.exists_dedekindCubic_nonmonogenic`: existence of a cubic
  number field with common index divisor `2` and non-monogenic ring of integers.
* `PaperLib.NumberTheory.KummerDedekind.ore_pRegularNewtonPolygon_primeFactorization`: Ore's
  `Φ`-Newton polygon prime ideal factorization bijection and degree identity for `p`-regular
  minimal polynomials.
* `PaperLib.NumberTheory.KummerDedekind.example_ore_twoRegular_quadratic`: concrete `2`-regular
  Eisenstein quadratic illustration `X² + 2`.

## References

* R. Dedekind, *Über den Zusammenhang zwischen der Theorie der Ideale und der Theorie der höheren
  Congruenzen*, Abh. Königl. Ges. Wiss. Göttingen 23 (1878), 1--23.
* K. Hensel, *Arithmetische Untersuchungen über die gemeinsamen außerwesentlichen
  Discriminantentheiler einer Gattung*, J. Reine Angew. Math. 113 (1894), 128--160.
* Ø. Ore, *Newtonsche Polygone in der Theorie der algebraischen Körper*, Math. Ann. 99 (1928),
  84--117.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Springer-Verlag, Berlin, Ch. I, §8 & Ch. III, §2, Exercise 1,
  doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Graduate
  Texts in Mathematics 138, Springer-Verlag, Berlin, Ch. 4 & Ch. 6 (§6.2),
  doi:10.1007/978-3-662-02945-9.

## Tags

common index divisor, Dedekind cubic, Newton polygon, Ore factorization, prime splitting
-/

public section

open scoped Polynomial NumberField ValuativeRel IsNonarchimedeanLocalField
open Polynomial (X C aeval eval eval₂)
open UniqueFactorizationMonoid (normalizedFactors)
open PaperLib.NumberTheory.RamanujanOreDumas

namespace PaperLib.NumberTheory.KummerDedekind

/-! ### Section 1: Dedekind's Prime-Splitting Criterion and Degree Bound -/

/-- **Dedekind's Prime-Splitting Criterion** (Dedekind 1878 / Hensel 1894): a rational prime `p`
is a common index divisor of a number field `K` iff some `d > 0` has more primes of `𝓞 K` over
`p` of inertia degree `d` than monic irreducible polynomials of degree `d` over `ZMod p`. -/
theorem dedekind_commonIndexDivisor_splittingCriterion
    (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    TauCeti.NumberField.IsCommonIndexDivisor p K ↔
      ∃ d : ℕ, 0 < d ∧
        (Polynomial.monicIrreduciblesOfDegree (ZMod p) d).ncard <
          (TauCeti.NumberField.primesOverOfInertiaDeg K p d).ncard :=
  PaperLib.NumberField.isCommonIndexDivisor_iff_exists_ncard_lt_ncard p K

/-- **Classical Degree Bound for Common Index Divisors**: if a rational prime `p` is a common
index divisor of a number field `K`, then `p < [K : ℚ]`. -/
theorem lt_finrank_of_isCommonIndexDivisor
    (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (h : TauCeti.NumberField.IsCommonIndexDivisor p K) : p < Module.finrank ℚ K := by
  classical
  rcases (dedekind_commonIndexDivisor_splittingCriterion K p).mp h with ⟨d, hd, hlt⟩
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : p ≤ d * (Polynomial.monicIrreduciblesOfDegree (ZMod p) d).ncard := by
    by_cases hd1 : d = 1
    · subst hd1; rw [one_mul, Polynomial.ncard_monicIrreduciblesOfDegree_one, Nat.card_zmod]
    · have h2 := Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount (K := ZMod p) hd
      rw [Nat.card_zmod, Polynomial.monicIrreducibleCount_def, Nat.card_coe_set_eq] at h2
      have : p ^ 2 ≤ p ^ d := Nat.pow_le_pow_right (by omega) (by omega); nlinarith
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 K)).fintype
  let Fd := Finset.univ.filter fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
    P.1.inertiaDeg ℤ = d
  have hFd : Fd.card = (TauCeti.NumberField.primesOverOfInertiaDeg K p d).ncard := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext P
    simp [Fd, TauCeti.NumberField.mem_primesOverOfInertiaDeg_iff]
  have h3 : d * Fd.card ≤ Module.finrank ℚ K := by
    rw [← NumberField.RingOfIntegers.rank K,
      ← Ideal.sum_ramification_inertia_eq_finrank (p := Ideal.span {(p : ℤ)}) (S := 𝓞 K)]
    calc d * Fd.card = ∑ _P ∈ Fd, d := by simp [mul_comm]
      _ ≤ ∑ P ∈ Fd, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := Finset.sum_le_sum fun P hP ↦ by
          have : P.1.IsPrime := P.2.1; have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
          rw [(Finset.mem_filter.mp hP).2]
          exact Nat.le_mul_of_pos_left d (Ideal.ramificationIdx_pos (R := ℤ) (q := P.1))
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  rw [hFd] at h3; have := Nat.mul_le_mul_left d hlt; nlinarith

/-! ### Section 2: Dedekind's Historic Non-Monogenic Cubic Example -/

private lemma exists_numberField_of_monic_irred {fZ : ℤ[X]} (hfZ : fZ.Monic)
    (hirr : Irreducible (fZ.map (algebraMap ℤ ℚ))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      minpoly ℤ θ = fZ ∧ Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  have : Fact (Irreducible (fZ.map (algebraMap ℤ ℚ))) := ⟨hirr⟩
  let K := AdjoinRoot (fZ.map (algebraMap ℤ ℚ))
  have : Module.Finite ℚ K := Module.Finite.of_basis (AdjoinRoot.powerBasis hirr.ne_zero).basis
  have : NumberField K := {}
  let θK : K := AdjoinRoot.root (fZ.map (algebraMap ℤ ℚ))
  have hrootQ : aeval θK (fZ.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root _
  let θ : 𝓞 K := ⟨θK, fZ, hfZ, by rwa [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ]⟩
  refine ⟨K, inferInstance, inferInstance, θ,
    Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective ?_, ?_⟩
  · rw [← NumberField.RingOfIntegers.minpoly_rat_coe]
    exact (minpoly.eq_of_irreducible_of_monic hirr hrootQ (hfZ.map _)).symm
  · rw [eq_top_iff]; intro x _; rcases AdjoinRoot.mk_surjective x with ⟨q, rfl⟩
    rw [← AdjoinRoot.aeval_eq, Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨q, rfl⟩

/-- **Dedekind's Historic Non-Monogenic Cubic Field** (Dedekind 1878): if `θ ∈ 𝓞 K` generates `K`
over `ℚ` with minimal polynomial `X³ - X² - 2X - 8`, then `2` is a common index divisor of `K`
and `𝓞 K` admits no power integral basis. -/
theorem dedekindCubic_twoIsCommonIndexDivisor
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 3 - X ^ 2 - C 2 * X - C 8)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    TauCeti.NumberField.IsCommonIndexDivisor 2 K ∧
      ∀ α : TauCeti.NumberField.IntegralPrimitiveElement K, α.adjoin ≠ ⊤ :=
  let hcid := TauCeti.NumberField.dedekindCubic_isCommonIndexDivisor_two hmin hgen
  ⟨hcid, fun α ↦ hcid.adjoin_ne_top (by norm_num) α⟩

/-- Existence of Dedekind's non-monogenic cubic field: there exists a cubic number field `K` in
which `2` is a common index divisor and `𝓞 K` is not monogenic. -/
theorem exists_dedekindCubic_nonmonogenic :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 3 ∧ TauCeti.NumberField.IsCommonIndexDivisor 2 K ∧
      ∀ α : TauCeti.NumberField.IntegralPrimitiveElement K, α.adjoin ≠ ⊤ := by
  let fZ : ℤ[X] := X ^ 3 - X ^ 2 - C 2 * X - C 8
  have hfZ_mon : fZ.Monic := by unfold fZ; monicity!
  have hfZ_deg : fZ.natDegree = 3 := by unfold fZ; compute_degree!
  have hfQ_irr : Irreducible (fZ.map (algebraMap ℤ ℚ)) :=
    hfZ_mon.irreducible_map_of_natDegree_eq_three hfZ_deg fun m hm ↦ by
      have hval : (m : ZMod 3) ^ 3 - (m : ZMod 3) ^ 2 - 2 * (m : ZMod 3) - 8 = 0 := by
        simpa [fZ] using congrArg (Int.cast (R := ZMod 3)) hm
      generalize (m : ZMod 3) = x at hval; fin_cases x <;> contradiction
  obtain ⟨K, _, _, θ, hminZ, hgen⟩ := exists_numberField_of_monic_irred hfZ_mon hfQ_irr
  have hmain := dedekindCubic_twoIsCommonIndexDivisor hminZ hgen
  exact ⟨K, inferInstance, inferInstance,
    TauCeti.NumberField.dedekindCubic_finrank_eq_three hminZ hgen, hmain.1, hmain.2⟩

/-! ### Section 3: Ore's `Φ`-Newton Polygon Prime Ideal Factorization Theorem -/

private noncomputable abbrev modP (p : ℕ) (q : ℤ[X]) : (ZMod p)[X] :=
  q.map (Int.castRingHom (ZMod p))

private abbrev ResField (p : ℕ) (Φ : ℤ[X]) :=
  (ZMod p)[X] ⧸ Ideal.span {Φ.map (Int.castRingHom (ZMod p))}

private lemma aeval_sum_phiAdicCoeff_mul_pow {K : Type*} [Field K] {θ : 𝓞 K} {Φ_φ : ℤ[X]}
    (hΦ_mon : Φ_φ.Monic) (hΦ_deg : 0 < Φ_φ.natDegree) :
    ∑ j ∈ Finset.range ((minpoly ℤ θ).natDegree + 1),
      aeval θ (phiAdicCoeff Φ_φ (minpoly ℤ θ) j) * (aeval θ Φ_φ) ^ j = 0 := by
  have h := congrArg (aeval θ) (sum_phiAdicCoeff_mul_pow hΦ_mon hΦ_deg (minpoly ℤ θ))
  rw [show aeval θ (minpoly ℤ θ) = 0 from minpoly.aeval ℤ θ, map_sum] at h
  simpa [map_mul, map_pow] using h

section OreGlobal
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

private lemma ore_prime_side {θ : 𝓞 K} {Φ_φ : ℤ[X]}
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (hΦ_mon : Φ_φ.Monic) (hΦ_deg : 0 < Φ_φ.natDegree) (ha0 : phiAdicCoeff Φ_φ (minpoly ℤ θ) 0 ≠ 0)
    (hΦθ_mem : aeval θ Φ_φ ∈ P.1) (hΦθ_ne : aeval θ Φ_φ ≠ 0)
    (hval_small : ∀ g : ℤ[X], g ≠ 0 → g.natDegree < Φ_φ.natDegree →
      aeval θ g ≠ 0 ∧ idealVal P.1 (aeval θ g) = gaussPadicValNat p g * P.1.ramificationIdx ℤ) :
    ∃ S : PhiNewtonSide p Φ_φ (minpoly ℤ θ),
      S.e ∣ P.1.ramificationIdx ℤ ∧
      S.h * P.1.ramificationIdx ℤ = idealVal P.1 (aeval θ Φ_φ) * S.e := by
  classical
  set f := minpoly ℤ θ; set eP := P.1.ramificationIdx ℤ
  set φθ := aeval θ Φ_φ; set w := idealVal P.1 φθ
  set ac := phiAdicCoeff Φ_φ f; set vp := gaussPadicValNat p
  have ⟨hP0, _, _, _⟩ := primeOver_basic P
  have : P.1.IsPrime := P.2.1; have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
  have heP_pos : 0 < eP := Ideal.ramificationIdx_pos (R := ℤ) (q := P.1)
  have hw_pos : 0 < w := (mem_prime_pow_iff_le_idealVal P.2.1 hP0 hΦθ_ne 1).mp (by simpa)
  -- Step 1: Minimal P-adic valuation among Φ_φ-adic terms is attained at least twice.
  let J := (Finset.range (f.natDegree + 1)).filter fun j ↦ ac j ≠ 0
  have hJ0 : 0 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ha0⟩
  let valT : ℕ → ℕ := fun j ↦ vp (ac j) * eP + j * w
  let M := (J.image valT).min' (Finset.image_nonempty.mpr ⟨0, hJ0⟩)
  let Jmin := J.filter fun j ↦ valT j = M
  have hM_le : ∀ j ∈ J, M ≤ valT j := fun j hj ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
  have hJmin_ne : Jmin.Nonempty :=
    let ⟨j, hj, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ (Finset.image_nonempty.mpr ⟨0, hJ0⟩))
    ⟨j, Finset.mem_filter.mpr ⟨hj, he⟩⟩
  have hterm : ∀ j ∈ J, aeval θ (ac j) * φθ ^ j ≠ 0 ∧
      idealVal P.1 (aeval θ (ac j) * φθ ^ j) = valT j := fun j hj ↦ by
    have ⟨hn, hv⟩ := hval_small _ (Finset.mem_filter.mp hj).2
      (phiAdicCoeff_natDegree_lt hΦ_mon hΦ_deg f j)
    exact ⟨mul_ne_zero hn (pow_ne_zero j hΦθ_ne),
      by rw [idealVal_mul P.1 hn (pow_ne_zero j hΦθ_ne), idealVal_pow, hv]⟩
  have hJmin_two : 2 ≤ Jmin.card := by
    by_contra hlt; rcases hJmin_ne with ⟨j₀, hj₀⟩
    have hj₀_eq : Jmin = {j₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj₀, fun j hj ↦ by
      by_contra hne; have := Finset.one_lt_card.mpr ⟨j₀, hj₀, j, hj, fun h ↦ hne h.symm⟩; omega⟩
    have hsum0 : ∑ j ∈ J, aeval θ (ac j) * φθ ^ j = 0 := by
      rw [← aeval_sum_phiAdicCoeff_mul_pow (θ := θ) hΦ_mon hΦ_deg]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
      have : ac j = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
      simp [this]
    have hother : ∑ j ∈ J.erase j₀, aeval θ (ac j) * φθ ^ j ∈ P.1 ^ (M + 1) :=
      Ideal.sum_mem _ fun j hj ↦ by
        have hjJ := Finset.mem_of_mem_erase hj
        have hne : valT j ≠ M := fun heq ↦
          (Finset.mem_erase.mp hj).1 (by
            have hjM : j ∈ Jmin := Finset.mem_filter.mpr ⟨hjJ, heq⟩
            simpa [hj₀_eq] using hjM)
        exact (mem_prime_pow_iff_le_idealVal P.2.1 hP0 (hterm j hjJ).1 (M + 1)).mpr
          (by have := hM_le j hjJ; rw [(hterm j hjJ).2]; omega)
    have hj₀_in : aeval θ (ac j₀) * φθ ^ j₀ ∈ P.1 ^ (M + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mp hj₀).1] at hsum0
      convert (P.1 ^ (M + 1)).neg_mem hother using 1; linear_combination hsum0
    have := (mem_prime_pow_iff_le_idealVal P.2.1 hP0
      (hterm j₀ (Finset.mem_filter.mp hj₀).1).1 (M + 1)).mp hj₀_in
    rw [(hterm j₀ (Finset.mem_filter.mp hj₀).1).2, (Finset.mem_filter.mp hj₀).2] at this; omega
  -- Step 2: Lower convex envelope agrees with the supporting line on `[j₁, j₂]`.
  let j₁ := Jmin.min' hJmin_ne; let j₂ := Jmin.max' hJmin_ne
  have hj₁_mem := Finset.min'_mem Jmin hJmin_ne; have hj₂_mem := Finset.max'_mem Jmin hJmin_ne
  have hj₁_lt_j₂ : j₁ < j₂ := lt_of_le_of_ne (Finset.min'_le Jmin j₂ hj₂_mem) fun heq ↦ by
    have := Finset.card_le_card (show Jmin ⊆ {j₁} from fun j hj ↦ Finset.mem_singleton.mpr <|
      le_antisymm ((Finset.le_max' Jmin j hj).trans heq.symm.le) (Finset.min'_le Jmin j hj))
    simp only [Finset.card_singleton] at this; omega
  set N := phiNewtonPolygon p Φ_φ f
  have ha := isAdmissible_phiAdicVal (p := p) hΦ_mon hΦ_deg f
  have hconv : TauCeti.IsConvexSeq N := by
    rw [show N = _ from phiNewtonPolygon_def p Φ_φ f]
    exact TauCeti.isConvexSeq_lowerConvexEnvelope (fun j ↦ gaussPadicVal p (ac j))
  have hePR : (0 : ℝ) < eP := Nat.cast_pos.mpr heP_pos
  let L : ℕ → WithTop ℝ := fun j ↦ (((M : ℝ) / eP + (-(w : ℝ) / eP) * (j : ℝ) : ℝ) : WithTop ℝ)
  have hL_le : L ≤ fun j ↦ gaussPadicVal p (ac j) := fun j ↦ by
    by_cases hj0 : ac j = 0
    · simp [hj0]
    · have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr <| by
        by_contra hgt; push Not at hgt
        exact hj0 (phiAdicCoeff_eq_zero_of_lt hΦ_mon hΦ_deg (by nlinarith)), hj0⟩
      have h1 : (M : ℝ) ≤ vp (ac j) * (eP : ℝ) + j * (w : ℝ) := by exact_mod_cast hM_le j hjJ
      change L j ≤ gaussPadicVal p (ac j)
      rw [gaussPadicVal_of_ne_zero p hj0, ← WithTop.coe_natCast]
      change (((M : ℝ) / eP + (-(w : ℝ) / eP) * (j : ℝ) : ℝ) : WithTop ℝ) ≤ _
      rw [WithTop.coe_le_coe,
        show (M : ℝ) / eP + (-(w : ℝ) / eP) * j = ((M : ℝ) - j * w) / eP by ring,
        div_le_iff₀ hePR]; linarith
  have hL_le_N : L ≤ N := by
    rw [show N = _ from phiNewtonPolygon_def p Φ_φ f]
    exact TauCeti.le_lowerConvexEnvelope (TauCeti.isConvexSeq_affine _ _) hL_le
  have hN_eq_L : ∀ j ∈ Jmin, N j = L j := fun j hj ↦ le_antisymm (by
    rw [show N = _ from phiNewtonPolygon_def p Φ_φ f]
    exact (TauCeti.lowerConvexEnvelope_le ha j).trans <| by
      rw [gaussPadicVal_of_ne_zero p (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2,
        ← WithTop.coe_natCast]
      change _ ≤ (((M : ℝ) / eP + (-(w : ℝ) / eP) * (j : ℝ) : ℝ) : WithTop ℝ)
      rw [WithTop.coe_le_coe]
      have h1 : (vp (ac j) : ℝ) * eP + j * w = M := by exact_mod_cast (Finset.mem_filter.mp hj).2
      field_simp; linarith) (hL_le_N j)
  -- Step 3: Extract the negative-slope side `S` and deduce `S.e ∣ e(P / p)`.
  have hN_j11 := hconv.eq_affine_of_affine_le (hN_eq_L j₁ hj₁_mem) (hN_eq_L j₂ hj₂_mem)
    (Nat.le_succ j₁) hj₁_lt_j₂ (hL_le_N (j₁ + 1))
  have hj₁_ed : j₁ ∈ TauCeti.finiteEdges N := TauCeti.mem_finiteEdges.mpr
    ⟨by rw [hN_eq_L j₁ hj₁_mem]; exact WithTop.coe_ne_top, by rw [hN_j11]; exact WithTop.coe_ne_top⟩
  have hj₁_sl : TauCeti.unitSlope N j₁ = -(w : ℝ) / eP := by
    rw [TauCeti.unitSlope_def, hN_eq_L j₁ hj₁_mem, hN_j11]
    change ((M : ℝ) / eP + (-(w : ℝ) / eP) * ((j₁ + 1 : ℕ) : ℝ)) -
      ((M : ℝ) / eP + (-(w : ℝ) / eP) * (j₁ : ℝ)) = _; push_cast; ring
  rcases exists_phiNewtonSide_of_neg_slope hΦ_mon hΦ_deg hj₁_ed
    (hj₁_sl ▸ div_neg_of_neg_of_pos (neg_lt_zero.mpr (Nat.cast_pos.mpr hw_pos)) hePR) with
    ⟨S, hSx0, hSx1⟩
  have hsl_eq := (((phiNewtonSide_props hΦ_mon hΦ_deg S).2.2.2.2.2.2.2 j₁).mpr
    ⟨hSx0, hSx1⟩).2.symm.trans hj₁_sl
  have h1 := congrArg (fun r : ℝ ↦ -r * (S.e * eP)) hsl_eq
  have : (S.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.e_pos.ne'
  have : (eP : ℝ) ≠ 0 := hePR.ne'; field_simp at h1
  have hhe : S.h * eP = w * S.e := by exact_mod_cast (show (S.h : ℝ) * eP = w * S.e by linarith)
  exact ⟨S, S.coprime_he.symm.dvd_of_dvd_mul_left ⟨w, by linarith⟩, hhe⟩

private lemma ore_prime_residual_sum_mem {θ : 𝓞 K} {Φ_φ : ℤ[X]}
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) (hΦ_mon : Φ_φ.Monic) (hΦ_deg : 0 < Φ_φ.natDegree)
    (hΦθ_ne : aeval θ Φ_φ ≠ 0) (S : PhiNewtonSide p Φ_φ (minpoly ℤ θ))
    (hhe : S.h * P.1.ramificationIdx ℤ = idealVal P.1 (aeval θ Φ_φ) * S.e)
    (hval_small : ∀ g : ℤ[X], g ≠ 0 → g.natDegree < Φ_φ.natDegree →
      aeval θ g ≠ 0 ∧ idealVal P.1 (aeval θ g) = gaussPadicValNat p g * P.1.ramificationIdx ℤ)
    {g_lift z : 𝓞 K} (hz : z ∈ P.1 ^ (S.h * P.1.ramificationIdx ℤ + 1))
    (hstep : (aeval θ Φ_φ) ^ S.e = g_lift * (p : 𝓞 K) ^ S.h + z) :
    (∑ r ∈ Finset.range (S.deg + 1), aeval θ (divPowPrime p (S.y₀ - r * S.h)
      (phiAdicCoeff Φ_φ (minpoly ℤ θ) (S.x₀ + r * S.e))) * g_lift ^ r) ∈ P.1 := by
  classical
  let f := minpoly ℤ θ; let eP := P.1.ramificationIdx ℤ; let φθ := aeval θ Φ_φ
  let ac := phiAdicCoeff Φ_φ f; let w := idealVal P.1 φθ
  let n₀ := S.h * eP; let M := S.y₀ * eP + S.x₀ * w
  have ⟨hP0, _, hvalp, _⟩ := primeOver_basic P
  have : P.1.IsPrime := P.2.1; have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
  have hp_ne : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rcases S.coprime_he.symm.dvd_of_dvd_mul_left (n := eP) ⟨w, by linarith⟩ with ⟨q, hq_eq⟩
  have heP_pos : 0 < eP := Ideal.ramificationIdx_pos (R := ℤ) (q := P.1)
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left (hq_eq ▸ heP_pos)
  have hw_eq : w = S.h * q := Nat.eq_of_mul_eq_mul_right S.e_pos
    (by rw [← hhe]; change S.h * eP = S.h * q * S.e; rw [hq_eq]; ring)
  -- Step 1: Inductive congruences `φθ ^ (r * S.e) ≡ g_lift ^ r * p ^ (r * S.h) (mod P ^ (r*n₀+1))`.
  have hcongr : ∀ r : ℕ,
      φθ ^ (r * S.e) - g_lift ^ r * (p : 𝓞 K) ^ (r * S.h) ∈ P.1 ^ (r * n₀ + 1) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      have hΦr : φθ ^ (r * S.e) ∈ P.1 ^ (r * n₀) := (mem_prime_pow_iff_le_idealVal P.2.1 hP0
        (pow_ne_zero _ hΦθ_ne) _).mpr (by
          rw [idealVal_pow]; change _ ≤ r * S.e * w; dsimp [n₀]; rw [hq_eq, hw_eq]; nlinarith)
      have hpr : (p : 𝓞 K) ^ S.h ∈ P.1 ^ n₀ :=
        (mem_prime_pow_iff_le_idealVal P.2.1 hP0 (pow_ne_zero _ hp_ne) n₀).mpr
          (by rw [idealVal_pow, hvalp])
      rw [show φθ ^ ((r + 1) * S.e) - g_lift ^ (r + 1) * (p : 𝓞 K) ^ ((r + 1) * S.h) =
          φθ ^ (r * S.e) * z +
            (φθ ^ (r * S.e) - g_lift ^ r * (p : 𝓞 K) ^ (r * S.h)) * (g_lift * (p : 𝓞 K) ^ S.h) by
        rw [show (r + 1) * S.e = r * S.e + S.e by ring, pow_add, hstep,
          show (r + 1) * S.h = r * S.h + S.h by ring, pow_add]; ring]
      exact (P.1 ^ ((r + 1) * n₀ + 1)).add_mem
        (by rw [show (r + 1) * n₀ + 1 = r * n₀ + (n₀ + 1) by ring, pow_add]
            exact Ideal.mul_mem_mul hΦr hz)
        (by rw [show (r + 1) * n₀ + 1 = (r * n₀ + 1) + n₀ by ring, pow_add]
            exact Ideal.mul_mem_mul ih ((P.1 ^ n₀).mul_mem_left g_lift hpr))
  -- Step 2: Terms outside the supporting side `S` lie in `P ^ (M + 1)`.
  let base : 𝓞 K := (p : 𝓞 K) ^ S.y₀ * φθ ^ S.x₀
  have hbase_ne : base ≠ 0 := mul_ne_zero (pow_ne_zero _ hp_ne) (pow_ne_zero _ hΦθ_ne)
  have hbase_val : idealVal P.1 base = M := by
    rw [idealVal_mul P.1 (pow_ne_zero _ hp_ne) (pow_ne_zero _ hΦθ_ne),
      idealVal_pow, idealVal_pow, hvalp]
  have hsum_all : ∑ j ∈ Finset.range (f.natDegree + 1), aeval θ (ac j) * φθ ^ j = 0 :=
    aeval_sum_phiAdicCoeff_mul_pow (θ := θ) hΦ_mon hΦ_deg
  let S_idx : Finset ℕ := (Finset.range (S.deg + 1)).image fun r ↦ S.x₀ + r * S.e
  have hrest : ∑ j ∈ (Finset.range (f.natDegree + 1)) \ S_idx,
      aeval θ (ac j) * φθ ^ j ∈ P.1 ^ (M + 1) :=
    Ideal.sum_mem _ fun j hj ↦ by
      rw [Finset.mem_sdiff] at hj
      by_cases ha_j : ac j = 0
      · simp [ha_j]
      · have ⟨ha_ne, ha_val⟩ := hval_small _ ha_j (phiAdicCoeff_natDegree_lt hΦ_mon hΦ_deg f j)
        have hsup := phiNewtonSide_supporting_line hΦ_mon hΦ_deg S j ha_j
        have hlt_s : S.e * S.y₀ + S.h * S.x₀ < S.e * gaussPadicValNat p (ac j) + S.h * j :=
          lt_of_le_of_ne hsup.1 fun heq ↦ by
            rcases hsup.2.mp heq.symm with ⟨r, hr, hjeq, _⟩
            exact hj.2 (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), hjeq.symm⟩)
        refine (mem_prime_pow_iff_le_idealVal P.2.1 hP0
          (mul_ne_zero ha_ne (pow_ne_zero j hΦθ_ne)) _).mpr ?_
        rw [idealVal_mul P.1 ha_ne (pow_ne_zero j hΦθ_ne), idealVal_pow, ha_val]
        change M + 1 ≤ gaussPadicValNat p (ac j) * eP + j * w
        dsimp [M]; rw [hq_eq, hw_eq]; nlinarith [hlt_s, hq_pos]
  have hS_sum : ∑ j ∈ S_idx, aeval θ (ac j) * φθ ^ j ∈ P.1 ^ (M + 1) := by
    rw [← Finset.sum_sdiff (side_idx_subset hΦ_mon hΦ_deg S)] at hsum_all
    convert (P.1 ^ (M + 1)).neg_mem hrest using 1; linear_combination hsum_all
  -- Step 3: Factor out `base` on `S_idx` and conclude the residual sum lies in `P`.
  let d : ℕ → 𝓞 K := fun r ↦ aeval θ (divPowPrime p (S.y₀ - r * S.h) (ac (S.x₀ + r * S.e)))
  have hdiff : (∑ r ∈ Finset.range (S.deg + 1), d r * g_lift ^ r) * base -
      ∑ j ∈ S_idx, aeval θ (ac j) * φθ ^ j ∈ P.1 ^ (M + 1) := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right S.e_pos (by omega),
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun r hr ↦ ?_
    have hr_le : r ≤ S.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hry : r * S.h ≤ S.y₀ := by
      have := (phiNewtonSide_props hΦ_mon hΦ_deg S).2.2.2.1; nlinarith
    have hdiv : aeval θ (ac (S.x₀ + r * S.e)) = (p : 𝓞 K) ^ (S.y₀ - r * S.h) * d r := by
      have h := congrArg (aeval θ) (C_pow_mul_divPowPrime (p := p)
        (g := ac (S.x₀ + r * S.e)) (m := S.y₀ - r * S.h)
        fun ha_ne ↦ Nat.le_of_mul_le_mul_left (by
          have hle := (phiNewtonSide_supporting_line hΦ_mon hΦ_deg S (S.x₀ + r * S.e) ha_ne).1
          zify [hry] at hle ⊢; nlinarith) S.e_pos).symm
      rw [map_mul, Polynomial.aeval_C] at h; simpa [map_pow, d] using h
    have hp_eq : (p : 𝓞 K) ^ S.y₀ = (p : 𝓞 K) ^ (S.y₀ - r * S.h) * (p : 𝓞 K) ^ (r * S.h) := by
      rw [← pow_add, show (S.y₀ - r * S.h) + r * S.h = S.y₀ by omega]
    rw [hdiv, pow_add φθ,
      show d r * g_lift ^ r * base -
          (p : 𝓞 K) ^ (S.y₀ - r * S.h) * d r * (φθ ^ S.x₀ * φθ ^ (r * S.e)) =
        -(d r * (((p : 𝓞 K) ^ (S.y₀ - r * S.h) * φθ ^ S.x₀) *
          (φθ ^ (r * S.e) - g_lift ^ r * (p : 𝓞 K) ^ (r * S.h)))) by
      dsimp [base]; rw [hp_eq]; ring]
    refine (P.1 ^ (M + 1)).neg_mem ((P.1 ^ (M + 1)).mul_mem_left _ ?_)
    have hpref : (p : 𝓞 K) ^ (S.y₀ - r * S.h) * φθ ^ S.x₀ ∈
        P.1 ^ ((S.y₀ - r * S.h) * eP + S.x₀ * w) :=
      (mem_prime_pow_iff_le_idealVal P.2.1 hP0
        (mul_ne_zero (pow_ne_zero _ hp_ne) (pow_ne_zero _ hΦθ_ne)) _).mpr
        (by rw [idealVal_mul P.1 (pow_ne_zero _ hp_ne) (pow_ne_zero _ hΦθ_ne),
          idealVal_pow, idealVal_pow, hvalp])
    rw [show M + 1 = ((S.y₀ - r * S.h) * eP + S.x₀ * w) + (r * n₀ + 1) by
      dsimp [M, n₀]; zify [hry]; ring, pow_add]
    exact Ideal.mul_mem_mul hpref (hcongr r)
  let S_sum : 𝓞 K := ∑ r ∈ Finset.range (S.deg + 1), d r * g_lift ^ r
  have hprod_mem : S_sum * base ∈ P.1 ^ (M + 1) := by
    simpa [S_sum] using (P.1 ^ (M + 1)).add_mem hdiff hS_sum
  by_contra hnot; change S_sum ∉ P.1 at hnot
  have hs0 : S_sum ≠ 0 := fun h ↦ hnot (h ▸ Ideal.zero_mem P.1)
  have hvs : idealVal P.1 S_sum = 0 := by
    by_contra hne
    exact hnot (by
      simpa [S_sum] using (mem_prime_pow_iff_le_idealVal P.2.1 hP0 hs0 1).mpr
        (Nat.pos_of_ne_zero hne))
  have hvm := (mem_prime_pow_iff_le_idealVal P.2.1 hP0 (mul_ne_zero hs0 hbase_ne) (M + 1)).mp
    hprod_mem
  rw [idealVal_mul P.1 hs0 hbase_ne, hvs, hbase_val, zero_add] at hvm; omega

private lemma ore_primeToFactor_exists {θ : 𝓞 K} {Φ : (ZMod p)[X] → ℤ[X]}
    (hreg : IsPRegular p (minpoly ℤ θ) Φ) (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    ∃ ω : OreFactorTriple p (minpoly ℤ θ) Φ,
      ω.side.e ∣ P.1.ramificationIdx ℤ ∧ ω.φ.natDegree * ω.ψ.natDegree ∣ P.1.inertiaDeg ℤ ∧
      aeval θ (Φ ω.φ) ∈ P.1 ∧
      ω.side.h * P.1.ramificationIdx ℤ = idealVal P.1 (aeval θ (Φ ω.φ)) * ω.side.e ∧
      ∃ (g_lift z : 𝓞 K), z ∈ P.1 ^ (ω.side.h * P.1.ramificationIdx ℤ + 1) ∧
        (aeval θ (Φ ω.φ)) ^ ω.side.e = g_lift * (p : 𝓞 K) ^ ω.side.h + z ∧
        ∀ (L : Type) [Field L] (σ : 𝓞 K ⧸ P.1 →+* L) (τ : ResField p (Φ ω.φ) →+* L),
          (∀ q : ℤ[X], τ (Ideal.Quotient.mk _ (modP p q)) =
            σ (Ideal.Quotient.mk P.1 (aeval θ q))) →
          eval₂ τ (σ (Ideal.Quotient.mk P.1 g_lift)) ω.ψ = 0 := by
  classical
  -- Step 1: Set up the residue field `𝓞 K ⧸ P` and minimal polynomial `φ` of `θbar`.
  let f := minpoly ℤ θ; have hf_mon : f.Monic := minpoly.monic (IsIntegral.of_finite ℤ θ)
  have ⟨hP0, hPmax, hvalp, hcardP⟩ := primeOver_basic P
  have : P.1.IsPrime := P.2.1; have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
  have : P.1.IsMaximal := hPmax; let _ : Field (𝓞 K ⧸ P.1) := Ideal.Quotient.field P.1
  have : Finite (𝓞 K ⧸ P.1) := Nat.finite_of_card_ne_zero
    (by rw [hcardP]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let _ : Fintype (𝓞 K ⧸ P.1) := Fintype.ofFinite _
  have : CharP (𝓞 K ⧸ P.1) p := ⟨fun n ↦ by
    rw [← map_natCast (Ideal.Quotient.mk P.1), Ideal.Quotient.eq_zero_iff_mem,
      show (n : 𝓞 K) ∈ P.1 ↔ (n : ℤ) ∈ P.1.under ℤ by simp [Ideal.under],
      ← Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := P.1), Ideal.mem_span_singleton,
      Int.natCast_dvd_natCast]⟩
  let ιp : ZMod p →+* (𝓞 K ⧸ P.1) := ZMod.castHom dvd_rfl (𝓞 K ⧸ P.1)
  let _ : Algebra (ZMod p) (𝓞 K ⧸ P.1) := ιp.toAlgebra
  let θbar : 𝓞 K ⧸ P.1 := Ideal.Quotient.mk P.1 θ
  have hmk_aeval : ∀ q : ℤ[X],
      Ideal.Quotient.mk P.1 (aeval θ q) = aeval θbar (modP p q) := fun q ↦ by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, modP, Polynomial.eval₂_map,
      Polynomial.hom_eval₂]; congr 1; ext; simp [ιp, RingHom.algebraMap_toAlgebra]
  let φ : (ZMod p)[X] := minpoly (ZMod p) θbar
  have hφ_mon : φ.Monic := minpoly.monic (IsIntegral.of_finite _ θbar)
  have hφ_irr : Irreducible φ := minpoly.irreducible (IsIntegral.of_finite _ θbar)
  have hφ_dvd : φ ∣ modP p f := minpoly.dvd (ZMod p) θbar <| by
    rw [← hmk_aeval f, show aeval θ f = 0 from minpoly.aeval ℤ θ, map_zero]
  obtain ⟨hΦ_mon, hΦ_map, ha0, _⟩ := (isPRegular_iff p f Φ).mp hreg φ hφ_mon hφ_irr hφ_dvd
  have hΦ_deg : 0 < (Φ φ).natDegree := by
    rw [← hΦ_mon.natDegree_map (Int.castRingHom (ZMod p)), hΦ_map]; exact hφ_irr.natDegree_pos
  have hΦθ_mem : aeval θ (Φ φ) ∈ P.1 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk_aeval, modP, hΦ_map]
    exact minpoly.aeval (ZMod p) θbar
  have hΦθ_ne : aeval θ (Φ φ) ≠ 0 := fun h0 ↦ by
    have hdeg_le : (Φ φ).natDegree ≤ f.natDegree := by
      rw [← hΦ_mon.natDegree_map (Int.castRingHom (ZMod p)), hΦ_map,
        ← hf_mon.natDegree_map (Int.castRingHom (ZMod p))]
      exact Polynomial.natDegree_le_of_dvd hφ_dvd (hf_mon.map _).ne_zero
    have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf_mon hΦ_mon
      (minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite ℤ θ) h0) hdeg_le
    exact ha0 (by rw [phiAdicCoeff_zero, heq, Polynomial.modByMonic_eq_zero_iff_dvd hf_mon])
  -- Step 2: Compute `idealVal P` on small-degree lifts and extract the side `S`.
  have hval_small : ∀ g : ℤ[X], g ≠ 0 → g.natDegree < (Φ φ).natDegree →
      aeval θ g ≠ 0 ∧ idealVal P.1 (aeval θ g) = gaussPadicValNat p g * P.1.ramificationIdx ℤ := by
    intro g hg hlt; let v := gaussPadicValNat p g; let g₀ := divPowPrime p v g
    have hg0_notMem : aeval θ g₀ ∉ P.1 := fun hmem ↦
      not_le_of_gt ((Polynomial.natDegree_map_le.trans (divPowPrime_natDegree_le p v g)).trans_lt
        (hlt.trans_eq (by rw [← hΦ_mon.natDegree_map (Int.castRingHom (ZMod p)), hΦ_map])))
        (Polynomial.natDegree_le_of_dvd
          (minpoly.dvd (ZMod p) θbar
            (by rw [← hmk_aeval, Ideal.Quotient.eq_zero_iff_mem.mpr hmem]))
          (divPowPrime_map_ne_zero hg))
    have hg0_ne : aeval θ g₀ ≠ 0 := fun h ↦ hg0_notMem (h ▸ Ideal.zero_mem P.1)
    have hvg0 : idealVal P.1 (aeval θ g₀) = 0 := by
      by_contra hne
      exact hg0_notMem (by
        simpa using (mem_prime_pow_iff_le_idealVal P.2.1 hP0 hg0_ne 1).mpr (Nat.pos_of_ne_zero hne))
    have hge : aeval θ g = (p : 𝓞 K) ^ v * aeval θ g₀ := by
      have h := congrArg (aeval θ)
        (C_pow_mul_divPowPrime (p := p) (g := g) (m := v) (fun _ ↦ le_rfl)).symm
      rw [map_mul, Polynomial.aeval_C] at h; simpa [map_pow] using h
    have hpv_ne : (p : 𝓞 K) ^ v ≠ 0 :=
      pow_ne_zero v (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact ⟨hge ▸ mul_ne_zero hpv_ne hg0_ne,
      by rw [hge, idealVal_mul P.1 hpv_ne hg0_ne, idealVal_pow, hvalp, hvg0, add_zero]⟩
  obtain ⟨S, he_dvd, hhe⟩ := ore_prime_side P hΦ_mon hΦ_deg ha0 hΦθ_mem hΦθ_ne hval_small
  -- Step 3: Lift `(Φ φ)(θ) ^ S.e` via `(p ^ S.h) ⊔ P ^ (S.h * eP + 1)` and factor `ψ`.
  have hp_sh_ne : (p : 𝓞 K) ^ S.h ≠ 0 :=
    pow_ne_zero S.h (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hΦe_mem : (aeval θ (Φ φ)) ^ S.e ∈ P.1 ^ (S.h * P.1.ramificationIdx ℤ) :=
    (mem_prime_pow_iff_le_idealVal P.2.1 hP0 (pow_ne_zero S.e hΦθ_ne) _).mpr
      (by rw [idealVal_pow, mul_comm S.e, ← hhe])
  rw [← span_sup_prime_pow_succ_of_idealVal_eq P.2.1 hP0 hp_sh_ne (by rw [idealVal_pow, hvalp]),
    Submodule.mem_sup] at hΦe_mem
  rcases hΦe_mem with ⟨u, hu, z, hz, huz⟩; rcases Ideal.mem_span_singleton.mp hu with ⟨g_lift, rfl⟩
  have hres_mem := ore_prime_residual_sum_mem P hΦ_mon hΦ_deg hΦθ_ne S hhe hval_small
    (g_lift := g_lift) hz (by linear_combination -huz)
  have : (Ideal.span {modP p (Φ φ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (by simpa [modP, hΦ_map] using hφ_irr)
  let _ : Field (ResField p (Φ φ)) := Ideal.Quotient.field _
  let ιφ : ResField p (Φ φ) →+* (𝓞 K ⧸ P.1) :=
    Ideal.Quotient.lift _ (aeval θbar).toRingHom fun q hq ↦ by
      rw [Ideal.mem_span_singleton, hΦ_map] at hq; rcases hq with ⟨t, rfl⟩; simp [φ, minpoly.aeval]
  let _ : Algebra (ResField p (Φ φ)) (𝓞 K ⧸ P.1) := ιφ.toAlgebra
  have : IsScalarTower (ZMod p) (ResField p (Φ φ)) (𝓞 K ⧸ P.1) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change ιp x = ιφ (Ideal.Quotient.mk _ (C x)); rw [Ideal.Quotient.lift_mk]
      exact (Polynomial.aeval_C θbar x).symm
  let γ : 𝓞 K ⧸ P.1 := Ideal.Quotient.mk P.1 g_lift
  have hγ_root : aeval γ (phiResidualPoly p (Φ φ) f S) = 0 := by
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hres_mem; rw [map_sum] at h0; rw [← h0]
    rw [phiResidualPoly_def, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow,
        hmk_aeval]; rfl
  -- Step 4: Tower degree divisibility `φ.natDegree * ψ.natDegree ∣ f(P / p)` and field maps.
  let ψ : (ResField p (Φ φ))[X] := minpoly (ResField p (Φ φ)) γ
  have hdeg_dvd : φ.natDegree * ψ.natDegree ∣ P.1.inertiaDeg ℤ := by
    have hfin_kP : Module.finrank (ZMod p) (𝓞 K ⧸ P.1) = P.1.inertiaDeg ℤ := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := 𝓞 K ⧸ P.1)
      rw [← Nat.card_eq_fintype_card, hcardP, ZMod.card] at h1
      exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h1).symm
    have hfin_Fφ : Module.finrank (ZMod p) (ResField p (Φ φ)) = φ.natDegree := by
      have : Fact (Irreducible (modP p (Φ φ))) := ⟨by simpa [modP, hΦ_map] using hφ_irr⟩
      change Module.finrank (ZMod p) (AdjoinRoot (modP p (Φ φ))) = _
      rw [(AdjoinRoot.powerBasis (Fact.out : Irreducible _).ne_zero).finrank,
        AdjoinRoot.powerBasis_dim, modP, hΦ_map]
    have ht1 := Module.finrank_mul_finrank (ZMod p) (ResField p (Φ φ)) (𝓞 K ⧸ P.1)
    have ht2 := Module.finrank_mul_finrank (ResField p (Φ φ))
      (IntermediateField.adjoin (ResField p (Φ φ)) {γ}) (𝓞 K ⧸ P.1)
    rw [hfin_kP, hfin_Fφ] at ht1
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite _ γ)] at ht2
    exact ⟨_, by rw [← ht1, ← ht2, mul_assoc]⟩
  refine ⟨⟨φ, hφ_mon, hφ_irr, hφ_dvd, S, ψ, minpoly.monic (IsIntegral.of_finite _ γ),
    minpoly.irreducible (IsIntegral.of_finite _ γ), minpoly.dvd _ γ hγ_root⟩,
    he_dvd, hdeg_dvd, hΦθ_mem, hhe, g_lift, z, hz, by linear_combination -huz, fun L _ σ τ hστ ↦ ?_⟩
  have hcomp : τ = σ.comp ιφ := RingHom.ext fun x ↦ by
    rcases Ideal.Quotient.mk_surjective x with ⟨r, rfl⟩
    rcases Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective r with ⟨Q,
      rfl⟩
    rw [hστ Q, hmk_aeval]; rfl
  rw [hcomp, ← Polynomial.hom_eval₂, show eval₂ ιφ γ ψ = 0 from minpoly.aeval _ γ, map_zero]

end OreGlobal

private lemma ore_primeToFactor_surjective {K : Type*} [Field K] [NumberField K] {p : ℕ}
    [Fact p.Prime]
    {θ : 𝓞 K} (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {Φ : (ZMod p)[X] → ℤ[X]}
    (hreg : IsPRegular p (minpoly ℤ θ) Φ) (ω : OreFactorTriple p (minpoly ℤ θ) Φ) :
    ∃ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), (ore_primeToFactor_exists hreg P).choose =
      ω := by
  classical
  -- Step 1: Build the local splitting field `E / ℚ_[p]` and factor the four factors over `𝒪[E]`.
  let f := minpoly ℤ θ; have hf_mon : f.Monic := minpoly.monic (IsIntegral.of_finite ℤ θ)
  obtain ⟨hΦ_mon, hΦ_map, _, _⟩ :=
    (isPRegular_iff p f Φ).mp hreg ω.φ ω.φ_monic ω.φ_irred ω.φ_dvd
  have hΦ_deg : 0 < (Φ ω.φ).natDegree := by
    rw [← hΦ_mon.natDegree_map (Int.castRingHom (ZMod p)), hΦ_map]; exact ω.φ_irred.natDegree_pos
  rcases ore_residue_field_data hreg ω with ⟨g, hg_mon, hg_pos, hg_prop⟩
  let G : ℤ[X] := liftMonicInt g; have hG_mon : G.Monic := liftMonicInt_monic
  have hG_map : modP p G = g := liftMonicInt_map hg_mon
  let Pe : ℤ[X] := X ^ ω.side.e - C (p : ℤ)
  have hPe_mon : Pe.Monic := Polynomial.monic_X_pow_sub_C (p : ℤ) ω.side.e_pos.ne'
  let QZ : ℤ[X] := f * Φ ω.φ * Pe * G
  have hQZ_mon : QZ.Monic := ((hf_mon.mul hΦ_mon).mul hPe_mon).mul hG_mon
  let Q : ℚ_[p][X] := QZ.map (algebraMap ℤ ℚ_[p]); let E := Q.SplittingField
  have : Module.Finite ℚ_[p] E := Polynomial.IsSplittingField.finiteDimensional E Q
  let _ : ValuativeRel E := TauCeti.algebraicExtensionValuativeRel ℚ_[p] E
  let _ : TopologicalSpace E := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] E
  have : ValuativeExtension ℚ_[p] E := TauCeti.algebraicExtension_valuativeExtension ℚ_[p] E
  have : IsNonarchimedeanLocalField E := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] E
  let _ : TauCeti.FinitePadicExtension E p := TauCeti.FinitePadicExtension.ofInstances E p
  have : CharP 𝓀[E] p := TauCeti.charP_residueField E p
  have : CharZero E := TauCeti.FinitePadicExtension.charZero E p
  have hQ_sp : Polynomial.Splits (QZ.map (algebraMap ℤ E)) := by
    have h1 := Polynomial.SplittingField.splits Q
    rwa [Polynomial.map_map, show (algebraMap ℚ_[p] E).comp (algebraMap ℤ ℚ_[p]) = algebraMap ℤ E
      from Subsingleton.elim _ _] at h1
  have hsp_dvd : ∀ h : ℤ[X], h ∣ QZ → Polynomial.Splits (h.map (algebraMap ℤ E)) := fun h hdvd ↦
    Polynomial.Splits.of_dvd hQ_sp (hQZ_mon.map (algebraMap ℤ E)).ne_zero
      (Polynomial.map_dvd _ hdvd)
  rcases ore_splits_rootsO (p := p) hG_mon (hsp_dvd G (dvd_mul_left G _)) with ⟨RG, hRG⟩
  rcases ore_splits_rootsO (p := p) hΦ_mon
    (hsp_dvd (Φ ω.φ)
      ((dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))) with
    ⟨RΦ, hRΦ⟩
  rcases ore_splits_rootsO (p := p) hPe_mon
    (hsp_dvd Pe ((dvd_mul_left _ _).trans (dvd_mul_right _ _))) with ⟨RPe, hRPe⟩
  rcases ore_splits_rootsO (p := p) hf_mon
    (hsp_dvd f ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))) with
    ⟨Rf, hRf⟩
  -- Step 2: Match residue-field data and lift a local root `α = β + π w_α ∈ 𝒪[E]` of `f`.
  let res : 𝒪[E] →+* 𝓀[E] := IsLocalRing.residue 𝒪[E]
  have hres_comp : res.comp (algebraMap ℤ 𝒪[E]) =
      (ZMod.castHom dvd_rfl 𝓀[E]).comp (Int.castRingHom (ZMod p)) := by ext; simp [res]
  have hres_map : ∀ q : ℤ[X],
      (q.map (algebraMap ℤ 𝒪[E])).map res = (modP p q).map (ZMod.castHom dvd_rfl 𝓀[E]) := fun q ↦ by
    rw [Polynomial.map_map, modP, Polynomial.map_map, hres_comp]
  have hroot_of_mem : ∀ {h : ℤ[X]} {R : Multiset 𝒪[E]} {r : 𝒪[E]},
      h.map (algebraMap ℤ 𝒪[E]) = (R.map fun x ↦ X - C x).prod → r ∈ R → aeval r h = 0 := by
    intro h R r hR hr
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hR, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, by simp⟩)
  have hmem_of_deg : ∀ {h : ℤ[X]} {R : Multiset 𝒪[E]}, h.Monic → 0 < h.natDegree →
      h.map (algebraMap ℤ 𝒪[E]) = (R.map fun x ↦ X - C x).prod → ∃ r ∈ R, aeval r h = 0 := by
    intro h R hh hpos hR
    have hne : R ≠ 0 := fun h0 ↦ by
      have := congrArg Polynomial.natDegree hR
      rw [h0, Multiset.map_zero, Multiset.prod_zero, Polynomial.natDegree_one,
        hh.natDegree_map] at this; omega
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨r, hr⟩; exact ⟨r, hr, hroot_of_mem hR hr⟩
  rcases hmem_of_deg hG_mon (by rwa [← hG_map, modP, hG_mon.natDegree_map] at hg_pos) hRG with
    ⟨rG, hrG, _⟩
  have hrG_root : eval₂ (ZMod.castHom dvd_rfl 𝓀[E]) (res rG) g = 0 := by
    have h := congrArg (fun q ↦ eval (res rG) (q.map res)) hRG
    rw [hres_map G, hG_map, Polynomial.eval_map, Polynomial.map_multiset_prod, Multiset.map_map,
      Polynomial.eval_multiset_prod, Multiset.map_map] at h
    exact h.trans (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨rG, hrG, by simp⟩))
  rcases hg_prop 𝓀[E] (res rG) hrG_root with ⟨τφ, βbar, γbar, z₀, _, hτq, hz₀_ne, hu1_ne, hγ_eq,
    hψ_root⟩
  have hβ_exists : ∃ β ∈ RΦ, res β = βbar := by
    have h := congrArg (Polynomial.map res) hRΦ
    rw [hres_map (Φ ω.φ), modP, hΦ_map, Polynomial.map_multiset_prod, Multiset.map_map] at h
    have hφ0 : eval βbar (ω.φ.map (ZMod.castHom dvd_rfl 𝓀[E])) = 0 := by
      rw [Polynomial.eval_map, ← hΦ_map, ← hτq (Φ ω.φ),
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    rw [h, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hφ0
    rcases Multiset.mem_map.mp hφ0 with ⟨β, hβ, hβ0⟩
    exact ⟨β, hβ, (sub_eq_zero.mp (by simpa using hβ0)).symm⟩
  rcases hβ_exists with ⟨β, hβ_mem, hβ_res⟩
  have hβ_root : aeval β (Φ ω.φ) = 0 := hroot_of_mem hRΦ hβ_mem
  have hres_aeval : ∀ q : ℤ[X],
      res (aeval β q) = eval₂ (ZMod.castHom dvd_rfl 𝓀[E]) βbar (modP p q) := fun q ↦ by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, modP, Polynomial.eval₂_map, hres_comp, hβ_res]
  have hPe_deg : 0 < Pe.natDegree := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact ω.side.e_pos),
      Polynomial.natDegree_X_pow]
    exact ω.side.e_pos
  rcases hmem_of_deg hPe_mon hPe_deg hRPe with ⟨ϖ₀, _, hϖ₀_root⟩
  have hϖ₀_pow : ϖ₀ ^ ω.side.e = (p : 𝒪[E]) := by simpa [Pe, sub_eq_zero] using hϖ₀_root
  let π : 𝒪[E] := ϖ₀ ^ ω.side.h
  have hπ_pow : π ^ ω.side.e = (p : 𝒪[E]) ^ ω.side.h := by
    dsimp [π]; rw [← pow_mul, mul_comm, pow_mul, hϖ₀_pow]
  have hR_root : eval₂ τφ γbar (phiResidualPoly p (Φ ω.φ) f ω.side) = 0 := by
    rcases ω.ψ_dvd with ⟨t, ht⟩; rw [ht, Polynomial.eval₂_mul, hψ_root, zero_mul]
  have hu1_eq : res (aeval β (Φ ω.φ).derivative) =
      eval₂ (ZMod.castHom dvd_rfl 𝓀[E]) βbar ω.φ.derivative := by
    rw [hres_aeval, modP, ← Polynomial.derivative_map, hΦ_map]
  have hImax : (Ideal.span {(Φ ω.φ).map (Int.castRingHom (ZMod p))}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (by simpa [hΦ_map] using ω.φ_irred)
  rcases ore_local_root_exists hΦ_mon hΦ_deg hImax ω.side hRf hβ_root hπ_pow τφ
    (fun q ↦ (hτq q).trans (hres_aeval q).symm) (hu1_eq.symm ▸ hu1_ne) (hu1_eq.symm ▸ hγ_eq)
    hR_root with ⟨α, hα_mem, w_α, hα_eq, hwα_res⟩
  -- Step 3: Embed `𝓞 K →+* 𝒪[E]` via `θ ↦ α` and pull back `P = comap ι_int 𝓂[E]`.
  have hα_root : aeval (α : E) (minpoly ℚ (θ : K)) = 0 := by
    rw [NumberField.RingOfIntegers.minpoly_rat_coe, Polynomial.aeval_map_algebraMap,
      Polynomial.aeval_def]
    have h0E := congrArg (algebraMap 𝒪[E] E) (hroot_of_mem hRf hα_mem)
    rwa [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero,
      show (algebraMap 𝒪[E] E).comp (algebraMap ℤ 𝒪[E]) = algebraMap ℤ E from
        Subsingleton.elim _ _] at h0E
  let pbK := PowerBasis.ofAdjoinEqTop (K := ℚ) (S := K) (IsIntegral.of_finite ℚ (θ : K)) hgen
  let ιK : K →ₐ[ℚ] E := pbK.lift (α : E) hα_root
  have hιK_int : ∀ x : 𝓞 K, ιK (x : K) ∈ 𝒪[E] := fun x ↦ by
    rw [TauCeti.integerRing_eq_integralClosure ℚ_[p] E]; rcases x.2 with ⟨q, hq_mon, hq0⟩
    refine ⟨q.map (algebraMap ℤ 𝒪[ℚ_[p]]), hq_mon.map _, ?_⟩
    have h1 : eval₂ (algebraMap ℚ K) (x : K) (q.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.eval₂_map,
        show (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K from Subsingleton.elim _ _]
      exact hq0
    have h2 := congrArg ιK.toRingHom h1
    rw [Polynomial.hom_eval₂, map_zero, Polynomial.eval₂_map,
      show (ιK.toRingHom.comp (algebraMap ℚ K)).comp (algebraMap ℤ ℚ) =
        (algebraMap 𝒪[ℚ_[p]] E).comp (algebraMap ℤ 𝒪[ℚ_[p]]) from Subsingleton.elim _ _] at h2
    rwa [Polynomial.eval₂_map]
  let ι_int : 𝓞 K →+* 𝒪[E] :=
    { toFun := fun x ↦ ⟨ιK (x : K), hιK_int x⟩, map_one' := Subtype.ext (map_one ιK),
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ιK _ _), map_zero' := Subtype.ext (map_zero ιK),
      map_add' := fun _ _ ↦ Subtype.ext (map_add ιK _ _) }
  have hι_inj : Function.Injective ι_int := fun _ _ hxy ↦
    NumberField.RingOfIntegers.coe_injective (ιK.injective (congrArg Subtype.val hxy))
  let P_id : Ideal (𝓞 K) := Ideal.comap ι_int 𝓂[E]
  have hP_over : P_id.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime))).irreducible
    refine hmax.eq_of_le ((Ideal.IsPrime.comap ι_int).comap (algebraMap ℤ (𝓞 K))).ne_top ?_
    rw [Ideal.span_singleton_le_iff_mem]; change ι_int (algebraMap ℤ (𝓞 K) (p : ℤ)) ∈ 𝓂[E]
    rw [show algebraMap ℤ (𝓞 K) (p : ℤ) = (p : 𝓞 K) by simp, map_natCast]
    exact TauCeti.residuePrime_mem_maximalIdeal E p⟩
  let P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨P_id, Ideal.IsPrime.comap ι_int, hP_over⟩
  -- Step 4: Match the Ore triple of `P` back to `ω` via local-root matching.
  refine ⟨P, ?_⟩
  have ⟨_, _, hΦP_mem, hheP, _, _, hz, hstep, hψP_kill⟩ :=
    (ore_primeToFactor_exists hreg P).choose_spec
  exact ore_match_factor_of_local_root hreg ω (ore_primeToFactor_exists hreg P).choose
    ι_int hι_inj rfl hβ_root hπ_pow ((Subtype.ext (pbK.lift_gen (α : E) hα_root)).trans hα_eq)
    τφ hβ_res hwα_res hz₀_ne hτq hu1_ne hγ_eq hψ_root hΦP_mem hheP hz hstep (hψP_kill 𝓀[E])

private lemma sum_normalizedFactors_natDegree {F : Type*} [Field F] [DecidableEq F] (g : F[X]) :
    ∑ q ∈ (normalizedFactors g).toFinset, (normalizedFactors g).count q * q.natDegree =
      g.natDegree := by
  let nf := normalizedFactors g
  have hsum_eq : ∀ s : Finset F[X],
      ((∑ q ∈ s, nf.count q • ({q} : Multiset F[X])).map Polynomial.natDegree).sum =
        ∑ q ∈ s, nf.count q * q.natDegree := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add,
        Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton,
        smul_eq_mul, ih]
  rw [← hsum_eq nf.toFinset, Multiset.toFinset_sum_count_nsmul_eq nf,
    Polynomial.sum_natDegree_normalizedFactors g]

private lemma ore_sum_factorTriple_deg_eq
    {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {θ : 𝓞 K} (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {Φ : (ZMod p)[X] → ℤ[X]} (hreg : IsPRegular p (minpoly ℤ θ) Φ)
    [Fintype (OreFactorTriple p (minpoly ℤ θ) Φ)] :
    ∑ ω : OreFactorTriple p (minpoly ℤ θ) Φ,
      ω.side.e * (ω.φ.natDegree * ω.ψ.natDegree) = Module.finrank ℚ K := by
  classical
  let f := minpoly ℤ θ; have hf_mon : f.Monic := minpoly.monic (IsIntegral.of_finite ℤ θ)
  have hfin_eq : f.natDegree = Module.finrank ℚ K := by
    calc f.natDegree = (minpoly ℚ (θ : K)).natDegree := by
          rw [NumberField.RingOfIntegers.minpoly_rat_coe, hf_mon.natDegree_map]
      _ = Module.finrank ℚ (IntermediateField.adjoin ℚ {(θ : K)}) :=
          (IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ (θ : K))).symm
      _ = Module.finrank ℚ K := by
          rw [(IntermediateField.adjoin_eq_top_iff (F := ℚ) (E := K)).mpr hgen]
          exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  -- Step 1: Decompose `OreFactorTriple p f Φ` as a sigma over `(φ, S, ψ)`.
  let fbar := modP p f; have hfbar0 : fbar ≠ 0 := (hf_mon.map _).ne_zero
  let Φset : Finset (ZMod p)[X] := (normalizedFactors fbar).toFinset
  have hΦ_prop : ∀ φ : Φset, φ.1.Monic ∧ Irreducible φ.1 ∧ φ.1 ∣ fbar := fun φ ↦ by
    have hm := Multiset.mem_toFinset.mp φ.2
    have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor φ.1 hm
    exact ⟨by rw [← UniqueFactorizationMonoid.normalize_normalized_factor φ.1 hm]
              exact Polynomial.monic_normalize hi.ne_zero,
      hi, UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm⟩
  have hpow_count : ∀ (φ : Φset) (k : ℕ),
      φ.1 ^ k ∣ f.map (Int.castRingHom (ZMod p)) ↔ k ≤ (normalizedFactors fbar).count φ.1 :=
    fun φ k ↦ by
      have hnorm : normalize φ.1 = φ.1 := Polynomial.eq_of_monic_of_associated
        (Polynomial.monic_normalize (hΦ_prop φ).2.1.ne_zero) (hΦ_prop φ).1
        (normalize_associated φ.1)
      rw [show f.map (Int.castRingHom (ZMod p)) = fbar from rfl,
        UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero k (hΦ_prop φ).1.ne_zero) hfbar0,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible (hΦ_prop φ).2.1, hnorm,
        Multiset.le_iff_count]
      exact ⟨fun h ↦ by simpa using h φ.1, fun hk q ↦ by
        by_cases hq : q = φ.1
        · subst hq; simpa using hk
        · simp [hq]⟩
  let _ (φ : Φset) : Field (ResField p (Φ φ.1)) :=
    have : (Ideal.span {modP p (Φ φ.1)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      (by rw [modP, ((isPRegular_iff p f Φ).mp hreg φ.1 (hΦ_prop φ).1
        (hΦ_prop φ).2.1 (hΦ_prop φ).2.2).2.1]; exact (hΦ_prop φ).2.1)
    Ideal.Quotient.field _
  let _ (φ : Φset) : Fintype (PhiNewtonSide p (Φ φ.1) f) :=
    have ⟨hΦm, hΦmap, ha0, _⟩ :=
      (isPRegular_iff p f Φ).mp hreg φ.1 (hΦ_prop φ).1 (hΦ_prop φ).2.1 (hΦ_prop φ).2.2
    @Fintype.ofFinite _ (sum_phiNewtonSide_length_eq_multiplicity hΦm hΦmap (hΦ_prop φ).1
      (hΦ_prop φ).2.1 ha0 (hpow_count φ)).2
  let Ψset (φ : Φset) (S : PhiNewtonSide p (Φ φ.1) f) : Finset (ResField p (Φ φ.1))[X] :=
    (normalizedFactors (phiResidualPoly p (Φ φ.1) f S)).toFinset
  let eqv : OreFactorTriple p f Φ ≃ (φ : Φset) × (S : PhiNewtonSide p (Φ φ.1) f) × (Ψset φ S) :=
    { toFun := fun ω ↦
        let φ' : Φset := ⟨ω.φ, Multiset.mem_toFinset.mpr
          ((Polynomial.mem_normalizedFactors_iff hfbar0).mpr ⟨ω.φ_irred, ω.φ_monic, ω.φ_dvd⟩)⟩
        have ⟨hΦm, hΦmap, _, _⟩ :=
          (isPRegular_iff p f Φ).mp hreg ω.φ ω.φ_monic ω.φ_irred ω.φ_dvd
        have hΦdeg : 0 < (Φ ω.φ).natDegree := by
          rw [← hΦm.natDegree_map (Int.castRingHom (ZMod p)),
            hΦmap]; exact ω.φ_irred.natDegree_pos
        have hRne : phiResidualPoly p (Φ ω.φ) f ω.side ≠ 0 := fun h0 ↦
          (phiResidualPoly_endpoint_coeffs hΦm hΦdeg ω.side).1 (by rw [h0, Polynomial.coeff_zero])
        ⟨φ', ω.side, ⟨ω.ψ, Multiset.mem_toFinset.mpr
          ((Polynomial.mem_normalizedFactors_iff hRne).mpr ⟨ω.ψ_irred, ω.ψ_monic, ω.ψ_dvd⟩)⟩⟩
      invFun := fun ⟨φ, S, ψ⟩ ↦
        have hm := Multiset.mem_toFinset.mp ψ.2
        have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor ψ.1 hm
        ⟨φ.1, (hΦ_prop φ).1, (hΦ_prop φ).2.1, (hΦ_prop φ).2.2, S, ψ.1,
          by rw [← UniqueFactorizationMonoid.normalize_normalized_factor ψ.1 hm]
             exact Polynomial.monic_normalize hi.ne_zero,
          hi, UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, ⟨_, _⟩⟩ ↦ rfl }
  -- Step 2: Sum degrees using squarefreeness of `R_S(f)` and total side lengths.
  rw [← hfin_eq, ← hf_mon.natDegree_map (Int.castRingHom (ZMod p)),
    ← sum_normalizedFactors_natDegree fbar,
    ← Equiv.sum_comp eqv.symm, Fintype.sum_sigma, ← Finset.sum_attach Φset]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  obtain ⟨hΦm, hΦmap, ha0, hPhiReg⟩ :=
    (isPRegular_iff p f Φ).mp hreg φ.1 (hΦ_prop φ).1 (hΦ_prop φ).2.1 (hΦ_prop φ).2.2
  have hΦdeg : 0 < (Φ φ.1).natDegree := by
    rw [← hΦm.natDegree_map (Int.castRingHom (ZMod p)),
      hΦmap]; exact (hΦ_prop φ).2.1.natDegree_pos
  rw [Fintype.sum_sigma,
    ← (sum_phiNewtonSide_length_eq_multiplicity hΦm hΦmap (hΦ_prop φ).1 (hΦ_prop φ).2.1 ha0
      (hpow_count φ)).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  let R := phiResidualPoly p (Φ φ.1) f S
  have hRne : R ≠ 0 := fun h0 ↦ (phiResidualPoly_endpoint_coeffs hΦm hΦdeg S).1
    (by change R.coeff 0 = 0; rw [h0, Polynomial.coeff_zero])
  have hnodup : (normalizedFactors R).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hRne).mp
      ((isPhiRegular_iff p (Φ φ.1) f).mp hPhiReg S).squarefree
  have hdeg_R : ∑ ψ : Ψset φ S, ψ.1.natDegree = S.deg := by
    rw [← phiResidualPoly_natDegree hΦm hΦdeg S, ← sum_normalizedFactors_natDegree R,
      ← Finset.sum_coe_sort (normalizedFactors R).toFinset]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have hc : (normalizedFactors R).count ψ.1 = 1 :=
      le_antisymm (Multiset.nodup_iff_count_le_one.mp hnodup ψ.1)
        (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ψ.2))
    rw [hc, one_mul]
  calc ∑ ψ : Ψset φ S, S.e * (φ.1.natDegree * ψ.1.natDegree)
      = (∑ ψ : Ψset φ S, ψ.1.natDegree) * S.e * φ.1.natDegree := by
          rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = S.deg * S.e * φ.1.natDegree := by rw [hdeg_R]

/-- **Ore's `Φ`-Newton Polygon Prime Ideal Factorization Theorem** (Ore 1928): when the minimal
polynomial `minpoly ℤ θ` of an integral primitive element `θ ∈ 𝓞 K` is `p`-regular with respect
to a family `Φ` of monic lifts of the irreducible factors of `minpoly ℤ θ mod p`, there is a
bijection `e` between the prime ideals of `𝓞 K` lying over `p` and the Ore triples
`(φ, S, ψ) : OreFactorTriple p (minpoly ℤ θ) Φ` such that for each prime `P`,
`e(P / p) = (e P).side.e`, `f(P / p) = (e P).φ.natDegree * (e P).ψ.natDegree`, and the fundamental
degree identity `∑ P, e_P * f_P = [K : ℚ]` matches `∑ ω, e_S * (deg φ * deg ψ) = [K : ℚ]`. -/
theorem ore_pRegularNewtonPolygon_primeFactorization
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (θ : 𝓞 K) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (Φ : (ZMod p)[X] → ℤ[X]) (hreg : IsPRegular p (minpoly ℤ θ) Φ) :
    ∃ (e : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ≃ OreFactorTriple p (minpoly ℤ θ) Φ),
      (∀ P, P.1.ramificationIdx ℤ = (e P).side.e) ∧
      (∀ P, P.1.inertiaDeg ℤ = (e P).φ.natDegree * (e P).ψ.natDegree) ∧
      ∀ [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))]
        [Fintype (OreFactorTriple p (minpoly ℤ θ) Φ)],
        (∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
            P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ = Module.finrank ℚ K) ∧
        (∑ ω : OreFactorTriple p (minpoly ℤ θ) Φ,
            ω.side.e * (ω.φ.natDegree * ω.ψ.natDegree) = Module.finrank ℚ K) := by
  classical
  -- Step 1: Global map `F` from primes over `p` to Ore triples and surjectivity.
  let f := minpoly ℤ θ
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 K)).fintype
  let F : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) → OreFactorTriple p f Φ :=
    fun P ↦ (ore_primeToFactor_exists hreg P).choose
  have hF_surj : Function.Surjective F := fun ω ↦ ore_primeToFactor_surjective hgen hreg ω
  have : Finite (OreFactorTriple p f Φ) := Finite.of_surjective F hF_surj
  let _ : Fintype (OreFactorTriple p f Φ) := Fintype.ofFinite _
  have hF_dvd : ∀ P, (F P).side.e ∣ P.1.ramificationIdx ℤ ∧
      (F P).φ.natDegree * (F P).ψ.natDegree ∣ P.1.inertiaDeg ℤ := fun P ↦
    ⟨(ore_primeToFactor_exists hreg P).choose_spec.1,
      (ore_primeToFactor_exists hreg P).choose_spec.2.1⟩
  -- Step 2: Degree-sum comparison and fiberwise equality.
  have hsum_P : ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ = Module.finrank ℚ K := by
    rw [Ideal.sum_ramification_inertia_eq_finrank (p := Ideal.span {(p : ℤ)}) (S := 𝓞 K),
      NumberField.RingOfIntegers.rank]
  have hsum_ω : ∑ ω : OreFactorTriple p f Φ,
      ω.side.e * (ω.φ.natDegree * ω.ψ.natDegree) = Module.finrank ℚ K :=
    ore_sum_factorTriple_deg_eq hgen hreg
  have hpos_ω : ∀ ω : OreFactorTriple p f Φ, 0 < ω.side.e * (ω.φ.natDegree * ω.ψ.natDegree) :=
    fun ω ↦ by
      have : (Ideal.span {modP p (Φ ω.φ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
        (by rw [modP, ((isPRegular_iff p f Φ).mp hreg ω.φ ω.φ_monic ω.φ_irred ω.φ_dvd).2.1]
            exact ω.φ_irred)
      let _ : Field (ResField p (Φ ω.φ)) := Ideal.Quotient.field _
      exact Nat.mul_pos ω.side.e_pos (Nat.mul_pos ω.φ_irred.natDegree_pos ω.ψ_irred.natDegree_pos)
  have hle_P : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      (F P).side.e * ((F P).φ.natDegree * (F P).ψ.natDegree) ≤
        P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := fun P ↦ by
    have : P.1.IsPrime := P.2.1; have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
    exact Nat.mul_le_mul (Nat.le_of_dvd (Ideal.ramificationIdx_pos (R := ℤ) (q :=
      P.1)) (hF_dvd P).1)
      (Nat.le_of_dvd (Ideal.inertiaDeg_pos P.1 ℤ) (hF_dvd P).2)
  have hfib_ge : ∀ ω : OreFactorTriple p f Φ, ω.side.e * (ω.φ.natDegree * ω.ψ.natDegree) ≤
      ∑ P ∈ Finset.univ.filter (fun P ↦ F P = ω),
        P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := fun ω ↦ by
    rcases hF_surj ω with ⟨P₀, hP₀⟩
    exact (hP₀ ▸ hle_P P₀).trans
      (Finset.single_le_sum
        (f := fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
          P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, hP₀⟩))
  have hfib_eq : ∀ ω : OreFactorTriple p f Φ,
      ∑ P ∈ Finset.univ.filter (fun P ↦ F P = ω), P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ =
        ω.side.e * (ω.φ.natDegree * ω.ψ.natDegree) := fun ω ↦ by
    have hsum_eq :
        ∑ ω' : OreFactorTriple p f Φ, ω'.side.e * (ω'.φ.natDegree * ω'.ψ.natDegree) =
          ∑ ω' : OreFactorTriple p f Φ,
            ∑ P ∈ Finset.univ.filter (fun P ↦ F P = ω'),
              P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
      rw [Finset.sum_fiberwise Finset.univ F, hsum_P, hsum_ω]
    exact ((Finset.sum_eq_sum_iff_of_le (fun ω' _ ↦ hfib_ge ω')).mp hsum_eq ω
      (Finset.mem_univ ω)).symm
  -- Step 3: Injectivity, bijection construction, and exact `e` / `f` equalities.
  have hF_inj : Function.Injective F := fun P₁ P₂ heq ↦ by
    by_contra hne
    have hge2 : P₁.1.ramificationIdx ℤ * P₁.1.inertiaDeg ℤ +
          P₂.1.ramificationIdx ℤ * P₂.1.inertiaDeg ℤ ≤
        (F P₁).side.e * ((F P₁).φ.natDegree * (F P₁).ψ.natDegree) := by
      rw [← hfib_eq (F P₁),
        ← Finset.sum_pair
          (f := fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
            P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ) hne]
      exact Finset.sum_le_sum_of_subset fun P hP ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [heq]⟩
    have h1 := hle_P P₁; have h2 := hle_P P₂; rw [heq] at h1 hge2; have := hpos_ω (F P₂); omega
  let e := Equiv.ofBijective F ⟨hF_inj, hF_surj⟩
  have hef_eq : ∀ P, P.1.ramificationIdx ℤ = (e P).side.e ∧
      P.1.inertiaDeg ℤ = (e P).φ.natDegree * (e P).ψ.natDegree := fun P ↦ by
    change P.1.ramificationIdx ℤ = (F P).side.e ∧
      P.1.inertiaDeg ℤ = (F P).φ.natDegree * (F P).ψ.natDegree
    have hprod : P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ =
        (F P).side.e * ((F P).φ.natDegree * (F P).ψ.natDegree) := by
      have h := hfib_eq (F P)
      rwa [show Finset.univ.filter (fun Q ↦ F Q = F P) = {P} by ext Q; simp [hF_inj.eq_iff],
        Finset.sum_singleton] at h
    have : P.1.IsPrime := P.2.1; have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
    have hle1 := Nat.le_of_dvd (Ideal.ramificationIdx_pos (R := ℤ) (q := P.1)) (hF_dvd P).1
    have hle2 := Nat.le_of_dvd (Ideal.inertiaDeg_pos P.1 ℤ) (hF_dvd P).2
    have := (F P).side.e_pos; have := Nat.pos_of_mul_pos_left (hpos_ω (F P))
    have := Ideal.ramificationIdx_pos (R := ℤ) (q := P.1); have := Ideal.inertiaDeg_pos P.1 ℤ
    refine ⟨le_antisymm ?_ hle1, le_antisymm ?_ hle2⟩ <;> nlinarith
  refine ⟨e, fun P ↦ (hef_eq P).1, fun P ↦ (hef_eq P).2, ?_⟩
  intro _ _
  refine ⟨?_, by convert hsum_ω⟩
  rw [Ideal.sum_ramification_inertia_eq_finrank (p := Ideal.span {(p : ℤ)}) (S := 𝓞 K),
    NumberField.RingOfIntegers.rank]

/-- Concrete non-vacuity example for Ore's `Φ`-Newton polygon theorem: the Eisenstein quadratic
`f(X) = X² + 2` is `2`-regular with respect to `Φ = X` (having a single negative-slope side of
fractional slope `-1/2` and separable linear residual polynomial `Y + 1` over `𝔽_2`), and in
`K = ℚ[X] / (X² + 2)` every prime ideal lying over `2` satisfies `e = 2` and `f = 1`. -/
theorem example_ore_twoRegular_quadratic :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      minpoly ℤ θ = X ^ 2 + C 2 ∧ Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧
      IsPRegular 2 (minpoly ℤ θ) (fun _ ↦ X) ∧
      ∀ P : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K),
        P.1.ramificationIdx ℤ = 2 ∧ P.1.inertiaDeg ℤ = 1 := by
  classical
  -- Step 1: Construct `K = ℚ[X] / (X² + 2)` and compute `X`-adic coefficients and valuations.
  let fZ : ℤ[X] := X ^ 2 + C 2
  have hfZ_mon : fZ.Monic := by unfold fZ; monicity!
  have hfZ_deg : fZ.natDegree = 2 := by unfold fZ; compute_degree!
  have hfQ_irr : Irreducible (fZ.map (algebraMap ℤ ℚ)) :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hfZ_mon.natDegree_map, hfZ_deg]; decide) fun x hx ↦ by
        simp only [Polynomial.IsRoot, fZ, Polynomial.eval_map_algebraMap, Polynomial.aeval_add,
          Polynomial.aeval_X_pow, map_ofNat] at hx; nlinarith [sq_nonneg x]
  obtain ⟨K, _, _, θ, hminZ, hgen⟩ := exists_numberField_of_monic_irred hfZ_mon hfQ_irr
  have hf_mod2 : fZ.map (Int.castRingHom (ZMod 2)) = X ^ 2 := by
    rw [show fZ = X ^ 2 + C 2 from rfl, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    simp [show (Int.castRingHom (ZMod 2)) 2 = 0 from rfl]
  have hdiv1 : fZ /ₘ X = X := mul_left_cancel₀ Polynomial.X_ne_zero <| by
    have h := Polynomial.modByMonic_add_div fZ X; rw [Polynomial.modByMonic_X] at h
    have h' : C (2 : ℤ) + X * (fZ /ₘ X) = X ^ 2 + C 2 := by simpa [fZ] using h
    linear_combination h'
  have hdivX : (X : ℤ[X]) /ₘ X = 1 := by
    simpa using Polynomial.modByMonic_add_div (X : ℤ[X]) X
  have ha0 : phiAdicCoeff X fZ 0 = C 2 := by
    rw [phiAdicCoeff_zero, Polynomial.modByMonic_X]; simp [fZ]
  have ha1 : phiAdicCoeff X fZ 1 = 0 := by
    rw [phiAdicCoeff_succ, phiAdicCoeff_zero, hdiv1, Polynomial.modByMonic_X]; simp
  have ha2 : phiAdicCoeff X fZ 2 = 1 := by
    rw [phiAdicCoeff_succ, phiAdicCoeff_succ, phiAdicCoeff_zero, hdiv1, hdivX,
      Polynomial.modByMonic_X]; simp
  have hval2 : gaussPadicValNat 2 (C (2 : ℤ)) = 1 := gaussPadicValNat_C_prime 2
  have hv0 : gaussPadicVal 2 (phiAdicCoeff X fZ 0) = ((1 : ℝ) : WithTop ℝ) := by
    rw [ha0, gaussPadicVal_of_ne_zero 2 (by simp), hval2]; norm_num
  have hv2 : gaussPadicVal 2 (phiAdicCoeff X fZ 2) = ((0 : ℝ) : WithTop ℝ) := by
    rw [ha2]; exact (gaussPadicVal_eq_zero_iff 2 1).mpr (by simp)
  -- Step 2: Determine the `2`-adic `X`-Newton polygon and unique side `(h = 1, e = 2)`.
  have hN_eq : ∀ j : ℕ, phiNewtonPolygon 2 X fZ j =
      if j ≤ 2 then ((1 + (-1 / 2 : ℝ) * (j : ℝ) : ℝ) : WithTop ℝ) else ⊤ := fun j ↦ by
    rw [phiNewtonPolygon_def]
    have hconv := TauCeti.isConvexSeq_affine_ite (s := Set.Iic 2) Set.ordConnected_Iic 1 (-1 / 2)
    have hge_N := TauCeti.le_lowerConvexEnvelope
      (a := fun k ↦ gaussPadicVal 2 (phiAdicCoeff X fZ k)) hconv fun k ↦ by
      rcases k with _ | _ | _ | k
      · dsimp only; rw [hv0]; simp
      · dsimp only; rw [ha1]; simp
      · simp only [Set.mem_Iic, le_refl, ↓reduceIte, hv2]; norm_num
      · have hzero := phiAdicCoeff_eq_zero_of_lt Polynomial.monic_X (by simp) (f := fZ) (j := k + 3)
          (by rw [hfZ_deg, Polynomial.natDegree_X]; omega)
        dsimp only; rw [hzero]; simp [show ¬(k + 1 + 1 + 1 ≤ 2) by omega]
    have hN0 : TauCeti.lowerConvexEnvelope (fun j ↦ gaussPadicVal 2 (phiAdicCoeff X fZ j)) 0 =
        ((1 + (-1 / 2 : ℝ) * (0 : ℕ) : ℝ) : WithTop ℝ) :=
      le_antisymm ((TauCeti.lowerConvexEnvelope_le
        (isAdmissible_phiAdicVal Polynomial.monic_X (by simp) fZ) 0).trans (by rw [hv0]; norm_num))
        (by simpa using hge_N 0)
    have hN2 : TauCeti.lowerConvexEnvelope (fun j ↦ gaussPadicVal 2 (phiAdicCoeff X fZ j)) 2 =
        ((1 + (-1 / 2 : ℝ) * (2 : ℕ) : ℝ) : WithTop ℝ) :=
      le_antisymm ((TauCeti.lowerConvexEnvelope_le
        (isAdmissible_phiAdicVal Polynomial.monic_X (by simp) fZ) 2).trans (by rw [hv2]; norm_num))
        (by simpa using hge_N 2)
    split_ifs with hj
    · exact TauCeti.IsConvexSeq.eq_affine_of_affine_le (TauCeti.isConvexSeq_lowerConvexEnvelope _)
        hN0 hN2 (Nat.zero_le j) hj (by simpa [hj] using hge_N j)
    · exact le_antisymm le_top (by simpa [hj] using hge_N j)
  have hE_iff : ∀ k, (k ∈ TauCeti.finiteEdges (phiNewtonPolygon 2 X fZ) ∧
      TauCeti.unitSlope (phiNewtonPolygon 2 X fZ) k = -1 / 2) ↔ k < 2 := fun k ↦ by
    refine ⟨fun ⟨hk, _⟩ ↦ ?_, fun hk ↦ ⟨TauCeti.mem_finiteEdges.mpr
      ⟨by rw [hN_eq k, ite_eq_left_iff.mpr (by omega)]; exact WithTop.coe_ne_top,
       by rw [hN_eq (k + 1), ite_eq_left_iff.mpr (by omega)]; exact WithTop.coe_ne_top⟩,
      ?_⟩⟩
    · have h2 := (TauCeti.mem_finiteEdges.mp hk).2; rw [hN_eq (k + 1)] at h2
      split_ifs at h2 with hle
      · omega
      · exact absurd rfl h2
    · rw [TauCeti.unitSlope_def, hN_eq k, hN_eq (k + 1)]
      simp only [show k ≤ 2 by omega, show k + 1 ≤ 2 by omega, ↓reduceIte]
      change (1 + (-1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)) - (1 + (-1 / 2 : ℝ) * (k : ℝ)) = -1 / 2
      push_cast; ring
  have hS_unique : ∀ S : PhiNewtonSide 2 X fZ,
      S.h = 1 ∧ S.e = 2 ∧ S.x₀ = 0 ∧ S.x₁ = 2 ∧ S.deg = 1 := fun S ↦ by
    rcases S.exists_edge with ⟨n, hn_ed, hn_sl⟩
    have hn_lt : n < 2 := by
      have h2 := (TauCeti.mem_finiteEdges.mp hn_ed).2; rw [hN_eq (n + 1)] at h2
      split_ifs at h2 with hle
      · omega
      · exact absurd rfl h2
    rw [(hE_iff n).mpr hn_lt |>.2] at hn_sl
    have h1 := congrArg (fun r : ℝ ↦ -2 * r * S.e) hn_sl
    have : (S.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.e_pos.ne'; field_simp at h1
    have heq_he : 2 * S.h = S.e := by exact_mod_cast (show (2 : ℝ) * S.h = S.e by linarith)
    have hh1 : S.h = 1 :=
      Nat.eq_one_of_dvd_coprimes (heq_he ▸ S.coprime_he) dvd_rfl (dvd_mul_left S.h 2)
    have he2 : S.e = 2 := by omega
    have hiff := (phiNewtonSide_props Polynomial.monic_X (by simp) S).2.2.2.2.2.2.2
    have h0 := (hiff 0).mp (by simpa [hh1, he2] using (hE_iff 0).mpr (by omega))
    have h1' := (hiff 1).mp (by simpa [hh1, he2] using (hE_iff 1).mpr (by omega))
    have hnot2 : ¬(S.x₀ ≤ 2 ∧ 2 < S.x₁) := fun h ↦ by
      have := (hiff 2).mpr h; rw [hh1, he2] at this
      exact absurd ((hE_iff 2).mp (by simpa using this)) (by omega)
    have hx0 : S.x₀ = 0 := by omega
    have hx1 : S.x₁ = 2 := by omega
    exact ⟨hh1, he2, hx0, hx1, by rw [PhiNewtonSide.deg_def, hx0, hx1, he2]⟩
  -- Step 3: Compute the residual polynomial `X + 1` and verify `2`-regularity.
  have hR_eq : ∀ S : PhiNewtonSide 2 X fZ, phiResidualPoly 2 X fZ S = X + 1 := fun S ↦ by
    obtain ⟨hh1, he2, hx0, _, hdeg1⟩ := hS_unique S
    have hy0 : S.y₀ = 1 := by rw [PhiNewtonSide.y₀_def, hx0, ha0, hval2]
    ext r; rw [phiResidualPoly_coeff, hdeg1]
    rcases r with _ | _ | r
    · simp only [Nat.zero_le, ↓reduceIte, zero_mul, add_zero, tsub_zero, hx0, hy0, ha0,
        Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
      have hdiv : divPowPrime 2 1 (C (2 : ℤ)) = 1 := by
        ext k; rw [divPowPrime_coeff]; rcases k with _ | k <;> simp [Polynomial.coeff_one]
      rw [hdiv]; simp
    · simp only [le_refl, ↓reduceIte, one_mul, hx0, hy0, hh1, he2, zero_add, tsub_self, ha2,
        Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
      have hdiv : divPowPrime 2 0 (1 : ℤ[X]) = 1 := by
        ext k; rw [divPowPrime_coeff]; rcases k with _ | k <;> simp [Polynomial.coeff_one]
      rw [hdiv]; simp
    · simp [show ¬(r + 2 ≤ 1) by omega, Polynomial.coeff_X, Polynomial.coeff_one]
  have hφ_eq_X : ∀ {φ : (ZMod 2)[X]}, φ.Monic → Irreducible φ → φ ∣ X ^ 2 → φ = X :=
    fun hm hi hd ↦ by
      rcases Polynomial.irreducible_X.dvd_iff.mp (hi.prime.dvd_of_dvd_pow hd) with hu | h
      · exact absurd hu hi.not_isUnit
      · exact Polynomial.eq_of_monic_of_associated hm Polynomial.monic_X h.symm
  have hreg : IsPRegular 2 fZ (fun _ ↦ X) := (isPRegular_iff 2 fZ (fun _ ↦ X)).mpr fun φ hφ_mon
      hφ_irr hφ_dvd ↦ by
    refine ⟨Polynomial.monic_X, by simp [hφ_eq_X hφ_mon hφ_irr (hf_mod2 ▸ hφ_dvd)],
      by rw [ha0]; simp, (isPhiRegular_iff 2 X fZ).mpr fun S ↦ by
        rw [hR_eq S]; exact Polynomial.separable_X_add_C 1⟩
  -- Step 4: Apply Ore's factorization theorem to deduce `e = 2` and `f = 1`.
  refine ⟨K, inferInstance, inferInstance, θ, hminZ, hgen, hminZ.symm ▸ hreg, fun P ↦ ?_⟩
  rcases ore_pRegularNewtonPolygon_primeFactorization 2 θ hgen (fun _ ↦ X) (hminZ.symm ▸ hreg) with
    ⟨e, he_ram, he_in, _⟩
  rw [he_ram P, he_in P]
  have hcheck : ∀ (g : ℤ[X]), g = fZ → ∀ ω : OreFactorTriple 2 g (fun _ ↦ X),
      ω.side.e = 2 ∧ ω.φ.natDegree * ω.ψ.natDegree = 1 := fun g hg ω ↦ by
    subst hg; refine ⟨(hS_unique ω.side).2.1, ?_⟩
    rw [hφ_eq_X ω.φ_monic ω.φ_irred (hf_mod2 ▸ ω.φ_dvd), Polynomial.natDegree_X, one_mul]
    have : (Ideal.span {modP 2 X}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (by simpa [modP] using Polynomial.irreducible_X)
    let _ : Field (ResField 2 X) := Ideal.Quotient.field _
    have := ω.ψ_irred.natDegree_pos
    have := (Polynomial.natDegree_le_of_dvd (hR_eq ω.side ▸ ω.ψ_dvd)
      (Polynomial.monic_X_add_C 1).ne_zero).trans_eq (Polynomial.natDegree_X_add_C 1); omega
  exact hcheck (minpoly ℤ θ) hminZ (e P)

end PaperLib.NumberTheory.KummerDedekind

end
