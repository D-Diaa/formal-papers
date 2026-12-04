/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NumberField.IndexForm.FieldIndex
public import TauCeti.NumberTheory.NumberField.Index.CommonIndexDivisor
public import TauCeti.NumberTheory.NumberField.Monogenic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible

import PaperLib.FieldTheory.Finite.IrreducibleCount
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia

/-!
# Hensel's Criterion for Common Index Divisors and the Field Index

This module defines the field index $i(K) = \gcd\{\theta.\mathrm{index}\}$ of a number field $K$,
establishes its equivalence with common index divisors, and proves Hensel's 1894 criterion
characterizing common index divisors in terms of the residue-degree splitting counts above a prime
$p$ versus the number of monic irreducible polynomials over $\mathbb{F}_p$.

## Main definitions

* `PaperLib.NumberField.fieldIndex`: the field index $i(K) = \gcd\{[\mathcal{O}_K :
  \mathbb{Z}[\theta]]\}$ over all integral primitive elements $\theta$ of $K$.

## Main results

* `NumberField.exists_integralPrimitiveElement`: every number field admits an integral primitive
  element.
* `PaperLib.NumberField.dvd_fieldIndex_iff`: $n \mid i(K)$ if and only if $n$ divides the index of
  every integral primitive element.
* `PaperLib.NumberField.fieldIndex_pos`: $i(K) > 0$.
* `NumberField.dvd_fieldIndex_iff_isCommonIndexDivisor`: $p \mid i(K)$ if and only if $p$ is a
  common index divisor of $K$.
* `NumberField.fieldIndex_eq_one_iff`: $i(K) = 1$ if and only if no prime is a common index
  divisor of $K$.
* `PaperLib.NumberField.fieldIndex_eq_one_of_isMonogenic`: every monogenic number field has field
  index $1$.
* `NumberField.not_isCommonIndexDivisor_of_forall_ncard_le`: the sufficiency direction of Hensel's
  criterion.
* `NumberField.isCommonIndexDivisor_iff_exists_ncard_lt`: Hensel's criterion characterizing common
  index divisors.
* `NumberField.dvd_fieldIndex_iff_exists_ncard_lt`: Hensel's criterion stated in terms of the
  field index $i(K)$.
* `Polynomial.one_le_ncard_monicIrreduciblesOfDegree`,
  `Polynomial.ncard_monicIrreduciblesOfDegree_two_zmod`,
  `Polynomial.ncard_monicIrreduciblesOfDegree_three_zmod`, and
  `Polynomial.two_le_ncard_monicIrreduciblesOfDegree_three_zmod`: explicit counts and lower bounds
  for monic irreducible polynomials over $\mathbb{F}_p$.

## Axiom audit

All results in this module are proved under standard Lean axioms.

## References

* K. Hensel, *Arithmetische Untersuchungen über die gemeinsamen außerwesentlichen
  Discriminantentheiler einer Gattung*, J. Reine Angew. Math. 113 (1894), 128–160.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, 3rd ed., Springer, 2004,
  Ch. 4 §4.
-/

public section

open scoped NumberField IntermediateField
open Ideal Polynomial TauCeti.NumberField

namespace Polynomial

/-! ### Monic irreducible polynomial counts over `ZMod p` -/

/-- For every prime `p` and positive degree `d`, there is at least one monic irreducible
polynomial of degree `d` over `ZMod p`. -/
theorem one_le_ncard_monicIrreduciblesOfDegree (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d) :
    1 ≤ (monicIrreduciblesOfDegree (ZMod p) d).ncard := by
  have hpos : 0 < monicIrreducibleCount (ZMod p) d := monicIrreducibleCount_pos (ZMod p) hd
  rw [monicIrreducibleCount_def, Nat.card_coe_set_eq] at hpos
  exact hpos

/-- The number of monic irreducible quadratic polynomials over `ZMod p` equals `p * (p - 1) / 2`. -/
theorem ncard_monicIrreduciblesOfDegree_two_zmod (p : ℕ) [Fact p.Prime] :
    (monicIrreduciblesOfDegree (ZMod p) 2).ncard = p * (p - 1) / 2 := by
  have h := monicIrreducibleCount_two (ZMod p)
  rw [monicIrreducibleCount_def, Nat.card_coe_set_eq, Nat.card_zmod] at h
  rw [h]
  have hsq : p ^ 2 - p = p * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, sq]
  rw [hsq]

/-- The number of monic irreducible cubic polynomials over `ZMod p` equals
`p * (p ^ 2 - 1) / 3`. -/
theorem ncard_monicIrreduciblesOfDegree_three_zmod (p : ℕ) [Fact p.Prime] :
    (monicIrreduciblesOfDegree (ZMod p) 3).ncard = p * (p ^ 2 - 1) / 3 := by
  have h := monicIrreducibleCount_prime (ZMod p) Nat.prime_three
  rw [monicIrreducibleCount_def, Nat.card_coe_set_eq, Nat.card_zmod] at h
  rw [h]
  have hcb : p ^ 3 - p = p * (p ^ 2 - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
  rw [hcb]

/-- For every prime `p`, there are at least `2` monic irreducible cubic polynomials over
`ZMod p`. -/
theorem two_le_ncard_monicIrreduciblesOfDegree_three_zmod (p : ℕ) [Fact p.Prime] :
    2 ≤ (monicIrreduciblesOfDegree (ZMod p) 3).ncard := by
  rw [ncard_monicIrreduciblesOfDegree_three_zmod]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hnum : 6 ≤ p * (p ^ 2 - 1) := by
    have hsq : 3 ≤ p ^ 2 - 1 := by
      have : 4 ≤ p ^ 2 := by nlinarith
      omega
    nlinarith
  omega

end Polynomial

namespace NumberField

/-! ### Existence of integral primitive elements and the field index -/

/-- Every number field admits an integral primitive element. -/
theorem exists_integralPrimitiveElement (K : Type*) [Field K] [NumberField K] :
    Nonempty (IntegralPrimitiveElement K) := by
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) (Rₘ := ℚ) γ
      (Algebra.IsIntegral.isIntegral γ)
  let a : 𝓞 K := ⟨d • γ, hint⟩
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
  have hγ_eq : (a : K) = (d : ℚ) • γ := by
    change d • γ = (d : ℚ) • γ
    exact (Int.cast_smul_eq_zsmul ℚ d γ).symm
  have htop_int : ℚ⟮(a : K)⟯ = ⊤ := by
    rw [eq_top_iff, ← hγ, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have ha_mem : (a : K) ∈ ℚ⟮(a : K)⟯ := IntermediateField.mem_adjoin_simple_self ℚ (a : K)
    have hsmul : (d : ℚ)⁻¹ • (a : K) ∈ ℚ⟮(a : K)⟯ :=
      SMulMemClass.smul_mem (d : ℚ)⁻¹ ha_mem
    have hinv : (d : ℚ)⁻¹ • (a : K) = γ := by
      rw [hγ_eq, smul_smul, inv_mul_cancel₀ hdq, one_smul]
    rwa [hinv] at hsmul
  have htop : Algebra.adjoin ℚ {(a : K)} = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ => IsAlgebraic.of_finite ℚ x)).mp htop_int
  exact ⟨⟨a, htop⟩⟩

variable {K : Type*} [Field K] [NumberField K]

/-- The field index divides the index of every integral primitive element. -/
theorem fieldIndex_dvd (θ : IntegralPrimitiveElement K) :
    PaperLib.NumberField.fieldIndex K ∣ θ.index :=
  PaperLib.NumberField.dvd_fieldIndex_iff.mp dvd_rfl θ

/-- A natural number `p` divides `PaperLib.NumberField.fieldIndex K` if and only if `p` is a
common index divisor of `K`. -/
theorem dvd_fieldIndex_iff_isCommonIndexDivisor {p : ℕ} :
    p ∣ PaperLib.NumberField.fieldIndex K ↔ IsCommonIndexDivisor p K := by
  rw [PaperLib.NumberField.dvd_fieldIndex_iff, isCommonIndexDivisor_iff]

/-- The field index equals `1` if and only if `K` has no prime common index divisor. -/
theorem fieldIndex_eq_one_iff :
    PaperLib.NumberField.fieldIndex K = 1 ↔ ∀ p : ℕ, p.Prime → ¬ IsCommonIndexDivisor p K := by
  constructor
  · intro h1 p hp hcid
    have hdvd : p ∣ 1 := h1 ▸ dvd_fieldIndex_iff_isCommonIndexDivisor.mpr hcid
    exact hp.ne_one (Nat.dvd_one.mp hdvd)
  · intro hno
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    exact hno p hp (dvd_fieldIndex_iff_isCommonIndexDivisor.mp hdvd)

/-! ### Private auxiliary lemmas for Hensel's criterion -/

section HenselAux

variable (p : ℕ) [Fact p.Prime]

/-- First-order Taylor expansion modulo the square of an ideal: for any polynomial `G` over a
commutative ring `R` and any `π ∈ I`, `G(a + π) ≡ G(a) + G'(a) π (mod I^2)`. -/
private theorem eval_add_sub_mem_sq {R : Type*} [CommRing R] {I : Ideal R}
    (G : R[X]) (a : R) {π : R} (hπ : π ∈ I) :
    G.eval (a + π) - (G.eval a + G.derivative.eval a * π) ∈ I ^ 2 := by
  induction G using Polynomial.induction_on with
  | C r =>
    simp
  | add f g hf hg =>
    have hEq :
        (f + g).eval (a + π) - ((f + g).eval a + (f + g).derivative.eval a * π) =
          (f.eval (a + π) - (f.eval a + f.derivative.eval a * π)) +
          (g.eval (a + π) - (g.eval a + g.derivative.eval a * π)) := by
      simp only [eval_add, derivative_add]
      ring
    rw [hEq]
    exact (I ^ 2).add_mem hf hg
  | monomial n r ih =>
    have hX : C r * X ^ (n + 1) = (C r * X ^ n) * X := by ring
    rw [hX]
    set f : R[X] := C r * X ^ n
    have hrem : f.eval (a + π) - (f.eval a + f.derivative.eval a * π) ∈ I ^ 2 := ih
    have hEq :
        (f * X).eval (a + π) - ((f * X).eval a + (f * X).derivative.eval a * π) =
          (f.eval (a + π) - (f.eval a + f.derivative.eval a * π)) * (a + π) +
          f.derivative.eval a * (π * π) := by
      simp only [eval_mul, eval_X, derivative_mul, derivative_X, eval_add, mul_one]
      ring
    rw [hEq]
    have hπ2 : π * π ∈ I ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul hπ hπ
    exact (I ^ 2).add_mem ((I ^ 2).mul_mem_right _ hrem) ((I ^ 2).mul_mem_left _ hπ2)

omit [NumberField K] in
/-- Specialization of `eval_add_sub_mem_sq` to integer polynomials evaluated in `𝓞 K`. -/
private theorem aeval_add_sub_mem_sq {I : Ideal (𝓞 K)} (G : ℤ[X]) (a : 𝓞 K)
    {π : 𝓞 K} (hπ : π ∈ I) :
    aeval (a + π) G - (aeval a G + aeval a G.derivative * π) ∈ I ^ 2 := by
  have h := eval_add_sub_mem_sq (G.map (algebraMap ℤ (𝓞 K))) a hπ
  simpa [aeval_def, eval₂_eq_eval_map, Polynomial.derivative_map] using h

/-- For a nonzero prime `Q` of `𝓞 K` lying over `(p)`, `Q` is maximal and `(p : 𝓞 K) ∈ Q`. -/
private theorem isMaximal_and_natCast_mem_of_mem_primesOver
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    Q.IsMaximal ∧ (p : 𝓞 K) ∈ Q := by
  have hprime : Q.IsPrime := hQ.1
  have hover : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_mem : (p : 𝓞 K) ∈ Q := by
    have h1 : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
    rw [hover.over] at h1
    simpa [Ideal.mem_comap] using h1
  have hQ_ne : Q ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hp_mem
    have : ((p : ℤ) : 𝓞 K) = 0 := by simpa using hp_mem
    exact hp_ne ((algebraMap ℤ (𝓞 K)).injective_int (by simpa using this))
  exact ⟨hprime.isMaximal hQ_ne, hp_mem⟩

/-- The residue field `𝓞 K ⧸ Q` of a prime `Q` above `p` has characteristic `p`. -/
private theorem charP_quotient_of_mem_primesOver
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    CharP (𝓞 K ⧸ Q) p := by
  have ⟨hmax, hp_mem⟩ := isMaximal_and_natCast_mem_of_mem_primesOver p hQ
  have : Q.IsMaximal := hmax
  have h0 : ((p : ℕ) : 𝓞 K ⧸ Q) = 0 := by
    change Ideal.Quotient.mk Q (p : 𝓞 K) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr h0

/-- The residue field `𝓞 K ⧸ Q` is finite of `ZMod p`-dimension `Q.inertiaDeg ℤ` and
cardinality `p ^ Q.inertiaDeg ℤ`. -/
private theorem residue_field_finrank_and_natCard
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    [Algebra (ZMod p) (𝓞 K ⧸ Q)] :
    Finite (𝓞 K ⧸ Q) ∧
      Module.finrank (ZMod p) (𝓞 K ⧸ Q) = Q.inertiaDeg ℤ ∧
      Nat.card (𝓞 K ⧸ Q) = p ^ Q.inertiaDeg ℤ := by
  have : Q.IsPrime := hQ.1
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
  have hcard : Nat.card (𝓞 K ⧸ Q) = p ^ Q.inertiaDeg ℤ := by
    rw [← Ideal.absNorm_eq_natCard, Ideal.pow_inertiaDeg p Q]
  have hcard_ne : Nat.card (𝓞 K ⧸ Q) ≠ 0 := by
    rw [hcard]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : Finite (𝓞 K ⧸ Q) := Nat.finite_of_card_ne_zero hcard_ne
  have : Module.Finite (ZMod p) (𝓞 K ⧸ Q) := Module.Finite.of_finite
  have hcard_zmod : Nat.card (𝓞 K ⧸ Q) = p ^ Module.finrank (ZMod p) (𝓞 K ⧸ Q) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := 𝓞 K ⧸ Q), Nat.card_zmod]
  have hfinrank : Module.finrank (ZMod p) (𝓞 K ⧸ Q) = Q.inertiaDeg ℤ :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le (hcard_zmod.symm.trans hcard)
  exact ⟨‹Finite (𝓞 K ⧸ Q)›, hfinrank, hcard⟩

/-- Over any finite field `F` of degree `d` over `ZMod p`, every monic irreducible polynomial `g`
of degree `d` over `ZMod p` has a simple root `αbar : F` that generates `F` over `ZMod p`. -/
private theorem exists_finiteField_root_and_adjoin_top
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    {d : ℕ} (hd_pos : 0 < d) (hfinrank : Module.finrank (ZMod p) F = d)
    {g : (ZMod p)[X]} (hg : g ∈ monicIrreduciblesOfDegree (ZMod p) d) :
    ∃ αbar : F,
      aeval αbar g = 0 ∧
      aeval αbar g.derivative ≠ 0 ∧
      minpoly (ZMod p) αbar = g ∧
      Algebra.adjoin (ZMod p) {αbar} = ⊤ := by
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨hg_monic, hg_irr, hg_deg⟩ := mem_monicIrreduciblesOfDegree_iff.mp hg
  have hg_dvd : g ∣ (X ^ (Nat.card (ZMod p) ^ d) - X : (ZMod p)[X]) := by
    rw [X_pow_natCard_pow_sub_X_eq_prod (ZMod p) hd_pos]
    have hd_mem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hd_pos.ne'⟩
    have hg_fin : g ∈ monicIrreduciblesFinset (ZMod p) d :=
      mem_monicIrreduciblesFinset.mpr ⟨hg_monic, hg_irr, hg_deg⟩
    exact (Finset.dvd_prod_of_mem _ hg_fin).trans
      (Finset.dvd_prod_of_mem (fun k => ∏ f ∈ monicIrreduciblesFinset (ZMod p) k, f) hd_mem)
  have hcard_eq : Nat.card (ZMod p) ^ d = Fintype.card F := by
    have : Module.Finite (ZMod p) F := Module.Finite.of_finite
    rw [← hfinrank, ← Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
      Nat.card_eq_fintype_card]
  rw [hcard_eq] at hg_dvd
  have hsplits_big :
      (Polynomial.map (algebraMap (ZMod p) F) (X ^ Fintype.card F - X)).Splits :=
    FiniteField.splits_X_pow_card_sub_X p
  have hbig_ne :
      Polynomial.map (algebraMap (ZMod p) F) (X ^ Fintype.card F - X) ≠ 0 := by
    have hmon : (X ^ Fintype.card F - X : (ZMod p)[X]).Monic := by
      rw [← hcard_eq]
      exact monic_X_pow_natCard_pow_sub_X (ZMod p) hd_pos
    exact Polynomial.map_monic_ne_zero hmon
  have hsplits_g : (g.map (algebraMap (ZMod p) F)).Splits :=
    hsplits_big.of_dvd hbig_ne (Polynomial.map_dvd _ hg_dvd)
  have hg_map_deg : (g.map (algebraMap (ZMod p) F)).natDegree = d := by
    rw [hg_monic.natDegree_map, hg_deg]
  have hg_ne_unit : (g.map (algebraMap (ZMod p) F)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.map_monic_ne_zero hg_monic), hg_map_deg]
    exact Nat.cast_ne_zero.mpr hd_pos.ne'
  obtain ⟨αbar, hαbar_root⟩ := hsplits_g.exists_eval_eq_zero hg_ne_unit
  have hαbar_aeval : aeval αbar g = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hαbar_root
  have hg_sep : g.Separable := by
    have hsep_big : (X ^ Fintype.card F - X : (ZMod p)[X]).Separable := by
      rw [← hcard_eq]
      exact separable_X_pow_natCard_pow_sub_X (ZMod p) hd_pos
    exact hsep_big.of_dvd hg_dvd
  have hαbar_deriv : aeval αbar g.derivative ≠ 0 := by
    intro h0
    obtain ⟨u, v, huv⟩ := hg_sep
    have h1 := congrArg (aeval αbar) huv
    simp [hαbar_aeval, h0] at h1
  have hmin : minpoly (ZMod p) αbar = g :=
    (minpoly.eq_of_irreducible_of_monic hg_irr hαbar_aeval hg_monic).symm
  have hadjoin_top : Algebra.adjoin (ZMod p) {αbar} = ⊤ := by
    have hfin_adjoin : Module.finrank (ZMod p) (Algebra.adjoin (ZMod p) {αbar}) = d := by
      have hint : IsIntegral (ZMod p) αbar := Algebra.IsIntegral.isIntegral αbar
      rw [PowerBasis.finrank (Algebra.adjoin.powerBasis hint),
        Algebra.adjoin.powerBasis_dim, hmin, hg_deg]
    have : FiniteDimensional (ZMod p) F := Module.Finite.of_finite
    have hsub_top : (Algebra.adjoin (ZMod p) {αbar}).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hfin_adjoin.trans hfinrank.symm)
    exact Subalgebra.toSubmodule_injective hsub_top
  exact ⟨αbar, hαbar_aeval, hαbar_deriv, hmin, hadjoin_top⟩

/-- Given a monic irreducible polynomial `g` over `ZMod p` of degree `Q.inertiaDeg ℤ`, there is a
lift `G : ℤ[X]` of `g` and an element `a : 𝓞 K` such that `G(a) ∈ Q \ Q^2`, `G'(a) ∉ Q`, and
`a mod Q` generates `𝓞 K ⧸ Q` over `ZMod p`. -/
private theorem exists_local_generator
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    {g : (ZMod p)[X]} (hg : g ∈ monicIrreduciblesOfDegree (ZMod p) (Q.inertiaDeg ℤ)) :
    ∃ (G : ℤ[X]) (a : 𝓞 K),
      G.map (Int.castRingHom (ZMod p)) = g ∧
      aeval a G ∈ Q ∧
      aeval a G ∉ Q ^ 2 ∧
      (∀ z : 𝓞 K ⧸ Q, ∃ F : ℤ[X], Ideal.Quotient.mk Q (aeval a F) = z) ∧
      (∀ H : ℤ[X], H.map (Int.castRingHom (ZMod p)) ≠ 0 →
        ¬ g ∣ H.map (Int.castRingHom (ZMod p)) → aeval a H ∉ Q) := by
  have : Q.IsPrime := hQ.1
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
  have : Q.IsMaximal := (isMaximal_and_natCast_mem_of_mem_primesOver p hQ).1
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  have : CharP (𝓞 K ⧸ Q) p := charP_quotient_of_mem_primesOver p hQ
  let : Algebra (ZMod p) (𝓞 K ⧸ Q) := ZMod.algebra (𝓞 K ⧸ Q) p
  obtain ⟨hfin, hfinrank, _⟩ := residue_field_finrank_and_natCard p hQ
  have : Finite (𝓞 K ⧸ Q) := hfin
  have hd_pos : 0 < Q.inertiaDeg ℤ := Ideal.inertiaDeg_pos Q ℤ
  obtain ⟨αbar, hαbar_aeval, hαbar_deriv, hmin, hadjoin_top⟩ :=
    exists_finiteField_root_and_adjoin_top p (F := 𝓞 K ⧸ Q) hd_pos hfinrank hg
  obtain ⟨G, hG_map⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective g
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective αbar
  have haeval_mod : ∀ (H : ℤ[X]) (x : 𝓞 K),
      Ideal.Quotient.mk Q (aeval x H) =
        aeval (Ideal.Quotient.mk Q x) (H.map (Int.castRingHom (ZMod p))) := by
    intro H x
    have hring :
        (algebraMap (ZMod p) (𝓞 K ⧸ Q)).comp (Int.castRingHom (ZMod p)) =
          (Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 K)) :=
      Subsingleton.elim _ _
    simp only [aeval_def, eval₂_map, Polynomial.hom_eval₂, hring]
  have hQ_lt : Q ^ 2 < Q := by
    have hQ_ne_bot : Q ≠ ⊥ := by
      intro hbot
      have hp_mem := (isMaximal_and_natCast_mem_of_mem_primesOver p hQ).2
      rw [hbot, Ideal.mem_bot] at hp_mem
      have : ((p : ℤ) : 𝓞 K) = 0 := by simpa using hp_mem
      exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        ((algebraMap ℤ (𝓞 K)).injective_int (by simpa using this))
    have hQ_ne_top : Q ≠ ⊤ := hQ.1.ne_top
    have hle : Q ^ 2 ≤ Q := Ideal.pow_le_self (by norm_num)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have h1 : Q * Q = Q * ⊤ := by simpa [sq] using heq
    exact hQ_ne_top (mul_left_cancel₀ hQ_ne_bot h1)
  obtain ⟨π, hπ_mem, hπ_not⟩ := IsConcreteLE.exists_of_lt hQ_lt
  have hGa₀ : aeval a₀ G ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, haeval_mod, ha₀, hG_map, hαbar_aeval]
  have hG'a₀ : aeval a₀ G.derivative ∉ Q := by
    intro hmem
    have h0 : Ideal.Quotient.mk Q (aeval a₀ G.derivative) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [haeval_mod, ha₀, ← Polynomial.derivative_map, hG_map] at h0
    exact hαbar_deriv h0
  obtain ⟨a, ha_mod, hGa_mem, hGa_not⟩ :
      ∃ a : 𝓞 K, Ideal.Quotient.mk Q a = αbar ∧ aeval a G ∈ Q ∧ aeval a G ∉ Q ^ 2 := by
    by_cases hsq : aeval a₀ G ∈ Q ^ 2
    · refine ⟨a₀ + π, ?_, ?_, ?_⟩
      · rw [map_add, ha₀, Ideal.Quotient.eq_zero_iff_mem.mpr hπ_mem, add_zero]
      · rw [← Ideal.Quotient.eq_zero_iff_mem, haeval_mod, map_add, ha₀,
          Ideal.Quotient.eq_zero_iff_mem.mpr hπ_mem, add_zero, hG_map, hαbar_aeval]
      · intro hmem2
        have htaylor := aeval_add_sub_mem_sq G a₀ hπ_mem
        have hsum : aeval a₀ G + aeval a₀ G.derivative * π ∈ Q ^ 2 := by
          have := (Q ^ 2).sub_mem hmem2 htaylor
          simpa using this
        have hprod : aeval a₀ G.derivative * π ∈ Q ^ 2 := by
          have := (Q ^ 2).sub_mem hsum hsq
          simpa using this
        have hcop1 : IsCoprime (Ideal.span {aeval a₀ G.derivative}) Q := by
          rw [Ideal.isCoprime_iff_sup_eq]
          by_contra hne
          exact hG'a₀
            (‹Q.IsMaximal›.eq_of_le hne le_sup_right ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
        have hcop2 : IsCoprime (Ideal.span {aeval a₀ G.derivative}) (Q ^ 2) :=
          hcop1.pow_right
        rw [Ideal.isCoprime_iff_exists] at hcop2
        obtain ⟨u, hu, v, hv, huv⟩ := hcop2
        rw [Ideal.mem_span_singleton] at hu
        obtain ⟨c, rfl⟩ := hu
        have hπ_in : π ∈ Q ^ 2 := by
          have h1 : π = c * (aeval a₀ G.derivative * π) + v * π := by
            linear_combination -huv * π
          rw [h1]
          exact (Q ^ 2).add_mem ((Q ^ 2).mul_mem_left c hprod) ((Q ^ 2).mul_mem_right π hv)
        exact hπ_not hπ_in
    · exact ⟨a₀, ha₀, hGa₀, hsq⟩
  refine ⟨G, a, hG_map, hGa_mem, hGa_not, ?_, ?_⟩
  · intro z
    have hz : z ∈ Algebra.adjoin (ZMod p) {αbar} := by rw [hadjoin_top]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨f, rfl⟩ := hz
    obtain ⟨F, hF⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
      ZMod.intCast_surjective f
    refine ⟨F, ?_⟩
    rw [haeval_mod, ha_mod, hF]
    rfl
  · intro H _ hndvd hmem
    have h0 : aeval αbar (H.map (Int.castRingHom (ZMod p))) = 0 := by
      rw [← ha_mod, ← haeval_mod]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact hndvd (hmin ▸ minpoly.dvd (ZMod p) αbar h0)

/-- In a Dedekind domain, if `π ∈ Q \ Q^2` for a nonzero prime `Q`, then
`Ideal.span {π ^ k} ⊔ Q ^ (k + 1) = Q ^ k` for all `k : ℕ`. -/
private theorem span_pow_sup_pow_succ_eq {Q : Ideal (𝓞 K)} [Q.IsPrime] (hQ0 : Q ≠ ⊥)
    {π : 𝓞 K} (hπ_mem : π ∈ Q) (hπ_not : π ∉ Q ^ 2) (k : ℕ) :
    Ideal.span {π ^ k} ⊔ Q ^ (k + 1) = Q ^ k := by
  classical
  set J : Ideal (𝓞 K) := Ideal.span {π ^ k} ⊔ Q ^ (k + 1)
  have hle : J ≤ Q ^ k := by
    refine sup_le ?_ (Ideal.pow_le_pow_right (Nat.le_succ k))
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hπ_mem k
  have hJ_dvd : J ∣ Q ^ (k + 1) := Ideal.dvd_iff_le.mpr le_sup_right
  have hQ_prime : Prime Q := Ideal.prime_of_isPrime hQ0 ‹Q.IsPrime›
  have hQ_irr : Irreducible Q := hQ_prime.irreducible
  obtain ⟨m, hm_le, hJ_assoc⟩ := (dvd_prime_pow hQ_prime (k + 1)).mp hJ_dvd
  have hJ_eq : J = Q ^ m := associated_iff_eq.mp hJ_assoc
  have hm_lt : m < k + 1 := by
    refine lt_of_le_of_ne hm_le ?_
    intro hm_eq
    have hπk : π ^ k ∈ Q ^ (k + 1) := by
      have : π ^ k ∈ J := Ideal.mem_sup_left (Ideal.subset_span rfl)
      rwa [hJ_eq, hm_eq] at this
    have hπ0 : π ≠ 0 := fun h => hπ_not (by simp [h])
    have hspan_ne : Ideal.span {π} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hπ0
    have hcount_le :
        Multiset.count (normalize Q) (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π}))
          ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ Multiset.count (normalize Q)
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π})) := by omega
      have hdvd2 : Q ^ 2 ∣ Ideal.span {π} := by
        rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero 2 hQ0) hspan_ne]
        rw [UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hQ_irr]
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x = Q
        · subst hx; simpa using h2
        · simp [hx]
      exact hπ_not ((Ideal.span_singleton_le_iff_mem (Q ^ 2)).mp (Ideal.dvd_iff_le.mp hdvd2))
    have hdvd_k1 : Q ^ (k + 1) ∣ (Ideal.span {π}) ^ k := by
      rw [Ideal.span_singleton_pow]
      exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (Q ^ (k + 1))).mpr hπk)
    have hcount_ge :
        k + 1 ≤ Multiset.count (normalize Q)
          (UniqueFactorizationMonoid.normalizedFactors ((Ideal.span {π}) ^ k)) := by
      have hle_nf := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero (k + 1) hQ0) (pow_ne_zero k hspan_ne)).mp hdvd_k1
      have h1 := Multiset.le_iff_count.mp hle_nf (normalize Q)
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hQ_irr] at h1
      simpa using h1
    rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul] at hcount_ge
    have hmul_le :
        k * Multiset.count (normalize Q)
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π})) ≤ k * 1 :=
      Nat.mul_le_mul_left k hcount_le
    omega
  have hge : Q ^ k ≤ J := by
    rw [hJ_eq]
    exact Ideal.pow_le_pow_right (Nat.lt_succ_iff.mp hm_lt)
  exact le_antisymm hle hge

/-- Lifting surjectivity from `𝓞 K ⧸ Q` to `𝓞 K ⧸ Q^k` using a polynomial uniformizer `G(α)`. -/
private theorem exists_aeval_sub_mem_pow {Q : Ideal (𝓞 K)} [Q.IsPrime] (hQ0 : Q ≠ ⊥)
    {α : 𝓞 K} {G : ℤ[X]}
    (hsurj1 : ∀ z : 𝓞 K ⧸ Q, ∃ F : ℤ[X], Ideal.Quotient.mk Q (aeval α F) = z)
    (hπ_mem : aeval α G ∈ Q) (hπ_not : aeval α G ∉ Q ^ 2) :
    ∀ (k : ℕ) (x : 𝓞 K), ∃ F : ℤ[X], x - aeval α F ∈ Q ^ k := by
  intro k
  induction k with
  | zero =>
    intro x
    exact ⟨0, by simp⟩
  | succ k ih =>
    intro x
    obtain ⟨F₀, hF₀⟩ := ih x
    set r : 𝓞 K := x - aeval α F₀
    have hr_in : r ∈ Ideal.span {(aeval α G) ^ k} ⊔ Q ^ (k + 1) := by
      rwa [span_pow_sup_pow_succ_eq hQ0 hπ_mem hπ_not k]
    rw [Submodule.mem_sup] at hr_in
    obtain ⟨a, ha, r', hr', har⟩ := hr_in
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨H, hH⟩ := hsurj1 (Ideal.Quotient.mk Q u)
    have hu_sub : u - aeval α H ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hH, sub_self]
    refine ⟨F₀ + H * G ^ k, ?_⟩
    have hdiff :
        x - aeval α (F₀ + H * G ^ k) =
          (aeval α G) ^ k * (u - aeval α H) + r' := by
      simp only [map_add, map_mul, map_pow]
      have : x - aeval α F₀ = (aeval α G) ^ k * u + r' := har.symm
      linear_combination this
    rw [hdiff]
    have hterm : (aeval α G) ^ k * (u - aeval α H) ∈ Q ^ (k + 1) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ_mem k) hu_sub
    exact (Q ^ (k + 1)).add_mem hterm hr'

/-- Perturbing an integer `α₀ : 𝓞 K` by a multiple of `p^2 * θ` yields an integral primitive
element of `K` congruent to `α₀` modulo `p^2`. -/
private theorem exists_primitive_perturbation (α₀ : 𝓞 K) :
    ∃ (θ : IntegralPrimitiveElement K) (m : ℕ),
      (θ : 𝓞 K) = α₀ + ((m * p ^ 2 : ℕ) : 𝓞 K) * (exists_integralPrimitiveElement K).some.1 := by
  set β : IntegralPrimitiveElement K := (exists_integralPrimitiveElement K).some
  have hβ_top : ℚ⟮(β.1 : K)⟯ = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ => IsAlgebraic.of_finite ℚ x)).mpr β.2
  have : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K ⟨(β.1 : K), hβ_top⟩
  let f : ℕ → IntermediateField ℚ K :=
    fun m => ℚ⟮((α₀ + ((m * p ^ 2 : ℕ) : 𝓞 K) * β.1 : 𝓞 K) : K)⟯
  obtain ⟨m₁, m₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hm_top : f m₁ = ⊤ := by
    rw [eq_top_iff, ← hβ_top, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have h1 : ((α₀ + ((m₁ * p ^ 2 : ℕ) : 𝓞 K) * β.1 : 𝓞 K) : K) ∈ f m₁ :=
      IntermediateField.mem_adjoin_simple_self ℚ _
    have h2 : ((α₀ + ((m₂ * p ^ 2 : ℕ) : 𝓞 K) * β.1 : 𝓞 K) : K) ∈ f m₁ := by
      rw [heq]
      exact IntermediateField.mem_adjoin_simple_self ℚ _
    have hsub :
        (((m₁ : ℚ) - (m₂ : ℚ)) * ((p : ℚ) ^ 2)) • (β.1 : K) ∈ f m₁ := by
      have hdiff := (f m₁).sub_mem h1 h2
      have hEq :
          ((α₀ + ((m₁ * p ^ 2 : ℕ) : 𝓞 K) * β.1 : 𝓞 K) : K) -
          ((α₀ + ((m₂ * p ^ 2 : ℕ) : 𝓞 K) * β.1 : 𝓞 K) : K) =
          (((m₁ : ℚ) - (m₂ : ℚ)) * ((p : ℚ) ^ 2)) • (β.1 : K) := by
        rw [Algebra.smul_def]
        push_cast
        ring
      rwa [hEq] at hdiff
    have hc_ne : ((m₁ : ℚ) - (m₂ : ℚ)) * ((p : ℚ) ^ 2) ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hne)) ?_
      exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hinv :
        (((m₁ : ℚ) - (m₂ : ℚ)) * ((p : ℚ) ^ 2))⁻¹ •
          ((((m₁ : ℚ) - (m₂ : ℚ)) * ((p : ℚ) ^ 2)) • (β.1 : K)) ∈ f m₁ :=
      SMulMemClass.smul_mem (((m₁ : ℚ) - (m₂ : ℚ)) * ((p : ℚ) ^ 2))⁻¹ hsub
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hinv
  have hadj_top :
      Algebra.adjoin ℚ {((α₀ + ((m₁ * p ^ 2 : ℕ) : 𝓞 K) * β.1 : 𝓞 K) : K)} = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ => IsAlgebraic.of_finite ℚ x)).mp hm_top
  exact ⟨⟨α₀ + ((m₁ * p ^ 2 : ℕ) : 𝓞 K) * β.1, hadj_top⟩, m₁, rfl⟩

/-- If `𝓞 K = ℤ[θ] + p 𝓞 K`, then `p` does not divide `θ.index`. -/
private theorem not_dvd_index_of_forall_exists_adjoin_add_mul
    (θ : IntegralPrimitiveElement K)
    (h : ∀ x : 𝓞 K, ∃ y ∈ θ.adjoin, x - y ∈ Ideal.span {(p : 𝓞 K)}) :
    ¬ p ∣ θ.index := by
  intro hdvd
  have : Fintype θ.Quotient := Fintype.ofFinite θ.Quotient
  -- Multiplication by `p` on the finite additive group `θ.Quotient` is surjective, hence bijective.
  have hsurj : Function.Surjective (fun q : θ.Quotient => p • q) := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, hy, hmem⟩ := h x
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨z, hz⟩ := hmem
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    have hEq : x - (p : 𝓞 K) * z = y := by linear_combination hz
    dsimp only
    rw [← sub_eq_zero]
    change θ.adjoin.toSubmodule.mkQ (p • z - x) = 0
    rw [θ.mkQ_eq_zero_iff]
    have hneg : p • z - x = -y := by
      have : p • z = (p : 𝓞 K) * z := by simp [nsmul_eq_mul]
      linear_combination -hEq + this
    rw [hneg]
    exact θ.adjoin.neg_mem hy
  have hinj : Function.Injective (fun q : θ.Quotient => p • q) :=
    Finite.injective_iff_surjective.mpr hsurj
  -- By Cauchy's theorem, `p ∣ θ.index` produces a nonzero element killed by `p`.
  have hcard : p ∣ Fintype.card θ.Quotient := by
    rwa [← Nat.card_eq_fintype_card, ← θ.index_def]
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card p hcard
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hq
    exact (Fact.out : p.Prime).ne_one hq.symm
  have hpq : p • q = 0 := by
    rw [← hq, addOrderOf_nsmul_eq_zero]
  exact hq_ne (hinj (by simpa using hpq))

end HenselAux

/-! ### Hensel's criterion (1894) -/

/-- **Hensel's criterion (sufficiency direction).** If for every positive integer `d`, the number of
primes of `𝓞 K` above `p` of residue degree `d` is at most the number of monic irreducible
polynomials of degree `d` over `ZMod p`, then `p` is not a common index divisor of `K`. -/
theorem not_isCommonIndexDivisor_of_forall_ncard_le (p : ℕ) [Fact p.Prime]
    (h : ∀ d : ℕ, 0 < d →
      (primesOverOfInertiaDeg K p d).ncard ≤
        (monicIrreduciblesOfDegree (ZMod p) d).ncard) :
    ¬ IsCommonIndexDivisor p K := by
  classical
  -- Step 1: Assign distinct monic irreducible polynomials `g Q` of degree `Q.inertiaDeg ℤ` to all
  -- primes `Q` above `p`.
  set S := (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)
  have hS_fin : S.Finite := IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 K)
  have : Finite S := hS_fin.to_subtype
  have : Fintype S := Fintype.ofFinite S
  -- For each `d > 0`, pick an injection `primesOverOfInertiaDeg K p d → monicIrreduciblesOfDegree`.
  have hex_inj : ∀ d : ℕ, 0 < d →
      ∃ φ : S → (ZMod p)[X],
        (∀ Q ∈ primesOverOfInertiaDeg K p d, φ Q ∈ monicIrreduciblesOfDegree (ZMod p) d) ∧
        Set.InjOn φ (primesOverOfInertiaDeg K p d) := by
    intro d hd
    have hfin_lhs : (primesOverOfInertiaDeg K p d).Finite := Set.toFinite _
    have hfin_rhs : (monicIrreduciblesOfDegree (ZMod p) d).Finite :=
      finite_monicIrreduciblesOfDegree (ZMod p) d
    have hle := h d hd
    rw [Set.ncard_eq_toFinset_card _ hfin_lhs, Set.ncard_eq_toFinset_card _ hfin_rhs] at hle
    have hcard_le : Fintype.card hfin_lhs.toFinset ≤ Fintype.card hfin_rhs.toFinset := by
      simpa only [Fintype.card_coe] using hle
    obtain ⟨f, hf_inj⟩ :=
      Function.Embedding.nonempty_of_card_le hcard_le
    refine ⟨fun Q => if hQ : Q ∈ hfin_lhs.toFinset then (f ⟨Q, hQ⟩ : (ZMod p)[X]) else 0,
      ?_, ?_⟩
    · intro Q hQ
      have hQ' : Q ∈ hfin_lhs.toFinset := hfin_lhs.mem_toFinset.mpr hQ
      simp only [hQ', ↓reduceDIte]
      exact hfin_rhs.mem_toFinset.mp (f ⟨Q, hQ'⟩).2
    · intro Q₁ hQ₁ Q₂ hQ₂ heq
      have hQ₁' : Q₁ ∈ hfin_lhs.toFinset := hfin_lhs.mem_toFinset.mpr hQ₁
      have hQ₂' : Q₂ ∈ hfin_lhs.toFinset := hfin_lhs.mem_toFinset.mpr hQ₂
      simp only [hQ₁', hQ₂', ↓reduceDIte] at heq
      have hsub := hf_inj (Subtype.ext heq)
      exact congrArg Subtype.val hsub
  choose φ hφ_mem hφ_inj using hex_inj
  have hQ_pos : ∀ Q : S, 0 < (Q : Ideal (𝓞 K)).inertiaDeg ℤ := by
    intro Q
    have : (Q : Ideal (𝓞 K)).IsPrime := Q.2.1
    exact Ideal.inertiaDeg_pos Q.1 ℤ
  let g : S → (ZMod p)[X] := fun Q => φ (Q.1.inertiaDeg ℤ) (hQ_pos Q) Q
  have hg_mem : ∀ Q : S, g Q ∈ monicIrreduciblesOfDegree (ZMod p) (Q.1.inertiaDeg ℤ) :=
    fun Q => hφ_mem (Q.1.inertiaDeg ℤ) (hQ_pos Q) Q
      ((TauCeti.NumberField.mem_primesOverOfInertiaDeg_iff (K := K) (p := p)).mpr rfl)
  have hg_inj : Function.Injective g := by
    intro Q₁ Q₂ heq
    have hdeg1 := (mem_monicIrreduciblesOfDegree_iff.mp (hg_mem Q₁)).2.2
    have hdeg2 := (mem_monicIrreduciblesOfDegree_iff.mp (hg_mem Q₂)).2.2
    have hd_eq : Q₁.1.inertiaDeg ℤ = Q₂.1.inertiaDeg ℤ := by
      rw [← hdeg1, heq, hdeg2]
    have heq' : φ (Q₁.1.inertiaDeg ℤ) (hQ_pos Q₁) Q₁ =
        φ (Q₁.1.inertiaDeg ℤ) (hQ_pos Q₁) Q₂ := by
      convert heq using 1
      grind
    exact hφ_inj (Q₁.1.inertiaDeg ℤ) (hQ_pos Q₁)
      ((TauCeti.NumberField.mem_primesOverOfInertiaDeg_iff (K := K) (p := p)).mpr rfl)
      ((TauCeti.NumberField.mem_primesOverOfInertiaDeg_iff (K := K) (p := p)).mpr hd_eq.symm)
      heq'
  -- Step 2: Construct local data `(G Q, a Q)` at each prime `Q : S`.
  have hloc := fun Q : S => exists_local_generator p Q.2 (hg_mem Q)
  choose G a hG_map hGa_mem hGa_not ha_surj ha_ndvd using hloc
  -- Step 3: Glue `{a Q}` modulo `{Q^2}` using the Chinese Remainder Theorem.
  have hcop : Pairwise (fun Q₁ Q₂ : S => IsCoprime (Q₁.1 ^ 2) (Q₂.1 ^ 2)) := by
    intro Q₁ Q₂ hne
    have hmax1 : Q₁.1.IsMaximal := (isMaximal_and_natCast_mem_of_mem_primesOver p Q₁.2).1
    have hmax2 : Q₂.1.IsMaximal := (isMaximal_and_natCast_mem_of_mem_primesOver p Q₂.2).1
    have hcop1 : IsCoprime Q₁.1 Q₂.1 :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (hmax1.coprime_of_ne hmax2 (fun h => hne (Subtype.ext h)))
    exact (hcop1.pow_left).pow_right
  let crt := Ideal.quotientInfRingEquivPiQuotient (fun Q : S => Q.1 ^ 2) hcop
  obtain ⟨α₀_quot, hα₀_quot⟩ :=
    crt.surjective (fun Q : S => Ideal.Quotient.mk (Q.1 ^ 2) (a Q))
  obtain ⟨α₀, rfl⟩ := Ideal.Quotient.mk_surjective α₀_quot
  have hα₀_mod : ∀ Q : S, α₀ - a Q ∈ Q.1 ^ 2 := by
    intro Q
    have h1 := congrFun hα₀_quot Q
    rw [Ideal.quotientInfRingEquivPiQuotient_mk_apply] at h1
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, sub_self]
  -- Step 4: Perturb `α₀` by `m * p^2 * β` to obtain an integral primitive element `θ`.
  obtain ⟨θ, m, hθ_eq⟩ := exists_primitive_perturbation p α₀
  have hθ_mod : ∀ Q : S, θ.1 - a Q ∈ Q.1 ^ 2 := by
    intro Q
    have hpQ : (p : 𝓞 K) ∈ Q.1 := (isMaximal_and_natCast_mem_of_mem_primesOver p Q.2).2
    have hp2 : ((m * p ^ 2 : ℕ) : 𝓞 K) * (exists_integralPrimitiveElement K).some.1 ∈ Q.1 ^ 2 := by
      have hp2Q : (p : 𝓞 K) ^ 2 ∈ Q.1 ^ 2 := Ideal.pow_mem_pow hpQ 2
      have hcast : ((m * p ^ 2 : ℕ) : 𝓞 K) = (m : 𝓞 K) * (p : 𝓞 K) ^ 2 := by push_cast; ring
      rw [hcast, mul_assoc]
      exact (Q.1 ^ 2).mul_mem_left _ ((Q.1 ^ 2).mul_mem_right _ hp2Q)
    have hsub : θ.1 - a Q = (α₀ - a Q) +
        ((m * p ^ 2 : ℕ) : 𝓞 K) * (exists_integralPrimitiveElement K).some.1 := by
      rw [hθ_eq]; ring
    rw [hsub]
    exact (Q.1 ^ 2).add_mem (hα₀_mod Q) hp2
  -- Step 5: Transfer local properties from `a Q` to `θ.1`.
  have haeval_congr_sq : ∀ (Q : S) (H : ℤ[X]), aeval θ.1 H - aeval (a Q) H ∈ Q.1 ^ 2 := by
    intro Q H
    have h1 : Ideal.Quotient.mk (Q.1 ^ 2) θ.1 = Ideal.Quotient.mk (Q.1 ^ 2) (a Q) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hθ_mod Q
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    simp only [aeval_def, Polynomial.hom_eval₂, h1]
  have hθ_G_mem : ∀ Q : S, aeval θ.1 (G Q) ∈ Q.1 := by
    intro Q
    have hdiff := Ideal.pow_le_self (by norm_num : 2 ≠ 0) (haeval_congr_sq Q (G Q))
    have := Q.1.add_mem hdiff (hGa_mem Q)
    simpa using this
  have hθ_G_not : ∀ Q : S, aeval θ.1 (G Q) ∉ Q.1 ^ 2 := by
    intro Q hmem
    have := (Q.1 ^ 2).sub_mem hmem (haeval_congr_sq Q (G Q))
    exact hGa_not Q (by simpa using this)
  have hθ_surj1 : ∀ (Q : S) (z : 𝓞 K ⧸ Q.1),
      ∃ F : ℤ[X], Ideal.Quotient.mk Q.1 (aeval θ.1 F) = z := by
    intro Q z
    obtain ⟨F, hF⟩ := ha_surj Q z
    refine ⟨F, ?_⟩
    have hdiff := Ideal.pow_le_self (by norm_num : 2 ≠ 0) (haeval_congr_sq Q F)
    have h0 : Ideal.Quotient.mk Q.1 (aeval θ.1 F - aeval (a Q) F) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hdiff
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, hF]
  have hθ_G_other : ∀ {Q Q' : S}, Q' ≠ Q → aeval θ.1 (G Q') ∉ Q.1 := by
    intro Q Q' hne hmem
    have hdiff := Ideal.pow_le_self (by norm_num : 2 ≠ 0) (haeval_congr_sq Q (G Q'))
    have ha_mem : aeval (a Q) (G Q') ∈ Q.1 := by
      have := Q.1.sub_mem hmem hdiff
      simpa using this
    have hg'_mon := (mem_monicIrreduciblesOfDegree_iff.mp (hg_mem Q')).1
    have hg'_irr := (mem_monicIrreduciblesOfDegree_iff.mp (hg_mem Q')).2.1
    have hg_mon := (mem_monicIrreduciblesOfDegree_iff.mp (hg_mem Q)).1
    have hg_irr := (mem_monicIrreduciblesOfDegree_iff.mp (hg_mem Q)).2.1
    have hndvd : ¬ g Q ∣ (G Q').map (Int.castRingHom (ZMod p)) := by
      rw [hG_map Q']
      intro hdvd
      have hassoc : Associated (g Q) (g Q') :=
        associated_of_dvd_dvd hdvd (hg_irr.dvd_symm hg'_irr hdvd)
      have heq := Polynomial.eq_of_monic_of_associated hg_mon hg'_mon hassoc
      exact hne (hg_inj heq.symm)
    exact ha_ndvd Q (G Q') (by rw [hG_map Q']; exact hg'_mon.ne_zero) hndvd ha_mem
  -- Step 6: Show `𝓞 K = ℤ[θ] + p 𝓞 K` via `IsDedekindDomain.quotientEquivPiFactors`.
  have hI_ne_bot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    intro hbot
    have hp0 : ((p : ℤ) : 𝓞 K) = 0 := by
      have h1 : (p : 𝓞 K) ∈ Ideal.span {(p : 𝓞 K)} := Ideal.subset_span rfl
      rw [hbot, Ideal.mem_bot] at h1
      simpa using h1
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      ((algebraMap ℤ (𝓞 K)).injective_int (by simpa using hp0))
  set I : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  set fac := UniqueFactorizationMonoid.factors I
  -- Every prime factor of `I = span {p}` lies in `S`.
  have hfac_mem_S : ∀ P ∈ fac.toFinset, P ∈ S := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    have hP_irr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_factor P hP
    have hP_prime : P.IsPrime := Ideal.isPrime_of_prime hP_irr.prime
    have hP_dvd : P ∣ I := UniqueFactorizationMonoid.dvd_of_mem_factors hP
    have hI_le : I ≤ P := Ideal.dvd_iff_le.mp hP_dvd
    have hp_in_P : (p : 𝓞 K) ∈ P := hI_le (Ideal.subset_span rfl)
    have hp_int_prime : Prime (p : ℤ) :=
      Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime))
    have hp_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_int_prime.irreducible
    have hle_under : Ideal.span {(p : ℤ)} ≤ P.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem]
      simpa [Ideal.mem_comap] using hp_in_P
    have hunder_ne_top : P.under ℤ ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
    have hover : P.LiesOver (Ideal.span {(p : ℤ)}) :=
      ⟨hp_max.eq_of_le hunder_ne_top hle_under⟩
    exact ⟨hP_prime, hover⟩
  -- For each factor `P`, build a CRT polynomial `H_P` vanishing mod `P'^{e_{P'}}` for `P' ≠ P`
  -- and invertible mod `P^{e_P}`.
  have hmod_I : ∀ x : 𝓞 K, ∃ y ∈ θ.adjoin, x - y ∈ I := by
    intro x
    let toS : fac.toFinset → S := fun P => ⟨P.1, hfac_mem_S P.1 P.2⟩
    let e : fac.toFinset → ℕ := fun P => Multiset.count P.1 fac
    let H : fac.toFinset → ℤ[X] := fun P =>
      ∏ P' ∈ (Finset.univ : Finset fac.toFinset).erase P, (G (toS P')) ^ (e P')
    -- For each `P`, `H P` evaluated at `θ` is a unit modulo `P^(e P)`.
    have hH_unit : ∀ P : fac.toFinset,
        ∃ u : 𝓞 K, u * aeval θ.1 (H P) - 1 ∈ P.1 ^ (e P) := by
      intro P
      have hP_prime : P.1.IsPrime := (toS P).2.1
      have hP_max : P.1.IsMaximal := (isMaximal_and_natCast_mem_of_mem_primesOver p (toS P).2).1
      have hnot_mem : aeval θ.1 (H P) ∉ P.1 := by
        simp only [H, map_prod, map_pow]
        intro hmem
        have hmem_prod : ∃ P' ∈ (Finset.univ : Finset fac.toFinset).erase P,
            (aeval θ.1 (G (toS P'))) ^ (e P') ∈ P.1 := by
          by_contra hall
          push Not at hall
          have : ∀ P' ∈ (Finset.univ : Finset fac.toFinset).erase P,
              Ideal.Quotient.mk P.1 ((aeval θ.1 (G (toS P'))) ^ (e P')) ≠ 0 :=
            fun P' hP' h0 => hall P' hP' (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          have hprod0 : Ideal.Quotient.mk P.1
              (∏ P' ∈ (Finset.univ : Finset fac.toFinset).erase P,
                (aeval θ.1 (G (toS P'))) ^ (e P')) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          rw [map_prod] at hprod0
          obtain ⟨P', hP', h0⟩ := Finset.prod_eq_zero_iff.mp hprod0
          exact this P' hP' h0
        obtain ⟨P', hP', hpow⟩ := hmem_prod
        have hbase : aeval θ.1 (G (toS P')) ∈ P.1 := hP_prime.mem_of_pow_mem (e P') hpow
        have hne : toS P' ≠ toS P := by
          intro heq
          have hval : (toS P').1 = (toS P).1 := congrArg Subtype.val heq
          exact (Finset.mem_erase.mp hP').1 (Subtype.ext hval)
        exact hθ_G_other hne hbase
      have hcop1 : IsCoprime (Ideal.span {aeval θ.1 (H P)}) P.1 := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne
        exact hnot_mem
          (hP_max.eq_of_le hne le_sup_right ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
      have hcop_e : IsCoprime (Ideal.span {aeval θ.1 (H P)}) (P.1 ^ (e P)) :=
        hcop1.pow_right
      rw [Ideal.isCoprime_iff_exists] at hcop_e
      obtain ⟨a1, ha1, b1, hb1, hab⟩ := hcop_e
      rw [Ideal.mem_span_singleton] at ha1
      obtain ⟨u, rfl⟩ := ha1
      refine ⟨u, ?_⟩
      have hEq : u * aeval θ.1 (H P) - 1 = -b1 := by linear_combination hab
      rw [hEq]
      exact (P.1 ^ (e P)).neg_mem hb1
    -- For each `P`, find `F P : ℤ[X]` such that `F P (θ) * H P (θ) ≡ x (mod P^(e P))`.
    have hF_exists : ∀ P : fac.toFinset,
        ∃ F : ℤ[X], x - aeval θ.1 (F * H P) ∈ P.1 ^ (e P) := by
      intro P
      obtain ⟨u, hu⟩ := hH_unit P
      have : P.1.IsPrime := (toS P).2.1
      have hP0 : P.1 ≠ ⊥ := by
        have hP_irr := UniqueFactorizationMonoid.irreducible_of_factor P.1
          (Multiset.mem_toFinset.mp P.2)
        exact hP_irr.ne_zero
      obtain ⟨F, hF⟩ := exists_aeval_sub_mem_pow hP0 (hθ_surj1 (toS P))
        (hθ_G_mem (toS P)) (hθ_G_not (toS P)) (e P) (x * u)
      refine ⟨F, ?_⟩
      have hEq :
          x - aeval θ.1 (F * H P) =
            (x * u - aeval θ.1 F) * aeval θ.1 (H P) - x * (u * aeval θ.1 (H P) - 1) := by
        simp only [map_mul]
        ring
      rw [hEq]
      exact (P.1 ^ (e P)).sub_mem
        ((P.1 ^ (e P)).mul_mem_right _ hF)
        ((P.1 ^ (e P)).mul_mem_left _ hu)
    choose F hF using hF_exists
    set Ftot : ℤ[X] := ∑ P : fac.toFinset, F P * H P
    refine ⟨aeval θ.1 Ftot, θ.aeval_mem_adjoin Ftot, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    apply (IsDedekindDomain.quotientEquivPiFactors hI_ne_bot).injective
    funext P
    rw [IsDedekindDomain.quotientEquivPiFactors_mk, IsDedekindDomain.quotientEquivPiFactors_mk]
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have hother : ∀ P' : fac.toFinset, P' ≠ P →
        aeval θ.1 (F P' * H P') ∈ P.1 ^ (e P) := by
      intro P' hne
      rw [map_mul]
      refine (P.1 ^ (e P)).mul_mem_left _ ?_
      simp only [H, map_prod, map_pow]
      have hmem_erase : P ∈ (Finset.univ : Finset fac.toFinset).erase P' :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ P⟩
      have hdvd : (aeval θ.1 (G (toS P))) ^ (e P) ∣
          ∏ Q' ∈ (Finset.univ : Finset fac.toFinset).erase P',
            (aeval θ.1 (G (toS Q'))) ^ (e Q') :=
        Finset.dvd_prod_of_mem _ hmem_erase
      obtain ⟨c, hc⟩ := hdvd
      rw [hc]
      exact (P.1 ^ (e P)).mul_mem_right c (Ideal.pow_mem_pow (hθ_G_mem (toS P)) (e P))
    have hsum_split :
        x - aeval θ.1 Ftot =
          (x - aeval θ.1 (F P * H P)) -
            ∑ P' ∈ (Finset.univ : Finset fac.toFinset).erase P, aeval θ.1 (F P' * H P') := by
      have h1 : aeval θ.1 Ftot =
          aeval θ.1 (F P * H P) +
            ∑ P' ∈ (Finset.univ : Finset fac.toFinset).erase P, aeval θ.1 (F P' * H P') := by
        simp only [Ftot, map_sum]
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ P)).symm
      rw [h1]
      ring
    rw [hsum_split]
    refine (P.1 ^ (e P)).sub_mem (hF P) ?_
    exact (P.1 ^ (e P)).sum_mem fun P' hP' => hother P' (Finset.mem_erase.mp hP').1
  -- Step 7: Conclude `¬ p ∣ θ.index`, contradicting `IsCommonIndexDivisor p K`.
  intro hcid
  exact not_dvd_index_of_forall_exists_adjoin_add_mul p θ hmod_I (hcid.dvd_index θ)

/-- **Hensel's criterion (1894).** A prime `p` is a common index divisor of a number field `K`
if and only if there exists a positive integer `d` such that `𝓞 K` has strictly more primes above
`p` of residue degree `d` than there are monic irreducible polynomials of degree `d` over
`ZMod p`. -/
theorem isCommonIndexDivisor_iff_exists_ncard_lt (p : ℕ) [Fact p.Prime] :
    IsCommonIndexDivisor p K ↔
      ∃ d : ℕ, 0 < d ∧
        (monicIrreduciblesOfDegree (ZMod p) d).ncard <
          (primesOverOfInertiaDeg K p d).ncard := by
  constructor
  · intro hcid
    by_contra hall
    push Not at hall
    exact not_isCommonIndexDivisor_of_forall_ncard_le p hall hcid
  · rintro ⟨d, _, hlt⟩
    exact isCommonIndexDivisor_of_ncard_lt_ncard p hlt

/-- **Hensel's criterion for the field index.** A prime `p` divides
`PaperLib.NumberField.fieldIndex K` if and only if there exists a positive integer `d` such that
`𝓞 K` has strictly more primes above `p` of residue degree `d` than there are monic irreducible
polynomials of degree `d` over `ZMod p`. -/
theorem dvd_fieldIndex_iff_exists_ncard_lt (p : ℕ) [Fact p.Prime] :
    p ∣ PaperLib.NumberField.fieldIndex K ↔
      ∃ d : ℕ, 0 < d ∧
        (monicIrreduciblesOfDegree (ZMod p) d).ncard <
          (primesOverOfInertiaDeg K p d).ncard := by
  rw [dvd_fieldIndex_iff_isCommonIndexDivisor, isCommonIndexDivisor_iff_exists_ncard_lt]

end NumberField
