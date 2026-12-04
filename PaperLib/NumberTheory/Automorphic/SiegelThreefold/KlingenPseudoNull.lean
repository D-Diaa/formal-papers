/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenBrumerBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGreenbergBase
public import PaperLib.NumberTheory.Iwasawa.PoitouTate
public import PaperLib.NumberTheory.Iwasawa.StickelbergerSoule.SouleIndexComparison
public import TauCeti.RingTheory.Polynomial.Distinguished
public import TauCeti.RingTheory.PowerSeries.Evaluation

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Pseudo-Null-Free Iwasawa Structure Theorems and Exact Coinvariant Length Formulas

Establishes the pseudo-null-free structure theorems over $\Lambda = \mathbb{Z}_\ell\llbracket T
\rrbracket$ and $\Lambda_{\mathcal{O}} = \mathcal{O}\llbracket T \rrbracket$ (for an unramified
finite discrete valuation ring extension $\mathcal{O}$ of $\mathbb{Z}_\ell$), proved strictly from
standard Lean axioms:

1. **Distinguished Even-Twist Evaluation Polynomial $f_{u,m}(T) = T - (u^{2m+2} - 1)$**:
   defines `pseudoNullEvenTwistPoint`, `pseudoNullEvenTwistPoly`, and
   `pseudoNullEvenTwistSeries` for any principal unit $u \in 1 + \mathfrak{m}_{\mathcal{O}}$ and
   weight parameter $m \in \mathbb{N}$, proves $u^{2m+2} - 1 \in \mathfrak{m}_{\mathcal{O}}$,
   distinguishedness (`Polynomial.IsDistinguishedAt`), primality of $T - (u^{2m+2} - 1)$ in
   $\mathcal{O}\llbracket T \rrbracket$, and exact coprimality characterization
   $\neg(f_{u,m} \mid g) \iff \mathrm{ev}_f(g) \neq 0$.
2. **Unramified DVR Extensions and Fitting–Length–Valuation Calculus**:
   defines `pseudoNullIsUnramifiedDvrExt ℓ 𝒪`, proves equivalence with
   $\iota_{\mathcal{O}}(\ell) \mathcal{O} = \mathfrak{m}_{\mathcal{O}}$ and
   $v_\varpi(\iota_{\mathcal{O}}(\ell)) = 1$, proves exact valuation preservation
   $v_\varpi(\iota_{\mathcal{O}}(a)) = v_\ell(a)$ for all $a \in \mathbb{Z}_\ell$, and establishes
   exact DVR length equality $\mathrm{length}_{\mathcal{O}}(Q) = v_\varpi(a) < \infty$ whenever
   $\mathrm{Fitt}_0^{\mathcal{O}}(Q) = (a)$ with $a \neq 0$, together with base-change transfer
   to $\mathcal{O} \otimes_{\mathbb{Z}_\ell} Q$.
3. **Pseudo-Null-Free Fitting–Characteristic Comparison and Exact Coinvariant Length**:
   proves the Cornut–Vatsal factorization
   $\mathrm{Fitt}_0^\Lambda(X_\infty) = \mathrm{Fitt}_0^\Lambda(X_{\infty,\mathrm{fin}}) \cdot
   \mathrm{char}_\Lambda(X_\infty)$, vanishing of $f(T)$-torsion $X_\infty[f(T)] = 0$ for
   pseudo-null-free $X_\infty$ with $\mathrm{ev}_f(\mathrm{char}_\Lambda(X_\infty)) \neq 0$, exact
   coinvariant Fitting specialization $\mathrm{Fitt}_0^{\mathcal{O}}(X_\infty / f(T) X_\infty) =
   (\mathrm{ev}_f(\mathrm{char}(X_\infty)))$, and the exact finite-length identities
   $$\mathrm{length}_{\mathcal{O}}\bigl(\mathcal{O} \otimes_{\mathbb{Z}_\ell}
     (X_\infty / f(T) X_\infty)\bigr) = v_\varpi\bigl(\mathrm{ev}_f(\mathrm{char}(X_\infty))\bigr)
     = v_\ell\bigl(\mathrm{ev}_f(\mathrm{char}(X_\infty))\bigr) < \infty$$
   both via base change from $\mathbb{Z}_\ell\llbracket T \rrbracket$ and directly over
   $\mathcal{O}\llbracket T \rrbracket$ (including `PowerSeries.aeval` specialization).
4. **Sharpness of Pseudo-Null-Freeness**:
   proves that adjoining the finite pseudo-null block $\Lambda / (\ell, T)$ strictly inflates the
   coinvariant length by $+1$ above $v_\ell(\mathrm{ev}_f(\mathrm{char}))$ and breaks
   $\mathrm{Fitt}_0 = \mathrm{char}$.

## References

* R. Greenberg, *Iwasawa theory for $p$-adic representations*, Adv. Stud. Pure Math. **17**,
  Academic Press, 1989, pp. 97–137.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  **323**, Springer, 2008, Chapter V, §§1–5.
* C. Cornut and V. Vatsal, *Nontriviality of Rankin–Selberg $L$-functions and CM points*,
  L-functions and Galois representations, LMS Lecture Note Ser. **320**, 2007, pp. 121–186.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapter 13.
-/

public section

noncomputable section

open IsDiscreteValuationRing IsLocalRing PowerSeries Submodule
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.StickelbergerSoule
open scoped Pointwise PowerSeries TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Distinguished Even-Twist Evaluation Polynomial $f_{u,m}(T) = T - (u^{2m+2} - 1)$ -/

section EvenTwistPolynomial

/-- Cyclotomic even-twist evaluation point $\alpha_{u,m} = u^{2m+2} - 1 \in O$ attached to a unit
$u \in O^\times$ and Siegel weight parameter $m \in \mathbb{N}$. -/
@[expose]
def pseudoNullEvenTwistPoint {O : Type*} [CommRing O] (u : Oˣ) (m : ℕ) : O :=
  (u : O) ^ (2 * m + 2) - 1

/-- Linear evaluation polynomial $f_{u,m}(T) = T - (u^{2m+2} - 1) \in O[T]$. -/
@[expose]
def pseudoNullEvenTwistPoly {O : Type*} [CommRing O] (u : Oˣ) (m : ℕ) : Polynomial O :=
  Polynomial.X - Polynomial.C (pseudoNullEvenTwistPoint u m)

/-- Linear evaluation power series $f_{u,m}(T) = T - C(u^{2m+2} - 1) \in O\llbracket T \rrbracket$.
-/
@[expose]
def pseudoNullEvenTwistSeries {O : Type*} [CommRing O] (u : Oˣ) (m : ℕ) : O⟦X⟧ :=
  PowerSeries.X - PowerSeries.C (pseudoNullEvenTwistPoint u m)

/-- Coercion compatibility
`(pseudoNullEvenTwistPoly u m : O⟦X⟧) = pseudoNullEvenTwistSeries u m`. -/
@[simp]
theorem pseudoNull_evenTwistPoly_coe {O : Type*} [CommRing O] (u : Oˣ) (m : ℕ) :
    ((pseudoNullEvenTwistPoly u m : Polynomial O) : O⟦X⟧) =
      pseudoNullEvenTwistSeries u m := by
  simp only [pseudoNullEvenTwistPoly, pseudoNullEvenTwistSeries, Polynomial.coe_sub,
    Polynomial.coe_X, Polynomial.coe_C]

/-- Evaluation at the trivial unit $u = 1$ gives `pseudoNullEvenTwistPoint 1 m = 0`. -/
@[simp]
theorem pseudoNull_evenTwistPoint_one {O : Type*} [CommRing O] (m : ℕ) :
    pseudoNullEvenTwistPoint (1 : Oˣ) m = 0 := by
  dsimp only [pseudoNullEvenTwistPoint]
  rw [Units.val_one, one_pow, sub_self]

/-- At the trivial unit $u = 1$, `pseudoNullEvenTwistSeries 1 m = PowerSeries.X`. -/
@[simp]
theorem pseudoNull_evenTwistSeries_one {O : Type*} [CommRing O] (m : ℕ) :
    pseudoNullEvenTwistSeries (1 : Oˣ) m = PowerSeries.X := by
  dsimp only [pseudoNullEvenTwistSeries]
  rw [pseudoNull_evenTwistPoint_one, map_zero, sub_zero]

/-- **Twisted Difference Factorization**:
$C(u^{-(2m+2)}) \cdot (T - (u^{2m+2} - 1)) = C(u^{-(2m+2)})(1 + T) - 1$ in
$O\llbracket T \rrbracket$. -/
theorem pseudoNull_inv_pow_mul_evenTwistSeries {O : Type*} [CommRing O] (u : Oˣ) (m : ℕ) :
    PowerSeries.C (((u⁻¹ : Oˣ) : O) ^ (2 * m + 2)) * pseudoNullEvenTwistSeries u m =
      PowerSeries.C (((u⁻¹ : Oˣ) : O) ^ (2 * m + 2)) * (1 + PowerSeries.X) - 1 := by
  dsimp only [pseudoNullEvenTwistSeries, pseudoNullEvenTwistPoint]
  rw [mul_sub, mul_add, mul_one, ← map_mul, mul_sub, mul_one, ← mul_pow, Units.inv_mul,
    one_pow, map_sub, map_one]
  ring

/-- For every principal unit $u \in 1 + \mathfrak{m}_O$, the even-twist evaluation point
$u^{2m+2} - 1$ lies in the maximal ideal $\mathfrak{m}_O$. -/
theorem pseudoNull_evenTwistPoint_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    {u : Oˣ} (hu : (u : O) - 1 ∈ maximalIdeal O) (m : ℕ) :
    pseudoNullEvenTwistPoint u m ∈ maximalIdeal O := by
  have hfac : pseudoNullEvenTwistPoint u m =
      (∑ i ∈ Finset.range (2 * m + 2), (u : O) ^ i) * ((u : O) - 1) := by
    dsimp only [pseudoNullEvenTwistPoint]
    exact (geom_sum_mul (u : O) (2 * m + 2)).symm
  rw [hfac]
  exact Ideal.mul_mem_left _ _ hu

/-- **Distinguishedness and Regularity of $f_{u,m}(T) = T - (u^{2m+2} - 1)$**:
for every local ring $O$ and principal unit $u \in 1 + \mathfrak{m}_O$, $f_{u,m}$ is monic of
degree $1$, distinguished at $\mathfrak{m}_O$, nonzero in $O\llbracket T \rrbracket$, and lies
in $\mathfrak{m}_{O\llbracket T \rrbracket}$. -/
theorem pseudoNull_evenTwistPoly_distinguished {O : Type*} [CommRing O] [IsLocalRing O]
    {u : Oˣ} (hu : (u : O) - 1 ∈ maximalIdeal O) (m : ℕ) :
    (pseudoNullEvenTwistPoly u m).Monic ∧
      (pseudoNullEvenTwistPoly u m).natDegree = 1 ∧
      (pseudoNullEvenTwistPoly u m).IsDistinguishedAt (maximalIdeal O) ∧
      pseudoNullEvenTwistSeries u m ≠ 0 ∧
      pseudoNullEvenTwistSeries u m ∈ maximalIdeal O⟦X⟧ := by
  have hmem : pseudoNullEvenTwistPoint u m ∈ maximalIdeal O :=
    pseudoNull_evenTwistPoint_mem_maximalIdeal hu m
  have hmonic : (pseudoNullEvenTwistPoly u m).Monic := Polynomial.monic_X_sub_C _
  have hdeg : (pseudoNullEvenTwistPoly u m).natDegree = 1 := Polynomial.natDegree_X_sub_C _
  have hdist : (pseudoNullEvenTwistPoly u m).IsDistinguishedAt (maximalIdeal O) := by
    refine ⟨⟨fun {k} hk ↦ ?_⟩, hmonic⟩
    rw [hdeg] at hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp only [pseudoNullEvenTwistPoly, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub]
    exact (maximalIdeal O).neg_mem hmem
  have hne : pseudoNullEvenTwistSeries u m ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff (R := O) 1) h0
    dsimp only [pseudoNullEvenTwistSeries] at hc
    rw [map_sub, coeff_one_X, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
      sub_zero, map_zero] at hc
    exact one_ne_zero hc
  have hmax : pseudoNullEvenTwistSeries u m ∈ maximalIdeal O⟦X⟧ := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap]
    simp only [pseudoNullEvenTwistSeries, map_sub, constantCoeff_X, constantCoeff_C, zero_sub]
    exact (maximalIdeal O).neg_mem hmem
  exact ⟨hmonic, hdeg, hdist, hne, hmax⟩

/-- Over $\mathbb{Z}_\ell$, if $u \in 1 + \ell\mathbb{Z}_\ell$, then
$\|u^{2m+2} - 1\|_\ell < 1$ and $\ell \mid (u^{2m+2} - 1)$. -/
theorem pseudoNull_padicEvenTwistPoint_norm_lt_one {ℓ : ℕ} [Fact ℓ.Prime] {u : ℤ_[ℓ]ˣ}
    (hu : ‖(((u : ℤ_[ℓ]) - 1 : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1) (m : ℕ) :
    ‖((pseudoNullEvenTwistPoint u m : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1 ∧
      (ℓ : ℤ_[ℓ]) ∣ pseudoNullEvenTwistPoint u m := by
  have hu_dvd : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1 := by
    have hnorm : ‖((u : ℤ_[ℓ]) - 1 : ℤ_[ℓ])‖ < 1 := by
      rwa [PadicInt.norm_def]
    exact (PadicInt.norm_lt_one_iff_dvd ((u : ℤ_[ℓ]) - 1)).mp hnorm
  have hu_mem : (u : ℤ_[ℓ]) - 1 ∈ maximalIdeal ℤ_[ℓ] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact hu_dvd
  have hmem : pseudoNullEvenTwistPoint u m ∈ maximalIdeal ℤ_[ℓ] :=
    pseudoNull_evenTwistPoint_mem_maximalIdeal hu_mem m
  have hdvd : (ℓ : ℤ_[ℓ]) ∣ pseudoNullEvenTwistPoint u m := by
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  have hnorm' : ‖(pseudoNullEvenTwistPoint u m : ℤ_[ℓ])‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd _).mpr hdvd
  exact ⟨by rwa [← PadicInt.norm_def], hdvd⟩

/-- For every prime $\ell$, $1 + \ell$ is a unit in $\mathbb{Z}_\ell$. -/
theorem pseudoNull_isUnit_one_add_prime (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    IsUnit (1 + (ℓ : ℤ_[ℓ])) := by
  rw [PadicInt.isUnit_iff]
  have hlt : ‖(ℓ : ℤ_[ℓ])‖ < ‖(1 : ℤ_[ℓ])‖ := by
    rw [norm_one, PadicInt.norm_lt_one_iff_dvd]
  rw [add_comm, PadicInt.norm_add_eq_max_of_ne (ne_of_lt hlt), max_eq_right hlt.le, norm_one]

/-- Canonical principal unit $1 + \ell \in \mathbb{Z}_\ell^\times$. -/
@[expose]
def pseudoNullCanonicalPadicUnit (ℓ : ℕ) [Fact ℓ.Prime] : ℤ_[ℓ]ˣ :=
  (pseudoNull_isUnit_one_add_prime ℓ).unit

/-- Closed formula for the canonical even-twist point $(1 + \ell)^{2m+2} - 1 \in \mathbb{Z}_\ell$,
its open-unit-disk membership, and its nonvanishing. -/
theorem pseudoNull_canonicalEvenTwistPoint_spec (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (m : ℕ) :
    pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit ℓ) m =
        (1 + (ℓ : ℤ_[ℓ])) ^ (2 * m + 2) - 1 ∧
      ‖((pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit ℓ) m : ℤ_[ℓ]) :
          ℚ_[ℓ])‖ < 1 ∧
      (ℓ : ℤ_[ℓ]) ∣ pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit ℓ) m ∧
      pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit ℓ) m ≠ 0 := by
  have hval : (pseudoNullCanonicalPadicUnit ℓ : ℤ_[ℓ]) = 1 + (ℓ : ℤ_[ℓ]) :=
    IsUnit.unit_spec (pseudoNull_isUnit_one_add_prime ℓ)
  have hform : pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit ℓ) m =
      (1 + (ℓ : ℤ_[ℓ])) ^ (2 * m + 2) - 1 := by
    dsimp only [pseudoNullEvenTwistPoint]
    rw [hval]
  have hu :
      ‖(((pseudoNullCanonicalPadicUnit ℓ : ℤ_[ℓ]) - 1 : ℤ_[ℓ]) :
          ℚ_[ℓ])‖ < 1 := by
    have hsub : (pseudoNullCanonicalPadicUnit ℓ : ℤ_[ℓ]) - 1 = (ℓ : ℤ_[ℓ]) := by
      rw [hval]; ring
    have hnorm : ‖((pseudoNullCanonicalPadicUnit ℓ : ℤ_[ℓ]) - 1 : ℤ_[ℓ])‖ < 1 := by
      rw [hsub, PadicInt.norm_lt_one_iff_dvd]
    rwa [← PadicInt.norm_def]
  obtain ⟨hnorm, hdvd⟩ := pseudoNull_padicEvenTwistPoint_norm_lt_one hu m
  have hne : pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit ℓ) m ≠ 0 := by
    rw [hform]
    have hpos : 1 < (1 + ℓ) ^ (2 * m + 2) := by
      have h1 : 2 ≤ 1 + ℓ := by have := hℓ.out.two_le; omega
      calc
        1 < 2 := by norm_num
        _ ≤ 1 + ℓ := h1
        _ = (1 + ℓ) ^ 1 := (pow_one _).symm
        _ ≤ (1 + ℓ) ^ (2 * m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    refine sub_ne_zero.mpr fun heq ↦ ?_
    have hcast : (((1 + ℓ) ^ (2 * m + 2) : ℕ) : ℤ_[ℓ]) = (1 : ℕ) := by
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using heq
    have hnat : (1 + ℓ) ^ (2 * m + 2) = 1 := Nat.cast_injective hcast
    omega
  exact ⟨hform, hnorm, hdvd, hne⟩

/-- **Primality and Coprimality Criterion for Linear Factors $X - C(\alpha)$**:
given an $O$-algebra evaluation $\mathrm{ev} : O\llbracket X \rrbracket \to_O O$ over an integral
domain $O$ with $\mathrm{ev}(X - C(\alpha)) = 0$ and $f - C(\mathrm{ev}\ f) \in (X - C(\alpha))$:
1. $\ker(\mathrm{ev}) = (X - C(\alpha))$;
2. $X - C(\alpha)$ is prime in $O\llbracket X \rrbracket$;
3. for every $g \in O\llbracket X \rrbracket$,
   $\neg((X - C(\alpha)) \mid g) \iff \mathrm{ev}(g) \neq 0 \iff
   (g) \not\le (X - C(\alpha))$. -/
theorem pseudoNull_coprime_linearFactor_iff_eval_ne_zero {O : Type*} [CommRing O] [IsDomain O]
    {α : O} {ev : O⟦X⟧ →ₐ[O] O}
    (hdiv : ∀ f : O⟦X⟧,
      f - PowerSeries.C (ev f) ∈ Ideal.span {PowerSeries.X - PowerSeries.C α})
    (hzero : ev (PowerSeries.X - PowerSeries.C α) = 0) :
    RingHom.ker ev.toRingHom = Ideal.span {PowerSeries.X - PowerSeries.C α} ∧
      Prime (PowerSeries.X - PowerSeries.C α) ∧
      ∀ g : O⟦X⟧,
        (¬ (PowerSeries.X - PowerSeries.C α ∣ g) ↔ ev g ≠ 0) ∧
        (ev g ≠ 0 ↔ ¬ (Ideal.span {g} ≤ Ideal.span {PowerSeries.X - PowerSeries.C α})) := by
  have hker : RingHom.ker ev.toRingHom = Ideal.span {PowerSeries.X - PowerSeries.C α} := by
    ext f
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · intro hf
      have h1 := hdiv f
      rwa [hf, map_zero, sub_zero] at h1
    · intro hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [map_mul, hzero, zero_mul]
  have hne : (PowerSeries.X - PowerSeries.C α : O⟦X⟧) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff (R := O) 1) h0
    rw [map_sub, coeff_one_X, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
      sub_zero, map_zero] at hc
    exact one_ne_zero hc
  have hprime_ideal : (Ideal.span {PowerSeries.X - PowerSeries.C α}).IsPrime :=
    hker ▸ RingHom.ker_isPrime ev.toRingHom
  have hprime : Prime (PowerSeries.X - PowerSeries.C α) :=
    (Ideal.span_singleton_prime hne).mp hprime_ideal
  refine ⟨hker, hprime, fun g ↦ ?_⟩
  have hdvd_iff : (PowerSeries.X - PowerSeries.C α ∣ g) ↔ ev g = 0 := by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  have hle_iff :
      (Ideal.span {g} ≤ Ideal.span {PowerSeries.X - PowerSeries.C α}) ↔ ev g = 0 := by
    rw [Ideal.span_singleton_le_span_singleton, hdvd_iff]
  exact ⟨hdvd_iff.not, hle_iff.not.symm⟩

end EvenTwistPolynomial

/-! ### 2. Unramified DVR Extensions and Valuation–Length–Fitting Calculus -/

section UnramifiedDvrCalculus

/-- A discrete valuation ring $\mathcal{O}$ over $\mathbb{Z}_\ell$ is *unramified* over
$\mathbb{Z}_\ell$ when $\iota_{\mathcal{O}}(\ell)$ is a uniformizer (irreducible element) of
$\mathcal{O}$. -/
@[expose]
def pseudoNullIsUnramifiedDvrExt (ℓ : ℕ) [Fact ℓ.Prime] (𝒪 : Type*) [CommRing 𝒪]
    [Algebra ℤ_[ℓ] 𝒪] : Prop :=
  Irreducible (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]))

/-- **Equivalent Characterizations of Unramified $\mathbb{Z}_\ell$-DVR Extensions**:
for a discrete valuation ring $\mathcal{O}$ over $\mathbb{Z}_\ell$, irreducibility of
$\iota_{\mathcal{O}}(\ell)$, equality
$\iota_{\mathcal{O}}(\mathfrak{m}_{\mathbb{Z}_\ell}) \mathcal{O} = \mathfrak{m}_{\mathcal{O}}$,
and $v_{\varpi}(\iota_{\mathcal{O}}(\ell)) = 1$ are pairwise equivalent. -/
theorem pseudoNull_isUnramifiedDvrExt_iff {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪] :
    (pseudoNullIsUnramifiedDvrExt ℓ 𝒪 ↔
        Ideal.map (algebraMap ℤ_[ℓ] 𝒪) (maximalIdeal ℤ_[ℓ]) = maximalIdeal 𝒪) ∧
      (pseudoNullIsUnramifiedDvrExt ℓ 𝒪 ↔
        IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])) = 1) := by
  have hmap : Ideal.map (algebraMap ℤ_[ℓ] 𝒪) (maximalIdeal ℤ_[ℓ]) =
      Ideal.span {algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])} := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton]
  constructor
  · rw [pseudoNullIsUnramifiedDvrExt, hmap, IsDiscreteValuationRing.irreducible_iff_uniformizer,
      eq_comm]
  · rw [pseudoNullIsUnramifiedDvrExt]
    constructor
    · intro hirr
      exact IsDiscreteValuationRing.addVal_uniformizer hirr
    · intro hval1
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
      have hne : algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ≠ 0 := by
        intro h0
        rw [h0, AddValuation.map_zero] at hval1
        exact ENat.top_ne_one hval1
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hϖ
      rw [hu, IsDiscreteValuationRing.addVal_def' u hϖ k] at hval1
      have hk1 : k = 1 := Nat.cast_injective hval1
      rw [hu, hk1, pow_one]
      refine ⟨fun hunit ↦ hϖ.not_isUnit (IsUnit.mul_iff.mp hunit).2, fun a b hab ↦ ?_⟩
      have hϖ_eq : ϖ = (((u⁻¹ : 𝒪ˣ) : 𝒪) * a) * b := by
        rw [mul_assoc, ← hab, ← mul_assoc, Units.inv_mul, one_mul]
      exact (hϖ.isUnit_or_isUnit hϖ_eq).imp (fun ha ↦ (IsUnit.mul_iff.mp ha).2) id

/-- **Exact Valuation Preservation and Injectivity for Unramified DVR Extensions**:
if $\mathcal{O}$ is an unramified DVR extension of $\mathbb{Z}_\ell$, then
$\iota_{\mathcal{O}} : \mathbb{Z}_\ell \hookrightarrow \mathcal{O}$ is injective and preserves
normalized discrete valuations:
$$v_{\varpi}(\iota_{\mathcal{O}}(a)) = v_\ell(a) \quad \forall a \in \mathbb{Z}_\ell.$$ -/
theorem pseudoNull_unramified_addVal_algebraMap {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪) :
    Function.Injective (algebraMap ℤ_[ℓ] 𝒪) ∧
      ∀ a : ℤ_[ℓ],
        IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 a) =
          IsDiscreteValuationRing.addVal ℤ_[ℓ] a := by
  have haddVal : ∀ a : ℤ_[ℓ],
      IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 a) =
        IsDiscreteValuationRing.addVal ℤ_[ℓ] a := by
    intro a
    by_cases ha : a = 0
    · subst ha
      rw [map_zero, AddValuation.map_zero, AddValuation.map_zero]
    · obtain ⟨k, u, rfl⟩ :=
        IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha PadicInt.irreducible_p
      have hu : IsUnit (algebraMap ℤ_[ℓ] 𝒪 (u : ℤ_[ℓ])) :=
        u.isUnit.map (algebraMap ℤ_[ℓ] 𝒪)
      rw [map_mul, map_pow, ← hu.unit_spec,
        IsDiscreteValuationRing.addVal_def' hu.unit hunr k,
        IsDiscreteValuationRing.addVal_def' u PadicInt.irreducible_p k]
  refine ⟨?_, haddVal⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have h1 := haddVal a
  rw [ha, AddValuation.map_zero] at h1
  exact (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr ha0) h1.symm

/-- Over any discrete valuation ring $\mathcal{O}$ and nonzero $a \in \mathcal{O}$,
$\mathrm{length}_{\mathcal{O}}(\mathcal{O} / (a)) = v_\varpi(a) < \infty$. -/
theorem pseudoNull_dvr_length_quot_span_eq_addVal {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {a : 𝒪} (ha : a ≠ 0) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) = IsDiscreteValuationRing.addVal 𝒪 a ∧
      Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) < ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hI : Ideal.span {(u : 𝒪) * ϖ ^ k} = maximalIdeal 𝒪 ^ k := by
    rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
      ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
  have hlen : Module.length 𝒪 (𝒪 ⧸ Ideal.span {(u : 𝒪) * ϖ ^ k}) = k := by
    rw [(Submodule.quotEquivOfEq _ _ hI).length_eq,
      dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 k, dvr_length_quot_maximalIdeal 𝒪, mul_one]
  rw [hlen, IsDiscreteValuationRing.addVal_def' u hϖ k]
  exact ⟨rfl, ENat.natCast_lt_top k⟩

/-- **Exact DVR Length from Zeroth Fitting Ideal**:
over any discrete valuation ring $\mathcal{O}$, if $Q$ is finitely generated and
$\mathrm{Fitt}_0^{\mathcal{O}}(Q) = (a)$ with $a \neq 0$, then
$$\mathrm{length}_{\mathcal{O}}(Q) = v_\varpi(a) < \infty.$$ -/
theorem pseudoNull_dvr_length_eq_addVal_of_fittingIdeal_eq_span {𝒪 Q : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [AddCommGroup Q] [Module 𝒪 Q]
    [Module.Finite 𝒪 Q] {a : 𝒪} (ha : a ≠ 0)
    (hfit : TauCeti.fittingIdeal 𝒪 Q 0 = Ideal.span {a}) :
    Module.length 𝒪 Q < ⊤ ∧
      Module.length 𝒪 Q = IsDiscreteValuationRing.addVal 𝒪 a := by
  have hI : Ideal.span {a} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  have hlt : Module.length 𝒪 Q < ⊤ :=
    (brumerSinnott_dvr_length_le_quot_of_le_fittingIdeal hfit.ge).2 hI
  have hpow : maximalIdeal 𝒪 ^ ENat.toNat (Module.length 𝒪 Q) = Ideal.span {a} :=
    (brumerSinnott_dvr_fittingIdeal_zero_eq_maximalIdeal_pow hlt).symm.trans hfit
  have hlenQ : Module.length 𝒪 Q = Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) := by
    rw [← (Submodule.quotEquivOfEq _ _ hpow).length_eq,
      dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (ENat.toNat (Module.length 𝒪 Q)),
      dvr_length_quot_maximalIdeal 𝒪, mul_one, ENat.natCast_toNat hlt.ne]
  exact ⟨hlt, hlenQ.trans (pseudoNull_dvr_length_quot_span_eq_addVal ha).1⟩

/-- **Unramified DVR Base-Change Fitting & Length Transfer**:
for an unramified DVR extension $\mathcal{O}$ of $\mathbb{Z}_\ell$ and a finitely generated
$\mathbb{Z}_\ell$-module $Q$ with $\mathrm{Fitt}_0^{\mathbb{Z}_\ell}(Q) = (a)$ ($a \neq 0$):
$$\mathrm{Fitt}_0^{\mathcal{O}}(\mathcal{O} \otimes_{\mathbb{Z}_\ell} Q) =
  (\iota_{\mathcal{O}}(a)), \qquad
  \mathrm{length}_{\mathcal{O}}(\mathcal{O} \otimes_{\mathbb{Z}_\ell} Q) =
  v_\varpi(\iota_{\mathcal{O}}(a)) = v_\ell(a) = \mathrm{length}_{\mathbb{Z}_\ell}(Q) < \infty.$$
-/
theorem pseudoNull_dvr_baseChange_length_eq {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 Q : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    [AddCommGroup Q] [Module ℤ_[ℓ] Q] [Module.Finite ℤ_[ℓ] Q]
    {a : ℤ_[ℓ]} (ha : a ≠ 0) (hfit : TauCeti.fittingIdeal ℤ_[ℓ] Q 0 = Ideal.span {a}) :
    TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) 0 =
        Ideal.span {algebraMap ℤ_[ℓ] 𝒪 a} ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) < ⊤ ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) =
        IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 a) ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) = IsDiscreteValuationRing.addVal ℤ_[ℓ] a ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) = Module.length ℤ_[ℓ] Q := by
  obtain ⟨hinj, hval⟩ := pseudoNull_unramified_addVal_algebraMap hunr
  have haO : algebraMap ℤ_[ℓ] 𝒪 a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
  have hfitO :
      TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) 0 =
        Ideal.span {algebraMap ℤ_[ℓ] 𝒪 a} := by
    rw [TauCeti.fittingIdeal_baseChange Q 𝒪 0, hfit, Ideal.map_span, Set.image_singleton]
  obtain ⟨hltO, hlenO⟩ := pseudoNull_dvr_length_eq_addVal_of_fittingIdeal_eq_span haO hfitO
  obtain ⟨_, hlenZ⟩ := pseudoNull_dvr_length_eq_addVal_of_fittingIdeal_eq_span ha hfit
  exact ⟨hfitO, hltO, hlenO, hlenO.trans (hval a), (hlenO.trans (hval a)).trans hlenZ.symm⟩

end UnramifiedDvrCalculus

/-! ### 3. Pseudo-Null-Free Structure Theorems and Exact Coinvariant Length -/

section PseudoNullFreeStructure

/-- **Fitting–Characteristic Comparison and Cornut–Vatsal Factorization over $O\llbracket X
\rrbracket$**:
for every discrete valuation ring $O$ and finitely generated torsion $O\llbracket X
\rrbracket$-module $M$:
1. $\mathrm{Fitt}_0^\Lambda(M) = \mathrm{Fitt}_0^\Lambda(M_{\mathrm{fin}}) \cdot
   \mathrm{char}_\Lambda(M) \le \mathrm{char}_\Lambda(M)$;
2. $\mathrm{Fitt}_0^\Lambda(M) = \mathrm{char}_\Lambda(M) \iff \mathrm{IsPseudoNullFree}\
   \Lambda\ M$;
3. when $M$ is pseudo-null-free, $\mathrm{char}_\Lambda(M) = \mathrm{Fitt}_0^\Lambda(M)$ is a
   nonzero principal ideal $(g)$. -/
theorem pseudoNull_fitting_eq_char_and_factorization {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.fittingIdeal O⟦X⟧ M 0 =
        TauCeti.fittingIdeal O⟦X⟧ (greenbergBaseMaxFinite O M) 0 *
          TauCeti.Iwasawa.charIdeal O⟦X⟧ M ∧
      TauCeti.fittingIdeal O⟦X⟧ M 0 ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ M ∧
      (TauCeti.fittingIdeal O⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ M ↔
        TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M) ∧
      (TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M →
        ∃ g : O⟦X⟧, g ≠ 0 ∧
          TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {g} ∧
          TauCeti.fittingIdeal O⟦X⟧ M 0 = Ideal.span {g}) := by
  have hdim : ringKrullDim O⟦X⟧ ≤ 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have _ : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim
  have hfac := TauCeti.Iwasawa.fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal
    (A := O⟦X⟧) (M := M) hdim hM
  have hle := TauCeti.Iwasawa.fittingIdeal_zero_le_charIdeal (A := O⟦X⟧) (M := M) hM
  have hiff := TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
    (A := O⟦X⟧) (M := M) hdim hM
  refine ⟨hfac, hle, hiff, fun hpnf ↦ ?_⟩
  have hprin : (TauCeti.Iwasawa.charIdeal O⟦X⟧ M).IsPrincipal := by
    rw [← hiff.mpr hpnf]
    exact (TauCeti.Iwasawa.isPrincipal_fittingIdeal_zero_iff_isPseudoNullFree hdim hM).mpr hpnf
  obtain ⟨g, hg⟩ := hprin
  have hg_ne : g ≠ 0 := fun h0 ↦
    TauCeti.Iwasawa.charIdeal_ne_bot (A := O⟦X⟧) (M := M)
      (by rw [hg, h0, Submodule.span_singleton_eq_bot])
  have hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {g} := hg
  exact ⟨g, hg_ne, hchar, (hiff.mpr hpnf).trans hchar⟩

private lemma pseudoNull_smul_quotSMulTop_eq_algHom_smul {𝒪 M : Type*} [CommRing 𝒪]
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    {α : 𝒪} {ev : 𝒪⟦X⟧ →ₐ[𝒪] 𝒪}
    (hdiv : ∀ f : 𝒪⟦X⟧,
      f - PowerSeries.C (ev f) ∈ Ideal.span {PowerSeries.X - PowerSeries.C α})
    (f : 𝒪⟦X⟧) (q : QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :
    f • q = (ev f) • q := by
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (hdiv f)
  induction q using Submodule.Quotient.induction_on with
  | H m =>
    have hdiff :
        f • (Submodule.Quotient.mk m : QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) -
          (ev f) • Submodule.Quotient.mk m = 0 := by
      have hC : (ev f) •
            (Submodule.Quotient.mk m : QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) =
          PowerSeries.C (ev f) • Submodule.Quotient.mk m :=
        (algebraMap_smul 𝒪⟦X⟧ (ev f) _).symm
      rw [hC, ← sub_smul, hg, mul_comm, mul_smul]
      change Submodule.Quotient.mk (g • ((PowerSeries.X - PowerSeries.C α) • m)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem _ g ⟨m, Submodule.mem_top, rfl⟩
    exact sub_eq_zero.mp hdiff

/-- Finiteness of `QuotSMulTop (X - C α) M` over any commutative ring `𝒪` admitting an
`𝒪`-algebra evaluation `ev : 𝒪⟦X⟧ →ₐ[𝒪] 𝒪` with remainder in `(X - C α)`. -/
theorem pseudoNull_moduleFinite_quotSMulTop_of_algHom {𝒪 M : Type*} [CommRing 𝒪]
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    {α : 𝒪} {ev : 𝒪⟦X⟧ →ₐ[𝒪] 𝒪}
    (hdiv : ∀ f : 𝒪⟦X⟧,
      f - PowerSeries.C (ev f) ∈ Ideal.span {PowerSeries.X - PowerSeries.C α}) :
    Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) := by
  let τ : 𝒪⟦X⟧ := PowerSeries.X - PowerSeries.C α
  have hfinQ : Module.Finite 𝒪⟦X⟧ (QuotSMulTop τ M) :=
    Module.Finite.of_surjective (Submodule.mkQ (τ • (⊤ : Submodule 𝒪⟦X⟧ M)))
      (Submodule.mkQ_surjective _)
  obtain ⟨s, hs⟩ := hfinQ.fg_top
  refine Module.Finite.of_fg_top ⟨s, ?_⟩
  rw [eq_top_iff]
  intro q hqt
  clear hqt
  have hq : q ∈ Submodule.span 𝒪⟦X⟧ (s : Set (QuotSMulTop τ M)) :=
    hs.symm ▸ Submodule.mem_top
  induction hq using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul f x _ hx =>
    rw [pseudoNull_smul_quotSMulTop_eq_algHom_smul hdiv f x]
    exact Submodule.smul_mem _ (ev f) hx

/-- **Exact Fitting-Ideal Specialization over an Arbitrary Commutative Ring `𝒪`**:
for any `𝒪`-algebra evaluation `ev : 𝒪⟦X⟧ →ₐ[𝒪] 𝒪` with `ev (X - C α) = 0` and
`f - C (ev f) ∈ (X - C α)` and any finitely generated `𝒪⟦X⟧`-module `M`,
$$\mathrm{Fitt}_k^{\mathcal{O}}\bigl(M / (X - C(\alpha)) M\bigr)
  = \mathrm{ev}\bigl(\mathrm{Fitt}_k^{\mathcal{O}\llbracket X \rrbracket}(M)\bigr).$$ -/
theorem pseudoNull_fittingIdeal_quotSMulTop_eq_map_of_algHom {𝒪 M : Type*} [CommRing 𝒪]
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    {α : 𝒪} {ev : 𝒪⟦X⟧ →ₐ[𝒪] 𝒪}
    (hdiv : ∀ f : 𝒪⟦X⟧,
      f - PowerSeries.C (ev f) ∈ Ideal.span {PowerSeries.X - PowerSeries.C α})
    (hzero : ev (PowerSeries.X - PowerSeries.C α) = 0) (k : ℕ) :
    let _ : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
      pseudoNull_moduleFinite_quotSMulTop_of_algHom hdiv
    TauCeti.fittingIdeal 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) k =
      (TauCeti.fittingIdeal 𝒪⟦X⟧ M k).map ev.toRingHom := by
  dsimp only
  have : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
    pseudoNull_moduleFinite_quotSMulTop_of_algHom hdiv
  let τ : 𝒪⟦X⟧ := PowerSeries.X - PowerSeries.C α
  let _ : Algebra 𝒪⟦X⟧ 𝒪 := ev.toRingHom.toAlgebra
  have hevC (r : 𝒪) : ev (PowerSeries.C r) = r := ev.commutes r
  have hbase (r : 𝒪) (m : M) :
      (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] (r • m) = r • ((1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] m) := by
    have hr : r • m = PowerSeries.C r • m := (algebraMap_smul 𝒪⟦X⟧ r m).symm
    rw [hr, ← TensorProduct.smul_tmul]
    change (ev (PowerSeries.C r) * (1 : 𝒪)) ⊗ₜ[𝒪⟦X⟧] m = _
    rw [hevC r, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let φ : M →ₗ[𝒪] (𝒪 ⊗[𝒪⟦X⟧] M) :=
    { toFun := fun m ↦ (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] m
      map_add' := fun m₁ m₂ ↦ TensorProduct.tmul_add 1 m₁ m₂
      map_smul' := hbase }
  have hφ_ker :
      (τ • (⊤ : Submodule 𝒪⟦X⟧ M)).restrictScalars 𝒪 ≤ LinearMap.ker φ := by
    rintro _ ⟨m, -, rfl⟩
    change (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] (τ • m) = 0
    rw [← TensorProduct.smul_tmul]
    change (ev τ * (1 : 𝒪)) ⊗ₜ[𝒪⟦X⟧] m = 0
    rw [hzero, zero_mul, TensorProduct.zero_tmul]
  let toTensor : QuotSMulTop τ M →ₗ[𝒪] (𝒪 ⊗[𝒪⟦X⟧] M) :=
    Submodule.liftQ ((τ • (⊤ : Submodule 𝒪⟦X⟧ M)).restrictScalars 𝒪) φ hφ_ker
  let bil : 𝒪 →ₗ[𝒪⟦X⟧] (M →ₗ[𝒪⟦X⟧] QuotSMulTop τ M) :=
    { toFun := fun r ↦
        { toFun := fun m ↦ r • (Submodule.Quotient.mk m : QuotSMulTop τ M)
          map_add' := fun m₁ m₂ ↦ by rw [Submodule.Quotient.mk_add, smul_add]
          map_smul' := fun f m ↦ by
            change r • (Submodule.Quotient.mk (f • m) : QuotSMulTop τ M) =
              f • (r • (Submodule.Quotient.mk m : QuotSMulTop τ M))
            rw [Submodule.Quotient.mk_smul,
              pseudoNull_smul_quotSMulTop_eq_algHom_smul hdiv f,
              pseudoNull_smul_quotSMulTop_eq_algHom_smul hdiv f, smul_comm] }
      map_add' := fun r₁ r₂ ↦ by ext m; exact add_smul r₁ r₂ _
      map_smul' := fun f r ↦ by
        ext m
        change (ev f * r) • (Submodule.Quotient.mk m : QuotSMulTop τ M) =
          f • (r • (Submodule.Quotient.mk m : QuotSMulTop τ M))
        rw [pseudoNull_smul_quotSMulTop_eq_algHom_smul hdiv f, mul_smul] }
  let fromTensorAdd : (𝒪 ⊗[𝒪⟦X⟧] M) →ₗ[𝒪⟦X⟧] QuotSMulTop τ M :=
    TensorProduct.lift bil
  let fromTensor : (𝒪 ⊗[𝒪⟦X⟧] M) →ₗ[𝒪] QuotSMulTop τ M :=
    { toFun := fromTensorAdd
      map_add' := fromTensorAdd.map_add
      map_smul' := fun r t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul s m =>
          change fromTensorAdd ((r * s) ⊗ₜ[𝒪⟦X⟧] m) =
            r • fromTensorAdd (s ⊗ₜ[𝒪⟦X⟧] m)
          simp only [fromTensorAdd, TensorProduct.lift.tmul, bil, LinearMap.coe_mk,
            AddHom.coe_mk, mul_smul]
        | add t₁ t₂ h₁ h₂ =>
          rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  let e : QuotSMulTop τ M ≃ₗ[𝒪] (𝒪 ⊗[𝒪⟦X⟧] M) :=
    LinearEquiv.ofLinearMap toTensor fromTensor
      (by
        apply LinearMap.ext
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul r m =>
          change toTensor (fromTensor (r ⊗ₜ[𝒪⟦X⟧] m)) = r ⊗ₜ[𝒪⟦X⟧] m
          have hfr : fromTensor (r ⊗ₜ[𝒪⟦X⟧] m) =
              r • (Submodule.Quotient.mk m : QuotSMulTop τ M) := rfl
          rw [hfr, map_smul]
          change r • ((1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] m) = r ⊗ₜ[𝒪⟦X⟧] m
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        | add t₁ t₂ h₁ h₂ =>
          rw [map_add, map_add, h₁, h₂])
      (by
        apply LinearMap.ext
        intro q
        induction q using Submodule.Quotient.induction_on with
        | H m =>
          change (1 : 𝒪) • (Submodule.Quotient.mk m : QuotSMulTop τ M) =
            Submodule.Quotient.mk m
          rw [one_smul])
  rw [TauCeti.fittingIdeal_congr e k, TauCeti.fittingIdeal_baseChange M 𝒪 k]
  rfl

private lemma pseudoNull_torsionBy_X_sub_C_quotient_span_eq_bot {O : Type*} [CommRing O]
    [IsDomain O] {α : O} {ev : O⟦X⟧ →ₐ[O] O}
    (hdiv : ∀ f : O⟦X⟧,
      f - PowerSeries.C (ev f) ∈ Ideal.span {PowerSeries.X - PowerSeries.C α})
    (hzero : ev (PowerSeries.X - PowerSeries.C α) = 0) {g : O⟦X⟧} (hg0 : ev g ≠ 0) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g})
      (PowerSeries.X - PowerSeries.C α) = ⊥ := by
  obtain ⟨hker, _, _⟩ := pseudoNull_coprime_linearFactor_iff_eval_ne_zero hdiv hzero
  have hτ_ne : (PowerSeries.X - PowerSeries.C α : O⟦X⟧) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff (R := O) 1) h0
    rw [map_sub, coeff_one_X, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
      sub_zero, map_zero] at hc
    exact one_ne_zero hc
  rw [Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Submodule.mem_torsionBy_iff] at hq
  change Ideal.Quotient.mk (Ideal.span {g}) ((PowerSeries.X - PowerSeries.C α) * h) = 0 at hq
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have hevk : ev k = 0 := by
    have hev := congrArg ev hk
    rw [map_mul, map_mul, hzero, zero_mul] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hg0
  obtain ⟨k', rfl⟩ : (PowerSeries.X - PowerSeries.C α) ∣ k := by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact hevk
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨k', mul_left_cancel₀ hτ_ne (by linear_combination hk)⟩

/-- **Vanishing of $f(T)$-Torsion (Invariants) on Pseudo-Null-Free Modules**:
for any discrete valuation ring $O$, linear evaluation $\mathrm{ev} : O\llbracket X \rrbracket
\to_O O$ at $\alpha \in O$, and finitely generated torsion pseudo-null-free
$O\llbracket X \rrbracket$-module $X_\infty$ with $\mathrm{char}(X_\infty) = (g)$ coprime to
$X - C(\alpha)$ ($\mathrm{ev}(g) \neq 0$), multiplication by $X - C(\alpha)$ is injective on
$X_\infty$: $X_\infty[X - C(\alpha)] = 0$. -/
theorem pseudoNull_torsionBy_X_sub_C_eq_bot_of_isPseudoNullFree {O X_inf : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup X_inf] [Module O⟦X⟧ X_inf]
    [Module.Finite O⟦X⟧ X_inf] [TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ X_inf]
    {α : O} {ev : O⟦X⟧ →ₐ[O] O}
    (hdiv : ∀ f : O⟦X⟧,
      f - PowerSeries.C (ev f) ∈ Ideal.span {PowerSeries.X - PowerSeries.C α})
    (hzero : ev (PowerSeries.X - PowerSeries.C α) = 0)
    (hX : Module.IsTorsion O⟦X⟧ X_inf) {g : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ X_inf = Ideal.span {g}) (hg0 : ev g ≠ 0) :
    Subsingleton (Submodule.torsionBy O⟦X⟧ X_inf (PowerSeries.X - PowerSeries.C α)) := by
  classical
  have hdim : ringKrullDim O⟦X⟧ ≤ 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have _ : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim
  obtain ⟨ι, _, 𝔭, n, h𝔭n, φ, hφ⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_pi_quotient_pow (A := O⟦X⟧) hX
  have hφ_inj : Function.Injective φ := hφ.injective_of_isPseudoNullFree
  have hprinc (i : ι) : ((𝔭 i).asIdeal ^ n i).IsPrincipal :=
    Ideal.mem_isPrincipalSubmonoid_iff.mp
      (pow_mem (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (h𝔭n i).1) (n i))
  let gᵢ (i : ι) : O⟦X⟧ :=
    @Submodule.IsPrincipal.generator _ _ _ _ _ ((𝔭 i).asIdeal ^ n i) (hprinc i)
  have hgᵢ_span (i : ι) : Ideal.span {gᵢ i} = (𝔭 i).asIdeal ^ n i :=
    @Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ ((𝔭 i).asIdeal ^ n i) (hprinc i)
  have hgᵢ_ne (i : ι) : gᵢ i ≠ 0 := fun h0 ↦
    (𝔭 i).asIdeal.ne_bot_of_height_eq_one (h𝔭n i).1 <| by
      by_contra hne
      obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hpow : x ^ n i ∈ (⊥ : Ideal O⟦X⟧) := by
        rw [← Ideal.span_singleton_eq_bot.mpr h0, hgᵢ_span i]
        exact Ideal.pow_mem_pow hx_mem (n i)
      exact pow_ne_zero (n i) hx_ne ((Submodule.mem_bot _).mp hpow)
  let E := ∀ i : ι, O⟦X⟧ ⧸ Ideal.span {gᵢ i}
  let eG : (∀ i : ι, O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i) ≃ₗ[O⟦X⟧] E :=
    LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hgᵢ_span i).symm
  let ψ : X_inf →ₗ[O⟦X⟧] E := eG.toLinearMap ∘ₗ φ
  have hψ : TauCeti.Iwasawa.IsPseudoIsomorphism ψ :=
    (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective eG.bijective).comp hφ
  have hψ_inj : Function.Injective ψ := eG.injective.comp hφ_inj
  have hcharE : TauCeti.Iwasawa.charIdeal O⟦X⟧ E = Ideal.span {∏ i : ι, gᵢ i} := by
    have hpg : ∏ i : ι, gᵢ i ∈ nonZeroDivisors O⟦X⟧ :=
      mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hgᵢ_ne i)
    have hE_tors : Module.IsTorsion O⟦X⟧ E := fun x ↦
      ⟨⟨∏ i, gᵢ i, hpg⟩, funext fun i ↦ by
        change (∏ j, gᵢ j) • x i = 0
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x i)
        rw [← hr, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr
            ⟨(∏ j ∈ Finset.univ.erase i, gᵢ j) * r, by ring⟩)⟩
    have heqv := LinearEquiv.ofTop (Submodule.torsion O⟦X⟧ E)
      (eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsion_iff x).mpr (@hE_tors x))
    let D (i : ι) :=
      TauCeti.Iwasawa.charDivisor O⟦X⟧
        (Submodule.torsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {gᵢ i}))
    have hsum_prod (s : Finset ι) : ((∑ i ∈ s, D i).prod fun 𝔮 m ↦ 𝔮.asIdeal ^ m) =
        ∏ i ∈ s, ((D i).prod fun 𝔮 m ↦ 𝔮.asIdeal ^ m) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
          (fun _ _ _ ↦ pow_add _ _ _), ih, Finset.prod_insert hi]
    have hcd : TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ E) =
        TauCeti.Iwasawa.charDivisor O⟦X⟧ E :=
      LinearEquiv.charDivisor_eq
        { toFun := heqv, invFun := heqv.symm, map_add' := heqv.map_add',
          map_smul' := heqv.map_smul', left_inv := heqv.left_inv,
          right_inv := heqv.right_inv }
    rw [TauCeti.Iwasawa.charIdeal_def, ← hcd,
      TauCeti.Iwasawa.charDivisor_torsion_pi, hsum_prod Finset.univ]
    have hfac (i : ι) : ((D i).prod fun 𝔮 m ↦ 𝔮.asIdeal ^ m) = Ideal.span {gᵢ i} := by
      have hi_tors : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {gᵢ i}) :=
        Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
          (mem_nonZeroDivisors_of_ne_zero (hgᵢ_ne i))
      have heq_i :=
        LinearEquiv.ofTop (Submodule.torsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {gᵢ i}))
          (eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsion_iff x).mpr (@hi_tors x))
      dsimp only [D]
      rw [heq_i.charDivisor_eq, ← TauCeti.Iwasawa.charIdeal_def,
        TauCeti.Iwasawa.charIdeal_quotient_span_singleton (hgᵢ_ne i)]
    simp only [hfac, Ideal.prod_span_singleton]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (hchar.symm.trans (hψ.charIdeal_eq.trans hcharE))
  have hgᵢ0 (i : ι) : ev (gᵢ i) ≠ 0 := fun hi0 ↦ hg0 <| by
    have hev := congrArg ev hu
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi0] at hev
    exact (mul_eq_zero.mp hev).resolve_right (u.isUnit.map ev).ne_zero
  refine Submodule.subsingleton_iff_eq_bot.mpr ?_
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply hψ_inj
  rw [map_zero]
  funext i
  have hψx : (PowerSeries.X - PowerSeries.C α) • ψ x = 0 := by
    rw [← map_smul, (Submodule.mem_torsionBy_iff _ _).mp hx, map_zero]
  have hmem : (ψ x) i ∈ Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {gᵢ i})
      (PowerSeries.X - PowerSeries.C α) :=
    (Submodule.mem_torsionBy_iff _ _).mpr (congrFun hψx i)
  exact (Submodule.mem_bot _).mp
    (pseudoNull_torsionBy_X_sub_C_quotient_span_eq_bot hdiv hzero (hgᵢ0 i) ▸ hmem)

/-- **Exact Coinvariant Length Theorem over $\mathcal{O}\llbracket T \rrbracket$**:
for any discrete valuation ring $\mathcal{O}$, evaluation homomorphism
$\mathrm{ev} : \mathcal{O}\llbracket X \rrbracket \to_{\mathcal{O}} \mathcal{O}$ at
$\alpha \in \mathcal{O}$, and finitely generated torsion **pseudo-null-free**
$\mathcal{O}\llbracket X \rrbracket$-module $X_\infty$ with $\mathrm{char}(X_\infty) = (g)$
coprime to $X - C(\alpha)$ ($\mathrm{ev}(g) \neq 0$):
1. $\mathrm{Fitt}_0^{\mathcal{O}\llbracket X \rrbracket}(X_\infty) = (g)$;
2. $X_\infty[X - C(\alpha)] = 0$;
3. $\mathrm{Fitt}_0^{\mathcal{O}}(X_\infty / (X - C(\alpha)) X_\infty) = (\mathrm{ev}(g))$;
4. $\mathrm{length}_{\mathcal{O}}(X_\infty / (X - C(\alpha)) X_\infty) =
   v_\varpi(\mathrm{ev}(g)) < \infty$. -/
theorem pseudoNull_dvrPowerSeries_coinvariant_length_eq {𝒪 X_inf : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [AddCommGroup X_inf] [Module 𝒪⟦X⟧ X_inf] [Module.Finite 𝒪⟦X⟧ X_inf]
    [Module 𝒪 X_inf] [IsScalarTower 𝒪 𝒪⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ X_inf]
    {α : 𝒪} {ev : 𝒪⟦X⟧ →ₐ[𝒪] 𝒪}
    (hdiv : ∀ f : 𝒪⟦X⟧,
      f - PowerSeries.C (ev f) ∈ Ideal.span {PowerSeries.X - PowerSeries.C α})
    (hzero : ev (PowerSeries.X - PowerSeries.C α) = 0)
    (hX : Module.IsTorsion 𝒪⟦X⟧ X_inf) {g : 𝒪⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf = Ideal.span {g}) (hg0 : ev g ≠ 0) :
    let _ : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :=
      pseudoNull_moduleFinite_quotSMulTop_of_algHom hdiv
    TauCeti.fittingIdeal 𝒪⟦X⟧ X_inf 0 = Ideal.span {g} ∧
      Subsingleton (Submodule.torsionBy 𝒪⟦X⟧ X_inf (PowerSeries.X - PowerSeries.C α)) ∧
      TauCeti.fittingIdeal 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) 0 =
        Ideal.span {ev g} ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) < ⊤ ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) =
        IsDiscreteValuationRing.addVal 𝒪 (ev g) := by
  dsimp only
  have _ : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :=
    pseudoNull_moduleFinite_quotSMulTop_of_algHom hdiv
  have hdim : ringKrullDim 𝒪⟦X⟧ ≤ 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hfitΛ : TauCeti.fittingIdeal 𝒪⟦X⟧ X_inf 0 = Ideal.span {g} :=
    ((TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hX).mpr
      inferInstance).trans hchar
  have hfitQ : TauCeti.fittingIdeal 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) 0 =
      Ideal.span {ev g} := by
    rw [pseudoNull_fittingIdeal_quotSMulTop_eq_map_of_algHom hdiv hzero 0, hfitΛ,
      Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨hlt, hlen⟩ := pseudoNull_dvr_length_eq_addVal_of_fittingIdeal_eq_span hg0 hfitQ
  exact ⟨hfitΛ, pseudoNull_torsionBy_X_sub_C_eq_bot_of_isPseudoNullFree hdiv hzero hX hchar hg0,
    hfitQ, hlt, hlen⟩

/-- **Topological `PowerSeries.aeval` Specialization over Complete DVRs $\mathcal{O}\llbracket T
\rrbracket$**:
instantiates `pseudoNull_dvrPowerSeries_coinvariant_length_eq` at any evaluable even-twist point
$\alpha_{u,m} = u^{2m+2} - 1$ (`PowerSeries.HasEval`). -/
theorem pseudoNull_aeval_coinvariant_length_eq {𝒪 X_inf : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [UniformSpace 𝒪] [IsUniformAddGroup 𝒪]
    [IsTopologicalRing 𝒪] [T2Space 𝒪] [CompleteSpace 𝒪] [IsLinearTopology 𝒪 𝒪]
    [AddCommGroup X_inf] [Module 𝒪⟦X⟧ X_inf] [Module.Finite 𝒪⟦X⟧ X_inf]
    [Module 𝒪 X_inf] [IsScalarTower 𝒪 𝒪⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ X_inf]
    {u : 𝒪ˣ} (m : ℕ) (hα : PowerSeries.HasEval (pseudoNullEvenTwistPoint u m))
    (hX : Module.IsTorsion 𝒪⟦X⟧ X_inf) {g : 𝒪⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf = Ideal.span {g})
    (hg0 : PowerSeries.aeval hα g ≠ 0) :
    let _ : Module.Finite 𝒪 (QuotSMulTop (pseudoNullEvenTwistSeries u m) X_inf) :=
      pseudoNull_moduleFinite_quotSMulTop_of_algHom (ev := PowerSeries.aeval hα) fun f ↦
        Ideal.mem_span_singleton.mpr ⟨PowerSeries.divXSubC hα f, by
          have h := PowerSeries.X_sub_C_mul_divXSubC_add_C_aeval hα f
          linear_combination -h⟩
    TauCeti.fittingIdeal 𝒪⟦X⟧ X_inf 0 = Ideal.span {g} ∧
      Subsingleton (Submodule.torsionBy 𝒪⟦X⟧ X_inf (pseudoNullEvenTwistSeries u m)) ∧
      TauCeti.fittingIdeal 𝒪 (QuotSMulTop (pseudoNullEvenTwistSeries u m) X_inf) 0 =
        Ideal.span {PowerSeries.aeval hα g} ∧
      Module.length 𝒪 (QuotSMulTop (pseudoNullEvenTwistSeries u m) X_inf) < ⊤ ∧
      Module.length 𝒪 (QuotSMulTop (pseudoNullEvenTwistSeries u m) X_inf) =
        IsDiscreteValuationRing.addVal 𝒪 (PowerSeries.aeval hα g) := by
  have hdiv : ∀ f : 𝒪⟦X⟧, f - PowerSeries.C (PowerSeries.aeval hα f) ∈
      Ideal.span {PowerSeries.X - PowerSeries.C (pseudoNullEvenTwistPoint u m)} := fun f ↦
    Ideal.mem_span_singleton.mpr ⟨PowerSeries.divXSubC hα f, by
      have h := PowerSeries.X_sub_C_mul_divXSubC_add_C_aeval hα f
      linear_combination -h⟩
  have hzero : PowerSeries.aeval hα
      (PowerSeries.X - PowerSeries.C (pseudoNullEvenTwistPoint u m)) = 0 := by
    rw [map_sub, PowerSeries.aeval_X, PowerSeries.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  exact pseudoNull_dvrPowerSeries_coinvariant_length_eq hdiv hzero hX hchar hg0

/-- **Exact $\mathbb{Z}_\ell\llbracket T \rrbracket \to \mathcal{O}$ Base-Change Coinvariant Length
Theorem**:
for any prime $\ell$, principal unit $u \in 1 + \ell\mathbb{Z}_\ell$, weight $m \in \mathbb{N}$,
unramified DVR extension $\mathcal{O}$ of $\mathbb{Z}_\ell$, and finitely generated torsion
**pseudo-null-free** $\mathbb{Z}_\ell\llbracket T \rrbracket$-module $X_\infty$ with
$\mathrm{char}(X_\infty) = (g)$ coprime to $f(T) = T - (u^{2m+2} - 1)$
($\mathrm{ev}_f(g) \neq 0$):
$$\mathrm{length}_{\mathcal{O}}\!\left(\mathcal{O} \otimes_{\mathbb{Z}_\ell}
    (X_\infty / f(T) X_\infty)\right)
  = v_\varpi\!\left(\iota_{\mathcal{O}}(\mathrm{ev}_f(g))\right)
  = v_\ell(\mathrm{ev}_f(g))
  = \mathrm{length}_{\mathbb{Z}_\ell}(X_\infty / f(T) X_\infty) < \infty.$$ -/
theorem pseudoNull_padic_unramified_baseChange_coinvariant_length_eq {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪 X_inf : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Algebra ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    [AddCommGroup X_inf] [Module ℤ_[ℓ]⟦X⟧ X_inf] [Module.Finite ℤ_[ℓ]⟦X⟧ X_inf]
    [Module ℤ_[ℓ] X_inf] [IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ X_inf]
    {u : ℤ_[ℓ]ˣ} (hu : ‖(((u : ℤ_[ℓ]) - 1 : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1) (m : ℕ)
    (hX : Module.IsTorsion ℤ_[ℓ]⟦X⟧ X_inf) {g : ℤ_[ℓ]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ X_inf = Ideal.span {g})
    (hg0 : Iwasawa.evalPadicPowerSeries g (pseudoNullEvenTwistPoint u m) ≠ 0) :
    let hα := (pseudoNull_padicEvenTwistPoint_norm_lt_one hu m).1
    let Q := QuotSMulTop (pseudoNullEvenTwistSeries u m) X_inf
    let _ : Module.Finite ℤ_[ℓ] Q := moduleFinite_quotSMulTop_X_sub_C hα
    let evg := Iwasawa.evalPadicPowerSeries g (pseudoNullEvenTwistPoint u m)
    TauCeti.fittingIdeal ℤ_[ℓ]⟦X⟧ X_inf 0 = Ideal.span {g} ∧
      Subsingleton (Submodule.torsionBy ℤ_[ℓ]⟦X⟧ X_inf (pseudoNullEvenTwistSeries u m)) ∧
      TauCeti.fittingIdeal ℤ_[ℓ] Q 0 = Ideal.span {evg} ∧
      TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) 0 =
        Ideal.span {algebraMap ℤ_[ℓ] 𝒪 evg} ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) < ⊤ ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) =
        IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 evg) ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) = IsDiscreteValuationRing.addVal ℤ_[ℓ] evg ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) = Module.length ℤ_[ℓ] Q := by
  dsimp only
  have hα := (pseudoNull_padicEvenTwistPoint_norm_lt_one hu m).1
  let α := pseudoNullEvenTwistPoint u m
  have hevC (r : ℤ_[ℓ]) : evalPadicRingHom α hα (PowerSeries.C r) = r := by
    rw [evalPadicRingHom_apply, Iwasawa.evalPadicPowerSeries_C]
  let ev : ℤ_[ℓ]⟦X⟧ →ₐ[ℤ_[ℓ]] ℤ_[ℓ] :=
    { toRingHom := evalPadicRingHom α hα
      commutes' := hevC }
  have hdiv : ∀ f : ℤ_[ℓ]⟦X⟧, f - PowerSeries.C (ev f) ∈
      Ideal.span {PowerSeries.X - PowerSeries.C α} := fun f ↦ by
    rw [← ker_evalPadicRingHom α hα, RingHom.mem_ker]
    change evalPadicRingHom α hα (f - PowerSeries.C (evalPadicRingHom α hα f)) = 0
    rw [map_sub, hevC, sub_self]
  have hzero : ev (PowerSeries.X - PowerSeries.C α) = 0 := by
    change evalPadicRingHom α hα (PowerSeries.X - PowerSeries.C α) = 0
    rw [← RingHom.mem_ker, ker_evalPadicRingHom]
    exact Ideal.mem_span_singleton_self _
  have hev_g : ev g = Iwasawa.evalPadicPowerSeries g α := evalPadicRingHom_apply α hα g
  have hg0' : ev g ≠ 0 := hev_g.symm ▸ hg0
  have _ : Module.Finite ℤ_[ℓ] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  have hmain :=
    pseudoNull_dvrPowerSeries_coinvariant_length_eq hdiv hzero hX hchar hg0'
  obtain ⟨hfitΛ, htors, hfitQ, _, _⟩ := hmain
  rw [hev_g] at hfitQ
  obtain ⟨hfitO, hltO, hlenO_valO, hlenO_valZ, hlenO_lenZ⟩ :=
    pseudoNull_dvr_baseChange_length_eq hunr hg0 hfitQ
  exact ⟨hfitΛ, htors, hfitQ, hfitO, hltO, hlenO_valO, hlenO_valZ, hlenO_lenZ⟩

/-- **Sharpness of Pseudo-Null-Freeness on Coinvariant Length**:
for any prime $\ell$, principal unit $u \in 1 + \ell\mathbb{Z}_\ell$, weight $m \in \mathbb{N}$,
and pseudo-null-free torsion module $X_\infty$ with $\mathrm{char}(X_\infty) = (g)$ and
$\mathrm{ev}_f(g) \neq 0$, adjoining the finite pseudo-null block $\Lambda / (\ell, T)$ to form
$M = X_\infty \times (\Lambda / (\ell, T))$ preserves $\mathrm{char}(M) = (g)$ while strictly
inflating both the $f(T)$-torsion and the coinvariant length by $+1$:
$$\mathrm{length}_{\mathbb{Z}_\ell}(M / f(T) M) = v_\ell(\mathrm{ev}_f(g)) + 1 >
  v_\ell(\mathrm{ev}_f(g)).$$ -/
theorem pseudoNull_nonPseudoNullFree_strict_length_jump {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {X_inf : Type*} [AddCommGroup X_inf] [Module ℤ_[ℓ]⟦X⟧ X_inf]
    [Module.Finite ℤ_[ℓ]⟦X⟧ X_inf] [Module ℤ_[ℓ] X_inf]
    [IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ X_inf]
    {u : ℤ_[ℓ]ˣ} (hu : ‖(((u : ℤ_[ℓ]) - 1 : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1) (m : ℕ)
    (hX : Module.IsTorsion ℤ_[ℓ]⟦X⟧ X_inf) {g : ℤ_[ℓ]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ X_inf = Ideal.span {g})
    (hg0 : Iwasawa.evalPadicPowerSeries g (pseudoNullEvenTwistPoint u m) ≠ 0) :
    let Λ := ℤ_[ℓ]⟦X⟧
    let K := Λ ⧸ Ideal.span {C (ℓ : ℤ_[ℓ]), X}
    let M := X_inf × K
    let f := pseudoNullEvenTwistSeries u m
    TauCeti.Iwasawa.charIdeal Λ M = Ideal.span {g} ∧
      ¬ TauCeti.Iwasawa.IsPseudoNullFree Λ M ∧
      TauCeti.fittingIdeal Λ M 0 < TauCeti.Iwasawa.charIdeal Λ M ∧
      Module.length ℤ_[ℓ] (QuotSMulTop f M) =
        IsDiscreteValuationRing.addVal ℤ_[ℓ]
          (Iwasawa.evalPadicPowerSeries g (pseudoNullEvenTwistPoint u m)) + 1 ∧
      IsDiscreteValuationRing.addVal ℤ_[ℓ]
          (Iwasawa.evalPadicPowerSeries g (pseudoNullEvenTwistPoint u m)) <
        Module.length ℤ_[ℓ] (QuotSMulTop f M) := by
  dsimp only
  let Λ := ℤ_[ℓ]⟦X⟧
  let K := Λ ⧸ Ideal.span {C (ℓ : ℤ_[ℓ]), X}
  let M := X_inf × K
  let f := pseudoNullEvenTwistSeries u m
  have hdim : ringKrullDim Λ ≤ 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have _ : UniqueFactorizationMonoid Λ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim
  have hK_pn : TauCeti.Iwasawa.IsPseudoNull Λ K :=
    (TauCeti.Iwasawa.isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem (h𝔮 (Ideal.subset_span (by simp)))
        (h𝔮 (Ideal.subset_span (by simp)))
  have hM_tors : Module.IsTorsion Λ M := hX.prod hK_pn.isTorsion
  have hcharM : TauCeti.Iwasawa.charIdeal Λ M = Ideal.span {g} := by
    rw [TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hM_tors .inl_snd LinearMap.inl_injective
      LinearMap.snd_surjective, hchar, hK_pn.charIdeal_eq_top, Ideal.mul_top]
  have hnot_pnf : ¬ TauCeti.Iwasawa.IsPseudoNullFree Λ M := fun h ↦
    TauCeti.Iwasawa.not_isPseudoNullFree_padicPowerSeries_quotient_C_p_X ℓ
      (h.of_injective (LinearMap.inr Λ X_inf K) LinearMap.inr_injective)
  have hfit_lt : TauCeti.fittingIdeal Λ M 0 < TauCeti.Iwasawa.charIdeal Λ M :=
    lt_of_le_of_ne (TauCeti.Iwasawa.fittingIdeal_zero_le_charIdeal hM_tors)
      (mt (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hM_tors).mp
        hnot_pnf)
  -- Compute `length (QuotSMulTop f M) = length (QuotSMulTop f X_inf) + length (QuotSMulTop f K)`.
  have hmax : Ideal.span {C (ℓ : ℤ_[ℓ]), (X : Λ)} = maximalIdeal Λ :=
    (TauCeti.PowerSeries.maximalIdeal_eq_span_C_X PadicInt.irreducible_p).symm
  have hf_mem : f ∈ Ideal.span {C (ℓ : ℤ_[ℓ]), (X : Λ)} := by
    rw [hmax]
    have hu_mem : (u : ℤ_[ℓ]) - 1 ∈ maximalIdeal ℤ_[ℓ] := by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      exact (PadicInt.norm_lt_one_iff_dvd _).mp (by rwa [PadicInt.norm_def])
    exact (pseudoNull_evenTwistPoly_distinguished hu_mem m).2.2.2.2
  have hf_kill_K : f • (⊤ : Submodule Λ K) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨q, -, rfl⟩
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ (f * h) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right h _ hf_mem)
  have hlenK : Module.length ℤ_[ℓ] K = 1 := by
    let eK : K ≃ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ maximalIdeal ℤ_[ℓ]) :=
      let constLin : Λ →ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
        { toFun := constantCoeff (R := ℤ_[ℓ])
          map_add' := map_add _
          map_smul' := fun r a ↦ by
            rw [← algebraMap_smul Λ r a, PowerSeries.algebraMap_eq, smul_eq_mul, map_mul,
              constantCoeff_C, RingHom.id_apply, smul_eq_mul] }
      let ev0 : Λ →ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ maximalIdeal ℤ_[ℓ]) :=
        (maximalIdeal ℤ_[ℓ]).mkQ.comp constLin
      let I0 : Submodule ℤ_[ℓ] Λ :=
        (Ideal.span {C (ℓ : ℤ_[ℓ]), (X : Λ)}).restrictScalars ℤ_[ℓ]
      have hker0 : I0 ≤ LinearMap.ker ev0 := by
        intro h hh
        change h ∈ Ideal.span {C (ℓ : ℤ_[ℓ]), (X : Λ)} at hh
        rw [hmax, TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap] at hh
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hh
      let lift0 : (Λ ⧸ I0) →ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ maximalIdeal ℤ_[ℓ]) :=
        Submodule.liftQ _ ev0 hker0
      have hbij0 : Function.Bijective lift0 := by
        refine ⟨?_, fun z ↦ ?_⟩
        · rw [injective_iff_map_eq_zero]
          intro q hq
          induction q using Submodule.Quotient.induction_on with
          | H h =>
            have hc : constantCoeff h ∈ maximalIdeal ℤ_[ℓ] :=
              (Ideal.Quotient.eq_zero_iff_mem).mp hq
            exact (Submodule.Quotient.mk_eq_zero _).mpr (by
              change h ∈ Ideal.span {C (ℓ : ℤ_[ℓ]), (X : Λ)}
              rw [hmax, TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap]
              exact hc)
        · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
          exact ⟨Submodule.Quotient.mk (C r), by
            change Ideal.Quotient.mk _ (constantCoeff (C r)) = Ideal.Quotient.mk _ r
            rw [constantCoeff_C]⟩
      (Submodule.Quotient.restrictScalarsEquiv ℤ_[ℓ] _).symm.trans
        (LinearEquiv.ofBijective lift0 hbij0)
    rw [eK.length_eq, dvr_length_quot_maximalIdeal]
  have hlenQK : Module.length ℤ_[ℓ] (QuotSMulTop f K) = 1 := by
    rw [((Submodule.quotEquivOfEqBot _ hf_kill_K).restrictScalars ℤ_[ℓ]).length_eq, hlenK]
  -- Split `QuotSMulTop f (X_inf × K) ≃ₗ[ℤ_[ℓ]] QuotSMulTop f X_inf × QuotSMulTop f K`.
  let projMap : M →ₗ[Λ] QuotSMulTop f X_inf × QuotSMulTop f K :=
    LinearMap.prod ((f • (⊤ : Submodule Λ X_inf)).mkQ.comp (LinearMap.fst Λ X_inf K))
      ((f • (⊤ : Submodule Λ K)).mkQ.comp (LinearMap.snd Λ X_inf K))
  have hkerP : LinearMap.ker projMap = f • (⊤ : Submodule Λ M) := by
    ext ⟨x, y⟩
    rw [LinearMap.mem_ker]
    change (((f • (⊤ : Submodule Λ X_inf)).mkQ x,
        (f • (⊤ : Submodule Λ K)).mkQ y) = 0) ↔
      (x, y) ∈ f • (⊤ : Submodule Λ M)
    rw [Prod.mk_eq_zero, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨⟨x', _, hx'⟩, ⟨y', _, hy'⟩⟩ ↦
        ⟨(x', y'), Submodule.mem_top, Prod.ext hx' hy'⟩,
      fun ⟨⟨x', y'⟩, _, hxy⟩ ↦ ⟨⟨x', Submodule.mem_top, congrArg Prod.fst hxy⟩,
        ⟨y', Submodule.mem_top, congrArg Prod.snd hxy⟩⟩⟩
  have hsurjP : Function.Surjective projMap := fun ⟨qx, qy⟩ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ qx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ qy
    exact ⟨(x, y), rfl⟩
  let eProd : QuotSMulTop f M ≃ₗ[ℤ_[ℓ]] (QuotSMulTop f X_inf × QuotSMulTop f K) :=
    ((Submodule.quotEquivOfEq _ _ hkerP.symm).trans
      (LinearMap.quotKerEquivOfSurjective projMap hsurjP)).restrictScalars ℤ_[ℓ]
  have hunrSelf : pseudoNullIsUnramifiedDvrExt ℓ ℤ_[ℓ] := by
    simpa only [pseudoNullIsUnramifiedDvrExt, Algebra.algebraMap_self, RingHom.id_apply] using
      PadicInt.irreducible_p (p := ℓ)
  obtain ⟨_, _, _, _, hltX, _, hlenX_val, hlenX_eq⟩ :=
    pseudoNull_padic_unramified_baseChange_coinvariant_length_eq hunrSelf hu m hX hchar hg0
  have hlenX : Module.length ℤ_[ℓ] (QuotSMulTop f X_inf) =
      IsDiscreteValuationRing.addVal ℤ_[ℓ]
        (Iwasawa.evalPadicPowerSeries g (pseudoNullEvenTwistPoint u m)) :=
    hlenX_eq.symm.trans hlenX_val
  have hlenM : Module.length ℤ_[ℓ] (QuotSMulTop f M) =
      IsDiscreteValuationRing.addVal ℤ_[ℓ]
        (Iwasawa.evalPadicPowerSeries g (pseudoNullEvenTwistPoint u m)) + 1 := by
    rw [eProd.length_eq,
      Module.length_eq_add_of_exact (LinearMap.inl ℤ_[ℓ] _ _) (LinearMap.snd ℤ_[ℓ] _ _)
        LinearMap.inl_injective LinearMap.snd_surjective .inl_snd, hlenX, hlenQK]
  have hltVal : IsDiscreteValuationRing.addVal ℤ_[ℓ]
      (Iwasawa.evalPadicPowerSeries g (pseudoNullEvenTwistPoint u m)) < ⊤ := by
    rw [← hlenX_val]
    exact hltX
  have hstrict : IsDiscreteValuationRing.addVal ℤ_[ℓ]
      (Iwasawa.evalPadicPowerSeries g (pseudoNullEvenTwistPoint u m)) <
      Module.length ℤ_[ℓ] (QuotSMulTop f M) := by
    rw [hlenM, ← ENat.natCast_toNat hltVal.ne, ← Nat.cast_one, ← Nat.cast_add,
      ENat.natCast_lt_natCast]
    omega
  exact ⟨hcharM, hnot_pnf, hfit_lt, hlenM, hstrict⟩

end PseudoNullFreeStructure

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
