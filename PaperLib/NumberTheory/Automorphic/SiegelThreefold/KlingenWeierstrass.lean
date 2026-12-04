/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
# $p$-adic Weierstrass Preparation and Division in $\mathcal{O}\llbracket T \rrbracket$

Formalizes the textbook theory of distinguished polynomials, $p$-adic Weierstrass division,
Weierstrass preparation, $(\mu, \lambda)$-invariants, quotient module finiteness and free rank,
and exact specialization length over a complete discrete valuation ring $(\mathcal{O}, \varpi)$,
proved strictly from standard Lean axioms:

1. **Distinguished Polynomials over a Complete DVR**:
   characterizes distinguished polynomials
   $P(T) = T^{\lambda} + a_{\lambda - 1} T^{\lambda - 1} + \dots + a_{0} \in \mathcal{O}[T]$
   ($a_{i} \in \mathfrak{m}_{\mathcal{O}}$), establishes explicit finite-sum expansions and
   residue reduction $P \bmod \mathfrak{m}_{\mathcal{O}} = T^{\lambda}$, and proves closure
   under multiplication, powers, linear factors $T - t_{0}$ ($t_{0} \in
   \mathfrak{m}_{\mathcal{O}}$), and cyclotomic layers $(1 + T)^{\ell^{n}} - 1$.
2. **Canonical $(\mu, \lambda)$-Invariants and Weierstrass Division & Preparation**:
   defines the uniformizer-independent invariants $\mu(f), \lambda(f) \in \mathbb{N}_{\infty}$
   (`weierPrepMuVal`, `weierPrepLambdaVal`), proves Weierstrass division $f = q \cdot P + r$
   ($\deg r < \lambda$) with uniqueness, proves unique factorization
   $f = \varpi^{\mu} \cdot P(T) \cdot u(T)$ for every nonzero $f \in \mathcal{O}\llbracket T
   \rrbracket$, establishes exact additivity of $\mu$ and $\lambda$ under multiplication, and
   classifies all prime elements of $\mathcal{O}\llbracket T \rrbracket$.
3. **$\mathcal{O}$-Module Finiteness, Free Rank $\lambda$, and Exact Specialization Length**:
   constructs an explicit $\mathcal{O}$-basis of cardinality $\lambda$ for
   $\mathcal{O}\llbracket T \rrbracket / (P(T))$, defines the algebraic evaluation homomorphism
   $\mathrm{ev}_{t_{0}} : \mathcal{O}\llbracket T \rrbracket \to_{\mathcal{O}} \mathcal{O}$ at
   every $t_{0} \in \mathfrak{m}_{\mathcal{O}}$ via Weierstrass division by $T - t_{0}$, and proves
   the exact length identity
   $\mathrm{length}_{\mathcal{O}}(\mathcal{O} / (P(t_{0}))) = v_{\varpi}(P(t_{0})) \in
   \mathbb{N}_{\infty}$.
4. **Zero-Hypothesis Ground Realizations ($\mathbb{Z}_{11}\llbracket T \rrbracket$) and Sharpness**:
   verifies concrete factorizations for $(\mu, \lambda) \in \{(0, 1), (0, 2), (1, 1), (1, 2)\}$
   over $\mathbb{Z}_{11}\llbracket T \rrbracket$ together with a 4-way sharpness suite.

## References

* N. Bourbaki, *Commutative Algebra*, Chapters 1–7, Springer, 1989, Chapter VII, §3–§4.
* S. Lang, *Cyclotomic Fields I and II*, 2nd ed., GTM **121**, Springer, 1990, Chapter 5.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  **323**, Springer, 2008, Chapter V, §3.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapter 7, §§7.1–7.2.
-/

public section

noncomputable section

open IsDiscreteValuationRing IsLocalRing Polynomial PowerSeries
open scoped BigOperators Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Distinguished Polynomials over a Complete DVR -/

section DistinguishedPolynomials

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- **Distinguished Polynomial Characterization**:
a polynomial $P \in \mathcal{O}[T]$ is distinguished at $\mathfrak{m}_{\mathcal{O}}$ if and only if
$P$ is monic and every coefficient of degree strictly less than $\deg P$ lies in
$\mathfrak{m}_{\mathcal{O}}$. -/
theorem weierPrep_isDistinguished_iff (P : 𝒪[X]) :
    P.IsDistinguishedAt (maximalIdeal 𝒪) ↔
      P.Monic ∧ ∀ i < P.natDegree, P.coeff i ∈ maximalIdeal 𝒪 := by
  constructor
  · intro hP
    exact ⟨hP.monic, fun i hi ↦ hP.mem hi⟩
  · rintro ⟨hm, hmem⟩
    exact ⟨⟨fun hi ↦ hmem _ hi⟩, hm⟩

/-- **Uniformizer Divisibility Characterization of Distinguished Polynomials**:
for any uniformizer $\varpi$ of $\mathcal{O}$, $P \in \mathcal{O}[T]$ is distinguished if and only
if $P$ is monic and $\varpi$ divides every lower coefficient $a_{i}$ ($i < \deg P$). -/
theorem weierPrep_isDistinguished_iff_uniformizer {ϖ : 𝒪} (hϖ : Irreducible ϖ) (P : 𝒪[X]) :
    P.IsDistinguishedAt (maximalIdeal 𝒪) ↔
      P.Monic ∧ ∀ i < P.natDegree, ϖ ∣ P.coeff i := by
  rw [weierPrep_isDistinguished_iff, hϖ.maximalIdeal_eq]
  simp only [Ideal.mem_span_singleton]

/-- **Explicit Expansion and Residue Reduction of Distinguished Polynomials**:
every distinguished polynomial $P$ of degree $\lambda = \mathrm{natDegree}(P)$ has the expansion
$P(T) = T^{\lambda} + \sum_{i < \lambda} a_{i} T^{i}$ with $a_{i} \in \mathfrak{m}_{\mathcal{O}}$,
reduces to $T^{\lambda}$ in $\kappa(\mathcal{O})[T]$, and satisfies $P(t_{0}) \in
\mathfrak{m}_{\mathcal{O}}$ for every $t_{0} \in \mathfrak{m}_{\mathcal{O}}$ when
$\lambda \ge 1$. -/
theorem weierPrep_isDistinguished_expansion {P : 𝒪[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) :
    P = Polynomial.X ^ P.natDegree +
        ∑ i ∈ Finset.range P.natDegree, Polynomial.C (P.coeff i) * Polynomial.X ^ i ∧
      (∀ i < P.natDegree, P.coeff i ∈ maximalIdeal 𝒪) ∧
      P.map (IsLocalRing.residue 𝒪) = Polynomial.X ^ P.natDegree ∧
      (∀ t₀ ∈ maximalIdeal 𝒪, 0 < P.natDegree → P.eval t₀ ∈ maximalIdeal 𝒪) := by
  have hmap : P.map (IsLocalRing.residue 𝒪) = Polynomial.X ^ P.natDegree := hP.map_eq_X_pow
  refine ⟨?_, fun i hi ↦ hP.mem hi, hmap, ?_⟩
  · ext k
    have hsum : (∑ i ∈ Finset.range P.natDegree,
          Polynomial.C (P.coeff i) * Polynomial.X ^ i).coeff k =
        ∑ i ∈ Finset.range P.natDegree,
          (Polynomial.C (P.coeff i) * Polynomial.X ^ i).coeff k :=
      map_sum (Polynomial.lcoeff 𝒪 k) _ _
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < P.natDegree
    · rw [ite_eq_right (ne_of_lt hk), zero_add, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        exact ite_eq_right hbk.symm
      · intro hk'
        exact absurd (Finset.mem_range.mpr hk) hk'
    · have hkge : P.natDegree ≤ k := le_of_not_gt hk
      rw [Finset.sum_eq_zero]
      · rw [add_zero]
        by_cases hke : k = P.natDegree
        · subst hke
          rw [ite_eq_left rfl, hP.monic.coeff_natDegree]
        · rw [ite_eq_right hke,
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hkge (Ne.symm hke))]
      · intro b hb
        exact ite_eq_right (ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hb) hkge))
  · intro t₀ ht₀ hpos
    rw [← IsLocalRing.residue_eq_zero_iff]
    have hev : IsLocalRing.residue 𝒪 (P.eval t₀) =
        (P.map (IsLocalRing.residue 𝒪)).eval (IsLocalRing.residue 𝒪 t₀) := by
      simp
    rw [hev, hmap, Polynomial.eval_pow, Polynomial.eval_X,
      (IsLocalRing.residue_eq_zero_iff t₀).mpr ht₀, zero_pow (Nat.pos_iff_ne_zero.mp hpos)]

/-- **Constructors and Closure Properties of Distinguished Polynomials**:
$1$, $T$, linear factors $T - t_{0}$ ($t_{0} \in \mathfrak{m}_{\mathcal{O}}$), products, powers,
and cyclotomic layer polynomials $\omega_{n}(T) = (1 + T)^{\ell^{n}} - 1$ (for prime $\ell \in
\mathfrak{m}_{\mathcal{O}}$) are all distinguished, with exact degree formulas. -/
theorem weierPrep_isDistinguished_constructors :
    (1 : 𝒪[X]).IsDistinguishedAt (maximalIdeal 𝒪) ∧
      (Polynomial.X : 𝒪[X]).IsDistinguishedAt (maximalIdeal 𝒪) ∧
      (∀ t₀ ∈ maximalIdeal 𝒪,
        (Polynomial.X - Polynomial.C t₀).IsDistinguishedAt (maximalIdeal 𝒪) ∧
          (Polynomial.X - Polynomial.C t₀).natDegree = 1) ∧
      (∀ P Q : 𝒪[X], P.IsDistinguishedAt (maximalIdeal 𝒪) →
        Q.IsDistinguishedAt (maximalIdeal 𝒪) →
        (P * Q).IsDistinguishedAt (maximalIdeal 𝒪) ∧
          (P * Q).natDegree = P.natDegree + Q.natDegree) ∧
      (∀ (P : 𝒪[X]) (k : ℕ), P.IsDistinguishedAt (maximalIdeal 𝒪) →
        (P ^ k).IsDistinguishedAt (maximalIdeal 𝒪) ∧
          (P ^ k).natDegree = k * P.natDegree) ∧
      (∀ (ℓ n : ℕ), ℓ.Prime → (ℓ : 𝒪) ∈ maximalIdeal 𝒪 →
        (((1 : 𝒪[X]) + Polynomial.X) ^ (ℓ ^ n) - 1).IsDistinguishedAt (maximalIdeal 𝒪) ∧
          (((1 : 𝒪[X]) + Polynomial.X) ^ (ℓ ^ n) - 1).natDegree = ℓ ^ n) := by
  have h1 : (1 : 𝒪[X]).IsDistinguishedAt (maximalIdeal 𝒪) := by
    rw [weierPrep_isDistinguished_iff]
    exact ⟨Polynomial.monic_one, fun i hi ↦ by simp at hi⟩
  have hX : (Polynomial.X : 𝒪[X]).IsDistinguishedAt (maximalIdeal 𝒪) := by
    rw [weierPrep_isDistinguished_iff]
    refine ⟨Polynomial.monic_X, fun i hi ↦ ?_⟩
    rw [Polynomial.natDegree_X, Nat.lt_one_iff] at hi
    subst hi
    simp
  refine ⟨h1, hX, ?_, ?_, ?_, ?_⟩
  · intro t₀ ht₀
    have hdeg : (Polynomial.X - Polynomial.C t₀).natDegree = 1 := Polynomial.natDegree_X_sub_C t₀
    refine ⟨(weierPrep_isDistinguished_iff _).mpr ⟨Polynomial.monic_X_sub_C t₀, fun i hi ↦ ?_⟩,
      hdeg⟩
    rw [hdeg, Nat.lt_one_iff] at hi
    subst hi
    simpa [Polynomial.coeff_sub] using (maximalIdeal 𝒪).neg_mem ht₀
  · intro P Q hP hQ
    exact ⟨hP.mul hQ, hP.monic.natDegree_mul hQ.monic⟩
  · intro P k hP
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ]
      refine ⟨ih.1.mul hP, ?_⟩
      rw [ih.1.monic.natDegree_mul hP.monic, ih.2]
      ring
  · intro ℓ n hℓ hℓm
    have hpos : 0 < ℓ ^ n := pow_pos hℓ.pos n
    have hmon1 : ((1 : 𝒪[X]) + Polynomial.X).Monic := by
      simpa [add_comm] using Polynomial.monic_X_add_C (1 : 𝒪)
    have hdeg1 : ((1 : 𝒪[X]) + Polynomial.X).natDegree = 1 := by simp
    have hpow_mon : (((1 : 𝒪[X]) + Polynomial.X) ^ (ℓ ^ n)).Monic := hmon1.pow (ℓ ^ n)
    have hpow_deg : (((1 : 𝒪[X]) + Polynomial.X) ^ (ℓ ^ n)).natDegree = ℓ ^ n := by
      rw [hmon1.natDegree_pow, hdeg1, mul_one]
    have hlt_deg : (1 : 𝒪[X]).degree < (((1 : 𝒪[X]) + Polynomial.X) ^ (ℓ ^ n)).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hpow_mon.ne_zero, hpow_deg]
      exact WithBot.coe_lt_coe.mpr hpos
    have hmon : (((1 : 𝒪[X]) + Polynomial.X) ^ (ℓ ^ n) - 1).Monic :=
      hpow_mon.sub_of_left hlt_deg
    have hdeg : (((1 : 𝒪[X]) + Polynomial.X) ^ (ℓ ^ n) - 1).natDegree = ℓ ^ n := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact hpow_deg
      · rw [Polynomial.natDegree_one, hpow_deg]
        exact hpos
    refine ⟨(weierPrep_isDistinguished_iff _).mpr ⟨hmon, fun i hi ↦ ?_⟩, hdeg⟩
    rw [hdeg] at hi
    rw [← IsLocalRing.residue_eq_zero_iff]
    have _ : Fact ℓ.Prime := ⟨hℓ⟩
    have _ : CharP (IsLocalRing.ResidueField 𝒪) ℓ :=
      (CharP.charP_iff_prime_eq_zero hℓ).mpr (by
        have h0 : IsLocalRing.residue 𝒪 (ℓ : 𝒪) = 0 :=
          (IsLocalRing.residue_eq_zero_iff (ℓ : 𝒪)).mpr hℓm
        simpa using h0)
    have hmap_eq : (((1 : 𝒪[X]) + Polynomial.X) ^ (ℓ ^ n) - 1).map (IsLocalRing.residue 𝒪) =
        Polynomial.X ^ (ℓ ^ n) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_X, add_pow_char_pow, one_pow, add_sub_cancel_left]
    have hc := congr_arg (fun q : (IsLocalRing.ResidueField 𝒪)[X] ↦ q.coeff i) hmap_eq
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow, ite_eq_right (ne_of_lt hi)] at hc
    exact hc

private lemma weierPrep_eq_X_pow_of_monic_associated {K : Type*} [Field K] {q : K[X]} {k : ℕ}
    (hq : q.Monic) (hass : Associated q (Polynomial.X ^ k)) : q = Polynomial.X ^ k := by
  obtain ⟨u, hu⟩ := hass
  have hlc := congr_arg Polynomial.leadingCoeff hu
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff, one_mul,
    (Polynomial.monic_X_pow k).leadingCoeff] at hlc
  have hu_deg : (u : K[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu1 : (u : K[X]) = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg]
    have hcu : (u : K[X]).coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hu_deg] using hlc
    rw [hcu, map_one]
  rw [hu1, mul_one] at hu
  exact hu

/-- **Distinguished Factors of a Distinguished Polynomial**:
if $P = A \cdot B$ in $\mathcal{O}[T]$ with $P$ distinguished and $A, B$ monic, then both $A$ and
$B$ are distinguished. -/
theorem weierPrep_isDistinguished_of_mul_monic {P A B : 𝒪[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) (hA : A.Monic) (hB : B.Monic) (hAB : P = A * B) :
    A.IsDistinguishedAt (maximalIdeal 𝒪) ∧ B.IsDistinguishedAt (maximalIdeal 𝒪) := by
  have hmap : A.map (IsLocalRing.residue 𝒪) * B.map (IsLocalRing.residue 𝒪) =
      Polynomial.X ^ P.natDegree := by
    rw [← Polynomial.map_mul, ← hAB]
    exact (weierPrep_isDistinguished_expansion hP).2.2.1
  have hdvdA : A.map (IsLocalRing.residue 𝒪) ∣ Polynomial.X ^ P.natDegree := ⟨_, hmap.symm⟩
  have hdvdB : B.map (IsLocalRing.residue 𝒪) ∣ Polynomial.X ^ P.natDegree :=
    ⟨_, by rw [mul_comm]; exact hmap.symm⟩
  obtain ⟨kA, _, hAk⟩ := (dvd_prime_pow Polynomial.prime_X P.natDegree).mp hdvdA
  obtain ⟨kB, _, hBk⟩ := (dvd_prime_pow Polynomial.prime_X P.natDegree).mp hdvdB
  have hAeq : A.map (IsLocalRing.residue 𝒪) = Polynomial.X ^ kA :=
    weierPrep_eq_X_pow_of_monic_associated (hA.map _) hAk
  have hBeq : B.map (IsLocalRing.residue 𝒪) = Polynomial.X ^ kB :=
    weierPrep_eq_X_pow_of_monic_associated (hB.map _) hBk
  have hkA : A.natDegree = kA := by
    rw [← hA.natDegree_map (IsLocalRing.residue 𝒪), hAeq, Polynomial.natDegree_X_pow]
  have hkB : B.natDegree = kB := by
    rw [← hB.natDegree_map (IsLocalRing.residue 𝒪), hBeq, Polynomial.natDegree_X_pow]
  refine ⟨(weierPrep_isDistinguished_iff A).mpr ⟨hA, fun i hi ↦ ?_⟩,
    (weierPrep_isDistinguished_iff B).mpr ⟨hB, fun i hi ↦ ?_⟩⟩
  · rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map, hAeq, Polynomial.coeff_X_pow,
      ite_eq_right (ne_of_lt (hkA ▸ hi))]
  · rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map, hBeq, Polynomial.coeff_X_pow,
      ite_eq_right (ne_of_lt (hkB ▸ hi))]

end DistinguishedPolynomials

/-! ### 2. Canonical $(\mu, \lambda)$-Invariants in $\mathcal{O}\llbracket T \rrbracket$ -/

section CanonicalInvariants

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- The canonical **$\mu$-invariant** (content valuation) of a formal power series
$f \in \mathcal{O}\llbracket T \rrbracket$, defined as the infimum in $\mathbb{N}_{\infty}$ of
the DVR additive valuations of its coefficients:
$\mu(f) = \inf_{n \ge 0} v_{\varpi}(a_{n})$. Equals $\top$ if and only if $f = 0$. -/
@[expose]
def weierPrepMuVal (f : 𝒪⟦X⟧) : ℕ∞ :=
  ⨅ n : ℕ, addVal 𝒪 (PowerSeries.coeff n f)

/-- The canonical **$\lambda$-invariant** (Weierstrass degree) of a formal power series
$f \in \mathcal{O}\llbracket T \rrbracket$, defined in $\mathbb{N}_{\infty}$ as the smallest index
$n \in \mathbb{N}$ attaining the minimal nonzero coefficient valuation $\mu(f)$. Equals $\top$ if
and only if $f = 0$. -/
@[expose]
def weierPrepLambdaVal (f : 𝒪⟦X⟧) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : addVal 𝒪 (PowerSeries.coeff n f) = weierPrepMuVal f ∧
    PowerSeries.coeff n f ≠ 0), (n : ℕ∞)

/-- The $\mu$-invariant of the zero power series is $\top$. -/
@[simp]
theorem weierPrep_muVal_zero : weierPrepMuVal (0 : 𝒪⟦X⟧) = ⊤ := by
  simp [weierPrepMuVal]

/-- The $\lambda$-invariant of the zero power series is $\top$. -/
@[simp]
theorem weierPrep_lambdaVal_zero : weierPrepLambdaVal (0 : 𝒪⟦X⟧) = ⊤ := by
  simp [weierPrepLambdaVal]

/-- **Finiteness Characterization of $\mu(f)$**:
$\mu(f) = \top$ if and only if $f = 0$, and $\mu(f) = 0$ if and only if $f \bmod
\mathfrak{m}_{\mathcal{O}} \ne 0$. -/
theorem weierPrep_muVal_eq_top_and_zero_iff (f : 𝒪⟦X⟧) :
    (weierPrepMuVal f = ⊤ ↔ f = 0) ∧
      (weierPrepMuVal f = 0 ↔ f.map (IsLocalRing.residue 𝒪) ≠ 0) := by
  constructor
  · constructor
    · intro htop
      ext n
      have hn : addVal 𝒪 (PowerSeries.coeff n f) = ⊤ :=
        top_unique (htop ▸ iInf_le (fun k ↦ addVal 𝒪 (PowerSeries.coeff k f)) n)
      exact addVal_eq_top_iff.mp hn
    · rintro rfl
      simp [weierPrepMuVal]
  · constructor
    · intro h0 hmap
      have hge1 : (1 : ℕ∞) ≤ weierPrepMuVal f := by
        refine le_iInf fun n ↦ ?_
        have hmem : PowerSeries.coeff n f ∈ maximalIdeal 𝒪 := by
          rw [← IsLocalRing.residue_eq_zero_iff, ← PowerSeries.coeff_map, hmap, map_zero]
        have hnu : ¬ IsUnit (PowerSeries.coeff n f) :=
          mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem)
        have hne0 : addVal 𝒪 (PowerSeries.coeff n f) ≠ 0 := by
          rwa [ne_eq, addVal_eq_zero_iff]
        exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
      rw [h0] at hge1
      exact absurd hge1 (by decide)
    · intro hmap
      have hex : ∃ n : ℕ, PowerSeries.coeff n (f.map (IsLocalRing.residue 𝒪)) ≠ 0 :=
        PowerSeries.exists_coeff_ne_zero_iff_ne_zero.mpr hmap
      obtain ⟨n, hn⟩ := hex
      have hu : IsUnit (PowerSeries.coeff n f) := by
        rw [PowerSeries.coeff_map, ne_eq, IsLocalRing.residue_eq_zero_iff] at hn
        exact IsLocalRing.notMem_maximalIdeal.mp hn
      refine le_antisymm ?_ zero_le
      calc weierPrepMuVal f ≤ addVal 𝒪 (PowerSeries.coeff n f) :=
            iInf_le (fun k ↦ addVal 𝒪 (PowerSeries.coeff k f)) n
        _ = 0 := addVal_eq_zero_iff.mpr hu

private lemma weierPrep_exists_mu_nat {f : 𝒪⟦X⟧} (hf : f ≠ 0) :
    ∃ μ : ℕ, weierPrepMuVal f = μ ∧ (∀ n, (μ : ℕ∞) ≤ addVal 𝒪 (PowerSeries.coeff n f)) ∧
      ∃ n, addVal 𝒪 (PowerSeries.coeff n f) = μ ∧ PowerSeries.coeff n f ≠ 0 := by
  have hne : weierPrepMuVal f ≠ ⊤ := mt (weierPrep_muVal_eq_top_and_zero_iff f).1.mp hf
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.mp hne
  have hμ' : weierPrepMuVal f = μ := hμ.symm
  refine ⟨μ, hμ', fun n ↦ hμ' ▸ iInf_le (fun k ↦ addVal 𝒪 (PowerSeries.coeff k f)) n, ?_⟩
  by_contra hno
  push Not at hno
  have hle : ((μ + 1 : ℕ) : ℕ∞) ≤ weierPrepMuVal f := by
    refine le_iInf fun n ↦ ?_
    have hge : (μ : ℕ∞) ≤ addVal 𝒪 (PowerSeries.coeff n f) :=
      hμ' ▸ iInf_le (fun k ↦ addVal 𝒪 (PowerSeries.coeff k f)) n
    have hne_eq : addVal 𝒪 (PowerSeries.coeff n f) ≠ μ := by
      intro heq
      have h0 : PowerSeries.coeff n f = 0 := hno n heq
      rw [h0, addVal_zero] at heq
      exact ENat.top_ne_natCast μ heq
    have hlt : (μ : ℕ∞) < addVal 𝒪 (PowerSeries.coeff n f) :=
      lt_of_le_of_ne hge hne_eq.symm
    cases hv : addVal 𝒪 (PowerSeries.coeff n f) with
    | top => exact le_top
    | coe v =>
      rw [hv] at hlt
      have hlt' : μ < v := by exact_mod_cast hlt
      exact_mod_cast Nat.succ_le_of_lt hlt'
  rw [hμ'] at hle
  have hle' : μ + 1 ≤ μ := by exact_mod_cast hle
  omega

/-- **Canonical Primitive Factorization**:
for every uniformizer $\varpi$ of $\mathcal{O}$ and every nonzero $f \in \mathcal{O}\llbracket T
\rrbracket$, there exist unique $\mu \in \mathbb{N}$ and primitive $f_{0} \in \mathcal{O}\llbracket
T \rrbracket$ ($f_{0} \bmod \mathfrak{m}_{\mathcal{O}} \ne 0$) such that
$f = C(\varpi^{\mu}) \cdot f_{0}$; moreover $\mu(f) = \mu$ and
$\lambda(f) = \mathrm{order}(f_{0} \bmod \mathfrak{m}_{\mathcal{O}}) < \top$. -/
theorem weierPrep_exists_primPart {ϖ : 𝒪} (hϖ : Irreducible ϖ) {f : 𝒪⟦X⟧} (hf : f ≠ 0) :
    ∃ (μ : ℕ) (f₀ : 𝒪⟦X⟧),
      f₀.map (IsLocalRing.residue 𝒪) ≠ 0 ∧
      f = PowerSeries.C (ϖ ^ μ) * f₀ ∧
      weierPrepMuVal f = μ ∧
      weierPrepLambdaVal f = (f₀.map (IsLocalRing.residue 𝒪)).order ∧
      (∀ (μ' : ℕ) (f₀' : 𝒪⟦X⟧),
        f₀'.map (IsLocalRing.residue 𝒪) ≠ 0 →
        f = PowerSeries.C (ϖ ^ μ') * f₀' → μ' = μ ∧ f₀' = f₀) := by
  obtain ⟨μ, hμ, hall, n₀, hn₀, _⟩ := weierPrep_exists_mu_nat hf
  have hdvd : ∀ n : ℕ, ϖ ^ μ ∣ PowerSeries.coeff n f := fun n ↦ by
    rw [← addVal_le_iff_dvd, hϖ.addVal_pow]
    exact hall n
  choose c hc using hdvd
  let f₀ : 𝒪⟦X⟧ := PowerSeries.mk c
  have hfeq : f = PowerSeries.C (ϖ ^ μ) * f₀ := by
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact hc n
  have hf₀_coeff : ∀ n : ℕ, addVal 𝒪 (PowerSeries.coeff n f) =
      (μ : ℕ∞) + addVal 𝒪 (PowerSeries.coeff n f₀) := fun n ↦ by
    rw [hfeq, PowerSeries.coeff_C_mul, AddValuation.map_mul, hϖ.addVal_pow]
  have hf₀_prim : f₀.map (IsLocalRing.residue 𝒪) ≠ 0 := by
    intro hzero
    have hmem : PowerSeries.coeff n₀ f₀ ∈ maximalIdeal 𝒪 := by
      rw [← IsLocalRing.residue_eq_zero_iff, ← PowerSeries.coeff_map, hzero, map_zero]
    have hpos : (1 : ℕ∞) ≤ addVal 𝒪 (PowerSeries.coeff n₀ f₀) := by
      refine Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ?_)
      rw [ne_eq, addVal_eq_zero_iff]
      exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem)
    have hcalc := hf₀_coeff n₀
    rw [hn₀] at hcalc
    have hge : (μ : ℕ∞) + 1 ≤ (μ : ℕ∞) := by
      calc (μ : ℕ∞) + 1 ≤ (μ : ℕ∞) + addVal 𝒪 (PowerSeries.coeff n₀ f₀) := by gcongr
        _ = (μ : ℕ∞) := hcalc.symm
    have hge' : μ + 1 ≤ μ := by exact_mod_cast hge
    omega
  have hlam : weierPrepLambdaVal f = (f₀.map (IsLocalRing.residue 𝒪)).order := by
    set d := (f₀.map (IsLocalRing.residue 𝒪)).order.toNat
    have hd_coe : (d : ℕ∞) = (f₀.map (IsLocalRing.residue 𝒪)).order :=
      PowerSeries.coe_toNat_order hf₀_prim
    rw [← hd_coe]
    refine le_antisymm ?_ ?_
    · have hcd : PowerSeries.coeff d (f₀.map (IsLocalRing.residue 𝒪)) ≠ 0 :=
        PowerSeries.coeff_order hf₀_prim
      have hu : IsUnit (PowerSeries.coeff d f₀) := by
        rw [PowerSeries.coeff_map, ne_eq, IsLocalRing.residue_eq_zero_iff] at hcd
        exact IsLocalRing.notMem_maximalIdeal.mp hcd
      have hvd : addVal 𝒪 (PowerSeries.coeff d f) = weierPrepMuVal f := by
        rw [hf₀_coeff d, addVal_eq_zero_iff.mpr hu, add_zero, hμ]
      have hne_d : PowerSeries.coeff d f ≠ 0 := by
        intro h0
        rw [h0, addVal_zero, hμ] at hvd
        exact ENat.top_ne_natCast μ hvd
      exact iInf₂_le d ⟨hvd, hne_d⟩
    · refine le_iInf₂ fun k hk ↦ ?_
      have hvk : addVal 𝒪 (PowerSeries.coeff k f₀) = 0 := by
        have h1 := hf₀_coeff k
        rw [hk.1, hμ] at h1
        cases hv : addVal 𝒪 (PowerSeries.coeff k f₀) with
        | top =>
          rw [hv, add_top] at h1
          exact absurd h1.symm (ENat.top_ne_natCast μ)
        | coe v =>
          rw [hv] at h1
          have h1' : μ = μ + v := by exact_mod_cast h1
          have hv0 : v = 0 := by omega
          simp [hv0]
      have hu : IsUnit (PowerSeries.coeff k f₀) := addVal_eq_zero_iff.mp hvk
      have hne_res : PowerSeries.coeff k (f₀.map (IsLocalRing.residue 𝒪)) ≠ 0 := by
        rw [PowerSeries.coeff_map, ne_eq, IsLocalRing.residue_eq_zero_iff]
        exact IsLocalRing.notMem_maximalIdeal.mpr hu
      rw [hd_coe]
      exact PowerSeries.order_le k hne_res
  refine ⟨μ, f₀, hf₀_prim, hfeq, hμ, hlam, ?_⟩
  intro μ' f₀' hf₀'_prim hfeq'
  have hμ'_eq : weierPrepMuVal f = μ' := by
    refine le_antisymm ?_ ?_
    · obtain ⟨k, hk⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.mpr hf₀'_prim
      have hu : IsUnit (PowerSeries.coeff k f₀') := by
        rw [PowerSeries.coeff_map, ne_eq, IsLocalRing.residue_eq_zero_iff] at hk
        exact IsLocalRing.notMem_maximalIdeal.mp hk
      calc weierPrepMuVal f ≤ addVal 𝒪 (PowerSeries.coeff k f) :=
            iInf_le (fun n ↦ addVal 𝒪 (PowerSeries.coeff n f)) k
        _ = (μ' : ℕ∞) + addVal 𝒪 (PowerSeries.coeff k f₀') := by
            rw [hfeq', PowerSeries.coeff_C_mul, AddValuation.map_mul, hϖ.addVal_pow]
        _ = μ' := by rw [addVal_eq_zero_iff.mpr hu, add_zero]
    · refine le_iInf fun k ↦ ?_
      rw [hfeq', PowerSeries.coeff_C_mul, AddValuation.map_mul, hϖ.addVal_pow]
      exact le_self_add
  have hμ_eq : μ' = μ := by
    have : (μ' : ℕ∞) = (μ : ℕ∞) := hμ'_eq.symm.trans hμ
    exact_mod_cast this
  subst hμ_eq
  have hCne : PowerSeries.C (ϖ ^ μ') ≠ (0 : 𝒪⟦X⟧) := by
    intro h0
    have := congr_arg PowerSeries.constantCoeff h0
    simp [pow_ne_zero _ hϖ.ne_zero] at this
  exact ⟨rfl, mul_left_cancel₀ hCne (hfeq'.symm.trans hfeq)⟩

/-- **$\lambda$-Finiteness, Unit Criterion, and Basic Invariants**:
$\lambda(f) = \top \iff f = 0$; $f$ is a unit in $\mathcal{O}\llbracket T \rrbracket$ if and only
if $\mu(f) = 0$ and $\lambda(f) = 0$; for any uniformizer $\varpi$,
$\mu(C(\varpi^{k})) = k$ and $\lambda(C(\varpi^{k})) = 0$; and for any distinguished polynomial $P$,
$\mu(P) = 0$ and $\lambda(P) = \mathrm{natDegree}(P)$. -/
theorem weierPrep_invariants_basic {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    (∀ f : 𝒪⟦X⟧, weierPrepLambdaVal f = ⊤ ↔ f = 0) ∧
      (∀ f : 𝒪⟦X⟧, IsUnit f ↔ weierPrepMuVal f = 0 ∧ weierPrepLambdaVal f = 0) ∧
      (∀ k : ℕ, weierPrepMuVal (PowerSeries.C (ϖ ^ k)) = k ∧
        weierPrepLambdaVal (PowerSeries.C (ϖ ^ k)) = 0) ∧
      (∀ P : 𝒪[X], P.IsDistinguishedAt (maximalIdeal 𝒪) →
        weierPrepMuVal (P : 𝒪⟦X⟧) = 0 ∧ weierPrepLambdaVal (P : 𝒪⟦X⟧) = P.natDegree) := by
  have hlam_top : ∀ f : 𝒪⟦X⟧, weierPrepLambdaVal f = ⊤ ↔ f = 0 := fun f ↦ by
    constructor
    · intro htop
      by_contra hf
      obtain ⟨_, f₀, hf₀, _, _, hlam, _⟩ := weierPrep_exists_primPart hϖ hf
      rw [hlam] at htop
      exact hf₀ (PowerSeries.order_eq_top.mp htop)
    · rintro rfl
      simp [weierPrepLambdaVal]
  have hunit : ∀ f : 𝒪⟦X⟧, IsUnit f ↔ weierPrepMuVal f = 0 ∧ weierPrepLambdaVal f = 0 := by
    intro f
    constructor
    · intro hu
      have hf : f ≠ 0 := hu.ne_zero
      have h0 : IsUnit (PowerSeries.constantCoeff f) := PowerSeries.isUnit_iff_constantCoeff.mp hu
      have hmap : f.map (IsLocalRing.residue 𝒪) ≠ 0 := by
        intro hz
        have hc := congr_arg (PowerSeries.coeff 0) hz
        rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, map_zero,
          IsLocalRing.residue_eq_zero_iff] at hc
        exact IsLocalRing.notMem_maximalIdeal.mpr h0 hc
      have hμ0 : weierPrepMuVal f = 0 := (weierPrep_muVal_eq_top_and_zero_iff f).2.mpr hmap
      obtain ⟨_, _, _, _, _, hlam, huniq⟩ := weierPrep_exists_primPart hϖ hf
      have hf₀_eq := (huniq 0 f hmap (by simp)).2
      rw [hlam, ← hf₀_eq]
      exact ⟨hμ0, PowerSeries.order_zero_of_isUnit (hu.map _)⟩
    · rintro ⟨hμ0, hlam0⟩
      have hf : f ≠ 0 := by
        intro h0
        rw [h0, (weierPrep_muVal_eq_top_and_zero_iff 0).1.mpr rfl] at hμ0
        exact ENat.top_ne_zero hμ0
      obtain ⟨μ, f₀, hf₀, heq, hμ, hlam, _⟩ := weierPrep_exists_primPart hϖ hf
      have hμz : μ = 0 := by
        have : (μ : ℕ∞) = 0 := hμ.symm.trans hμ0
        exact_mod_cast this
      subst hμz
      simp only [pow_zero, map_one, one_mul] at heq
      rw [hlam] at hlam0
      have hc0 : PowerSeries.coeff 0 (f₀.map (IsLocalRing.residue 𝒪)) ≠ 0 := by
        simpa [hlam0] using PowerSeries.coeff_order hf₀
      rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, ne_eq,
        IsLocalRing.residue_eq_zero_iff] at hc0
      rw [heq]
      exact PowerSeries.isUnit_iff_constantCoeff.mpr (IsLocalRing.notMem_maximalIdeal.mp hc0)
  refine ⟨hlam_top, hunit, ?_, ?_⟩
  · intro k
    have hne : PowerSeries.C (ϖ ^ k) ≠ (0 : 𝒪⟦X⟧) := by
      intro h0
      have := congr_arg PowerSeries.constantCoeff h0
      simp [pow_ne_zero k hϖ.ne_zero] at this
    obtain ⟨_, _, _, _, hμ, hlam, huniq⟩ := weierPrep_exists_primPart hϖ hne
    have h1prim : (1 : 𝒪⟦X⟧).map (IsLocalRing.residue 𝒪) ≠ 0 := by simp
    obtain ⟨hkμ, h1f₀⟩ := huniq k 1 h1prim (by simp)
    rw [hμ, ← hkμ, hlam, ← h1f₀, map_one, PowerSeries.order_one]
    exact ⟨rfl, rfl⟩
  · intro P hP
    have hPmap : (P : 𝒪⟦X⟧).map (IsLocalRing.residue 𝒪) = PowerSeries.X ^ P.natDegree := by
      rw [← Polynomial.polynomial_map_coe, (weierPrep_isDistinguished_expansion hP).2.2.1]
      simp
    have hPprim : (P : 𝒪⟦X⟧).map (IsLocalRing.residue 𝒪) ≠ 0 := by
      rw [hPmap]
      exact pow_ne_zero _ PowerSeries.X_ne_zero
    have hPne : (P : 𝒪⟦X⟧) ≠ 0 := fun h0 ↦ hPprim (by simp [h0])
    obtain ⟨_, _, _, _, hμ, hlam, huniq⟩ := weierPrep_exists_primPart hϖ hPne
    obtain ⟨h0μ, hPf₀⟩ := huniq 0 (P : 𝒪⟦X⟧) hPprim (by simp)
    rw [hμ, ← h0μ, hlam, ← hPf₀, hPmap, PowerSeries.order_X_pow]
    exact ⟨rfl, rfl⟩

end CanonicalInvariants

/-! ### 3. Weierstrass Division, Unique Factorization, Additivity, and Primes -/

section WeierstrassDivisionAndFactorization

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

/-- **Weierstrass Division by a Distinguished Polynomial**:
for every distinguished polynomial $P \in \mathcal{O}[T]$ of degree $\lambda$ and every
$f \in \mathcal{O}\llbracket T \rrbracket$, there exist unique $q \in \mathcal{O}\llbracket T
\rrbracket$ and $r \in \mathcal{O}[T]$ with $\deg r < \lambda$ such that
$f = q \cdot P + r$. -/
theorem weierPrep_division_distinguished {P : 𝒪[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) (f : 𝒪⟦X⟧) :
    ∃! qr : 𝒪⟦X⟧ × 𝒪[X],
      qr.2.degree < P.natDegree ∧ f = qr.1 * (P : 𝒪⟦X⟧) + (qr.2 : 𝒪⟦X⟧) := by
  have hPmap : (P : 𝒪⟦X⟧).map (IsLocalRing.residue 𝒪) = PowerSeries.X ^ P.natDegree := by
    rw [← Polynomial.polynomial_map_coe, (weierPrep_isDistinguished_expansion hP).2.2.1]
    simp
  have hPprim : (P : 𝒪⟦X⟧).map (IsLocalRing.residue 𝒪) ≠ 0 := by
    rw [hPmap]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  have hord : ((P : 𝒪⟦X⟧).map (IsLocalRing.residue 𝒪)).order.toNat = P.natDegree := by
    rw [hPmap, PowerSeries.order_X_pow, ENat.toNat_natCast]
  obtain ⟨q, r, hdiv⟩ := PowerSeries.exists_isWeierstrassDivision (f := f) hPprim
  refine ⟨(q, r), ⟨hord ▸ hdiv.degree_lt, by rw [hdiv.eq_mul_add, mul_comm]⟩, ?_⟩
  rintro ⟨q', r'⟩ ⟨hdeg', heq'⟩
  have hdiv' : f.IsWeierstrassDivision (P : 𝒪⟦X⟧) q' r' :=
    ⟨hord.symm ▸ hdeg', by rw [heq', mul_comm]⟩
  obtain ⟨hq, hr⟩ := hdiv'.elim hPprim hdiv
  exact Prod.ext hq hr

/-- **Weierstrass Division by a Primitive Power Series**:
for every primitive $g \in \mathcal{O}\llbracket T \rrbracket$ ($\mu(g) = 0$) and every
$f \in \mathcal{O}\llbracket T \rrbracket$, $\lambda(g) < \top$ and there exist unique
$q \in \mathcal{O}\llbracket T \rrbracket$ and $r \in \mathcal{O}[T]$ with
$\deg r < \lambda(g)$ such that $f = q \cdot g + r$. -/
theorem weierPrep_division_primitive {g : 𝒪⟦X⟧} (hg : weierPrepMuVal g = 0) (f : 𝒪⟦X⟧) :
    weierPrepLambdaVal g < ⊤ ∧
      ∃! qr : 𝒪⟦X⟧ × 𝒪[X],
        qr.2.degree < (weierPrepLambdaVal g).toNat ∧ f = qr.1 * g + (qr.2 : 𝒪⟦X⟧) := by
  have hprim : g.map (IsLocalRing.residue 𝒪) ≠ 0 :=
    (weierPrep_muVal_eq_top_and_zero_iff g).2.mp hg
  have hgne : g ≠ 0 := fun h0 ↦ hprim (by simp [h0])
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨_, _, _, _, _, hlam, huniq⟩ := weierPrep_exists_primPart hϖ hgne
  obtain ⟨_, hgg₀⟩ := huniq 0 g hprim (by simp)
  have hlam_eq : weierPrepLambdaVal g = (g.map (IsLocalRing.residue 𝒪)).order := by
    rw [hlam, ← hgg₀]
  have hlt : weierPrepLambdaVal g < ⊤ := by
    rw [hlam_eq]
    exact PowerSeries.order_finite_iff_ne_zero.mpr hprim
  obtain ⟨q, r, hdiv⟩ := PowerSeries.exists_isWeierstrassDivision (f := f) hprim
  refine ⟨hlt, (q, r), ⟨hlam_eq.symm ▸ hdiv.degree_lt, by rw [hdiv.eq_mul_add, mul_comm]⟩, ?_⟩
  rintro ⟨q', r'⟩ ⟨hdeg', heq'⟩
  have hdiv' : f.IsWeierstrassDivision g q' r' :=
    ⟨hlam_eq ▸ hdeg', by rw [heq', mul_comm]⟩
  obtain ⟨hq, hr⟩ := hdiv'.elim hprim hdiv
  exact Prod.ext hq hr

/-- **Weierstrass Preparation and Unique Factorization in $\mathcal{O}\llbracket T \rrbracket$**:
for any uniformizer $\varpi$ of $\mathcal{O}$ and any nonzero $f \in \mathcal{O}\llbracket T
\rrbracket$, there exist unique $\mu \in \mathbb{N}$, distinguished polynomial
$P \in \mathcal{O}[T]$, and unit $u \in \mathcal{O}\llbracket T \rrbracket^{\times}$ such that
$f = C(\varpi^{\mu}) \cdot P(T) \cdot u(T)$; moreover $\mu(f) = \mu$ and
$\lambda(f) = \deg P$. -/
theorem weierPrep_factorization_exists_unique {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    {f : 𝒪⟦X⟧} (hf : f ≠ 0) :
    ∃ (μ : ℕ) (P : 𝒪[X]) (u : 𝒪⟦X⟧ˣ),
      P.IsDistinguishedAt (maximalIdeal 𝒪) ∧
      f = PowerSeries.C (ϖ ^ μ) * (P : 𝒪⟦X⟧) * (u : 𝒪⟦X⟧) ∧
      weierPrepMuVal f = μ ∧
      weierPrepLambdaVal f = P.natDegree ∧
      (∀ (μ' : ℕ) (P' : 𝒪[X]) (u' : 𝒪⟦X⟧ˣ),
        P'.IsDistinguishedAt (maximalIdeal 𝒪) →
        f = PowerSeries.C (ϖ ^ μ') * (P' : 𝒪⟦X⟧) * (u' : 𝒪⟦X⟧) →
        μ' = μ ∧ P' = P ∧ u' = u) := by
  obtain ⟨μ, f₀, hf₀, hfeq, hμ, hlam, huniq⟩ := weierPrep_exists_primPart hϖ hf
  obtain ⟨P, h, hfac⟩ := PowerSeries.exists_isWeierstrassFactorization hf₀
  obtain ⟨u, rfl⟩ := hfac.isUnit
  have hdeg : (P.natDegree : ℕ∞) = (f₀.map (IsLocalRing.residue 𝒪)).order := by
    rw [hfac.natDegree_eq_toNat_order_map, PowerSeries.coe_toNat_order hf₀]
  refine ⟨μ, P, u, hfac.isDistinguishedAt, by rw [hfeq, hfac.eq_mul, mul_assoc],
    hμ, hlam.trans hdeg.symm, ?_⟩
  intro μ' P' u' hP' hfeq'
  have hfac' : ((P' : 𝒪⟦X⟧) * (u' : 𝒪⟦X⟧)).IsWeierstrassFactorization P' (u' : 𝒪⟦X⟧) :=
    ⟨hP', u'.isUnit, rfl⟩
  have hprim' : ((P' : 𝒪⟦X⟧) * (u' : 𝒪⟦X⟧)).map (IsLocalRing.residue 𝒪) ≠ 0 := hfac'.map_ne_zero
  obtain ⟨hμ_eq, hf₀_eq⟩ := huniq μ' ((P' : 𝒪⟦X⟧) * (u' : 𝒪⟦X⟧)) hprim' (by rw [hfeq', mul_assoc])
  have hfac'' : f₀.IsWeierstrassFactorization P' (u' : 𝒪⟦X⟧) := hf₀_eq ▸ hfac'
  obtain ⟨hP_eq, hu_eq⟩ := hfac''.elim hfac
  exact ⟨hμ_eq, hP_eq, Units.ext hu_eq⟩

/-- **Additivity of $\mu$-Invariant and $\lambda$-Invariant under Multiplication**:
for all $f, g \in \mathcal{O}\llbracket T \rrbracket$,
$\mu(f g) = \mu(f) + \mu(g)$ and $\lambda(f g) = \lambda(f) + \lambda(g)$ in $\mathbb{N}_{\infty}$.
Consequently, both invariants are invariant under associates and monotone under divisibility. -/
theorem weierPrep_invariants_mul (f g : 𝒪⟦X⟧) :
    weierPrepMuVal (f * g) = weierPrepMuVal f + weierPrepMuVal g ∧
      weierPrepLambdaVal (f * g) = weierPrepLambdaVal f + weierPrepLambdaVal g := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  by_cases hf : f = 0
  · subst hf
    simp [(weierPrep_muVal_eq_top_and_zero_iff 0).1.mpr rfl,
      (weierPrep_invariants_basic hϖ).1 0 |>.mpr rfl]
  by_cases hg : g = 0
  · subst hg
    simp [(weierPrep_muVal_eq_top_and_zero_iff 0).1.mpr rfl,
      (weierPrep_invariants_basic hϖ).1 0 |>.mpr rfl]
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  obtain ⟨μ₁, P₁, u₁, hP₁, hf_eq, hμ₁, hlam₁, _⟩ := weierPrep_factorization_exists_unique hϖ hf
  obtain ⟨μ₂, P₂, u₂, hP₂, hg_eq, hμ₂, hlam₂, _⟩ := weierPrep_factorization_exists_unique hϖ hg
  obtain ⟨_, _, _, _, _, hμ, hlam, huniq⟩ := weierPrep_factorization_exists_unique hϖ hfg
  have hP12 : (P₁ * P₂).IsDistinguishedAt (maximalIdeal 𝒪) := hP₁.mul hP₂
  have hmul_eq : f * g = PowerSeries.C (ϖ ^ (μ₁ + μ₂)) * ((P₁ * P₂ : 𝒪[X]) : 𝒪⟦X⟧) *
      ((u₁ * u₂ : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) := by
    rw [hf_eq, hg_eq, pow_add, map_mul, Polynomial.coe_mul, Units.val_mul]
    ring
  obtain ⟨hμ_eq, hP_eq, _⟩ := huniq (μ₁ + μ₂) (P₁ * P₂) (u₁ * u₂) hP12 hmul_eq
  constructor
  · rw [hμ, ← hμ_eq, hμ₁, hμ₂, Nat.cast_add]
  · rw [hlam, ← hP_eq, hP₁.monic.natDegree_mul hP₂.monic, hlam₁, hlam₂, Nat.cast_add]

/-- **Power Rules, Associate Invariance, and Divisibility Monotonicity for $(\mu, \lambda)$**:
for all $f, g \in \mathcal{O}\llbracket T \rrbracket$, $\mu(f^{k}) = k \mu(f)$ and
$\lambda(f^{k}) = k \lambda(f)$ for $f \ne 0$; associated elements have equal $(\mu, \lambda)$;
and $f \mid g$ implies $\mu(f) \le \mu(g)$ and $\lambda(f) \le \lambda(g)$. -/
theorem weierPrep_invariants_pow_and_dvd :
    (∀ (f : 𝒪⟦X⟧) (k : ℕ), f ≠ 0 →
      weierPrepMuVal (f ^ k) = k * weierPrepMuVal f ∧
        weierPrepLambdaVal (f ^ k) = k * weierPrepLambdaVal f) ∧
      (∀ f g : 𝒪⟦X⟧, f ∣ g →
        weierPrepMuVal f ≤ weierPrepMuVal g ∧ weierPrepLambdaVal f ≤ weierPrepLambdaVal g) ∧
      (∀ f g : 𝒪⟦X⟧, Associated f g →
        weierPrepMuVal f = weierPrepMuVal g ∧ weierPrepLambdaVal f = weierPrepLambdaVal g) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  have h1 : weierPrepMuVal (1 : 𝒪⟦X⟧) = 0 ∧ weierPrepLambdaVal (1 : 𝒪⟦X⟧) = 0 :=
    ((weierPrep_invariants_basic hϖ).2.1 1).mp isUnit_one
  refine ⟨?_, ?_, ?_⟩
  · intro f k _
    induction k with
    | zero => simp [h1.1, h1.2]
    | succ k ih =>
      rw [pow_succ, (weierPrep_invariants_mul (f ^ k) f).1,
        (weierPrep_invariants_mul (f ^ k) f).2, ih.1, ih.2, Nat.cast_add, Nat.cast_one]
      constructor <;> ring
  · rintro f g ⟨h, rfl⟩
    rw [(weierPrep_invariants_mul f h).1, (weierPrep_invariants_mul f h).2]
    exact ⟨le_self_add, le_self_add⟩
  · rintro f g ⟨u, rfl⟩
    have hu := ((weierPrep_invariants_basic hϖ).2.1 (u : 𝒪⟦X⟧)).mp u.isUnit
    rw [(weierPrep_invariants_mul f u).1, (weierPrep_invariants_mul f u).2, hu.1, hu.2,
      add_zero, add_zero]
    exact ⟨rfl, rfl⟩

/-- **Polynomial Divisibility Rigidity for Distinguished Polynomials**:
for distinguished polynomials $P, Q \in \mathcal{O}[T]$, divisibility $(P) \mid (Q)$ in
$\mathcal{O}\llbracket T \rrbracket$ is equivalent to $P \mid Q$ in $\mathcal{O}[T]$. -/
theorem weierPrep_distinguished_dvd_iff {P Q : 𝒪[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) (hQ : Q.IsDistinguishedAt (maximalIdeal 𝒪)) :
    (P : 𝒪⟦X⟧) ∣ (Q : 𝒪⟦X⟧) ↔ P ∣ Q := by
  constructor
  · rintro ⟨h, hQeq⟩
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
    have hQne : (Q : 𝒪⟦X⟧) ≠ 0 := by
      intro hz
      exact hQ.monic.ne_zero (Polynomial.coe_eq_zero_iff.mp hz)
    have hne : h ≠ 0 := fun h0 ↦ hQne (by simp [hQeq, h0])
    obtain ⟨μh, Ph, uh, hPh, hh_eq, _, _, _⟩ := weierPrep_factorization_exists_unique hϖ hne
    obtain ⟨_, _, _, _, _, _, _, huniq⟩ := weierPrep_factorization_exists_unique hϖ hQne
    have hQ1 : (Q : 𝒪⟦X⟧) = PowerSeries.C (ϖ ^ 0) * (Q : 𝒪⟦X⟧) * ((1 : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) := by
      simp
    have hQ2 : (Q : 𝒪⟦X⟧) = PowerSeries.C (ϖ ^ μh) * ((P * Ph : 𝒪[X]) : 𝒪⟦X⟧) *
        (uh : 𝒪⟦X⟧) := by
      rw [hQeq, hh_eq, Polynomial.coe_mul]
      ring
    obtain ⟨_, hP_eq1, _⟩ := huniq 0 Q 1 hQ hQ1
    obtain ⟨_, hP_eq2, _⟩ := huniq μh (P * Ph) uh (hP.mul hPh) hQ2
    exact ⟨Ph, hP_eq1.trans hP_eq2.symm⟩
  · rintro ⟨R, rfl⟩
    exact ⟨(R : 𝒪⟦X⟧), by rw [Polynomial.coe_mul]⟩

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
private lemma weierPrep_isUnit_poly_of_distinguished_mul_unit {P A B : 𝒪[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) (hAB : P = A * B)
    (huA : IsUnit (A : 𝒪⟦X⟧)) : IsUnit A := by
  have hA0 : IsUnit (A.coeff 0) := by
    simpa [PowerSeries.isUnit_iff_constantCoeff] using huA
  have hAdeg : A.natDegree = 0 := by
    by_contra hne0
    have hlcA : IsUnit A.leadingCoeff := isUnit_of_mul_isUnit_left
      (by rw [← Polynomial.leadingCoeff_mul, ← hAB, hP.monic.leadingCoeff]; exact isUnit_one)
    have hlcB : IsUnit B.leadingCoeff := isUnit_of_mul_isUnit_right
      (by rw [← Polynomial.leadingCoeff_mul, ← hAB, hP.monic.leadingCoeff]; exact isUnit_one)
    obtain ⟨uA, huA'⟩ := hlcA
    obtain ⟨uB, huB'⟩ := hlcB
    let A' : 𝒪[X] := Polynomial.C ((uA⁻¹ : 𝒪ˣ) : 𝒪) * A
    let B' : 𝒪[X] := Polynomial.C ((uB⁻¹ : 𝒪ˣ) : 𝒪) * B
    have hA'm : A'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_C_mul_of_isUnit uA⁻¹.isUnit, ← huA']
      exact Units.inv_mul uA
    have hB'm : B'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_C_mul_of_isUnit uB⁻¹.isUnit, ← huB']
      exact Units.inv_mul uB
    have huAB : (uA : 𝒪) * (uB : 𝒪) = 1 := by
      rw [huA', huB', ← Polynomial.leadingCoeff_mul, ← hAB, hP.monic.leadingCoeff]
    have hinv : ((uA⁻¹ : 𝒪ˣ) : 𝒪) * ((uB⁻¹ : 𝒪ˣ) : 𝒪) = 1 := by
      have h1 : ((uA⁻¹ : 𝒪ˣ) : 𝒪) * ((uB⁻¹ : 𝒪ˣ) : 𝒪) * ((uA : 𝒪) * (uB : 𝒪)) =
          ((uA⁻¹ : 𝒪ˣ) : 𝒪) * (uA : 𝒪) * (((uB⁻¹ : 𝒪ˣ) : 𝒪) * (uB : 𝒪)) := by ring
      rw [huAB, mul_one, Units.inv_mul, Units.inv_mul, mul_one] at h1
      exact h1
    have hAB' : P = A' * B' := by
      calc P = A * B := hAB
        _ = Polynomial.C (((uA⁻¹ : 𝒪ˣ) : 𝒪) * ((uB⁻¹ : 𝒪ˣ) : 𝒪)) * (A * B) := by
            rw [hinv, map_one, one_mul]
        _ = A' * B' := by simp only [A', B', map_mul]; ring
    have hA'dist := (weierPrep_isDistinguished_of_mul_monic hP hA'm hB'm hAB').1
    have hA'deg : A'.natDegree = A.natDegree := by
      rw [Polynomial.natDegree_C_mul_of_mul_ne_zero]
      simp [← huA']
    have h0mem : A'.coeff 0 ∈ maximalIdeal 𝒪 := hA'dist.mem (by omega)
    rw [Polynomial.coeff_C_mul] at h0mem
    exact IsLocalRing.notMem_maximalIdeal.mpr (uA⁻¹.isUnit.mul hA0) h0mem
  rw [Polynomial.eq_C_of_natDegree_eq_zero hAdeg]
  exact hA0.map Polynomial.C

/-- **Classification of Prime Elements and Maximal Ideal of $\mathcal{O}\llbracket T \rrbracket$**:
for any uniformizer $\varpi$ of $\mathcal{O}$:
1. $C(\varpi)$ is prime in $\mathcal{O}\llbracket T \rrbracket$.
2. Every irreducible distinguished polynomial $P \in \mathcal{O}[T]$ is prime in
   $\mathcal{O}\llbracket T \rrbracket$.
3. Every prime element $\pi \in \mathcal{O}\llbracket T \rrbracket$ is associated either to
   $C(\varpi)$ or to an irreducible distinguished polynomial $P \in \mathcal{O}[T]$ of positive
   degree.
4. $\mathfrak{m}_{\mathcal{O}\llbracket T \rrbracket} = (C(\varpi), T)$. -/
theorem weierPrep_prime_classification {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    Prime (PowerSeries.C ϖ : 𝒪⟦X⟧) ∧
      (∀ P : 𝒪[X], P.IsDistinguishedAt (maximalIdeal 𝒪) → Irreducible P →
        Prime (P : 𝒪⟦X⟧)) ∧
      (∀ π : 𝒪⟦X⟧, Prime π →
        Associated π (PowerSeries.C ϖ) ∨
          ∃ P : 𝒪[X], P.IsDistinguishedAt (maximalIdeal 𝒪) ∧ Irreducible P ∧
            0 < P.natDegree ∧ Associated π (P : 𝒪⟦X⟧)) ∧
      IsLocalRing.maximalIdeal (𝒪⟦X⟧) = Ideal.span {PowerSeries.C ϖ, PowerSeries.X} := by
  have hCϖ_prime : Prime (PowerSeries.C ϖ : 𝒪⟦X⟧) := by
    have hne : (PowerSeries.C ϖ : 𝒪⟦X⟧) ≠ 0 := by
      intro h0
      exact hϖ.ne_zero (by simpa using congr_arg PowerSeries.constantCoeff h0)
    have hnu : ¬ IsUnit (PowerSeries.C ϖ : 𝒪⟦X⟧) := by
      intro hu
      exact hϖ.not_isUnit (by simpa [PowerSeries.isUnit_iff_constantCoeff] using hu)
    refine ⟨hne, hnu, fun a b hab ↦ ?_⟩
    have hμ_ge : (1 : ℕ∞) ≤ weierPrepMuVal (a * b) := by
      have hle := (weierPrep_invariants_pow_and_dvd.2.1 _ _ hab).1
      have h1 : weierPrepMuVal (PowerSeries.C ϖ : 𝒪⟦X⟧) = 1 := by
        simpa [pow_one] using ((weierPrep_invariants_basic hϖ).2.2.1 1).1
      exact h1 ▸ hle
    rw [(weierPrep_invariants_mul a b).1] at hμ_ge
    by_cases ha : weierPrepMuVal a = 0
    · right
      rw [ha, zero_add] at hμ_ge
      by_cases hb0 : b = 0
      · simp [hb0]
      obtain ⟨μb, b₀, _, hbeq, hμb, _, _⟩ := weierPrep_exists_primPart hϖ hb0
      rw [hμb] at hμ_ge
      have h1le : 1 ≤ μb := by exact_mod_cast hμ_ge
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1le
      refine ⟨PowerSeries.C (ϖ ^ k) * b₀, ?_⟩
      rw [hbeq, pow_succ, map_mul]
      ring
    · left
      have h1le_a : (1 : ℕ∞) ≤ weierPrepMuVal a :=
        Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ha)
      by_cases ha0 : a = 0
      · simp [ha0]
      obtain ⟨μa, a₀, _, haeq, hμa, _, _⟩ := weierPrep_exists_primPart hϖ ha0
      rw [hμa] at h1le_a
      have h1le : 1 ≤ μa := by exact_mod_cast h1le_a
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1le
      refine ⟨PowerSeries.C (ϖ ^ k) * a₀, ?_⟩
      rw [haeq, pow_succ, map_mul]
      ring
  have hP_prime : ∀ P : 𝒪[X], P.IsDistinguishedAt (maximalIdeal 𝒪) → Irreducible P →
      Prime (P : 𝒪⟦X⟧) := by
    intro P hP hPirr
    have hPne : (P : 𝒪⟦X⟧) ≠ 0 := fun h0 ↦ hP.monic.ne_zero (Polynomial.coe_eq_zero_iff.mp h0)
    have hPpos : 0 < P.natDegree := by
      by_contra h0
      have hd0 : P.natDegree = 0 := by omega
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP.monic hd0
      exact hPirr.not_isUnit (hP1 ▸ isUnit_one)
    have hPnu : ¬ IsUnit (P : 𝒪⟦X⟧) := by
      intro hu
      have hlam0 := (((weierPrep_invariants_basic hϖ).2.1 (P : 𝒪⟦X⟧)).mp hu).2
      have hlamd := ((weierPrep_invariants_basic hϖ).2.2.2 P hP).2
      rw [hlamd] at hlam0
      have hd0 : P.natDegree = 0 := by exact_mod_cast hlam0
      omega
    refine ⟨hPne, hPnu, fun a b hab ↦ ?_⟩
    by_cases ha : a = 0
    · left; simp [ha]
    by_cases hb : b = 0
    · right; simp [hb]
    obtain ⟨μa, Pa, ua, hPa, ha_eq, _, _, _⟩ := weierPrep_factorization_exists_unique hϖ ha
    obtain ⟨μb, Pb, ub, hPb, hb_eq, _, _, _⟩ := weierPrep_factorization_exists_unique hϖ hb
    obtain ⟨q, hq⟩ := hab
    have hqne : q ≠ 0 := fun h0 ↦ mul_ne_zero ha hb (by simp [hq, h0])
    obtain ⟨μq, Pq, uq, hPq, hq_eq, _, _, _⟩ := weierPrep_factorization_exists_unique hϖ hqne
    have hfac1 : a * b = PowerSeries.C (ϖ ^ (μa + μb)) * ((Pa * Pb : 𝒪[X]) : 𝒪⟦X⟧) *
        ((ua * ub : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) := by
      rw [ha_eq, hb_eq, pow_add, map_mul, Polynomial.coe_mul, Units.val_mul]
      ring
    have hfac2 : a * b = PowerSeries.C (ϖ ^ μq) * ((P * Pq : 𝒪[X]) : 𝒪⟦X⟧) *
        (uq : 𝒪⟦X⟧) := by
      rw [hq, hq_eq, Polynomial.coe_mul]
      ring
    obtain ⟨_, _, _, _, _, _, _, hU⟩ := weierPrep_factorization_exists_unique hϖ (mul_ne_zero ha hb)
    obtain ⟨_, hPeq1, _⟩ := hU (μa + μb) (Pa * Pb) (ua * ub) (hPa.mul hPb) hfac1
    obtain ⟨_, hPeq2, _⟩ := hU μq (P * Pq) uq (hP.mul hPq) hfac2
    have hdvd_poly : P ∣ Pa * Pb := ⟨Pq, hPeq1.trans hPeq2.symm⟩
    have hP_prime_poly : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr
    rcases hP_prime_poly.dvd_or_dvd hdvd_poly with ⟨R, hRa⟩ | ⟨R, hRb⟩
    · left
      refine ⟨PowerSeries.C (ϖ ^ μa) * (R : 𝒪⟦X⟧) * (ua : 𝒪⟦X⟧), ?_⟩
      rw [ha_eq, hRa, Polynomial.coe_mul]
      ring
    · right
      refine ⟨PowerSeries.C (ϖ ^ μb) * (R : 𝒪⟦X⟧) * (ub : 𝒪⟦X⟧), ?_⟩
      rw [hb_eq, hRb, Polynomial.coe_mul]
      ring
  refine ⟨hCϖ_prime, hP_prime, ?_, ?_⟩
  · intro π hπ
    obtain ⟨μ, P, u, hP, hπ_eq, _, _, _⟩ := weierPrep_factorization_exists_unique hϖ hπ.ne_zero
    by_cases hμ0 : μ = 0
    · right
      subst hμ0
      simp only [pow_zero, map_one, one_mul] at hπ_eq
      have hass : Associated π (P : 𝒪⟦X⟧) :=
        ⟨u⁻¹, by rw [hπ_eq, mul_assoc, Units.mul_inv, mul_one]⟩
      have hP_prime_ps : Prime (P : 𝒪⟦X⟧) := hass.prime hπ
      have hPpos : 0 < P.natDegree := by
        by_contra h0
        have hd0 : P.natDegree = 0 := by omega
        have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP.monic hd0
        exact hP_prime_ps.not_isUnit (by simp [hP1])
      have hPirr : Irreducible P := by
        refine ⟨fun hu ↦ hP_prime_ps.not_isUnit (hu.map (Polynomial.coeToPowerSeries.ringHom)),
          fun A B hAB ↦ ?_⟩
        rcases hP_prime_ps.irreducible.isUnit_or_isUnit (by rw [hAB, Polynomial.coe_mul]) with
          huA | huB
        · exact Or.inl (weierPrep_isUnit_poly_of_distinguished_mul_unit hP hAB huA)
        · exact Or.inr (weierPrep_isUnit_poly_of_distinguished_mul_unit hP (by rw [hAB, mul_comm])
            huB)
      exact ⟨P, hP, hPirr, hPpos, hass⟩
    · left
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hμ0
      have hdvd : PowerSeries.C ϖ ∣ π := by
        refine ⟨PowerSeries.C (ϖ ^ k) * (P : 𝒪⟦X⟧) * (u : 𝒪⟦X⟧), ?_⟩
        rw [hπ_eq, pow_succ, map_mul]
        ring
      exact (hCϖ_prime.irreducible.associated_of_dvd hπ.irreducible hdvd).symm
  · ext f
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hϖ.maximalIdeal_eq,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      rw [Ideal.mem_span_pair]
      let sh : 𝒪⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f
      refine ⟨PowerSeries.C a, sh, ?_⟩
      ext n
      cases n with
      | zero =>
        simp [ha, mul_comm]
      | succ k =>
        rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
          ite_eq_right (Nat.succ_ne_zero k), mul_zero, zero_add, mul_comm,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    · intro hf
      rw [Ideal.mem_span_pair] at hf
      obtain ⟨a, b, hab⟩ := hf
      have hc := congr_arg PowerSeries.constantCoeff hab
      simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        mul_zero, add_zero] at hc
      exact ⟨PowerSeries.constantCoeff a, by rw [← hc, mul_comm]⟩

end WeierstrassDivisionAndFactorization

/-! ### 4. $\mathcal{O}$-Module Finiteness, Free Rank $\lambda$, and Specialization Length -/

section QuotientRankAndSpecialization

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- **Exact Length of Principal Quotients of a DVR (Including Zero)**:
for EVERY element $a \in \mathcal{O}$ (both $a \ne 0$ and $a = 0$),
$\mathrm{length}_{\mathcal{O}}(\mathcal{O} / (a)) = v_{\varpi}(a) \in \mathbb{N}_{\infty}$.
In particular, $\mathrm{length}_{\mathcal{O}}(\mathcal{O} / (a)) < \top \iff a \ne 0$, and
$\mathrm{length}_{\mathcal{O}}(\mathcal{O}) = \top$. -/
theorem weierPrep_length_quotient_span_singleton (a : 𝒪) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) = addVal 𝒪 a := by
  by_cases ha : a = 0
  · subst ha
    rw [addVal_zero, Ideal.span_singleton_eq_bot.mpr rfl, Module.length_quotient]
    have h1 := Order.coheight_orderIso (idealOrderIsoENat 𝒪) ⊥
    have hbot : idealOrderIsoENat 𝒪 ⊥ = OrderDual.toDual (⊤ : ℕ∞) := by
      simp [idealOrderIsoENat]
    rw [hbot, Order.coheight_toDual, Order.height_enat] at h1
    exact h1.symm
  · obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
    obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible ha hϖ
    have hspan : Ideal.span {(u : 𝒪) * ϖ ^ n} = maximalIdeal 𝒪 ^ n := by
      rw [Ideal.span_singleton_mul_left_unit u.isUnit, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    rw [hspan, length_quotient_pow_maximalIdeal, AddValuation.map_mul, addVal_eq_zero_of_unit,
      zero_add, hϖ.addVal_pow]

variable [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

/-- Explicit $\mathcal{O}$-basis of cardinality $\lambda = \mathrm{natDegree}(P)$ for the quotient
$\mathcal{O}\llbracket T \rrbracket / (P(T))$ by any distinguished polynomial
$P \in \mathcal{O}[T]$, obtained by transporting the monic power basis of
$\mathcal{O}[T]/(P(T))$ along Weierstrass preparation. -/
@[expose]
def weierPrepQuotBasis {P : 𝒪[X]} (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) :
    Module.Basis (Fin P.natDegree) 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧)}) :=
  (AdjoinRoot.powerBasisAux' hP.monic).map hP.algEquivQuotient.toLinearEquiv

/-- **Exact $\mathcal{O}$-Module Finiteness and Free Rank $\lambda$ of
$\mathcal{O}\llbracket T \rrbracket / (P(T))$**:
for every distinguished polynomial $P \in \mathcal{O}[T]$, the quotient
$\mathcal{O}\llbracket T \rrbracket / (P(T))$ is a finitely generated free $\mathcal{O}$-module
of exact rank $\mathrm{finrank}_{\mathcal{O}} = \mathrm{natDegree}(P)$. -/
theorem weierPrep_quotient_distinguished_free_rank {P : 𝒪[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) :
    Module.Finite 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧)}) ∧
      Module.Free 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧)}) ∧
      Module.finrank 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧)}) = P.natDegree := by
  let b := weierPrepQuotBasis hP
  refine ⟨Module.Finite.of_basis b, Module.Free.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- **Exact $\mathcal{O}$-Module Finiteness and Free Rank $\lambda(f)$ for Primitive $f$**:
for every primitive power series $f \in \mathcal{O}\llbracket T \rrbracket$ ($\mu(f) = 0$), the
quotient $\mathcal{O}\llbracket T \rrbracket / (f)$ is finitely generated and free over
$\mathcal{O}$ of exact rank $\lambda(f)$. -/
theorem weierPrep_quotient_primitive_free_rank {f : 𝒪⟦X⟧} (hf : weierPrepMuVal f = 0) :
    Module.Finite 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {f}) ∧
      Module.Free 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {f}) ∧
      (Module.finrank 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {f}) : ℕ∞) = weierPrepLambdaVal f := by
  have hprim : f.map (IsLocalRing.residue 𝒪) ≠ 0 :=
    (weierPrep_muVal_eq_top_and_zero_iff f).2.mp hf
  have hne : f ≠ 0 := fun h0 ↦ hprim (by simp [h0])
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨μ, P, u, hP, hfeq, hμ, hlam, _⟩ := weierPrep_factorization_exists_unique hϖ hne
  have hμ0 : μ = 0 := by
    have : (μ : ℕ∞) = 0 := hμ.symm.trans hf
    exact_mod_cast this
  subst hμ0
  simp only [pow_zero, map_one, one_mul] at hfeq
  have hspan : Ideal.span {f} = Ideal.span {(P : 𝒪⟦X⟧)} := by
    rw [hfeq, Ideal.span_singleton_mul_right_unit u.isUnit]
  let e : (𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧)}) ≃ₗ[𝒪] (𝒪⟦X⟧ ⧸ Ideal.span {f}) :=
    (Ideal.quotientEquivAlgOfEq 𝒪 hspan.symm).toLinearEquiv
  let b := (weierPrepQuotBasis hP).map e
  refine ⟨Module.Finite.of_basis b, Module.Free.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, ← hlam]

/-- Algebraic specialization homomorphism $\mathrm{ev}_{t_{0}} : \mathcal{O}\llbracket T
\rrbracket \to_{\mathcal{O}} \mathcal{O}$ at any point $t_{0} \in \mathfrak{m}_{\mathcal{O}}$,
defined purely via Weierstrass division by the degree-$1$ distinguished polynomial $T - t_{0}$. -/
@[expose]
def weierPrepEvalAt {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) : 𝒪⟦X⟧ →ₐ[𝒪] 𝒪 :=
  have hdist : (Polynomial.X - Polynomial.C t₀).IsDistinguishedAt (maximalIdeal 𝒪) :=
    ((weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).2.2.1 t₀ ht₀).1
  let eLift : (𝒪[X] ⧸ Ideal.span {Polynomial.X - Polynomial.C t₀}) →ₐ[𝒪] 𝒪 :=
    Ideal.Quotient.liftₐ (Ideal.span {Polynomial.X - Polynomial.C t₀}) (Polynomial.aeval t₀)
      fun p hp ↦ by
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        simp
  eLift.comp (hdist.algEquivQuotient.symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ 𝒪 (Ideal.span {((Polynomial.X - Polynomial.C t₀ : 𝒪[X]) : 𝒪⟦X⟧)})))

/-- **Specification of the Algebraic Specialization Homomorphism $\mathrm{ev}_{t_{0}}$**:
for every $t_{0} \in \mathfrak{m}_{\mathcal{O}}$, $\mathrm{ev}_{t_{0}}$ restricts on polynomials
to `Polynomial.eval t₀`, sends $T \mapsto t_{0}$ and $C(a) \mapsto a$, is surjective with exact
kernel $(T - t_{0})$, maps units to units, and induces an $\mathcal{O}$-algebra isomorphism
$\mathcal{O}\llbracket T \rrbracket / (T - t_{0}) \simeq_{\mathcal{O}} \mathcal{O}$. -/
theorem weierPrep_evalAt_spec {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) :
    (∀ P : 𝒪[X], weierPrepEvalAt ht₀ (P : 𝒪⟦X⟧) = P.eval t₀) ∧
      weierPrepEvalAt ht₀ PowerSeries.X = t₀ ∧
      (∀ a : 𝒪, weierPrepEvalAt ht₀ (PowerSeries.C a) = a) ∧
      Function.Surjective (weierPrepEvalAt ht₀) ∧
      RingHom.ker (weierPrepEvalAt ht₀ : 𝒪⟦X⟧ →+* 𝒪) =
        Ideal.span {PowerSeries.X - PowerSeries.C t₀} ∧
      (∀ u : 𝒪⟦X⟧, IsUnit u → IsUnit (weierPrepEvalAt ht₀ u)) := by
  have hdist : (Polynomial.X - Polynomial.C t₀).IsDistinguishedAt (maximalIdeal 𝒪) :=
    ((weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).2.2.1 t₀ ht₀).1
  have hpoly : ∀ P : 𝒪[X], weierPrepEvalAt ht₀ (P : 𝒪⟦X⟧) = P.eval t₀ := fun P ↦ by
    unfold weierPrepEvalAt
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk]
    have hcoe : (Ideal.Quotient.mk
        (Ideal.span {((Polynomial.X - Polynomial.C t₀ : 𝒪[X]) : 𝒪⟦X⟧)}) (P : 𝒪⟦X⟧)) =
        hdist.algEquivQuotient (Ideal.Quotient.mk _ P) := rfl
    rw [hcoe, AlgEquiv.symm_apply_apply]
    simp
  have hX : weierPrepEvalAt ht₀ PowerSeries.X = t₀ := by
    simpa [Polynomial.coe_X] using hpoly Polynomial.X
  have hC : ∀ a : 𝒪, weierPrepEvalAt ht₀ (PowerSeries.C a) = a := fun a ↦ by
    simpa [Polynomial.coe_C] using hpoly (Polynomial.C a)
  have hsurj : Function.Surjective (weierPrepEvalAt ht₀) := fun a ↦ ⟨PowerSeries.C a, hC a⟩
  have hker : RingHom.ker (weierPrepEvalAt ht₀ : 𝒪⟦X⟧ →+* 𝒪) =
      Ideal.span {PowerSeries.X - PowerSeries.C t₀} := by
    ext f
    rw [RingHom.mem_ker, AlgHom.coe_toRingHom, Ideal.mem_span_singleton]
    have hcoe_lin : ((Polynomial.X - Polynomial.C t₀ : 𝒪[X]) : 𝒪⟦X⟧) =
        PowerSeries.X - PowerSeries.C t₀ := by
      simp [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
    constructor
    · intro h0
      obtain ⟨⟨q, r⟩, ⟨hdeg, hdiv⟩, _⟩ := weierPrep_division_distinguished hdist f
      rw [Polynomial.natDegree_X_sub_C] at hdeg
      have hrdeg : r.natDegree = 0 := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · have : r.natDegree < 1 := by
            rw [Polynomial.degree_eq_natDegree hr0] at hdeg
            exact WithBot.coe_lt_coe.mp hdeg
          omega
      have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hrdeg
      have hev := congr_arg (weierPrepEvalAt ht₀) hdiv
      rw [h0, map_add, map_mul, hcoe_lin, map_sub, hX, hC, sub_self, mul_zero, zero_add,
        hpoly, hrC, Polynomial.eval_C] at hev
      rw [← hev, map_zero] at hrC
      rw [hrC, Polynomial.coe_zero, add_zero, hcoe_lin] at hdiv
      exact ⟨q, by rw [hdiv, mul_comm]⟩
    · rintro ⟨q, rfl⟩
      rw [map_mul, map_sub, hX, hC, sub_self, zero_mul]
  exact ⟨hpoly, hX, hC, hsurj, hker, fun u hu ↦ hu.map (weierPrepEvalAt ht₀)⟩

/-- Evaluating `X` at $t_{0} \in \mathfrak{m}_{\mathcal{O}}$ returns $t_{0}$. -/
@[simp]
theorem weierPrep_evalAt_X {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) :
    weierPrepEvalAt ht₀ PowerSeries.X = t₀ :=
  (weierPrep_evalAt_spec ht₀).2.1

/-- Evaluating a constant series `C a` at $t_{0} \in \mathfrak{m}_{\mathcal{O}}$ returns $a$. -/
@[simp]
theorem weierPrep_evalAt_C {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) (a : 𝒪) :
    weierPrepEvalAt ht₀ (PowerSeries.C a) = a :=
  (weierPrep_evalAt_spec ht₀).2.2.1 a

/-- Evaluating a coerced polynomial $P \in \mathcal{O}[T]$ at $t_{0} \in \mathfrak{m}_{\mathcal{O}}$
agrees with polynomial evaluation `P.eval t₀`. -/
@[simp]
theorem weierPrep_evalAt_coe {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) (P : 𝒪[X]) :
    weierPrepEvalAt ht₀ (P : 𝒪⟦X⟧) = P.eval t₀ :=
  (weierPrep_evalAt_spec ht₀).1 P

/-- Canonical $\mathcal{O}$-algebra isomorphism
$\mathcal{O}\llbracket T \rrbracket / (T - t_{0}) \simeq_{\mathcal{O}} \mathcal{O}$ for every
$t_{0} \in \mathfrak{m}_{\mathcal{O}}$. -/
@[expose]
def weierPrepEvalAtEquiv {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) :
    (𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C t₀}) ≃ₐ[𝒪] 𝒪 :=
  have hspec := weierPrep_evalAt_spec ht₀
  (Ideal.quotientEquivAlgOfEq 𝒪 hspec.2.2.2.2.1.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hspec.2.2.2.1)

/-- **Exact Specialization Length of $\mathcal{O}\llbracket T \rrbracket / (P(T))$ and
$\mathcal{O}\llbracket T \rrbracket / (f)$ at $t_{0} \in \mathfrak{m}_{\mathcal{O}}$**:
for every $t_{0} \in \mathfrak{m}_{\mathcal{O}}$:
1. For any distinguished polynomial $P \in \mathcal{O}[T]$,
   $\mathrm{length}_{\mathcal{O}}(\mathcal{O} / (P(t_{0}))) =
   \mathrm{length}_{\mathcal{O}}(\mathcal{O}\llbracket T \rrbracket / (P, T - t_{0})) =
   v_{\varpi}(P(t_{0}))$, which is finite if and only if $P(t_{0}) \ne 0$.
2. For any nonzero $f = C(\varpi^{\mu}) P u \in \mathcal{O}\llbracket T \rrbracket$,
   $\mathrm{length}_{\mathcal{O}}(\mathcal{O}\llbracket T \rrbracket / (f, T - t_{0})) =
   \mu + v_{\varpi}(P(t_{0})) = v_{\varpi}(\mathrm{ev}_{t_{0}}(f))$. -/
theorem weierPrep_specialization_length {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    {t₀ : 𝒪} (ht₀ : t₀ ∈ maximalIdeal 𝒪) :
    (∀ f : 𝒪⟦X⟧,
      Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {f, PowerSeries.X - PowerSeries.C t₀}) =
        addVal 𝒪 (weierPrepEvalAt ht₀ f)) ∧
      (∀ P : 𝒪[X], P.IsDistinguishedAt (maximalIdeal 𝒪) →
        Module.length 𝒪 (𝒪 ⧸ Ideal.span {P.eval t₀}) = addVal 𝒪 (P.eval t₀) ∧
          Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧), PowerSeries.X - PowerSeries.C t₀}) =
            addVal 𝒪 (P.eval t₀) ∧
          (Module.length 𝒪 (𝒪 ⧸ Ideal.span {P.eval t₀}) < ⊤ ↔ P.eval t₀ ≠ 0)) ∧
      (∀ (f : 𝒪⟦X⟧) (μ : ℕ) (P : 𝒪[X]) (u : 𝒪⟦X⟧ˣ),
        P.IsDistinguishedAt (maximalIdeal 𝒪) →
        f = PowerSeries.C (ϖ ^ μ) * (P : 𝒪⟦X⟧) * (u : 𝒪⟦X⟧) →
        Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {f, PowerSeries.X - PowerSeries.C t₀}) =
          (μ : ℕ∞) + addVal 𝒪 (P.eval t₀)) := by
  have hspec := weierPrep_evalAt_spec ht₀
  have hquot : ∀ f : 𝒪⟦X⟧,
      Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {f, PowerSeries.X - PowerSeries.C t₀}) =
        addVal 𝒪 (weierPrepEvalAt ht₀ f) := fun f ↦ by
    let φ : 𝒪⟦X⟧ →ₐ[𝒪] (𝒪 ⧸ Ideal.span {weierPrepEvalAt ht₀ f}) :=
      (Ideal.Quotient.mkₐ 𝒪 (Ideal.span {weierPrepEvalAt ht₀ f})).comp (weierPrepEvalAt ht₀)
    have hsurj : Function.Surjective φ :=
      (Ideal.Quotient.mk_surjective).comp hspec.2.2.2.1
    have hker : RingHom.ker (φ : 𝒪⟦X⟧ →+* 𝒪 ⧸ Ideal.span {weierPrepEvalAt ht₀ f}) =
        Ideal.span {f, PowerSeries.X - PowerSeries.C t₀} := by
      ext g
      rw [RingHom.mem_ker, AlgHom.coe_toRingHom]
      change Ideal.Quotient.mk _ (weierPrepEvalAt ht₀ g) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_pair]
      constructor
      · rintro ⟨a, ha⟩
        have hdiff : g - PowerSeries.C a * f ∈
            RingHom.ker (weierPrepEvalAt ht₀ : 𝒪⟦X⟧ →+* 𝒪) := by
          rw [RingHom.mem_ker, AlgHom.coe_toRingHom, map_sub, map_mul,
            hspec.2.2.1 a, ha, mul_comm, sub_self]
        rw [hspec.2.2.2.2.1, Ideal.mem_span_singleton] at hdiff
        obtain ⟨b, hb⟩ := hdiff
        refine ⟨PowerSeries.C a, b, ?_⟩
        calc PowerSeries.C a * f + b * (PowerSeries.X - PowerSeries.C t₀)
            = PowerSeries.C a * f + (PowerSeries.X - PowerSeries.C t₀) * b := by
              rw [mul_comm b]
          _ = PowerSeries.C a * f + (g - PowerSeries.C a * f) := by rw [← hb]
          _ = g := by ring
      · rintro ⟨a, b, hab⟩
        have hev := congr_arg (weierPrepEvalAt ht₀) hab
        rw [map_add, map_mul, map_mul, map_sub, hspec.2.1, hspec.2.2.1, sub_self, mul_zero,
          add_zero] at hev
        exact ⟨weierPrepEvalAt ht₀ a, by rw [← hev, mul_comm]⟩
    let e : (𝒪⟦X⟧ ⧸ Ideal.span {f, PowerSeries.X - PowerSeries.C t₀}) ≃ₗ[𝒪]
        (𝒪 ⧸ Ideal.span {weierPrepEvalAt ht₀ f}) :=
      ((Ideal.quotientEquivAlgOfEq 𝒪 hker.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective hsurj)).toLinearEquiv
    rw [e.length_eq, weierPrep_length_quotient_span_singleton]
  refine ⟨hquot, ?_, ?_⟩
  · intro P _
    have hlen := weierPrep_length_quotient_span_singleton (P.eval t₀)
    refine ⟨hlen, by rw [hquot (P : 𝒪⟦X⟧), hspec.1 P], ?_⟩
    rw [hlen, lt_top_iff_ne_top, ne_eq, addVal_eq_top_iff]
  · intro f μ P u _ hfeq
    have hev : weierPrepEvalAt ht₀ f = ϖ ^ μ * P.eval t₀ * weierPrepEvalAt ht₀ (u : 𝒪⟦X⟧) := by
      rw [hfeq, map_mul (weierPrepEvalAt ht₀), map_mul (weierPrepEvalAt ht₀),
        hspec.2.2.1 (ϖ ^ μ), hspec.1 P]
    rw [hquot f, hev, AddValuation.map_mul, AddValuation.map_mul, hϖ.addVal_pow,
      addVal_eq_zero_iff.mpr (hspec.2.2.2.2.2 u u.isUnit), add_zero]

end QuotientRankAndSpecialization

/-! ### 5. Ground Realizations ($\mathbb{Z}_{11}\llbracket T \rrbracket$) and Sharpness -/

section GroundRealizationsAndSharpness

private lemma weierPrep_padic11_unit_of_not_dvd {n : ℕ} (hn : ¬ (11 ∣ n)) :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    IsUnit (n : ℤ_[11]) := by
  intro _
  rw [← notMem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have hcop : Nat.Coprime 11 n := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hn
  obtain ⟨a, b, hab⟩ := hcop.isCoprime.map (Int.castRingHom ℤ_[11])
  have h1 : (11 : ℤ_[11]) * (a + b * q) = 1 := by
    have hq' : (n : ℤ_[11]) = (11 : ℤ_[11]) * q := hq
    have hab' : a * (11 : ℤ_[11]) + b * (n : ℤ_[11]) = 1 := by simpa using hab
    calc (11 : ℤ_[11]) * (a + b * q) = a * (11 : ℤ_[11]) + b * ((11 : ℤ_[11]) * q) := by ring
      _ = 1 := by rw [← hq']; exact hab'
  exact PadicInt.irreducible_p.not_isUnit (IsUnit.of_mul_eq_one (a + b * q) h1)

/-- **Zero-Hypothesis Ground Realizations in $\mathbb{Z}_{11}\llbracket T \rrbracket$**:
constructs explicit nonzero power series in $\mathbb{Z}_{11}\llbracket T \rrbracket$ realizing
all four combinations $(\mu, \lambda) \in \{(0, 1), (0, 2), (1, 1), (1, 2)\}$, verifying exact
$(\mu, \lambda)$-invariants, multiplicative additivity, quotient free ranks $\lambda \in \{1, 2\}$,
and exact specialization lengths over $\mathbb{Z}_{11}$. -/
theorem weierPrep_ground_padic11 :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let P₁ : (ℤ_[11])[X] := Polynomial.X + Polynomial.C (11 : ℤ_[11])
    let P₂ : (ℤ_[11])[X] := Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X +
      Polynomial.C (11 : ℤ_[11])
    let u₁ : (ℤ_[11])⟦X⟧ := 1 + PowerSeries.X
    let f₀₁ : (ℤ_[11])⟦X⟧ := (P₁ : (ℤ_[11])⟦X⟧) * u₁
    let f₀₂ : (ℤ_[11])⟦X⟧ := (P₂ : (ℤ_[11])⟦X⟧) * u₁
    let f₁₁ : (ℤ_[11])⟦X⟧ := PowerSeries.C (11 : ℤ_[11]) * f₀₁
    let f₁₂ : (ℤ_[11])⟦X⟧ := PowerSeries.C (11 : ℤ_[11]) * f₀₂
    P₁.IsDistinguishedAt (maximalIdeal ℤ_[11]) ∧
      P₂.IsDistinguishedAt (maximalIdeal ℤ_[11]) ∧
      weierPrepMuVal f₀₁ = 0 ∧ weierPrepLambdaVal f₀₁ = 1 ∧
      weierPrepMuVal f₀₂ = 0 ∧ weierPrepLambdaVal f₀₂ = 2 ∧
      weierPrepMuVal f₁₁ = 1 ∧ weierPrepLambdaVal f₁₁ = 1 ∧
      weierPrepMuVal f₁₂ = 1 ∧ weierPrepLambdaVal f₁₂ = 2 ∧
      weierPrepMuVal (f₀₁ * f₁₁) = 1 ∧ weierPrepLambdaVal (f₀₁ * f₁₁) = 2 ∧
      Module.finrank ℤ_[11] ((ℤ_[11])⟦X⟧ ⧸ Ideal.span {(P₁ : (ℤ_[11])⟦X⟧)}) = 1 ∧
      Module.finrank ℤ_[11] ((ℤ_[11])⟦X⟧ ⧸ Ideal.span {(P₂ : (ℤ_[11])⟦X⟧)}) = 2 ∧
      Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {P₁.eval (11 : ℤ_[11])}) = 1 ∧
      Module.length ℤ_[11]
        ((ℤ_[11])⟦X⟧ ⧸ Ideal.span {f₁₂, PowerSeries.X - PowerSeries.C 0}) = 2 := by
  intro _ P₁ P₂ u₁ f₀₁ f₀₂ f₁₁ f₁₂
  have h11_irr : Irreducible (11 : ℤ_[11]) := PadicInt.irreducible_p
  have h11_mem : (11 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span rfl
  have hP₁ : P₁.IsDistinguishedAt (maximalIdeal ℤ_[11]) := by
    have hneg : -(11 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := (maximalIdeal ℤ_[11]).neg_mem h11_mem
    have h :=
      ((weierPrep_isDistinguished_constructors (𝒪 := ℤ_[11])).2.2.1 (-(11 : ℤ_[11])) hneg).1
    simpa [P₁, sub_neg_eq_add] using h
  have hP₁_deg : P₁.natDegree = 1 := Polynomial.natDegree_X_add_C (11 : ℤ_[11])
  have hP₂_deg : P₂.natDegree = 2 := by
    have hdeg_lin : (Polynomial.C (11 : ℤ_[11]) * Polynomial.X +
        Polynomial.C (11 : ℤ_[11])).natDegree < (Polynomial.X ^ 2 : (ℤ_[11])[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc (Polynomial.C (11 : ℤ_[11]) * Polynomial.X + Polynomial.C (11 : ℤ_[11])).natDegree
          ≤ max (Polynomial.C (11 : ℤ_[11]) * Polynomial.X).natDegree
              (Polynomial.C (11 : ℤ_[11])).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := by
            gcongr
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            · simp
        _ < 2 := by decide
    have hP₂_eq : P₂ = Polynomial.X ^ 2 +
        (Polynomial.C (11 : ℤ_[11]) * Polynomial.X + Polynomial.C (11 : ℤ_[11])) := by
      simp only [P₂, add_assoc]
    rw [hP₂_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lin,
      Polynomial.natDegree_X_pow]
  have hP₂_mon : P₂.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP₂_deg]
    simp [P₂, Polynomial.coeff_X_pow]
  have hP₂ : P₂.IsDistinguishedAt (maximalIdeal ℤ_[11]) := by
    rw [weierPrep_isDistinguished_iff]
    refine ⟨hP₂_mon, fun i hi ↦ ?_⟩
    rw [hP₂_deg] at hi
    interval_cases i
    · simpa [P₂, Polynomial.coeff_X_pow] using h11_mem
    · simpa [P₂, Polynomial.coeff_X_pow] using h11_mem
  have hu₁ : IsUnit u₁ := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [u₁]
  have hu₁_inv := ((weierPrep_invariants_basic h11_irr).2.1 u₁).mp hu₁
  have hP₁_inv := (weierPrep_invariants_basic h11_irr).2.2.2 P₁ hP₁
  have hP₂_inv := (weierPrep_invariants_basic h11_irr).2.2.2 P₂ hP₂
  have h11_inv := (weierPrep_invariants_basic h11_irr).2.2.1 1
  simp only [pow_one] at h11_inv
  have hf₀₁_mu : weierPrepMuVal f₀₁ = 0 := by
    rw [(weierPrep_invariants_mul (P₁ : (ℤ_[11])⟦X⟧) u₁).1, hP₁_inv.1, hu₁_inv.1, add_zero]
  have hf₀₁_lam : weierPrepLambdaVal f₀₁ = 1 := by
    rw [(weierPrep_invariants_mul (P₁ : (ℤ_[11])⟦X⟧) u₁).2, hP₁_inv.2, hP₁_deg, hu₁_inv.2,
      add_zero]
    rfl
  have hf₀₂_mu : weierPrepMuVal f₀₂ = 0 := by
    rw [(weierPrep_invariants_mul (P₂ : (ℤ_[11])⟦X⟧) u₁).1, hP₂_inv.1, hu₁_inv.1, add_zero]
  have hf₀₂_lam : weierPrepLambdaVal f₀₂ = 2 := by
    rw [(weierPrep_invariants_mul (P₂ : (ℤ_[11])⟦X⟧) u₁).2, hP₂_inv.2, hP₂_deg, hu₁_inv.2,
      add_zero]
    rfl
  have hf₁₁_mu : weierPrepMuVal f₁₁ = 1 := by
    rw [(weierPrep_invariants_mul (PowerSeries.C (11 : ℤ_[11])) f₀₁).1, h11_inv.1, hf₀₁_mu,
      add_zero]
    rfl
  have hf₁₁_lam : weierPrepLambdaVal f₁₁ = 1 := by
    rw [(weierPrep_invariants_mul (PowerSeries.C (11 : ℤ_[11])) f₀₁).2, h11_inv.2, hf₀₁_lam,
      zero_add]
  have hf₁₂_mu : weierPrepMuVal f₁₂ = 1 := by
    rw [(weierPrep_invariants_mul (PowerSeries.C (11 : ℤ_[11])) f₀₂).1, h11_inv.1, hf₀₂_mu,
      add_zero]
    rfl
  have hf₁₂_lam : weierPrepLambdaVal f₁₂ = 2 := by
    rw [(weierPrep_invariants_mul (PowerSeries.C (11 : ℤ_[11])) f₀₂).2, h11_inv.2, hf₀₂_lam,
      zero_add]
  have hprod_mu : weierPrepMuVal (f₀₁ * f₁₁) = 1 := by
    rw [(weierPrep_invariants_mul f₀₁ f₁₁).1, hf₀₁_mu, hf₁₁_mu, zero_add]
  have hprod_lam : weierPrepLambdaVal (f₀₁ * f₁₁) = 2 := by
    rw [(weierPrep_invariants_mul f₀₁ f₁₁).2, hf₀₁_lam, hf₁₁_lam]
    rfl
  have hrank₁ : Module.finrank ℤ_[11] ((ℤ_[11])⟦X⟧ ⧸ Ideal.span {(P₁ : (ℤ_[11])⟦X⟧)}) = 1 := by
    rw [(weierPrep_quotient_distinguished_free_rank hP₁).2.2, hP₁_deg]
  have hrank₂ : Module.finrank ℤ_[11] ((ℤ_[11])⟦X⟧ ⧸ Ideal.span {(P₂ : (ℤ_[11])⟦X⟧)}) = 2 := by
    rw [(weierPrep_quotient_distinguished_free_rank hP₂).2.2, hP₂_deg]
  have hlen₁ : Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {P₁.eval (11 : ℤ_[11])}) = 1 := by
    rw [weierPrep_length_quotient_span_singleton]
    have hev : P₁.eval (11 : ℤ_[11]) = (2 : ℤ_[11]) * (11 : ℤ_[11]) := by
      simp only [P₁, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      ring
    have hu2 : IsUnit (2 : ℤ_[11]) := by
      simpa using weierPrep_padic11_unit_of_not_dvd (n := 2) (by decide)
    rw [hev, AddValuation.map_mul, addVal_eq_zero_iff.mpr hu2, zero_add, addVal_uniformizer h11_irr]
  have hlen₁₂ : Module.length ℤ_[11]
      ((ℤ_[11])⟦X⟧ ⧸ Ideal.span {f₁₂, PowerSeries.X - PowerSeries.C 0}) = 2 := by
    have h0mem : (0 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := Ideal.zero_mem _
    obtain ⟨u₁_unit, hu₁_eq⟩ := hu₁
    have hf₁₂_fac : f₁₂ = PowerSeries.C ((11 : ℤ_[11]) ^ 1) * (P₂ : (ℤ_[11])⟦X⟧) *
        (u₁_unit : (ℤ_[11])⟦X⟧) := by
      simp only [f₁₂, f₀₂, pow_one, hu₁_eq]
      ring
    rw [(weierPrep_specialization_length h11_irr h0mem).2.2 f₁₂ 1 P₂ u₁_unit hP₂ hf₁₂_fac]
    have hev0 : P₂.eval (0 : ℤ_[11]) = (11 : ℤ_[11]) := by
      simp [P₂]
    rw [hev0, addVal_uniformizer h11_irr]
    rfl
  exact ⟨hP₁, hP₂, hf₀₁_mu, hf₀₁_lam, hf₀₂_mu, hf₀₂_lam, hf₁₁_mu, hf₁₁_lam, hf₁₂_mu, hf₁₂_lam,
    hprod_mu, hprod_lam, hrank₁, hrank₂, hlen₁, hlen₁₂⟩

/-- **4-Way Sharpness Suite for $p$-adic Weierstrass Preparation**:
1. *Non-distinguished polynomial*: $Q(T) = T + 1$ fails distinguishedness, is a unit in
   $\mathbb{Z}_{11}\llbracket T \rrbracket$, and has quotient rank $0 \ne \deg Q = 1$.
2. *Non-primitive divisor ($\mu > 0$)*: $g = 11 T$ admits no Weierstrass division
   $T = q \cdot g + r$ with $\deg r < 1$.
3. *Zero specialization root*: for $P(T) = T - 11$ at $t_{0} = 11 \in \mathfrak{m}$,
   $\mathrm{length}_{\mathbb{Z}_{11}}(\mathbb{Z}_{11}/(P(11))) = \top$ (infinite length, while
   $\mathrm{toNat}(\top) = 0 \ne \top$).
4. *Non-maximal specialization point*: at $t_{0} = 1 \notin \mathfrak{m}$, $T - 1$ is a unit in
   $\mathbb{Z}_{11}\llbracket T \rrbracket$ and $\mathbb{Z}_{11}\llbracket T \rrbracket / (T - 1)$
   collapses to a subsingleton. -/
theorem weierPrep_sharpness_suite :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let Q : (ℤ_[11])[X] := Polynomial.X + 1
    let g : (ℤ_[11])⟦X⟧ := PowerSeries.C (11 : ℤ_[11]) * PowerSeries.X
    let P₀ : (ℤ_[11])[X] := Polynomial.X - Polynomial.C (11 : ℤ_[11])
    (¬ Q.IsDistinguishedAt (maximalIdeal ℤ_[11]) ∧
      IsUnit (Q : (ℤ_[11])⟦X⟧) ∧
      Module.finrank ℤ_[11] ((ℤ_[11])⟦X⟧ ⧸ Ideal.span {(Q : (ℤ_[11])⟦X⟧)}) = 0 ∧
      Q.natDegree = 1) ∧
    (¬ ∃ (q : (ℤ_[11])⟦X⟧) (r : (ℤ_[11])[X]),
      r.degree < (1 : ℕ) ∧ (PowerSeries.X : (ℤ_[11])⟦X⟧) = q * g + (r : (ℤ_[11])⟦X⟧)) ∧
    (Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {P₀.eval (11 : ℤ_[11])}) = ⊤ ∧
      (Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {P₀.eval (11 : ℤ_[11])})).toNat = 0 ∧
      Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {P₀.eval (11 : ℤ_[11])}) ≠ 0) ∧
    ((1 : ℤ_[11]) ∉ maximalIdeal ℤ_[11] ∧
      IsUnit (PowerSeries.X - PowerSeries.C (1 : ℤ_[11]) : (ℤ_[11])⟦X⟧) ∧
      Subsingleton ((ℤ_[11])⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (1 : ℤ_[11])})) := by
  intro _ Q g P₀
  have h11_irr : Irreducible (11 : ℤ_[11]) := PadicInt.irreducible_p
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hQdeg : Q.natDegree = 1 := by simp [Q]
    have hQnd : ¬ Q.IsDistinguishedAt (maximalIdeal ℤ_[11]) := by
      intro hQ
      have h0 : Q.coeff 0 ∈ maximalIdeal ℤ_[11] := hQ.mem (by rw [hQdeg]; omega)
      have hc0 : Q.coeff 0 = 1 := by simp [Q]
      rw [hc0] at h0
      exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one h0
    have hQu : IsUnit (Q : (ℤ_[11])⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [Q]
    have _ : Subsingleton ((ℤ_[11])⟦X⟧ ⧸ Ideal.span {(Q : (ℤ_[11])⟦X⟧)}) := by
      rw [Ideal.span_singleton_eq_top.mpr hQu]
      infer_instance
    exact ⟨hQnd, hQu, Module.finrank_zero_of_subsingleton, hQdeg⟩
  · rintro ⟨q, r, hdeg, heq⟩
    have hr1 : r.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_degree_lt hdeg
    have hc1 := congr_arg (PowerSeries.coeff 1) heq
    rw [PowerSeries.coeff_X, ite_eq_left rfl, map_add, Polynomial.coeff_coe, hr1, add_zero] at hc1
    have hmul1 : PowerSeries.coeff 1 (q * g) = (11 : ℤ_[11]) * PowerSeries.constantCoeff q := by
      have : q * g = PowerSeries.C (11 : ℤ_[11]) * (PowerSeries.X * q) := by
        simp only [g]; ring
      rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul 0 q,
        PowerSeries.coeff_zero_eq_constantCoeff]
    rw [hmul1] at hc1
    exact h11_irr.not_isUnit (IsUnit.of_mul_eq_one (PowerSeries.constantCoeff q) hc1.symm)
  · have hev : P₀.eval (11 : ℤ_[11]) = 0 := by simp [P₀]
    rw [hev, weierPrep_length_quotient_span_singleton, addVal_zero]
    exact ⟨rfl, ENat.toNat_top, ENat.top_ne_zero⟩
  · have h1nm : (1 : ℤ_[11]) ∉ maximalIdeal ℤ_[11] :=
      IsLocalRing.notMem_maximalIdeal.mpr isUnit_one
    have hu : IsUnit (PowerSeries.X - PowerSeries.C (1 : ℤ_[11]) : (ℤ_[11])⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, PowerSeries.constantCoeff_X,
        PowerSeries.constantCoeff_C, zero_sub]
      exact isUnit_one.neg
    have hsub : Subsingleton
        ((ℤ_[11])⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (1 : ℤ_[11])}) := by
      rw [Ideal.span_singleton_eq_top.mpr hu]
      infer_instance
    exact ⟨h1nm, hu, hsub⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
